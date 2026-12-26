import Grid.TimeCircuitRegister
import Grid.CircuitTapeSigned
import Mathlib.Data.List.FinRange

/-! Initial symbols are read directly from the binary tape. The circuit never
constructs an encoded copy of that tape or a simulated machine configuration. -/
namespace Grid.TimeCircuit
open Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

def countBits : List Bool → ℕ → ℕ
  | [], seen => seen
  | _ :: l, seen => countBits l (seen+1)

theorem countBits_spec (l : List Bool) (seen : ℕ) :
    countBits l seen = seen + l.length := by
  induction l generalizing seen with
  | nil => simp [countBits]
  | cons _ l ih => simp [countBits, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

def readBit (bits : List Bool) (j : ℕ) : Option Bool :=
  ((Grid.ScanDigits.Cursor.mk bits 0).skip j).unread.head?

theorem readBit_spec (bits : List Bool) (j : ℕ) : readBit bits j = bits.get? j := by
  unfold readBit
  rw [(Grid.ScanDigits.Cursor.skip_spec _ _).1]
  induction j generalizing bits with
  | zero => cases bits <;> rfl
  | succ j ih =>
    cases bits with
    | nil => rfl
    | cons b l => exact ih l

theorem readBit_cursor_bound (bits : List Bool) (j : ℕ) :
    (((Grid.ScanDigits.Cursor.mk bits 0).skip j).position).size ≤ bits.length.size := by
  rw [(Grid.ScanDigits.Cursor.skip_spec _ _).2]
  exact Nat.size_le_size (by simp)

variable {q a r : ℕ} {M : Machine q a r}

def initialSymbol (blank : Fin a) (enc : Bool → Fin a) (bits : List Bool) (T p : ℕ) : Fin a :=
  if T ≤ p then ((readBit bits (p-T)).map enc).getD blank else blank

theorem initialSymbol_spec (blank : Fin a) (enc : Bool → Fin a) (bits : List Bool) (T p : ℕ) :
    initialSymbol blank enc bits T p = initialTape blank (bits.map enc) ((p : ℤ)-T) := by
  unfold initialSymbol initialTape
  by_cases h : T ≤ p
  · have hh : 0 ≤ (p : ℤ)-T := by omega
    rw [if_pos h, if_pos hh, readBit_spec, List.get?_map]
    have he : ((p : ℤ)-(T : ℤ)).toNat = p-T := by rw [← Int.ofNat_sub h, Int.toNat_ofNat]
    rw [he]
  · have hh : ¬ 0 ≤ (p : ℤ)-T := by omega
    rw [if_neg h, if_neg hh]

def tapeNeighbour (n T : ℕ) (p : Fin (band n T)) : Motion → Option (Fin (band n T))
  | .left => if p.val > 0 then some ⟨p.val-1, by have := p.isLt; omega⟩ else none
  | .right => if h : p.val+1 < band n T then some ⟨p.val+1,h⟩ else none
  | .stay => some p

theorem tapeNeighbour_spec (n T : ℕ) (p : Fin (band n T)) (d : Motion) :
    tapeNeighbour n T p d = movedPosition n T p d := by
  cases d with
  | stay =>
    symm
    exact movedPosition_iff.mpr (by simp [Motion.delta])
  | left =>
    by_cases hL : 0 < p.val
    · simp only [tapeNeighbour, gt_iff_lt, if_pos hL]
      symm
      exact (movedPosition_iff (d := .left)).mpr (by simp only [address, Motion.delta]; omega)
    · simp only [tapeNeighbour, gt_iff_lt, if_neg hL]
      cases h : movedPosition n T p .left with
      | none => rfl
      | some v =>
        have hp := movedPosition_iff.mp h
        simp only [address, Motion.delta] at hp
        omega
  | right =>
    by_cases hR : p.val+1 < band n T
    · simp only [tapeNeighbour, dif_pos hR]
      symm
      exact (movedPosition_iff (d := .right)).mpr (by simp only [address, Motion.delta]; omega)
    · simp only [tapeNeighbour, dif_neg hR]
      cases h : movedPosition n T p .right with
      | none => rfl
      | some v =>
        have hp := movedPosition_iff.mp h
        simp only [address, Motion.delta] at hp
        omega

def Deterministic.rawBandModel (D : Deterministic M) (enc : Bool → Fin a)
    (bits : List Bool) (n T : ℕ) : LocalModel (alphabetSize q a) (band n T) where
  blank := cellIndex q a (offCell (M := M))
  initial p :=
    cellIndex q a (initialSymbol M.blank enc bits T p.val, if p.val = T then some M.start else none)
  left p := tapeNeighbour n T p .left
  right p := tapeNeighbour n T p .right
  update l c r :=
    cellIndex q a (D.localUpdate ((cellIndex q a).symm l) ((cellIndex q a).symm c)
      ((cellIndex q a).symm r))
  accepting c := decide (((cellIndex q a).symm c).2 = some M.accept)

theorem Deterministic.rawBandModel_spec (D : Deterministic M) (enc : Bool → Fin a)
    (bits : List Bool) (T : ℕ) :
    D.rawBandModel enc bits (bits.map enc).length T = D.bandModel (bits.map enc) T := by
  have h : (D.rawBandModel enc bits (bits.map enc).length T).initial =
      (D.bandModel (bits.map enc) T).initial := by
    funext p
    have hh : 0 = ((p.val : ℤ)-(T : ℤ)) ↔ p.val = T := by omega
    simp [Deterministic.rawBandModel, Deterministic.bandModel, initialSymbol_spec, cell,
      Machine.initial, address, hh]
  dsimp only [Deterministic.rawBandModel, Deterministic.bandModel] at h ⊢
  simp only [tapeNeighbour_spec]
  congr 1

def forFrom {σ : Type} {m : ℕ} (f : σ → Fin m → σ) :
    (count j : ℕ) → j + count ≤ m → σ → σ
  | 0, _, _, s => s
  | count + 1, j, h, s =>
    forFrom f count (j+1) (by omega) (f s ⟨j, by omega⟩)

theorem forFrom_spec {σ : Type} {m : ℕ} (f : σ → Fin m → σ)
    (count j : ℕ) (h : j + count ≤ m) (s : σ) :
    forFrom f count j h s =
      (List.ofFn (fun i : Fin count => (⟨j+i.val, by have := i.isLt; omega⟩ : Fin m))).foldl f s := by
  induction count generalizing j s with
  | zero => simp [forFrom, List.ofFn_zero]
  | succ k ih =>
    rw [forFrom, ih, List.ofFn_succ, List.foldl_cons]
    congr 2
    funext i
    apply Fin.ext
    simp
    omega

def forGates {σ : Type} {m : ℕ} (f : σ → Fin m → σ) (s : σ) :=
  forFrom f m 0 (by omega) s

theorem forGates_spec {σ : Type} {m : ℕ} (f : σ → Fin m → σ) (s : σ) :
    forGates f s = (List.finRange m).foldl f s := by
  rw [forGates, forFrom_spec]
  simp only [Nat.zero_add]
  exact congrArg (List.foldl f s) (List.ofFn_id m)

end Grid.TimeCircuit
