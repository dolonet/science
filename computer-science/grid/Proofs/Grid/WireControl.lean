import Grid.WireBinary

/-! Running from framed input and ordinary witness bits. The decoder
reads exactly one tagged cursor before invoking the next edge check. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

def localBit (P : Port F) (r : State X l) (f : Family) : Engine → ReaderStep Bool
  | .plain => ReaderStep.bit false
  | .horn k => ReaderStep.bit (!horn P r f k)
  | .path => walkRequest (path P r f)
  | .counterexample => checkImage P r f

theorem localBit_eq (P : Port F) (r : State X l) (f : Family) (b : Engine) :
    localBit P r f b = oracle F (restore D r) f b := by
  cases b <;> simp only [localBit,oracle,horn_eq,path_eq,image_eq]

theorem onRaw_binary (P : Port F) (b : Engine) (f : Fold)
    (p : RawIndex l → ReaderStep Bool) (q : RawIndex l → Flow X l i)
    (h : ∀ t, p t = (q t).binary F b) :
    onRaw P f p = (Flow.indices F f q).binary F b := by
  rw [onRaw,loop_eq,Flow.indices,Flow.binary]
  apply congrArg (fun g : Fin l.length → ReaderStep Bool => ReaderStep.loop f g l.length le_rfl)
  funext t
  by_cases hh : keep F t = true <;>
    simp [valid_eq P t,hh,h,Flow.binary,bit_answer]

theorem onPairs_binary (F : Book D) (b : Engine) (f : Fold)
    (p : Pair X → ReaderStep Bool) (q : Offset X → Flow X l i)
    (h : ∀ z, p z = (q (interpret D z)).binary F b) :
    onPairs X f p = (Flow.offsets D f q).binary F b := by
  simp only [onPairs,loop_eq,Flow.offsets,Flow.binary,h,interpret]

theorem onRows_binary (P : Port F) (r : State X l) (b : Engine) (f : Fold) (s : Source)
    (p : Link X l → ReaderStep Bool) (q : Ref X l → Flow X l i)
    (h : ∀ u, p u = (q (view D u)).binary F b) :
    onRows P r f s p = (Flow.items F (restore D r) f s q).binary F b := by
  cases s with
  | input =>
    rw [onRows,Flow.items,Flow.binary]
    exact onRaw_binary P b f _ _ (fun t => h (some (.inl t)))
  | proposed =>
    rw [onRows,Flow.items]
    apply onPairs_binary
    intro z
    cases f <;> simp only [h,answer_eq,shift_eq,filterStep,Flow.selectIf,Flow.binary] <;> rfl

def runBits (P : Port F) (b : Engine) (r : State X l) : Program → ReaderStep Bool
  | .check t w => ReaderStep.bit (answer P (invert b.reverse (invert (!w) (inspect P r t))))
  | .both p q => ReaderStep.join (!b.reverse) (runBits P b r p) (runBits P b r q)
  | .either p q => ReaderStep.join b.reverse (runBits P b r p) (runBits P b r q)
  | .cells f p => loop (select b f) (fun j => runBits P b {r with x := some j} p)
  | .shifts f p => onPairs X (select b f) (fun z => runBits P b {r with z := some z} p)
  | .chooseA p => onRaw P (select b .any) (fun i => runBits P b {r with a := some i} p)
  | .chooseB p => onRaw P (select b .any) (fun i => runBits P b {r with b := some i} p)
  | .rows f s p => onRows P r (select b f) s (fun t => runBits P b {r with t := t} p)
  | .inner f s p => onRows P r (select b f) s (fun t => runBits P b {r with u := t} p)
  | .compare _ f => localBit P r f b

theorem runBits_eq (P : Port F) (b : Engine) (r : State X l) (p : Program) :
    runBits P b r p = (emitFlow F b (restore D r) p).binary F b := by
  induction p generalizing r with
  | check _ _ => rw [runBits,emitFlow,Flow.binary,answer_eq,inspect_eq]
  | both _ _ a c | either _ _ a c => rw [runBits,emitFlow,Flow.binary,a,c]
  | cells _ _ ih => simp only [runBits,loop_eq,emitFlow,Flow.binary,ih]; rfl
  | shifts _ _ ih =>
    rw [runBits,emitFlow]
    apply onPairs_binary
    intro z; exact ih {r with z := some z}
  | chooseA _ ih =>
    rw [runBits,emitFlow]
    apply onRaw_binary
    intro j; exact ih {r with a := some j}
  | chooseB _ ih =>
    rw [runBits,emitFlow]
    apply onRaw_binary
    intro j; exact ih {r with b := some j}
  | rows _ _ _ ih =>
    rw [runBits,emitFlow]
    apply onRows_binary
    intro t; exact ih {r with t := t}
  | inner _ _ _ ih =>
    rw [runBits,emitFlow]
    apply onRows_binary
    intro t; exact ih {r with u := t}
  | compare _ _ => exact localBit_eq P r _ _

def decideBits (P : Port F) (b : Engine) (p : Program) :=
  runBits P b ⟨none,none,none,none,none,none⟩ p

theorem decideBits_eq (P : Port F) (b : Engine) (p : Program) :
    decideBits P b p = binaryProgram F b p := by
  rw [decideBits,runBits_eq]; rfl

variable {G : Book E}

theorem input_spec (hn : ∀ i, 1 ≤ n i) (P : Port G) (b : Engine) (p : Program) :
    ((∃ s, (decideBits P b p s).1 = true) ↔ accepts E p b) ∧
    (accepts E p b → ∃ t : List Bool,
      t.length ≤ bitCount (screen n) b * (P.bits.length+4)^rank p ∧
      ∀ s, decideBits P b p (t++s) = (true,s)) := by
  have hh : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound G
  rw [decideBits_eq]
  obtain ⟨h,g⟩ := binary_spec hn G b p
  refine ⟨h,fun ha => ?_⟩
  obtain ⟨t,ht,hr⟩ := g ha
  exact ⟨t,ht.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hh _) _)),hr⟩

end Grid.Physical.Wire
