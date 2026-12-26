import Grid.DispatchDepth

/-! A clock and stack bound for each of the compiled recognition
programs. A transition includes locating the instruction. Its local
address and request scans are separate from the control stack. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire

def start (P : Port F) (b : Engine) (p : Program) :=
  compile P b ⟨none,none,none,none,none,none⟩ p

def after (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ) :=
  drive (operation P b) (start P b p) t (.enter [],s)

def clock (M : ℕ) (p : Program) := 2*(M+4)^rank p

theorem dispatch (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    after P b p s (clock P.bits.length p) =
      (.ret [] (decideBits P b p s).1,(decideBits P b p s).2) ∧
    ∀ t, (pack (after P b p s t).1).length ≤ (rank p+1)*(4*P.bits.length+7).size := by
  have hp : (start P b p).height ≤ rank p := compile_height P b _ p
  have hb : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc := (weight_bound _ hp).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hb 4) (rank p))
  obtain ⟨he,hd⟩ := machine (operation P b) (start P b p) _ _ hp hc s
  have hx : (start P b p).eval (operation P b) = decideBits P b p := compile_eval P b _ p
  rw [hx] at he
  refine ⟨he,fun t => ?_⟩
  rw [(pack_spec _).1]
  exact Nat.mul_le_mul (Nat.succ_le_succ (hd t)) (Nat.size_le_size (by omega))

def output : Control B → Bool
  | .ret [] x => x
  | _ => false

def run (P : Port F) (b : Engine) (p : Program) (s : List Bool) :=
  output (after P b p s (clock P.bits.length p)).1

theorem run_value (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    run P b p s = (decideBits P b p s).1 := by rw [run,(dispatch P b p s).1]; rfl

theorem classification {G : Book E} (hn : ∀ i, 1 ≤ n i) (P : Port G)
    {p : Program} {Y : Prop} (h : Checks G b p Y) :
    ((∃ s : List Bool, s.length ≤ certificateLimit P.bits.length (rank p) ∧ run P b p s = true) ↔ sense b Y) ∧
    ((b = .plain ∨ ∃ a, b = .horn a) → (run P b p [] = true ↔ Y)) ∧
    (∀ s t, (pack (after P b p s t).1).length ≤ (rank p+1)*(4*P.bits.length+7).size) := by
  obtain ⟨hs,hc,hd⟩ := recognizes hn P h
  refine ⟨⟨?_,?_⟩,fun hb => by rw [run_value]; exact hd hb,
    fun s => (dispatch P b p s).2⟩
  · rintro ⟨s,_,hx⟩
    rw [run_value] at hx
    exact hs.mp ⟨_,hx⟩
  · intro hy
    obtain ⟨s,ht,hr⟩ := hc hy
    have hh := hr []
    rw [List.append_nil] at hh
    exact ⟨s,ht,by rw [run_value,hh]⟩

end Grid.Physical.Dispatch
