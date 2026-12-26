import Grid.WireFolds

/-! Running the decision programs directly. The state contains only
numbers and tags. All input-dependent field operations in the control
and comparisons use the same read-only bit string. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

def execute (P : Port F) (b : Engine) (r : State X l) : Program → ReaderStep (Letter X b)
  | .check t w => ReaderStep.bit (answer P (invert b.reverse (invert (!w) (inspect P r t))))
  | .both p q => ReaderStep.join (!b.reverse) (execute P b r p) (execute P b r q)
  | .either p q => ReaderStep.join b.reverse (execute P b r p) (execute P b r q)
  | .cells f p => loop (select b f) (fun j => execute P b {r with x := some j} p)
  | .shifts f p => onPairs X (select b f) (fun z => execute P b {r with z := some z} p)
  | .chooseA p => onRaw P (select b .any) (fun i => execute P b {r with a := some i} p)
  | .chooseB p => onRaw P (select b .any) (fun i => execute P b {r with b := some i} p)
  | .rows f s p => onRows P r (select b f) s (fun t => execute P b {r with t := t} p)
  | .inner f s p => onRows P r (select b f) s (fun t => execute P b {r with u := t} p)
  | .compare _ f => ask P r f b

theorem execute_eq (P : Port F) (b : Engine) (r : State X l) (p : Program) :
    execute P b r p = (emitFlow F b (restore D r) p).scan F b := by
  induction p generalizing r with
  | check _ _ => rw [execute,emitFlow,Flow.scan,answer_eq,inspect_eq]
  | both _ _ a c | either _ _ a c => rw [execute,emitFlow,Flow.scan,a,c]
  | cells _ _ ih => simp only [execute,loop_eq,emitFlow,Flow.scan,ih]; rfl
  | shifts _ _ ih =>
    rw [execute,emitFlow]
    apply onPairs_eq
    intro z; exact ih {r with z := some z}
  | chooseA _ ih =>
    rw [execute,emitFlow]
    apply onRaw_eq
    intro j; exact ih {r with a := some j}
  | chooseB _ ih =>
    rw [execute,emitFlow]
    apply onRaw_eq
    intro j; exact ih {r with b := some j}
  | rows _ _ _ ih =>
    rw [execute,emitFlow]
    apply onRows_eq
    intro t; exact ih {r with t := t}
  | inner _ _ _ ih =>
    rw [execute,emitFlow]
    apply onRows_eq
    intro t; exact ih {r with u := t}
  | compare _ _ => exact ask_eq P r _ _

def launch (P : Port F) (b : Engine) (p : Program) :=
  execute P b ⟨none,none,none,none,none,none⟩ p

theorem launch_eq (P : Port F) (b : Engine) (p : Program) :
    launch P b p = scanProgram F b p := by
  rw [launch,execute_eq]; rfl

variable {G : Book E}

theorem run_spec (hn : ∀ i, 1 ≤ n i) (P : Port G) (b : Engine) (p : Program) :
    ((∃ s, (launch P b p s).1 = true) ↔ accepts E p b) ∧
    (accepts E p b → ∃ t : List (Letter (screen n) b),
      t.length ≤ block (screen n) b * (P.bits.length+4)^rank p ∧
      ∀ s, launch P b p (t++s) = (true,s)) := by
  have hh : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound G
  rw [launch_eq]
  obtain ⟨h,g⟩ := letters_spec hn G b p
  refine ⟨h,fun ha => ?_⟩
  obtain ⟨t,ht,hr⟩ := g ha
  exact ⟨t,ht.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hh _) _)),hr⟩

end Grid.Physical.Wire
