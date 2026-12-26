import Grid.NumericCost

/-! A single dispatch table for the two sign limits, including zero.
The choice of program depends only on the two limits and the requested
class. The general mode checks a negative certificate. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}

open SignedMono
open Complexity (Mode)

abbrev Method := Sum Polarity Signed.Case

def mode : Method → Engine
  | .inl _ => .plain
  | .inr c => Scan.Case.engine c

def searchAt : Method → Mode → Program
  | .inl p => monoSearch p
  | .inr c => recognize c

def invAt : Method → Program
  | .inl p => monoInvariant p
  | .inr c => invariant c

def dictAt : Method → Program
  | .inl p => .both rejectsBlank (monoInvariant p)
  | .inr c => dictionary c

def allowed (l : List (Raw (Fin d) B)) : Method → Prop
  | .inl p => OneSign p (prune (input l))
  | .inr c => c.width (prune (input l))

def signedMethod : ℕ → ℕ → Method
  | 0, _ => .inl .negative
  | _+1, 0 => .inl .positive
  | 1, 1 => .inr .two
  | _+2, 1 => .inr (.horn .horn)
  | 1, _+2 => .inr (.horn .dualHorn)
  | _+2, _+2 => .inr .general

def Signs (l : List (Raw (Fin d) B)) (p q : ℕ) :=
  ∀ t ∈ prune (input l), t.pos.card ≤ p ∧ t.neg.card ≤ q

theorem signs_allowed {p q : ℕ} (h : Signs l p q) : allowed l (signedMethod p q) := by
  match p, q with
  | 0, _ => exact fun t ht => card_eq_zero.mp (Nat.eq_zero_of_le_zero (h t ht).1)
  | 1, 0 | _+2, 0 => exact fun t ht => card_eq_zero.mp (Nat.eq_zero_of_le_zero (h t ht).2)
  | 1, 1 => exact fun t ht => Nat.add_le_add (h t ht).1 (h t ht).2
  | _+2, 1 => exact fun t ht => (h t ht).2
  | 1, _+2 => exact fun t ht => (h t ht).1
  | _+2, _+2 => exact True.intro

def AllFive (F : Book E) (m : Method) :=
  let X := screen n
  let Y := models X (input l)
  (∀ a, Checks F (mode m) (searchAt m a) (Y ∈ Recognition.family n a)) ∧
    Checks F (mode m) (invAt m) (White.Closed X Y) ∧
    Checks F (mode m) (dictAt m) (Grid.Dictionary X Y)

theorem all_methods (hn : ∀ i, 1 ≤ n i) (F : Book E) {m : Method} (h : allowed l m) :
    AllFive F m := by
  cases m with
  | inl p =>
    obtain ⟨ha,hb,hc⟩ := one_sign_list E (p:=p) h
    exact ⟨fun a => plain_checks hn F _ (ha a),plain_checks hn F _ hb,plain_checks hn F _ hc⟩
  | inr c =>
    obtain ⟨ha,hb,hc⟩ := mixed_list E (k:=c) h
    exact ⟨fun a => checks_of hn F _ _ (ha a),checks_of hn F _ _ hb,checks_of hn F _ _ hc⟩

theorem signed_upper (hn : ∀ i, 1 ≤ n i) (F : Book E) {p q : ℕ} (h : Signs l p q) :
    AllFive F (signedMethod p q) :=
  all_methods hn F (signs_allowed h)

theorem width_upper (hn : ∀ i, 1 ≤ n i) (F : Book E) :
    (AtMost (prune (input l)) 2 → AllFive F (.inr .two)) ∧
      AllFive F (.inr .general) ∧
      Checks F .plain figureProgram (IsFigure (screen n) (models (screen n) (input l))) :=
  ⟨fun h => all_methods hn F h,all_methods hn F True.intro,plain_checks hn F _ (figure_list E)⟩

end Grid.Physical
