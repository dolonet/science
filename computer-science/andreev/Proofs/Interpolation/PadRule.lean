import RootRules

namespace Andreev.Bit

/-- The initial rule copies the output. Each subsequent rule checks one pad flag. -/
def padRule {s d : ℕ} (u : RootProgram s) (big : 2*s < 2^d)
    (a : Fin (s+1)) : RootRule s d (2*portWidth d + a.val) :=
  Fin.cases
    { wire := fun _ => .inr (.inr (.inr (.inl (rootOutput big))))
      table := fun b => b false
      earlier := by
        intro b w eq
        cases eq
        have h := (rootOutput big).isLt
        change 2*(rootOutput big).val + 1 < 2*portWidth d + 0
        omega }
    (fun i =>
      { wire := fun b => if b then .inl i else .inr (.inr (.inr (.inr i.castSucc)))
        table := fun b => b false && (!(u.pad i) || !(xor (b true) (u.flip i)))
        earlier := by
          intro b w eq
          cases b
          · cases eq
            change 2*portWidth d + i.val < 2*portWidth d + (i.val + 1)
            omega
          · cases eq })
    a

/-- A chain of conjunction gates accepts exactly when its input and every test do. -/
theorem boolChain_iff {s : ℕ} (f : Fin (s+1) → Bool) (test : Fin s → Bool)
    (start : Bool) (init : f 0 = start)
    (step : ∀ i, f i.succ = (f i.castSucc && test i)) :
    f (Fin.last s) = true ↔ start = true ∧ ∀ i, test i = true := by
  induction s generalizing start with
  | zero =>
    rw [show Fin.last 0 = 0 from rfl, init]
    simp
  | succ s ih =>
    let tail : Fin (s+1) → Bool := fun i => f i.succ
    let tailTest : Fin s → Bool := fun i => test i.succ
    have tailStep (i : Fin s) : tail i.succ = (tail i.castSucc && tailTest i) := by
      exact step i.succ
    have h := ih tail tailTest (f (0 : Fin (s+1)).succ) rfl tailStep
    change f (Fin.last s).succ = true ↔
      f (0 : Fin (s+1)).succ = true ∧ ∀ i : Fin s, test i.succ = true at h
    rw [show Fin.last (s+1) = (Fin.last s).succ from rfl, h, step 0]
    rw [show (0 : Fin (s+1)).castSucc = 0 from rfl, init]
    simp only [Bool.and_eq_true, Fin.forall_fin_succ, and_assoc]

theorem padRule_iff {s d : ℕ} (u : RootProgram s) (big : 2*s < 2^d)
    (x : Fin s → Bool) (z : RootVertex s d → Bool)
    (eq : ∀ a, rootA z a = (padRule u big a).run x z) :
    rootA z (Fin.last s) = true ↔
      rootS z (rootOutput big) = true ∧ ∀ a, u.pad a = true → u.read x a = false := by
  let test : Fin s → Bool := fun i => !(u.pad i) || !(u.read x i)
  have init : rootA z 0 = rootS z (rootOutput big) := eq 0
  have step (i : Fin s) : rootA z i.succ = (rootA z i.castSucc && test i) := eq i.succ
  rw [boolChain_iff (rootA z) test (rootS z (rootOutput big)) init step]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  dsimp only [test]
  cases u.pad i <;> cases u.read x i <;> decide

#print axioms padRule
#print axioms boolChain_iff
#print axioms padRule_iff

end Andreev.Bit
