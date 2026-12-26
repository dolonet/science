import Grid.FixedMatchingTest

namespace Grid.FixedMatching
open MatchCost FiniteProgram FiniteProgram.Realized
variable {α β : Type} [Data α] [Data β]

open BudgetRun
variable {u : α → List ℕ} {k n j : α → ℕ} {x y : α → RawLiteral} {cs : α → List RawClause}

theorem port_code (hu : Realized u) (hk : Realized k) (hj : Realized j) :
    Realized (fun z => port (u z) (k z) (j z)) :=
  ((hu.get (hj.div (hk.add (const 1)))).orDefault (const 0)).pair (hj.mod (hk.add (const 1)))

theorem side_code (hu : Realized u) (hk : Realized k) (hn : Realized n) (hj : Realized j) :
    Realized (fun z => side (u z) (k z) (n z) (j z)) := by
  let d := hj.sub hn
  apply (((hj.add (const 1)).le hn).branch ((const 0).pair (port_code hu hk hj))
    (((d.add (const 1)).le hk).branch ((const 1).pair (d.pair (const 0)))
      ((const 2).pair ((d.sub hk).pair (const 0))))).congr
  intro z; simp only [side,decide_eq_true_eq,Nat.succ_le_iff]

theorem token_code (hu : Realized u) (hk : Realized k) (hj : Realized j) :
    Realized (fun z => token (u z) (k z) (j z)) :=
  (port_code hu hk (hj.div (const 2))).pair ((hj.mod (const 2)).eqNum (const 1))

theorem same_code (hx : Realized x) (hy : Realized y) :
    Realized (fun z => same (x z) (y z)) :=
  (hx.left.eqNum hy.left).and (hx.right.branch hy.right hy.right.not)

theorem present_code (hc : Realized cs) (hj : Realized j) (hx : Realized x) :
    Realized (fun z => present (cs z) (j z) (x z)) := by
  have hh : Realized (fun z : α × RawClause => appears (x z.1) z.2) :=
    ((same_code (hx.comp fst) snd.left).or (same_code (hx.comp fst) snd.right.left)).or
      (same_code (hx.comp fst) snd.right.right)
  apply ((hc.get hj).casesOpt (const false) hh).congr
  intro z; unfold present; cases (cs z).get? (j z) <;> rfl

theorem step_code {p : α → Bool} (hk : Realized k) (hp : Realized p) (hj : Realized j) :
    Realized (fun z => ringStepRaw (k z) (p z) (j z)) := by
  apply (hp.branch ((hj.eqNum hk).branch (const 0) (hj.add (const 1))) hj).congr
  intro z; simp only [ringStepRaw,decide_eq_true_eq]

theorem accept_code {a b : α → Label} {v : α → Marked} (hc : Realized cs)
    (ha : Realized a) (hb : Realized b) (hv : Realized v) :
    Realized (fun z => accept (cs z) (a z) (b z) (v z)) := by
  have he := ha.right.left.eqNum hb.right.left
  have h0 := ((he.and (ha.right.left.eqNum hv.left.left)).and
    (ha.right.right.eqNum hv.left.right)).and
    (hb.right.right.eqNum (step_code hc.len hv.right.not ha.right.right))
  have h1 := (he.and (ha.right.left.eqNum hv.left.right)).and
    (present_code hc ha.right.left (hv.left.left.pair hv.right))
  apply ((ha.left.eqNum hb.left).and ((ha.left.eqNum (const 0)).branch h0
    ((ha.left.eqNum (const 1)).branch h1 he))).congr
  intro z; simp only [accept,decide_eq_true_eq]

theorem test_code {t : α → Label} (hc : Realized cs) (ht : Realized t) :
    Realized (fun z => test (cs z) (t z)) :=
  accept_code hc (side_code (ids_code hc) hc.len (ports_code hc).val ht.left)
    (side_code (ids_code hc) hc.len (ports_code hc).val ht.right.left)
    (token_code (ids_code hc) hc.len ht.right.right)

end Grid.FixedMatching
