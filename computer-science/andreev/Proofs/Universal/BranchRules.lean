import TruthLoops
import ReturnRuleTime
import SendRuleTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {r : ∀ i, SiteRecord (d i)}
  {y : ∀ i, SiteView (d i)}

theorem SiteTime.allNodes (t : SiteTime x s d a r y) :
    WordTime x (fun i => [truthBit (∀ (h : ℕ) (ht : h+1 ≤ d i)
      (v : ℕ) (vt : v < 2^(d i-(h+1))) (j : Fin (portWidth (h+1))),
      (atLane ht vt j).cell = a i → Andreev.Bit.nodeRule (r i) (y i) ht vt j)]) := by
  refine WordTime.forallBelow _ t.layout.depth ?_
  intro J B _ w f h ht env hs
  have u := t.pull f env
  have level := hs.add (WordTime.fixed w (marks 1))
  refine WordTime.forallBelow _ (u.layout.pathCount ht level) ?_
  intro K C _ z g v vt env' vs
  have u' := u.pull g env'
  have level' := env'.trans (level.reindex g)
  refine WordTime.forallIndex (e := fun k => Numbering.fin (portWidth (h (g k) + 1))) _ (u'.layout.portCount (fun k => ht (g k)) level') ?_
  intro L D _ zz p j env'' js
  have u'' := u'.pull p env''
  have hs' := env''.trans ((env'.trans (hs.reindex g)).reindex p)
  have vs' := env''.trans (vs.reindex p)
  exact WordTime.implies
    (u''.here (u''.layout.atPort (fun l => ht (g (p l))) (fun l => vt (p l))
      (env''.trans (level'.reindex p)) vs' js))
    (u''.nodeRule (fun l => ht (g (p l))) (fun l => vt (p l)) hs' vs' js)

theorem SiteTime.allSends (t : SiteTime x s d a r y) :
    WordTime x (fun i => [truthBit (∀ (h : ℕ) (ht : h+1 ≤ d i)
      (v : ℕ) (vt : v < 2^(d i-(h+1))) (b : Bool) (j : Fin (portWidth h)),
      (parentPort ht vt b j).cell = a i → Andreev.Bit.sendRule (r i) (y i) ht vt b j)]) := by
  refine WordTime.forallBelow _ t.layout.depth ?_
  intro J B _ w f h ht env hs
  have u := t.pull f env
  have level := hs.add (WordTime.fixed w (marks 1))
  refine WordTime.forallBelow _ (u.layout.pathCount ht level) ?_
  intro K C _ z g v vt env' vs
  have u' := u.pull g env'
  have hs' := env'.trans (hs.reindex g)
  refine WordTime.forallBool _ (fun b => ?_)
  refine WordTime.forallIndex (e := fun k => Numbering.fin (portWidth (h (g k)))) _
    (u'.layout.portCount (fun k => Nat.le_of_succ_le (ht (g k))) hs') ?_
  intro L D _ zz p j env'' js
  have u'' := u'.pull p env''
  have hs'' := env''.trans (hs'.reindex p)
  have vs' := env''.trans (vs.reindex p)
  exact WordTime.implies
    (u''.here (u''.layout.parentPort (fun l => ht (g (p l))) (fun l => vt (p l))
      hs'' vs' js b))
    (u''.sendRule (fun l => ht (g (p l))) (fun l => vt (p l)) hs'' vs' js b)

#print axioms Andreev.Bit.SiteTime.allNodes
#print axioms Andreev.Bit.SiteTime.allSends

end Andreev.Bit
