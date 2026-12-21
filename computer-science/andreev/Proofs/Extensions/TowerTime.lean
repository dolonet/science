import GridFixed
import FieldArithmetic
import ScoreTime

namespace Andreev.Bit

open DG285.Plane

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
  {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}

structure TowerTime (x : I → List A) (f : ∀ i, Numbering (F i)) (z : ∀ i, Numbering (K i))
    (t : ∀ i, Tower (F i) (K i)) : Prop where
  field : FieldTime x z
  base : SizeTime x f
  emb : MapTime x f z (fun i a => (t i).emb a)
  omega : ValueTime x z (fun i => (t i).ω)
  gamma : ValueTime x z (fun i => (t i).γ)

variable [Fintype A]

theorem TowerTime.pull (h : TowerTime x f z t) (s : J → I) (env : WordTime y (fun j => x (s j))) :
    TowerTime y (fun j => f (s j)) (fun j => z (s j)) (fun j => t (s j)) :=
  ⟨h.field.pull s env, h.base.pull s env, h.emb.pull s env, h.omega.pull s env, h.gamma.pull s env⟩

theorem TowerTime.pt (h : TowerTime x f z t) {a b : ∀ i, F i}
    (ha : ValueTime x f a) (hb : ValueTime x f b) :
    ValueTime x z (fun i => (t i).pt (a i) (b i)) :=
  h.field.add (h.emb.apply h.field.size ha) (h.field.mul h.omega (h.emb.apply h.field.size hb))

theorem TowerTime.pair (h : TowerTime x f z t) {a b : ∀ i, F i}
    (ha : ValueTime x f a) (hb : ValueTime x f b) :
    ValueTime x z (fun i => (t i).pair (a i) (b i)) :=
  h.field.add (h.emb.apply h.field.size ha) (h.field.mul h.gamma (h.emb.apply h.field.size hb))

theorem TowerTime.sigma (h : TowerTime x f z t) {a : ∀ i, K i} (ha : ValueTime x z a) :
    ValueTime x z (fun i => (t i).σ (a i)) := by
  simpa only [Tower.pow] using h.field.pow ha h.base.order

theorem TowerTime.addresses (h : TowerTime x f z t) :
    MapTime x (fun i => (f i).prod (f i)) z (fun i x => addr (t i) x) := by
  refine MapTime.build _ (h.base.prod h.base) h.field.size ?_
  intro J B _ w s a env ha
  have g := h.pull s env
  exact g.pt (ha.fst g.base) (ha.snd g.base)

#print axioms TowerTime
#print axioms TowerTime.pull
#print axioms TowerTime.pt
#print axioms TowerTime.pair
#print axioms TowerTime.sigma
#print axioms TowerTime.addresses

end Andreev.Bit
