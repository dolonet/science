import SettingsTime
import TimedSweep
import ShiftTime
import TwoReadings

namespace Andreev.Bit

open Andreev.Two Finset

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}
  {w : ∀ i, X i → J i → F i}

theorem GeometryTime.settings (h : GeometryTime x e j f k g)
    (hw : MatrixTime x e j f w) :
    ∃ s : ∀ i, Settings (q i) (X i) (J i), SettingsTime x j f k s ∧
      ∀ i, (s i).Implements (g i) (neighbors (u i) (r i) (w i)) := by
  obtain ⟨α,ha,good⟩ := h.field.shift
  obtain ⟨v,hv,cross⟩ := h.sweep ha (fun i => (good i).2.1) (fun i => (good i).2.2) ha hw
  obtain ⟨z,hz,plain⟩ := h.compensate hv
  let d := fun i (p : J i × Batch (X i)) => (g i).pairDirection (α i) p.1 p.2
  have hd : MapTime x (fun i => pairNumber (X i) (j i)) k d := by
    refine MapTime.build _ (h.js.prod h.xs.batch) h.field.ext.size ?_
    intro T B _ y a p env hp
    have H := h.pull a env
    exact (H.pairDirection (ha.pull a env) (hp.fst H.xs.batch)).apply
      H.field.ext.size (hp.snd H.xs.batch)
  let s := fun i => (⟨α i, (good i).2.1, d i,
    fun p => (g i).pairDirection_ne (good i).1 p.1 p.2,v i,z i⟩ : Settings (q i) (X i) (J i))
  refine ⟨s,⟨ha,hd,hv,hz⟩,?_⟩
  intro i
  refine (s i).implements_of_entries (g i) (A := target (u i) (r i) (w i)) ?_ (fun _ _ => rfl)
  intro a b
  have cancel : (∑ l, (s i).directTerm (g i) a b l) +
      (∑ p, algebraMap (F i) (K i) ((s i).localTerm (g i) a b p)) = 0 :=
    ((g i).plain_iff (v i) (z i)).mp (plain i) a b
  have realize (m : J i) : (∑ l, (s i).crossTerm (g i) a b (m,l)) =
      if (r i m).act (u i a) = u i b then w i a m else 0 :=
    ((g i).cross_iff (α i) (α i) (w i) m (fun l => v i (m,l))).mp (cross i m) a b
  unfold Settings.entry
  simp only [map_add,sum_add_distrib]
  rw [← add_assoc,cancel,zero_add,← map_sum,Fintype.sum_prod_type]
  simp only [realize,target]

#print axioms GeometryTime.settings

end Andreev.Bit
