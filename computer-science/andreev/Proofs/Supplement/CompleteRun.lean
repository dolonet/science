import PairRun
import TourStart
import TourSteps

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts

variable {d n M : ℕ}

theorem incidence_injective {root : Fin M} : Function.Injective (tourIncidence (root := root)) := by
  intro t r e
  apply Subtype.ext
  apply Equiv.ext
  intro u
  have h := congrFun (congrFun e u) (r.val u)
  simpa [tourIncidence] using h

theorem pass_iff (hd : 0 < d) (fit : n+1 < 2^d) (path : Fin (n+1) ↪ Position d)
    (root : Fin (n+1)) (z : Fin (n+1) → Fin (n+1) → Bool) (x : Sheet d) :
    Pass hd fit path root z x ↔
      ∃ t : Tours root, z = tourIncidence t ∧ x = course path (visitOrder t) := by
  constructor
  · rintro ⟨start, steps, ends⟩
    obtain ⟨v,hv,init⟩ := (starts_iff fit path root _).mp start
    have hx : x = course path v := (steps_iff hd (inputPair path v) x init).mp steps
    rw [hx] at ends
    obtain ⟨t,⟨he,hz⟩,_⟩ := (ends_iff hd fit path root v z).mp ⟨hv,ends⟩
    exact ⟨t,hz,by rw [hx,he]⟩
  · rintro ⟨t,rfl,rfl⟩
    have init : ∀ i : Position d, course path (visitOrder t) 0 i =
        inputPair path (visitOrder t) i.val := fun _ => rfl
    refine ⟨(starts_iff fit path root _).mpr ⟨_,visit_begins t,init⟩,
      (steps_iff hd _ _ init).mpr rfl, ?_⟩
    apply ((ends_iff hd fit path root (visitOrder t) (tourIncidence t)).mpr ?_).2
    have one := (visit_recovery root (visitOrder t)).mp ⟨visit_begins t,(visitOrder t).bijective⟩
    exact ⟨t,⟨rfl,rfl⟩,fun _ e => one.unique e.1 rfl⟩

#print axioms incidence_injective
#print axioms pass_iff

end Andreev.ShortTour
