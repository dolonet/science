import CompleteRun
import FlagCheck

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts Andreev.VNP

variable {n d B : ℕ}

theorem run_equiv (hd : 0 < d) (base : B^4 = 2^d) (fit : n+1 < 2^d)
    (path : Fin (n+1) ↪ Position d) (root : Fin (n+1)) :
    ∃ e : {z // validRun (B := B) hd fit path root z} ≃ Tours root,
      ∀ t i j, (e.symm t).val (.inl (i,j)) = tourIncidence t i j := by
  choose w hw using fun t : Tours root =>
    unpack_full base (course path (visitOrder t)) (course_lt hd fit path (visitOrder t))
  let encode (t : Tours root) : BitSite (n+1) d B → Bool :=
    Sum.elim (fun p => tourIncidence t p.1 p.2) (stamps (w t))
  have ok (t : Tours root) : validRun hd fit path root (encode t) := by
    refine ⟨w t,rfl,?_⟩
    exact (pass_iff hd fit path root _ _).mpr ⟨t,rfl,hw t⟩
  let f (t : Tours root) : {z // validRun (B := B) hd fit path root z} := ⟨encode t,ok t⟩
  have inj : Function.Injective f := by
    intro t r e
    apply incidence_injective
    funext i j
    exact congrArg (fun z => z.val (.inl (i,j))) e
  have sur : Function.Surjective f := by
    rintro ⟨z,v,flags,run⟩
    obtain ⟨t,edges,table⟩ := (pass_iff hd fit path root _ _).mp run
    have e : v = w t := unpack_injective base (table.trans (hw t).symm)
    refine ⟨t, Subtype.ext ?_⟩
    funext i
    rcases i with ⟨i,j⟩|k
    · exact (congrFun (congrFun edges i) j).symm
    · subst v
      exact congrFun flags k
  exact ⟨(Equiv.ofBijective f ⟨inj,sur⟩).symm,fun _ _ _ => rfl⟩

#print axioms run_equiv

end Andreev.ShortTour
