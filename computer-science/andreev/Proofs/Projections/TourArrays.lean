import VisitRecovery
import TourProgram
import FirstPacket

namespace Andreev.Direct

open Andreev.Cuts

variable {F : Type} [Field F] [CharP F 2] {d M : ℕ}

noncomputable def tourArray (e : Fin (M+1) ↪ F) (hd : 0 < d) (p : Route d M)
    {root : Fin M} (t : Tours root) : Place d → F :=
  traceArray e hd (cityWord p.path (visitOrder t))

theorem tour_arrays (e : Fin (M+1) ↪ F) (root : Fin M) (hd : 0 < d) (size : M ≤ 2^d)
    (p : Route d M) :
    ∃ h : Tours root ≃ {f : Place d → F // tourPass e root hd p f},
      ∀ t, (h t).val = tourArray e hd p t := by
  have start (t : Tours root) :
      rowAt (tourArray e hd p t) ⟨0,by omega⟩ =
        initialPacket e (cityWord p.path (visitOrder t)) := rfl
  have good (t : Tours root) : tourPass e root hd p (tourArray e hd p t) :=
    (tour_pass _ _ _ _ _).mpr ⟨(first_packet _ _ _ _).mpr
      ⟨_,visit_begins t,start t⟩,
      ((tour_trace e hd size p (visitOrder t) _).mpr ⟨rfl,(visitOrder t).bijective⟩).2⟩
  let g (t : Tours root) : {f : Place d → F // tourPass e root hd p f} :=
    ⟨tourArray e hd p t,good t⟩
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩,fun _ => rfl⟩
  · intro t u heq
    have same : tourArray e hd p t = tourArray e hd p u := congrArg Subtype.val heq
    have hv : (visitOrder t : Fin M → Fin M) = visitOrder u := by
      funext i
      have at_i := congrFun same (firstSite p i)
      rw [first_at e p _ _ (start t), first_at e p _ _ (start u)] at at_i
      exact Fin.succ_injective _ (e.injective at_i)
    exact ((visit_recovery root (visitOrder t)).mp
      ⟨visit_begins t,(visitOrder t).bijective⟩).unique rfl hv
  · rintro ⟨f,h⟩
    obtain ⟨a,b⟩ := (tour_pass _ _ _ _ _).mp h
    obtain ⟨v,first,old⟩ := (first_packet _ _ _ _).mp a
    obtain ⟨eq,bij⟩ := (tour_trace e hd size p v f).mp ⟨old,b⟩
    obtain ⟨t,rfl,_⟩ := (visit_recovery root v).mp ⟨first,bij⟩
    exact ⟨t,Subtype.ext eq.symm⟩

#print axioms tour_arrays

end Andreev.Direct
