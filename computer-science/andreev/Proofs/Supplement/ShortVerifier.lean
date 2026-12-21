import RunEquiv
import ShortParameters
import BudgetSquare
import ExactCompile

namespace Andreev.ShortTour

open Andreev.Direct Andreev.Cuts Andreev.Network

theorem quadratic_verifier (n : ℕ) (root : Fin (n+1)) :
    ∃ (d B a s : ℕ) (c : RawCircuit a s),
      s ≤ 100000000000 * (n+1)^2 ∧
      ∃ (e : BitSite (n+1) d B ≃ Fin a) (f : {x // c.accepted x} ≃ Tours root),
        ∀ (x : {x // c.accepted x}) i j, x.val (e (.inl (i,j))) = tourIncidence (f x) i j := by
  obtain ⟨d,B,hd,hB,b,base,fit,cap⟩ := short_parameters (n+1) (by omega)
  let path : Fin (n+1) ↪ Position d :=
    ⟨Fin.castLE fit.le, fun _ _ e => Fin.ext (congrArg (fun z : Position d => z.val) e)⟩
  let e := Fintype.equivFin (BitSite (n+1) d B)
  obtain ⟨g,read⟩ := run_equiv hd base fit path root
  obtain ⟨s,c,sz,f,hf⟩ := exact_compile (check_run hd base fit path root) e g
  refine ⟨d,B,_,s,c,sz.trans ?_,e,f,?_⟩
  · have card : Fintype.card (BitSite (n+1) d B) = (n+1)*(n+1) + slotCount d * B := by
      simp only [BitSite, Edges, Flags, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, slotCount]
    rw [card]
    exact verifier_square (by omega) hB b base cap
  · intro x i j
    exact (congrFun (hf x) (.inl (i,j))).symm.trans (read (f x) i j)

#print axioms quadratic_verifier

end Andreev.ShortTour
