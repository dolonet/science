import WideGrid
import SingleCost

namespace Andreev.Bit

open DG285.Plane Andreev.Lines DG285.Membership.FieldInput Andreev.Unroll

attribute [local instance] GridInput.fieldFin

/-- All rows of the intermediate field, with a uniform cost for both maps. -/
theorem GridInput.allRows {I : Type*} (i : I → GridInput)
    (gap : ∀ j, (i j).P^2 ≤ Q (i j).f - (i j).k) :
    ∃ w : ∀ j, (i j).Table, SingleCost (fun j => (i j).word) (fun j => (i j).number) w ∧
      (∀ j v b, ((w j).symbols v b).card = 1) ∧
      ∀ j, ∃ (F : Type) (_ : Field F) (_ : Fintype F)
        (t : Tower F (AdjoinRoot (i j).f)) (u : Scheme F (i j).s)
        (g : KeptGrid t u (i j).k),
        Fintype.card F = (i j).P ∧ g.U = rows t ∧ GridSpec g (i j).padded (w j) := by
  classical
  obtain ⟨F,field,fin,f,t,u,g,h,card,all⟩ := prepareFull i gap
  letI : ∀ j, Field (F j) := field
  letI : ∀ j, Fintype (F j) := fin
  choose w hw using fun j => (g j).spec (i j).padded (by rw [card]; exact (i j).big)
    (i j).c.accepted (grid_pad_accepted (i j).c (i j).hs (i j).hm)
  have env := WordTime.self (fun j => (i j).word)
  have gates := GridInput.gates.pull i env
  have time : SingleTime (fun j => (i j).word) (fun j => (i j).number) w := by
    refine ⟨h.output gates hw,?_⟩
    let B := SingleAccept (fun j => (i j).c.accepted)
    let r := fun e : B => e.1
    have self := WordTime.self (fun e : B => wordPair (i e.1).word (List.ofFn e.2.val))
    exact (h.pull r self.left).forward (gates.pull r self.left) (fun e => hw e.1)
      (fun e => by rw [card]; exact (i e.1).big)
      (fun e => by rw [card_residue]; exact (i e.1).below) (fun e => e.2) self.right
  refine ⟨w,time.cost (GridInput.field_time.pull i env)
    (circuitWord_inputCount_time (C := fun j => (i j).c) env.left) h.cap
    (fun j => (i j).inputs_le) (fun j => (i j).below) (c := 21)
    (fun j => (i j).word_length),?_,fun j => ⟨_,_,_,t j,u j,g j,card j,all j,hw j⟩⟩
  intro j v b
  have eq : (w j).symbols v b = {gridSymbol (g j) (i j).padded v b} := by
    ext y
    rw [Finset.mem_singleton]
    exact (hw j).label v b y
  rw [eq, Finset.card_singleton]

#print axioms GridInput.allRows

end Andreev.Bit
