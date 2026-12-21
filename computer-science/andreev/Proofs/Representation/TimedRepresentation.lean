import LargeGraph
import ListTime
import InverseMachine

namespace Andreev.Bit

open Andreev.Network Andreev.Network.Native DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

theorem BuildInput.below (i : BuildInput) : i.k < Q i.f := by
  have hc : Fintype.card (AdjoinRoot i.f) = Q i.f := card_residue i.f i.monic
  have pos := Fintype.one_lt_card (α := AdjoinRoot i.f)
  have := i.upper
  omega

def BuildInput.descriptor (i : BuildInput) (w : i.Table) : PresentedRead :=
  ⟨i.p, i.f, i.monic, i.k, i.n, i.c.accepted, w, i.below⟩

noncomputable def BuildInput.listBits (i : BuildInput) (w : i.Table) (b : Bool) :
    List Bool := List.ofFn (fun j : Fin (i.n * Q i.f) =>
  let t := finProdFinEquiv.symm j
  truthBit (index i.f i.monic t.2 ∈ w.symbols t.1 b))

variable {I : Type*}

abbrev Accepting (s : I → BuildInput) := (i : I) × {b // (s i).c.accepted b}

/-- One choice of the table supports all outputs on the same input word. -/
structure RepresentationTime (s : I → BuildInput) (w : ∀ i, (s i).Table) : Prop where
  cells : WordTime (fun i => (s i).word)
    (fun i => List.ofFn (entries (index (s i).f (s i).monic) (w i)))
  addresses : WordTime (fun i => (s i).word)
    (fun i => numericTable ((s i).descriptor (w i)).spec.addr)
  lists : ∀ b : Bool, WordTime (fun i => (s i).word) (fun i => (s i).listBits (w i) b)
  forward : WordTime
    (fun z : Accepting s => wordPair (s z.1).word (List.ofFn z.2.val))
    (fun z => bitTape (index (s z.1).f (s z.1).monic) (forwardPoly (w z.1) z.2))

theorem BuildInput.recoverValues {A : Type} [Fintype A] {x : I → List A}
    (s : I → BuildInput) (P : ∀ i, Andreev.Projection.BoundedPolynomial (AdjoinRoot (s i).f) (s i).k)
    (env : WordTime x (fun i => (s i).word))
    (h : MapTime x (fun i => (s i).number) (fun i => (s i).number)
      (fun i a => (P i).val.eval a)) :
    WordTime x (fun i => bitTape (index (s i).f (s i).monic) (P i)) := by
  have bound (i : I) : (s i).k < Fintype.card (AdjoinRoot (s i).f) := by
    rw [card_residue (s i).f (s i).monic]
    exact (s i).below
  have field := BuildInput.field_time.pull s env
  have cap := env.trans (BuildInput.capTime.reindex s)
  have result := (field.values_iff (P := P) cap bound).mp h
  simpa only [BuildInput.number, Numbering.ofEquiv] using result

#print axioms BuildInput.recoverValues

theorem BuildInput.ConstructGraph.representation {s : I → BuildInput}
    (h : BuildInput.ConstructGraph s) :
    ∃ w : ∀ i, (s i).Table, RepresentationTime s w := by
  obtain ⟨r, hr⟩ := h
  choose w addresses cells lists encode using fun i => (r i).readable
  have env := WordTime.self (fun i => (s i).word)
  have field := BuildInput.field_time.pull s env
  have graph := BuildInput.graphTime.pull s env
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · refine WordTime.congr hr.cells (fun _ => rfl) ?_
    intro i
    apply congrArg (@List.ofFn Bool (Q (s i).f * Q (s i).f))
    funext j
    simp only [entries, cells]
    rfl
  · refine WordTime.congr hr.address (fun _ => rfl) ?_
    intro i
    apply congrArg (@numericTable (s i).n (Q (s i).f))
    funext j
    simp only [BuildInput.descriptor, PresentedRead.spec, ReadSpec.addr, addresses]
    rfl
  · intro b
    refine WordTime.congr (hr.symbols graph.inputs field.size b) (fun _ => rfl) ?_
    intro i
    simp only [BuildInput.listBits, lists]
    rfl
  · let arg (z : Accepting s) := wordPair (s z.1).word (List.ofFn z.2.val)
    have self := WordTime.self arg
    have old := self.left
    have colored := WordTime.circuitColor (C := fun z : Accepting s => (s z.1).c)
      (a := fun z => z.2) old.left self.right
    have vals := hr.forward (Accepting s) Sigma.fst
      (fun z => (graphEquiv (s z.1).c).symm z.2) old colored
    refine BuildInput.recoverValues (I := Accepting s) (x := arg)
      (fun z => s z.1) (fun z => forwardPoly (w z.1) z.2) old ?_
    simp only [encode]
    exact vals

theorem large_representation :
    ∃ w : ∀ i : {i : BuildInput // 5 ≤ i.p}, i.val.Table,
      RepresentationTime Subtype.val w :=
  (BuildInput.largeGraph (fun i : {i : BuildInput // 5 ≤ i.p} => i.val)
    (fun i => i.property)).representation

#print axioms BuildInput.below
#print axioms BuildInput.descriptor
#print axioms BuildInput.listBits
#print axioms RepresentationTime
#print axioms BuildInput.ConstructGraph.representation
#print axioms large_representation

end Andreev.Bit
