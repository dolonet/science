import InputSource
import Compiler

namespace Andreev.Bit

open Andreev.Unroll Andreev.Network Andreev.Network.Native

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)} {j : ∀ i, Fin (m i)}
  {U : I → Type} {d : ∀ i, Numbering (U i)}
  {const : ∀ i, Bool → U i} {inp : ∀ i, Fin (n i) → U i} {prev : ∀ i, Fin (m i) → U i}

def sourcePorts {p q : ℕ} {T : Type} (c : RawCircuit p q) (j : Fin q)
    (k : Bool → T) (a : Fin p → T) (v : Fin q → T) : Ports T :=
  nodePorts (c.node j) k a (fun t => v (DG285.Grid.predecessor j t))

structure PortTime (x : I → List A) (d : ∀ i, Numbering (U i))
    (p : ∀ i, Ports (U i)) : Prop where
  left : ValueTime x d (fun i => (p i).left)
  right : ValueTime x d (fun i => (p i).right)
  table : ∀ a b, ValueTime x d (fun i => (p i).table a b)

theorem PortTime.pull {J : Type*} {B : Type} {y : J → List B} {p : ∀ i, Ports (U i)}
    (h : PortTime x d p) (s : J → I) (env : WordTime y (fun j => x (s j))) :
    PortTime y (fun a => d (s a)) (fun a => p (s a)) :=
  ⟨h.left.pull s env,h.right.pull s env,fun a b => (h.table a b).pull s env⟩

private theorem left_eq {p q : ℕ} {T : Type} (c : RawCircuit p q) (j : Fin q)
    (k : Bool → T) (a : Fin p → T) (v : Fin q → T) :
    (sourcePorts c j k a v).left =
      if usesLeft (gateTag (c.node j)) then v (leftAddress c j) else k false := by
  unfold sourcePorts leftAddress
  cases c.node j <;> rfl

private theorem right_eq {p q : ℕ} {T : Type} (c : RawCircuit p q) (j : Fin q)
    (k : Bool → T) (a : Fin p → T) (v : Fin q → T) :
    (sourcePorts c j k a v).right =
      if usesRight (gateTag (c.node j)) then v (rightAddress c j) else k false := by
  unfold sourcePorts rightAddress
  cases c.node j <;> rfl

private theorem table_eq {p q : ℕ} {T : Type} (c : RawCircuit p q) (j : Fin q)
    (k : Bool → T) (t : Fin p → T) (v : Fin q → T) (a b : Bool)
    (h : gateTag (c.node j) ≠ .inl ()) :
    (sourcePorts c j k t v).table a b = k (gateBit a b (gateTag (c.node j))) := by
  unfold sourcePorts
  cases he : c.node j <;> cases a <;> cases b <;> first | rfl | exact (h (by rw [he]; rfl)).elim

theorem WordTime.sourcePortsTime (h : WordTime x (fun i => circuitWord (C i)))
    (pos : WordTime x (fun i => marks (j i).val)) (sz : SizeTime x d)
    (fixed : ∀ b, ValueTime x d (fun i => const i b))
    (inputs : MapTime x (fun i => Numbering.fin (n i)) d inp)
    (values : MapTime x (fun i => Numbering.fin (m i)) d prev) :
    PortTime x d (fun i => sourcePorts (C i) (j i) (const i) (inp i) (prev i)) := by
  have tag := circuitWord_tag_time h j pos
  constructor
  · have use := tag.trans (WordTime.symbol _ (fun u => [usesLeft u]))
    have idx := circuitWord_leftAddress_time h j pos
    simp only [left_eq]
    exact ValueTime.cond use (values.apply sz (a := fun i => leftAddress (C i) (j i)) idx) (fixed false)
  · have use := tag.trans (WordTime.symbol _ (fun u => [usesRight u]))
    have idx := circuitWord_rightAddress_time h j pos
    simp only [right_eq]
    exact ValueTime.cond use (values.apply sz (a := fun i => rightAddress (C i) (j i)) idx) (fixed false)
  · intro a b
    have test := tag.trans (WordTime.symbol _ (fun u => [truthBit (u = .inl ())]))
    refine test.truthCases ?_ ?_
    · let J := {i // gateTag ((C i).node (j i)) = .inl ()}
      let s : J → I := Subtype.val
      choose t ht using fun z : J => input_of_tag (C (s z)) (j (s z)) z.property
      have idx := (h.reindex s).inputSource (pos.reindex s) ht
      have env := WordTime.self (fun z => x (s z))
      refine ((inputs.pull s env).apply (sz.pull s env) idx).congr (fun _ => rfl) ?_
      intro z
      simp only [sourcePorts, ht z, s, nodePorts]
    · let J := {i // gateTag ((C i).node (j i)) ≠ .inl ()}
      let s : J → I := Subtype.val
      have bit := (tag.reindex s).trans (WordTime.symbol _ (fun u => [gateBit a b u]))
      refine bit.finiteCases ?_
      intro v
      refine ((fixed v).reindex (fun z => z.val.val)).congr (fun _ => rfl) ?_
      intro z
      simp only [table_eq _ _ _ _ _ a b z.val.property, z.property]

#print axioms sourcePorts
#print axioms PortTime
#print axioms PortTime.pull
#print axioms WordTime.sourcePortsTime

end Andreev.Bit
