import ImageNum
import OrbitTime

namespace Andreev.Bit

open Andreev.Routing (orb orb_eq)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {a : ∀ i, K i}
  {F : ∀ i, Finset (Option (K i))} {f : ∀ i, Numbering ↥(F i)}

/-- Number the distinct orbits of the listed points and tabulate the orbit map
and the first listed representative of each orbit. -/
theorem FieldTime.orbitNumber (field : FieldTime x e) (ha : ValueTime x e a)
    (nz : ∀ i, a i ≠ 0) (n : SizeTime x f)
    (val : MapTime x f (fun i => (e i).option) (fun _ t => t.val)) :
    ∃ (d : ∀ i, Numbering ↥((F i).image (orb (a i))))
      (r : ∀ i, ↥((F i).image (orb (a i))) → ↥(F i)),
      SizeTime x d ∧
      MapTime x f d (fun i t => ⟨orb (a i) t.val, Finset.mem_image_of_mem _ t.property⟩) ∧
      MapTime x d f r ∧ ∀ i b, orb (a i) (r i b).val = b.val := by
  refine n.imageNumber (f := fun i => orb (a i)) ?_
  refine TestTime.build _ (n.prod n) ?_
  intro J B _ y s p env arg
  have fld := field.pull s env
  have width := n.pull s env
  have lookup := val.pull s env
  have left := lookup.apply fld.size.option (arg.fst width)
  have right := lookup.apply fld.size.option (arg.snd width)
  refine (fld.inOrb (ha.pull s env) right left).congr (fun _ => rfl) ?_
  intro j
  rw [orb_eq (nz (s j))]

#print axioms FieldTime.orbitNumber

end Andreev.Bit
