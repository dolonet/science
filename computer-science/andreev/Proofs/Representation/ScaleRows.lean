import GraphTable

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {z : ∀ i, Numbering (K i)} {t : ∀ i, Numbering (T i)} {addr : ∀ i, T i → K i}
  {read : ∀ i, T i → K i → Bool} {Z : ∀ i, Finset (K i)}

theorem FieldTime.scaledBits (f : FieldTime x z)
    (zeros : TestTime x z (fun i a => a ∈ Z i)) (st : SizeTime x t)
    (addresses : MapTime x t z addr)
    (bits : TestTime x (fun i => (t i).prod (z i)) (fun i p => read i p.1 p.2 = true)) :
    TestTime x (fun i => (t i).prod (z i))
      (fun i p => read i p.1 (p.2 / (Andreev.rootProduct (Z i)).eval (addr i p.1)) = true) := by
  refine TestTime.build _ (st.prod f.size) ?_
  intro J B _ w s p env hp
  have fld := f.pull s env
  have row := hp.fst fld.size
  have value := hp.snd fld.size
  have address := (addresses.pull s env).apply fld.size row
  have scale := ((f.rootValues zeros).pull s env).apply fld.size address
  exact (bits.pull s env).apply (row.pair (fld.div value scale) fld.size)

theorem FieldTime.scaledValues {P Q : ∀ i, Polynomial (K i)} (f : FieldTime x z)
    (zeros : TestTime x z (fun i a => a ∈ Z i))
    (hp : MapTime x z z (fun i a => (P i).eval a))
    (eq : ∀ i, Q i = Andreev.rootProduct (Z i) * P i) :
    MapTime x z z (fun i a => (Q i).eval a) := by
  refine MapTime.build _ f.size f.size ?_
  intro J B _ w s a env ha
  have fld := f.pull s env
  have scale := ((f.rootValues zeros).pull s env).apply fld.size ha
  have value := (hp.pull s env).apply fld.size ha
  refine (fld.mul scale value).congr (fun _ => rfl) ?_
  intro j
  change marks ((z (s j)).rank
    ((Andreev.rootProduct (Z (s j))).eval (a j) * (P (s j)).eval (a j))).val =
    marks ((z (s j)).rank ((Q (s j)).eval (a j))).val
  rw [eq, Polynomial.eval_mul]

#print axioms FieldTime.scaledBits
#print axioms FieldTime.scaledValues

end Andreev.Bit
