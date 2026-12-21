import PacketSystem

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}
  [Fintype A] [∀ i, DecidableEq (K i)]

/-- Choose one common parameter before the target matrix is supplied. -/
theorem PacketClock.tune (h : PacketClock x v f k b g) :
    ∃ t : ∀ i, Tune (q i), TuneClock x f k t ∧
      ∀ i, LinearIndependent (K i) ((b i).effect (g i) (t i)) := by
  obtain ⟨β, hb, moved⟩ := h.field.beta
  obtain ⟨γ, hg, one⟩ := h.field.gamma
  have nz : TestTime x k (fun _ z => z ≠ 0) := by
    refine TestTime.build _ h.field.ext.size ?_
    intro U C _ w s z env hz
    exact (hz.eq (h.field.pull s env).ext.zero).truthNot
  let e (i : I) := (k i).subtype (fun z => z ≠ 0)
  let tune (i : I) (z : {z : K i // z ≠ 0}) : Tune (q i) :=
    ⟨β i, γ i, z.val, moved i, one i, z.property⟩
  let ok (i : I) (z : {z : K i // z ≠ 0}) :=
    LinearIndependent (K i) ((b i).effect (g i) (tune i z))
  have width : SizeTime x e := nz.sizeSubtype h.field.ext.size
  have test : TestTime x e ok := by
    refine TestTime.build _ width ?_
    intro U C _ w s z env hz
    have H := h.pull s env
    have T : TuneClock w (fun u => f (s u)) (fun u => k (s u))
        (fun u => tune (s u) (z u)) :=
      ⟨H.field, hb.pull s env, hg.pull s env,
        (nz.pull s env).subtypeVal H.field.ext.size hz⟩
    exact H.rank T
  have hit (i : I) : ∃ z, ok i z := by
    obtain ⟨⟨b',g',u,hb',hg',hu⟩,eb,eg,rank⟩ := (b i).usable (g i) (moved i) (one i)
    change b' = β i at eb
    change g' = γ i at eg
    subst b'
    subst g'
    exact ⟨⟨u,hu⟩,rank⟩
  let z (i : I) := (e i).first (ok i) (hit i)
  exact ⟨fun i => tune i (z i),
    ⟨h.field, hb, hg, nz.subtypeVal h.field.ext.size (test.first width hit)⟩,
    fun i => (e i).first_spec _ (hit i)⟩

#print axioms PacketClock.tune

end Andreev.Bit
