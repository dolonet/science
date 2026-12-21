import PacketSetup
import ChooseSetting

namespace Andreev.Subfield

open Andreev.Bit

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ}

theorem Sites.prepare {q : Extension F K r} [DecidableEq K] (a : Sites q V) :
    ∃ (b : OrbitBasis a) (g : Front a) (t : Tune q),
      ∀ M : Matrix V V F, Nonempty (Setting b g t M) := by
  let input : Unit → List Bool := fun _ => []
  let f : Unit → Numbering F := fun _ => Numbering.ofEquiv (Fintype.equivFin F).symm
  let k : Unit → Numbering K := fun _ => Numbering.ofEquiv (Fintype.equivFin K).symm
  let v : Unit → Numbering V := fun _ => Numbering.ofEquiv (Fintype.equivFin V).symm
  have fixed {B : Type} [Fintype B] (w : Unit → List B) : WordTime input w :=
    (WordTime.fixed input (w ())).congr (fun _ => rfl) (fun i => by cases i; rfl)
  have h : ExtensionTime input f k (fun _ => q) :=
    ⟨⟨fixed _, fixed _, fixed _⟩, ⟨fixed _, fixed _, fixed _⟩, fixed _, fixed _⟩
  have size : SizeTime input v := fixed _
  have site : MapTime input v k (fun _ => a.x) := fixed _
  obtain ⟨b, g, _⟩ := h.packet (a := fun _ => a) size site
  obtain ⟨t, _, settings⟩ := (b ()).all_matrices (g ())
  exact ⟨b (), g (), t, settings⟩

theorem Sites.exists_of_embedding (hr : 2 ≤ r) (card : Fintype.card K = Fintype.card F ^ r)
    (x : V ↪ F) (hn : 1 ≤ Fintype.card V) (size : r * Fintype.card V ^ 2 ≤ Fintype.card F) :
    ∃ (q : Extension F K r) (a : Sites q V), a.x = (algebraMap F K) ∘ x := by
  obtain ⟨q⟩ := extension hr card
  exact ⟨q, ⟨_, (algebraMap F K).injective.comp x.injective,
    fun i => q.σ.commutes (x i), hn, size⟩, rfl⟩

end Andreev.Subfield

#print axioms Andreev.Subfield.Sites.prepare
#print axioms Andreev.Subfield.Sites.exists_of_embedding
