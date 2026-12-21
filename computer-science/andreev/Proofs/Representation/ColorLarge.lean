import LargeGraph
import TimedPlacement

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {p k L : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, CharP (K i) (p i)]
  {Y : I → Type} [∀ i, Field (Y i)] [∀ i, Fintype (Y i)]
  {y : ∀ i, Numbering (Y i)} {ι : ∀ i, K i →+* Y i}

/-- Place a timed comparison graph and construct its table in characteristic at least five. -/
theorem GraphTime.colorLarge (g : GraphTime x v e d H) (field : FieldTime x z)
    (ext : FieldTime x y) (embed : MapTime x z y (fun i a => ι i a))
    (order : ∀ i, Fintype.card (Y i) = Fintype.card (K i)^2) (hp : ∀ i, 5 ≤ p i)
    (cap : WordTime x (fun i => marks (k i))) (len : WordTime x (fun i => marks (L i)))
    (hl : ∀ i, 1 ≤ L i) (hlen : ∀ i, Fintype.card (K i) ≤ 2^L i)
    (hq : ∀ i, (1000000 * (Fintype.card (V i) + Fintype.card (E i) + 1) * L i)^2 ≤
      Fintype.card (K i))
    (hk : ∀ i, 1000000 * (Fintype.card (V i) + Fintype.card (E i) + 1) * L i ≤ k i)
    (upper : ∀ i, k i ≤ Fintype.card (K i) / 3) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  have facts (i : I) := field_orbit_lists_char_ge_five (K i) (p i) (hp i)
  let split (i : I) := Fintype.card (K i) % 3 = 1
  have test : WordTime x (fun i => [truthBit (split i)]) :=
    WordTime.ofDecide ((field.size.order.mod (WordTime.fixed x (marks 3))).equal
      (WordTime.fixed x (marks 1)))
  obtain ⟨_, _, time, _⟩ := g.placement field len hl hlen hq hk
  refine GraphTableTime.cases test ?_ ?_
  · let s : {i // split i} → I := Subtype.val
    have env := WordTime.self (fun j => x (s j))
    exact (time.pull s env).splitTable (g.pull s env) (field.pull s env)
      (cap.reindex s) (fun j => upper (s j)) (fun j => (facts (s j)).1)
      (fun j => j.property)
  · let s : {i // ¬split i} → I := Subtype.val
    have env := WordTime.self (fun j => x (s j))
    refine (time.pull s env).pairedTable (g.pull s env) (field.pull s env)
      (cap.reindex s) (fun j => upper (s j)) (fun j => (facts (s j)).1) ?_
      (ext.pull s env) (embed.pull s env) (fun j => order (s j))
    intro j
    have rem := j.property
    change Fintype.card (K (s j)) % 3 ≠ 1 at rem
    have nz := (facts (s j)).2
    omega

#print axioms Andreev.Bit.GraphTime.colorLarge

end Andreev.Bit
