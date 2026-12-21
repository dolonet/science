import PacketCost

namespace Andreev.Paper

open Polynomial Matrix Andreev.Bit Andreev.Subfield

section Fitting

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] [DecidableEq K] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} {t : Tune q} {M : Matrix V V F}

/-- The accepted polynomials have degree below r n² and agree with
all the selected lists. The equivalence is the one used by the machines. -/
def PacketReadings (s : Setting b g t M) : Prop :=
  ∃ e : (V → F) ≃ {P : K[X] // P.degree < (r * Fintype.card V^2 : ℕ) ∧
      ∀ z ∈ b.rows g, P.eval z ∈ s.allowed z},
    ∀ d, (e d).val = (s.readings d).val.val

theorem packet_readings (s : Setting b g t M) : PacketReadings s := by
  let pass (P : K[X]) := ∀ z ∈ b.rows g, P.eval z ∈ s.allowed z
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun P : K[X] => P ∈ degreeLT K g.A.card) pass
  let discharge := Equiv.subtypeEquivRight (fun P : K[X] => show
    (P ∈ degreeLT K g.A.card ∧ pass P) ↔
      (P.degree < (r * Fintype.card V^2 : ℕ) ∧ pass P) by
        rw [g.size, mem_degreeLT])
  exact ⟨(s.readings.trans flatten).trans discharge, fun _ => rfl⟩

end Fitting

namespace PacketRequest

/-- Only fields, the embedding, and the sites are part of the layout word. -/
def layoutWord (i : PacketRequest) :=
  wordPair (wordPair (packetField i.f) (packetField i.k))
    (wordPair (wordPair (packetArray i.f i.k (algebraMap i.F i.K)) (marks i.r))
      (wordPair (marks i.v.size) (packetArray i.v i.k i.a.x)))

/-- The zero matrix is a type-level placeholder for the request without a matrix. -/
abbrev LayoutInput := {i : PacketRequest // i.M = 0}

def layoutInput (i : PacketRequest) : LayoutInput :=
  ⟨{i with M := 0}, rfl⟩

theorem layout_from_word : WordTime Andreev.Bit.PacketRequest.word
    (fun i => layoutWord (layoutInput i).val) := by
  have source := WordTime.self Andreev.Bit.PacketRequest.word
  exact source.left.pair (source.right.left.pair
    (source.right.right.left.pair source.right.right.right.left))

private theorem layout_source :
    let x := fun i : LayoutInput => layoutWord i.val
    ExtensionTime x (fun i => i.val.f) (fun i => i.val.k) (fun i => i.val.q) ∧
      SizeTime x (fun i => i.val.v) ∧
      MapTime x (fun i => i.val.v) (fun i => i.val.k) (fun i => i.val.a.x) := by
  let x := fun i : LayoutInput => layoutWord i.val
  have input := WordTime.self x
  have base := input.left.left
  have ext := input.left.right
  have emb := input.right.left
  have data := input.right.right
  exact ⟨⟨⟨base.left, base.right.left, base.right.right⟩,
    ⟨ext.left, ext.right.left, ext.right.right⟩, emb.left, emb.right⟩, data.left, data.right⟩

/-- The chosen addresses and coordinate maps depend on the layout input.
Only the final setting depends on the specified second linear map. -/
structure MatrixIndependent where
  basis : ∀ i : LayoutInput, OrbitBasis i.val.a
  front : ∀ i : LayoutInput, Front i.val.a
  tune : ∀ i : LayoutInput, Tune i.val.q
  setting : ∀ i : PacketRequest,
    Setting (basis (layoutInput i)) (front (layoutInput i)) (tune (layoutInput i)) i.M

def MatrixIndependent.result (w : MatrixIndependent) (i : PacketRequest) :
    Andreev.Bit.PacketRequest.Result i :=
  ⟨w.basis (layoutInput i), w.front (layoutInput i), w.tune (layoutInput i), w.setting i⟩

/-- The same rows, coordinates and fitting-polynomial equivalence appear
in the mathematical conclusion and in the three time bounds. -/
def MatrixIndependent.Correct (w : MatrixIndependent) : Prop :=
  (∀ i, (w.result i).s.Correct ∧ PacketReadings (w.result i).s) ∧
    Andreev.Bit.PacketRequest.Writes w.result ∧
    Andreev.Bit.PacketRequest.Encodes w.result ∧
    Andreev.Bit.PacketRequest.Decodes w.result

theorem matrix_independent :
    ∃ w : MatrixIndependent, w.Correct := by
  obtain ⟨field, size, sites⟩ := layout_source
  obtain ⟨b, g, nodes⟩ := field.packet (a := fun i : LayoutInput => i.val.a) size sites
  obtain ⟨t, tune, rank⟩ := nodes.tune
  obtain ⟨_, _, _, matrix⟩ := Andreev.Bit.PacketRequest.source
  have hnodes := nodes.pull layoutInput layout_from_word
  have htune := tune.pull layoutInput layout_from_word
  obtain ⟨setting, knobs⟩ := hnodes.solve htune (fun i => rank (layoutInput i)) matrix
  let w : MatrixIndependent := ⟨b, g, t, setting⟩
  have ready : Andreev.Bit.PacketRequest.Ready w.result := ⟨hnodes, htune, knobs⟩
  exact ⟨w, fun i => ⟨(w.result i).s.correct, packet_readings (w.result i).s⟩,
    ready.writes, ready.encodes, ready.decodes⟩

end PacketRequest

/-- Two readings over a subfield. A fixed layout of r n² + 2 n² addresses
and a fixed coordinate plane work for every matrix. On explicit field,
site, and matrix tables, construction and both maps use that same layout. -/
theorem lemma18 :
    (∀ {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
        [Fintype V] [DecidableEq K] {r : ℕ},
      2 ≤ r → Fintype.card K = Fintype.card F^r → ∀ x : V ↪ F,
      1 ≤ Fintype.card V → r * Fintype.card V^2 ≤ Fintype.card F →
      ∃ (q : Extension F K r) (a : Sites q V) (b : OrbitBasis a) (g : Front a) (t : Tune q),
        a.x = (algebraMap F K) ∘ x ∧
        ∀ M : Matrix V V F, ∃ s : Setting b g t M, s.Correct ∧ PacketReadings s) ∧
    ∃ w : PacketRequest.MatrixIndependent, w.Correct := by
  refine ⟨?_, PacketRequest.matrix_independent⟩
  intro F K V _ _ _ _ _ _ _ r hr card x hn size
  obtain ⟨q, a, b, g, t, sites, settings⟩ := Andreev.Subfield.arbitrary_second hr card x hn size
  refine ⟨q, a, b, g, t, sites, fun M => ?_⟩
  obtain ⟨s, correct⟩ := settings M
  exact ⟨s, correct, packet_readings s⟩

#print axioms PacketRequest.matrix_independent
#print axioms lemma18

end Andreev.Paper
