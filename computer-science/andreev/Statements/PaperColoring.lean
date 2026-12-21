import GenerateColor
import DirectBudget
import OrderBound
import CandidateCode
import PaperMenu

namespace Andreev.Paper.Coloring

open Andreev.Bit Andreev.Bit.PaperMenu Andreev.Network Andreev.Network.Native Andreev.Unroll

/-- All raw circuits, with the input nodes counted in the size. -/
structure Instance where
  n : ℕ
  m : ℕ
  c : RawCircuit n m

namespace Instance

variable (i : Instance)

def word := circuitWord i.c
def verts := vertexNum i.n i.m
def edges := comparisonNum i.n i.m

/-- Headers, endpoints, the pin, allowed outcomes and the data edges.
The colors are indexed in the order of the numbered vertices. -/
noncomputable def describe :=
  let H := graph i.c
  wordPair (wordPair (marks i.verts.size) (wordPair (marks i.edges.size) (marks i.n)))
    (wordPair (wordPair (array i.edges i.verts H.src) (array i.edges i.verts H.dst))
      (wordPair (marks (i.edges.rank H.anchor).val)
        (wordPair (mask i.edges H.tests) (array (Numbering.fin i.n) i.edges H.data))))

abbrev Valid := {a // i.c.accepted a}
abbrev Passing := {f // (graph i.c).Passes f}

def paint (a : i.Passing) := array i.verts colorNum a.val

theorem input_bound : i.n ≤ i.m := circuit_input_bound i.c le_rfl

theorem linear : i.verts.size + i.edges.size ≤ 4040 * i.m := by
  rw [Numbering.size_card, Numbering.size_card]
  have := graph_size i.c
  have := i.c.output.isLt
  omega

theorem length : i.word.length ≤ 7 * i.m ^ 2 := by
  have hn := i.input_bound
  have ho := i.c.output.isLt
  have hsq := Nat.le_mul_self i.m
  have hnm := Nat.mul_le_mul_right i.m hn
  simp only [word, circuitWord, wordPair_length, marks_length,
    List.length_ofFn, numericTable_length, pow_two]
  omega

theorem writes : WordTime word describe := by
  have h := WordTime.circuitGraph (C := c) (WordTime.self word)
  exact WordTime.pair (WordTime.pair h.verts (WordTime.pair h.edges h.inputs))
    (WordTime.pair (WordTime.pair h.src h.dst)
      (WordTime.pair h.anchor (WordTime.pair (WordTime.pair (h.tests false) (h.tests true)) h.data)))

theorem forward : WordTime
    (fun z : (i : Instance) × i.Valid => wordPair z.1.word (List.ofFn z.2.val))
    (fun z => z.1.paint ((graphEquiv z.1.c).symm z.2)) := by
  have w := WordTime.self (fun z : (i : Instance) × i.Valid => wordPair z.1.word (List.ofFn z.2.val))
  have h := WordTime.circuitColor (C := fun z : (i : Instance) × i.Valid => z.1.c)
    (a := fun z => z.2) w.left w.right
  exact h

/-- Read the two endpoint colors of each data edge from a passing
coloring. No input assignment is part of the word. -/
theorem inverse : WordTime
    (fun z : (i : Instance) × i.Passing => wordPair z.1.word (z.1.paint z.2))
    (fun z => List.ofFn ((graphEquiv z.1.c) z.2).val) := by
  let T := (i : Instance) × i.Passing
  let x (z : T) := wordPair z.1.word (z.1.paint z.2)
  have g := WordTime.circuitGraph (C := fun z : T => z.1.c) (WordTime.self x).left
  have color : MapTime x (fun z => z.1.verts) (fun _ => colorNum)
      (fun z => z.2.val) := (WordTime.self x).right
  have read : TestTime x (fun z => Numbering.fin z.1.n)
      (fun z a => ((graphEquiv z.1.c) z.2).val a = true) := by
    refine TestTime.build _ g.inputs ?_
    intro J B _ y s a env ha
    have H := g.pull s env
    have edge := H.data.apply H.edges ha
    have colors := color.pull s env
    have size : SizeTime y (fun _ => colorNum) := WordTime.fixed y (marks 3)
    have src := colors.apply size (H.src.apply H.verts edge)
    have dst := colors.apply size (H.dst.apply H.verts edge)
    refine (dst.eq src).truthNot.congr (fun _ => rfl) ?_
    intro j
    rw [← graph_read]
    simp only [Graph.hit, decide_eq_true_eq]
  have h := TestTime.toBools (x := x) (e := fun z => Numbering.fin z.1.n)
    (a := fun z => ((graphEquiv z.1.c) z.2).val) read
  exact h

end Instance

/-- The three machines are fixed across all circuit sizes. -/
structure Cost : Prop where
  build : OrderTime Instance.m Instance.word Instance.describe
  forward : OrderTime (fun z : (i : Instance) × i.Valid => z.1.m)
    (fun z => wordPair z.1.word (List.ofFn z.2.val))
    (fun z => z.1.paint ((graphEquiv z.1.c).symm z.2))
  inverse : OrderTime (fun z : (i : Instance) × i.Passing => z.1.m)
    (fun z => wordPair z.1.word (z.1.paint z.2))
    (fun z => List.ofFn ((graphEquiv z.1.c) z.2).val)

theorem cost : Cost := by
  refine ⟨Instance.writes.orderTime 7 Instance.length,
    Instance.forward.orderTime 8 ?_, Instance.inverse.orderTime 12127 ?_⟩
  · intro z
    have := z.1.length
    have := z.1.input_bound
    have sq : z.1.m ≤ z.1.m ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    rw [wordPair_length, List.length_ofFn]
    omega
  · intro z
    have := z.1.length
    have := z.1.linear
    have sq : z.1.m ≤ z.1.m ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    have hc : colorNum.size = 3 := rfl
    simp only [wordPair_length, Instance.paint, array, numericTable_length, hc]
    omega

#print axioms Instance.inverse
#print axioms cost

end Andreev.Paper.Coloring
