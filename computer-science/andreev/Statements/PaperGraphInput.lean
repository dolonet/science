import BuildField
import GraphTime
import OrderTime
import UnaryPrefix

namespace Andreev.Bit.PaperGraph

open Andreev.Network DG285.Membership.FieldInput Polynomial

/-- A numbered, connected, loopless graph with a designated anchor edge,
and a field given by a monic irreducible polynomial. Tests are chosen later. -/
structure Request where
  n : ℕ
  m : ℕ
  src : Fin m → Fin n
  dst : Fin m → Fin n
  anchor : Fin m
  loopless : ∀ a, src a ≠ dst a
  connected : ∀ u, Relation.ReflTransGen (DG285.Sign.Adjacent src dst) (src anchor) u
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ

attribute [instance] Request.hp Request.irr

namespace Request

def graph (i : Request) : Graph (Fin i.n) (Fin i.m) (Fin 0) where
  src := i.src
  dst := i.dst
  anchor := i.anchor
  tests := fun _ _ => True
  data := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  loopless := i.loopless
  connected := i.connected
  away := fun u => Fin.elim0 u
  free := fun u => Fin.elim0 u

abbrev q (i : Request) : ℕ := Q i.f

def N (i : Request) := i.n + i.m

def L (i : Request) := Nat.log 2 i.q + 1

noncomputable def number (i : Request) : Numbering (AdjoinRoot i.f) :=
  Numbering.ofEquiv (index i.f i.monic)

/-- Seven unary headers, each terminated by a false bit, followed by
two row-major endpoint tables and the lower coefficients of the modulus. -/
noncomputable def word (i : Request) : List Bool :=
  putPrefix i.n (putPrefix i.m (putPrefix i.anchor.val (putPrefix i.p
    (putPrefix i.f.natDegree (putPrefix i.q (putPrefix i.k
      (numericTable i.src ++ numericTable i.dst ++ numericTable (lowerArray i.f))))))))

variable {I : Type*} (s : I → Request)

theorem vertexTime : WordTime (fun j => (s j).word) (fun j => marks (s j).n) :=
  (WordTime.self _).readPrefix.congr (fun _ => rfl) (fun _ => by simp [word])

theorem edgeTime : WordTime (fun j => (s j).word) (fun j => marks (s j).m) :=
  (WordTime.self _).skipPrefix.readPrefix.congr (fun _ => rfl) (fun _ => by simp [word])

theorem anchorTime : WordTime (fun j => (s j).word) (fun j => marks (s j).anchor.val) :=
  (WordTime.self _).skipPrefix.skipPrefix.readPrefix.congr (fun _ => rfl)
    (fun _ => by simp [word])

theorem baseTime : WordTime (fun j => (s j).word) (fun j => marks (s j).p) :=
  (WordTime.self _).skipPrefix.skipPrefix.skipPrefix.readPrefix.congr (fun _ => rfl)
    (fun _ => by simp [word])

theorem degreeTime : WordTime (fun j => (s j).word) (fun j => marks (s j).f.natDegree) :=
  (WordTime.self _).skipPrefix.skipPrefix.skipPrefix.skipPrefix.readPrefix.congr
    (fun _ => rfl) (fun _ => by simp [word])

theorem orderTime : WordTime (fun j => (s j).word) (fun j => marks (s j).q) :=
  (WordTime.self _).skipPrefix.skipPrefix.skipPrefix.skipPrefix.skipPrefix.readPrefix.congr
    (fun _ => rfl) (fun _ => by simp [word])

theorem capTime : WordTime (fun j => (s j).word) (fun j => marks (s j).k) :=
  (WordTime.self _).skipPrefix.skipPrefix.skipPrefix.skipPrefix.skipPrefix.skipPrefix.readPrefix.congr
    (fun _ => rfl) (fun _ => by simp [word])

private theorem arraysTime : WordTime (fun j => (s j).word) (fun j =>
    numericTable (s j).src ++ numericTable (s j).dst ++ numericTable (lowerArray (s j).f)) :=
  (WordTime.self _).skipPrefix.skipPrefix.skipPrefix.skipPrefix.skipPrefix.skipPrefix.skipPrefix.congr
    (fun _ => rfl) (fun _ => by simp [word])

theorem srcTime : WordTime (fun j => (s j).word) (fun j => numericTable (s j).src) :=
  ((arraysTime s).take ((edgeTime s).mul (vertexTime s))).congr (fun _ => rfl) (fun j => by
    rw [← numericTable_length (s j).src, List.append_assoc, List.take_left])

theorem dstTime : WordTime (fun j => (s j).word) (fun j => numericTable (s j).dst) := by
  have count := (edgeTime s).mul (vertexTime s)
  refine (((arraysTime s).drop count).take count).congr (fun _ => rfl) ?_
  intro j
  rw [← numericTable_length (s j).src, List.append_assoc, List.drop_left,
    numericTable_length, ← numericTable_length (s j).dst, List.take_left]

theorem lowerTime : WordTime (fun j => (s j).word) (fun j => numericTable (lowerArray (s j).f)) := by
  have count := (edgeTime s).mul (vertexTime s)
  refine ((arraysTime s).drop (count.add count)).congr (fun _ => rfl) ?_
  intro j
  have h : (numericTable (s j).src ++ numericTable (s j).dst).length =
      (s j).m * (s j).n + (s j).m * (s j).n := by
    simp only [List.length_append, numericTable_length]
  rw [← h, List.drop_left]

theorem graphTime : GraphTime (fun j => (s j).word) (fun j => Numbering.fin (s j).n)
    (fun j => Numbering.fin (s j).m) (fun _ => Numbering.fin 0) (fun j => (s j).graph) := by
  refine ⟨vertexTime s, edgeTime s, SizeTime.constFin 0, srcTime s, dstTime s, anchorTime s,
    fun _ => ?_, ?_⟩
  · have bits := (edgeTime s).trans (WordTime.map (fun j => marks (s j).m) (fun _ => true))
    refine bits.congr (fun _ => rfl) (fun j => ?_)
    change _ = List.ofFn (fun _ : Fin (s j).m => truthBit True)
    simp [marks, List.ofFn_const, show truthBit True = true from (truthBit_iff True).mpr trivial]
  · simpa [MapTime, Numbering.fin, numericTable] using
      WordTime.fixed (fun j => (s j).word) ([] : List Bool)

theorem fieldTime : FieldTime (fun j => (s j).word) (fun j => (s j).number) :=
  extension_field_time (p := fun j => (s j).p) (f := fun j => (s j).f)
    (fun j => (s j).monic) (baseTime s) (degreeTime s) (lowerTime s) (orderTime s)

theorem base_le_order (i : Request) : i.p ≤ i.q :=
  Nat.le_self_pow i.irr.out.natDegree_pos.ne' _

theorem order_ge_two (i : Request) : 2 ≤ i.q :=
  i.hp.out.two_le.trans i.base_le_order

theorem size_pos (i : Request) : 1 ≤ i.N := by
  have h := i.anchor.isLt
  simp only [N]
  omega

theorem L_pos (i : Request) : 1 ≤ i.L := Nat.succ_le_succ (Nat.zero_le _)

theorem order_le_pow_L (i : Request) : i.q ≤ 2 ^ i.L :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i.q).le

theorem lengthTime : WordTime (fun j => (s j).word) (fun j => marks (s j).L) :=
  ((orderTime s).logTwo (fun j => (s j).order_ge_two)).add (WordTime.fixed _ (marks 1))

theorem word_length_eq (i : Request) :
    i.word.length = i.n + i.m + i.anchor.val + i.p + i.f.natDegree + i.q + i.k +
      2 * (i.m * i.n) + i.f.natDegree * i.p + 7 := by
  simp only [word, putPrefix, List.length_append, List.length_replicate,
    List.length_cons, numericTable_length]
  omega

theorem word_length (i : Request) :
    i.word.length ≤ 2 * i.N ^ 2 + 2 * i.N + i.q ^ 2 + 3 * i.q + i.k + 7 := by
  have hp := i.base_le_order
  have hd : i.f.natDegree ≤ i.q := (Nat.lt_pow_self i.hp.out.one_lt i.f.natDegree).le
  have coeffs := Nat.mul_le_mul hd hp
  have ends : i.m * i.n ≤ i.N * i.N :=
    Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have anchor := i.anchor.isLt
  rw [word_length_eq, pow_two, pow_two]
  change _ ≤ 2 * ((i.n + i.m) * (i.n + i.m)) + 2 * (i.n + i.m) + i.q*i.q + 3*i.q + i.k + 7
  change _ ≤ (i.n + i.m) * (i.n + i.m) at ends
  omega

end Request

#print axioms Request.graphTime
#print axioms Request.fieldTime
#print axioms Request.lengthTime
#print axioms Request.word_length

end Andreev.Bit.PaperGraph
