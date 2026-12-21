import PaperPathsWalk
import OrderBound

namespace Andreev.Paper

open Andreev.Bit

/-- Concatenate words in field-rank order, prefixing each by its length. -/
def wordsTape {K : Type} (e : Numbering K) (w : K → List Bool) : List Bool :=
  (List.finRange e.size).bind fun j =>
    putPrefix (w (e.elem j)).length (w (e.elem j))

/-- Each address rank is a unary number terminated by a false bit. -/
def visitsTape {K : Type} (e : Numbering K) (p : List (Option K)) : List Bool :=
  p.bind (fun a => putPrefix (e.option.rank a).val [])

/-- A route block contains its number of visits and then all address ranks,
including both endpoints. -/
def routeBlock {K : Type} (e : Numbering K) (p : List (Option K)) : List Bool :=
  putPrefix p.length (visitsTape e p)

/-- The route blocks are in row-major order over all projective addresses.
The separately supplied subset mask specifies the valid pairs. -/
def routesTape {K : Type} (e : Numbering K) (r : Option K → Option K → List (Option K)) : List Bool :=
  let d := e.option.prod e.option
  (List.finRange d.size).bind fun a => routeBlock e (r (d.elem a).1 (d.elem a).2)

section Timed

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {e : ∀ i, Numbering (K i)}

theorem wordsTapeTime {w : ∀ i, K i → List Bool} (hw : WordsTime x e w) (n : SizeTime x e) :
    WordTime x (fun i => wordsTape (e i) (w i)) := by
  refine WordTime.rangeBind (fun i j => putPrefix (w i ((e i).elem j)).length (w i ((e i).elem j))) n ?_
  let J := (i : I) × Fin ((e i).size)
  let env (j : J) := x j.1
  let idx (j : J) := marks j.2.val
  have rank : ValueTime (fun j => wordPair (env j) (idx j)) (fun j => e j.1)
      (fun j => (e j.1).elem j.2) := by
    simpa [ValueTime, Numbering.rank] using WordTime.snd env idx
  have word := hw J Sigma.fst (fun j => (e j.1).elem j.2) (WordTime.fst env idx) rank
  exact (word.trans (WordTime.length _)).putPrefix word

variable {c : ∀ i, K i} {w v : I → List Bool} {a b : ∀ i, Option (K i)}

private theorem visitBlocksTime (descending : Bool) {n : I → ℕ} (offset : ℕ)
    (field : FieldTime x e) (hc : ValueTime x e c) (hw : WordTime x w)
    (ha : ValueTime x (fun i => (e i).option) a)
    (count : WordTime x (fun i => marks (n i))) :
    WordTime x (fun i =>
      (if descending then (List.finRange (n i)).reverse else List.finRange (n i)).bind
        (fun j => putPrefix ((e i).option.rank (directWalk (c i) ((w i).drop (j.val + offset)) (a i))).val [])) := by
  let block (i : I) (j : Fin (n i)) :=
    putPrefix ((e i).option.rank (directWalk (c i) ((w i).drop (j.val + offset)) (a i))).val []
  let J := (i : I) × Fin (n i)
  let env (j : J) := x j.1
  let idx (j : J) := marks j.2.val
  have old := WordTime.fst env idx
  have pos := (WordTime.snd env idx).add (WordTime.fixed _ (marks offset))
  have suffix := (old.trans (hw.reindex Sigma.fst)).drop pos
  have visit := directWalkTime (field.pull Sigma.fst old) (hc.pull Sigma.fst old)
    suffix (ha.pull Sigma.fst old)
  have timed : WordTime (fun j : J => wordPair (env j) (idx j)) (fun j => block j.1 j.2) :=
    WordTime.putPrefix visit (WordTime.fixed _ [])
  cases descending
  · exact WordTime.rangeBind block count timed
  · exact WordTime.revRangeBind block count timed

theorem visitsTapeTime (field : FieldTime x e) (hc : ValueTime x e c)
    (hw : WordTime x w) (hv : WordTime x v)
    (ha : ValueTime x (fun i => (e i).option) a) (hb : ValueTime x (fun i => (e i).option) b) :
    WordTime x (fun i => visitsTape (e i) (directRoute (c i) (a i) (b i) (w i) (v i))) := by
  have n := (hw.trans (WordTime.length _)).add (WordTime.fixed _ (marks 1))
  have m := hv.trans (WordTime.length _)
  have left := visitBlocksTime true 0 field hc hw ha n
  have right := visitBlocksTime false 1 field hc hv hb m
  refine (left.append right).congr (fun _ => rfl) ?_
  intro i
  rw [directRoute, visitsTape, halfVisits_tail]
  simp only [List.append_bind, halfVisits, List.ofFn_eq_map, List.reverse_map,
    List.map_bind, Function.comp_apply, Nat.add_zero, if_true, Bool.false_eq_true, if_false]

theorem routeBlockTime (field : FieldTime x e) (hc : ValueTime x e c)
    (hw : WordTime x w) (hv : WordTime x v)
    (ha : ValueTime x (fun i => (e i).option) a) (hb : ValueTime x (fun i => (e i).option) b) :
    WordTime x (fun i => routeBlock (e i) (directRoute (c i) (a i) (b i) (w i) (v i))) := by
  have tape := visitsTapeTime field hc hw hv ha hb
  have cnt := ((hw.trans (WordTime.length _)).add (hv.trans (WordTime.length _))).add
    (WordTime.fixed _ (marks 1))
  refine (cnt.putPrefix tape).congr (fun _ => rfl) ?_
  intro i
  rw [routeBlock, directRoute_length]

theorem routesTapeTime {w : ∀ i, K i → List Bool}
    {f g : ∀ i, Option (K i) × Option (K i) → K i}
    (field : FieldTime x e) (hc : ValueTime x e c) (hw : WordsTime x e w)
    (hf : MapTime x (fun i => (e i).option.prod (e i).option) e f)
    (hg : MapTime x (fun i => (e i).option.prod (e i).option) e g) :
    WordTime x (fun i => routesTape (e i)
      (fun a b => directRoute (c i) a b (w i (f i (a,b))) (w i (g i (b,a))))) := by
  let d (i : I) := (e i).option.prod (e i).option
  let pair (i : I) (j : Fin (d i).size) := (d i).elem j
  let block (i : I) (j : Fin (d i).size) :=
    let p := pair i j
    routeBlock (e i) (directRoute (c i) p.1 p.2 (w i (f i p)) (w i (g i (p.2,p.1))))
  have opt := field.size.option
  refine WordTime.rangeBind block (opt.prod opt) ?_
  let J := (i : I) × Fin (d i).size
  let env (j : J) := x j.1
  let idx (j : J) := marks j.2.val
  have old := WordTime.fst env idx
  have rank : ValueTime (fun j => wordPair (env j) (idx j)) (fun j => d j.1)
      (fun j => pair j.1 j.2) := by
    simpa [ValueTime, Numbering.rank, pair] using WordTime.snd env idx
  have size := opt.pull Sigma.fst old
  have a := rank.fst size
  have b := rank.snd size
  have fld := field.pull Sigma.fst old
  have left := (hf.pull Sigma.fst old).apply fld.size rank
  have right := (hg.pull Sigma.fst old).apply fld.size (b.pair a size)
  exact routeBlockTime fld (hc.pull Sigma.fst old)
    (hw J Sigma.fst _ old left) (hw J Sigma.fst _ old right) a b

end Timed

end Andreev.Paper

#print axioms Andreev.Paper.wordsTapeTime
#print axioms Andreev.Paper.routeBlockTime
#print axioms Andreev.Paper.routesTapeTime
