import Grid.GraphTapeLocal
import Grid.CircuitTapeDecode

/-! Emit the reduction on a write-only sink, directly from binary input.
The only nested unbounded loops enumerate graph vertex pairs. -/
namespace Grid.LogGraph.Tape
open Complexity.Stream
variable {states alphabet : ℕ}

def wordBits (M : Machine states alphabet) (n : ℕ) := 2*labelBits M n+9

def putAtPair {σ : Type} (put : Put σ) (M : Machine states alphabet)
    (x : List Bool) (a b : Fin (vertexCount M x.length)) (s : σ) : σ :=
  match nextBinaryRecord M x a b with
  | none => s
  | some r => putRecord put (wordBits M x.length) r s

def putPreamble {σ : Type} (put : Put σ) (v w : ℕ) (s : σ) : σ :=
  let t := putRecord put w (.start,load v 0 0 0 0 0) s
  foreach (n:=v+2) (fun u j => putRecord put w (.guard,load v 0 j.val 0 0 0) u) t

def emit {σ : Type} (put : Put σ) (M : Machine states alphabet)
    (x : List Bool) (s : σ) : σ :=
  let w := wordBits M x.length
  let v := vertexCount M x.length
  let t := putHeader put (v+3) w s
  let t := putPreamble put v w t
  let t := putRecord put w (.ends,load v 0 0 (firstLabel M x.length).val
    (sinkLabel M x.length).val 0) t
  foreach (n:=v) (fun t a => foreach (n:=v) (fun u b => putAtPair put M x a b u) t) t

private theorem values_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_get (by simp)
  intro i hi hj
  rw [List.get_map,List.get_finRange,List.get_range]

private theorem putPreamble_spec {σ : Type} (put : Put σ) (v w : ℕ) (s : σ) :
    putPreamble put v w s = (preamble v 0).foldl (fun u r => putRecord put w r u) s := by
  simp only [putPreamble,foreach_eq,preamble,zero_add,Nat.add_zero,List.foldl_cons]
  rw [← values_finRange,List.foldl_map,List.foldl_map]

private theorem pair_loop {σ : Type} (put : Put σ) (M : Machine states alphabet)
    (x : List Bool) (s : σ) :
    foreach (n:=vertexCount M x.length)
      (fun r a => foreach (fun u b => putAtPair put M x a b u) r) s =
    ((orderedPairs (vertexCount M x.length)).filterMap
      (fun p => nextRecord M x.get p.1 p.2)).foldl
      (fun r v => putRecord put (wordBits M x.length) v r) s := by
  simp only [fold_filterMap,orderedPairs,fold_bind,List.foldl_map,foreach_eq]
  congr 1
  funext r a
  congr 1
  funext u b
  cases h : nextRecord M x.get a b <;> simp [putAtPair,nextBinaryRecord_eq,h]

theorem emit_records {σ : Type} (put : Put σ) (M : Machine states alphabet)
    (x : List Bool) (s : σ) :
    emit put M x s =
      (signedRecords M x.get).foldl (fun r a => putRecord put (wordBits M x.length) a r)
        (putHeader put (vertexCount M x.length+3) (wordBits M x.length) s) := by
  rw [emit,pair_loop,putPreamble_spec,signedRecords,List.foldl_append,List.foldl_cons]

theorem emit_spec {σ : Type} (put : Put σ) (M : Machine states alphabet)
    (x : List Bool) (s : σ) :
    emit put M x s = (streamBits (vertexCount M x.length+3) (wordBits M x.length)
      (signedRecords M x.get)).foldl put s := by
  rw [emit_records,streamBits,List.foldl_append,fold_bind,putHeader_spec]
  simp only [putRecord_spec]

def bitList (M : Machine states alphabet) (x : List Bool) : List Bool :=
  (emit (fun l bit => bit :: l) M x []).reverse

private theorem reverse_fold {α : Type} (L a : List α) :
    (L.foldl (fun r b => b::r) a).reverse = a.reverse ++ L := by
  induction L generalizing a with
  | nil => simp
  | cons l L ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem bitList_eq (M : Machine states alphabet) (x : List Bool) :
    bitList M x = streamBits (vertexCount M x.length+3) (wordBits M x.length) (signedRecords M x.get) := by
  simp only [bitList,emit_spec,reverse_fold,List.reverse_nil,List.nil_append]

theorem header_fits (M : Machine states alphabet) (x : List Bool) :
    vertexCount M x.length+3 < 2^wordBits M x.length := by
  have hn := (Nat.size_le.mp (instanceScale_bits M x.get))
  have hs : vertexCount M x.length+3 ≤ instanceScale M x.get := by
    unfold instanceScale
    omega
  exact (hs.trans_lt hn).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold wordBits; omega))

theorem bitList_decodes (M : Machine states alphabet) (x : List Bool) :
    decodeStream (bitList M x) = some (vertexCount M x.length+3,tape (signedRecords M x.get)) := by
  rw [bitList_eq]
  exact decodeStream_spec _ _ _ (header_fits M x) (exact_stack_bits M x.get)

theorem binary_reduction (M : Machine states alphabet) (x : List Bool) :
    decodeStream (bitList M x) = some (vertexCount M x.length+3,tape (signedRecords M x.get)) ∧
    realizes (vertexCount M x.length+3) 1 1 2
      (instanceScale M x.get) (signedRecords M x.get) (Accepts M x.get) :=
  ⟨bitList_decodes M x,list_input_reduction M x⟩

end Grid.LogGraph.Tape
