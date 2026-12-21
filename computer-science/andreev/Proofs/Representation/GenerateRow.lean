import WordArray
import OneCopyRead

namespace Andreev.Bit

private def pieceRequests {q k : ℕ} (pieces : List (Piece q k)) : List Glyph :=
  (pieces.map request).bind requestCode

private theorem fixedRequests {q k : ℕ} (tokens : List Token) :
    pieceRequests (q := q) (k := k) (tokens.map Sum.inl) = tokens.map Glyph.fixed := by
  rw [pieceRequests, List.map_map, List.map_bind, List.map_eq_bind Glyph.fixed]
  rfl

private theorem appendRequests {q k : ℕ} (left right : List (Piece q k)) :
    pieceRequests (left ++ right) = pieceRequests left ++ pieceRequests right := by
  simp only [pieceRequests, List.map_append, List.append_bind]

private theorem bindRequests {C : Type} {q k : ℕ} (indices : List C)
    (pieces : C → List (Piece q k)) :
    pieceRequests (indices.bind pieces) = indices.bind (fun i => pieceRequests (pieces i)) := by
  rw [pieceRequests, List.bind_map, List.bind_assoc]
  rfl

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {q k : I → ℕ}

private theorem copiesTime (i : ∀ t, Fin (k t + 1))
    (width : WordTime x (fun t => marks (q t)))
    (index : WordTime x (fun t => marks (i t).val)) :
    WordTime x (fun t => pieceRequests (copies (q t) (i t))) := by
  let address (t : I) (j : Fin (q t * q t)) :=
    (finProdFinEquiv (i t, (finProdFinEquiv.symm j).1)).val
  let block (t : I) (j : Fin (q t * q t)) := requestCode (.inr (address t j))
  refine (WordTime.rangeBind block (width.mul width) ?_).congr (fun _ => rfl) ?_
  · let old := fun z : (t : I) × Fin (q t * q t) => x z.1
    let pos := fun z : (t : I) × Fin (q t * q t) => marks z.2.val
    have oldInput := WordTime.fst old pos
    have qMarks := oldInput.trans (width.reindex Sigma.fst)
    have iMarks := oldInput.trans (index.reindex Sigma.fst)
    have quotient := (WordTime.snd old pos).div qMarks
    have offset := quotient.add (qMarks.mul iMarks)
    refine ((offset.trans (WordTime.map _ (fun _ => Glyph.advance))).append
      (WordTime.fixed _ [Glyph.fetch])).congr (fun _ => rfl) ?_
    intro z
    dsimp only [block, address, requestCode]
    change (marks (z.2.val / q z.1 + q z.1 * (i z.1).val)).map
      (fun _ => Glyph.advance) ++ [Glyph.fetch] = _
    rw [marks, List.map_replicate]
    rfl
  · intro t
    rw [copies, pieceRequests, List.map_map, List.map_bind]
    rfl

private theorem zeroCode (n : ℕ) :
    code (List.replicate n (.add true)) = List.replicate n .inc := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact congrArg (List.cons Token.inc) ih

private def labelEntry (b : Bool) : List Glyph :=
  if b then [Glyph.fixed .tick, Glyph.fixed .sep] else [Glyph.fixed .sep]

private theorem labelCode {n : ℕ} (labels : Fin n → Bool) :
    (code [.table (List.ofFn (fun j => (labels j).toNat)), .emit]).map Glyph.fixed =
      [Glyph.fixed .start] ++ (List.ofFn labels).bind labelEntry ++
        [Glyph.fixed .stop, Glyph.fixed .emit] := by
  have entryCode (b : Bool) : (entry b.toNat).map Glyph.fixed = labelEntry b := by
    cases b <;> rfl
  have entries (bs : List Bool) :
      ((bs.map Bool.toNat).bind entry).map Glyph.fixed = bs.bind labelEntry := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons, List.cons_bind, List.map_append, entryCode, ih, List.cons_bind]
  rw [← Function.comp_def, ← List.map_ofFn]
  simp only [code, encodeOp, List.cons_bind, List.nil_bind, List.append_nil, List.map_cons,
    List.map_append, entries, List.cons_append, List.nil_append, List.append_assoc, List.map_nil]

/-- Generate the fixed requests and unary coefficient addresses of one Horner row. -/
theorem WordTime.generateRow {K : I → Type} [∀ t, Field (K t)]
    (e : ∀ t, Fin (q t) ≃ K t) (u : ∀ t, K t) (y : ∀ t, K t → Bool)
    (width : WordTime x (fun t => marks (q t)))
    (degree : WordTime x (fun t => marks (k t)))
    (zero : WordTime x (fun t => marks ((e t).symm 0).val))
    (table : WordTime x (fun t => encodeOp (.table (transitions (e t) (u t)))))
    (labels : WordTime x (fun t => List.ofFn (fun j => y t (e t j)))) :
    WordTime x (fun t => ((rowPieces (e t) (u t) (y t) (k t)).map request).bind requestCode) := by
  have initial : WordTime x (fun t =>
      pieceRequests (q := q t) (k := k t)
        ((code (List.replicate ((e t).symm 0).val (.add true))).map Sum.inl)) := by
    refine (zero.trans (WordTime.map _ (fun _ => Glyph.fixed .inc))).congr
      (fun _ => rfl) ?_
    intro t
    rw [fixedRequests, zeroCode, marks, List.map_replicate, List.map_replicate]
  have steps : WordTime x (fun t =>
      (List.finRange (k t + 1)).reverse.bind (fun i => pieceRequests (stepPieces (e t) (u t) i))) := by
    refine WordTime.revRangeBind _ (degree.add (WordTime.fixed x (marks 1))) ?_
    let old := fun z : (t : I) × Fin (k t + 1) => x z.1
    let pos := fun z : (t : I) × Fin (k t + 1) => marks z.2.val
    have oldInput := WordTime.fst old pos
    have addresses := copiesTime Sigma.snd
      (oldInput.trans (width.reindex Sigma.fst)) (WordTime.snd old pos)
    have transitions := (oldInput.trans (table.reindex Sigma.fst)).trans
      (WordTime.map _ Glyph.fixed)
    refine (addresses.append transitions).congr (fun _ => rfl) ?_
    intro z
    rw [stepPieces, appendRequests, fixedRequests]
  have suffix : WordTime x (fun t => pieceRequests (q := q t) (k := k t)
      ((code [.table (List.ofFn (fun j => (y t (e t j)).toNat)), .emit]).map Sum.inl)) := by
    have entries := labels.trans (WordTime.bind _ labelEntry)
    refine (((WordTime.fixed x [Glyph.fixed .start]).append entries).append
      (WordTime.fixed x [Glyph.fixed .stop, Glyph.fixed .emit])).congr (fun _ => rfl) ?_
    intro t
    rw [fixedRequests, labelCode]
  refine ((initial.append steps).append suffix).congr (fun _ => rfl) ?_
  intro t
  change _ = pieceRequests (rowPieces (e t) (u t) (y t) (k t))
  rw [rowPieces, appendRequests, appendRequests, bindRequests, List.append_assoc]

#print axioms WordTime.generateRow

end Andreev.Bit
