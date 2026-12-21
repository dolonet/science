import OddRequest
import TruthTime

namespace Andreev.Bit

open Andreev.Network Andreev.Projection

/-- Combine two timed table constructions using a timed test on the request word. -/
theorem FieldRequest.split {I : Type*} (i : I → FieldRequest) {p : I → Prop}
    (test : WordTime (fun j => (i j).word) (fun j => [truthBit (p j)]))
    (yes : ∃ t : ∀ j : {j // p j}, (i j.val).Table,
      SingleTime (fun j : {j // p j} => (i j.val).word) (fun j => (i j.val).number) t)
    (no : ∃ t : ∀ j : {j // ¬p j}, (i j.val).Table,
      SingleTime (fun j : {j // ¬p j} => (i j.val).word) (fun j => (i j.val).number) t) :
    ∃ t : ∀ j, (i j).Table, SingleTime (fun j => (i j).word) (fun j => (i j).number) t := by
  classical
  obtain ⟨ty, hy⟩ := yes
  obtain ⟨tn, hn⟩ := no
  let t (j : I) : (i j).Table :=
    if h : p j then ty ⟨j, h⟩ else tn ⟨j, h⟩
  refine ⟨t, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · unfold TestTime
    exact test.truthCases
      (hy.output.cells.congr (fun _ => rfl) (fun j => by simp only [t, dif_pos j.property]))
      (hn.output.cells.congr (fun _ => rfl) (fun j => by simp only [t, dif_neg j.property]))
  · unfold MapTime
    exact test.truthCases
      (hy.output.addr.congr (fun _ => rfl) (fun j => by simp only [t, dif_pos j.property]))
      (hn.output.addr.congr (fun _ => rfl) (fun j => by simp only [t, dif_neg j.property]))
  · intro b
    unfold TestTime
    exact test.truthCases
      ((hy.output.labels b).congr (fun _ => rfl) (fun j => by simp only [t, dif_pos j.property]))
      ((hn.output.labels b).congr (fun _ => rfl) (fun j => by simp only [t, dif_neg j.property]))
  · let E := SingleAccept (fun j => (i j).c.accepted)
    have self := WordTime.self (fun e : E => wordPair (i e.1).word (List.ofFn e.2.val))
    refine (self.left.trans (test.reindex Sigma.fst)).truthCases ?_ ?_
    · let r (e : {e : E // p e.1}) :=
        (⟨⟨e.val.1, e.property⟩, e.val.2⟩ :
          SingleAccept (fun j : {j // p j} => (i j.val).c.accepted))
      exact (hy.forward.reindex r).congr (fun _ => rfl)
        (fun e => by simp only [r, t, dif_pos e.property])
    · let r (e : {e : E // ¬p e.1}) :=
        (⟨⟨e.val.1, e.property⟩, e.val.2⟩ :
          SingleAccept (fun j : {j // ¬p j} => (i j.val).c.accepted))
      exact (hn.forward.reindex r).congr (fun _ => rfl)
        (fun e => by simp only [r, t, dif_neg e.property])

#print axioms FieldRequest.split

end Andreev.Bit
