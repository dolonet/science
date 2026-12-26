import Grid.ClosedPower
import Grid.ClosedPrint

/-! Count the fixed number of rows of a signed tag and write the exact
BookTape header from its prepared counters. The output is append-only. -/
namespace Grid.Closed.Print
open Code Macro Register CircuitTape Complexity.Stream

private theorem manyInc {α : Type} (src : List α) (input : Tape) (w : ℕ) (v : Values r)
    (hv : Fits v w) (i : Fin r) (hf : v i+src.length < 2^w) :
    Changes (commands (src.map (fun _ => bumpFixed i))) input w v [] (Function.update v i (v i+src.length)) := by
  induction src generalizing v with
  | nil =>
    simp only [List.map_nil,commands,List.length_nil,Nat.add_zero,Function.update_eq_self]
    exact .skip _
  | cons a t ih =>
    have he : v i+1 < 2^w := by simp only [List.length_cons] at hf; omega
    have hb := inc_changes input w v hv i he
    let n := Function.update v i (v i+1)
    have hn : n i+t.length < 2^w := by simp [n] ; simp only [List.length_cons] at hf; omega
    have hh := ih n (updates_fit hv i _ he) hn
    simpa [n,Nat.add_right_comm,Function.update_idem,commands] using hb.seq hh

theorem recordCount_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) (i : Fin r) (tag : Tag)
    (hf : v i + (rawRecord (tag,load 0 0 0 0 0 0)).length < 2^w) :
    Changes (recordCount i tag) input w v [] (Function.update v i (v i+(code tag).length)) :=
  manyInc (code tag) input w v hv i (by simpa [rawRecord] using hf)

theorem unaryFrom_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) {i j : Fin r} (h : i ≠ j) :
    Changes (unaryFrom i j) input w v (ScanDigits.unary (v i)) (Function.update v j 0) := by
  have hw := unaryFrom_eval (bank input w v) h (digits w (v i)) (digits w (v j)) (by simp)
  have hz : List.replicate w false = digits w 0 := digits_of_value (by simp) (little_zeros w)
  rwa [digits_value _ _ (hv i),setWord_eq (bank_AtWord input w v i),setWord_eq (bank_AtWord input w v j),
    digits_length,hz,bank_set] at hw

theorem header_changes (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    (p : Workspace r) {B terms n width : Fin r} (hB : B ≠ p.scratch) (ht : terms ≠ p.scratch)
    (hn : n ≠ p.scratch) (hw : width ≠ p.scratch) :
    Changes (header p B terms n width) input w v
      (BookTape.headers (v B) (v terms) 1 (v n) (v width)) (Function.update v p.scratch 0) := by
  let u := Function.update v p.scratch 0
  have hu : Fits u w := updates_fit hv p.scratch 0 (Nat.two_pow_pos w)
  have ha := unaryFrom_changes input w v hv hB
  have hb := unaryFrom_changes input w u hu ht
  have hc := fixedBits_eval (bank input w u) [true,false]
  have hd := unaryFrom_changes input w u hu hn
  have he := unaryFrom_changes input w u hu hw
  have hh : Function.update u p.scratch 0 = u := by simp [u,Function.update_idem]
  rw [hh] at hb hd he
  simpa only [header,BookTape.headers,ScanDigits.header,ScanDigits.unary,List.append_assoc,u,
    Function.update_noteq ht,Function.update_noteq hn,Function.update_noteq hw] using
    ha.seq (hb.seq (hc.seq (hd.seq he)))

end Grid.Closed.Print
