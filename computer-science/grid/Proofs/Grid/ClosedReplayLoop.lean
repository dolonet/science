import Grid.ClosedDeliver

/-! A physical loop replays a mathematical event list in index
order. It maintains the exact first-pass row count or emits the
concatenation of second-pass rows. Events themselves are proof data. -/
namespace Grid.Closed.Graph
open Register Code Complexity.Stream

theorem rawRows_append (k n : ℕ) (xs ys : List Record) :
    rawRows k n (xs++ys) = rawRows k n xs ++ rawRows k n ys := by
  simp [rawRows,BookTape.rowTape,List.append_bind]

theorem sendRows_append (p : Bool) (k n : ℕ) (xs ys : List Record) :
    sendRows p k n (xs++ys) = sendRows p k n xs ++ sendRows p k n ys := by
  cases p <;> simp [sendRows,rawRows_append]

theorem sendCount_append (p : Bool) (xs ys : List Record) :
    sendCount p (xs++ys) = sendCount p xs+sendCount p ys := by
  cases p <;> simp [sendCount,rowCount,List.append_bind]

def replayPrefix (event : ℕ → List Record) (n : ℕ) : List Record :=
  (List.range' 0 n).bind event

theorem replayPrefix_succ (event : ℕ → List Record) (n : ℕ) :
    replayPrefix event (n+1) = replayPrefix event n ++ event n := by
  simp [replayPrefix,List.range'_1_concat,List.append_bind]

theorem replayCount_mono (p : Bool) (event : ℕ → List Record) {j n : ℕ} (h : j ≤ n) :
    sendCount p (replayPrefix event j) ≤ sendCount p (replayPrefix event n) := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    by_cases h' : j ≤ n
    · rw [replayPrefix_succ,sendCount_append]
      exact (ih h').trans (Nat.le_add_right ..)
    · have hJ : j = n+1 := by omega
      subst j
      rfl

theorem emit_prefix (p : Bool) (k n : ℕ) (l : List ℕ) (event : ℕ → List Record) :
    l.bind (fun j => sendRows p k n (event j)) = sendRows p k n (l.bind event) := by
  induction l with
  | nil => cases p <;> rfl
  | cons j l ih => simp only [List.cons_bind,sendRows_append,ih]

structure ReplayLoop (r : ℕ) where
  range : RangeLoop r
  counter : Fin r
  ctrOther : range.cmp.Other counter
  ctrDistinct : counter ≠ range.cur

namespace ReplayLoop

def Polled (L : ReplayLoop 96) (printing : Bool) (k n endAt : ℕ) (I : Values 96 → Prop)
    (event : ℕ → List Record) (p : Program) (input : Grid.Closed.Tape) (w : ℕ) : Prop :=
  ∀ v, Fits v w → I v → v L.range.limit = endAt → v L.range.cur < endAt →
    v L.range.cmp.flag < 2 →
    v L.counter+sendCount printing (event (v L.range.cur)) < 2^w →
    ∃ z, Fits z w ∧ I z ∧ z L.range.limit = endAt ∧ z L.range.cur = v L.range.cur ∧
      z L.range.cmp.flag < 2 ∧ z L.counter = v L.counter+sendCount printing (event (v L.range.cur)) ∧
      Changes p input w v (sendRows printing k n (event (v L.range.cur))) z

theorem program_changes (L : ReplayLoop 96) (printing : Bool) (k n endAt : ℕ)
    (I : Values 96 → Prop) (stable : L.range.Stable (fun _ => I))
    (event : ℕ → List Record) (p : Program) (input : Grid.Closed.Tape) (w : ℕ) (hw : 0 < w)
    (poll : L.Polled printing k n endAt I event p input w)
    (v : Values 96) (hv : Fits v w) (hI : I v) (hV : v L.range.cur = 0) (hN : v L.range.limit = endAt)
    (hf : v L.range.cmp.flag < 2) (hC : v L.counter+sendCount printing (replayPrefix event endAt) < 2^w) :
    ∃ z, Fits z w ∧ I z ∧ z L.range.limit = endAt ∧ z L.range.cur = endAt ∧ z L.range.cmp.flag = 0 ∧
      z L.counter = v L.counter+sendCount printing (replayPrefix event endAt) ∧
      Changes (L.range.program p) input w v (sendRows printing k n (replayPrefix event endAt)) z := by
  let J (i : ℕ) (z : Values 96) :=
    I z ∧ z L.range.limit = endAt ∧ z L.counter = v L.counter+sendCount printing (replayPrefix event i)
  have hS : L.range.Stable J := by
    intro i a b h ⟨hIa,hLa,hCa⟩
    exact ⟨stable i a b h hIa,(h _ L.range.distinct.symm L.range.limitOther).trans hLa,
      (h _ L.ctrDistinct L.ctrOther).trans hCa⟩
  have hBody : L.range.Body p input w J (fun j => sendRows printing k n (event j)) := by
    intro a ha ⟨hIa,hLa,hCa⟩ hlt hF
    rw [hLa] at hlt
    have H := replayCount_mono printing event (show a L.range.cur+1 ≤ endAt by omega)
    rw [replayPrefix_succ,sendCount_append] at H
    obtain ⟨z,hz,hIz,hLz,hZcur,hZflag,hZcnt,hZE⟩ := poll a ha hIa hLa hlt hF (by rw [hCa]; omega)
    refine ⟨z,hz,⟨hIz,hLz,?_⟩,hZcur,hLz.trans hLa.symm,hZflag,hZE⟩
    rw [hZcnt,hCa,replayPrefix_succ,sendCount_append,Nat.add_assoc]
  have hJ : J (v L.range.cur) v := by
    rw [hV]
    refine ⟨hI,hN,?_⟩
    change v L.counter = v L.counter+sendCount printing []
    cases printing <;> rfl
  obtain ⟨z,hz,hJ',hzI,hzL,hzF,hzE⟩ := L.range.program_changes p input w hw J hS _ hBody v hv hJ (by rw [hV]; omega) hf
  rw [hN] at hJ' hzI hzL
  rw [hV,hN,Nat.sub_zero,emit_prefix] at hzE
  exact ⟨z,hz,hJ'.1,hzL,hzI,hzF,hJ'.2.2,hzE⟩

end ReplayLoop
end Grid.Closed.Graph
