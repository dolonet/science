import Grid.ClosedDec

/-! A verified counted loop over a physical binary counter. The body
is a closed command. The termination proof says how it changes the
counter and does not provide any implementation or resource oracle. -/
namespace Grid.Closed
open Code CircuitTape CircuitRun
namespace Macro

def AtWord (s : Store r) (i : Fin r) (l : List Bool) : Prop := s.work i = Tape.start l

theorem setWord_eq {s : Store r} {i : Fin r} {l : List Bool} (h : AtWord s i l) :
    s.setHead (.work i) (Tape.start l) = s := by
  rw [← h]
  exact Store.setHead_self s (.work i)

def selected (i : Fin r) (s : Store r) (l : List Bool) : Store r := s.setHead (.work i) (seekTape [] l)

theorem focus_eval {i : Fin r} {s : Store r} {l : List Bool} (h : AtWord s i l) :
    Eval (seekOne i) s [] (selected i s l) := by
  have h₁ := seekOne_eval s i [] l
  change Eval (seekOne i) (s.setHead (.work i) (Tape.start l)) [] (selected i s l) at h₁
  rwa [setWord_eq h] at h₁

theorem restore_eval {i : Fin r} {s : Store r} {l : List Bool} (h : AtWord s i l) :
    Eval (rewind (.work i)) (selected i s l) [] s := by
  have hw := rewind_eval (selected i s l) (.work i)
  simpa only [selected,Store.get_setHead,seekTape_bits,List.reverse_nil,List.nil_append,
    Store.setHead_setHead,setWord_eq h] using hw

inductive Iterations (i : Fin r) (p : Code r) : Store r → List Bool → Store r → Prop
  | stop {s l} : AtWord s i l → littleValue l = 0 → Iterations i p s [] s
  | step {s t u l x y} : AtWord s i l → 0 < littleValue l → Eval p s x t →
      Iterations i p t y u → Iterations i p s (x++y) u

def countedBody (i : Fin r) (p : Code r) := rewind (.work i) ≫ₛ p ≫ₛ seekOne i

theorem Iterations.spin {i : Fin r} {p : Code r} {s t : Store r} {x : List Bool}
    (h : Iterations i p s x t) : ∃ a b, AtWord s i a ∧ AtWord t i b ∧
      Eval (.repeatWhile (.not (.endmark (.work i))) (countedBody i p)) (selected i s a) x (selected i t b) := by
  induction h with
  | @stop s l hw hz =>
    refine ⟨l,l,hw,hw,.stop ?_⟩
    simp [selected,Test.eval,(seekOne_zero l).mpr hz]
  | @step s t u l x y hw hn hp _ ih =>
    obtain ⟨a,b,ha,hb,hl⟩ := ih
    have he : (seekTape [] l).endmark = false := Bool.eq_false_iff.mpr (fun z => Nat.ne_of_gt hn ((seekOne_zero l).mp z))
    refine ⟨l,b,hw,hb,.again ?_ ?_ hl⟩
    · simp [selected,Test.eval,he]
    · simpa only [countedBody,List.nil_append,List.append_nil] using
        (restore_eval hw).seq (hp.seq (focus_eval ha))

theorem Iterations.eval {i : Fin r} {p : Code r} {s t : Store r} {x : List Bool}
    (h : Iterations i p s x t) : Eval (repeatPositive i p) s x t := by
  obtain ⟨a,b,ha,hb,hl⟩ := h.spin
  simpa only [repeatPositive,countedBody,List.append_nil,List.nil_append] using
    (focus_eval ha).seq (hl.seq (restore_eval hb))

@[simp] theorem repeatPositive_noExtend (i : Fin r) (p : Code r) :
    (repeatPositive i p).noExtend = p.noExtend := by simp [repeatPositive,seekOne,rewind,move,noExtend,Atom.noExtend]

def addStep (dest count : Fin r) := bumpFixed dest ≫ₛ decrement count

def subStep (dest count : Fin r) := decrement dest ≫ₛ decrement count

def addUsing (dest count : Fin r) : Code r := repeatPositive count (addStep dest count)

def subUsing (dest count : Fin r) : Code r := repeatPositive count (subStep dest count)

theorem addUsing_value (s : Store r) {i j : Fin r} (hij : i ≠ j) (a b : List Bool)
    (hf : littleValue a + littleValue b < 2^a.length) :
    ∃ c d : List Bool, c.length = a.length ∧ d.length = b.length ∧
      littleValue c = littleValue a + littleValue b ∧ littleValue d = 0 ∧
      Eval (addUsing i j) ((s.setHead (.work i) (Tape.start a)).setHead (.work j) (Tape.start b)) []
        ((s.setHead (.work i) (Tape.start c)).setHead (.work j) (Tape.start d)) := by
  have hd : (Head.work i : Head r) ≠ .work j := fun e => hij (Head.work.inj e)
  suffices hh : ∃ c d : List Bool, c.length = a.length ∧ d.length = b.length ∧
      littleValue c = littleValue a + littleValue b ∧ littleValue d = 0 ∧
      Iterations j (addStep i j) ((s.setHead (.work i) (Tape.start a)).setHead (.work j) (Tape.start b)) []
        ((s.setHead (.work i) (Tape.start c)).setHead (.work j) (Tape.start d)) by
    obtain ⟨c,d,hc,he,hv,hz,h⟩ := hh
    exact ⟨c,d,hc,he,hv,hz,h.eval⟩
  generalize he : littleValue b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    have hb : AtWord ((s.setHead (.work i) (Tape.start a)).setHead (.work j) (Tape.start b)) j b := by
      exact Store.work_setHead_work ..
    by_cases hz : n = 0
    · refine ⟨a,b,rfl,rfl,?_,he.trans hz,.stop hb (he.trans hz)⟩
      omega
    · let u := increment a
      let v := decValue b
      have hp := bumpFixed_eval (s.setHead (.work j) (Tape.start b)) i a (by omega)
      rw [Store.setHead_comm _ (.work j) (.work i) _ _ hd.symm,
        Store.setHead_comm _ (.work j) (.work i) (Tape.start b) (Tape.start u) hd.symm] at hp
      have hq := decrement_eval (s.setHead (.work i) (Tape.start u)) j b
      have hv : littleValue v < n := by simp [v,decValue_value,he]; omega
      have hu : u.length = a.length := by
        have hs := hp.size (bumpFixed_noExtend i) i
        rw [Store.setHead_comm _ (.work i) (.work j) _ _ hd,
          Store.setHead_comm _ (.work i) (.work j) (Tape.start a) _ hd] at hs
        simpa only [Store.work_setHead_work,Tape.start_size] using hs
      have hm : littleValue u + littleValue v < 2^u.length := by
        rw [hu,show littleValue u = littleValue a + 1 from increment_value a,
          show littleValue v = littleValue b-1 from decValue_value b]
        omega
      obtain ⟨c,d,hc,hl,hr,hdz,ht⟩ := ih (littleValue v) hv u v hm rfl
      refine ⟨c,d,hc.trans hu,hl.trans (decValue_length b),?_,hdz,?_⟩
      · rw [hr,show littleValue u = littleValue a + 1 from increment_value a,
          show littleValue v = littleValue b-1 from decValue_value b]
        omega
      · exact .step hb (by omega) (hp.seq hq) ht

theorem subUsing_value (s : Store r) {i j : Fin r} (hij : i ≠ j) (a b : List Bool) :
    ∃ c d : List Bool, c.length = a.length ∧ d.length = b.length ∧
      littleValue c = littleValue a - littleValue b ∧ littleValue d = 0 ∧
      Eval (subUsing i j) ((s.setHead (.work i) (Tape.start a)).setHead (.work j) (Tape.start b)) []
        ((s.setHead (.work i) (Tape.start c)).setHead (.work j) (Tape.start d)) := by
  have hd : (Head.work i : Head r) ≠ .work j := fun e => hij (Head.work.inj e)
  suffices hh : ∃ c d : List Bool, c.length = a.length ∧ d.length = b.length ∧
      littleValue c = littleValue a - littleValue b ∧ littleValue d = 0 ∧
      Iterations j (subStep i j) ((s.setHead (.work i) (Tape.start a)).setHead (.work j) (Tape.start b)) []
        ((s.setHead (.work i) (Tape.start c)).setHead (.work j) (Tape.start d)) by
    obtain ⟨c,d,hc,he,hv,hz,h⟩ := hh
    exact ⟨c,d,hc,he,hv,hz,h.eval⟩
  generalize he : littleValue b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    have hb : AtWord ((s.setHead (.work i) (Tape.start a)).setHead (.work j) (Tape.start b)) j b := by
      exact Store.work_setHead_work ..
    by_cases hz : n = 0
    · refine ⟨a,b,rfl,rfl,?_,he.trans hz,.stop hb (he.trans hz)⟩
      omega
    · let u := decValue a
      let v := decValue b
      have hp := decrement_eval (s.setHead (.work j) (Tape.start b)) i a
      rw [Store.setHead_comm _ (.work j) (.work i) _ _ hd.symm,
        Store.setHead_comm _ (.work j) (.work i) (Tape.start b) (Tape.start u) hd.symm] at hp
      have hq := decrement_eval (s.setHead (.work i) (Tape.start u)) j b
      have hv : littleValue v < n := by simp [v,decValue_value,he]; omega
      obtain ⟨c,d,hc,hl,hr,hdz,ht⟩ := ih (littleValue v) hv u v rfl
      refine ⟨c,d,hc.trans (decValue_length a),hl.trans (decValue_length b),?_,hdz,?_⟩
      · rw [hr,show littleValue u = littleValue a-1 from decValue_value a,
          show littleValue v = littleValue b-1 from decValue_value b]
        omega
      · exact .step hb (by omega) (hp.seq hq) ht

end Macro
end Grid.Closed
