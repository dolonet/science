import MatrixVerifier

namespace Andreev.Bit

def putPrefix (n : ℕ) (w : List Bool) : List Bool :=
  List.replicate n true ++ false :: w

def readPrefix : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: w => readPrefix w + 1

def skipPrefix : List Bool → List Bool
  | [] => []
  | false :: w => w
  | true :: w => skipPrefix w

@[simp] theorem readPrefix_put (n : ℕ) (w : List Bool) :
    readPrefix (putPrefix n w) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readPrefix (putPrefix n w) + 1 = n + 1
    exact congrArg (· + 1) ih

@[simp] theorem skipPrefix_put (n : ℕ) (w : List Bool) :
    skipPrefix (putPrefix n w) = w := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [putPrefix, List.replicate_succ, skipPrefix] using ih

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]
  {x : I → List A} {w : I → List Bool} {n : I → ℕ}

theorem WordTime.readPrefix (bits : WordTime x w) :
    WordTime x (fun t => marks (Andreev.Bit.readPrefix (w t))) := by
  let step (active b : Bool) : Bool × List Unit :=
    (active && b, if active && b then [()] else [])
  have inactive (v : List Bool) : streamEval false step (fun _ => []) v = [] := by
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine (bits.trans (WordTime.stream w true step (fun _ => []))).congr (fun _ => rfl) ?_
  intro t
  induction w t with
  | nil => rfl
  | cons b v ih =>
    cases b
    · exact inactive v
    · simp only [streamEval, step, Bool.true_and, if_true, List.cons_append, List.nil_append,
        Andreev.Bit.readPrefix, marks_succ, ih]

theorem WordTime.skipPrefix (bits : WordTime x w) :
    WordTime x (fun t => Andreev.Bit.skipPrefix (w t)) := by
  let step (seen b : Bool) : Bool × List Bool :=
    (seen || !b, if seen then [b] else [])
  have after (v : List Bool) : streamEval true step (fun _ => []) v = v := by
    induction v with
    | nil => rfl
    | cons b v ih => exact congrArg (b :: ·) ih
  refine (bits.trans (WordTime.stream w false step (fun _ => []))).congr (fun _ => rfl) ?_
  intro t
  induction w t with
  | nil => rfl
  | cons b v ih =>
    cases b
    · exact after v
    · exact ih

theorem WordTime.putPrefix (count : WordTime x (fun t => marks (n t)))
    (bits : WordTime x w) : WordTime x (fun t => Andreev.Bit.putPrefix (n t) (w t)) := by
  have prefixBits := count.trans (WordTime.map (fun t => marks (n t)) (fun _ => true))
  refine (prefixBits.append (bits.trans (WordTime.prefix w [false]))).congr (fun _ => rfl) ?_
  intro t
  simp [Andreev.Bit.putPrefix, marks]

theorem WordTime.take {v : I → List B} (bits : WordTime x v)
    (count : WordTime x (fun t => marks (n t))) : WordTime x (fun t => (v t).take (n t)) := by
  have excess := (bits.trans (WordTime.length v)).sub count
  have kept := (bits.trans (WordTime.reverse v)).drop excess
  refine (kept.trans (WordTime.reverse _)).congr (fun _ => rfl) ?_
  intro t
  have split := congrArg List.reverse (List.take_append_drop (n t) (v t))
  rw [List.reverse_append] at split
  rw [← split, ← List.length_drop, ← List.length_reverse ((v t).drop (n t)),
    List.drop_left, List.reverse_reverse]

#print axioms putPrefix
#print axioms readPrefix
#print axioms skipPrefix
#print axioms readPrefix_put
#print axioms skipPrefix_put
#print axioms WordTime.readPrefix
#print axioms WordTime.skipPrefix
#print axioms WordTime.putPrefix
#print axioms WordTime.take

end Andreev.Bit
