import Grid.RSpaceFrames

/-! The loop keeps one frame with the next index, remaining count and
frozen cap. Each executed iteration evaluates the body, clips the
result, and replaces the frame. The count bounds actual visits. -/
namespace Grid.Register.RSpace

def Input.Short (I : Input) (m : ℕ) : Prop := I.bits.length ≤ m ∧ I.vector.length ≤ m

theorem Input.Short.raise {I : Input} {m n : ℕ} (h : I.Short m) (hm : m ≤ n) : I.Short n :=
  ⟨h.1.trans hm,h.2.trans hm⟩

def Evaluates (p : Expr) : Prop :=
  ∀ (I : Input) (b : Bank) (k : List Frame) (m cap : ℕ),
    I.Short m → Bounded b m → Bounded (saved k) cap → allowance p m ≤ cap →
    let value := p.eval (I.store b)
    value ≤ allowance p m ∧ ∃ n ≤ allowance p m,
      Trace I cap (room (depth p) b.length+(saved k).length) n (enter p b k) (ret value k)

def iterateFrom (I : Input) (p : Expr) (b : Bank) (cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,a => a
  | n+1,i,a => iterateFrom I p b cap n (i+1) (min cap (p.eval (I.store (a::i::b))))

theorem iterateFrom_le (I : Input) (p : Expr) (b : Bank) (cap n i a m : ℕ)
    (hc : cap ≤ m) (ha : a ≤ m) : iterateFrom I p b cap n i a ≤ m := by
  induction n generalizing i a with
  | zero => exact ha
  | succ _ ih => exact ih _ _ ((min_le_left ..).trans hc)

private theorem iterate_first (f : ℕ → ℕ → ℕ) (n i a : ℕ) :
    iterate (fun j => f (i+j)) a (n+1) = iterate (fun j => f (i+1+j)) (f i a) n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    change f (i+(n+1)) (iterate (fun j => f (i+j)) a (n+1)) =
      f (i+1+n) (iterate (fun j => f (i+1+j)) (f i a) n)
    rw [ih,show i+(n+1) = i+1+n from by omega]

theorem iterateFrom_eval (I : Input) (p : Expr) (b : Bank) (cap n i a : ℕ) :
    iterateFrom I p b cap n i a =
      iterate (fun j z => min cap (p.eval ((I.store b).push (i+j) |>.push z))) a n := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    let f (j z : ℕ) := min cap (p.eval ((I.store b).push j |>.push z))
    change iterateFrom I p b cap (n+1) i a = iterate (fun j => f (i+j)) a (n+1)
    rw [iterateFrom,iterate_first f,ih]
    simp only [f,Input.push]

theorem loop_run (p : Expr) (hp : Evaluates p) (I : Input) (b : Bank) (k : List Frame)
    (m cap ceiling d : ℕ) (hi : I.Short m) (hb : Bounded b m) (hk : Bounded (saved k) cap)
    (hm : m ≤ cap) (hc : ceiling ≤ m) (hbody : allowance p m ≤ cap) (hd : depth p+1 ≤ d)
    (n i a : ℕ) (hcount : i+n ≤ m) (ha : a ≤ m) :
    ∃ c ≤ n*(allowance p m+1), Trace I cap (room d b.length+(saved k).length) c
      (nextIteration p b ceiling i n a k) (ret (iterateFrom I p b ceiling n i a) k) := by
  induction n generalizing i a with
  | zero => exact ⟨0,by simp,.here (ret_within (ha.trans hm) hk)⟩
  | succ n ih =>
    let f := Frame.iteration i n ceiling p b
    let v := p.eval (I.store (a::i::b))
    have hf : Bounded (scalars f) cap :=
      (((hb.raise hm).push (hc.trans hm)).push (by omega : n ≤ cap)).push (by omega : i ≤ cap)
    have hk' : Bounded (saved (f::k)) cap := saved_push hk hf
    obtain ⟨_,t,ht,hT⟩ := hp I (a::i::b) (f::k) m cap hi ((hb.push (by omega)).push ha) hk' hbody
    have H := hT.raise le_rfl (call_space (p:=p) (n:=b.length) (args:=a::i::b) (f:=f) (k:=k) hd
      (by simp) (by simp [f,scalars]))
    have ha' : min ceiling v ≤ m := (min_le_left ..).trans hc
    obtain ⟨u,hu,hU⟩ := ih (i+1) (min ceiling v) (by omega) ha'
    have W : Within cap (room d b.length+(saved k).length) (ret v (f::k)) := H.last
    have step : transition I (ret v (f::k)) = some (nextIteration p b ceiling (i+1) n (min ceiling v) k) := rfl
    refine ⟨t+(u+1),?_,H.thenTrace (.step W step hU)⟩
    rw [Nat.succ_mul]
    omega

end Grid.Register.RSpace
