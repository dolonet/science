import Grid.DirectCallWalk

/-! Process the witness tape of one comparison using its indexed
local questions. No question handler needs a geometric object at
this layer. Horn rounds replace their current vector in a tail loop. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan SignedHorn
open Dispatch (Meter)

private def fillBack {m : ℕ} (get : Fin m → Bool) :
    (k : ℕ) → k ≤ m → List Bool → List Bool
  | 0,_,out => out
  | k+1,h,out => fillBack get k (by omega) (get ⟨k,by omega⟩ :: out)

private theorem fillBack_eq {m : ℕ} (get : Fin m → Bool)
    (k : ℕ) (h : k ≤ m) (out : List Bool) :
    fillBack get k h out = List.ofFn (fun j : Fin k => get (j.castLE h)) ++ out := by
  induction k generalizing out with
  | zero => rfl
  | succ k ih =>
    rw [fillBack,ih,List.ofFn_succ',List.concat_eq_append,List.append_assoc]
    rfl

def callVector {m : ℕ} (get : Fin m → Bool) : Vector m :=
  ⟨fillBack get m le_rfl [], by simp [fillBack_eq]⟩

@[simp] theorem callVector_eq {m : ℕ} (get : Fin m → Bool) :
    (callVector get).val = List.ofFn get := by
  simp [callVector,fillBack_eq]

def nextCallVector {m : ℕ} (get : Job m → Bool) (k : Kind) (v : Vector m) : Vector m :=
  callVector (fun j => get (.propagate k v j))

def callRounds {m : ℕ} (get : Job m → Bool) (k : Kind) : ℕ → Vector m → Vector m
  | 0,v => v
  | i+1,v => callRounds get k i (nextCallVector get k v)

def initialCallVector (m : ℕ) : Vector m := ⟨List.replicate m false,List.length_replicate ..⟩

def localCallMeter {m : ℕ} (get : Job m → Bool) : Engine → List Bool → Meter (Bool × List Bool)
  | .plain,s => ⟨(false,s),0⟩
  | .horn k,s =>
    let rounds := (callLimit get).val / 2
    let v := callRounds get k rounds (initialCallVector m)
    ⟨(!get (.final k v),s), m+rounds*m+1⟩
  | .path,s => callPath get s
  | .counterexample,s => ⟨(get (.image (s.take m)),s.drop m),1⟩

def localCall {m : ℕ} (get : Job m → Bool) (b : Engine) : ReaderStep Bool :=
  fun s => (localCallMeter get b s).value

variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

private theorem initialCallVector_eq : initialCallVector X.card = fill (X:=X) (fun _ => false) := by
  apply Subtype.ext
  simp [initialCallVector,fill,List.ofFn_const]

private theorem nextCallVector_eq (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (get : Job X.card → Bool)
    (h : ∀ a : Fetch.Job X, get (question a) = Fetch.getBit P r f a)
    (k : Kind) (v : Vector X.card) :
    nextCallVector get k v = fill (X:=X) (fun j => Fetch.getBit P r f (.propagate k v j)) := by
  apply Subtype.ext
  rw [nextCallVector,callVector_eq]
  change List.ofFn (fun j => get (.propagate k v j)) =
    List.ofFn (fun j => Fetch.getBit P r f (.propagate k v j))
  exact congrArg (fun g : Fin X.card → Bool => List.ofFn g)
    (funext fun j => h (.propagate k v j))

private theorem callRounds_succ {m : ℕ} (get : Job m → Bool) (k : Kind)
    (i : ℕ) (v : Vector m) :
    callRounds get k (i+1) v = nextCallVector get k (callRounds get k i v) := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    change callRounds get k (i+1) (nextCallVector get k v) = _
    rw [ih]
    rfl

theorem callRounds_eq (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (get : Job X.card → Bool)
    (h : ∀ a : Fetch.Job X, get (question a) = Fetch.getBit P r f a)
    (k : Kind) (i : ℕ) :
    Fetch.vectors P r f k i = ⟨callRounds get k i (initialCallVector X.card),i*X.card⟩ := by
  induction i with
  | zero => simp [Fetch.vectors,callRounds,initialCallVector_eq]
  | succ i ih =>
    simp only [Fetch.vectors,ih,callRounds_succ,nextCallVector_eq P r f get h,Nat.succ_mul]

/-- The projected value and the nested-request count both agree with
Fetch for every witness bit string, including a truncated one. -/
theorem localCallMeter_eq (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (get : Job X.card → Bool) (b : Engine)
    (h : ∀ a : Fetch.Job X, get (question a) = Fetch.getBit P r f a) (s : List Bool) :
    localCallMeter get b s = Fetch.requestCall P r f b s := by
  cases b with
  | plain => rfl
  | path => exact callPath_eq P r f get h s
  | counterexample =>
    have hh : get (.image (s.take X.card)) = Fetch.getBit P r f (.image (s.take X.card)) :=
      h (.image (s.take X.card))
    simp only [localCallMeter,Fetch.requestCall,hh]
  | horn k =>
    simp only [localCallMeter,Fetch.requestCall,callLimit_eq P r f get h,callRounds_eq P r f get h]
    rw [show ∀ v, get (.final k v) = Fetch.getBit P r f (.final k v) from fun v => h (.final k v)]

theorem localCall_eq (P : Wire.Port F) (r : Wire.State X l) (f : Family)
    (get : Job X.card → Bool) (b : Engine)
    (h : ∀ a : Fetch.Job X, get (question a) = Fetch.getBit P r f a) :
    localCall get b = Wire.localBit P r f b := by
  funext s
  rw [localCall,localCallMeter_eq P r f get b h]
  exact (Fetch.request_spec P r f b s).1

end Grid.Physical.Direct
