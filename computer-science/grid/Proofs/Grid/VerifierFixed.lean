import Grid.Verifier

/-!
A single fixed-length formula per screen, budget length and shift convention.
The header is one-hot and names a number of records between zero and N.
The unused suffix must be zero. Every other bit is checked by the variable
length verifier. The split between header and payload is fixed by the screen.
-/
namespace Grid.Verifier.Fixed
open Finset Gate

abbrev Circuit (I : Type) := Σ n, Gate I n

section
variable {I J : Type} (f : J → Circuit I)
def anyList : List J → Circuit I
  | [] => ⟨1,lit false⟩
  | j::js => ⟨_,either (f j).2 (anyList js).2⟩

theorem any_spec (x : I → Bool) (l : List J) :
    eval x (anyList f l).2 = true ↔ ∃ j ∈ l, eval x (f j).2 = true := by
  induction l with
  | nil => simp [anyList]
  | cons j l ih =>
    rw [anyList]
    simp only [eval_either,ih]
    simp

theorem any_bound {B : ℕ} (h : ∀ j, (f j).2.cost ≤ B) (l : List J) :
    (anyList f l).2.cost ≤ 1 + l.length*(B+1) := by
  induction l with
  | nil => simp [anyList,cost]
  | cons j l ih =>
    rw [anyList,List.length_cons,Nat.succ_mul]
    change (f j).2.cost + (anyList f l).2.cost + 1 ≤ _
    have := h j
    omega
end

abbrev Count (n : ℕ) := Fin (2^n+1)
def capacity (n : ℕ) := 2^n * width n
abbrev Data (n : ℕ) := Fin (capacity n)
def used {n : ℕ} (r : Count n) := r.val * width n

theorem room {n : ℕ} (r : Count n) : used r ≤ capacity n :=
  Nat.mul_le_mul_right _ (Nat.le_of_lt_succ r.isLt)

def slot {n : ℕ} (r : Count n) (i : Fin (used r)) : Data n :=
  ⟨i.val,lt_of_lt_of_le i.isLt (room r)⟩

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G} {k : ℕ}

abbrev Input (X : Finset G) (k : ℕ) :=
  Fin k ⊕ Count X.card ⊕ Data X.card ⊕ Address X

def fill (b : Fin k → Bool) (t : Count X.card → Bool)
    (w : Data X.card → Bool) (f : Address X → Bool) : Input X k → Bool
  | .inl a => b a
  | .inr (.inl r) => t r
  | .inr (.inr (.inl i)) => w i
  | .inr (.inr (.inr E)) => f E

def wire (X : Finset G) (k : ℕ) (r : Count X.card) : Pins X (used r) k → Input X k
  | .inl a => .inl a
  | .inr (.inl i) => .inr (.inr (.inl (slot r i)))
  | .inr (.inr E) => .inr (.inr (.inr E))

noncomputable def branch (X : Finset G) (full : Bool) (k : ℕ) (r : Count X.card) :
    Circuit (Input X k) :=
  ⟨_,both (every fun j : Count X.card =>
        same (bit (.inr (.inl j))) (lit (decide (j = r))))
    (both (every fun i : Data X.card =>
        nand (lit (decide (used r ≤ i.val))) (bit (.inr (.inr (.inl i)))))
      (rewire (wire X k r) (formula X full (used r) k).2))⟩

noncomputable def check (X : Finset G) (full : Bool) (k : ℕ) :=
  anyList (branch X full k) Finset.univ.toList

def accepts (X : Finset G) (full : Bool) (b : Fin k → Bool) (t : Count X.card → Bool)
    (w : Data X.card → Bool) (f : Address X → Bool) : Prop :=
  eval (fill b t w f) (check X full k).2 = true

theorem spec (full : Bool) (b : Fin k → Bool) (t : Count X.card → Bool)
    (w : Data X.card → Bool) (f : Address X → Bool) :
    accepts X full b t w f ↔ ∃ r : Count X.card,
       (∀ j, t j = true ↔ j = r) ∧ (∀ i, ¬ (used r ≤ i.val ∧ w i = true)) ∧
       verify X full b (w ∘ slot r) f = true := by
  have he (r : Count X.card) :
      fill b t w f ∘ wire X k r = assign b (w ∘ slot r) f := by
    funext j
    rcases j with i|i|E <;> rfl
  rw [accepts,check,any_spec]
  simp only [mem_toList,mem_univ,true_and,branch,eval_both,eval_every,eval_same,eval_bit,
    eval_nand,eval_lit,decide_eq_true_eq,rewire_eval,he,verify]
  rfl

theorem complete_branch (full : Bool) (b : Fin k → Bool) (f : Address X → Bool)
    (r : Count X.card) (v : Fin (used r) → Bool) (hv : verify X full b v f = true) :
    ∃ t w, accepts X full b t w f := by
  let w := fun i : Data X.card => if h : i.val < used r then v ⟨i.val,h⟩ else false
  refine ⟨fun i => decide (i=r),w,(spec ..).mpr ⟨r,?_,?_,?_⟩⟩
  · simp
  · intro i h
    have := h.2
    simp [w,Nat.not_lt_of_le h.1] at this
  · have hh : w ∘ slot r = v := by
      funext i
      simp [w,slot,i.isLt]
    rwa [hh]

theorem correct (o : Anchor G) (hx : X.Nonempty) (full : Bool) (b : Fin k → Bool)
    (f : Address X → Bool) :
    Certificate.Dictionary X full
      ((univ.filter (fun E : Address X => f E = true)).image Subtype.val)
      (Complexity.Projection.value b) ↔ ∃ t w, accepts X full b t w f := by
  constructor
  · intro h
    obtain ⟨l,_,w,hw⟩ := complete o hx full b f h
    obtain ⟨hs,_⟩ := (verify_spec ..).mp hw
    let r : Count X.card := ⟨l/width X.card,Nat.lt_succ_of_le hs.2⟩
    have hu : l = used r := hs.1
    have general (m : ℕ) (hm : m = used r) (v : Fin m → Bool)
        (hv : verify X full b v f = true) : ∃ t w, accepts X full b t w f := by
      subst m
      exact complete_branch full b f r v hv
    exact general l hu w hw
  · rintro ⟨t,w,h⟩
    obtain ⟨r,_,_,hv⟩ := (spec ..).mp h
    exact sound full b _ f hv

end Grid.Verifier.Fixed
