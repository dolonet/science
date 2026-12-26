import Grid.VerifierScan

/-!
The witness is a single string of arbitrary length. A record occupies
two masks and a square bit matrix. The layout rejects partial records and
more than one record per possible image. Layouts are fixed by lengths, mode
and screen. In particular neither indexing nor compiling a layout inspects
the budget bits, witness bits or truth table.
-/
namespace Grid.Verifier
open Finset Gate

namespace Gate
variable {I J : Type} {a : ℕ}

def rewire (h : I → J) : {n : ℕ} → Gate I n → Gate J n
  | _, bit i => bit (h i)
  | _, lit b => lit b
  | _, op g p q => op g (rewire h p) (rewire h q)

theorem rewire_eval (x : J → Bool) (h : I → J) (p : Gate I a) :
    eval x (rewire h p) = eval (x ∘ h) p := by
  induction p with
  | bit | lit => rfl
  | op _ _ _ hp hq => simp [eval,rewire,hp,hq]

end Gate

def width (n : ℕ) := 2*n + n^2
def wellSized (n l : ℕ) : Prop :=
  l = (l / width n) * width n ∧ l / width n ≤ 2^n

instance (n l : ℕ) : Decidable (wellSized n l) := by unfold wellSized; infer_instance

theorem packed_size {n r : ℕ} (hn : 0 < n) (hr : r ≤ 2^n) :
    wellSized n (r*width n) ∧ r*width n / width n = r := by
  have hw : 0 < width n := by unfold width; omega
  unfold wellSized
  rw [Nat.mul_div_cancel _ hw]
  exact ⟨⟨rfl,hr⟩,rfl⟩

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G} {r k l : ℕ}

theorem payload_length (X : Finset G) (r : ℕ) :
    Fintype.card (Fin r × Field X) = r * width X.card := by
  rw [Fintype.card_prod,Fintype.card_fin]; apply congrArg (Nat.mul r)
  simp [Field,Pair,Fintype.card_sum,Fintype.card_prod,width]
  ring

noncomputable def index (X : Finset G) {l r : ℕ} (h : l = r*width X.card) :
    (Fin r × Field X) ≃ Fin l :=
  (Fintype.equivFin _).trans (finCongr ((payload_length X r).trans h.symm))

def unpack (e : (Fin r × Field X) ≃ Fin l) (w : Fin l → Bool) : Payload X r :=
  fun i j => w (e (i,j))

def pack (e : (Fin r × Field X) ≃ Fin l) (w : Payload X r) : Fin l → Bool :=
  fun i => w (e.symm i).1 (e.symm i).2

theorem pack_spec (e : (Fin r × Field X) ≃ Fin l) (w : Payload X r) :
    unpack e (pack e w) = w := by
  funext i j
  simp [unpack,pack]

abbrev Pins (X : Finset G) (l k : ℕ) := Fin k ⊕ Fin l ⊕ Address X

def route (k : ℕ) (e : (Fin r × Field X) ≃ Fin l) : Port X r k → Pins X l k
  | .inl a => .inl a
  | .inr (.inl ij) => .inr (.inl (e ij))
  | .inr (.inr E) => .inr (.inr E)

def assign (b : Fin k → Bool) (w : Fin l → Bool) (f : Address X → Bool) :
    Pins X l k → Bool
  | .inl a => b a
  | .inr (.inl i) => w i
  | .inr (.inr E) => f E

theorem routed (e : (Fin r × Field X) ≃ Fin l) (b : Fin k → Bool) (w : Fin l → Bool)
    (f : Address X → Bool) :
    assign b w f ∘ route k e = input b (unpack e w) f := by
  funext j
  rcases j with i|⟨i,j⟩|E <;> rfl

noncomputable def formula (X : Finset G) (full : Bool) (l k : ℕ) :
    Σ n, Gate (Pins X l k) n :=
  if h : wellSized X.card l then
    ⟨_,rewire (route k (index X h.1)) (body X full (l / width X.card) k)⟩
  else ⟨1,lit false⟩

noncomputable def verify (X : Finset G) (full : Bool) (b : Fin k → Bool)
    (w : Fin l → Bool) (f : Address X → Bool) :=
  eval (assign b w f) (formula X full l k).2

theorem verify_spec (full : Bool) (b : Fin k → Bool) (w : Fin l → Bool)
    (f : Address X → Bool) :
    verify X full b w f = true ↔ ∃ h : wellSized X.card l,
      Correct X full b (unpack (index X h.1) w) f := by
  unfold verify formula
  by_cases h : wellSized X.card l
  · rw [dif_pos h]
    dsimp only
    rw [rewire_eval,routed,body_spec]
    exact ⟨fun p => ⟨h,p⟩,fun ⟨_,p⟩ => p⟩
  · rw [dif_neg h]; simp [h]

theorem malformed (full : Bool) (b : Fin k → Bool) (w : Fin l → Bool)
    (f : Address X → Bool) (h : ¬wellSized X.card l) :
    verify X full b w f = false := by rw [verify,formula,dif_neg h]; rfl

theorem sound (full : Bool) (b : Fin k → Bool) (w : Fin l → Bool) (f : Address X → Bool)
    (hv : verify X full b w f = true) :
    Certificate.Dictionary X full
      ((univ.filter (fun E : Address X => f E = true)).image Subtype.val)
      (Complexity.Projection.value b) := by
  obtain ⟨_,hc⟩ := (verify_spec full b w f).mp hv
  exact to_dictionary _ _ _ _ hc

theorem complete (o : Anchor G) (hx : X.Nonempty) (full : Bool) (b : Fin k → Bool)
    (f : Address X → Bool)
    (h : Certificate.Dictionary X full
      ((univ.filter (fun E : Address X => f E = true)).image Subtype.val)
      (Complexity.Projection.value b)) :
    ∃ l ≤ 2^X.card * width X.card, ∃ w : Fin l → Bool, verify X full b w f = true := by
  obtain ⟨r,hr,W,hW⟩ := of_dictionary o hx full b f h
  obtain ⟨hs,he⟩ := packed_size (card_pos.mpr hx) hr
  let e := index X (show r * width X.card = r * width X.card from rfl)
  refine ⟨_,Nat.mul_le_mul_right _ hr,pack e W,(verify_spec ..).mpr ⟨hs,?_⟩⟩
  have unpacked (r' : ℕ) (h' : r*width X.card = r'*width X.card) (h'' : r' = r) :
      Correct X full b (unpack (index X h') (pack e W)) f := by
    subst r'
    change Correct X full b (unpack e (pack e W)) f
    rwa [pack_spec]
  exact unpacked _ hs.1 he

end Grid.Verifier
