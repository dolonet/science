import Grid.RegisterPack

/-! Case analysis on a decoded record. The valid case receives
an in-range cursor. The other branch includes short final reads. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

variable {m : ι → ℕ}

theorem record_code (hm : Have C m) (hw : Have C (fun i => (C i).vector.length))
    (p : ∀ i, CallChoice (m i) → ℕ) (hn : Have C (fun i => p i none))
    (hs : ∀ {κ : Type} (σ : κ → ι) (b : Bool) (v : ∀ i, Cursor (m (σ i))),
      Have (C ∘ σ) (fun i => (v i).val) →
      Have (C ∘ σ) (fun i => p (σ i) (some (b,v i)))) :
    Have C (fun i => p i (parseCallChoice (m i) (C i).vector)) := by
  apply (proper_code hm hw).split
  · let S := {i // proper (C i).vector (m i) = true}
    let v (i : S) : Cursor (m i.1) := ⟨_,proper_lt i.2⟩
    have hv : Have (C ∘ Subtype.val) (fun i : S => (v i).val) :=
      (packet_code hm hw).restrict Subtype.val
    have hb : Test (C ∘ Subtype.val) (fun i : S => bit (C i.1).vector 1) :=
      (Have.const 1).peek
    apply (hb.branch (hs Subtype.val true v hv) (hs Subtype.val false v hv)).congr
    intro i
    dsimp only
    rw [parse_packet,dif_pos i.2]
    cases bit (C i.1).vector 1 <;> rfl
  · apply (hn.restrict Subtype.val).congr
    intro i; dsimp only
    rw [parse_packet,dif_neg (by rw [i.2]; decide)]

def advance (x : Document l) (u : Sub a b x.m x.t) (s : State a b) (f : Family)
    (z : CallState x.m) (y : CallChoice x.m) : ℕ :=
  let g := reply x u s f
  encodeState (callFeed (callLimit g) (g (callQuery z y)) z y)

theorem left_code (F : Fields l) (h : Bound C x u) (s : State a b) (f : Family)
    (t : ι → Fin 3) (ht : Have C (fun i => (t i).val))
    (hw : Have C (fun i => (C i).vector.length)) :
    Have C (fun i => advance (x i) (u i) s f (.inl (t i))
      (parseCallChoice (x i).m (C i).vector)) := by
  have hm := F.cells h.linked
  have ht1 := ht.eq (Have.const 1)
  have ht0 := ht.eq (Have.const 0)
  have hno := ht1.branch (Have.const 1) (Have.const 2)
  apply record_code hm hw (fun i => advance (x i) (u i) s f (.inl (t i)))
  · apply hno.congr
    intro i; simp only [advance,callFeed,Fin.ext_iff,decide_eq_true_eq,
      show (1 : Fin 3).val = 1 from rfl,show (0 : Fin 3).val = 0 from rfl]
    split <;> first | rfl | split <;> rfl
  intro κ σ b v hv
  cases b with
  | true =>
    apply (hno.restrict σ).congr
    intro i; simp only [advance,callFeed,Fin.ext_iff,decide_eq_true_eq,
      show (1 : Fin 3).val = 1 from rfl,show (0 : Fin 3).val = 0 from rfl]
    split <;> first | rfl | split <;> rfl
  | false =>
    have hc := active_test F (h.restrict σ) s f _ (cell_code (j:=v) hv)
    have hvv := pack_code (hm.restrict σ) hv hv ((limit_code F h s f).restrict σ) (Have.const 0)
    apply ((ht1.restrict σ).branch (Have.const 1)
      ((ht0.restrict σ).branch (hc.branch hvv (Have.const 2)) (Have.const 2))).congr
    intro i; simp only [advance,callFeed,callQuery,Fin.ext_iff,decide_eq_true_eq,
      show (1 : Fin 3).val = 1 from rfl,show (0 : Fin 3).val = 0 from rfl]
    split <;> first | rfl | split <;> first | rfl | split <;> rfl

end Grid.Register
