import Grid.SignedOutput

/-! Any directed graph with specified endpoints, including coincident endpoints.
Use two boundary edges to make the distinguished cells fresh. -/
namespace Grid.Complexity.Guard
open Finset Row Succinct

variable {m : ℕ}

def extend (x : Image m) : Image (m+3) := fun i =>
  if h : 0 < i.val ∧ i.val ≤ m then x ⟨i.val-1,by omega⟩
  else decide (i ≠ t m)

@[simp] theorem extend_s (x : Image m) : extend x (s m) = true := by
  simp [extend,s,t,Fin.ext_iff]

@[simp] theorem extend_r (x : Image m) : extend x (r m) = true := by
  simp [extend,r,t,Fin.ext_iff]

@[simp] theorem extend_t (x : Image m) : extend x (t m) = false := by
  simp [extend,t]

@[simp] theorem extend_in (x : Image m) (i : Fin m) : extend x (interior i) = x i := by
  simp [extend,interior,show i.val+1 ≤ m from i.isLt]

theorem edge_ok (a b : Fin (m+3)) (x : Image (m+3)) :
    ¬ fires (edge a b) x ↔ (x a = true → x b = true) := by
  simp [fires,edge]

theorem join_ok (a b c : Fin (m+3)) (x : Image (m+3)) :
    ¬ fires (join a b c) x ↔ (x a = true → x b = true → x c = true) := by
  simp [fires,join]

theorem fork_ok (a b c : Fin (m+3)) (x : Image (m+3)) :
    ¬ fires (fork a b c) x ↔ (x a = true → x b = true ∨ x c = true) := by
  simp [fires,fork]
  cases x b <;> simp

abbrev Graph (m : ℕ) := Finset (Fin m × Fin m)

def path (G : Graph m) (a b : Fin m) :=
  Relation.ReflTransGen (fun i j => (i,j) ∈ G) a b

def wires (G : Graph m) (a b : Fin m) :=
  insert (edge (s m) (interior a)) (insert (edge (interior b) (t m))
    (G.image fun ij => edge (interior ij.1) (interior ij.2)))


theorem wires_iff (G : Graph m) (a b : Fin m) :
    ¬ possible (wires G a b) ↔ path G a b := by
  classical
  constructor
  · intro hn
    by_contra hb
    let x : Image m := fun i => decide (path G a i)
    refine hn ⟨extend x,extend_s _,extend_r _,extend_t _,?_⟩
    simp only [wires,forall_mem_insert,mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,edge_ok,extend_t,extend_in,extend_s,
      x,decide_eq_true_eq]
    exact ⟨fun _ => Relation.ReflTransGen.refl,fun h => (hb h).elim,
      fun _ h h' => Relation.ReflTransGen.tail h' h⟩
  · rintro ha ⟨x,hs,_,ht,h⟩
    simp only [wires,forall_mem_insert,mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,edge_ok] at h
    obtain ⟨hl,hr,hw⟩ := h
    have hh : x (interior b) = true := by
      clear hr
      induction ha with
      | refl => exact hl hs
      | tail _ hij ih => exact hw _ hij ih
    exact Bool.false_ne_true (ht.symm.trans (hr hh))

theorem reachability (G : Graph m) (a b : Fin m) :
    let Q := wires G a b
    represents Q (path G a b) ∧ Clean (cells (m+3)) (output Q) ∧
    (output Q).card ≤ m + 6 + G.card ∧ ∀ u ∈ output Q, bounded 1 1 2 u := by
  have H : ∀ u ∈ wires G a b, u.pos.Nonempty ∧ bounded 1 1 2 u := by
    simp only [wires,forall_mem_insert,mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    simp [edge,bounded,Isolation.Term.width]
  obtain ⟨hc,hl,hw⟩ := output_spec le_rfl le_rfl le_rfl (fun u hu => (H u hu).2)
  refine ⟨represent (fun u hu => (H u hu).1) (wires_iff G a b),hc,hl.trans ?_,hw⟩
  have h : (wires G a b).card ≤ G.card + 1 + 1 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ card_image_le)))
  omega

end Grid.Complexity.Guard
