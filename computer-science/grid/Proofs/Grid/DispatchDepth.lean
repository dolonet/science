import Grid.DispatchCompile

/-! The maximum loop and call depth is fixed before the input is
given. The clock follows solely from that depth and the header bound. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire

theorem many_height {α : Type} {m : ℕ} (a : Fold) (h : m ≤ B)
    (p : Fin m → Tree α B) (hp : ∀ t, (p t).height ≤ i) :
    (Tree.many a h p).height ≤ i+1 :=
  Nat.succ_le_succ (Finset.sup_le (fun t _ => hp t))

theorem pairs_height (P : Port F) (a : Fold) (p : Pair X → Code X l)
    (hp : ∀ z, (p z).height ≤ i) : (pairs P a p).height ≤ i+2 :=
  many_height _ _ _ (fun x => many_height _ _ _ (fun y => hp (x,y)))

theorem raw_height (P : Port F) (a : Fold) (p : RawIndex l → Code X l)
    (hp : ∀ j, (p j).height ≤ i) : (raw P a p).height ≤ i+2 := by
  apply many_height
  intro t
  split
  · exact (hp _).trans (Nat.le_succ _)
  · exact Nat.succ_le_succ (Nat.zero_le _)

theorem guard_height (a : Fold) (t : Plan X B 17) (p : Code X l)
    (hp : p.height ≤ i) : (guard a t p).height ≤ max 18 i + 1 := by
  have ht := (lower_cost (l:=l) t).2.trans (live_le t)
  cases a <;> simp only [guard,Tree.height] <;> omega

theorem rows_height (P : Port F) (r : State X l) (a : Fold) (s : Source)
    (p : Link X l → Code X l) (hp : ∀ t, (p t).height ≤ i) :
    (rows P r a s p).height ≤ max 18 i + 3 := by
  cases s with
  | input =>
    rw [rows]
    exact (raw_height P a _ (fun t => hp (some (.inl t)))).trans (by omega)
  | proposed =>
    rw [rows]
    apply pairs_height
    intro z; exact guard_height _ _ _ (hp _)

theorem compile_height (P : Port F) (b : Engine) (r : State X l) (p : Program) :
    (compile P b r p).height ≤ rank p := by
  induction p generalizing r with
  | check _ _ => exact (lower_cost _).2.trans (live_le _)
  | both _ _ a c | either _ _ a c => exact Nat.succ_le_succ (max_le_max (a _) (c _))
  | cells _ _ ih => exact many_height _ _ _ (fun j => ih {r with x := some j})
  | shifts _ _ ih => exact pairs_height P _ _ (fun z => ih {r with z := some z})
  | chooseA _ ih => exact raw_height P _ _ (fun t => ih {r with a := some t})
  | chooseB _ ih => exact raw_height P _ _ (fun t => ih {r with b := some t})
  | rows _ _ _ ih => exact rows_height P r _ _ _ (fun t => ih {r with t := t})
  | inner _ _ _ ih => exact rows_height P r _ _ _ (fun t => ih {r with u := t})
  | compare _ _ => exact le_rfl

theorem weight_bound {α : Type} (p : Tree α B) (h : p.height ≤ k) :
    p.weight ≤ (B+4)^k := by
  induction p generalizing k with
  | leaf => exact Nat.one_le_pow _ _ (by omega)
  | flip p ih =>
    rw [Tree.height] at h
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < B+4) h)
    rw [Tree.weight,pow_succ]
    have := ih (le_refl p.height)
    have := Nat.one_le_pow p.height (B+4) (by omega)
    rw [Nat.mul_add]
    exact le_trans (by omega : p.weight+1 ≤ (B+4)^p.height*4) (Nat.le_add_left _ _)
  | fork _ p q a c =>
    rw [Tree.height] at h
    exact (branch_bound (by omega : 3 ≤ B+4) (a le_rfl) (c le_rfl)).trans
      (Nat.pow_le_pow_right (by omega) h)
  | @many m _ hm p ih =>
    let r := univ.sup (fun i => (p i).height)
    have hh := Finset.sum_le_card_nsmul (univ : Finset (Fin m)) (fun t => (p t).weight)
      ((B+4)^r) (fun t _ => ih t (Finset.le_sup (f:=fun i => (p i).height) (mem_univ t)))
    rw [card_univ,Fintype.card_fin,smul_eq_mul] at hh
    have := Nat.mul_le_mul_right ((B+4)^r) hm
    have := Nat.one_le_pow r (B+4) (by omega)
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < B+4) (show r+1 ≤ k from h))
    rw [Tree.weight,pow_succ,mul_comm _ (B+4),Nat.add_mul]
    apply le_trans (Nat.add_le_add_left hh 1)
    omega

end Grid.Physical.Dispatch
