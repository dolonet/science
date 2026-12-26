import Grid.SignedReductions
import Mathlib.Logic.Equiv.Fin

namespace Grid.TimeCircuit
open Grid.Complexity.Guard

def triples (S : ℕ) := S * (S * S)
def slots (S : ℕ) := 1 + triples S * 3

def tripleIndex (S : ℕ) : (Fin S × Fin S × Fin S) ≃ Fin (triples S) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def slotIndex (S : ℕ) : (Fin 1 ⊕ Fin (triples S) × Fin 3) ≃ Fin (slots S) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def baseSlot (S : ℕ) : Fin (slots S) := slotIndex S (Sum.inl 0)

def branchSlot {S : ℕ} (j : Fin (triples S)) (f : Fin 3) : Fin (slots S) :=
  slotIndex S (Sum.inr (j, f))

def lastSlot (S : ℕ) : Fin (slots S) := ⟨triples S * 3, by unfold slots; omega⟩

def prevSlot {S : ℕ} (j : Fin (triples S)) : Fin (slots S) :=
  if j.val = 0 then baseSlot S else branchSlot ⟨j.val - 1, by have := j.isLt; omega⟩ 2

def bodySize (S B T : ℕ) := (T+1) * (B * (S * slots S))
def gateCount (S B T : ℕ) := 2 + (bodySize S B T + (B*S+1))

abbrev Body (S B T : ℕ) := Fin (T+1) × Fin B × Fin S × Fin (slots S)
abbrev Address (S B T : ℕ) := Bool ⊕ (Body S B T ⊕ Fin (B*S+1))

def bodyIndex (S B T : ℕ) : Body S B T ≃ Fin (bodySize S B T) :=
  let u := (Equiv.prodCongr (Equiv.refl (Fin B)) finProdFinEquiv).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin (T+1))) u).trans finProdFinEquiv

def addrIndex (S B T : ℕ) : Address S B T ≃ Fin (gateCount S B T) :=
  let sub := (Equiv.sumCongr (bodyIndex S B T) (Equiv.refl _)).trans finSumFinEquiv
  (Equiv.sumCongr finTwoEquiv.symm sub).trans finSumFinEquiv

def constId {S B T : ℕ} (b : Bool) : Fin (gateCount S B T) :=
  addrIndex S B T (Sum.inl b)

def bodyId {S B T : ℕ} (t : Fin (T+1)) (p : Fin B) (a : Fin S) (k : Fin (slots S)) :
    Fin (gateCount S B T) := addrIndex S B T (Sum.inr (Sum.inl (t,p,a,k)))

def outId {S B T : ℕ} (j : Fin (B*S+1)) : Fin (gateCount S B T) :=
  addrIndex S B T (Sum.inr (Sum.inr j))

theorem prod_lt_first {a b : ℕ} {u v : Fin a} (hu : u < v) (i j : Fin b) :
    finProdFinEquiv (u,i) < finProdFinEquiv (v,j) := by
  change i.val + b * u.val < j.val + b * v.val
  have hh : u.val + 1 ≤ v.val := hu
  calc
    i.val + b * u.val < b * (u.val+1) := by rw [Nat.mul_succ]; omega
    _ ≤ b * v.val := Nat.mul_le_mul_left _ hh
    _ ≤ _ := Nat.le_add_left _ _

theorem prod_lt_second {a b : ℕ} (u : Fin a) {i j : Fin b} (h : i < j) :
    finProdFinEquiv (u,i) < finProdFinEquiv (u,j) := by
  exact Nat.add_lt_add_right h _

theorem start_before_branch {S : ℕ} (i : Fin (triples S)) (f : Fin 3) :
    baseSlot S < branchSlot i f := by
  change 0 < 1 + (f.val + 3*i.val)
  omega

theorem branch_before {S : ℕ} {i j : Fin (triples S)} (hi : i < j) (f g : Fin 3) :
    branchSlot i f < branchSlot j g :=
  Nat.add_lt_add_left (prod_lt_first hi f g) 1

theorem branch_flag_before {S : ℕ} (i : Fin (triples S)) {f g : Fin 3} (h : f < g) :
    branchSlot i f < branchSlot i g :=
  Nat.add_lt_add_left (prod_lt_second i h) 1

theorem prev_before {S : ℕ} (j : Fin (triples S)) : prevSlot j < branchSlot j 2 := by
  unfold prevSlot
  split
  · exact start_before_branch _ _
  · exact branch_before (by change j.val - 1 < j.val; omega) _ _

theorem last_slot_eq {S : ℕ} (hn : 0 < triples S) :
    lastSlot S = branchSlot (S := S) ⟨triples S - 1, by omega⟩ 2 := by
  apply Fin.ext
  change triples S * 3 = 1 + (2 + 3*(triples S-1))
  omega

theorem const_before_body {S B T : ℕ} (b : Bool) (x : Body S B T) :
    constId (S := S) (B := B) (T := T) b < addrIndex S B T (Sum.inr (Sum.inl x)) := by
  change (finTwoEquiv.symm b).val < 2 + (bodyIndex S B T x).val
  exact (finTwoEquiv.symm b).isLt.trans_le (Nat.le_add_right _ _)

theorem const_before_out {S B T : ℕ} (b : Bool) (j : Fin (B*S+1)) :
    constId (S := S) (B := B) (T := T) b < outId (S := S) (B := B) (T := T) j := by
  change (finTwoEquiv.symm b).val < 2 + (bodySize S B T + j.val)
  exact (finTwoEquiv.symm b).isLt.trans_le (Nat.le_add_right _ _)

theorem body_before_out {S B T : ℕ} (x : Body S B T) (j : Fin (B*S+1)) :
    addrIndex S B T (Sum.inr (Sum.inl x)) < outId (S := S) (B := B) (T := T) j :=
  Nat.add_lt_add_left ((bodyIndex S B T x).isLt.trans_le (Nat.le_add_right _ _)) 2

theorem body_before_layer {S B T : ℕ} {t u : Fin (T+1)} (h : t < u)
    (p p' : Fin B) (a a' : Fin S) (k k' : Fin (slots S)) :
    bodyId t p a k < bodyId u p' a' k' := by
  apply Nat.add_lt_add_left _ 2
  exact prod_lt_first h _ _

theorem body_before_slot {S B T : ℕ} (t : Fin (T+1)) (p : Fin B) (a : Fin S)
    {k k' : Fin (slots S)} (h : k < k') : bodyId t p a k < bodyId t p a k' := by
  apply Nat.add_lt_add_left _ 2
  exact prod_lt_second t (prod_lt_second p (prod_lt_second a h))

theorem out_before {S B T : ℕ} {j k : Fin (B*S+1)} (h : j < k) :
    outId (S := S) (B := B) (T := T) j < outId (S := S) (B := B) (T := T) k :=
  Nat.add_lt_add_left (Nat.add_lt_add_left h _) _

end Grid.TimeCircuit
