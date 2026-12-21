import TopCopies
import RootGate

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Grid

theorem nodeRoom {s d m : ℕ} (big : 2*s < 2^d) (size : m ≤ s) (j : Fin m) : s+j.val < 2^d := by
  omega

variable {s d n m : ℕ} {S : Fin (portWidth d) → Bool}
  {x : Fin s → Bool} {C : RawCircuit n m} {hm : m ≤ s}

theorem RootEq.gateValue
    (root : RootEq x (topOp s C) (gateUses s (2^d) C hm).chain.network S)
    (big : 2*s < 2^d) (hn : n ≤ s) (j : Fin m) :
    S (rootOutput (nodeRoom big hm j)) = C.eval (fun a => x (Fin.castLE hn a)) j := by
  induction j using (wellFounded_lt : WellFounded ((· < ·) : Fin m → Fin m → Prop)).induction with
  | h j ih =>
    let P := (gateUses s (2^d) C hm).chain.network
    have left (l : Fin j.val) (eq : leftAddress C j = predecessor j l)
        (hl : GateLeft (gateTag (C.node j)) = true) :
        P.route d 0 S (firstPin (nodeRoom big hm j)) =
          C.eval (fun a => x (Fin.castLE hn a)) (predecessor j l) := by
      refine (root.argument (i := rootOutput (nodeRoom big hm (predecessor j l))) ?_).trans
        (ih _ l.isLt)
      exact Or.inr (Or.inl ⟨j,hl,by rw [eq]; rfl,rfl⟩)
    have right (r : Fin j.val) (eq : rightAddress C j = predecessor j r)
        (hr : GateRight (gateTag (C.node j)) = true) :
        P.route d 0 S (secondPin (nodeRoom big hm j)) =
          C.eval (fun a => x (Fin.castLE hn a)) (predecessor j r) := by
      refine (root.argument (i := rootOutput (nodeRoom big hm (predecessor j r))) ?_).trans
        (ih _ r.isLt)
      exact Or.inr (Or.inr (Or.inl ⟨j,hr,by rw [eq]; rfl,rfl⟩))
    rw [root.output (Nat.le_add_right _ _), topOp_gate, RawCircuit.eval]
    cases he : C.node j with
    | input a =>
      let src : Fin (portWidth d) := ⟨4*a.val, by unfold portWidth; omega⟩
      have need : gateNeed s C src.val (firstPin (nodeRoom big hm j)).val :=
        Or.inl ⟨a,rfl,by rw [← C.node_input j a he]; rfl⟩
      exact (root.argument (i := src) (j := firstPin (nodeRoom big hm j)) need).trans
        (root.data (Fin.castLE hn a) src rfl)
    | constant b => rfl
    | unary l op =>
      have a := left l (by simp [leftAddress,he]) (by rw [he]; rfl)
      simp only [gateTag,gateOp,compute]
      rw [show (gateUses s (2^d) C hm).chain.network = P from rfl, a]
      cases C.eval (fun a => x (Fin.castLE hn a)) (predecessor j l) <;> rfl
    | binary l r op =>
      have a := left l (by simp [leftAddress,he]) (by rw [he]; rfl)
      have b := right r (by simp [rightAddress,he]) (by rw [he]; rfl)
      simp only [gateTag,gateOp,compute]
      rw [show (gateUses s (2^d) C hm).chain.network = P from rfl, a, b]
      cases C.eval (fun a => x (Fin.castLE hn a)) (predecessor j l) <;>
        cases C.eval (fun a => x (Fin.castLE hn a)) (predecessor j r) <;> rfl

theorem RootEq.result
    (root : RootEq x (topOp s C) (gateUses s (2^d) C hm).chain.network S)
    (big : 2*s < 2^d) (hn : n ≤ s) :
    S (rootOutput big) = C.eval (fun a => x (Fin.castLE hn a)) C.output := by
  rw [root.output (by omega), topOp_out C hm]
  exact (root.argument (i := rootOutput (nodeRoom big hm C.output)) (j := firstPin big)
    (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))).trans (root.gateValue big hn C.output)

#print axioms RootEq.gateValue
#print axioms RootEq.result

end Andreev.Bit
