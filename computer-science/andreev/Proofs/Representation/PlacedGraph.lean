import CopyConnected
import CopyColors
import GraphContract
import PrimeOrbitLists

namespace Andreev.Network

open Andreev.Comparison Andreev.CubicFiber DG29.NW Andreev.Projection Polynomial

variable {V E T I J K : Type} [Field K] {n : ℕ} {H : Graph V E (Fin n)}

theorem CopyMap.free {B : Type} {u v : T → B} (M : CopyMap H u v) (i : Fin n) (b : Bool) :
    M.test (M.place (H.data i)) b := by
  refine ⟨?_, fun h => (h ⟨_, rfl⟩).elim⟩
  intro e he
  rw [M.place.injective he]
  exact H.free i b

theorem represented_of_lists {l : T → I} {r : T → J} {x : T → K} {k : ℕ}
    (M : CopyMap H (tail l J) (head I r))
    (tables : ∀ a b, a ≠ b → ListTable x k l r (M.place H.anchor) a b) :
    Represented H K k := by
  obtain ⟨a, b, hab, e, he⟩ := M.equiv
  obtain ⟨hx, S, L, disj, part, allTests⟩ := tables a b hab
  obtain ⟨F, hF⟩ := allTests M.test
  let marked (z y : K) := y ∈ S z ∧ ∀ t, x t = z → ∃ d, M.test t d ∧ y ∈ L t d
  let addr := (H.data.trans M.place).trans (⟨x,hx⟩ : T ↪ K)
  let lists : LabeledLists addr marked :=
    { symbols := fun i => L (M.place (H.data i))
      disjoint := fun i => disj _
      partition := by
        intro i y
        change marked (x (M.place (H.data i))) y ↔ _
        rw [← part]
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        intro t ht
        rw [hx ht]
        rcases (part _ _).mp h with h | h
        · exact ⟨false, M.free i _, h⟩
        · exact ⟨true, M.free i _, h⟩ }
  let G : {P : K[X] // P.natDegree ≤ k ∧ ∀ z, marked z (P.eval z)} ≃
      {P : BoundedPolynomial K k // ∀ z, marked z (P.val.eval z)} :=
    { toFun := fun P => ⟨⟨P.val, P.property.1⟩, P.property.2⟩
      invFun := fun P => ⟨P.val.val, P.val.property, P.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨marked, addr, lists, (e.trans F).trans G, ?_⟩
  intro f i
  have hh := hF (e f) (M.place (H.data i))
  rw [he] at hh
  exact hh

theorem represented_of_placement [Fintype I] [Fintype J] [Fintype T]
    {p : ℕ} [Fact p.Prime] {x : T → ZMod p} (hx : Function.Injective x)
    (left : SideData (I := I) x) (right : SideData (I := J) x)
    (M : CopyMap H (tail left.i J) (head I right.i))
    (hp : 5 ≤ p) (k D : ℕ) (hk : k ≤ p / 3) (hD : 0 < D) (hd : D ≤ k)
    (hn : 6 * (Fintype.card T - 1) ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt p) : Represented H (ZMod p) k :=
  represented_of_lists M fun a b hab =>
    prime_orbit_lists hx _ left right M.connected hp a b hab k D hk hD hd hn hsmall

#print axioms CopyMap.free
#print axioms represented_of_lists
#print axioms represented_of_placement

end Andreev.Network
