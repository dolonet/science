import KeepCopy

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

structure Retained {V E D K : Type} [Fintype E] [Field K] [DecidableEq K]
    (H : Graph V E D) (c : K) (B : ℕ) where
  F : Finset (Option K)
  pos : 0 < F.card
  bound : F.card ≤ Fintype.card (Port E) * (2 * B)
  good : ∀ a ∈ F, Good c a
  copy : CopyMap H (trimLeft F (orb 1) (orb c)) (trimRight F (orb 1) (orb c))
  rows : Numbering ↥F
  left : Numbering ↥(F.image (orb 1))
  right : Numbering ↥(F.image (orb c))
  repL : ↥(F.image (orb 1)) → ↥F
  repR : ↥(F.image (orb c)) → ↥F
  eqL : ∀ b, orb 1 (repL b).val = b.val
  eqR : ∀ b, orb c (repR b).val = b.val

variable {I : Type*} {A : Type}
  {V E D K : I → Type} [∀ i, Fintype (E i)] [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {c : ∀ i, K i} {B : I → ℕ}

structure RetainTime (x : I → List A) (v : ∀ i, Numbering (V i))
    (e : ∀ i, Numbering (E i)) (z : ∀ i, Numbering (K i))
    (p : ∀ i, Retained (H i) (c i) (B i)) : Prop where
  rows : SizeTime x (fun i => (p i).rows)
  left : SizeTime x (fun i => (p i).left)
  right : SizeTime x (fun i => (p i).right)
  addr : MapTime x (fun i => (p i).rows) (fun i => (z i).option) (fun _ a => a.val)
  projL : MapTime x (fun i => (p i).rows) (fun i => (p i).left)
    (fun _ a => ⟨orb 1 a.val, Finset.mem_image_of_mem _ a.property⟩)
  projR : MapTime x (fun i => (p i).rows) (fun i => (p i).right)
    (fun i a => ⟨orb (c i) a.val, Finset.mem_image_of_mem _ a.property⟩)
  repL : MapTime x (fun i => (p i).left) (fun i => (p i).rows) (fun i => (p i).repL)
  repR : MapTime x (fun i => (p i).right) (fun i => (p i).rows) (fun i => (p i).repR)
  place : MapTime x e (fun i => (p i).rows) (fun i a => (p i).copy.place a)
  owner : MapTime x (fun i => (p i).left.sum (p i).right) v (fun i => (p i).copy.owner)

#print axioms Retained
#print axioms RetainTime

end Andreev.Bit
