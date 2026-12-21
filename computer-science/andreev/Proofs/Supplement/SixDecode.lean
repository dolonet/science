import SixRead
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

namespace Andreev.Six

private def pack (v : (Bool × Bool) × Gate) : Fin 64 :=
  Fin.ofNat (v.1.1.toNat + 2*v.1.2.toNat + 4*(v.2 false false).toNat +
    8*(v.2 true false).toNat + 16*(v.2 false true).toNat + 32*(v.2 true true).toNat)

private theorem unpack : ∀ w : Fin 64, pack (shift w, table w) = w := by decide

private def recover (v : (Bool × Bool) × Gate) : Fin 64 :=
  pack (v.1,fun r s => v.2 (xor r v.1.1) (xor s v.1.2))

private theorem recover_decode (u : Fin 64) : recover (decode u) = phi u := by
  have eq : (fun r s => gate u (xor r (shift (phi u)).1) (xor s (shift (phi u)).2)) =
      table (phi u) := funext fun r => funext fun s => (table_entry (phi u) r s).symm
  dsimp only [recover,decode]
  rw [eq,unpack]

theorem decode_bijective : Function.Bijective decode := by
  apply (Fintype.bijective_iff_injective_and_card decode).mpr
  refine ⟨fun a b e => phi_bijective.1 ?_,?_⟩
  · rw [← recover_decode a,← recover_decode b,e]
  · simp [Gate,Fintype.card_fun]

theorem all_gates (i j : Bool) (f : Gate) :
    ∃! u, shift (phi u) = (i,j) ∧ gate u = f := by
  obtain ⟨u,h⟩ := decode_bijective.surjective ((i,j),f)
  exact ⟨u,⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun v e =>
    decode_bijective.injective ((show decode v = ((i,j),f) from Prod.ext e.1 e.2).trans h.symm)⟩

#print axioms Andreev.Six.decode_bijective
#print axioms Andreev.Six.all_gates

end Andreev.Six
