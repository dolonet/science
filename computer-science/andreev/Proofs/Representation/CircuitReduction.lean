import VerifierCircuits

namespace Andreev.Unroll

open Andreev.Bit Andreev.Network Polynomial

private theorem fixed_word {w : List Bool} {n : ℕ} (hw : w.length = n) :
    ∃ b : Fin n → Bool, List.ofFn b = w := by
  subst n
  exact ⟨w.get, List.ofFn_get _⟩

theorem decision_circuits {L : List Bool → Prop} (h : InNP L) :
    ∃ (n s : List Bool → ℕ) (c : ∀ x, RawCircuit (n x) (s x)),
      WordTime id (fun x => circuitWord (c x)) ∧
      ∀ x, L x ↔ ∃ b, (c x).accepted b := by
  obtain ⟨p,R,hr,hl⟩ := h
  obtain ⟨s,c,time,ok⟩ := verifier_circuits p hr.1
  refine ⟨fun x => p.eval x.length,s,c,time,?_⟩
  intro x
  rw [hl]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨b,hb⟩ := fixed_word (hr.2 x w hw)
    exact ⟨b,(ok x b).mpr (hb.symm ▸ hw)⟩
  · rintro ⟨b,hb⟩
    exact ⟨_,(ok x b).mp hb⟩

theorem counting_circuits {F : List Bool → ℕ} (h : InSharpP F) :
    ∃ (n s : List Bool → ℕ) (c : ∀ x, RawCircuit (n x) (s x)),
      WordTime id (fun x => circuitWord (c x)) ∧
      ∀ x, F x = Nat.card {b // (c x).accepted b} := by
  obtain ⟨p,R,hr,hf⟩ := h
  obtain ⟨s,c,time,ok⟩ := verifier_circuits p hr.1
  refine ⟨fun x => p.eval x.length,s,c,time,?_⟩
  intro x
  rw [hf]
  apply Nat.card_congr
  exact ⟨fun a => ⟨a.val,(ok x a.val).mpr a.property⟩,
    fun a => ⟨a.val,(ok x a.val).mp a.property⟩,fun _ => rfl,fun _ => rfl⟩

#print axioms decision_circuits
#print axioms counting_circuits

end Andreev.Unroll
