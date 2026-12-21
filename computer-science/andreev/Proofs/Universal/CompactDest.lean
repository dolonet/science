import CompactSlots

namespace Andreev.Bit.Compact

variable {s d m : ℕ}

private theorem root_same (a b : ℕ) (ha : a < 2^d) (hb : b < 2^d) :
    rootSite d a = rootSite d b ↔ a = b :=
  ⟨fun h => congrArg (fun i : Fin (2^d) => i.val)
    (@rootSite_injective d ⟨a,ha⟩ ⟨b,hb⟩ h),congrArg (rootSite d)⟩

theorem dest_injective (big : 2*s < 2^d) : Function.Injective (dest s d) := by
  rintro (⟨⟨j,w⟩,k⟩|⟨⟨j,w⟩,b,r,t⟩|⟨w,k⟩|⟨i,x,y⟩|⟨i,(_|_)⟩)
    (⟨⟨l,v⟩,a⟩|⟨⟨l,v⟩,c,q,u⟩|⟨v,a⟩|⟨n,e,f⟩|⟨n,(_|_)⟩) eq <;>
    simp [dest] at eq ⊢
  all_goals try
    rw [root_same _ _ (by omega) (by omega)] at eq
  all_goals try simp [site, bank, childPin, Fin.ext_iff] at eq ⊢
  all_goals try
    have same : w = v := Fin.ext (by omega)
    rw [same] at eq
  all_goals (repeat' apply And.intro) <;> first | tauto | omega

def embedding (big : 2*s < 2^d) (fit : 22*packSlots d + 5 ≤ m) :
    Tap s d ↪ (PackSite d ⊕ Fin s) × Fin m where
  toFun i := (.inl (dest s d i).1, index fit (dest s d i).2)
  inj' := by
    intro i j h
    obtain ⟨hs,hb⟩ := Prod.mk.inj h
    exact dest_injective big (Prod.ext (Sum.inl.inj hs) ((index fit).injective hb))

#print axioms dest_injective
#print axioms embedding

end Andreev.Bit.Compact
