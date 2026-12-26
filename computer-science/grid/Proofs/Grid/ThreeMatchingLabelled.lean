import Grid.ThreeMatchingBackward
import Grid.ThreeMatchingForward

/-! Label all three balanced parts by the same initial segment. -/
namespace Grid.ThreeMatching
open Finset
open Complexity.ThreeSAT (Formula Sat)
variable {m k : ℕ}

def labelledEdges (F : Formula m k) :
    Finset (Fin (width F) × Fin (width F) × Fin (width F)) :=
  (edges F).image (fun p =>
    (sideEquiv F p.1, sideEquiv F p.2.1, tokenEquiv F p.2.2))

theorem mem_labelledEdges {F : Formula m k} {a b c : Fin (width F)} :
    (a,b,c) ∈ labelledEdges F ↔
      Allowed F ((sideEquiv F).symm a) ((sideEquiv F).symm b) ((tokenEquiv F).symm c) := by
  constructor
  · intro hm
    obtain ⟨⟨x,y,z⟩,hp,he⟩ := mem_image.mp hm
    obtain ⟨rfl,rfl,rfl⟩ := Prod.ext_iff.mp he |>.imp_right Prod.ext_iff.mp
    simpa only [Equiv.symm_apply_apply] using (mem_filter.mp hp).2
  · intro hm
    exact mem_image.mpr ⟨((sideEquiv F).symm a,(sideEquiv F).symm b,(tokenEquiv F).symm c),
      mem_filter.mpr ⟨mem_univ _,hm⟩,by simp⟩

def HasPerfect {a : ℕ} (T : Finset (Fin a × Fin a × Fin a)) : Prop :=
  ∃ (b c : Fin a → Fin a), Function.Injective b ∧ Function.Injective c ∧
    ∀ x, (x,b x,c x) ∈ T

theorem labelled_perfect_iff (F : Formula m k) :
    HasPerfect (labelledEdges F) ↔ Perfect F := by
  let s := sideEquiv F
  let t := tokenEquiv F
  constructor
  · rintro ⟨b,c,hb,hc,h⟩
    refine ⟨s.symm ∘ b ∘ s,t.symm ∘ c ∘ s,
      s.symm.injective.comp (hb.comp s.injective),
      t.symm.injective.comp (hc.comp s.injective),?_⟩
    intro x
    have hh := mem_labelledEdges.mp (h (s x))
    rwa [Equiv.symm_apply_apply] at hh
  · rintro ⟨b,c,hb,hc,h⟩
    refine ⟨s ∘ b ∘ s.symm,t ∘ c ∘ s.symm,
      s.injective.comp (hb.comp s.symm.injective),
      t.injective.comp (hc.comp s.symm.injective),?_⟩
    intro x
    apply mem_labelledEdges.mpr
    change Allowed F (s.symm x) (s.symm (s (b (s.symm x)))) (t.symm (t (c (s.symm x))))
    simpa only [Equiv.symm_apply_apply] using h (s.symm x)

theorem labelled_reduction (F : Formula m k) : Sat F ↔ HasPerfect (labelledEdges F) :=
  ⟨fun h => (labelled_perfect_iff F).mpr (perfect_of_sat h),
    fun h => sat_of_perfect ((labelled_perfect_iff F).mp h)⟩

theorem labelled_edge_bound (F : Formula m k) :
    (labelledEdges F).card ≤ (6*k*(k+1))^3 := card_image_le.trans (edges_bound F)

end Grid.ThreeMatching
