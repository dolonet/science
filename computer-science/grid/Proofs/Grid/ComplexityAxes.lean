import Grid.ComplexityComplete

/-! # Appendix A. Omitting redundant coordinates in setup

The axes of length one use a single common coordinate during intermediate
arithmetic. This covers malformed candidate descriptions as well.
-/
namespace Grid.Recognition.Setup
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n a b : ι → ℤ}
variable {X Y : Finset (ι → ℤ)} {L : Finset (Finset (ι → ℤ))}

def Uniform (n x : ι → ℤ) := ∀ i j, n i = 1 → n j = 1 → x i = x j
def Common (n : ι → ℤ) (U : Finset (ι → ℤ)) := ∀ x ∈ U, Uniform n x

theorem Uniform.add (ha : Uniform n a) (hb : Uniform n b) : Uniform n (a+b) :=
  fun i j hi hj => congrArg₂ (· + ·) (ha i j hi hj) (hb i j hi hj)
theorem Uniform.neg (ha : Uniform n a) : Uniform n (-a) :=
  fun i j hi hj => congrArg Neg.neg (ha i j hi hj)
theorem Uniform.sub (ha : Uniform n a) (hb : Uniform n b) : Uniform n (a-b) :=
  fun i j hi hj => congrArg₂ (· - ·) (ha i j hi hj) (hb i j hi hj)

theorem screen_common (hx : X ⊆ screen n) : Common n X := by
  intro x h i j hi hj
  have ha := mem_screen.mp (hx h) i
  have hb := mem_screen.mp (hx h) j
  omega

theorem Common.move (hx : Common n X) (ha : Uniform n a) : Common n (shift X a) := by
  intro x h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact (hx _ hy).add ha

theorem Common.join (hx : Common n X) (hy : Common n Y) : Common n (X ∪ Y) := by
  intro x h
  rcases mem_union.mp h with h|h
  · exact hx _ h
  · exact hy _ h

theorem Common.minimum (hx : Common n X) : Uniform n ((axes ι).loc X) := by
  intro i j hi hj
  change low X i = low X j
  by_cases hn : X.Nonempty
  · obtain ⟨⟨u,hu,eu⟩,mi⟩ := low_spec hn i
    obtain ⟨⟨v,hv,ev⟩,mj⟩ := low_spec hn j
    rw [← eu,← ev]
    exact le_antisymm (eu.le.trans ((mi _ hv).trans (hx _ hv i j hi hj).le))
      (ev.le.trans ((mj _ hu).trans (hx _ hu j i hj hi).le))
  · simp [not_nonempty_iff_eq_empty.mp hn,low]

theorem Common.maximum (hx : Common n X) : Uniform n (high X) := by
  intro i j hi hj
  by_cases hn : X.Nonempty
  · obtain ⟨⟨u,hu,eu⟩,mi⟩ := high_spec hn i
    obtain ⟨⟨v,hv,ev⟩,mj⟩ := high_spec hn j
    rw [← eu,← ev]
    exact le_antisymm ((hx _ hu i j hi hj).le.trans ((mj _ hu).trans ev.ge))
      ((hx _ hv j i hj hi).le.trans ((mi _ hv).trans eu.ge))
  · simp [not_nonempty_iff_eq_empty.mp hn,high]

theorem samples (h : ∀ F ∈ L, F ⊆ screen n) : sample L ⊆ screen n := by
  by_cases hn : L.Nonempty
  · exact h _ (sample_mem hn)
  · simp [sample,hn]

theorem origins_common (h : ∀ F ∈ L, F ⊆ screen n) : Common n (origins (axes ι) L) := by
  intro x hx
  obtain ⟨E,he,rfl⟩ := mem_image.mp hx
  exact (screen_common (h _ he)).minimum

theorem colour_common (h : ∀ F ∈ L, F ⊆ screen n) : Common n (colour (axes ι) L) := by
  have hs := screen_common (samples h)
  exact hs.move ((origins_common h).minimum.sub hs.minimum)

theorem recover_common {H : Finset (Finset (ι → ℤ))}
    (hl : ∀ F ∈ L, F ⊆ screen n) (hh : ∀ F ∈ H, F ⊆ screen n) :
    let (A,B,T) := recover (axes ι) L H
    Common n A ∧ Common n B ∧ Common n T := by
  have hp := colour_common hl
  have hq := colour_common hh
  have hv := (hp.join hq).minimum
  have ht := origins_common (L:=if colour (axes ι) L = ∅ then H else L)
    (n:=n) (by split <;> assumption)
  exact ⟨hp.move hv.neg,hq.move hv.neg,(ht.move ht.minimum.neg).move hv⟩

def active (n : ι → ℤ) := univ.filter (fun i => 2 ≤ n i)
noncomputable def exceptional (n : ι → ℤ) : Finset ι :=
  if h : ∃ i, n i = 1 then {h.choose} else ∅
noncomputable def coords (n : ι → ℤ) := active n ∪ exceptional n

theorem coords_size (hx : (screen n).Nonempty) : (coords n).card ≤ (screen n).card := by
  have h : (exceptional n).card ≤ 1 := by unfold exceptional; split <;> simp
  exact (card_union_le ..).trans ((Nat.add_le_add_left h _).trans
    ((n_le_two_pow _).trans (omitted_axes hx)))

theorem coords_eq (hx : (screen n).Nonempty) (ha : Uniform n a) (hb : Uniform n b) :
    a = b ↔ ∀ i ∈ coords n, a i = b i := by
  refine ⟨fun h i _ => congrFun h i,?_⟩
  intro h
  funext i
  by_cases hi : 2 ≤ n i
  · exact h i (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hi⟩)))
  have hi' : n i = 1 := by have := (mem_screen.mp (rect_ends hx).2 i).1; omega
  have he : ∃ j, n j = 1 := ⟨i,hi'⟩
  have hc : he.choose ∈ coords n := mem_union.mpr (Or.inr (by simp [exceptional,he]))
  exact (ha _ _ hi' he.choose_spec).trans ((h _ hc).trans (hb _ _ he.choose_spec hi'))

end Grid.Recognition.Setup

