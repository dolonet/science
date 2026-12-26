import Grid.IsolationMinimum
import Grid.IsolationShortest

/-!
# Small row examples

Use finite Boolean evaluation only for concrete truth tables. The claims
about the alternate prime and the minimum disagreement of arbitrary
dictionaries also require proofs over every possible rule.
-/

namespace Grid.Examples
open Finset Isolation Approximation

def eval (X A B T : Finset ℤ) : Finset (Finset ℤ) :=
  X.powerset.filter (fun E => ∃ v ∈ T, shift A v ⊆ E ∧ Disjoint (shift B v) E)

theorem eval_eq (X A B T : Finset ℤ) : eval X A B T = table X A B T := by
  ext E
  simp [eval,Search,Matches]

def three : Finset ℤ := {1,2,3}
def four : Finset ℤ := {1,2,3,4}
def six : Finset ℤ := {1,2,3,4,5,6}
def zeroOne := eval three {1} {0} {1,2}
def fig := figure four {0,2}
def patch := eval four {0,2} {1} {1,2}
def gap := eval four {0,2} ∅ {1,2}

theorem feasible :
    fits four {0,1,2} = {1,2} ∧ fits four {0,2} = {1,2} ∧ fits three {0,1} = {1,2} := by
  decide

theorem table1 :
    {1,3} ∈ fig ∧ {1,3} ∈ patch ∧ {1,3} ∈ gap ∧
    {1,3,4} ∉ fig ∧ {1,3,4} ∈ patch ∧ {1,3,4} ∈ gap ∧
    four ∉ fig ∧ four ∉ patch ∧ four ∈ gap ∧
    {1,4} ∉ fig ∧ {1,4} ∉ patch ∧ {1,4} ∉ gap ∧
    fig.card = 2 ∧ patch.card = 4 ∧ gap.card = 7 := by
  decide

theorem pattern01 :
    zeroOne = ({{2},{3},{1,3},{2,3}} : Finset (Finset ℤ)) := by decide

theorem accepted01 {E : Finset ℤ} (he : E ⊆ three) :
    Search {1} {0} {1,2} E ↔ E ∈ zeroOne := by
  rw [zeroOne,eval_eq,mem_table,and_iff_right he]

def alternate : Term ℤ := ⟨{3},{1}⟩

theorem distinct : ∀ v ∈ ({1,2} : Finset ℤ), alternate ≠ placed {1} {0} v := by
  intro v hv eq
  rcases mem_insert.mp hv with h|h
  · subst v
    have := congrArg Term.pos eq
    exact (by decide : alternate.pos ≠ (placed {1} {0} 1).pos) this
  · rw [mem_singleton] at h
    subst v
    have := congrArg Term.neg eq
    exact (by decide : alternate.neg ≠ (placed {1} {0} 2).neg) this

theorem prime01 : Prime three (Search {1} {0} {1,2}) alternate := by
  constructor
  · intro E _ ht
    have h3 := ht.1 (show (3:ℤ) ∈ alternate.pos by decide)
    have h1 := ht.2
    by_cases h : 2 ∈ E
    · exact ⟨1,by decide,(show shift {1} (1:ℤ) ⊆ {2} by decide).trans (singleton_subset_iff.mpr h),by
        change Disjoint (shift {0} (1:ℤ)) E
        rw [show shift {0} (1:ℤ) = alternate.neg by decide]
        exact h1⟩
    · refine ⟨2,by decide,?_,?_⟩
      · rw [show shift {1} (2:ℤ) = {3} by decide]
        exact singleton_subset_iff.mpr h3
      rw [show shift {0} (2:ℤ) = {2} by decide]
      exact disjoint_singleton_left.mpr h
  · refine ⟨{3},by decide,⟨by decide,by decide⟩,?_⟩
    intro t ht imp
    have p : 3 ∈ t.pos := by
      by_contra hn
      have es : t.pos ⊆ ∅ := by
        intro x hx
        have eq : x = 3 := mem_singleton.mp (ht.1 hx)
        exact False.elim (hn (eq ▸ hx))
      have he := (accepted01 (empty_subset three)).mp
        (imp ∅ (empty_subset _) ⟨es,disjoint_empty_right _⟩)
      exact (by decide : ∅ ∉ zeroOne) he
    have q : 1 ∈ t.neg := by
      by_contra hn
      have dis : Disjoint t.neg three := disjoint_left.mpr fun x hx _ =>
        hn ((show x = 1 from mem_singleton.mp (ht.2 hx)) ▸ hx)
      have he := (accepted01 (Subset.rfl : three ⊆ three)).mp
        (imp three Subset.rfl ⟨ht.1.trans (by decide),dis⟩)
      exact (by decide : three ∉ zeroOne) he
    exact Term.ext (Subset.antisymm ht.1 (singleton_subset_iff.mpr p))
      (Subset.antisymm ht.2 (singleton_subset_iff.mpr q))


theorem dictionary_pair {D : Finset (Finset ℤ)} (hd : D ⊆ subsets three)
    {A B : Finset ℤ} (ha : A ⊆ three) (hb : B ⊆ three)
    (e : shift A 1 = B) :
    A ∈ D.biUnion (figure three) ↔ B ∈ D.biUnion (figure three) := by
  have inv : Invariant three (D.biUnion (figure three)) := by
    refine (dictionary_invariant ?_).mp ⟨D,fun _ hu => mem_subsets.mp (hd hu),rfl⟩
    intro E he
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp he
    exact ((mem_figure (mem_subsets.mp (hd hu)).1).mp h).1
  constructor
  · intro hm
    exact e ▸ inv.2 A hm 1 (by rwa [e])
  · intro hm
    have e' : shift B (-1) = A := by rw [← e,shift_shift,add_neg_self,shift_zero]
    exact e' ▸ inv.2 B hm (-1) (by rwa [e'])

theorem minimum01 {D : Finset (Finset ℤ)} (hd : D ⊆ subsets three) :
    2 ≤ errors three zeroOne D := by
  let S : Finset (Finset ℤ) := {{1},{2},{1,2},{2,3}}
  have hs : S ⊆ three.powerset := by decide
  have pair₁ := dictionary_pair hd (A:={1}) (B:={2}) (by decide) (by decide) (by decide)
  have pair₂ := dictionary_pair hd (A:={1,2}) (B:={2,3}) (by decide) (by decide) (by decide)
  unfold errors
  refine le_trans ?_ (sum_le_sum_of_subset hs)
  dsimp only [S]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  have no₁ : {1} ∉ zeroOne := by decide
  have yes₁ : {2} ∈ zeroOne := by decide
  have no₂ : {1,2} ∉ zeroOne := by decide
  have yes₂ : {2,3} ∈ zeroOne := by decide
  by_cases a : ({2} : Finset ℤ) ∈ D.biUnion (figure three) <;>
    by_cases b : ({2,3} : Finset ℤ) ∈ D.biUnion (figure three) <;>
    simp [pair₁,pair₂,no₁,yes₁,no₂,yes₂,a,b]

theorem minimum01_attained :
    ∃ D, D ⊆ subsets three ∧ errors three zeroOne D = 2 := by
  refine ⟨{{2},{1,3}},?_,?_⟩ <;> decide

theorem figure2 :
    (table six {0,2} {3} {1,2,3}).card = 22 := by
  rw [← eval_eq]
  decide



/-- Section 4. At exactly two possible positions, the three nonempty
subsets are the full pair and the two singletons. -/
theorem two_positions {G : Type} [AddCommGroup G] [DecidableEq G] {o : Anchor G}
    {X A : Finset G} (ha : A ∈ shapes o X) (hl : (fits X A).card = 2) :
    (groupOf X A).card = (whites X A (fits X A)).card + 2 * 2^(X.card - A.card) := by
  let L := fits X A
  let J := L.image (fun v => ({v} : Finset G))
  have sub : insert L J ⊆ subsets L := by
    intro S hs
    rcases mem_insert.mp hs with e | h
    · rw [e]; exact full_choice ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_subsets.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hv⟩
  have hn : L ∉ J := by
    intro h
    obtain ⟨v,_,eq⟩ := mem_image.mp h
    have hc : L.card = 2 := hl
    rw [← eq,card_singleton] at hc
    omega
  have hj : J.card = 2 := by
    rw [show J = L.image (fun v => ({v} : Finset G)) from rfl,card_image_of_injOn]
    · exact hl
    · exact fun _ _ _ _ h => singleton_injective h
  have eq : subsets L = insert L J := by
    apply Eq.symm
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_not_mem hn,hj,card_subsets,show L.card=2 from hl]
    decide
  have counts : ∀ S ∈ J, (whites X A S).card = 2^(X.card-A.card) := by
    intro S hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    have hh := mem_subsets.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hv⟩
    rw [card_whites ha hh,fits_one,shift_card]
  rw [groupOf,card_biUnion (fun _ ht _ hs hne => disj_whites ha ha ht hs (Or.inr hne)),
    eq,sum_insert hn,sum_congr rfl counts,sum_const,smul_eq_mul,hj]

def firstCell : Anchor ℤ where
  loc U := if h : U.Nonempty then U.min' h else 0
  move U hu v := by
    have hn : (shift U v).Nonempty := nonempty_shift.mpr hu
    dsimp only
    rw [dif_pos hn,dif_pos hu]
    refine le_antisymm (min'_le _ _ (shifted (min'_mem _ _) _)) ?_
    have he := min'_le U _ (mem_shift.mp (min'_mem _ hn))
    omega

theorem group_four :
    (whites four {0,2} (fits four {0,2})).card = 2 ∧ (groupOf four {0,2}).card = 10 := by
  have ha : {0,2} ∈ shapes firstCell four := by
    apply mem_shapes.mpr
    exact ⟨by decide,by decide,1,by decide⟩
  have bound := card_whites ha (full_choice ha)
  have tg := two_positions ha (by decide)
  rw [tg,bound]
  decide

end Grid.Examples

