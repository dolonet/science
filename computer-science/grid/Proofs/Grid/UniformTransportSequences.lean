import Grid.UniformTransportLimits

/-! Removing a finite initial segment permits one-cell presentations.
The binary-cube probabilities also transport along arbitrary growing
sequences of active dimensions. -/
namespace Grid.UniformTransport
open Finset Estimates

private theorem converge_after {f : ℕ → ℚ} {q : ℚ} {m : ℕ}
    (h : Converges (fun j => f (m+j)) q) : Converges f q := by
  intro ε hp
  obtain ⟨k,hk⟩ := h ε hp
  refine ⟨m+k,fun j hj => ?_⟩
  have hh := hk (j-m) (by omega)
  dsimp only at hh
  rwa [show m+(j-m) = j by omega] at hh

private theorem converge_along {f : ℕ → ℚ} {q : ℚ} {k : ℕ → ℕ}
    (hg : Grows k) (h : Converges f q) : Converges (fun j => f (k j)) q := by
  intro ε hp
  obtain ⟨m,hm⟩ := h ε hp
  obtain ⟨l,hl⟩ := hg m
  exact ⟨l,fun j hj => hm (k j) (hl j hj)⟩

private theorem equivalent_along {f g : ℕ → ℚ} {k : ℕ → ℕ}
    (hg : Grows k) (h : Equivalent f g) : Equivalent (fun j => f (k j)) (fun j => g (k j)) := by
  change Converges (fun j => f (k j)/g (k j)) 1
  exact converge_along (f:=fun i => f i/g i) hg h

theorem corollary14_eventual (d : ℕ → ℕ) (n : (j : ℕ) → Fin (d j) → ℤ)
    (l : (j : ℕ) → Fin (d j)) (hn : ∀ j i, 1 ≤ n j i)
    (hl : ∀ j i, n j i ≤ n j (l j)) (hg : Grows (fun j => area (n j) (l j))) :
    let S := fun j => activeFaceSum (n j) (1/3)
    let B := fun j => 2*activeFaceSum (n j) beta
    Equivalent (fun j => (counts (n j)).g-gx (n j)) S ∧
    Equivalent (fun j => (counts (n j)).r-gx (n j)-mu (volume (n j))) B ∧
    Converges (fun j => ((counts (n j)).r-1+mu (volume (n j))-
      2*rho (volume (n j))-S j)/S j) 0 := by
  obtain ⟨m,hm⟩ := hg 2
  have hlong (j) (hj : m ≤ j) : 1 < n j (l j) := by
    by_contra hb
    have hc (i) : n j i = 1 := by have := hn j i; have := hl j i; omega
    have ha : area (n j) (l j) = 1 := by simp [area,hc]
    have hh := hm j hj
    change 2 ≤ area (n j) (l j) at hh
    omega
  let R : PaddedRectangles :=
    ⟨fun j => d (m+j),fun j => n (m+j),fun j => l (m+j),fun j => hn (m+j),
      fun j => hl (m+j),fun j => hlong (m+j) (Nat.le_add_right ..),fun k => by
        obtain ⟨t,th⟩ := hg k
        exact ⟨t,fun j hj => th (m+j) (hj.trans (Nat.le_add_left ..))⟩⟩
  have h := R.corollary14_masses
  exact ⟨converge_after (m:=m) h.1,converge_after (m:=m) h.2.1,converge_after (m:=m) h.2.2⟩

theorem cube_conditional_along (d : ℕ → ℕ) (n : (j : ℕ) → Fin (d j) → ℤ)
    (k : ℕ → ℕ) (hg : Grows k) (hn : ∀ j i, 1 ≤ n j i)
    (hd : ∀ j, dim (n j) = k j+1) (ht : ∀ j i, 1 < n j i → n j i = 2) :
    Equivalent (fun j => movableFraction (n j)) (fun j => (1/2:ℚ)^(Cube.width (k j)+1)) ∧
    Equivalent (fun j => multipleFraction (n j))
      (fun j => (k j+1:ℚ)/2*(3/4:ℚ)^Cube.width (k j)) ∧
    Equivalent (fun j => invariantMovableFraction (n j))
      (fun j => rho (Cube.width (k j))/(2*(k j+1:ℚ))) ∧
    Converges (fun j => invariantMultipleFraction (n j)) (1/2) := by
  have h₁ (j) := (cube_fraction_eq (n j) (hn j) (hd j) (ht j)).1
  have h₂ (j) := (cube_fraction_eq (n j) (hn j) (hd j) (ht j)).2.1
  have h₃ (j) := (cube_fraction_eq (n j) (hn j) (hd j) (ht j)).2.2.1
  have h₄ (j) := (cube_fraction_eq (n j) (hn j) (hd j) (ht j)).2.2.2
  simpa only [h₁,h₂,h₃,h₄] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨equivalent_along hg Cube.cube_dictionary_movable,
      equivalent_along hg Cube.cube_dictionary_multiple,
      equivalent_along hg Cube.cube_invariant_movable,
      converge_along hg Cube.cube_invariant_multiple⟩)

end Grid.UniformTransport
