import Grid.ComplexityMetered
import Grid.ComplexityComplete

/-! Addressing a truth table by one incidence word, for any numbering
of cells. The set of positive supports interprets an oracle. -/
namespace Grid.Recognition.RandomAccess
open Finset DFS
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

abbrev Order (X : Finset G) := Fin X.card ≃ ↥X
abbrev Address (n : ℕ) := Fin n → Bool

def address (e : Order X) (E : Finset G) : Address X.card := fun i => pack X E (e i)

def unpack (e : Order X) (x : Address X.card) : Finset G :=
  (univ.filter (fun i => x i = true)).image (fun i => (e i).val)

theorem unpack_sub (e : Order X) (x : Address X.card) : unpack e x ⊆ X := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (e j).property

theorem read_after_write (e : Order X) (x : Address X.card) :
    address e (unpack e x) = x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [address,pack,decide_eq_true_eq,unpack,mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    have := e.injective (Subtype.ext h)
    subst j
    exact (mem_filter.mp hj).2
  · intro hx
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

theorem address_inj {E F : Finset G} (e : Order X) (h : E ⊆ X) (k : F ⊆ X)
    (he : address e E = address e F) : E = F := by
  apply pack_eq h k
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun he j

def positives (e : Order X) (input : Address X.card → Bool) :=
  X.powerset.filter (fun E => input (address e E))

theorem inside (e : Order X) (input : Address X.card → Bool) :
    ∀ E ∈ positives e input, E ⊆ X := by
  intro E h
  exact mem_powerset.mp (mem_filter.mp h).1

theorem query (e : Order X) (input : Address X.card → Bool) {E : Finset G} (h : E ⊆ X) :
    E ∈ positives e input ↔ input (address e E) = true :=
  (mem_filter.trans (and_iff_right (mem_powerset.mpr h)))

theorem exact_table (e : Order X) (input : Address X.card → Bool) (x : Address X.card) :
    unpack e x ∈ positives e input ↔ input x = true := by
  rw [query e input (unpack_sub ..),read_after_write]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
open Setup
open Complexity (Mode)

noncomputable def schedule (n : ι → ℤ) (m : Mode) (f : Finset (Finset (ι → ℤ))) :=
  match proposed n m f with
  | none => initialReads (screen n) f
  | some (A,B,T) => initialReads (screen n) f ++ finalReads (screen n) A B T

theorem admissible {f : Finset (Finset (ι → ℤ))} (hf : ∀ F ∈ f, F ⊆ screen n) (m : Mode) :
    (schedule n m f).Nodup ∧ (schedule n m f).length ≤ 2^(screen n).card ∧
      ∀ E ∈ schedule n m f, E ⊆ screen n := by
  unfold schedule proposed
  have hi := (initial_spec hf).2
  cases h : execBuffers (screen n) f with
  | none => exact ⟨(initial_reads_bound hf).1,(initial_reads_bound hf).2,hi⟩
  | some p =>
    obtain ⟨L,H⟩ := p
    simp only [Option.some_bind]
    cases he : (prepare n m L H).1 with
    | none => exact ⟨(initial_reads_bound hf).1,(initial_reads_bound hf).2,hi⟩
    | some c =>
      obtain ⟨A,B,T⟩ := c
      have hg := ((prepare_eq ..).mp he).2
      obtain ⟨hd,hl⟩ := checked_reads hf h hg
      refine ⟨hd,hl,fun E hE => ?_⟩
      rcases List.mem_append.mp hE with h₀|h₁
      · exact hi E h₀
      · have ht := List.mem_toFinset.mpr h₁
        rw [(final_spec hg.1).2] at ht
        exact mem_powerset.mp (mem_filter.mp ht).1

end Grid.Recognition.RandomAccess
