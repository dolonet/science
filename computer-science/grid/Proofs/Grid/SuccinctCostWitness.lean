import Grid.SuccinctCost

/-! # Soundness, completeness and bit size of search certificates -/

namespace Grid.SuccinctCost
open Finset Succinct Recognition
open Isolation (Term)
open Complexity (Mode)

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X A B T : Finset G} {D : Finset (Term G)}

abbrev Packet (X : Finset G) (D : Finset (Term G)) :=
  ↥D → ↥D → ↥X.powerset

def packetBits (C : Packet X D) : ↥D → ↥D → ↥X → Bool :=
  fun a b x => decide (x.val ∈ (C a b).val)

theorem packet_injective : Function.Injective (packetBits (X:=X) (D:=D)) := by
  intro V W h
  funext a b
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ X
  · simpa [packetBits] using congrFun (congrFun (congrFun h a) b) ⟨x,hx⟩
  · exact iff_of_false (fun hv => hx (mem_powerset.mp (V a b).property hv))
      (fun hw => hx (mem_powerset.mp (W a b).property hw))

theorem witness_size (X : Finset G) (D : Finset (Term G)) :
    Fintype.card (↥D × ↥D × ↥X) = D.card^2*X.card := by
  simp [pow_two,mul_assoc]

def accepts (D : Finset (Term G)) (E : Finset G) := ∃ t ∈ D, t.holds E

def rejects (X : Finset G) (m : Mode) (D : Finset (Term G)) (C : Packet X D) :=
  ∀ a : ↥D, ∀ b : ↥D,
    let E := (C a b).val
    let A := a.val.pos
    let B := b.val.neg
    ¬ (admissible X m D A B ∧ (accepts D E ↔ Search A B (starts X D A B) E))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {P Q S : Finset (ι → ℤ)} {F : Finset (Term (ι → ℤ))}

theorem mode_equiv (h : Valid (screen n) P Q S) (hl : (axes ι).loc (P ∪ Q) = 0)
    (m : Mode) : modeOK (screen n) m (P ∪ Q) S ↔ require n m P Q S := by
  have hf := h.active.mono h.allowed
  have hs : P ∪ Q ∈ shapes (axes ι) (screen n) := mem_shapes.mpr ⟨h.mask,hl,hf⟩
  cases m with
  | R => rfl
  | S => rfl
  | I =>
    rw [modeOK,require,double_fits h.mask hf,shape_hull hs]
    exact and_congr_right fun _ => eq_comm

theorem candidate_in (h : Valid (screen n) P Q S) {m : Mode}
    (hm : modeOK (screen n) m (P ∪ Q) S) :
    table (screen n) P Q S ∈ family n m := by
  let z := -(axes ι).loc (P ∪ Q)
  have hn : (axes ι).loc (shift P z ∪ shift Q z) = 0 := by
    rw [← shift_union,(axes ι).move _ h.mask]
    exact add_neg_self _
  exact (normalized_family m).mp
    ⟨_,_,_,h.rebase z,hn,(mode_equiv (h.rebase z) hn m).mp (mode_shift h z hm),
      (rebase_table ..).symm⟩

theorem candidates (hc : Clean (screen n) F) (m : Mode) :
    models (screen n) F ∈ family n m ↔
      ∃ a : ↥F, ∃ b : ↥F,
        let A := a.val.pos
        let B := b.val.neg
        admissible (screen n) m F A B ∧
          models (screen n) F = table (screen n) A B (starts (screen n) F A B) := by
  constructor
  · intro hm
    obtain ⟨P,Q,T,hv,hl,hr,e⟩ := (normalized_family m).mpr hm
    obtain ⟨u,hu⟩ := hv.active
    obtain ⟨a,ha,b,hb,ea,eb,es⟩ := chosen_pair (axes ι) hc hv e hu
    refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_⟩
    dsimp only
    rw [admissible,es,ea,eb,rebase_table]
    exact ⟨⟨union_ne.mp (hv.rebase u).mask,(hv.rebase u).sep,
      mode_shift hv u ((mode_equiv hv hl m).mpr hr)⟩,e⟩
  · rintro ⟨a,b,ha,e⟩
    rw [e]
    exact candidate_in (candidate_valid hc a.property b.property ha) ha.2.2

theorem certificate (hc : Clean (screen n) F) (m : Mode) :
    models (screen n) F ∉ family n m ↔ ∃ C : Packet (screen n) F, rejects (screen n) m F C := by
  rw [candidates hc]
  constructor
  · intro bad
    have ex : ∀ a : ↥F, ∀ b : ↥F, ∃ E : ↥(screen n).powerset,
        ¬(admissible (screen n) m F a.val.pos b.val.neg ∧
        (accepts F E.val ↔ Search a.val.pos b.val.neg
          (starts (screen n) F a.val.pos b.val.neg) E.val)) := by
      intro a b
      by_contra miss
      push_neg at miss
      refine bad ⟨a,b,(miss ⟨∅,by simp⟩).1,?_⟩
      ext E
      rw [mem_models,mem_table,and_congr_right_iff]
      exact fun he => (miss ⟨E,mem_powerset.mpr he⟩).2
    exact ⟨fun a b => (ex a b).choose,fun a b => (ex a b).choose_spec⟩
  · rintro ⟨C,h⟩ ⟨a,b,ha,e⟩
    apply h a b
    refine ⟨ha,?_⟩
    have he := mem_powerset.mp (C a b).property
    have eq := congrArg (fun f => (C a b).val ∈ f) e
    simpa [mem_models,he,accepts] using eq

end Grid.SuccinctCost

