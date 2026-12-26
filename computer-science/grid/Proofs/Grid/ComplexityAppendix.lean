import Grid.ComplexityLayerScan
import Grid.ComplexityScreens
import Grid.ComplexityHardness
import Grid.ComplexityShiftList

/-!
# Appendix A. Recognition by a capped scan and survivor tests

This module imports the component scan results. The following statements join
the two scans, the candidate and the interior verification. Traces are
mathematical observations. A consumer of the streamed ranks retains only
the hits of the current rank, up to the cap.
-/
namespace Grid.Recognition.Scan
open Finset
variable {G : Type} [DecidableEq G] {X E : Finset G} {f L : Finset (Finset G)}

/-- Stream one layer and stop on overflow. A complement can be recorded
instead of the support by replacing the input addresses at output time. -/
def collect (n : ℕ) (f : Finset (Finset G)) :
    List (Finset G) → Finset (Finset G) → Option (Finset (Finset G))
  | [], s => if s.card ≤ n then some s else none
  | E::es, s =>
    if E ∈ f then
      if (insert E s).card ≤ n then collect n f es (insert E s) else none
    else collect n f es s

theorem collect_eq (n : ℕ) (f : Finset (Finset G)) (l : List (Finset G))
    (s : Finset (Finset G)) :
    collect n f l s =
      let H := s ∪ (l.toFinset.filter (· ∈ f))
      if H.card ≤ n then some H else none := by
  induction l generalizing s with
  | nil => simp [collect]
  | cons E es ih =>
    rw [collect]
    dsimp only
    by_cases h : E ∈ f
    · rw [if_pos h,List.toFinset_cons,filter_insert,if_pos h,union_insert,← insert_union]
      by_cases hc : (insert E s).card ≤ n
      · rw [if_pos hc,ih]
      · have ho : ¬ (insert E s ∪ es.toFinset.filter (· ∈ f)).card ≤ n :=
          fun hh => hc ((card_le_card (subset_union_left ..)).trans hh)
        rw [if_neg hc,if_neg ho]
    · rw [if_neg h,List.toFinset_cons,filter_insert,if_neg h,ih]

theorem rank_buffer (n : ℕ) (f : Finset (Finset G)) (S : Finset (Finset G)) :
    collect n f S.toList ∅ =
      let H := S.filter (· ∈ f)
      if H.card ≤ n then some H else none := by
  rw [collect_eq]
  simp

theorem complement_count (h : ∀ F ∈ L, F ⊆ X) :
    (L.image (fun F => X \ F)).card = L.card := by
  apply card_image_of_injOn
  intro E he D hd heq
  have hh := congrArg (fun F => X \ F) heq
  dsimp only at hh
  rwa [Finset.sdiff_sdiff_eq_self (h _ he),Finset.sdiff_sdiff_eq_self (h _ hd)] at hh

variable [AddCommGroup G]

/-- The order of the guards matters. A failed list or validity test
discards the candidate before visiting the open interval of weights. -/
def test (o : Anchor G) (X : Finset G) (f : Finset (Finset G)) (r : Restriction G) :=
  let (L,H) := summary X f
  L.card ≤ X.card ∧ H.card ≤ X.card ∧
  let (A,B,T) := recover o L H
  Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧ r A B T ∧
    L = T.image (shift A) ∧ H = T.image (shift B) ∧
    ∀ E ∈ middle X A.card (X.card-B.card), E ∈ f ↔ (survivors A B T E X.toList).Nonempty

theorem proposition15_test (o : Anchor G) (hf : ∀ F ∈ f, F ⊆ X) (r : Restriction G) :
    test o X f r ↔ Recognized o X f r := by
  rw [← recognition_correct o hf r,test,summary_eq hf,verify]
  dsimp only
  generalize recover o (lowerList f) (upperList X f) = C
  obtain ⟨A,B,T⟩ := C
  dsimp only
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hv
  simp only [middle,mem_toList, mem_filter,mem_powerset,survivors_final hv,and_imp]

theorem proposition15_description (o : Anchor G) (hf : ∀ F ∈ f, F ⊆ X)
    (r : Restriction G) (ht : test o X f r) :
    let (L,H) := summary X f
    let (A,B,T) := recover o L H
    Valid X A B T ∧ o.loc (A ∪ B) = 0 ∧ r A B T ∧ f = table X A B T ∧
    (plan X f A.card (X.card-B.card)).Nodup ∧
    (plan X f A.card (X.card-B.card)).length = 2^X.card := by
  obtain ⟨A,B,T,hv,hn,hr,rfl⟩ := (proposition15_test o hf r).mp ht
  rw [summary_eq hf]
  dsimp only
  rw [recover_table o hv hn]
  have he : summary X (table X A B T) = (T.image (shift A),T.image (shift B)) := by
    rw [summary_eq hf,(lists hv).1,(lists hv).2]
  have hp := checked_plan hf hv he
  exact ⟨hv,hn,hr,rfl,hp.1,hp.2.1⟩

end Grid.Recognition.Scan

namespace Grid.Recognition
open Finset Succinct
open Isolation (Term)
open Complexity (Mode)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
variable {f : Finset (Finset (ι → ℤ))} {D : Finset (Term (ι → ℤ))}

/-- The truth-table test decides exactly the three counted families. -/
theorem screen_test (mode : Mode) (hf : ∀ F ∈ f, F ⊆ screen n) :
    Scan.test (axes ι) (screen n) f (require n mode) ↔ f ∈ family n mode :=
  (Scan.proposition15_test _ hf _).trans (normalized_family mode)

/-- The DNF test decides the same three families at width two. -/
theorem screen_DNF (mode : Mode) (h : ∀ t ∈ D, t.pos ⊆ screen n ∧ t.neg ⊆ screen n)
    (hw : AtMost D 2) :
    verifyDNF (axes ι) (screen n) (prune D) (require n mode) 2 ↔
      models (screen n) D ∈ family n mode := by
  obtain ⟨hc,he,_⟩ := clean_prune h
  rw [verifyDNF_correct _ hc (prune_width hw), normalized_family,he]

/-- Every deterministic recognition tree makes all table probes on zero. -/
theorem exact_probe (mode : Mode) (hx : (screen n).Nonempty)
    (a : Complexity.Probes.Tree (Addr (screen n)))
    (ha : ∀ t, Complexity.Probes.answer t a = classify (axes ι) (screen n) (require n mode) t)
    (i : Addr (screen n)) : i ∈ Complexity.Probes.trace (Complexity.Probes.zeroTable _) a :=
  Complexity.Probes.deterministic _ (sensitive _ hx _ (classes_admit hx mode)) a ha i

end Grid.Recognition

