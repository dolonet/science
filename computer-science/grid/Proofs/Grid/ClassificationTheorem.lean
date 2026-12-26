import Grid.ClassificationHard
import Grid.RSpacePathFinal

/-! The sign and width cases of Theorem 16 use all five targets and
ordinary bit-string inputs. Every lower reduction returns a row. -/
namespace Grid.Classification
open Languages Recognize RectReader

theorem pair : CompleteNL (widthAtMost 2) ∧ CompleteNL (signsAtMost 1 1) :=
  ⟨⟨fun k => (LPath.upper_closed k).1,fun _ h => (graph h).1⟩,
    ⟨fun k => (LPath.upper_closed k).2,fun _ h => (graph h).2⟩⟩

def Circuit : Prop :=
  ∀ L, InP L → ∀ j : ℕ, LogWriter L (signsAtMost (j+2) 1) 3 ∧
    LogWriter L (signsAtMost 1 (j+2)) 3

theorem horn (c : Circuit) {p q : ℕ} (hm : min p q = 1) (hx : 2 ≤ max p q) :
    CompleteP (signsAtMost p q) := by
  refine ⟨SingleTape.oneSided hm hx,fun L h => ?_⟩
  rcases (by omega : (2 ≤ p ∧ q = 1) ∨ (p = 1 ∧ 2 ≤ q)) with ⟨hp,rfl⟩ | ⟨rfl,hq⟩
  · have H := (c L h (p-2)).1
    rwa [Nat.sub_add_cancel hp] at H
  · have H := (c L h (q-2)).2
    rwa [Nat.sub_add_cancel hq] at H

def Statement : Prop :=
  CompleteNL (widthAtMost 2) ∧ CompleteCoNP (widthAtMost 3) ∧
  (∀ p q : ℕ, min p q = 0 →
    ∀ k : Target, PlainRun.Decides (TargetLanguage (signsAtMost p q) k)) ∧
  CompleteNL (signsAtMost 1 1) ∧
  (∀ p q : ℕ, min p q = 1 → 2 ≤ max p q → CompleteP (signsAtMost p q)) ∧
  (∀ p q : ℕ, 2 ≤ min p q → CompleteCoNP (signsAtMost p q)) ∧
  PlainRun.Decides (Yes anyWidth Recognize.figure) ∧
  ∀ k : Target, InCoNP (TargetLanguage anyWidth k)

theorem assemble (c : Circuit) : Statement :=
  ⟨pair.1,three,fun _ _ h => PlainRun.signs h,pair.2,
    fun _ _ => horn c,fun _ _ => both,PlainRun.figure,fun k => (SingleTape.negative.2 k).1⟩

end Grid.Classification
