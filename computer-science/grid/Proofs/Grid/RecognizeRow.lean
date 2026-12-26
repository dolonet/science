import Grid.RecognizeTargets

/-! A raw row promise implies well-formedness of the very same bit
string. Consequently the reduction verdicts are equivalences of
membership in actual languages, including the total width cases. -/
namespace Grid.Recognize
open Scan Physical Succinct SuccinctCost RectReader
variable {d B : ℕ} {n : Fin d → ℤ} {l : List (Raw (Fin d) B)}
variable {D : Tape (screen n) l} {F : Book D}
variable {r : Policy} {y : Goal} {b : Engine} {p : Program} {x : List Bool}

open RowTransfer

def OnRow (r : Policy) (x : List Bool) :=
  ∃ (B : ℕ) (n : Fin 1 → ℤ) (l : List (Raw (Fin 1) B))
    (D : Tape (screen n) l) (F : Book D),
    (∀ i, 1 ≤ n i) ∧ x = BookTape.bookTape F ∧
      ∀ t ∈ l, r t.pos.length t.neg.length = true

theorem formed (h : OnRow r x) : Formed r x := by
  obtain ⟨B,n,l,D,F,hn,hv,hr⟩ := h
  exact ⟨1,B,n,l,D,F,by decide,hn,hv,hr⟩

variable {i j w : ℕ} {Y : Prop}

theorem row_format (h : Direct.Row x i j w Y)
    (hr : ∀ a b, a ≤ i → b ≤ j → a+b ≤ w → r a b = true) : OnRow r x := by
  obtain ⟨⟨n,B,rs,hn,hb,hs,hsize,hx,hbds⟩,_⟩ := h
  refine ⟨B,side n,printed hsize,listed hsize hn hb hs,directory hsize hn hb hs,
    fun _ => ?_,hx.trans (recording hsize hn hb hs).symm,?_⟩
  · change (1:ℤ) ≤ n
    omega
  · intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨h₁,h₂,h₃⟩ := hbds z.val z.property
    simpa only [List.length_map] using hr _ _ h₁ h₂ h₃

theorem fixed_verdict (h : Direct.Row x i j w Y) (k : Target) :
    Direct.Verdict x (mode (signedMethod i j)) (code (signedMethod i j) k) Y := by
  cases k
  · exact h.2.1 _
  · exact h.2.2.1
  · exact h.2.2.2

def Reduction (r : Policy) (x : List Bool) (Y : Prop) :=
  OnRow r x ∧ ∀ k, TargetLanguage r k x ↔ Y

theorem sign_row (h : Direct.Row x i j w Y) : Reduction (signsAtMost i j) x Y := by
  have H := row_format (r:=signsAtMost i j) h
    (fun _ _ hp hq _ => decide_eq_true ⟨hp,hq⟩)
  exact ⟨H,fun k => same_answer (signed k i j) (formed H) (fixed_verdict h k)⟩

theorem pair_row (h : Direct.Row x 1 1 2 Y) : Reduction (widthAtMost 2) x Y := by
  have H := row_format (r:=widthAtMost 2) h (fun _ _ _ _ hw => decide_eq_true hw)
  exact ⟨H,fun k => same_answer (pairs k) (formed H) (fixed_verdict h k)⟩

theorem triple_row (h : Direct.Row x 2 2 3 Y) : Reduction (widthAtMost 3) x Y := by
  have H := row_format (r:=widthAtMost 3) h (fun _ _ _ _ hw => decide_eq_true hw)
  exact ⟨H,fun k => same_answer (general _ k) (formed H) (fixed_verdict h k)⟩

end Grid.Recognize
