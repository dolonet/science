import Grid.LPathSweep
import Grid.RSpacePathStagePacket

/-! A finite countdown around a packet action. The action returns to
word boundaries and accounts for precisely the consumed witness prefix. -/
namespace Grid.LPath
open Closed Closed.Register Closed.Macro LBank
open Grid.Register.RSpace
variable {r b : ℕ} {σ : Type}

def pass (step : σ → Stream → σ × Stream) : ℕ → σ → Stream → σ × Stream
  | 0,a,x => (a,x)
  | n+1,a,x => let y := step a x; pass step n y.1 y.2

def countdown (i : Fin (r+10)) (code : Prog r) : Prog r :=
  .seq (.deterministic (seekOne i))
    (.seq (.repeatWhile (hasMore i) (.seq (.deterministic (rewind (.work i)))
      (.seq code (.deterministic (seekOne i))))) (.deterministic (rewind (.work i))))

theorem pass_length {step : σ → Stream → σ × Stream}
    (h : ∀ a x, (step a x).2.length ≤ x.length) (n : ℕ) (a : σ) (x : Stream) :
    (pass step n a x).2.length ≤ x.length := by
  induction n generalizing a x with
  | zero => rfl
  | succ n ih => exact (ih (step a x).1 (step a x).2).trans (h a x)

theorem countdown_exact (src : Tape) (w : ℕ) (i : Fin (r+10)) (code : Prog r)
    (step : σ → Stream → σ × Stream) (R : ℕ → σ → File r → Prop)
    (count : ∀ j a v, R j a v → v i = j) (hlen : ∀ a x, (step a x).2.length ≤ x.length)
    (body : ∀ (j : ℕ) (a : σ) (v : File r) (x tail : Stream),
      R (j+1) a v → Fits v w → x.length ≤ v (budget r) →
      (tail = [] ∨ x.length = v (budget r)) →
      ∃ u : File r, Fits u w ∧ R j (step a x).1 u ∧ Effects b v u x (step a x).2 ∧
        Choice.Eval code (bank src w v) (x++tail) (bank src w u) ((step a x).2++tail))
    (j : ℕ) (a : σ) (v : File r) (x tail : Stream) (hv : Fits v w) (hR : R j a v)
    (hx : x.length ≤ v (budget r)) (ht : tail = [] ∨ x.length = v (budget r)) :
    let y := pass step j a x
    ∃ u : File r, Fits u w ∧ R 0 y.1 u ∧ Effects b v u x y.2 ∧
      Choice.Eval (countdown i code) (bank src w v) (x++tail) (bank src w u) (y.2++tail) := by
  let loop := Choice.Script.repeatWhile (hasMore i) (.seq (.deterministic (rewind (.work i)))
    (.seq code (.deterministic (seekOne i))))
  have trace (j : ℕ) (a : σ) (v : File r) (x : Stream) (hv : Fits v w) (hR : R j a v)
      (hx : x.length ≤ v (budget r)) (ht : tail = [] ∨ x.length = v (budget r)) :
      let y := pass step j a x
      ∃ u : File r, Fits u w ∧ R 0 y.1 u ∧ Effects b v u x y.2 ∧
        Choice.Eval loop (looking i src w v) (x++tail) (looking i src w u) (y.2++tail) := by
    induction j generalizing a v x with
    | zero =>
      refine ⟨v,hv,hR,⟨fun _ _ _ => rfl,by simp [pass]⟩,.stop ?_⟩
      rw [hasMore_eq _ _ _ _ hv,count 0 a v hR]; decide
    | succ j ih =>
      obtain ⟨t,htt,hRt,st,et⟩ := body j a v x tail hR hv hx ht
      obtain ⟨hy,hyt⟩ := st.next hx ht (hlen a x)
      obtain ⟨u,hu,hRu,su,eu⟩ := ih _ _ _ htt hRt hy hyt
      refine ⟨u,hu,hRu,st.trans su (hlen a x) (pass_length hlen j _ _),.again ?_ ?_ eu⟩
      · rw [hasMore_eq _ _ _ _ hv,count _ _ _ hR]; simp
      · exact .seq (.det (Closed.Macro.restore_eval (bank_AtWord ..)))
          (.seq et (.det (focus_eval (bank_AtWord ..))))
  obtain ⟨u,hu,hRu,su,eu⟩ := trace j a v x hv hR hx ht
  exact ⟨u,hu,hRu,su,.seq (.det (focus_eval (bank_AtWord ..)))
    (.seq eu (.det (Closed.Macro.restore_eval (bank_AtWord ..))))⟩

end Grid.LPath
