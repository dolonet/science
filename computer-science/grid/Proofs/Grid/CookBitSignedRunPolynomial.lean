import Grid.CookBitSignedRunComplete

/-! A polynomial in the actual input length and prescribed running time
bounds the packed signed writer for each fixed source machine. -/
namespace Grid.Pipeline.Binary
open Complexity.CookTableau

private def PolyBound (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ K d : ℕ, ∀ n t, f n t ≤ K*(n+t+1)^d

private theorem pbConst (c : ℕ) : PolyBound (fun _ _ => c) :=
  ⟨c,0,fun _ _ => by simp⟩

private theorem pbInput : PolyBound (fun n _ => n) :=
  ⟨1,1,fun n t => by simp; omega⟩

private theorem pbClock : PolyBound (fun _ t => t) :=
  ⟨1,1,fun n t => by simp; omega⟩

private theorem pbAdd {f g : ℕ → ℕ → ℕ}
    (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n t => f n t+g n t) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a+b,max i j,fun n t => ?_⟩
  have hp : 1 ≤ n+t+1 := by omega
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha n t).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hp (le_max_left ..))))
    ((hb n t).trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp (le_max_right ..))))

private theorem pbMul {f g : ℕ → ℕ → ℕ}
    (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n t => f n t*g n t) := by
  obtain ⟨a,i,ha⟩ := hf
  obtain ⟨b,j,hb⟩ := hg
  refine ⟨a*b,i+j,fun n t => ?_⟩
  rw [Nat.pow_add]
  exact (Nat.mul_le_mul (ha n t) (hb n t)).trans_eq (by ac_rfl)

open Lean Elab Tactic Meta

local elab "polyStep" : tactic => withMainContext do
  let target := (← getMainTarget).consumeMData
  unless target.getAppFn.isConstOf ``PolyBound do
    throwError "expected a polynomial-bound judgment"
  let f := target.getAppArgs[0]!
  let rule ← lambdaTelescope f fun _ body =>
    let head := body.consumeMData.getAppFn
    return if head.isConstOf ``HAdd.hAdd || head.isConstOf ``Nat.add then ``pbAdd
      else if head.isConstOf ``HMul.hMul || head.isConstOf ``Nat.mul then ``pbMul
      else ``pbConst
  evalTactic (← `(tactic| apply $(mkIdent rule)))

local macro "polynomial" : tactic =>
  `(tactic| repeat first | assumption | exact pbInput | exact pbClock | polyStep)

private theorem pbBand : PolyBound band := by
  unfold band
  polynomial

private theorem pbEach {g h : ℕ → ℕ → ℕ} (hg : PolyBound g) (hh : PolyBound h) :
    PolyBound (fun n t => Scan.eachCharge (g n t) (h n t)) := by
  unfold Scan.eachCharge
  exact pbAdd (pbMul hg (pbAdd (pbMul (pbConst 3) hh) (pbConst 3))) (pbConst 2)

private theorem pbAppend {g h : ℕ → ℕ → ℕ} (hg : PolyBound g) (hh : PolyBound h) :
    PolyBound (fun n t => Scan.appendCharge (g n t) (h n t)) := by
  unfold Scan.appendCharge
  exact pbAdd (pbMul (pbConst 2) (pbAdd hg hh)) (pbConst 1)

private theorem pbOneHot {g : ℕ → ℕ → ℕ} (hg : PolyBound g) :
    PolyBound (fun n t => oneHotCharge (g n t)) := by
  unfold oneHotCharge
  exact pbAppend (pbAdd (pbMul (pbConst 2) hg) (pbConst 4)) (pbEach hg (pbEach hg (pbConst 5)))

private theorem pbUnique (q a r : ℕ) :
    PolyBound (fun n t => uniquenessCharge q a r t (band n t)) := by
  unfold uniquenessCharge
  exact pbAppend
    (pbEach (pbAdd pbClock (pbConst 1)) (pbAppend
      (pbAppend (pbConst (oneHotCharge q)) (pbOneHot pbBand)) (pbEach pbBand (pbConst (oneHotCharge a)))))
    (pbEach pbClock (pbConst (oneHotCharge r)))

private theorem pbTableau (q a r : ℕ) : PolyBound (tableauCharge q a r) := by
  have he : PolyBound endpointsCharge :=
    pbAppend (pbConst 9) (pbEach pbBand (pbAdd pbInput (pbConst 5)))
  have ha : PolyBound (fun n t => actionCharge r (band n t)) :=
    pbAdd (pbConst (r+2)) (pbAppend (pbConst 8) (pbEach pbBand (pbConst 17)))
  have hc : PolyBound (fun n t => copyCharge a (band n t)) :=
    pbEach pbBand (pbConst (Scan.eachCharge a 5))
  exact pbAppend (pbAppend (pbUnique q a (r+a)) he)
    (pbEach pbClock (pbAppend (pbEach (pbConst (r+a)) ha) hc))

private theorem pbWidth (q a r : ℕ) : PolyBound (fun n t => maxWidth q a r (band n t)) := by
  have hB := pbBand
  unfold maxWidth
  polynomial

private theorem pbCount (q a r : ℕ) : PolyBound (fun n t => tableauBound q a r t (band n t)) := by
  have hB := pbBand
  unfold tableauBound
  polynomial

private theorem pbAddress (q a r : ℕ) : PolyBound
    (fun n t => addressScale q a r t (band n t) (tableauBound q a r t (band n t)) (maxWidth q a r (band n t))) := by
  have hB := pbBand
  have hw := pbWidth q a r
  have hc := pbCount q a r
  unfold addressScale
  polynomial

private theorem pbWordCompiler (q a r : ℕ) : PolyBound (compileWordCharge q a r) := by
  have ht := pbTableau q a r
  have hw := pbWidth q a (r+a)
  have hc := pbCount q a (r+a)
  have ha := pbAddress q a (r+a)
  unfold compileWordCharge triplePrice wordPrice
  dsimp only
  simp only [pow_two]
  polynomial

private theorem pbSourceCap (q a r : ℕ) : PolyBound (signedSourceCap q a r) := by
  have hw := pbWidth q a (r+a)
  have hc := pbCount q a (r+a)
  have ha := pbAddress q a (r+a)
  have hB := pbBand
  unfold signedSourceCap clauseWordCap baseVariables
  dsimp only
  polynomial

private theorem pbPreparation {f : ℕ → ℕ → ℕ} (H : PolyBound f) :
    PolyBound (fun n t => signedPrepareCharge (f n t)) := by
  unfold signedPrepareCharge signedHeaderCharge
  polynomial

private def explicitSignedBlockCharge (w U : ℕ) :=
  let L := 3*(3*signedLitCharge w U+2)+1
  2*(2*(L+L)+1+2)+1+1

private theorem streamCharge_formula (w U K : ℕ) :
    signedStreamCharge w U K = 5*w+3+(K*(3*(2*(3*explicitSignedBlockCharge w U+2)+1)+2)+1) := rfl

private theorem pbWriter {w f k : ℕ → ℕ → ℕ} (hw : PolyBound w) (hf : PolyBound f)
    (hk : PolyBound k) :
    PolyBound (fun n t => signedStreamCharge (w n t) (f n t) (k n t)) := by
  simp only [streamCharge_formula,explicitSignedBlockCharge,signedLitCharge,wordPrice,pow_two]
  polynomial

private theorem pbPackedExtra {f : ℕ → ℕ → ℕ} (h : PolyBound f) :
    PolyBound (fun n t => signedPackedExtra (f n t)) := by
  unfold signedPackedExtra signedFieldCharge
  polynomial

theorem signedPackedSourceCharge_polynomial (q a r : ℕ) :
    ∃ K d : ℕ, ∀ n T, signedPackedSourceCharge q a r n T ≤ K*(n+T+1)^d := by
  change PolyBound (signedPackedSourceCharge q a r)
  have hc := pbSourceCap q a r
  have ht := pbWordCompiler q a r
  have hp := pbPreparation hc
  have hw := pbWriter (pbAdd hc (pbConst 6)) hc (pbMul (pbConst 2) hc)
  have he := pbPackedExtra hc
  exact pbAdd (pbAdd (pbAdd ht hp) hw) (pbMul (pbMul (pbConst 2) hc) he)

theorem runSignedPackedSource_polynomial (P : ListedMachine q a) (zero one : Fin a) :
    ∃ K d : ℕ, ∀ input T, (runSignedPackedSource P zero one input T).visits ≤ K*(input.length+T+1)^d := by
  obtain ⟨K,d,h⟩ := signedPackedSourceCharge_polynomial q a P.instructions.length
  exact ⟨K,d,fun input T => (runSignedPackedSource_cost P zero one input T).trans (h input.length T)⟩

end Grid.Pipeline.Binary
