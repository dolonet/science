import Grid.BudgetRunPolynomial

namespace Grid.BudgetRun
open MatchCost Pipeline.Binary Complexity.CookTableau

open Lean Elab Tactic Meta

local elab "budgetPolyStep" : tactic => withMainContext do
  let target := (← getMainTarget).consumeMData
  unless target.getAppFn.isConstOf ``HasBound do
    throwError "expected a polynomial-bound judgment"
  let rule ← lambdaTelescope target.getAppArgs[0]! fun _ body =>
    let head := body.consumeMData.getAppFn
    return if head.isConstOf ``HAdd.hAdd || head.isConstOf ``Nat.add then ``bound_add
      else if head.isConstOf ``HMul.hMul || head.isConstOf ``Nat.mul then ``bound_mul
      else if head.isConstOf ``HPow.hPow || head.isConstOf ``Nat.pow then ``bound_pow
      else ``bound_const
  evalTactic (← `(tactic| apply $(mkIdent rule)))

local macro "polynomial" : tactic =>
  `(tactic| repeat first | assumption | exact bound_first | exact bound_second | budgetPolyStep)

theorem bound_maxSide : HasBound (fun n _ => maxSide n) := by
  unfold maxSide
  polynomial

theorem bound_maxVertices : HasBound (fun n _ => maxVertices n) :=
  bound_mul (bound_const 3) bound_maxSide

private theorem bound_maxRows : HasBound (fun n _ => maxRows n) :=
  bound_mul (bound_const 1024) (bound_pow 6 (bound_add (bound_const 1) bound_maxVertices))

private theorem bound_maxBudget : HasBound (fun n _ => maxBudget n) :=
  bound_add bound_maxSide
    (bound_mul (bound_const 256) (bound_pow 6 (bound_add (bound_const 1) bound_maxVertices)))

private theorem bound_edge : HasBound (fun n _ => edgeCharge n (maxSide n)) := by
  have ha := bound_maxSide
  unfold edgeCharge trialCharge
  polynomial

private theorem bound_oldTable {n e s rows holes : ℕ → ℕ → ℕ}
    (hn : HasBound n) (he : HasBound e) (hs : HasBound s)
    (hr : HasBound rows) (hh : HasBound holes) :
    HasBound (fun a b => tableCharge (n a b) (e a b) (s a b) (rows a b) (holes a b)) := by
  have ha : HasBound (fun a b => allowedCharge (e a b) (s a b)) := by unfold allowedCharge; polynomial
  have hp : HasBound (fun a b => pointCharge (n a b) (s a b)) := by unfold pointCharge; polynomial
  have hc : HasBound (fun a b => coverCharge (n a b) (e a b)) := by unfold coverCharge; polynomial
  have hlo : HasBound (fun a b => holeCharge (n a b) (e a b) (s a b)) :=
    bound_add (bound_add ha hp) (bound_const 2)
  have hhi : HasBound (fun a b => bitCharge (n a b) (e a b) (s a b)) := by unfold bitCharge; polynomial
  unfold tableCharge
  polynomial

theorem match_word_charge_bound : HasBound (fun n _ => MatchCost.totalCharge n) := by
  have hi : HasBound (fun n _ => inputCharge n) := by unfold inputCharge; polynomial
  have ht := bound_oldTable bound_maxVertices (bound_pow 3 bound_maxSide)
    (bound_mul (bound_const 6) (bound_add bound_maxVertices (bound_const 1))) bound_maxRows bound_maxRows
  have hp := bound_mul (bound_const 16) (bound_add (bound_pow 3 bound_maxSide) (bound_const 1))
  have hr := bound_mul (bound_const 4) bound_maxRows
  have hb := bound_mul (bound_const 16) (bound_add bound_maxBudget (bound_const 2))
  exact bound_add hi (bound_add (bound_add (bound_add (bound_add bound_edge ht) hp) hr) hb)

private theorem bound_wordPrice {f : ℕ → ℕ → ℕ} (h : HasBound f) :
    HasBound (fun n T => wordPrice (f n T)) := by
  unfold wordPrice
  polynomial

private theorem bound_slotPrice {f : ℕ → ℕ → ℕ} (h : HasBound f) :
    HasBound (fun n T => slotBitPrice (f n T)) := by
  have hu := bound_add (bound_mul (bound_const 4) h) (bound_const 12)
  have hw := bound_wordPrice hu
  exact bound_add (bound_add (bound_mul (bound_const 4) hw) (bound_mul (bound_const 80) hu)) (bound_const 29)

private theorem bound_bitRowWidth {f : ℕ → ℕ → ℕ} (h : HasBound f) :
    HasBound (fun n T => rowWordWidth (f n T)) := by
  unfold rowWordWidth
  polynomial

private theorem bound_rowScan {r p s t : ℕ → ℕ → ℕ}
    (hr : HasBound r) (hp : HasBound p) (hs : HasBound s) (ht : HasBound t) (k c : ℕ) :
    HasBound (fun n T => ((r n T+k*p n T+c)*s n T+2)*t n T) :=
  bound_mul (bound_add (bound_mul (bound_add (bound_add hr (bound_mul (bound_const k) hp)) (bound_const c)) hs)
    (bound_const 2)) ht

private theorem bound_guardRow {f g : ℕ → ℕ → ℕ} (h : HasBound f) (hg : HasBound g) :
    HasBound (fun n T => guardedRowCharge (f n T) (g n T)) := by
  have hw := bound_wordPrice (bound_bitRowWidth h)
  have hr := bound_slotPrice (bound_bitRowWidth h)
  have hp := bound_add (bound_mul (bound_const 3) hw) (bound_const 3)
  have hs := bound_mul (bound_const 6) (bound_add h (bound_const 1))
  have hA := bound_rowScan hr hp hs hg 3 8
  have hB := bound_rowScan hr hp hs h 1 2
  have hB' : HasBound (fun n T => ((slotBitPrice (rowWordWidth (f n T))+
      (3*wordPrice (rowWordWidth (f n T))+3)+2)*(6*(f n T+1))+2)*f n T) := by
    simpa only [one_mul] using hB
  have hC := bound_mul (bound_add hr (bound_const 1)) hs
  exact bound_add (bound_add (bound_add (bound_add (bound_add (bound_add
    (bound_add (bound_mul (bound_const 4) hw) hA) (bound_const 1)) hB') (bound_const 1))
    hC) (bound_const 2)) (bound_const 12)

private theorem bound_corePrice {f : ℕ → ℕ → ℕ} (h : HasBound f) :
    HasBound (fun n T => coreReadPrice (f n T)) := by
  have hr := bound_slotPrice h
  have hp := bound_wordPrice (bound_add (bound_mul (bound_const 4) h) (bound_const 12))
  exact bound_add (bound_add hr hp) (bound_const 1)

private theorem bound_holeRow {f g : ℕ → ℕ → ℕ} (h : HasBound f) (hg : HasBound g) :
    HasBound (fun n T => holeRowCharge (f n T) (g n T)) := by
  have hw := bound_wordPrice (bound_bitRowWidth h)
  have hr := bound_corePrice (bound_bitRowWidth h)
  have hp := bound_add (bound_mul (bound_const 3) hw) (bound_const 3)
  have hs := bound_mul (bound_const 6) (bound_add h (bound_const 1))
  have hA := bound_rowScan hr hp hs hg 3 8
  have hB := bound_rowScan hr hp hs h 1 2
  have hB' : HasBound (fun n T => ((coreReadPrice (rowWordWidth (f n T))+
      (3*wordPrice (rowWordWidth (f n T))+3)+2)*(6*(f n T+1))+2)*f n T) := by
    simpa only [one_mul] using hB
  exact bound_add (bound_add (bound_add (bound_add hA (bound_const 1)) hB') (bound_const 1)) (bound_const 2)

theorem bound_bitTable {f g b : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g) (hb : HasBound b) :
    HasBound (fun n T => bitTableCharge (f n T) (g n T) (b n T)) := by
  have hc : HasBound (fun n T => coverBitCharge (f n T) (g n T)) := by unfold coverBitCharge; polynomial
  have hR : HasBound (fun n T => fullRowCap (f n T)) := by unfold fullRowCap; polynomial
  have hH := bound_holeRow hf hg
  have hG := bound_guardRow hf hg
  have hh := bound_add (bound_mul hR (bound_add (bound_add hH (bound_mul (bound_const 10) hR)) (bound_const 4))) (bound_const 1)
  have hg' := bound_add (bound_mul (bound_add hG (bound_const 1)) hR) (bound_const 1)
  have ha := bound_add (bound_mul (bound_const 10) (bound_add hb hR)) (bound_const 2)
  exact bound_add (bound_add (bound_add (bound_add hc hh) hg') ha) (bound_const 16)

theorem matching_bit_charge_bound : HasBound (fun n _ => matchingBitCharge n) :=
  bound_add match_word_charge_bound (bound_bitTable bound_maxVertices (bound_pow 3 bound_maxSide)
    (bound_add bound_maxSide (bound_const 1)))

theorem compiledBitCharge_polynomial (q a r : ℕ) : HasBound (compiledBitCharge q a r) :=
  bound_add (compile_input_bound q a r)
    (bound_comp matching_bit_charge_bound (stream_input_bound q a r))

theorem compileBitMatching_polynomial (P : ListedMachine q a) (zero one : Fin a) :
    ∃ K d : ℕ, ∀ input T, (compileBitMatching P zero one input T).visits ≤ K*(input.length+T+1)^d := by
  obtain ⟨K,d,h⟩ := compiledBitCharge_polynomial q a P.instructions.length
  exact ⟨K,d,fun input T => (compileBitMatching_cost P zero one input T).trans (h input.length T)⟩

open Verifier Verifier.Loop

private theorem bound_fold {f g : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun n T => Gate.foldSize (f n T) (g n T)) :=
  bound_add (bound_const 1) (bound_mul hf (bound_add hg (bound_const 1)))

private theorem bound_doubleFold {f g : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun n T => doubleFold (f n T) (g n T)) :=
  bound_fold hf (bound_fold hf hg)

private theorem bound_ruleWork {f : ℕ → ℕ → ℕ} (hf : HasBound f) :
    HasBound (fun n T => ruleWork (f n T) (f n T)) := by
  have hD := bound_fold hf (bound_const 1)
  have hA := bound_doubleFold hf (bound_add (bound_doubleFold hf (bound_add hD (bound_const 2))) (bound_const 2))
  have hF := bound_fold hf (bound_add (bound_fold hf hD) (bound_const 4))
  have hB := bound_mul (bound_const 2) (bound_fold hf (bound_const 3))
  have hC := bound_doubleFold hf (bound_const 1)
  have hE := bound_doubleFold hf (bound_add (bound_mul (bound_const 2) hF) (bound_const 7))
  exact bound_add (bound_add (bound_add (bound_add hA hB) hC) hE) (bound_const 4)

private theorem bound_hitWork {f : ℕ → ℕ → ℕ} (hf : HasBound f) :
    HasBound (fun n T => hitWork (f n T) (f n T)) := by
  have hC := bound_fold hf (bound_add (bound_fold hf (bound_const 1)) (bound_const 2))
  exact bound_doubleFold hf (bound_add (bound_fold hf
    (bound_add (bound_mul (bound_const 2) hC) (bound_const 5))) (bound_const 2))

private theorem bound_verifyWork {f : ℕ → ℕ → ℕ} (hf : HasBound f) :
    HasBound (fun n T => work (f n T) (f n T) (f n T) (f n T) (f n T)) := by
  have hr := bound_fold hf (bound_ruleWork hf)
  have ht := bound_fold hf (bound_add (bound_fold hf (bound_hitWork hf)) (bound_const 2))
  unfold work
  polynomial

theorem bound_verifier {f g : ℕ → ℕ → ℕ} (hf : HasBound f) (hg : HasBound g) :
    HasBound (fun n T => BudgetVerify.totalCharge (f n T) (g n T)) := by
  have hw := bound_verifyWork hf
  unfold BudgetVerify.totalCharge BudgetVerify.parseCharge
  polynomial

theorem bound_cert_cap {f : ℕ → ℕ → ℕ} (h : HasBound f) :
    HasBound (fun n T => BudgetVerify.cap (f n T)) := by
  unfold BudgetVerify.cap
  polynomial

end Grid.BudgetRun
