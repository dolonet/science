import Grid.RFiniteWitness

/-! A Horn round fills one Boolean vector by scanning bounded cell
indices. The iteration can perform any number of full rounds supplied
by a bounded scalar expression. -/
namespace Grid.Register.RFinite
open FiniteProgram Physical
open FiniteProgram.Realized
open Scan (Engine)

variable {α : Type} [Data α]

def roundContext (C : Context α) (n : Expr) (x : (α × Bits) × ℕ) : Store :=
  ({ C x.1.1 with vector := x.1.2 }).push (min x.2 (n.eval (C x.1.1)))

theorem roundContext_bound {C : Context α} {n : Expr} (H : ContextBound C) :
    ContextBound (roundContext C n) :=
  (((H.comp fst).replace snd).comp fst).push ((((scalar n C H).comp fst).comp fst).cap snd)

theorem oneRound_code (C : Context α) (H : ContextBound C) (n p : Expr) :
    Realized (fun z : α × Bits => round (C z.1) p (n.eval (C z.1)) z.2) := by
  apply (((scalar n C H).comp fst).range.map
    (test_code p (roundContext C n) (roundContext_bound H))).congr
  rintro ⟨x,v⟩
  let m := n.eval (C x)
  change (List.range m).map (fun i => p.test (roundContext C n ((x,v),i))) = _
  rw [← List.map_coe_finRange m,List.map_map,round,List.ofFn_eq_map]
  apply List.map_congr
  intro i _
  simp only [Function.comp_def,roundContext,min_eq_left i.isLt.le]

theorem emptyVector_code (C : Context α) (H : ContextBound C) (n : Expr) :
    Realized (fun x => List.replicate (n.eval (C x)) false) := by
  apply ((scalar n C H).range.map (const false)).congr
  intro x
  change ((List.range (n.eval (C x))).map (fun _ => false)) = _
  rw [List.map_const',List.length_range]

private theorem round_clock (s : Store) (p : Expr) (m : ℕ) (clock : List ℕ) (v : Bits) :
    clock.foldl (fun u _ => round s p m u) v = rounds s p m clock.length v := by
  induction clock generalizing v with
  | nil => rfl
  | cons a t ih => rw [List.foldl_cons,ih,List.length_cons,rounds]

theorem rounds_code (C : Context α) (H : ContextBound C) (n count p : Expr) :
    Realized (fun x => rounds (C x) p (n.eval (C x)) (count.eval (C x))
      (List.replicate (n.eval (C x)) false)) := by
  have ht : Realized (fun z : α × ℕ × Bits => round (C z.1) p (n.eval (C z.1)) z.2.2) :=
    (oneRound_code C H n p).comp (fst.pair snd.right)
  obtain ⟨K,d,hK⟩ := Bounded.valuePolynomial (scalar n C H)
  have hc : Increments (fun z : α × ℕ × Bits =>
      round (C z.1) p (n.eval (C z.1)) z.2.2) (2*K) d := by
    intro x j s
    rw [bits_width,bits_width]
    simp only [round,List.length_ofFn]
    have h := (hK x).trans
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (show width x+1 ≤ width x+width j+1 by omega) d))
    exact ((Nat.mul_le_mul_left 2 h).trans_eq (Nat.mul_assoc ..).symm).trans (Nat.le_add_left ..)
  apply ((scalar count C H).range.fold (emptyVector_code C H n) ht hc).congr
  intro x
  change (List.range (count.eval (C x))).foldl (fun u _ => round (C x) p (n.eval (C x)) u)
      (List.replicate (n.eval (C x)) false) = _
  rw [round_clock,List.length_range]

theorem vector_code {k : SignedHorn.Kind} (C : Context α) (H : ContextBound C) (n count update accept : Expr) :
    Realized (fun z : α × Bits =>
      (Procedure.vector (k:=k) n count update accept).eval (C z.1) z.2) :=
  ((test_code accept _ (H.replace (rounds_code C H n count update))).comp fst).pair snd

theorem image_code (C : Context α) (H : ContextBound C) (n p : Expr) :
    Realized (fun z : α × Bits => (Procedure.image n p).eval (C z.1) z.2) :=
  let length := (scalar_code n C H).comp fst
  (test_code p _ ((H.comp fst).replace (snd.take length))).pair (snd.drop length)

end Grid.Register.RFinite
