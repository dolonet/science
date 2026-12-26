import Grid.ClosedOrder

/-! A counted finite program visits precisely the consecutive numeric
indices in its range. Bounds and statements of the body are proof
parameters. Runtime control consists only of the counter and flag. -/
namespace Grid.Closed.Register
open Code Macro

structure RangeLoop (r : ℕ) where
  cur : Fin r
  limit : Fin r
  cmp : Comparison r
  curOther : cmp.Other cur
  limitOther : cmp.Other limit
  distinct : cur ≠ limit

namespace RangeLoop

def condition (L : RangeLoop r) := L.cmp.checkLT L.cur L.limit

def repeatFrom (L : RangeLoop r) (body : Code r) :=
  whilePred L.cmp.flag (body ≫ₛ bumpFixed L.cur ≫ₛ L.condition)

def program (L : RangeLoop r) (body : Code r) : Code r := L.condition ≫ₛ L.repeatFrom body

theorem program_eq (L : RangeLoop r) (body : Code r) : L.program body =
    whileBelow L.cur L.limit L.cmp.flag L.cmp.left L.cmp.right body := rfl

def Stable (L : RangeLoop r) (I : ℕ → Values r → Prop) : Prop := ∀ j v u,
  (∀ i, i ≠ L.cur → L.cmp.Other i → u i = v i) → I j v → I j u

def Body (L : RangeLoop r) (p : Code r) (input : Tape) (w : ℕ) (I : ℕ → Values r → Prop)
    (out : ℕ → List Bool) : Prop := ∀ v : Values r,
  Fits v w → I (v L.cur) v → v L.cur < v L.limit → v L.cmp.flag < 2 →
    ∃ u : Values r, Fits u w ∧ I (v L.cur+1) u ∧ u L.cur = v L.cur ∧ u L.limit = v L.limit ∧
      u L.cmp.flag < 2 ∧ Changes p input w v (out (v L.cur)) u

private theorem indexCons (a n : ℕ) : List.range' a (n+1) = a::List.range' (a+1) n := rfl

theorem repeat_changes (L : RangeLoop r) (p : Code r) (input : Tape) (w : ℕ) (hw : 0 < w)
    (I : ℕ → Values r → Prop) (hI : L.Stable I) (out : ℕ → List Bool) (hp : L.Body p input w I out)
    (v : Values r) (hv : Fits v w) (hIv : I (v L.cur) v) (hle : v L.cur ≤ v L.limit)
    (hflag : v L.cmp.flag = (decide (v L.cur < v L.limit)).toNat) :
    ∃ u : Values r, Fits u w ∧ I (v L.limit) u ∧ u L.cur = v L.limit ∧ u L.limit = v L.limit ∧ u L.cmp.flag = 0 ∧
      Changes (L.repeatFrom p) input w v ((List.range' (v L.cur) (v L.limit-v L.cur)).bind out) u := by
  generalize he : v L.limit-v L.cur = left
  induction left using Nat.strong_induction_on generalizing v with
  | h left ih =>
    by_cases h : v L.cur < v L.limit
    · have hflag' : v L.cmp.flag = true.toNat := by simpa [h] using hflag
      obtain ⟨a,ha,hA,haC,haL,haF,hStep⟩ := hp v hv hIv h (hflag'.symm ▸ flag_lt_two true)
      have hb₀ : a L.cur+1 < 2^w := by rw [haC]; exact (Nat.succ_le_of_lt h).trans_lt (hv L.limit)
      let b := Function.update a L.cur (a L.cur+1)
      have hb := updates_fit ha L.cur _ hb₀
      have hbC : b L.cur = v L.cur+1 := by simp [b,haC]
      have hbL : b L.limit = v L.limit := by simp [b,Ne.symm L.distinct,haL]
      have hbF : b L.cmp.flag < 2 := by simpa [b,Ne.symm (L.curOther 0)] using haF
      have hB : I (v L.cur+1) b := hI _ a b (by intro j hj _; simp [b,hj]) hA
      obtain ⟨c,⟨hc,hcF,hcK⟩,hCheck⟩ := L.cmp.checkLT_changes input w b hb hw hbF L.curOther L.limitOther
      have hcC := (hcK L.cur L.curOther).trans hbC
      have hC : I (c L.cur) c := hcC ▸ hI _ b c (fun j _ hj => hcK j hj) hB
      have hcL := (hcK L.limit L.limitOther).trans hbL
      have hcFlag : c L.cmp.flag = (decide (c L.cur < c L.limit)).toNat := by
        simpa [hcK L.cur L.curOther,hcK L.limit L.limitOther] using hcF
      have hn : c L.limit-c L.cur < left := by rw [hcL,hcC]; omega
      have hcle : c L.cur ≤ c L.limit := by rw [hcC,hcL]; omega
      obtain ⟨u,hu,hU,huC,huL,huF,hTail⟩ := ih (c L.limit-c L.cur) hn c hc hC hcle hcFlag rfl
      have hlen : left = (c L.limit-c L.cur)+1 := by rw [hcL,hcC]; omega
      have hStep' := hStep.seq ((inc_changes input w a ha L.cur hb₀).seq hCheck)
      rw [hlen,indexCons,List.cons_bind,← hcC]
      have hBranch := Eval.again (flag_bit input w v L.cmp.flag true hw hflag') hStep' hTail
      exact ⟨u,hu,hcL ▸ hU,huC.trans hcL,huL.trans hcL,huF,by simpa only [List.nil_append,List.append_nil] using hBranch⟩
    · have heq : v L.cur = v L.limit := by omega
      have hz : left = 0 := by omega
      have hflag' : v L.cmp.flag = false.toNat := by simpa [h] using hflag
      refine ⟨v,hv,heq ▸ hIv,heq,rfl,hflag',?_⟩
      rw [hz]
      exact Eval.stop (flag_bit input w v L.cmp.flag false hw hflag')

theorem program_changes (L : RangeLoop r) (p : Code r) (input : Tape) (w : ℕ) (hw : 0 < w)
    (I : ℕ → Values r → Prop) (hI : L.Stable I) (out : ℕ → List Bool) (hp : L.Body p input w I out)
    (v : Values r) (hv : Fits v w) (hIv : I (v L.cur) v) (hle : v L.cur ≤ v L.limit) (hf : v L.cmp.flag < 2) :
    ∃ u : Values r, Fits u w ∧ I (v L.limit) u ∧ u L.cur = v L.limit ∧ u L.limit = v L.limit ∧ u L.cmp.flag = 0 ∧
      Changes (L.program p) input w v ((List.range' (v L.cur) (v L.limit-v L.cur)).bind out) u := by
  obtain ⟨c,⟨hc,hF,hK⟩,hE⟩ := L.cmp.checkLT_changes input w v hv hw hf L.curOther L.limitOther
  have hC : I (c L.cur) c := (hK L.cur L.curOther) ▸ hI _ v c (fun j _ hj => hK j hj) hIv
  have hflag : c L.cmp.flag = (decide (c L.cur < c L.limit)).toNat := by
    simpa [hK L.cur L.curOther,hK L.limit L.limitOther] using hF
  have hle' : c L.cur ≤ c L.limit := by simpa [hK L.cur L.curOther,hK L.limit L.limitOther] using hle
  obtain ⟨u,hu,hU,huC,huL,huF,hTail⟩ := L.repeat_changes p input w hw I hI out hp c hc hC hle' hflag
  simp only [hK L.cur L.curOther,hK L.limit L.limitOther] at hTail huC huL hU
  exact ⟨u,hu,hU,huC,huL,huF,hE.seq hTail⟩

end RangeLoop
end Grid.Closed.Register
