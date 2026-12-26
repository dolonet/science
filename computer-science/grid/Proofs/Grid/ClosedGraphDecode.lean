import Grid.ClosedCapacity

/-! Read back the four mixed-radix fields of one addressed configuration
using the actual closed divisions and the two disjoint field banks. -/
namespace Grid.Closed.Graph
open Register Code Macro

private instance (i : Slot) : Decidable (freshDivide i) := by
  unfold freshDivide
  infer_instance

def fieldBank (second : Bool) : Fields := if second then ⟨30,31,32,33⟩ else ⟨26,27,28,29⟩

private theorem field_fresh (second : Bool) : freshDivide (fieldBank second).state ∧
    freshDivide (fieldBank second).input ∧ freshDivide (fieldBank second).head ∧ freshDivide (fieldBank second).tape := by
  cases second <;> decide

theorem decode_changes (input : Tape) (w : ℕ) (v : Values 96) (hv : Fits v w) (hw : 0 < w)
    (second : Bool) (label : Slot) (hf : v 92 < 2) :
    let f := fieldBank second
    let index := v label-1
    let tail := index % v 9
    let lower := tail % v 8
    ∃ z : Values 96, Fits z w ∧ z 92 < 2 ∧
      z f.state = index / v 9 ∧ z f.input = tail / v 8 ∧ z f.head = lower / v 7 ∧ z f.tape = lower % v 7 ∧
      Changes (decode f label) input w v [] z := by
  let f := fieldBank second
  let a := Function.update v 24 (v label)
  let b := Function.update a 24 (a 24-1)
  have he := cp_changes input w v 24 label
  have ha := updates_fit hv 24 _ (hv label)
  have hr := dec_changes input w a ha 24
  have hb : Fits b w := updates_fit ha 24 _ ((Nat.sub_le ..).trans_lt (ha 24))
  have hf' : b 92 < 2 := by simpa [b,a] using hf
  obtain ⟨sF,iF,hF,tF⟩ := field_fresh second
  have p := div_changes input w b hb hw (q := f.state) (rt := 25) (a := 24) (b := 9)
    sF (by decide) (by decide) (by decide) (by cases second <;> decide) hf'
  obtain ⟨c,hc,hcS,hcR,hcF,hcK,hcE⟩ := p
  have h8 : c 8 = v 8 := (hcK 8 (by decide) (by cases second <;> decide) (by decide)).trans (by simp [b,a])
  have h7 : c 7 = v 7 := (hcK 7 (by decide) (by cases second <;> decide) (by decide)).trans (by simp [b,a])
  have hcS' : c f.state = (v label-1)/v 9 := by simpa [b,a] using hcS
  have hcR' : c 25 = (v label-1)%v 9 := by simpa [b,a] using hcR
  obtain ⟨d,hd,hdI,hdR,hdF,hdK,hdE⟩ := div_changes input w c hc hw (q := f.input) (rt := 24) (a := 25) (b := 8)
    iF (by decide) (by decide) (by decide) (by cases second <;> decide) hcF
  have hdS : d f.state = (v label-1)/v 9 :=
    (hdK f.state sF (by cases second <;> decide) (by cases second <;> decide)).trans hcS'
  have hd7 : d 7 = v 7 := (hdK 7 (by decide) (by cases second <;> decide) (by decide)).trans h7
  rw [hcR',h8] at hdR hdI
  obtain ⟨z,hz,hzH,hzT,hzF,hzK,hzE⟩ := div_changes input w d hd hw (q := f.head) (rt := f.tape) (a := 24) (b := 7)
    hF tF (by decide) (by decide) (by cases second <;> decide) hdF
  rw [hdR,hd7] at hzH hzT
  refine ⟨z,hz,hzF,?_,?_,hzH,hzT,he.seq (hr.seq (hcE.seq (hdE.seq hzE)))⟩
  · exact (hzK f.state sF (by cases second <;> decide) (by cases second <;> decide)).trans hdS
  · exact (hzK f.input iF (by cases second <;> decide) (by cases second <;> decide)).trans hdI

end Grid.Closed.Graph
