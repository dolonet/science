import Grid.RegisterVisit

/-! Duplicate and polarity tests on variable-length reference lists. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {r : ∀ i, Fin (x i).t} {s : Side}

def len (x : Document l) (r : Fin x.t) (s : Side) := x.data.len (some r) s
def get (x : Document l) (r : Fin x.t) (s : Side) := numberAt x.bits (some r.val) s

theorem contains_code (F : Fields l) (h : Linked C x) (hr : Have C (fun i => (r i).val))
    {v k n : ι → ℕ} (hv : Have C v) (hk : Have C k) (hn : Have C n)
    (hu : ∀ i, k i + n i ≤ len (x i) (r i) s) :
    Test C (fun i => Wire.contains (get (x i) (r i) s) (v i) (k i) (n i)) := by
  let a i j := Wire.contains (get (x i) (r i) s) (v i) (k i + n i - j) j
  have hh : Test C (fun i => a i (n i)) := by
    refine boolLoop hn a (Test.const false) ?_
    intro D hd lift hj ha
    have hl : Linked D (fun z => x z.1) := fun z => (hd z).trans (h z.1)
    have hm := ((lift _ hk).add (lift _ hn)).sub (hj.add (Have.const 1))
    have hg := F.number hl (fun z => r z.1) (lift _ hr) s _ hm (by
      intro z; have := hu z.1; have := z.2.isLt; unfold len at *; dsimp only; omega)
    refine (((lift _ hv).eq hg).or ha).congr ?_
    intro z; dsimp only [a,get]
    rw [Wire.contains]
    have := z.2.isLt
    rw [show k z.1 + n z.1 - (z.2.val+1) + 1 = k z.1 + n z.1 - z.2.val by omega]
  exact hh.congr (by intro i; simp [a])

theorem row_code (F : Fields l) (h : Linked C x) (hr : Have C (fun i => (r i).val)) :
    Test C (fun i => rowOK (x i).data (r i)) := by
  let n i := len (x i) (r i) .pos
  let t i := len (x i) (r i) .neg
  let a i j := Wire.conflict (get (x i) (r i) .pos) (get (x i) (r i) .neg) (t i) (n i-j) j
  have hn : Have C n := F.length h r hr .pos
  have ht : Have C t := F.length h r hr .neg
  have hh : Test C (fun i => a i (n i)) := by
    refine boolLoop hn a (Test.const true) ?_
    intro D hd lift hj ha
    have hl : Linked D (fun z => x z.1) := fun z => (hd z).trans (h z.1)
    have hm : Have D (top n) := (lift _ hn).sub (hj.add (Have.const 1))
    have hg := F.number hl (fun z => r z.1) (lift _ hr) .pos _ hm (top_lt n)
    have hc := contains_code (s:=.neg) F hl (r:=fun z => r z.1) (lift _ hr) hg
      (Have.const 0) (lift _ ht) (by intro i; rw [zero_add])
    apply (hc.not.and ha).congr
    intro z; dsimp only [a,get,top]
    rw [Wire.conflict]
    have := z.2.isLt
    rw [show n z.1 - (z.2.val+1) + 1 = n z.1 - z.2.val by omega]
  apply hh.congr
  intro i
  simp only [a,Nat.sub_self,rowOK,Dispatch.validRows_spec,Bool.true_and]
  rfl

end Grid.Register
