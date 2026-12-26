import Grid.StaticChargeLeaf

/-! One step, including the path of field accesses that recovers
the instruction from the root, and the work of its actual leaf. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

variable (bits : List Bool) (o : Caller m t)

def meterStep (p : Focus m t) : Machine B → Meter (Machine B)
  | (.ret r x,s) => ⟨(Dispatch.resume x r,s),1⟩
  | (.enter r,s) =>
    let z := locateRead A p r
    match z.value with
    | none => ⟨(.ret [] false,s),1+z.reads⟩
    | some q =>
      let y := perform A bits o q.env r s q.script
      ⟨y.value,1+z.reads+y.reads⟩

theorem meterStep_eq (p : Focus m t) (s : Machine B) :
    (meterStep A bits o p s).value = Run.step A (get bits) (base A) (action o) p s := by
  rcases s with ⟨r|⟨_,_⟩,s⟩
  · simp only [meterStep,Run.step,locateRead_value]
    cases locate A p r with
    | none => rfl
    | some z => exact perform_eq ..
  · rfl

def leafLimit (M k C : ℕ) := queryCap M M + Fetch.queryMoves M k + 2*M + C
def stepLimit (M k C : ℕ) := 1 + k*queryCap M M + leafLimit M k C

theorem cap_mono {M : ℕ} (h : B ≤ M) : queryCap B M ≤ queryCap M M := by
  unfold queryCap Fetch.accesses
  gcongr

def CallsFit (o : Caller m t) (f : Price) (k C : ℕ) :=
  ∀ {a b : ℕ} (u : Sub a b m t) (r : State a b) (l : Family) (s : List Bool),
    f r l ≤ k → (o u r l s).reads ≤ C

theorem leaf_bound (ht : TrueInput A) (u : Env a b m t) (r : Stack B) (s : List Bool)
    (p : Script a b) (f : Price) {k C : ℕ} (hw : width f p ≤ k)
    (ho : CallsFit o f k C) : (perform A bits o u r s p).reads ≤ leafLimit A.bits.length k C := by
  have he := (enterRead_bound A ht.2.1 (get bits) (base A) (action o) u r s p).trans
    (cap_mono ht.1)
  have he' : (enterRead A (get bits) (base A) (action o) u r s p).reads ≤
      leafLimit A.bits.length k C := he.trans (by unfold leafLimit; omega)
  cases p <;> try exact he'
  · rename_i x y
    have hc : (u.asSub.arg x).length + (u.asSub.arg y).length ≤ k :=
      (argument_lengths u x y).trans_le hw
    exact (ht.2.2 _ _ k hc).trans (by unfold leafLimit; omega)
  · rename_i l w
    exact (ho u.asSub w l s hw).trans (Nat.le_add_left _ _)
  · rename_i i
    have hh := A.cells.trans ht.1
    exact (seek bits (u.asSub.x i)).trans (by unfold leafLimit; omega)

end Grid.Physical.Static.Charge
