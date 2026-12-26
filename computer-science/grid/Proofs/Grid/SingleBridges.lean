import Grid.SingleCompiler
import Grid.RClassCaps

/-! The class definitions for membership now coincide with those used
for the source of each hardness proof. Long guesses are rejected by
the machine itself, independently of the external clock. -/
namespace Grid.SingleTape
open Languages FiniteProgram

theorem decision : RClass.DecisionBridge := by
  intro f hf
  obtain ⟨k,P,C,e,H⟩ := compiler (fun _ : Unit => none) hf ()
  obtain ⟨U,v,hclock⟩ := polynomial 0 0 C e
  let M := det P
  refine ⟨_,_,_,⟨⟨M.listed.toMachine,M.deterministic,M.stutters () (fun a => paused P _ _ a),
    System.symbol glyph,U,v,fun x => ?_⟩⟩⟩
  obtain ⟨n,hn,hyes,hno⟩ := H x []
  constructor
  · intro h
    refine ⟨cost x [] n,hclock x [] n (Nat.zero_le _) hn,?_⟩
    rw [M.input_eq]
    have hr := (det_start P x).run () (hyes h)
    simpa only [cost,List.length_nil,zero_add,add_assoc] using hr
  · rintro ⟨t,_,ht⟩
    rw [M.input_eq] at ht
    obtain ⟨j,_,hj⟩ := (det_start P x).invert ht
    exact hno j hj

theorem witness : RClass.WitnessBridge := by
  intro f K d hf
  let cap (m : ℕ) := K*(m+1)^d
  have hc : Realized (fun x : Bits => cap x.length) :=
    ((Bounded.const K).mul (((Bounded.len Realized.ident).add (Bounded.const 1)).pow d)).val
  obtain ⟨k,P,C,e,H⟩ := compiler (@id (Option Bool)) (RClass.guarded_code hc hf) none
  obtain ⟨U,v,hclock⟩ := polynomial K d C e
  let M := nondet P
  refine ⟨_,_,⟨⟨M.listed,System.symbol glyph false,System.symbol glyph true,U,v,fun x => ?_⟩⟩⟩
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨n,hn,hyes,_⟩ := H x w
    refine ⟨cost x w n,hclock x w n hw hn,?_⟩
    rw [System.symbols_eq,M.input_eq]
    exact nd_start P x w (n+1) (hyes ((RClass.guarded_spec cap f x w).mpr ⟨hw,h⟩))
  · rintro ⟨t,_,ht⟩
    rw [System.symbols_eq,M.input_eq] at ht
    obtain ⟨j,_,hj⟩ := (prefix_run P id x).invert ht
    obtain ⟨w,r,hr⟩ := finish_guess P x [] j hj
    obtain ⟨_,_,_,hno⟩ := H x w
    exact ⟨w,(RClass.guarded_spec cap f x w).mp (hno r hr)⟩

end Grid.SingleTape
