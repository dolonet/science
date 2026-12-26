module

public import Wagstaff.Parity2617
public import Wagstaff.Parity10501
public import Wagstaff.Parity12391

namespace Wagstaff

/-- All three conclusions via the base-F parity argument in the paper. -/
public theorem parity_three :
    Nat.Prime ((2 ^ 2617 + 1) / 3) ∧
    Nat.Prime ((2 ^ 10501 + 1) / 3) ∧
    Nat.Prime ((2 ^ 12391 + 1) / 3) :=
  ⟨parity_2617, parity_10501, parity_12391⟩

/-- The three vectors use 58 distinct primes in total. -/
public theorem additional_primes :
    let qs := list2617 ++ list10501 ++ list12391
    qs.length = 58 ∧ qs.Nodup := by
  decide +kernel

end Wagstaff
