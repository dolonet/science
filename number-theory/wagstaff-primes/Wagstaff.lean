module

public import Wagstaff.Certificates
public import Wagstaff.Short10501
public import Wagstaff.Short12391
public import Wagstaff.Example
public import Wagstaff.Digits
public import Wagstaff.Order
public import Wagstaff.ParityMinimal
public import Wagstaff.Chua
public import Wagstaff.Criterion
public import Wagstaff.Correction
public import Wagstaff.Selections
public import Wagstaff.Inputs.Extra
public import Wagstaff.W2617
public import Wagstaff.W10501
public import Wagstaff.W12391

namespace Wagstaff

/-- Separate verification using the discriminant certificates. -/
public theorem three :
    Nat.Prime ((2 ^ 2617 + 1) / 3) ∧
    Nat.Prime ((2 ^ 10501 + 1) / 3) ∧
    Nat.Prime ((2 ^ 12391 + 1) / 3) :=
  ⟨prime_2617, prime_10501, prime_12391⟩

end Wagstaff
