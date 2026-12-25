module
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace Wagstaff

/-- At odd indices the numerator is a multiple of three. -/
def number (p : ℕ) : ℕ := (2 ^ p + 1) / 3

end Wagstaff
