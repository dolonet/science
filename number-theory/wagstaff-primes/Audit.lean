import Wagstaff
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked : Nat := 0
  let mut primes : Nat := 0
  for (name, info) in env.constants do
    if !(`Wagstaff).isPrefixOf name then continue
    unless info.isTheorem do continue
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "{name} uses unexpected axiom {ax}"
    checked := checked + 1
    if name.toString.startsWith "Wagstaff.q_" then primes := primes + 1
  unless primes == 160 do throwError "expected 160 input primes, found {primes}"
  logInfo m!"Audited {checked} declarations, including {primes} input primes."

#check Wagstaff.three
#print axioms Wagstaff.three
#print axioms Wagstaff.bls
#print axioms Wagstaff.number_chua_three
#print axioms Wagstaff.minimal2617
#print axioms Wagstaff.minimal10501
#print axioms Wagstaff.minimal12391

-- Inspect transitive kernel dependencies, including private declarations.
-- A future shortcut via a previous primality statement must fail this audit.
open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env := (← getEnv).checked.get
  let mut seen : NameSet := {}
  let mut stack := #[``Wagstaff.parity_three]
  while let some name := stack.back? do
    stack := stack.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "missing dependency {name}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then stack := stack.push dep
  for name in #[``Wagstaff.parity_2617, ``Wagstaff.parity_10501, ``Wagstaff.parity_12391,
                ``Wagstaff.parity_of_checks, ``Wagstaff.parity_criterion,
                ``Wagstaff.prime_of_odd_digit, ``Wagstaff.orderOf_two, ``pocklington_test] do
    unless seen.contains name do throwError "missing step {name}"
  for name in #[``Wagstaff.three, ``Wagstaff.prime_2617, ``Wagstaff.prime_10501,
                ``Wagstaff.prime_12391, ``Wagstaff.bls, ``PrimeCert.pocklington3_certK] do
    if seen.contains name then throwError "unexpected discriminant dependency {name}"
  logInfo "All three parity applications use the order and digit lemmas. No earlier verdict used."

#check Wagstaff.parity_criterion
#check Wagstaff.parity_2617
#check Wagstaff.parity_10501
#check Wagstaff.parity_12391
#check Wagstaff.parity_three
#check Wagstaff.parityMinimal2617
#check Wagstaff.parityMinimal10501
#check Wagstaff.parityMinimal12391
#print axioms Wagstaff.parity_criterion
#print axioms Wagstaff.parity_2617
#print axioms Wagstaff.parity_10501
#print axioms Wagstaff.parity_12391
#print axioms Wagstaff.parity_three
#print axioms Wagstaff.parityMinimal2617
#print axioms Wagstaff.parityMinimal10501
#print axioms Wagstaff.parityMinimal12391
#print axioms Wagstaff.paritySwap12391

#check Wagstaff.prime_of_odd_digit
#check Wagstaff.orderOf_two
#check Wagstaff.two_mul_dvd_sub_one
#check Wagstaff.base_two_gcd
#check Wagstaff.example17
#check Wagstaff.parity_17
#check Wagstaff.row2617
#check Wagstaff.row10501
#check Wagstaff.row12391
#check Wagstaff.additional_primes
#check Wagstaff.without_p_10501
#check Wagstaff.paritySwap12391
#print axioms Wagstaff.chua_ninety_nine
