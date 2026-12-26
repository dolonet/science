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
  unless primes == 163 do throwError "expected 163 input primes, found {primes}"
  logInfo m!"Audited {checked} declarations, including {primes} input primes."

#check Wagstaff.three
#print axioms Wagstaff.three
#print axioms Wagstaff.bls
#print axioms Wagstaff.number_chua_three
#print axioms Wagstaff.minimal2617
#print axioms Wagstaff.minimal10501
#print axioms Wagstaff.minimal12391

-- Inspect each application separately, including private declarations.
-- A step present in one branch must not count towards any other branch.
open Lean in
set_option maxHeartbeats 48000000 in
run_cmd do
  let env := (← getEnv).checked.get
  let mainCases := #[``Wagstaff.parity_2617, ``Wagstaff.parity_10501, ``Wagstaff.parity_12391]
  let shortCases := #[``Wagstaff.short_10501, ``Wagstaff.short_12391]
  let steps := #[``Wagstaff.parity_of_checks, ``Wagstaff.parity_criterion,
                 ``Wagstaff.prime_of_odd_digit, ``Wagstaff.orderOf_two, ``pocklington_test]
  let old := #[``Wagstaff.three, ``Wagstaff.prime_2617, ``Wagstaff.prime_10501,
               ``Wagstaff.prime_12391, ``Wagstaff.bls, ``PrimeCert.pocklington3_certK]
  for root in (mainCases ++ shortCases).push ``Wagstaff.parity_three do
    let mut seen : NameSet := {}
    let mut stack := #[root]
    while let some name := stack.back? do
      stack := stack.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.find? name | throwError "{root}: missing dependency {name}"
      for dep in info.getUsedConstantsAsSet do
        if !seen.contains dep then stack := stack.push dep
    let required := if root == ``Wagstaff.parity_three then mainCases else steps
    for name in required do
      unless seen.contains name do throwError "{root}: missing step {name}"
    for name in old do
      if seen.contains name then throwError "{root}: unexpected discriminant dependency {name}"
    if shortCases.contains root then
      for name in mainCases.push ``Wagstaff.parity_three do
        if seen.contains name then throwError "{root}: unexpected earlier verdict {name}"
    logInfo m!"Checked dependencies of {root}."

#check Wagstaff.parity_criterion
#check Wagstaff.parity_2617
#check Wagstaff.parity_10501
#check Wagstaff.parity_12391
#check Wagstaff.parity_three
#check Wagstaff.short_10501
#check Wagstaff.short_12391
#check Wagstaff.shortRow10501
#check Wagstaff.shortRow12391
#check Wagstaff.parityMinimal2617
#check Wagstaff.parityMinimal10501
#check Wagstaff.parityMinimal12391
#print axioms Wagstaff.parity_criterion
#print axioms Wagstaff.parity_2617
#print axioms Wagstaff.parity_10501
#print axioms Wagstaff.parity_12391
#print axioms Wagstaff.parity_three
#print axioms Wagstaff.short_10501
#print axioms Wagstaff.short_12391
#print axioms Wagstaff.shortRow10501
#print axioms Wagstaff.shortRow12391
#print axioms Wagstaff.parityMinimal2617
#print axioms Wagstaff.parityMinimal10501
#print axioms Wagstaff.parityMinimal12391
#print axioms Wagstaff.paritySwap12391

#check Wagstaff.prime_of_odd_digit
#check Wagstaff.three_not_dvd
#print axioms Wagstaff.three_not_dvd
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
