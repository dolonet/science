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
