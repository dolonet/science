import ProgramSlot

namespace Andreev.Bit

def swapLeafWidth (j : Fin (portWidth 0)) : ℕ :=
  if j.val = 0 then 0 else if j.val = 1 then 1 else 2

def swapLeafDigit {j : Fin (portWidth 0)} (digits : Fin (swapLeafWidth j) → Bool)
    (b : Bool) : Bool :=
  if h : b.toNat < swapLeafWidth j then digits ⟨b.toNat, h⟩ else false

/-- At child height `h`, each switching control is indexed by the parent
path and pair. Each mask also has a child color. -/
structure SwapNetwork where
  lambda : ∀ h : ℕ, ℕ → Fin (portWidth h) → Bool
  rho : ∀ h : ℕ, ℕ → Fin (portWidth h) → Bool
  tau : ∀ h : ℕ, ℕ → Fin (portWidth h) → Bool
  leaf : ℕ → (j : Fin (portWidth 0)) → Fin (swapLeafWidth j) → Bool
  up : ∀ h : ℕ, ℕ → Bool → Fin (portWidth h) → Bool
  down : ∀ h : ℕ, ℕ → Bool → Fin (portWidth h) → Bool

def swapSendCode (b : Bool) : Fin 4 := if b then 2 else 1

def swapReturnCode (b : Bool) : Fin 4 := if b then 3 else 2

def SwapNetwork.internalCode (P : SwapNetwork) (h v : ℕ)
    (j : Fin (portWidth (h+1))) : Fin 4 :=
  let a := halfIndex (portWidth_succ h) j
  if j.val % 2 = 1 then
    if P.tau h v a then 1 else swapReturnCode (!P.rho h v a)
  else swapReturnCode (P.rho h v a)

/-- Interpret the compact controls in the older selector network. The masks
belong to the readings in the parent and pass through unchanged. -/
def SwapNetwork.toPort (P : SwapNetwork) : PortNetwork where
  ret
    | 0, v, j => readCode (swapLeafDigit (P.leaf v j) false) (swapLeafDigit (P.leaf v j) true)
    | h+1, v, j => P.internalCode h v j
  send h v b a := swapSendCode (xor b (P.lambda h v a))
  up := P.up
  down := P.down

def swapSource {n m : ℕ} (h : n = 2*m) (a : Fin m) (b : Bool) : Fin n :=
  if b then halfRight h a else halfLeft h a

theorem SwapNetwork.send_equation (P : SwapNetwork) (h v : ℕ)
    (S : Fin (portWidth (h+1)) → Bool) (b : Bool) (a : Fin (portWidth h)) :
    xor (P.toPort.toChild h v S b a) (P.down h v b a) =
      S (swapSource (portWidth_succ h) a (xor b (P.lambda h v a))) := by
  cases b <;> cases hs : P.lambda h v a <;> cases hm : P.down h v _ a <;>
    simp [PortNetwork.toChild, toPort, sendBit, swapSource, swapSendCode, hs, hm,
      show (2 : Fin 4) ≠ 1 by decide]

theorem SwapNetwork.return_left (P : SwapNetwork) (h v : ℕ)
    (S : Fin (portWidth (h+1)) → Bool) (R : Bool → Fin (portWidth h) → Bool)
    (a : Fin (portWidth h)) :
    returnBit (portWidth_succ h) S
      (fun c i => xor (R c i) (P.up h v c i)) (halfLeft (portWidth_succ h) a)
      (P.toPort.ret (h+1) v (halfLeft (portWidth_succ h) a)) =
    xor (R (P.rho h v a) a) (P.up h v (P.rho h v a) a) := by
  have pair : halfIndex (portWidth_succ h) (halfLeft (portWidth_succ h) a) = a :=
    Fin.ext (by change (2*a.val)/2 = a.val; omega)
  have parity : (halfLeft (portWidth_succ h) a).val % 2 ≠ 1 := by
    change (2*a.val) % 2 ≠ 1
    omega
  cases hr : P.rho h v a <;>
    simp [PortNetwork.route, toPort, internalCode, returnBit, pair, parity, swapReturnCode, hr,
      show (3 : Fin 4) ≠ 2 by decide]

theorem SwapNetwork.return_right (P : SwapNetwork) (h v : ℕ)
    (S : Fin (portWidth (h+1)) → Bool) (R : Bool → Fin (portWidth h) → Bool)
    (a : Fin (portWidth h)) :
    returnBit (portWidth_succ h) S
      (fun c i => xor (R c i) (P.up h v c i)) (halfRight (portWidth_succ h) a)
      (P.toPort.ret (h+1) v (halfRight (portWidth_succ h) a)) =
    if P.tau h v a then S (halfLeft (portWidth_succ h) a)
    else xor (R (!P.rho h v a) a) (P.up h v (!P.rho h v a) a) := by
  have pair : halfIndex (portWidth_succ h) (halfRight (portWidth_succ h) a) = a :=
    Fin.ext (by change (2*a.val+1)/2 = a.val; omega)
  have parity : (halfRight (portWidth_succ h) a).val % 2 = 1 := by
    change (2*a.val+1) % 2 = 1
    omega
  cases ht : P.tau h v a <;> cases hr : P.rho h v a <;>
    simp [toPort, internalCode, returnBit, pair, parity, swapReturnCode, ht, hr,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide]

#print axioms SwapNetwork.toPort
#print axioms SwapNetwork.send_equation
#print axioms SwapNetwork.return_left
#print axioms SwapNetwork.return_right

end Andreev.Bit
