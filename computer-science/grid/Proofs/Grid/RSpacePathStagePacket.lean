import Grid.LPathBasic
import Grid.RSpacePathPacketFrame

/-! Read one packet using five private words and the common witness
budget. Registers before the packet frame are preserved, apart from
charging exactly the consumed bits to the shared budget. -/
namespace Grid.LPath
open Closed Closed.Code Closed.Register Closed.Macro LBank
open Grid.Register.RSpace
variable {r b : ℕ}

def packetAddress (b : ℕ) (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => b+6
  | 1 => b+9
  | 2 => b+7
  | 3 => b+10
  | 4 => b+8
  | _ => 1

def packetSites (hb : 1 < b) (hr : b+11 ≤ r) : PacketSlots (r+10) where
  site := ⟨fun i => reg (packetAddress b i),by
    intro i j h
    by_contra hn
    have hi : packetAddress b i < r := by fin_cases i <;> simp [packetAddress] <;> omega
    have hj : packetAddress b j < r := by fin_cases j <;> simp [packetAddress] <;> omega
    have he : packetAddress b i ≠ packetAddress b j := by
      fin_cases i <;> fin_cases j <;> simp_all [packetAddress]
    exact reg_ne hi hj he h⟩

@[simp] theorem packet_value (hb : 1 < b) (hr : b+11 ≤ r) : (packetSites hb hr).value = reg (b+6) := rfl
@[simp] theorem packet_length (hb : 1 < b) (hr : b+11 ≤ r) : (packetSites hb hr).length = reg (b+7) := rfl
@[simp] theorem packet_remaining (hb : 1 < b) (hr : b+11 ≤ r) : (packetSites hb hr).remaining = reg (b+8) := rfl
@[simp] theorem packet_power (hb : 1 < b) (hr : b+11 ≤ r) : (packetSites hb hr).power = reg (b+9) := rfl
@[simp] theorem packet_budget (hb : 1 < b) (hr : b+11 ≤ r) : (packetSites hb hr).budget = budget r := rfl

theorem packet_other (hb : 1 < b) (hr : b+11 ≤ r) {j : ℕ} (hj : j < b+6) (hne : j ≠ 1) :
    ∀ k : Fin 6, reg (r:=r) j ≠ (packetSites hb hr).site k := by
  intro k
  change reg (r:=r) j ≠ reg (packetAddress b k)
  apply reg_ne (by omega)
  · fin_cases k <;> simp [packetAddress] <;> omega
  · fin_cases k <;> simp [packetAddress] <;> omega

def loadPacket (b : ℕ) : LBank.Script r :=
  erase (reg (b+6)) ≫ₛ erase (reg (b+7)) ≫ₛ install (reg (b+9)) 1 ≫ₛ copyLimited (reg (b+3)) (reg (b+8))

def pullPacket (hb : 1 < b) (hr : b+11 ≤ r) : Prog r :=
  .seq (.deterministic (loadPacket b)) (packetSites hb hr).readPacket

theorem loadPacket_changes (src : Tape) (w : ℕ) (v : File r) (hr : b+11 ≤ r)
    (hv : Fits v w) (h1 : 1 < 2^w) :
    ∃ t : File r, Fits t w ∧ Same (b+6) v t ∧ t (reg (b+6)) = 0 ∧ t (reg (b+7)) = 0 ∧
      t (reg (b+9)) = 1 ∧ t (reg (b+8)) = v (reg (b+3)) ∧
        Changes (loadPacket b) src w v [] t := by
  let v₀ := Function.update v (reg (b+6)) 0
  let v₁ := Function.update v₀ (reg (b+7)) 0
  let v₂ := Function.update v₁ (reg (b+9)) 1
  let v₃ := Function.update v₂ (reg (b+8)) (v (reg (b+3)))
  have h₀ : Fits v₀ w := updates_fit hv _ _ (Nat.two_pow_pos w)
  have h₁ : Fits v₁ w := updates_fit h₀ _ _ (Nat.two_pow_pos w)
  have h₂ : Fits v₂ w := updates_fit h₁ _ _ h1
  have h₃ : Fits v₃ w := updates_fit h₂ _ _ (hv (reg (b+3)))
  have s₀ : Same (b+6) v v₀ := Same.write _ (by omega) le_rfl _
  have s₁ : Same (b+6) v v₁ := s₀.trans (Same.write _ (by omega) (by omega) _)
  have s₂ : Same (b+6) v v₂ := s₁.trans (Same.write _ (by omega) (by omega) _)
  have s₃ : Same (b+6) v v₃ := s₂.trans (Same.write _ (by omega) (by omega) _)
  have hw := copy_changes src w v₂ (reg_ne (show b+3 < r by omega) (show b+8 < r by omega) (by omega))
  rw [s₂ (b+3) (by omega)] at hw
  refine ⟨v₃,h₃,s₃,?_,?_,?_,Function.update_same ..,?_⟩
  · simp [v₃,v₂,v₁,v₀,reg_ne (show b+6<r by omega) (show b+8<r by omega) (by omega),
      reg_ne (show b+6<r by omega) (show b+9<r by omega) (by omega),reg_ne (show b+6<r by omega) (show b+7<r by omega) (by omega)]
  · simp [v₃,v₂,v₁,reg_ne (show b+7<r by omega) (show b+8<r by omega) (by omega),
      reg_ne (show b+7<r by omega) (show b+9<r by omega) (by omega)]
  · simp [v₃,v₂,reg_ne (show b+9<r by omega) (show b+8<r by omega) (by omega)]
  · exact (erase_changes src w v _).seq ((erase_changes src w v₀ _).seq
      ((install_changes src w v₁ _ _ h1).seq hw))

theorem pullPacket_exact (hb : 1 < b) (hr : b+11 ≤ r) (src : Tape) (w : ℕ) (v : File r)
    (x tail : List Bool) (hv : Fits v w) (h1 : 1 < 2^w)
    (hwidth : v (reg (b+3)) < 2^w) (hpow : 2^(v (reg (b+3))) < 2^w)
    (hx : x.length ≤ v (budget r)) (htail : tail = [] ∨ x.length = v (budget r)) :
    let n := v (reg (b+3))
    ∃ u : File r, Fits u w ∧ Effects (b+6) v u x (x.drop n) ∧
      u (reg (b+6)) = CircuitTape.littleValue (x.take n) ∧ u (reg (b+7)) = (x.take n).length ∧
      Choice.Eval (pullPacket hb hr) (bank src w v) (x++tail) (bank src w u) (x.drop n++tail) := by
  let n := v (reg (b+3))
  let p := packetSites hb hr
  obtain ⟨t,ht,hs,hv',hl',hp',hr',H⟩ := loadPacket_changes src w v hr hv h1
  have hbudget : t p.budget = v (budget r) := hs 1 (by omega)
  obtain ⟨u,hu,⟨_,hval,_,hlen,hb',ho⟩,E⟩ := p.readPacket_frame src w n x tail t ht
    hr' (by rwa [hbudget]) (by rwa [hbudget]) (by simpa only [p,packet_value,packet_power,hv',hp'] using (by decide : 0<1))
    (by simpa only [p,packet_power,hp',one_mul] using hpow)
    (by simpa only [p,packet_length,hl',zero_add] using hwidth)
  have hkeep : Keeps (b+6) v u := by
    intro j hj hne
    exact (ho _ (packet_other hb hr hj hne)).trans (hs j hj)
  have he : Effects (b+6) v u x (x.drop n) := by
    refine ⟨hkeep,?_⟩
    change u p.budget = v (budget r) - (x.length - (x.drop n).length)
    rw [hb',hbudget,List.length_drop,List.length_take]
    have he : min n x.length = x.length-(x.length-n) := by omega
    rw [he]
  refine ⟨u,hu,he,?_,?_,.seq (.det H) E⟩
  · simpa only [p,packet_value,packet_power,hv',hp',one_mul,zero_add] using hval
  · simpa only [p,packet_length,hl',zero_add] using hlen

end Grid.LPath
