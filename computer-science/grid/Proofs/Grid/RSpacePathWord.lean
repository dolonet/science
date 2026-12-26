import Grid.RSpacePacket
import Grid.ClosedAddFrom
import Grid.RSpaceChoice

/-! Append one guessed bit to the little-endian packet register. The
power register starts at one, and the length register starts at zero.
No tape grows during this operation. -/
namespace Grid.Register.RSpace
open Closed Closed.Code Closed.Register Closed.Macro CircuitTape

structure PacketSlots (r : ℕ) where
  site : Fin 6 ↪ Fin r

namespace PacketSlots
variable {r : ℕ} (p : PacketSlots r)

abbrev value : Fin r := p.site 0
abbrev power : Fin r := p.site 1
abbrev length : Fin r := p.site 2
abbrev scratch : Fin r := p.site 3
abbrev remaining : Fin r := p.site 4
abbrev budget : Fin r := p.site 5

theorem ne (j k : Fin 6) (h : j ≠ k) : p.site j ≠ p.site k := fun he => h (p.site.injective he)

def appendBit (b : Bool) : Code r :=
  (if b then addFrom p.value p.power p.scratch else .skip) ≫ₛ
  copyLimited p.power p.scratch ≫ₛ addUsing p.power p.scratch ≫ₛ bumpFixed p.length ≫ₛ
  decrement p.remaining ≫ₛ decrement p.budget

def appendState (p : PacketSlots r) (v : Values r) (b : Bool) : Values r :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update v p.value (v p.value + v p.power*b.toNat)) p.power (2*v p.power))
    p.scratch 0) p.length (v p.length+1)) p.remaining (v p.remaining-1)) p.budget (v p.budget-1)

private theorem Update_ne {v : Values r} {i j : Fin r} (h : j ≠ i) (x : ℕ) :
    Function.update v i x j = v j := Function.update_noteq h x v

theorem appendBit_changes (input : Tape) (w : ℕ) (v : Values r) (b : Bool) (hv : Fits v w)
    (hval : v p.value + v p.power*b.toNat < 2^w) (hpow : 2*v p.power < 2^w)
    (hlen : v p.length+1 < 2^w) :
    Changes (p.appendBit b) input w v [] (p.appendState v b) := by
  have nvpow := p.ne 1 0 (by decide)
  have nvsc := p.ne 3 0 (by decide)
  have npsc := p.ne 1 3 (by decide)
  have nlp := p.ne 2 1 (by decide)
  have nlv := p.ne 2 0 (by decide)
  have nls := p.ne 2 3 (by decide)
  have nrv := p.ne 4 0 (by decide)
  have nrp := p.ne 4 1 (by decide)
  have nrs := p.ne 4 3 (by decide)
  have nrl := p.ne 4 2 (by decide)
  have nbv := p.ne 5 0 (by decide)
  have nbp := p.ne 5 1 (by decide)
  have nbs := p.ne 5 3 (by decide)
  have nbl := p.ne 5 2 (by decide)
  have nbr := p.ne 5 4 (by decide)
  let a := if b then Function.update (Function.update v p.value (v p.value+v p.power)) p.scratch 0 else v
  have ha : Changes (if b then addFrom p.value p.power p.scratch else .skip) input w v [] a := by
    cases b with
    | false => exact .skip _
    | true => exact addFrom_changes input w v hv nvsc.symm npsc (by simpa using hval)
  have ha' : Fits a w := by
    cases b with
    | false => exact hv
    | true => exact updates_fit (updates_fit hv _ _ (by simpa using hval)) _ _ (Nat.two_pow_pos w)
  have hap : a p.power = v p.power := by cases b <;> simp [a,Update_ne,npsc,nvpow]
  let c := Function.update a p.scratch (v p.power)
  have hc : Changes (copyLimited p.power p.scratch) input w a [] c := by
    simpa only [c,hap] using copy_changes input w a npsc
  have hcp : c p.power = v p.power := (Update_ne npsc _).trans hap
  have hcs : c p.scratch = v p.power := Function.update_same ..
  have hc' : Fits c w := updates_fit ha' _ _ (hv p.power)
  let d := Function.update (Function.update c p.power (2*v p.power)) p.scratch 0
  have hd : Changes (addUsing p.power p.scratch) input w c [] d := by
    have H := addUsing_changes input w c hc' npsc (by rw [hcp,hcs,← two_mul]; exact hpow)
    simpa only [d,hcp,hcs,← two_mul] using H
  have hd' : Fits d w := updates_fit (updates_fit hc' _ _ hpow) _ _ (Nat.two_pow_pos w)
  have hal : a p.length = v p.length := by cases b <;> simp [a,Update_ne,nlv,nls]
  have hdl : d p.length = v p.length := by simp [d,c,Update_ne,nls,nlp,hal]
  let e := Function.update d p.length (v p.length+1)
  have he : Changes (bumpFixed p.length) input w d [] e := by
    simpa only [e,hdl] using inc_changes input w d hd' p.length (by rwa [hdl])
  have he' : Fits e w := updates_fit hd' _ _ hlen
  have har : a p.remaining = v p.remaining := by cases b <;> simp [a,Update_ne,nrv,nrs]
  have her : e p.remaining = v p.remaining := by simp [e,d,c,Update_ne,nrv,nrp,nrs,nrl,har]
  let f := Function.update e p.remaining (v p.remaining-1)
  have hf : Changes (decrement p.remaining) input w e [] f := by
    simpa only [f,her] using dec_changes input w e he' p.remaining
  have hf' : Fits f w := updates_fit he' _ _ ((Nat.sub_le ..).trans_lt (hv p.remaining))
  have hab : a p.budget = v p.budget := by cases b <;> simp [a,Update_ne,nbv,nbs]
  have hfb : f p.budget = v p.budget := by simp [f,e,d,c,Update_ne,nbv,nbp,nbs,nbl,nbr,hab]
  have H := ha.seq (hc.seq (hd.seq (he.seq (hf.seq (dec_changes input w f hf' p.budget)))))
  rw [hfb] at H
  have swap (u : Values r) (x : ℕ) :
      Function.update (Function.update (Function.update u p.scratch x) p.power (2*v p.power)) p.scratch 0 =
        Function.update (Function.update u p.power (2*v p.power)) p.scratch 0 := by
    funext j
    by_cases hj : j = p.scratch
    · subst j; simp only [Function.update_same]
    · by_cases hk : j = p.power
      · subst j; simp only [Function.update_noteq npsc,Function.update_same]
      · simp only [Function.update_noteq hj,Function.update_noteq hk]
  have eq : Function.update f p.budget (v p.budget-1) = p.appendState v b := by
    dsimp only [f,e,d,c,appendState]
    rw [swap]
    cases b
    · simp [a,Function.update_eq_self]
    · simp [a,swap]

  rwa [eq] at H

end PacketSlots

theorem little_append_bit (xs : Bits) (b : Bool) :
    littleValue (xs++[b]) = littleValue xs + 2^xs.length*b.toNat := by
  induction xs with
  | nil => simp [littleValue]
  | cons a xs ih =>
    change a.toNat+2*littleValue (xs++[b]) = a.toNat+2*littleValue xs + 2^(xs.length+1)*b.toNat
    rw [ih,pow_succ]
    ring

theorem packet_fits_word (n : ℕ) (s : Bits) :
    littleValue (s.take n) < 2^n :=
  (littleValue_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp))

end Grid.Register.RSpace
