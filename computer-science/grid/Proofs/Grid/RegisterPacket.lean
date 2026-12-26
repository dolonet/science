import Grid.RegisterEdge
import Grid.RGuardNumeral

/-! A path guess occupies one short record. A truncated record is
interpreted in exactly the same way as the original stream reader. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

open ScanDigits (decode)
variable {m : ι → ℕ}

def address (s : Bits) (m : ℕ) := decode ((s.drop 2).take (callDigits m))
def proper (s : Bits) (m : ℕ) :=
  bit s 0 && decide (2 ≤ s.length) && decide (address s m < 2*m)

theorem proper_lt {m : ℕ} {s : Bits} (h : proper s m = true) : address s m < 2*m := by
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2

theorem parse_packet (m : ℕ) (s : Bits) :
    parseCallChoice m s =
      if h : proper s m then
        some (bit s 1,⟨address s m,proper_lt h⟩)
      else none := by
  rcases s with _|⟨(_|_),_|⟨b,t⟩⟩
  all_goals try rfl
  by_cases hx : decode (t.take (callDigits m)) < 2*m
  · simp [proper,parseCallChoice,bit,address,hx]
  · simp [proper,parseCallChoice,bit,address,hx]

theorem short_packet (m : ℕ) (s : Bits) :
    parseCallChoice m (s.take (callSpan m)) = parseCallChoice m s := by
  rcases s with _|⟨(_|_),_|⟨b,t⟩⟩
  all_goals try rfl
  simp [callSpan,parseCallChoice,List.take_take]

theorem packet_code (hm : Have C m) (hw : Have C (fun i => (C i).vector.length)) :
    Have C (fun i => address (C i).vector (m i)) := by
  let width i := callDigits (m i)
  let cap i := 2*(2*m i+2)
  let n i := min (width i) ((C i).vector.length-2)
  let v (i : ι) := iterate
    (fun j a => min (cap i) (ScanDigits.shiftBit a (bit (C i).vector (2+j)))) 0
  have ht := ((Have.const 2).mul hm).add (Have.const 2)
  have hb : Have C cap := (Have.const 2).mul ht
  have hn : Have C n := ht.digits.min (hw.sub (Have.const 2))
  have ha := current C n v
  have hd := ((Have.const 2).add (counter C n v)).peek.nat
  have hh : Have C (fun i => v i (n i)) :=
    hn.loop hb v (Have.const 0) (((hb.inFrame n v).min ((ha.add ha).add hd)).congr (by
      intro i; simp [frame,Store.push,v,iterate,ScanDigits.shiftBit,two_mul]))
      (fun i j _ => min_le_left ..)
  apply hh.congr
  intro i
  have he : 2^(width i) ≤ cap i := by
    have H := RGuard.wordCap_fits (List.replicate (2*m i) false) (width i)
      (by simp [width,callDigits])
    simpa [RGuard.wordCap,cap] using H
  exact (RGuard.numeral_eq (C i).vector 2 (width i) (cap i) he).trans
    (ScanDigits.access_value ..)

theorem proper_code (hm : Have C m) (hw : Have C (fun i => (C i).vector.length)) :
    Test C (fun i => proper (C i).vector (m i)) :=
  ((Have.const 0).peek.and ((Have.const 2).le hw)).and
    ((packet_code hm hw).lt ((Have.const 2).mul hm))

end Grid.Register
