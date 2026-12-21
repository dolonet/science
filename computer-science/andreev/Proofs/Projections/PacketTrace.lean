import StepCorrect
import SortSchedule

namespace Andreev.Direct

variable {F A : Type} [Field F] [LinearOrder A] {d : ℕ}

def valueTrace (hd : 0 < d) (x : Position d → A) : ℕ → Position d → A
  | 0 => x
  | t+1 => stepValues hd t (valueTrace hd x t)

def initialPacket (e : A ↪ F) (x : Position d → A) : Packet d F :=
  fun i b => if b then 0 else e (x i)

def packetTrace (e : A ↪ F) (hd : 0 < d) (x : Position d → A) : ℕ → Packet d F
  | 0 => initialPacket e x
  | t+1 => nextPacket e hd t (valueTrace hd x t)

def traceArray (e : A ↪ F) (hd : 0 < d) (x : Position d → A) (u : Place d) : F :=
  packetTrace e hd x u.1.val u.2.1 u.2.2

def rowAt (f : Place d → F) (t : TimeIndex d) : Packet d F := fun i b => f (t,i,b)

def passSteps (e : A ↪ F) (hd : 0 < d) (f : Place d → F) : Prop :=
  ∀ a b : TimeIndex d, b.val = a.val + 1 →
    ∀ i c, stepPass e hd a.val (rowAt f a) (rowAt f b) i c

theorem packet_value (e : A ↪ F) (hd : 0 < d) (x : Position d → A) (t : ℕ)
    (i : Position d) : packetTrace e hd x t i false = e (valueTrace hd x t i) := by
  cases t <;> rfl

#print axioms packet_value

end Andreev.Direct
