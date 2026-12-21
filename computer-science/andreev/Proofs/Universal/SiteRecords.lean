import LaneSites
import WiringUnique

namespace Andreev.Bit

abbrev SiteRecord (d : ℕ) := PackIndex d → Bool → Bool
abbrev Records (d : ℕ) := PackSite d → SiteRecord d

variable {d s : ℕ}

def HoldsSignals (z : Records d) (S R : Lane d → Bool) : Prop :=
  ∀ a : Lane d, z a.cell a.place false = S a ∧ z a.cell a.place true = R a

def Blanks (z : Records d) : Prop :=
  ∀ p q, d < q.1.val * 64 + p.2.val → ∀ t, z p q t = false

def readSignal (z : Records d) (t : Bool) (a : Lane d) := z a.cell a.place t

def ValidRecords (u : RootProgram s) (big : 2*s < 2^d) (x : Fin s → Bool)
    (z : Records d) : Prop :=
  Blanks z ∧ AcceptWiring u big x (readSignal z false) (readSignal z true)

theorem readSignal_iff {z : Records d} {S R : Lane d → Bool} :
    HoldsSignals z S R ↔ readSignal z false = S ∧ readSignal z true = R :=
  ⟨fun h => ⟨funext fun a => (h a).1,funext fun a => (h a).2⟩,
   fun h a => ⟨congrFun h.1 a,congrFun h.2 a⟩⟩

#print axioms readSignal_iff
#print axioms Blanks
#print axioms ValidRecords

end Andreev.Bit
