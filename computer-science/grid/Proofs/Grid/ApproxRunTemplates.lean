import Grid.ApproxRunInput
import Grid.GreedySerialOperations

/-! A serialized row template has two mask bits per relative cell
followed by one allowed-start bit per cell. A framed record has
constant length at a fixed arity. Its semantic validity includes
the complete-start condition in full mode. -/
namespace Grid.ApproxRun
open Complexity

structure Template (n : ℕ) where
  positive : Image n
  negative : Image n
  starts : Image n

def Template.mask {n : ℕ} (T : Template n) : Term n :=
  fun i => if T.positive i then some true else if T.negative i then some false else none

def Template.pattern {n : ℕ} (T : Template n) (i : ℕ) : Option Bool :=
  if h : i < n then T.mask ⟨i,h⟩ else none

def Template.fit {n : ℕ} (T : Template n) (s : Fin n) : Prop :=
  ∀ j : Fin n, T.mask j ≠ none → s.val+j.val < n

theorem Template.fit_iff {n : ℕ} (T : Template n) (s : Fin n) :
    T.fit s ↔ Fits n T.pattern s.val := by
  constructor
  · intro h j hj
    by_cases h' : j < n
    · exact h ⟨j,h'⟩ (by simpa only [Template.pattern,dif_pos h'] using hj)
    · simp [Template.pattern,h'] at hj
  · intro h j hj
    exact h j.val (by simpa only [Template.pattern,dif_pos j.isLt] using hj)

structure Template.Good {n : ℕ} (T : Template n) (full : Bool) : Prop where
  consistent : ∀ i, ¬(T.positive i = true ∧ T.negative i = true)
  first : T.pattern 0 ≠ none
  anyStart : ∃ s, T.starts s = true
  fits : ∀ s, T.starts s = true → T.fit s
  allStarts : full = true → ∀ s, T.fit s → T.starts s = true

def mode (full : Bool) : Mode := if full then .S else .R

def Template.rule {n : ℕ} (T : Template n) (full : Bool) (h : T.Good full) :
    Rule n (mode full) where
  pattern := T.pattern
  first := h.first
  starts s := ∃ i : Fin n, i.val = s ∧ T.starts i = true
  hasStart := by obtain ⟨i,hi⟩ := h.anyStart; exact ⟨i.val,i,rfl,hi⟩
  valid := by
    rintro s ⟨i,rfl,hi⟩
    exact (T.fit_iff _).mp (h.fits _ hi)
  complete := by
    intro hm s hs
    have hf : full = true := by cases full <;> simp [mode] at hm ⊢
    have hn : s < n := by simpa only [Nat.add_zero] using hs 0 h.first
    exact ⟨⟨s,hn⟩,rfl,h.allStarts hf _ ((T.fit_iff ⟨s,hn⟩).mpr hs)⟩
  dense := by intro hf; cases full <;> simp [mode] at hf

@[simp] theorem Template.rule_term {n : ℕ} (T : Template n) (full : Bool) (h : T.Good full) :
    (T.rule full h).term 0 = T.mask := by
  funext i
  simp [Rule.term,Template.rule,Template.pattern,i.isLt]

def Template.accepts {n : ℕ} (T : Template n) (x : Image n) : Prop :=
  ∃ s : Fin n, T.starts s = true ∧
    Holds (fun i => if s.val ≤ i.val then T.pattern (i.val-s.val) else none) x

theorem Template.rule_accepts {n : ℕ} (T : Template n) (full : Bool) (h : T.Good full)
    (x : Image n) : (T.rule full h).accepts x ↔ T.accepts x := by
  constructor
  · rintro ⟨s,⟨i,rfl,hi⟩,hs⟩
    exact ⟨i,hi,hs⟩
  · rintro ⟨i,hi,hs⟩
    exact ⟨i.val,⟨i,rfl,hi⟩,hs⟩

def frameSize (n : ℕ) := 3*n

def readFlag (bits : List Bool) (i : ℕ) : Bool := (bits.get? i).getD false

def readFrame (n : ℕ) (bits : List Bool) : Template n :=
  ⟨fun i => readFlag bits (2*i.val),fun i => readFlag bits (2*i.val+1),
   fun i => readFlag bits (2*n+i.val)⟩

def frames (n : ℕ) (bits : List Bool) : List (Template n) :=
  (List.finRange (bits.length / frameSize n)).map
    (fun j => readFrame n ((bits.drop (frameSize n*j.val)).take (frameSize n)))

def readTemplates (n : ℕ) (bits : List Bool) : Option (List (Template n)) :=
  if 0 < n ∧ bits.length % frameSize n = 0 then some (frames n bits) else none

theorem readTemplates_count {n : ℕ} {bits : List Bool} {ts : List (Template n)}
    (h : readTemplates n bits = some ts) : ts.length*frameSize n = bits.length ∧
      ts.length ≤ bits.length := by
  unfold readTemplates at h
  split at h
  · rename_i hn
    obtain rfl := Option.some.inj h
    have he := Nat.mod_add_div bits.length (frameSize n)
    rw [hn.2,zero_add] at he
    have hlen : (frames n bits).length = bits.length/frameSize n := by
      simp only [frames,List.length_map,List.length_finRange]
    rw [hlen,Nat.mul_comm _ (frameSize n),he]
    exact ⟨rfl,Nat.div_le_self ..⟩
  · contradiction

/-- Feasibility by the actual parsed templates. It is the interface
promised by a row approximation algorithm. -/
def Feasible (T : Truth) (full : Bool) (ts : List (Template T.arity)) : Prop :=
  (∀ a ∈ ts, a.Good full) ∧ (∀ x, T.meaning x ↔ ∃ a ∈ ts, a.accepts x)

theorem one_term_per_template (T : Truth) (full : Bool)
    (ts : List (Template (T.arity+2))) (h : Feasible (guardTable T) full ts) :
    ∀ x, T.meaning x ↔ ∃ a ∈ ts, Holds (Complexity.inside a.mask) x := by
  let p := fun i : Fin ts.length => (ts.get i).rule full (h.1 _ (List.get_mem ..))
  have he (y : Image (T.arity+2)) : guarded T.meaning y ↔ ∃ i, (p i).accepts y := by
    rw [← guard_meaning T y,h.2]
    constructor
    · rintro ⟨a,ha,hy⟩
      obtain ⟨i,rfl⟩ := List.get_of_mem ha
      exact ⟨i,(Template.rule_accepts ..).mpr hy⟩
    · rintro ⟨i,hi⟩
      exact ⟨ts.get i,List.get_mem ..,(Template.rule_accepts ..).mp hi⟩
  intro x
  rw [Complexity.Row.extract_output_terms p he x]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨ts.get i,List.get_mem ..,by simpa only [p,Template.rule_term] using hi⟩
  · rintro ⟨a,ha,hx⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem ha
    exact ⟨i,by simpa only [p,Template.rule_term] using hx⟩

end Grid.ApproxRun
