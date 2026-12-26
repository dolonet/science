import Grid.ApproxRunTemplates
import Grid.CircuitTapeDecode

/-! Ordinary binary DNF output. The same signed-literal grammar
applies at arbitrary term width, including an empty literal list. -/
namespace Grid.ApproxRun
open Complexity Complexity.Stream ScanDigits

def literals {m : ℕ} (t : Term m) : RawTerm :=
  (List.finRange m).filterMap fun i => (t i).map (fun b => (b,i.val))

theorem literal_mem {m : ℕ} (t : Term m) (b : Bool) (j : ℕ) :
    (b,j) ∈ literals t ↔ ∃ i : Fin m, i.val = j ∧ t i = some b := by
  rw [literals,List.mem_filterMap]
  constructor
  · rintro ⟨i,_,h⟩
    cases hi : t i with
    | none => simp [hi] at h
    | some c =>
      simp only [hi,Option.map,Option.some.injEq,Prod.mk.injEq] at h
      exact ⟨i,h.2,by rw [hi,h.1]⟩
  · rintro ⟨i,rfl,h⟩
    exact ⟨i,List.mem_finRange i,by simp [h]⟩

private theorem literal_bound {m : ℕ} (t : Term m) (a : Bool × ℕ)
    (h : a ∈ literals t) : a.2 < m := by
  obtain ⟨b,j⟩ := a
  obtain ⟨i,hi,_⟩ := (literal_mem t b j).mp h
  exact hi ▸ i.isLt

theorem literal_count {m : ℕ} (t : Term m) : (literals t).length ≤ m := by
  unfold literals
  exact (List.length_filterMap_le ..).trans_eq (List.length_finRange m)

private theorem literal_support {m : ℕ} (t : Term m) (b : Bool) :
    (((literals t).filter (fun a => a.1 == b)).map (Row.idx ∘ Prod.snd)).toFinset =
      Row.support (fun i => decide (t i = some b)) := by
  ext u
  rw [List.mem_toFinset,List.mem_map,Row.mem_support]
  constructor
  · rintro ⟨⟨c,j⟩,h,rfl⟩
    obtain ⟨ha,hb⟩ := List.mem_filter.mp h
    change (c == b) = true at hb
    have hc := eq_of_beq hb
    subst c
    obtain ⟨i,rfl,hi⟩ := (literal_mem t b j).mp ha
    exact ⟨i,by simp [hi],rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have he : t i = some b := of_decide_eq_true hi
    refine ⟨(b,i.val),List.mem_filter.mpr ⟨(literal_mem t b i.val).mpr ⟨i,rfl,he⟩,?_⟩,rfl⟩
    simp

theorem literals_cube {m : ℕ} (t : Term m) : (literals t).cube = Row.cube t := by
  have hp : (fun a : Bool × ℕ => a.1 == true) = Prod.fst := by funext a; cases a.1 <;> rfl
  have hn : (fun a : Bool × ℕ => a.1 == false) = fun a => !a.1 := by funext a; cases a.1 <;> rfl
  have hpos := literal_support t true
  have hneg := literal_support t false
  rw [hp] at hpos
  rw [hn] at hneg
  exact congrArg₂ Isolation.Term.mk hpos hneg

def outputWidth (m : ℕ) := m.log2+1

def printDNF {m : ℕ} (terms : List (Term m)) : List Bool :=
  rowHeader m (outputWidth m) ++ terms.bind (fun t => termBits (outputWidth m) (literals t))

theorem printDNF_decodes {m : ℕ} (terms : List (Term m)) :
    decodeStream (printDNF terms) = some (m,terms.map Row.cube) := by
  let w := outputWidth m
  let ts := terms.map literals
  have hw : m < 2^w := Nat.lt_log2_self
  have ht : ∀ t ∈ ts, ∀ a ∈ t, a.2 < 2^w := by
    intro t h a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact (literal_bound u a ha).trans hw
  have h := readTerms_spec w ts _ (term_count_bound w ts) ht
  have hprint : printDNF terms = rowHeader m w ++ ts.bind (termBits w) := by
    simp only [printDNF,ts,w,List.map_bind,Function.comp_def]
  rw [hprint]
  unfold decodeStream rowHeader
  rw [List.append_assoc,readUnary_correct,zero_add]
  dsimp only
  have htake := List.take_left (encode w m) (ts.bind (termBits w))
  have hdrop := List.drop_left (l₁:=encode w m) (l₂:=ts.bind (termBits w))
  rw [encode_length] at htake hdrop
  rw [htake,hdrop,decode_encode hw,h]
  simp [ts,List.map_map,Function.comp_def,literals_cube]

theorem printDNF_length {m : ℕ} (terms : List (Term m)) :
    (printDNF terms).length ≤ 2*outputWidth m+1 +
      terms.length*(m*(outputWidth m+2)+1) := by
  have h (t : Term m) : (termBits (outputWidth m) (literals t)).length ≤
      m*(outputWidth m+2)+1 := by
    rw [term_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (literal_count t)) _
  have hb : (terms.bind (fun t => termBits (outputWidth m) (literals t))).length ≤
      terms.length*(m*(outputWidth m+2)+1) := by
    induction terms with
    | nil => simp
    | cons t ts ih =>
      rw [List.cons_bind,List.length_append,List.length_cons,Nat.succ_mul,
        Nat.add_comm (ts.length*_) _]
      exact Nat.add_le_add (h t) ih
  have hh : (rowHeader m (outputWidth m)).length = 2*outputWidth m+1 := by
    simp only [rowHeader,unary,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,encode_length]
    omega
  rw [printDNF,List.length_append,hh]
  exact Nat.add_le_add_left hb _

def Printed (T : Truth) (out : List Bool) (r : ℕ) : Prop :=
  ∃ terms : List (Term T.arity), terms.length = r ∧ out = printDNF terms ∧
    ∀ x, T.meaning x ↔ ∃ t ∈ terms, Holds t x

theorem printed_decodes (T : Truth) (out : List Bool) (r : ℕ) (h : Printed T out r) :
    ∃ cs : List Row.Cube, cs.length = r ∧ decodeStream out = some (T.arity,cs) ∧
      ∀ x, T.meaning x ↔ ∃ c ∈ cs, c.holds (Row.support x) := by
  obtain ⟨ts,hn,rfl,ht⟩ := h
  refine ⟨ts.map Row.cube,by simpa only [List.length_map] using hn,printDNF_decodes _,?_⟩
  intro x
  rw [ht]
  simp only [List.mem_map]
  constructor
  · rintro ⟨t,hm,hf⟩
    exact ⟨Row.cube t,⟨t,hm,rfl⟩,(Row.cube_iff t x).mpr hf⟩
  · rintro ⟨c,⟨t,hm,rfl⟩,hf⟩
    exact ⟨t,hm,(Row.cube_iff t x).mp hf⟩

def extract (m : ℕ) (raw : List Bool) : Option (List Bool) :=
  (readTemplates (m+2) raw).map (fun ts =>
    printDNF (ts.map (fun t => Complexity.inside t.mask)))

theorem extract_correct (T : Truth) (full : Bool) (raw : List Bool)
    (ts : List (Template (T.arity+2))) (hd : readTemplates (T.arity+2) raw = some ts)
    (hf : Feasible (guardTable T) full ts) :
    ∃ out, extract T.arity raw = some out ∧ Printed T out ts.length := by
  let terms := ts.map (fun t => Complexity.inside t.mask)
  refine ⟨printDNF terms,by simp [extract,hd,terms],terms,by simp [terms],rfl,?_⟩
  intro x
  rw [one_term_per_template T full ts hf x]
  simp only [terms,List.mem_map]
  constructor
  · rintro ⟨a,ha,hx⟩
    exact ⟨_,⟨a,ha,rfl⟩,hx⟩
  · rintro ⟨t,⟨a,ha,rfl⟩,hx⟩
    exact ⟨a,ha,hx⟩

end Grid.ApproxRun
