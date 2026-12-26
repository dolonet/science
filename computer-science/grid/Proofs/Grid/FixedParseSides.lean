import Grid.FixedParseWord

/-! Read the declared number of side fields. Loop fuel comes from the
remaining input list, even if a malformed dimension is numerically
large. Every successful field pays for the newly stored binary word. -/
namespace Grid.FixedParse
open FiniteProgram FiniteProgram.Realized
open BudgetVerify

abbrev SideCursor := Option (ℕ × List ℕ × Bits)

def advanceSide : SideCursor → SideCursor
  | none => none
  | some (0,as,bits) => some (0,as,bits)
  | some (n+1,as,bits) => (readWord bits).map (fun p => (n,Pipeline.little p.1::as,p.2))

private theorem advanceSide_code : Realized advanceSide := by
  let rest (p : SideCursor × (ℕ × List ℕ × Bits)) :=
    (readWord p.2.2.2).map (fun z => (p.2.1-1,Pipeline.little z.1::p.2.2.1,z.2))
  have hr : Realized rest := by
    apply ((readWord_code.comp snd.right.right).casesOpt (const none)
      (((fst.right.left.sub (const 1)).pair ((snd.left.little.cons fst.right.right.left).pair snd.right)).wrap)).congr
    intro p
    dsimp only [rest]
    cases readWord p.2.2.2 <;> rfl
  have h := (snd.left.eqNum (const 0)).branch snd.wrap hr
  apply (ident.casesOpt (const none) h).congr
  intro p
  rcases p with _|⟨(_|n),as,t⟩ <;> rfl

private theorem advanceSide_width (s : SideCursor) : width (advanceSide s) ≤ width s := by
  rcases s with _|⟨(_|n),as,t⟩
  · exact le_rfl
  · exact le_rfl
  · cases h : readWord t with
    | none => simp [advanceSide,h]
    | some res =>
      obtain ⟨ds,rest⟩ := res
      have H := readWord_consumes h
      have hp := numeral_bits ds
      have hn := Nat.size_le_size (Nat.le_succ n)
      have hs : advanceSide (some (n+1,as,t)) = some (n,Pipeline.little ds::as,rest) := by
        simp [advanceSide,h]
      rw [hs]
      simp only [some_width,pair_width,num_width,cons_width,bits_width]
      have he : n.succ.size = (n+1).size := rfl
      omega

def sideRun (fuel : Bits) (s : SideCursor) := fuel.foldl (fun u _ => advanceSide u) s

def sidesFinish : SideCursor → Option (List ℕ × Bits)
  | some (0,as,bits) => some (as.reverse,bits)
  | _ => none

private theorem finishSides_code : Realized sidesFinish := by
  apply (ident.casesOpt (const none) ((snd.left.eqNum (const 0)).branch
    ((snd.right.left.reverse.pair snd.right.right).wrap) (const none))).congr
  intro s
  rcases s with _|⟨(_|n),as,t⟩ <;> rfl

private theorem sides_absorbing (clock : Bits) (s : SideCursor) (h : advanceSide s = s) : sideRun clock s = s := by
  induction clock with
  | nil => rfl
  | cons _ t ih => rw [sideRun,List.foldl_cons,h]; exact ih

private theorem exact_sides (d : ℕ) (clock bits : Bits) (rev : List ℕ) (h : d ≤ clock.length) :
    sidesFinish (sideRun clock (some (d,rev,bits))) =
      (readSides d bits).map (fun p => (rev.reverse++p.1,p.2)) := by
  induction d generalizing clock bits rev with
  | zero => rw [sides_absorbing clock _ rfl]; simp [sidesFinish,readSides]
  | succ d ih =>
    cases clock with
    | nil => simp at h
    | cons b clock =>
      rw [sideRun,List.foldl_cons,advanceSide,readSides]
      cases hs : readWord bits with
      | none =>
        simp only [hs,Option.map_none,Bind.bind,Option.none_bind]
        change sidesFinish (sideRun clock none) = none
        rw [sides_absorbing clock _ rfl]
        rfl
      | some p =>
        obtain ⟨ds,t⟩ := p
        have hc : d ≤ clock.length := by simpa using h
        simp only [hs,Option.map_some,Bind.bind,Option.some_bind]
        change sidesFinish (sideRun clock (some (d,Pipeline.little ds::rev,t))) = _
        rw [ih clock t _ hc]
        cases readSides d t with
        | none => rfl
        | some z => simp [Bind.bind,Option.bind,List.reverse_cons,List.append_assoc]

def sides (p : ℕ × Bits) : Option (List ℕ × Bits) :=
  if p.1 ≤ p.2.length then sidesFinish (sideRun p.2 (some (p.1,[],p.2))) else none

theorem sides_eq (p : ℕ × Bits) : sides p = if p.1 ≤ p.2.length then readSides p.1 p.2 else none := by
  simp only [sides]
  split
  · rename_i h
    rw [exact_sides _ _ _ _ h]
    cases readSides p.1 p.2 <;> simp
  · rfl

theorem sides_code : Realized sides := by
  have hd : Increments (fun p : (ℕ × Bits) × Bool × SideCursor => advanceSide p.2.2) 0 0 := by
    intro x b s
    simpa using advanceSide_width s
  apply ((fst.le snd.len).branch (finishSides_code.comp
    (snd.fold ((fst.pair ((const ([] : List ℕ)).pair snd)).wrap) (advanceSide_code.comp snd.right) hd)) (const none)).congr
  intro p
  simp only [sides,sideRun,decide_eq_true_eq]

end Grid.FixedParse
