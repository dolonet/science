import Grid.RSpaceWidth
import Grid.RSpaceRead

/-! Numeric services for the continuation machine. The executed macro
chooses one service and returns its word pass count. Awaited operands
remain in the finite continuation during that call. -/
namespace Grid.Register.RSpace
open CircuitRun BudgetRun

def Work.map (f : α → β) (r : Work α) : Work β := ⟨f r.result,r.passes⟩

def unaryWork (I : Input) (w : ℕ) (u : Unary) (v : ℕ) : Work (Word w) :=
  let a := RegLocal.word w v
  match u with
  | .input => seekWord a I.bits
  | .peek => seekWord a I.vector
  | .digits => digitWord a

theorem unaryWork_exact (I : Input) (w : ℕ) (u : Unary) (v : ℕ)
    (hv : v < 2^w) (h1 : 1 < 2^w) :
    (unaryWork I w u v).result.value = u.value I v := by
  cases u with
  | input => rw [unaryWork,seekWord_value _ _ h1,RegLocal.word_value hv]; rfl
  | peek => rw [unaryWork,seekWord_value _ _ h1,RegLocal.word_value hv]; rfl
  | digits => rw [unaryWork,digitWord_exact,RegLocal.word_value hv]; rfl

theorem unaryWork_passes (I : Input) (w : ℕ) (u : Unary) (v A : ℕ)
    (hv : v < 2^w) (hle : v ≤ A) : (unaryWork I w u v).passes ≤ 3*(A+1) := by
  cases u with
  | input =>
    simp only [unaryWork,seekWord,RegLocal.word_value hv]
    have h := min_le_left v I.bits.length; omega
  | peek =>
    simp only [unaryWork,seekWord,RegLocal.word_value hv]
    have h := min_le_left v I.vector.length; omega
  | digits =>
    simp only [unaryWork,digitWord,RegLocal.word_value hv,binarySize_spec]
    have h := Nat.size_le.mpr (Nat.lt_two_pow v); omega

def binaryWork (w : ℕ) (o : Op) (a b : ℕ) : Work (Option ℕ) :=
  (operator o (RegLocal.word w a) (RegLocal.word w b)).map (Option.map Word.value)

theorem binaryWork_exact (w : ℕ) (o : Op) (a b : ℕ) (ha : a < 2^w) (hb : b < 2^w)
    (hval : o.run a b < 2^w) : (binaryWork w o a b).result = some (o.run a b) := by
  have he := operator_exact o (RegLocal.word w a) (RegLocal.word w b)
  rw [RegLocal.word_value ha,RegLocal.word_value hb] at he
  simp [binaryWork,Work.map,he hval,Word.ofNat_value hval]

theorem binaryWork_passes (w : ℕ) (o : Op) (a b A : ℕ) (ha : a < 2^w) (hb : b < 2^w)
    (ha' : a ≤ A) (hb' : b ≤ A) : (binaryWork w o a b).passes ≤ 16*(A+1) := by
  have he := operator_passes o (RegLocal.word w a) (RegLocal.word w b)
  rw [RegLocal.word_value ha,RegLocal.word_value hb] at he
  exact he.trans (by omega)

def service (I : Input) (w : ℕ) (s : Configuration) : Work (Option Configuration) :=
  match s with
  | ⟨.evaluate .length _, k⟩ => (countBits w I.bits).map (Option.map (fun v => ret v.value k))
  | ⟨.return v,.unary u::k⟩ => (unaryWork I w u v).map (fun x => some (ret x.value k))
  | ⟨.return v,.right o a::k⟩ => (binaryWork w o a v).map (Option.map (fun x => ret x k))
  | ⟨.return v,.branch y n b::k⟩ =>
    (binaryWork w .eq v 1).map (Option.map fun x => enter (if x=1 then y else n) b k)
  | ⟨.return v,.start n cap p b::k⟩ =>
    ⟨some (nextIteration p b cap 0 n v k), if n=0 then 1 else 2⟩
  | ⟨.return v,.iteration j n cap p b::k⟩ =>
    let x := binaryWork w .smallest cap v
    ⟨x.result.map (fun a => nextIteration p b cap (j+1) n a k),
      x.passes+(if n=0 then 1 else 3)⟩
  | s => ⟨transition I s,1⟩

theorem return_value {A r v : ℕ} {k : List Frame} (h : Within A r (ret v k)) : v ≤ A :=
  h.2 v (by simp [live])

theorem return_saved {A r v : ℕ} {k : List Frame} (h : Within A r (ret v k)) : Bounded (saved k) A :=
  fun a ha => h.2 a (List.mem_append_right _ ha)

theorem step_exact (I : Input) (w A r : ℕ) (s t : Configuration)
    (hi : I.Short A) (hw : A < 2^w) (h1 : 1 ≤ A)
    (hs : Within A r s) (ht : Within A r t) (he : transition I s = some t) :
    (service I w s).result = some t := by
  obtain ⟨e,k⟩ := s
  rcases e with ⟨p,b⟩|⟨v⟩
  · cases p <;> try exact he
    case length =>
      have H := countBits_exact w I.bits (h1.trans_lt hw) (hi.1.trans_lt hw)
      simp only [service,Work.map,H]
      change some (ret (Word.ofNat w I.bits.length).value k) = some t
      rw [Word.ofNat_value (hi.1.trans_lt hw)]
      exact he
  · cases k with
    | nil => exact he
    | cons f k =>
      have hv := (return_value hs).trans_lt hw
      have hg := return_saved hs
      cases f <;> try exact he
      case unary u =>
        simp only [service,Work.map,unaryWork_exact _ _ _ _ hv (h1.trans_lt hw)]
        exact he
      case right o a =>
        have ha : a < 2^w := (hg a (by simp [saved,scalars])).trans_lt hw
        have hv' : o.run a v < 2^w := by
          change some (ret (o.run a v) k) = some t at he
          rw [← Option.some.inj he] at ht
          exact (return_value ht).trans_lt hw
        simp only [service,Work.map,binaryWork_exact _ _ _ _ ha hv hv',Option.map_some]
        exact he
      case branch y n b =>
        have hx := ((Bool.toNat_le (decide (v=1))).trans h1).trans_lt hw
        simp only [service,Work.map,binaryWork_exact w .eq v 1 hv (h1.trans_lt hw) hx,Option.map_some]
        change some (enter (if (decide (v=1)).toNat=1 then y else n) b k) = some t
        change some (enter (if v=1 then y else n) b k) = some t at he
        simpa only [Bool.toNat_eq_one,decide_eq_true_eq] using he
      case iteration j n cap p b =>
        have hc : cap < 2^w := (hg cap (by simp [saved,scalars])).trans_lt hw
        have hh : Op.smallest.run cap v < 2^w := (min_le_left ..).trans_lt hc
        simp only [service,binaryWork_exact _ _ _ _ hc hv hh,Option.map_some]
        exact he

theorem step_passes (I : Input) (w A r : ℕ) (s : Configuration)
    (hi : I.Short A) (hw : A < 2^w) (h1 : 1 ≤ A) (hs : Within A r s) :
    (service I w s).passes ≤ 20*(A+1) := by
  obtain ⟨e,k⟩ := s
  rcases e with ⟨p,b⟩|⟨v⟩
  · cases p <;> try (change 1 ≤ _; omega)
    case length =>
      have H := countBits_exact w I.bits (h1.trans_lt hw) (hi.1.trans_lt hw)
      simp only [service,Work.map,H]
      have h := hi.1; omega
  · cases k with
    | nil => change 1 ≤ _; omega
    | cons f k =>
      have Hv := return_value hs
      have hv := Hv.trans_lt hw
      have hg := return_saved hs
      cases f <;> try (change 1 ≤ _; omega)
      case unary u => exact (unaryWork_passes I w u v A hv Hv).trans (by omega : 3*(A+1) ≤ _)
      case right o a =>
        have ha := hg a (by simp [saved,scalars])
        exact (binaryWork_passes w o a v A (ha.trans_lt hw) hv ha Hv).trans (by omega : 16*(A+1) ≤ _)
      case branch y n b =>
        exact (binaryWork_passes w .eq v 1 A hv (h1.trans_lt hw) Hv h1).trans (by omega : 16*(A+1) ≤ _)
      case start n cap p b =>
        change (if n=0 then 1 else 2) ≤ _
        split <;> omega
      case iteration j n cap p b =>
        have hc := hg cap (by simp [saved,scalars])
        have he := binaryWork_passes w .smallest cap v A (hc.trans_lt hw) hv hc Hv
        change (binaryWork _ _ _ _).passes+(if n=0 then 1 else 3) ≤ _
        split <;> omega

end Grid.Register.RSpace
