import Grid.StaticExecFile
import Grid.RectReaderFrames
import Grid.CookCostScan

/-! Measured reads of the rectangular input format. The `visits`
ledger counts bit inspections, head moves and scalar transitions.
Numerical operations within a scalar transition receive their own
word allowance in the composed runner. -/
namespace Grid.GuardRun
open Grid.Complexity.CookTableau (Scan)
open Grid.RectReader Grid.ScanDigits Grid.BookTape

variable {α β : Type}

def next (r : Scan (Option α)) (f : α → Scan (Option β)) : Scan (Option β) :=
  match r.value with
  | none => ⟨none,r.visits+1⟩
  | some a => let z := f a; ⟨z.value,r.visits+z.visits+1⟩

@[simp] theorem next_value (r : Scan (Option α)) (f : α → Scan (Option β)) :
    (next r f).value = r.value.bind (fun a => (f a).value) := by
  unfold next
  cases r.value <;> rfl

theorem next_visits (r : Scan (Option α)) (f : α → Scan (Option β)) (K L : ℕ)
    (hr : r.visits ≤ K) (hf : ∀ a, r.value = some a → (f a).visits ≤ L) :
    (next r f).visits ≤ K+L+1 := by
  unfold next
  cases h : r.value with
  | none => exact Nat.add_le_add_right (hr.trans (Nat.le_add_right ..)) 1
  | some a => exact Nat.add_le_add_right (Nat.add_le_add hr (hf a h)) 1

def unaryAux : List Bool → ℕ → ℕ → Scan (Option (ℕ × List Bool))
  | [],_,cost => ⟨none,cost+1⟩
  | false::s,n,cost => ⟨some (n,s),cost+1⟩
  | true::s,n,cost => unaryAux s (n+1) (cost+1)

def unaryScan (bits : List Bool) := unaryAux bits 0 0

theorem unaryAux_value (bits : List Bool) (n cost : ℕ) :
    (unaryAux bits n cost).value = unaryField bits n := by
  induction bits generalizing n cost with
  | nil => rfl
  | cons b s ih => cases b <;> (first | rfl | exact ih _ _)

@[simp] theorem unaryScan_value (bits : List Bool) :
    (unaryScan bits).value = unaryField bits 0 := unaryAux_value ..

theorem unaryAux_visits (bits : List Bool) (n cost : ℕ) :
    (unaryAux bits n cost).visits ≤ cost+bits.length+1 := by
  induction bits generalizing n cost with
  | nil => simp [unaryAux]
  | cons b s ih =>
    cases b
    · simp only [unaryAux,List.length_cons]; omega
    · exact (ih (n+1) (cost+1)).trans_eq (by simp [Nat.add_assoc,Nat.add_comm 1])

theorem unaryScan_visits (bits : List Bool) : (unaryScan bits).visits ≤ bits.length+1 := by
  simpa only [unaryScan,zero_add] using unaryAux_visits bits 0 0

theorem unary_tail {bits : List Bool} {a : ℕ × List Bool} (h : (unaryScan bits).value = some a) :
    a.2.length ≤ bits.length := by
  obtain ⟨j,_,hj⟩ := unaryField_read ((unaryScan_value bits).symm.trans h)
  rw [hj,List.length_append]
  exact Nat.le_add_left _ _

def fixedScan (w : ℕ) (bits : List Bool) : Scan (Option (ℕ × List Bool)) :=
  let r := (⟨bits,0⟩ : Cursor).read w 0
  ⟨if r.2.position = w then some (r.1,r.2.unread) else none,2*r.2.position+1⟩

@[simp] theorem fixedScan_value (w : ℕ) (bits : List Bool) :
    (fixedScan w bits).value = fixedField w bits := rfl

theorem fixedScan_visits (w : ℕ) (bits : List Bool) :
    (fixedScan w bits).visits ≤ 2*bits.length+1 := by
  dsimp only [fixedScan]
  rw [(Cursor.read_spec w ⟨bits,0⟩ 0).2,(Cursor.skip_spec w ⟨bits,0⟩).2]
  change 2*(0+min w bits.length)+1 ≤ _
  rw [zero_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (min_le_right ..)) _

theorem fixed_tail {w : ℕ} {bits : List Bool} {a : ℕ × List Bool}
    (h : (fixedScan w bits).value = some a) : a.2.length ≤ bits.length := by
  have he := ((fixedField_exact w bits a.1 a.2).mp h).2
  rw [he,List.length_append]
  exact Nat.le_add_left _ _

def skipScan (k : ℕ) (bits : List Bool) : Scan (Option (List Bool)) :=
  let c := (⟨bits,0⟩ : Cursor).skip k
  ⟨if c.position = k then some c.unread else none,c.position+1⟩

@[simp] theorem skipScan_value (k : ℕ) (bits : List Bool) :
    (skipScan k bits).value = skipFixed k bits := rfl

theorem skipScan_visits (k : ℕ) (bits : List Bool) : (skipScan k bits).visits ≤ bits.length+1 := by
  dsimp only [skipScan]
  rw [(Cursor.skip_spec k ⟨bits,0⟩).2]
  change 0+min k bits.length+1 ≤ _
  rw [zero_add]
  exact Nat.add_le_add_right (min_le_right ..) _

theorem skip_tail {k : ℕ} {bits a : List Bool} (h : (skipScan k bits).value = some a) :
    a.length ≤ bits.length := by
  obtain ⟨chunk,_,hp⟩ := (skipFixed_exact k bits a).mp h
  rw [hp,List.length_append]
  exact Nat.le_add_left _ _

def tagScan (wanted : Bool) (bits : List Bool) : Scan (Option (List Bool)) :=
  ⟨takeTag wanted bits,1⟩

@[simp] theorem tagScan_value (wanted : Bool) (bits : List Bool) :
    (tagScan wanted bits).value = takeTag wanted bits := rfl

theorem tag_tail {wanted : Bool} {bits a : List Bool} (h : (tagScan wanted bits).value = some a) :
    a.length ≤ bits.length := by
  rw [(takeTag_exact wanted bits a).mp h,List.length_cons]
  exact Nat.le_succ _

def headerScan (bits : List Bool) : Scan (Option (Layout × List Bool)) :=
  next (unaryScan bits) fun (B,s) =>
  next (unaryScan s) fun (t,s) =>
  next (unaryScan s) fun (d,s) =>
  next (unaryScan s) fun (m,s) =>
  next (unaryScan s) fun (w,s) =>
  ⟨some (⟨B,t,d,m,w⟩,s),1⟩

@[simp] theorem headerScan_value (bits : List Bool) : (headerScan bits).value = headersRead bits := by
  unfold headerScan headersRead
  simp only [next_value,unaryScan_value,Bind.bind]

theorem headerScan_visits (bits : List Bool) : (headerScan bits).visits ≤ 5*(bits.length+2)+1 := by
  let M := bits.length
  have bound {s : List Bool} (hs : s.length ≤ M) : (unaryScan s).visits ≤ M+1 :=
    (unaryScan_visits s).trans (Nat.add_le_add_right hs 1)
  have grow {s : List Bool} {r : ℕ × List Bool} (hs : s.length ≤ M)
      (hr : (unaryScan s).value = some r) : r.2.length ≤ M := (unary_tail hr).trans hs
  have h0 : bits.length ≤ M := le_rfl
  unfold headerScan
  refine (next_visits (unaryScan bits) _ (M+1) (4*(M+2)+1) (bound h0) ?_).trans_eq
    (by dsimp only [M]; ring)
  intro r hr
  rcases r with ⟨B,s⟩
  have h1 := grow h0 hr
  refine (next_visits (unaryScan s) _ (M+1) (3*(M+2)+1) (bound h1) ?_).trans_eq (by ring)
  intro r hr
  rcases r with ⟨t,s'⟩
  have h2 := grow h1 hr
  refine (next_visits (unaryScan s') _ (M+1) (2*(M+2)+1) (bound h2) ?_).trans_eq (by ring)
  intro r hr
  rcases r with ⟨d,s''⟩
  have h3 := grow h2 hr
  refine (next_visits (unaryScan s'') _ (M+1) (M+3) (bound h3) ?_).trans_eq (by ring)
  intro r hr
  rcases r with ⟨m,s'''⟩
  exact next_visits (unaryScan s''') _ (M+1) 1 (bound (grow h3 hr)) (fun _ _ => le_rfl)

end Grid.GuardRun
