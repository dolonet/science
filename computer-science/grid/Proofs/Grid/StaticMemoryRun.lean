import Grid.StaticMemoryCompose

/-! Tie the resource bounds to the actual binary entry point. The
successful guard supplies the controller input. A failed guard has no
controller phase, and retains only its measured reader work. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge Succinct SuccinctCost
open Dispatch (Mark Stack Meter)
open Grid.GuardRun (guardSpace withCounter counter_frame)
variable {a b d B m t : ℕ}

theorem header_true (P : File) (x : List Bool) {z : BookTape.Layout}
    (h : (Binary.guard P x).value = some z) :
    TrueInput (Binary.fromHeader x z (Binary.legal_at P x h)) := by
  obtain ⟨hv,he⟩ := Binary.decoded P x h
  subst z
  exact read_valid hv

theorem rejected (P : File) (x w : List Bool) (h : (Binary.guard P x).value = none) :
    Binary.run P x w = ⟨P.engine.reverse,(Binary.guard P x).visits+1⟩ := by
  have hi : RectReader.read P.limit.policy x = none := (Grid.GuardRun.readScan_value _ _).symm.trans h
  have hv : RectReader.valid P.limit.policy x = false := by rw [RectReader.valid,hi]; rfl
  have hl : Binary.launch P x w = ⟨P.engine.reverse,0⟩ := by
    rw [Binary.launch_eq,afterGuard,dif_neg (by simp [hv])]
  change (⟨(Binary.launch P x w).value,(Binary.guard P x).visits+1+(Binary.launch P x w).reads⟩ : Meter Bool) = _
  rw [hl]
  rfl

theorem guard_counter_le (P : File) (x : List Bool) :
    (Binary.guard P x).visits ≤ Binary.limit P x.length := by
  have h := Grid.GuardRun.readScan_visits (Grid.GuardRun.fixedPolicy P.limit) x
  exact h.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem guard_frame (P : File) (x : List Bool) (K e : ℕ) (H : Binary.limit P x.length ≤ K*(x.length+1)^e)
    {z : BookTape.Layout} {p : List Bool} (hr : RectReader.headersRead x = some (z,p))
    (hw : z.digitWidth = RectReader.pointWidth z.cells)
    (r : Fin z.cells) (i : Fin z.dimension) (j : ℕ) (hj : j ≤ z.digitWidth)
    (c : ScanDigits.Cursor) (hc : c.position+c.unread.length ≤ x.length)
    (t k u n : ℕ) (ht : t ≤ z.terms) (hk : k ≤ z.bound) (hu : u ≤ RectReader.refsWidth z.bound)
    (hn : n ≤ (Binary.guard P x).visits) :
    let fields := RectReader.coordinateFrame z p r.val i.val j ++ RectReader.referenceFrame z c t k u
    let frame := withCounter x.length K e fields n
    frame.length ≤ guardSpace x.length K e ∧
      Grid.Scan.readWords (4*RectReader.readerWord x.length)
        (frame.take (Grid.Scan.bitsOf (4*RectReader.readerWord x.length) fields).length) fields.length = fields ∧
      ScanDigits.decode (frame.drop (Grid.Scan.bitsOf (4*RectReader.readerWord x.length) fields).length) = n := by
  let fields := RectReader.coordinateFrame z p r.val i.val j ++ RectReader.referenceFrame z c t k u
  have hf : fields.length ≤ RectReader.readerSlots := by change 22 ≤ 32; decide
  have hfit : ∀ a ∈ fields, a < 2^(4*RectReader.readerWord x.length) := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact RectReader.coordinateFrame_fits hr hw r i j hj a ha
    · exact RectReader.referenceFrame_fits hr hw c hc t k u ht hk hu a ha
  exact counter_frame fields hf hfit ((hn.trans (guard_counter_le P x)).trans H)

def live_budget (P : File) (M K e : ℕ) := budget P M K e + Fetch.auxiliary M P.engine

theorem live_budget_log (P : File) (K e : ℕ) : ∃ C : ℕ, ∀ M,
    live_budget P M K e ≤ C*(M+2).size + Fetch.auxiliary M P.engine := by
  obtain ⟨C,h⟩ := budget_log P K e
  exact ⟨C,fun M => Nat.add_le_add_right (h M) _⟩

theorem controller_after_guard (P : File) (x w : List Bool) {z : BookTape.Layout}
    (hz : (Binary.guard P x).value = some z) (K e : ℕ) (H : Binary.limit P x.length ≤ K*(x.length+1)^e) :
    let A := Binary.fromHeader x z (Binary.legal_at P x hz)
    (∀ i j, outerUse A P w i j ≤ live_budget P x.length K e) ∧
    (∀ (i j : ℕ) (s : Stack z.bound) {a b : ℕ} (u : Env a b z.cells z.terms)
      (r : State a b) (l : Family) (v : Direct.Job z.cells) (n k f c : ℕ),
      (prefixCost A P w i).value.1 = .enter s →
      Run.locate A (first P.root) s = some (Focus.start u (.consult r l)) →
      w.length ≤ Wire.certificateLimit x.length P.grade →
      i ≤ Dispatch.steps x.length P.grade → n ≤ Dispatch.steps x.length 38 →
      ServicePrefix (reply A u.asSub r l) P.engine f c →
      nestedUse A P w i j u r l v n k f c K e ≤ live_budget P x.length K e) := by
  let A := Binary.fromHeader x z (Binary.legal_at P x hz)
  have ht := header_true P x hz
  have H' : reserve x.length P ≤ K*(x.length+1)^e := (Nat.le_add_left ..).trans H
  change (∀ i j, outerUse A P w i j ≤ live_budget P x.length K e) ∧ _
  refine ⟨fun i j => (outer_use_bound A ht P w i j K e).trans ?_,?_⟩
  · unfold live_budget budget
    exact ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
  intro i j s a b u r l v n k f c _ h hw hi hn hs
  exact nested_use_bound A ht P w i j s u r l v n k f c K e h hw hi hn hs H'

def Preserves (P : File) (K e C : ℕ) (x w : List Bool) : Prop :=
  (Binary.run P x w).value = P.eval x w ∧
  (Binary.run P x w).reads+Wire.certificateLimit x.length P.grade ≤ K*(x.length+1)^e ∧
  (Binary.guard P x).visits ≤ K*(x.length+1)^e ∧
  live_budget P x.length K e ≤ C*(x.length+2).size+Fetch.auxiliary x.length P.engine

theorem binary_envelope (P : File) : ∃ K e C : ℕ,
    (∀ M, Binary.limit P M ≤ K*(M+1)^e) ∧ ∀ x w, Preserves P K e C x w := by
  obtain ⟨K,e,h⟩ := Binary.limit_poly P
  obtain ⟨C,hC⟩ := live_budget_log P K e
  exact ⟨K,e,C,h,fun x w => ⟨Binary.run_eq P x w,(Binary.run_bound P x w).trans (h _),
    (guard_counter_le P x).trans (h _),hC _⟩⟩

theorem plain_log (P : File) (K e : ℕ) (h : P.engine = .plain ∨ P.engine = .path) :
    ∃ C : ℕ, ∀ M, live_budget P M K e ≤ C*(M+2).size := by
  obtain ⟨C,hC⟩ := live_budget_log P K e
  refine ⟨C,fun M => ?_⟩
  have hh : Fetch.auxiliary M P.engine = 0 := by rcases h with h|h <;> rw [h] <;> rfl
  simpa only [hh,Nat.add_zero] using hC M

end Grid.Physical.Static.Memory
