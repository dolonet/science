import Grid.StaticMemoryRun

/-! A common space bound for the represented phases of the same binary
run. A controller checkpoint carries the header delivered by that
run's guard; a consultation checkpoint also carries the reached call. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge Succinct SuccinctCost
open Dispatch (Mark Stack)
open Grid.GuardRun (guardSpace withCounter)

def returnedInput (P : File) (x : List Bool) (z : BookTape.Layout)
    (h : (Binary.guard P x).value = some z) : Input z.bound z.dimension z.cells z.terms :=
  Binary.fromHeader x z (Binary.legal_at P x h)

inductive Snapshot (P : File) (x w : List Bool) : Type
  | unary (r : ℕ) (s pad : List Bool) (h : x = pad ++ (List.replicate r true ++ s))
  | guard (z : BookTape.Layout) (p : List Bool)
      (hr : RectReader.headersRead x = some (z,p)) (hw : z.digitWidth = RectReader.pointWidth z.cells)
      (r : Fin z.cells) (i : Fin z.dimension) (j : ℕ) (hj : j ≤ z.digitWidth)
      (c : ScanDigits.Cursor) (hc : c.position+c.unread.length ≤ x.length)
      (t k u n : ℕ) (ht : t ≤ z.terms) (hk : k ≤ z.bound) (hu : u ≤ RectReader.refsWidth z.bound)
      (hn : n ≤ (Binary.guard P x).visits)
  | outer (z : BookTape.Layout) (h : (Binary.guard P x).value = some z) (i j : ℕ)
  | service (z : BookTape.Layout) (h : (Binary.guard P x).value = some z) (i j : ℕ)
      (s : Stack z.bound) {a b : ℕ} (u : Env a b z.cells z.terms) (r : State a b) (l : Family)
      (v : Direct.Job z.cells) (n k f c : ℕ)
      (hs : (prefixCost (returnedInput P x z h) P w i).value.1 = .enter s)
      (hl : Run.locate (returnedInput P x z h) (first P.root) s = some (Focus.start u (.consult r l)))
      (hw : w.length ≤ Wire.certificateLimit x.length P.grade)
      (hi : i ≤ Dispatch.steps x.length P.grade) (hn : n ≤ Dispatch.steps x.length 38)
      (hc : ServicePrefix (reply (returnedInput P x z h) u.asSub r l) P.engine f c)

def Snapshot.occupied {P : File} {x w : List Bool} (K e : ℕ) : Snapshot P x w → ℕ
  | .unary r s _ _ => (unaryFrame x.length r s).length
  | .guard z p _ _ r i j _ c _ t k u n _ _ _ _ =>
    (withCounter x.length K e (RectReader.coordinateFrame z p r.val i.val j ++
      RectReader.referenceFrame z c t k u) n).length
  | .outer z h i j => outerUse (returnedInput P x z h) P w i j
  | .service z h i j _ u r l v n k f c _ _ _ _ _ _ =>
    nestedUse (returnedInput P x z h) P w i j u r l v n k f c K e

theorem unaryFrame_bound (M r : ℕ) (s : List Bool) (h : r+s.length ≤ M) :
    (unaryFrame M r s).length ≤ BookTape.workspaceBits M := by
  have hw : ∀ a ∈ [r,r+s.length,s.length], a ≤ M+2 := by
    intro a ha
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> omega
  exact ((BookTape.pack_work_words (M:=M) [r,r+s.length,s.length] []
    (by change 3 ≤ 20; decide) (by decide) hw).1).trans' (Nat.le_add_right ..)

theorem occupied_bound {P : File} {x w : List Bool} (K e : ℕ) (h : Binary.limit P x.length ≤ K*(x.length+1)^e)
    (v : Snapshot P x w) : v.occupied K e ≤ live_budget P x.length K e := by
  cases v with
  | unary r s pad hs =>
    have he := congrArg List.length hs
    simp only [List.length_append,List.length_replicate] at he
    exact (unaryFrame_bound _ _ _ (by omega)).trans (by unfold live_budget budget; omega)
  | guard z p hr hw r i j hj c hc t k u n ht hk hu hn =>
    exact (guard_frame P x K e h hr hw r i j hj c hc t k u n ht hk hu hn).1.trans
      (by unfold live_budget budget; omega)
  | outer z hz i j => exact (controller_after_guard P x w hz K e h).1 i j
  | service z hz i j s u r l v n k f c hs hl hw hi hn hc =>
    exact (controller_after_guard P x w hz K e h).2 i j s u r l v n k f c hs hl hw hi hn hc

theorem binary_checkpoints (P : File) : ∃ K e C : ℕ, ∀ x w,
    Preserves P K e C x w ∧
      ∀ v : Snapshot P x w, v.occupied K e ≤ C*(x.length+2).size+Fetch.auxiliary x.length P.engine := by
  obtain ⟨K,e,C,h,hp⟩ := binary_envelope P
  exact ⟨K,e,C,fun x w => ⟨hp x w,fun v => (occupied_bound K e (h _) v).trans (hp x w).2.2.2⟩⟩

end Grid.Physical.Static.Memory
