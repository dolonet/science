import Grid.RSpacePathWord

/-! Read a single packet using two countdown words. The packet countdown
closes the packet, while the independent witness countdown is shared
across every call. An exhausted stream can never supply another bit. -/
namespace Grid.Register.RSpace
open Closed Closed.Code Closed.Register Closed.Macro CircuitTape
namespace PacketSlots
variable {r : ℕ} (p : PacketSlots r)

abbrev det (p : Code r) := Choice.Script.deterministic p

infixr:55 " ≫ᶜ " => Choice.Script.seq

def chooseBit : Choice.Script r :=
  .request (det (p.appendBit false)) (det (p.appendBit true)) (det (erase p.remaining))

def budgetReady : Choice.Script r :=
  det (seekOne p.budget) ≫ᶜ .branch (.endmark (.work p.budget))
    (det (rewind (.work p.budget) ≫ₛ erase p.remaining))
    (det (rewind (.work p.budget)) ≫ᶜ p.chooseBit)

def packetCycle : Choice.Script r :=
  .repeatWhile (.not (.endmark (.work p.remaining)))
    (det (rewind (.work p.remaining)) ≫ᶜ p.budgetReady ≫ᶜ det (seekOne p.remaining))

def readPacket : Choice.Script r :=
  det (seekOne p.remaining) ≫ᶜ p.packetCycle ≫ᶜ det (rewind (.work p.remaining))

def active (input : Tape) (w : ℕ) (v : Values r) : Closed.Store r :=
  selected p.remaining (bank input w v) (digits w (v p.remaining))

theorem focus (input : Tape) (w : ℕ) (v : Values r) :
    Code.Eval (seekOne p.remaining) (bank input w v) [] (p.active input w v) :=
  focus_eval (bank_AtWord ..)

theorem restore (input : Tape) (w : ℕ) (v : Values r) :
    Code.Eval (rewind (.work p.remaining)) (p.active input w v) [] (bank input w v) :=
  restore_eval (bank_AtWord ..)

theorem test_remaining (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) :
    (Closed.Test.not (.endmark (.work p.remaining))).eval (p.active input w v) = decide (0 < v p.remaining) := by
  have E : (seekTape [] (digits w (v p.remaining))).endmark = true ↔ v p.remaining = 0 := by
    rw [seekOne_zero,digits_value _ _ (hv p.remaining)]
  simp only [active,selected,Closed.Test.eval,Head.get,Closed.Store.work_setHead_work]
  have he : (seekTape [] (digits w (v p.remaining))).endmark = decide (v p.remaining = 0) :=
    Bool.eq_iff_iff.mpr (by rw [E,decide_eq_true_eq])
  rw [he]
  by_cases hz : v p.remaining = 0
  · simp [hz]
  · simp [hz,Nat.pos_of_ne_zero hz]

private theorem budget_positive (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    (h : 0 < v p.budget) :
    (Closed.Test.endmark (.work p.budget)).eval (selected p.budget (bank input w v) (digits w (v p.budget))) = false := by
  simp only [selected,Closed.Test.eval,Head.get,Closed.Store.work_setHead_work]
  exact Bool.eq_false_iff.mpr (fun hb => Nat.ne_of_gt h
    ((digits_value _ _ (hv p.budget)).symm.trans ((seekOne_zero _).mp hb)))

private theorem budget_zero (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    (h : v p.budget = 0) :
    (Closed.Test.endmark (.work p.budget)).eval (selected p.budget (bank input w v) (digits w (v p.budget))) = true := by
  simp only [selected,Closed.Test.eval,Head.get,Closed.Store.work_setHead_work]
  exact (seekOne_zero _).mpr ((digits_value _ _ (hv p.budget)).trans h)

theorem budgetReady_zero (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w)
    (h : v p.budget = 0) (tail : Bits) :
    Choice.Eval p.budgetReady (bank input w v) tail
      (bank input w (Function.update v p.remaining 0)) tail := by
  have scan : Code.Eval (seekOne p.budget) (bank input w v) []
      (selected p.budget (bank input w v) (digits w (v p.budget))) := focus_eval (bank_AtWord ..)
  have back : Code.Eval (rewind (.work p.budget))
      (selected p.budget (bank input w v) (digits w (v p.budget))) [] (bank input w v) :=
    restore_eval (bank_AtWord ..)
  exact .seq (.det scan) (.yes (p.budget_zero input w v hv h)
    (.det (back.seq (erase_changes input w v p.remaining))))

theorem budgetReady_eof (input : Tape) (w : ℕ) (v : Values r) (hv : Fits v w) :
    Choice.Eval p.budgetReady (bank input w v) []
      (bank input w (Function.update v p.remaining 0)) [] := by
  have scan : Code.Eval (seekOne p.budget) (bank input w v) []
      (selected p.budget (bank input w v) (digits w (v p.budget))) := focus_eval (bank_AtWord ..)
  have back : Code.Eval (rewind (.work p.budget))
      (selected p.budget (bank input w v) (digits w (v p.budget))) [] (bank input w v) :=
    restore_eval (bank_AtWord ..)
  by_cases h : v p.budget = 0
  · exact .seq (.det scan) (.yes (p.budget_zero input w v hv h)
      (.det (back.seq (erase_changes input w v p.remaining))))
  · exact .seq (.det scan) (.no (p.budget_positive input w v hv (by omega))
      (.seq (.det back) (.eof (.det (erase_changes input w v p.remaining)))))

theorem budgetReady_bit (input : Tape) (w : ℕ) (v : Values r) (b : Bool) (xs : Bits)
    (hv : Fits v w) (h : 0 < v p.budget) (hval : v p.value+v p.power*b.toNat < 2^w)
    (hpow : 2*v p.power < 2^w) (hlen : v p.length+1 < 2^w) :
    Choice.Eval p.budgetReady (bank input w v) (b::xs) (bank input w (p.appendState v b)) xs := by
  have scan : Code.Eval (seekOne p.budget) (bank input w v) []
      (selected p.budget (bank input w v) (digits w (v p.budget))) := focus_eval (bank_AtWord ..)
  have back : Code.Eval (rewind (.work p.budget))
      (selected p.budget (bank input w v) (digits w (v p.budget))) [] (bank input w v) :=
    restore_eval (bank_AtWord ..)
  have step := p.appendBit_changes input w v b hv hval hpow hlen
  refine .seq (.det scan) (.no (p.budget_positive input w v hv h) (.seq (.det back) ?_))
  cases b
  · exact .zero (.det step)
  · exact .one (.det step)

end PacketSlots
end Grid.Register.RSpace
