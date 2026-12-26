import Grid.RSpaceWidth
import Grid.RegisterProcedure

/-! Read a single bounded witness packet from a forward-only stream.
The unread suffix is external. Padding is consumed without buffering. -/
namespace Grid.Register.RSpace

structure PacketRead where
  record : Bits
  rest : Bits
  missing : ℕ

def collect : ℕ → Bits → Bits → PacketRead
  | 0,s,a => ⟨a.reverse,s,0⟩
  | n+1,[],a => ⟨a.reverse,[],n+1⟩
  | n+1,x::s,a => collect n s (x::a)

def takePacket (n : ℕ) (s : Bits) : PacketRead := collect n s []

theorem collect_exact (n : ℕ) (s a : Bits) :
    collect n s a = ⟨a.reverse++s.take n,s.drop n,n-s.length⟩ := by
  induction n generalizing s a with
  | zero => simp [collect]
  | succ n ih =>
    cases s with
    | nil => simp [collect]
    | cons x s => simp [collect,ih,List.reverse_cons,List.append_assoc]

theorem takePacket_exact (n : ℕ) (s : Bits) :
    takePacket n s = ⟨s.take n,s.drop n,n-s.length⟩ := by simp [takePacket,collect_exact]

theorem takePacket_short (n : ℕ) (s : Bits) : (takePacket n s).missing = 0 ↔ n ≤ s.length := by
  rw [takePacket_exact]
  exact Nat.sub_eq_zero_iff_le

theorem takePacket_payload (n : ℕ) (s : Bits) :
    (takePacket n s).record.length = min n s.length ∧
      (takePacket n s).record ++ (takePacket n s).rest = s := by
  rw [takePacket_exact]
  exact ⟨List.length_take n s,List.take_append_drop n s⟩

structure PacketState where
  remaining : ℕ
  reverseRecord : Bits
  unread : Bits

def PacketState.tick : PacketState → Option PacketState
  | ⟨n+1,a,x::s⟩ => some ⟨n,x::a,s⟩
  | _ => none

inductive PacketVisited (width : ℕ) (s : Bits) : PacketState → Prop
  | start : PacketVisited width s ⟨width,[],s⟩
  | more {a b} : PacketVisited width s a → a.tick = some b → PacketVisited width s b

theorem PacketVisited.invariant {width : ℕ} {s : Bits} {p : PacketState}
    (h : PacketVisited width s p) :
    p.remaining+p.reverseRecord.length = width ∧ p.reverseRecord.reverse ++ p.unread = s := by
  induction h with
  | start => simp
  | @more a b _ ht ih =>
    obtain ⟨n,r,u⟩ := a
    cases n <;> cases u <;> simp only [PacketState.tick,Option.some.injEq] at ht
    rw [← ht]
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    have H := ih.1
    dsimp only at H
    exact ⟨by omega,ih.2⟩

theorem PacketVisited.words {width : ℕ} {s : Bits} {p : PacketState}
    (h : PacketVisited width s p) : p.reverseRecord.length ≤ width ∧ p.remaining ≤ width := by
  have := h.invariant.1
  omega

def discard : ℕ → Bits → ℕ → Bits × ℕ
  | 0,s,c => (s,c)
  | _+1,[],c => ([],c)
  | n+1,_::s,c => discard n s (c+1)

theorem discard_exact (n : ℕ) (s : Bits) (c : ℕ) :
    discard n s c = (s.drop n,c+min n s.length) := by
  induction n generalizing s c with
  | zero => simp [discard]
  | succ n ih => cases s <;> simp [discard,ih,Nat.succ_min_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem packet_width (A d n ruler : ℕ) (h : ruler ≤ A*(n+1)^d) :
    CircuitRun.binarySize ruler+2 ≤ (A.size+d+2)*(n+2).size := by
  rw [CircuitRun.binarySize_spec,Nat.add_mul]
  have hsize := Nat.size_le.mpr (h.trans_lt (pow_wordWidth A d n))
  have hn : 1 ≤ (n+2).size := Nat.size_pos.mpr (by omega)
  exact Nat.add_le_add hsize (by omega)

end Grid.Register.RSpace
