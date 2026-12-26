import Grid.RSpacePathPacketExact
import Grid.RSpaceChoiceReplay

/-! Combine the exact bounded packet with the finite physical choice
controller. The packet subroutine can be placed inside a larger table. -/
namespace Grid.Register.RSpace
open Closed Closed.Register

namespace PacketSlots
variable {r : ℕ} (p : PacketSlots r)

theorem physical_packet (input : Tape) (w n : ℕ) (s : Bits) (v : Values r) (hv : Fits v w)
    (hn : v p.remaining = n) (hb : s.length ≤ v p.budget) (ha : v p.value < v p.power)
    (hp : v p.power*2^n < 2^w) (hl : v p.length+n < 2^w)
    (m : Choice.Table r) (a : Fin (m.length+2)) (b : Bool) (he : b=true → s=[])
    (f z : ℕ) (seg : Choice.Segment m (p.readPacket.assemble f z) f)
    (hf : f+p.readPacket.length ≤ m.length) (hz : z < m.length+2) :
    ∃ (u : Values r) (c : Bool), Fits u w ∧ p.PacketResult v u (s.take n) ∧
      (c=true → s.drop n=[]) ∧ Choice.Steps m a
        (Choice.location m (p.readPacket.entry f z) b (bank input w v))
        (Choice.location m z c (bank input w u)) := by
  obtain ⟨u,hu,h,E⟩ := p.readPacket_exact input w n s v hv hn hb ha hp hl
  obtain ⟨c,hc,H⟩ := Choice.replay E m a b he f z seg hf hz
  exact ⟨u,c,hu,h,hc,H⟩

end PacketSlots
end Grid.Register.RSpace
