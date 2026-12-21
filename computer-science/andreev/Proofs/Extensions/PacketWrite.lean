import PacketCode
import PacketListsTime
import PacketSymbol

namespace Andreev.Bit.PacketRequest

open Andreev.Subfield

theorem Ready.writes {w : ∀ i : PacketRequest, Result i} (h : Ready w) : Writes w := by
  change SettingClock word v f k (fun i => (w i).s) at h
  have base := h.nodes.field.base.size
  have ext := h.nodes.field.ext.size
  have inputs := h.nodes.sites.prod (base.prod base)
  have allowAll : TestTime word (fun i => i.v.prod (i.f.prod i.f))
      (fun _ _ => True) := by
    refine TestTime.build _ inputs ?_
    intro J B _ y s p _env _hp
    have bit : truthBit True = true := (truthBit_iff True).mpr trivial
    rw [bit]
    exact WordTime.fixed y [true]
  have symbols : MapTime word (fun i => i.v.prod (i.f.prod i.f)) k
      (fun i p => siteSymbol (w i).g (w i).b (w i).t p.1 p.2) := by
    refine MapTime.build _ inputs ext ?_
    intro J B _ y s p env hp
    have H := h.pull s env
    have width := H.nodes.field.base.size
    have pair := hp.snd (width.prod width)
    exact H.nodes.symbol H.tune (hp.fst (width.prod width))
      (pair.fst width) (pair.snd width)
  have rows : WordTime word (fun i =>
      List.ofFn fun j => truthBit (i.k.elem j ∈ (w i).b.rows (w i).g)) := h.nodes.rows
  have lists : WordTime word (fun i => List.ofFn fun j =>
      let p := (i.k.prod i.k).elem j
      truthBit (p.2 ∈ (w i).s.allowed p.1)) := h.lists allowAll
  have output : WordTime word (fun i => (w i).out) :=
    rows.pair (lists.pair symbols)
  exact output.orderPower 12 3 PacketRequest.length

end Andreev.Bit.PacketRequest

#print axioms Andreev.Bit.PacketRequest.Ready.writes
