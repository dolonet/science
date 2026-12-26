import Grid.ClosedGraphGuardLoop
import Grid.ClosedSeqRight

/-! The exact full source replay in both modes. The same ordered
records determine the first-pass count and the second-pass bits. -/
namespace Grid.Closed.Graph
open Register Code Macro LogGraph Complexity.Stream

theorem replay_changes (M : LogGraph.Machine q a) (bits : List Bool) (p : Bool) (k w : ℕ)
    (hw : 0 < w) (hk : k ≤ w) (cap : MainBounds M bits.length w)
    (v : Values 96) (hv : Fits v w) (hI : Guarded M bits.length p k v)
    (hC : v 50+sendCount p (signedRecords M bits.get) < 2^w) :
    ∃ z, Fits z w ∧ Guarded M bits.length p k z ∧
      z 50 = v 50+sendCount p (signedRecords M bits.get) ∧
      Changes (replay p M) (.start bits) w v
        (sendRows p k (vertexCount M bits.length+3) (signedRecords M bits.get)) z := by
  let m := vertexCount M bits.length
  let s := (startLabel M bits.length).val
  let first := startEvent m
  let guards := guardRows m
  let ends := endsEvent m s
  let edges := firstSweep M bits
  have H : signedRecords M bits.get = first++guards++ends++edges := (graphReplay_eq M bits).symm
  have hTotal : v 50+(sendCount p first+sendCount p guards+sendCount p ends+sendCount p edges) < 2^w := by
    simpa only [H,sendCount_append] using hC
  have hFirst : v ∘ fields 14 14 14 = load m 0 0 0 0 0 := by
    rw [fields_value v _ _ _ hI.1.1.2.1,hI.1.1.2.1,hI.1.1.1.2.1]
  obtain ⟨a,ha,haI,_,ha50,haE⟩ := deliver_guarded M bits p k w hk cap v hv hI
    (fields 14 14 14) (fields_data 14 14 14 (by decide) (by decide) (by decide))
    .start _ hFirst (start_refs m) (fun hp => by
      have hh : v 50+sendCount p first < 2^w := by omega
      simpa only [first,startEvent,hp,sendCount,if_false] using hh)
  have haC : a 50+sendCount p guards < 2^w := by change a 50 = v 50+sendCount p first at ha50; omega
  obtain ⟨b,hb,hbI,hb50,hbE⟩ := guard_changes M bits p k w hw hk cap a ha haI haC
  have hEnds : b ∘ fields 14 13 14 = load m 0 0 s 0 0 := by
    rw [fields_value b _ _ _ hbI.1.1.2.1,hbI.1.1.2.1,hbI.1.1.1.2.1,hbI.1.1.1.2.2.2.2]
  have hs : s < m := (startLabel M bits.length).isLt
  have hbC : b 50+sendCount p ends < 2^w := by
    change a 50 = v 50+sendCount p first at ha50
    change b 50 = a 50+sendCount p guards at hb50
    omega
  obtain ⟨c,hc,hcI,_,hc50,hcE⟩ := deliver_guarded M bits p k w hk cap b hb hbI
    (fields 14 13 14) (fields_data 14 13 14 (by decide) (by decide) (by decide))
    .ends _ hEnds (ends_refs m s hs) (fun hp => by simpa only [ends,endsEvent,hp,sendCount,if_false] using hbC)
  have hcC : c 50+sendCount p edges < 2^w := by
    change a 50 = v 50+sendCount p first at ha50
    change b 50 = a 50+sendCount p guards at hb50
    change c 50 = b 50+sendCount p ends at hc50
    omega
  obtain ⟨z,hz,hzI,hz19,hz20,hz50,hzE⟩ := sweep_first_changes M bits p k w hw hk cap c hc hcI.toEdgeReady
    hcI.1.2.1 hcI.1.2.2.1 hcC
  obtain ⟨hzBase,hz21,hz23,hz40,hz41,hz92⟩ := hzI
  refine ⟨z,hz,⟨⟨hzBase,by rw [hz19]; decide,hz20,hz21,hz40,hz41,hz92⟩,hz23⟩,?_,?_⟩
  · rw [H,sendCount_append,sendCount_append,sendCount_append]
    change a 50 = v 50+sendCount p first at ha50
    change b 50 = a 50+sendCount p guards at hb50
    change c 50 = b 50+sendCount p ends at hc50
    change z 50 = c 50+sendCount p edges at hz50
    omega
  · have he := haE.seq (hbE.seq_right (hcE.seq hzE))
    simpa only [H,sendRows_append,List.append_assoc,first,guards,ends,edges] using he

end Grid.Closed.Graph
