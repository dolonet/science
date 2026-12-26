import Grid.FixedGreedyApprox

namespace Grid.FixedGreedy
open BudgetVerify Verifier Verifier.Loop FixedCheck GreedyCover
variable (b : Box)
local notation "n₀" => volume b.h
local notation "Ω" => screen b.h
local notation "R" => layout b.sides_positive
local notation "Z" => FixedCheck.load b []

theorem emitted (L : List Tag) (w : Fin L.length → Slot (volume b.h) → Bool)
    (hp : ∀ i, (L.get i).1 = pack (w i)) :
    (L.map Prod.fst).join = printEvidence w := by
  rw [split_records]
  congr 1
  calc
    _ = (List.ofFn L.get).map Prod.fst := by rw [List.ofFn_get]
    _ = _ := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      exact funext hp

set_option maxHeartbeats 600000 in
theorem print_correct (full : Bool) : GreedyRun.PrintedApprox b full (print Z full) := by
  obtain ⟨O,hO,hm,hmem,hcov,hlen,hr⟩ := solution_result b full
  let L := solution Z full
  have hh (i : Fin L.length) := catalogue_record b (hmem (L.get i) (List.get_mem L i.val i.isLt))
  choose w hw using hh
  let e : Evidence (volume b.h) (2^volume b.h) :=
    ⟨L.length,hlen,printEvidence w,printEvidence_length w⟩
  have hd : GreedyRun.decodedRecord b e = fun i => interpret b (w i) := by
    change (R).unpack e.get = _
    have hg : e.get = w := printed_get hlen w
    rw [hg]
    rfl
  have he : readEvidence (volume b.h) (2^volume b.h) (print Z full) = some e := by
    rw [print,emitted b L w (fun i => (hw i).1)]
    exact evidence_read b.cells_positive hlen w
  refine ⟨e,he,?_,?_,O,hO,hm,hr⟩
  · intro i
    rw [hd]
    exact ⟨(hw i).2.1,(hw i).2.2.1⟩
  · intro E
    rw [hcov,hd]
    simp only [List.mem_iff_get]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,hE⟩
      exact ⟨i,(show E ∈ decode b (w i) from (hw i).2.2.2 ▸ hE)⟩
    · rintro ⟨i,hi⟩
      exact ⟨L.get i,⟨i,rfl⟩,by rw [(hw i).2.2.2]; exact hi⟩

end Grid.FixedGreedy
