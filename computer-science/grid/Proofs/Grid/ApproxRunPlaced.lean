import Grid.ApproxRunCodec
import Grid.ApproxRunCost

/-! A placed description of the kind returned by GreedySerial has a
direct serialization on the guarded row. The mask is already within
the window. Forcing both guarded endpoints leaves start zero. -/
namespace Grid.ApproxRun
open Finset Complexity
open Complexity.Row (Point cells idx off rowTable support)

def placedTemplate (m : ℕ) (d : GreedyCover.Description Point) : Template (m+2) :=
  ⟨fun i => decide (idx i.val ∈ d.2.1),fun i => decide (idx i.val ∈ d.1 \ d.2.1),
   fun i => decide (off i.val ∈ d.2.2)⟩

private theorem placed_displacement (m : ℕ) (f : FunctionOn m)
    (d : GreedyCover.Description Point) (hD : d.1 ⊆ cells (m+2))
    (hA : d.2.1 ⊆ d.1) (hv : Valid (cells (m+2)) d.2.1 (d.1 \ d.2.1) d.2.2)
    (hs : ∀ E ⊆ cells (m+2), Grid.Search d.2.1 (d.1 \ d.2.1) d.2.2 E → E ∈ rowTable (guarded f))
    (z : Point) (hz : z ∈ d.2.2) :
    z = 0 ∧ idx 0 ∈ d.2.1 ∧ idx (m+1) ∈ d.2.1 := by
  let U := shift d.2.1 z
  have hU : U ⊆ cells (m+2) :=
    (shift_subset (subset_union_left ..) z).trans (hv.fits _ hz)
  have he : Grid.Search d.2.1 (d.1 \ d.2.1) d.2.2 U :=
    ⟨z,hz,Subset.rfl,(shift_disjoint hv.sep z).symm⟩
  obtain ⟨x,hx,hxU⟩ := Row.mem_rowTable.mp (hs U hU he)
  have hl : idx 0 ∈ U := by
    rw [← hxU]
    exact (Row.index_support x (0 : Fin (m+2))).mpr hx.1.1
  have hr : idx (m+1) ∈ U := by
    rw [← hxU]
    exact (Row.index_support x (Fin.last (m+1))).mpr hx.1.2
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hl
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hr
  have haI := (mem_screen.mp (hD (hA ha))) ()
  have hbI := (mem_screen.mp (hD (hA hb))) ()
  change 1 ≤ a () ∧ a () ≤ (m+2:ℕ) at haI
  change 1 ≤ b () ∧ b () ≤ (m+2:ℕ) at hbI
  have haZ := congrFun ha' ()
  have hbZ := congrFun hb' ()
  change a () + z () = 1 at haZ
  change b () + z () = (m+1:ℕ) + (1:ℤ) at hbZ
  have hz0 : z = 0 := Row.point_eq (by change z () = 0; omega)
  subst z
  change idx 0 ∈ shift d.2.1 0 at hl
  change idx (m+1) ∈ shift d.2.1 0 at hr
  exact ⟨rfl,by simpa only [shift_zero] using hl,by simpa only [shift_zero] using hr⟩

private theorem placed_marks (m : ℕ) (d : GreedyCover.Description Point)
    (i : Fin (m+2)) (h : idx i.val ∈ d.2.1) :
    (placedTemplate m d).mask i = some true := by
  simp [placedTemplate,Template.mask,h]

private theorem placed_good (m : ℕ) (d : GreedyCover.Description Point)
    (full : Bool) (hz : ∀ z ∈ d.2.2, z = 0 ∧ idx 0 ∈ d.2.1 ∧ idx (m+1) ∈ d.2.1)
    (ht : d.2.2.Nonempty) : (placedTemplate m d).Good full := by
  obtain ⟨v,hv⟩ := ht
  obtain ⟨rfl,hfirst,hlast⟩ := hz v hv
  have hs (i : Fin (m+2)) : (placedTemplate m d).starts i = true ↔ i.val = 0 := by
    simp only [placedTemplate,decide_eq_true_eq]
    constructor
    · intro hi
      apply Row.off_inj
      rw [Row.off_zero]
      exact (hz _ hi).1
    · intro hi
      simpa only [hi,Row.off_zero] using hv
  refine ⟨?_,?_,⟨0,(hs 0).mpr rfl⟩,?_,?_⟩
  · intro j
    simp [placedTemplate,and_left_comm]
  · have hh := placed_marks m d (0 : Fin (m+2)) hfirst
    simp only [Template.pattern,dif_pos (by omega : 0 < m+2)]
    change (placedTemplate m d).mask (0 : Fin (m+2)) ≠ none
    rw [hh]
    decide
  · intro s hs'
    have h0 := (hs s).mp hs'
    intro j _
    simpa only [h0,zero_add] using j.isLt
  · intro _ s hh
    have hc := placed_marks m d (Fin.last (m+1)) hlast
    have hz' := hh (Fin.last (m+1)) (by rw [hc]; decide)
    apply (hs s).mpr
    change s.val+(m+1) < m+2 at hz'
    omega

private theorem placed_accepts (m : ℕ) (d : GreedyCover.Description Point)
    (hD : d.1 ⊆ cells (m+2)) (hA : d.2.1 ⊆ d.1)
    (hz : ∀ z ∈ d.2.2, z = 0) (h0 : (0 : Point) ∈ d.2.2) (x : Image (m+2)) :
    (placedTemplate m d).accepts x ↔ Grid.Search d.2.1 (d.1 \ d.2.1) d.2.2 (support x) := by
  let C : Row.Cube := ⟨d.2.1,d.1 \ d.2.1⟩
  have hc : Row.Consistent (m+2) C := ⟨hA.trans hD,(sdiff_subset ..).trans hD,disjoint_sdiff⟩
  have hm : (placedTemplate m d).mask = Row.readCube (m+2) C := by
    funext j
    simp [placedTemplate,Template.mask,Row.readCube,C]
  have holds : Holds ((placedTemplate m d).mask) x ↔ C.holds (support x) := by
    rw [hm,← Row.cube_iff,Row.cube_read hc]
  have he : Grid.Search d.2.1 (d.1 \ d.2.1) d.2.2 (support x) ↔ C.holds (support x) := by
    constructor
    · rintro ⟨z,hz',h⟩
      rw [hz z hz'] at h
      simpa [C,Matches] using h
    · intro h
      exact ⟨0,h0,by simpa [C,Matches] using h⟩
  rw [he,← holds]
  constructor
  · rintro ⟨s,h,hw⟩
    have hm' : off s.val ∈ d.2.2 := of_decide_eq_true h
    have hzero : s.val = 0 := Row.off_inj ((hz _ hm').trans Row.off_zero.symm)
    have ht (i : Fin (m+2)) :
        (if s.val ≤ i.val then (placedTemplate m d).pattern (i.val-s.val) else none) =
          (placedTemplate m d).mask i := by
      simp only [hzero,zero_le,if_true,Nat.sub_zero,Template.pattern,dif_pos i.isLt]
    simpa only [ht] using hw
  · intro h
    exact ⟨0,by simp [placedTemplate,h0],by simpa [Template.pattern] using h⟩

/-- Conversion preserves each description and its order in a feasible
placed list, including duplicate rules. -/
theorem serialize_placed (T : Truth) (full : Bool) (ds : List (GreedyCover.Description Point))
    (hd : ∀ d ∈ ds, d.1 ⊆ cells (T.arity+2) ∧ d.2.1 ⊆ d.1 ∧
      Valid (cells (T.arity+2)) d.2.1 (d.1 \ d.2.1) d.2.2)
    (hc : ∀ E, E ∈ rowTable (guarded T.meaning) ↔
      ∃ d ∈ ds, E ⊆ cells (T.arity+2) ∧ Grid.Search d.2.1 (d.1 \ d.2.1) d.2.2 E) :
    let ts := ds.map (placedTemplate T.arity)
    readTemplates (T.arity+2) (serialize ts) = some ts ∧
      Feasible (guardTable T) full ts ∧ ts.length = ds.length := by
  let ts := ds.map (placedTemplate T.arity)
  have hs (d : GreedyCover.Description Point) (h : d ∈ ds) :=
    placed_displacement T.arity T.meaning d (hd d h).1 (hd d h).2.1 (hd d h).2.2
      (fun E hE he => (hc E).mpr ⟨d,h,hE,he⟩)
  have he (d : GreedyCover.Description Point) (h : d ∈ ds) (x : Image (T.arity+2)) :
      (placedTemplate T.arity d).accepts x ↔
        Grid.Search d.2.1 (d.1 \ d.2.1) d.2.2 (support x) := by
    have hh := hs d h
    obtain ⟨v,hv⟩ := (hd d h).2.2.active
    have hz := (hh v hv).1
    exact placed_accepts T.arity d (hd d h).1 (hd d h).2.1 (fun z hz' => (hh z hz').1) (hz ▸ hv) x
  refine ⟨readTemplates_written (by omega) ts,⟨?_,?_⟩,List.length_map ..⟩
  · intro a ha
    obtain ⟨d,h,rfl⟩ := List.mem_map.mp ha
    exact placed_good T.arity d full (hs d h) (hd d h).2.2.active
  · intro x
    rw [guard_meaning,← Row.table_support (guarded T.meaning) x,hc]
    constructor
    · rintro ⟨d,hh,_,hx⟩
      exact ⟨placedTemplate T.arity d,List.mem_map.mpr ⟨d,hh,rfl⟩,(he d hh x).mpr hx⟩
    · rintro ⟨a,ha,hx⟩
      obtain ⟨d,hh,rfl⟩ := List.mem_map.mp ha
      exact ⟨d,hh,Row.support_sub x,(he d hh x).mp hx⟩

end Grid.ApproxRun
