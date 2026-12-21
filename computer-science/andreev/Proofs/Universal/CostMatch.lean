import CostTranslate

namespace Andreev.Cost.Catalogue

open DG285.ProgramCost Andreev.Bit Andreev.Projection

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {s b k B : ℕ} (t : Catalogue K k s b B)

noncomputable def setting (u : Input b) : Program t.positions :=
  fun z => scalarBit (u (t.slot.symm z))

private theorem fixed_row (u : Input b) (z : K) (hz : z ∉ t.positions) (y : K) :
    y ∈ t.asTable.fixedAllowed z ↔ (t.read u).matrix z y = true := by
  change (t.read offSetting).matrix z y = true ↔ _
  rw [t.fixed _ u z (fun j hj => hz ((t.mem_positions _).mpr ⟨j,hj⟩))]

private theorem matrix_fit (u : Input b) (f : BoundedPolynomial K k) :
    (∀ z, (t.read u).matrix z (f.val.eval z) = true) ↔
      (∀ z ∉ t.positions, f.val.eval z ∈ t.asTable.fixedAllowed z) ∧
      (∀ z : t.positions, f.val.eval (z:K) ∈ t.asTable.switchAvailable z ∧
        t.asTable.label z (f.val.eval (z:K)) = t.setting u z) := by
  have onSwitch (z : t.positions) :
      f.val.eval (z:K) ∈ t.asTable.switchAvailable z ∧
        t.asTable.label z (f.val.eval (z:K)) = t.setting u z ↔
          (t.read u).matrix z.val (f.val.eval z.val) = true := by
    unfold setting
    rw [t.list_iff, ← t.control u, t.slot_value]
  constructor
  · intro h
    exact ⟨fun z hz => (t.fixed_row u z hz _).mpr (h z), fun z => (onSwitch z).mpr (h _)⟩
  · intro h z
    by_cases hz : z ∈ t.positions
    · exact (onSwitch ⟨z,hz⟩).mp (h.2 _)
    · exact (t.fixed_row u z hz _).mp (h.1 z hz)

private theorem data_read (u : Input b) (x : Input s)
    (f : {p : BoundedPolynomial K k // ∀ z, (t.read u).matrix z (p.val.eval z) = true}) :
    (∀ i, f.val.val.eval (t.asTable.dataAddress i) ∈ t.asTable.dataList i (x i)) ↔
      ((t.read u).equiv f).val = x := by
  change (∀ i, f.val.val.eval ((t.read offSetting).address i) ∈
    (t.read offSetting).symbols i (x i)) ↔ _
  rw [t.address offSetting u, t.labels offSetting u]
  refine ⟨?_,fun e => by rw [← e]; exact (t.read u).reads f⟩
  intro h
  funext i
  have ha := (t.read u).reads f i
  have hb := h i
  have hd := Finset.disjoint_left.mp ((t.read u).disjoint i)
  cases e : ((t.read u).equiv f).val i <;> cases a : x i <;> try rfl
  · rw [e] at ha
    rw [a] at hb
    exact (hd ha hb).elim
  · rw [e] at ha
    rw [a] at hb
    exact (hd hb ha).elim

theorem accepts_iff (u : Input b) (x : Input s) :
    Accepts t.asTable k (t.setting u) x ↔ t.pred u x := by
  constructor
  · rintro ⟨p,hp⟩
    let f : {p : BoundedPolynomial K k // ∀ z, (t.read u).matrix z (p.val.eval z) = true} :=
      ⟨p,(t.matrix_fit u p).mpr ⟨hp.1,hp.2.2⟩⟩
    have he := (t.data_read u x f).mp hp.2.1
    exact he ▸ ((t.read u).equiv f).property
  · intro hx
    let f := (t.read u).equiv.symm ⟨x,hx⟩
    have hm := (t.matrix_fit u f.val).mp f.property
    exact ⟨f.val,hm.1,(t.data_read u x f).mpr (by simp [f]),hm.2⟩

theorem universal : Universal t.asTable k := by
  intro n g c hg hn
  obtain ⟨u,h⟩ := t.realizes c hg hn
  exact ⟨t.setting u,fun x => (t.accepts_iff u x).trans (h x)⟩

#print axioms accepts_iff
theorem unique_readout : UniqueReadout t.asTable k := by
  intro u x
  let v : Input b := fun j => scalarBit.symm (u (t.slot j))
  have eq : u = t.setting v := by
    funext z
    simp [setting,v]
  rw [eq]
  intro f g hf hg
  let carrier := {p : BoundedPolynomial K k // ∀ z, (t.read v).matrix z (p.val.eval z) = true}
  let a : carrier := ⟨f,(t.matrix_fit v f).mpr ⟨hf.1,hf.2.2⟩⟩
  let d : carrier := ⟨g,(t.matrix_fit v g).mpr ⟨hg.1,hg.2.2⟩⟩
  have ea := (t.data_read v x a).mp hf.2.1
  have ed := (t.data_read v x d).mp hg.2.1
  have same : a = d := (t.read v).equiv.injective (Subtype.ext (ea.trans ed.symm))
  exact congrArg Subtype.val same

theorem covering (h : ∀ j y, y ∈ t.lists j false ∨ y ∈ t.lists j true) :
    Covering t.asTable :=
  fun z y => Finset.mem_union.mpr (h (t.slot.symm z) y)

#print axioms unique_readout
#print axioms covering

#print axioms universal

end Andreev.Cost.Catalogue
