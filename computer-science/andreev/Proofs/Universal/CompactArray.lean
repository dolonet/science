import CompactField

namespace Andreev.Bit.Compact

open DG29.TraceControls

variable {F : Type} [Field F] [Algebra Bit F] {m s d : ℕ}
    (e : BitFrame F m) (big : 2*s < 2^d) (space : d+12 ≤ m)
    (h : 22 * packSlots d + 5 ≤ m)

/-- Probe all candidate indices on a single second reading. The particular
site being tested is selected by the subsequent lookup in controls. -/
noncomputable def probes (s : ℕ) (w : F) : Tap s d → Bit :=
  fun i => e.coord w (index h (dest s d i).2)

def test : PackPoint s d → F → F → Prop
  | .inl _, v, w => (v = 0 ∨ v = 1) ∧ w = 0
  | .inr (.inl a), v, w => e.recordField (unpackRecord e h v) = v ∧
      SiteRule big a (unpackRecord e h v) (controls (probes e h s w) a)
  | .inr (.inr _), v, _ => v = 0

def ok (f : PackPoint s d → F) (u : Tap s d → Bit) : Prop :=
  Canonical e h f ∧ ∀ a, SiteRule big a (blockRecords e h f a) (controls u a)

theorem read_offset (w : PackPoint s d → F) (a : PackSite d) (u : Tap s d → Bit) :
    controls (probes e h s (w (blockPoint s d a)) + u) a =
      controls (projected e h w + u) a := by
  apply congrArg (expand a)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [fill,truthBit_iff]
  apply exists_congr
  intro j
  apply and_congr_right
  intro he
  simp only [bools,Pi.add_apply,probes,projected,he]

theorem read_local (w : PackPoint s d → F) (a : PackSite d) :
    controls (probes e h s (w (blockPoint s d a))) a =
      controls (projected e h w) a := by
  simpa only [add_zero] using read_offset e h w a 0

theorem local_iff (f w : PackPoint s d → F) (hw : ∀ i, w (.inl i) = 0) :
    (∀ i, test e big h i (f i) (w i)) ↔ ok e big h f (projected e h w) := by
  constructor
  · intro H
    refine ⟨⟨fun i => (H (.inl i)).1, fun a => (H (.inr (.inl a))).1,
      fun i => H (.inr (.inr i))⟩,fun a => ?_⟩
    rw [← read_local]
    exact (H (.inr (.inl a))).2
  · rintro ⟨⟨input,block,check⟩,pass⟩ (i | a | i)
    · exact ⟨input i,hw i⟩
    · have hp := pass a
      rw [← read_local] at hp
      exact ⟨block a,hp⟩
    · exact check i

variable [CharP F 2] [DecidableEq F]

def fits (u : Tap s d → Bit) (f : PackPoint s d → F) : Prop :=
  ok e big h f (projected e h (e.reads (e.embed big space) f) + u)

theorem fits_pack (u : Tap s d → Bit) (x : Fin s → Bool) (z : Records d) :
    fits e big space h u (e.packArray x z) ↔
      z = runRecords (controls u) x ∧ accepts big (bools u) x := by
  rw [fits,ok,and_iff_right (canonical_pack e h x z),blockRecords_pack e h]
  simp only [controls,shifted,local_tests]
  rfl

/-- Repacking an arbitrary passing array recovers that very array. -/
theorem fits_iff (u : Tap s d → Bit) (f : PackPoint s d → F) :
    fits e big space h u f ↔
      e.packArray (dataBits f) (runRecords (controls u) (dataBits f)) = f ∧
        accepts big (bools u) (dataBits f) := by
  constructor
  · intro pass
    have eq := (canonical_iff e h f).mp pass.1
    have p := (fits_pack e big space h u (dataBits f) (blockRecords e h f)).mp
      (by rw [eq]; exact pass)
    exact ⟨by rw [← p.1]; exact eq,p.2⟩
  · rintro ⟨eq,hx⟩
    exact eq ▸ (fits_pack e big space h u (dataBits f)
      (runRecords (controls u) (dataBits f))).mpr ⟨rfl,hx⟩

theorem bijection (u : Tap s d → Bit) :
    ∃ g : {f // fits e big space h u f} ≃ {x // accepts big (bools u) x},
      (∀ f, (g f).val = dataBits f.val) ∧
      (∀ x, (g.symm x).val = e.packArray x.val (runRecords (controls u) x.val)) := by
  let g : {f // fits e big space h u f} ≃ {x // accepts big (bools u) x} :=
    { toFun := fun f => ⟨_, ((fits_iff e big space h u f.val).mp f.property).2⟩
      invFun := fun x => ⟨_, (fits_pack e big space h u x.val
        (runRecords (controls u) x.val)).mpr ⟨rfl,x.property⟩⟩
      left_inv := fun f => Subtype.ext ((fits_iff e big space h u f.val).mp f.property).1
      right_inv := fun x => Subtype.ext (e.dataBits_pack x.val (runRecords (controls u) x.val)) }
  exact ⟨g,fun _ => rfl,fun _ => rfl⟩

#print axioms read_offset
#print axioms read_local
#print axioms local_iff
#print axioms fits_pack
#print axioms fits_iff
#print axioms bijection

end Andreev.Bit.Compact
