import Grid.RectReaderGeometry
import Grid.RectReaderRows

/-! Read the complete BookTape from a single bit input. A successful
read has exactly the declared point block and signed records, with
no trailing material. Geometry and sign policy are checked before
returning the header. -/
namespace Grid.RectReader
open Finset ScanDigits BookTape

def pointWidth (m : ℕ) := max 1 (CircuitRun.binarySize m)

@[simp] theorem pointWidth_eq (m : ℕ) : pointWidth m = width m := by
  simp [pointWidth,width]

def read (allow : ℕ → ℕ → Bool) (bits : List Bool) : Option Layout := do
  let (h,payload) ← headersRead bits
  if 0 < h.dimension ∧ 0 < h.cells ∧ h.dimension ≤ h.bound ∧
      h.cells ≤ h.bound ∧ h.terms ≤ h.bound ∧ h.digitWidth = pointWidth h.cells then
    let rows ← skipFixed (h.cells * (h.dimension*h.digitWidth)) payload
    let tail ← rowsRead h.bound h.cells allow h.terms rows
    if tail.isEmpty && rectangleOK h payload then some h else none
  else none

def valid (allow : ℕ → ℕ → Bool) (bits : List Bool) : Bool := (read allow bits).isSome

structure Presentation (allow : ℕ → ℕ → Bool) where
  dimension : ℕ
  bound : ℕ
  cells : ℕ
  sides : Fin dimension → ℤ
  points : Fin cells → Point dimension
  rows : List (RawRow cells)
  positiveDimension : 0 < dimension
  dimensionBound : dimension ≤ bound
  positiveSides : ∀ i, 1 ≤ sides i
  card_eq : (screen sides).card = cells
  cellBound : cells ≤ bound
  termBound : rows.length ≤ bound
  rowSpec : ∀ r ∈ rows, RowOK bound allow r
  contained : ∀ r, points r ∈ screen sides
  distinct : Function.Injective points
  covers : ∀ x ∈ screen sides, ∃ r, points r = x

def Presentation.bits {allow : ℕ → ℕ → Bool} (P : Presentation allow) :=
  tape P.bound P.cells P.points P.rows

def Presentation.layout {allow : ℕ → ℕ → Bool} (P : Presentation allow) : Layout :=
  ⟨P.bound,P.rows.length,P.dimension,P.cells,width P.cells⟩

private theorem covers_of_card {d m : ℕ} (p : Fin m → Point d) (n : Point d)
    (hc : (screen n).card = m) (hp : ∀ r, p r ∈ screen n) (hi : Function.Injective p) :
    ∀ x ∈ screen n, ∃ r, p r = x := by
  let Q := univ.image p
  have hQ : Q = screen n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hp j
    · rw [show Q.card = m by simp [Q,card_image_of_injective _ hi],hc]
  intro x hx
  obtain ⟨r,_,hr⟩ := mem_image.mp (hQ.symm ▸ hx : x ∈ Q)
  exact ⟨r,hr⟩

theorem read_sound {allow : ℕ → ℕ → Bool} {bits : List Bool} {h : Layout}
    (hr : read allow bits = some h) :
    ∃ P : Presentation allow, bits = P.bits ∧ h = P.layout := by
  unfold read at hr
  obtain ⟨⟨a,payload⟩,ha,hr⟩ := Option.bind_eq_some.mp hr
  dsimp only at hr
  split at hr
  · rename_i hbounds
    rcases hbounds with ⟨hd,hm,hdb,hmb,htb,hw⟩
    obtain ⟨rows,hs,hr⟩ := Option.bind_eq_some.mp hr
    obtain ⟨tail,ht,hr⟩ := Option.bind_eq_some.mp hr
    split at hr
    · rename_i hfinal
      have heq : a = h := Option.some.inj hr
      subst h
      simp only [Bool.and_eq_true] at hfinal
      obtain ⟨he,hgeom⟩ := hfinal
      have ht' : tail = [] := by
        cases tail with
        | nil => rfl
        | cons b t => cases he
      subst tail
      obtain ⟨block,hblen,hr⟩ := (skipFixed_exact _ _ _).mp hs
      obtain ⟨rs,hlen,hrows,hs⟩ := (rowsRead_exact hmb allow _ _ _).mp ht
      obtain ⟨hn,hc,hi,hp⟩ := rectangle_sound a payload hm hgeom
      let p := decodedPoints a payload
      let n := rectangleSides a payload
      let P : Presentation allow :=
        ⟨a.dimension,a.bound,a.cells,n,p,rs,hd,hdb,hn,hc,hmb,hlen.symm ▸ htb,hrows,hp,hi,
          covers_of_card p n hc hp hi⟩
      have hw' : a.digitWidth = width a.cells := hw.trans (pointWidth_eq a.cells)
      have hb : pointBits a.cells p = block := by
        dsimp only [p]
        rw [hr]
        exact decoded_pointBits a block rows hw' hblen
      refine ⟨P,?_,?_⟩
      · rw [(headersRead_exact bits a payload).mp ha,hr,hs]
        simp only [Presentation.bits,P,tape,hb,hlen,hw',List.append_nil,List.append_assoc]
      · cases a
        simp_all only [Presentation.layout,P]
    · contradiction
  · contradiction

theorem read_printed {allow : ℕ → ℕ → Bool} (P : Presentation allow) :
    read allow P.bits = some P.layout := by
  let a := P.layout
  let r := rowTape (referenceWidth P.bound) P.rows
  let s := pointBits P.cells P.points
  have hm : 0 < P.cells := by
    rw [← P.card_eq]
    exact card_pos.mpr ⟨P.sides,mem_screen.mpr fun i => ⟨P.positiveSides i,le_rfl⟩⟩
  have hh : headersRead P.bits = some (a,s++r) := by
    exact (headersRead_exact _ _ _).mpr (by simp [Presentation.bits,a,Presentation.layout,tape,s,r,List.append_assoc])
  have hb : 0 < a.dimension ∧ 0 < a.cells ∧ a.dimension ≤ a.bound ∧
      a.cells ≤ a.bound ∧ a.terms ≤ a.bound ∧ a.digitWidth = pointWidth a.cells :=
    ⟨P.positiveDimension,hm,P.dimensionBound,P.cellBound,P.termBound,(pointWidth_eq P.cells).symm⟩
  have hs : skipFixed (a.cells*(a.dimension*a.digitWidth)) (s++r) = some r :=
    (skipFixed_exact _ _ _).mpr ⟨s,pointBits_length P.cells P.points,rfl⟩
  have hr : rowsRead a.bound a.cells allow a.terms r = some [] :=
    (rowsRead_exact P.cellBound allow _ _ _).mpr ⟨P.rows,rfl,P.rowSpec,by simp [r]⟩
  have he : decodedPoints a (s++r) = P.points := by
    funext j i
    have H := screen_coordinate_bound P.positiveSides (P.contained j) i
    change (pointValue a (s++r) j.val i.val : ℤ) = P.points j i
    exact pointValue_printed (B:=P.bound) P.points r j i (⟨H.1,P.card_eq ▸ H.2⟩)
  have H := rectangle_complete a (s++r) hm P.sides P.positiveSides P.card_eq
    (he.symm ▸ P.distinct) (he.symm ▸ P.contained) (he.symm ▸ P.covers)
  simp only [read,hh,Bind.bind,Option.bind,if_pos hb,hs,hr,List.isEmpty, Bool.true_and,if_pos H]

theorem valid_exact (allow : ℕ → ℕ → Bool) (bits : List Bool) :
    valid allow bits = true ↔ ∃ P : Presentation allow, bits = P.bits := by
  rw [valid,Option.isSome_iff_exists]
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨P,hP,_⟩ := read_sound hh
    exact ⟨P,hP⟩
  · rintro ⟨P,rfl⟩
    exact ⟨P.layout,read_printed P⟩

end Grid.RectReader
