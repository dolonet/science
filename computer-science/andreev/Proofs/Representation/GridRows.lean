import Plane
import Components
import Interp
import BothLines

/-! The retained grid tests. The cells compare only one row bit and one
column record. The selected lines will force consistency across cells. -/
namespace DG285.Plane
open Grid Polynomial Andreev
open scoped Classical
noncomputable section

def options : Grid.Node n j → Bool × Bool → Grid.Record
  | .input _, x => ⟨false,false,x.1⟩
  | .constant b, _ => ⟨false,false,b⟩
  | .unary _ op, x => ⟨x.1,false,op x.1⟩
  | .binary _ _ op, x => ⟨x.1,x.2,op x.1 x.2⟩

theorem options_complete {node : Grid.Node n j} {r : Grid.Record}
    (h : Legal node r) : ∃ x, options node x = r := by
  rcases r with ⟨l,r,v⟩
  cases node with
  | input a =>
    change l = false ∧ r = false at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨(v,false),rfl⟩
  | constant b =>
    change l = false ∧ r = false ∧ v = b at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨(false,false),rfl⟩
  | unary p op =>
    change r = false ∧ v = op l at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨(l,false),rfl⟩
  | binary p q op =>
    change v = op l r at h
    subst v
    exact ⟨(l,r),rfl⟩

structure Scheme (F : Type) (s : ℕ) where
  A : Fin s ↪ F
  B : Fin s ↪ F
  bit : Bool ↪ F
  enc : Grid.Record ↪ F

variable {F K : Type} [Field F] [Fintype F] [Field K] {s n : ℕ}
    (t : Tower F K) (z : Scheme F s) (c : Grid.Circuit n s)

def PairTest (a b u v : F) : Prop :=
  (∀ i, a = z.A i → ∃ x, u = z.bit x) ∧
  (∀ j, b = z.B j → ∃ r, Legal (c.node j) r ∧ v = z.enc r) ∧
  (∀ i j, a = z.A i → b = z.B j → ∀ x r, u = z.bit x → v = z.enc r →
    (i = j → Legal (c.node j) r ∧ x = r.result) ∧
    Compare j i x r (c.node j) ∧
    (i = c.output → j = c.outputColumn → x = true))

def addr : F × F ↪ K := ⟨fun w => t.pt w.1 w.2, t.pt_inj⟩

def rows := Finset.univ.map (addr t)

def lists (x : K) : Set K :=
  {y | ∃ a b u v, x = t.pt a b ∧ y = t.pair u v ∧ PairTest z c a b u v}

def D (F : Type) [Fintype F] (s : ℕ) := Fintype.card F * (s-1)

abbrev Polys := {p : K[X] // Old (rows t) (lists t z c) (D F s) p}

def Represents (p : K[X]) (g : Layout s) : Prop :=
  ∃ f h, t.Fits p f h ∧
    (∀ i b, f (z.A i) b = z.bit (g.row i)) ∧
    (∀ j a, h a (z.B j) = z.enc (g.record j))

theorem pt_mem (a b : F) : t.pt a b ∈ rows t :=
  Finset.mem_map.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩

theorem forward (hs : 0 < s) (g : Valid c) :
    ∃ p : Polys t z c, Represents t z p.val g.val := by
  obtain ⟨p,f,h,hp,hfit,hrow,hcol⟩ := t.interpolate hs z.A z.B
    (fun i => z.bit (g.val.row i)) (fun j => z.enc (g.val.record j))
  refine ⟨⟨p,hp,?_⟩, f,h,hfit,hrow,hcol⟩
  intro x hx
  obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_map.mp hx
  refine ⟨a,b,f a b,h a b,rfl,hfit a b,?_,?_,?_⟩
  · intro i ha
    subst a
    exact ⟨_,hrow i b⟩
  · intro j hb
    subst b
    exact ⟨_,((g.property j j).1 rfl).1,hcol j a⟩
  · intro i j ha hb w r hw hr
    subst a; subst b
    have ew := z.bit.injective (hw.symm.trans (hrow i (z.B j)))
    have er := z.enc.injective (hr.symm.trans (hcol j (z.A i)))
    subst w; subst r
    exact g.property i j

theorem split_values (p : Polys t z c) :
    ∃ f h, t.Fits p.val f h ∧ ∀ a b, PairTest z c a b (f a b) (h a b) := by
  have step (a b : F) : ∃ u v,
      p.val.eval (t.pt a b) = t.pair u v ∧ PairTest z c a b u v := by
    obtain ⟨a',b',u,v,he,he',hh⟩ := p.property.2 _ (pt_mem t a b)
    have heq : (a,b) = (a',b') := t.pt_inj he
    cases heq
    exact ⟨u,v,he',hh⟩
  choose f h hh using step
  exact ⟨f,h,fun a b => (hh a b).1,fun a b => (hh a b).2⟩

/-- Every passing polynomial gives a single grid. The tests themselves
never require two cells to make compatible choices. -/
theorem backward (hs : 0 < s) (big : 8*(s-1) < Fintype.card F)
    (p : Polys t z c) : ∃ g : Valid c, Represents t z p.val g.val := by
  obtain ⟨f,h,hfit,ht⟩ := split_values t z c p
  obtain ⟨U,V,hU,hV,hu,hv⟩ := t.components p.val f h hfit
  have hsp : s ≤ Fintype.card F := by omega
  have row (i : Fin s) : ∃ x, ∀ b, f (z.A i) b = z.bit x := by
    obtain ⟨x,hx⟩ := (ht (z.A i) 0).1 i rfl
    let vals := Finset.univ.map z.bit
    have hc : vals.card ≤ 4 := by simp [vals]
    have hm (b : F) : f (z.A i) b ∈ vals := by
      obtain ⟨w,hw⟩ := (ht (z.A i) b).1 i rfl
      exact Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw.symm⟩
    exact ⟨x, fun b => (t.row_constant t.pt_inj hs hsp big U f
      (hU.trans p.property.1) hu (z.A i) vals hc hm b).trans hx⟩
  have col (j : Fin s) : ∃ r, ∀ a, h a (z.B j) = z.enc r := by
    obtain ⟨r,_,hr⟩ := (ht 0 (z.B j)).2.1 j rfl
    let vals := Finset.univ.image (fun w => z.enc (options (c.node j) w))
    have hc : vals.card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    have hm (a : F) : h a (z.B j) ∈ vals := by
      obtain ⟨w,hw,he⟩ := (ht a (z.B j)).2.1 j rfl
      obtain ⟨arg,harg⟩ := options_complete hw
      exact Finset.mem_image.mpr ⟨arg,Finset.mem_univ _, (congrArg z.enc harg).trans he.symm⟩
    exact ⟨r, fun a => (t.col_constant t.pt_inj hs hsp big V h
      (hV.trans p.property.1) hv (z.B j) vals hc hm a).trans hr⟩
  choose x rx using row
  choose r cr using col
  refine ⟨⟨⟨x,r⟩,?_⟩,f,h,hfit,rx,cr⟩
  intro i j
  exact (ht (z.A i) (z.B j)).2.2 i j rfl rfl _ _ (rx i _) (cr j _)

def address : Fin n ↪ K where
  toFun i := t.pt (z.A (c.input i)) (z.B (c.input i))
  inj' := by
    intro i j e
    have pair : (z.A (c.input i),z.B (c.input i)) =
        (z.A (c.input j),z.B (c.input j)) := t.pt_inj e
    have he := z.A.injective (congrArg Prod.fst pair)
    have h := c.input_node i
    rw [he, c.input_node] at h
    cases h
    rfl

def readBit (y : K) : Bool := if ∃ v, y = t.pair (z.bit true) v then true else false

theorem readBit_correct (x : Bool) (v : F) : readBit t z (t.pair (z.bit x) v) = x := by
  cases x
  · have hn : ¬ ∃ w, t.pair (z.bit false) v = t.pair (z.bit true) w := by
      rintro ⟨w,hw⟩
      have e : (z.bit false,v) = (z.bit true,w) := t.pair_inj hw
      exact Bool.false_ne_true (z.bit.injective (congrArg Prod.fst e))
    exact if_neg hn
  · exact if_pos ⟨v,rfl⟩

theorem read_data {p : K[X]} {g : Valid c} (hp : Represents t z p g.val) (i : Fin n) :
    readBit t z (p.eval (address t z c i)) = read c g i := by
  obtain ⟨f,h,hfit,hrow,_⟩ := hp
  change readBit t z (p.eval (t.pt (z.A (c.input i)) (z.B (c.input i)))) = _
  rw [hfit, hrow, readBit_correct]
  rfl

theorem grid_unique {p : K[X]} {g g' : Valid c} (hp : Represents t z p g.val)
    (hp' : Represents t z p g'.val) : g = g' := by
  apply (solutions c).injective
  apply Subtype.ext
  rw [solutions_read,solutions_read]
  funext i
  exact (read_data t z c hp i).symm.trans (read_data t z c hp' i)

theorem poly_unique (hs : 0 < s) {g : Layout s} {p q : Polys t z c}
    (hp : Represents t z p.val g) (hq : Represents t z q.val g) : p = q := by
  obtain ⟨f,h,hfit,r1,c1⟩ := hp
  obtain ⟨f',h',hfit',r2,c2⟩ := hq
  exact Subtype.ext (t.fits_unique hs z.A z.B p.property.1 q.property.1 hfit hfit'
    (fun i b => (r1 i b).trans (r2 i b).symm)
    (fun j a => (c1 j a).trans (c2 j a).symm))

def raw (hs : 0 < s) (big : 8*(s-1) < Fintype.card F) :
    Bridge.Raw K (Fin n) (Valid c) (D F s) (read c) := by
  let encode := fun g => Classical.choose (forward t z c hs g)
  let decode := fun p => Classical.choose (backward t z c hs big p)
  have he (g) : Represents t z (encode g).val g.val :=
    Classical.choose_spec (forward t z c hs g)
  have hd (p) : Represents t z p.val (decode p).val :=
    Classical.choose_spec (backward t z c hs big p)
  exact {
    rows := rows t
    lists := lists t z c
    address := address t z c
    retained := fun _ => pt_mem t _ _
    read := fun _ => readBit t z
    decode := {
      toFun := decode
      invFun := encode
      left_inv := fun p => poly_unique t z c hs (he (decode p)) (hd p)
      right_inv := fun g => grid_unique t z c (hd (encode g)) (he g)
    }
    label := fun p i => read_data t z c (hd p) i
  }

theorem rows_card : (rows t).card = Fintype.card F * Fintype.card F := by
  simp [rows]

#print axioms forward
#print axioms backward
#print axioms read_data
#print axioms raw

end
end DG285.Plane
