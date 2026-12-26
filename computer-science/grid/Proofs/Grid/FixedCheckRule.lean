import Grid.FixedCheckPairs

/-! Legal rules, placement matching and the complete table comparison. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

def rule (z : Input) (full : Bool) (a : ℕ) :=
  checkSame z a &&
  ((cells z).all (fun i => !(black z a i && white z a i)) &&
  ((cells z).any (fun i => black z a i || white z a i) &&
  (anyPair z (shift z a) &&
    allPairs z (fun p => (!shift z a p || fits z a p) &&
      (!full || (!fits z a p || shift z a p))))))

def colour (z : Input) (e i : ℕ) (p : Pair) :=
  (cells z).any fun j => delta z (j,i) p && e.testBit j

def hit (z : Input) (a e : ℕ) :=
  anyPair z fun p => shift z a p &&
    (cells z).all (fun i => (!black z a i || colour z e i p) &&
      !(white z a i && colour z e i p))

def body (z : Input) (full : Bool) :=
  decide (records z ≤ Pipeline.little z.2.1) &&
  ((rules z).all (rule z full) &&
    (List.range z.2.2.1.length).all (fun e => bit z.2.2.1 e ==
      (rules z).any (fun a => hit z a e)))

def check (full : Bool) (z : Input) :=
  decide (z.2.2.2.length = records z * strideOf z) &&
  (decide (records z ≤ z.2.2.1.length) && body z full)

variable {z : α → Input} {a e i : α → ℕ} {p : α → Pair}

theorem rule_code (full : Bool) (hz : Realized z) (ha : Realized a) :
    Realized (fun x => rule (z x) full (a x)) := by
  have hb : Realized (fun t : α × ℕ => black (z t.1) (a t.1) t.2) :=
    black_code (hz.comp fst) (ha.comp fst) snd
  have hw : Realized (fun t : α × ℕ => white (z t.1) (a t.1) t.2) :=
    white_code (hz.comp fst) (ha.comp fst) snd
  have hs : Realized (fun t : α × Pair => shift (z t.1) (a t.1) t.2) :=
    shift_code (hz.comp fst) (ha.comp fst) snd
  have hf : Realized (fun t : α × Pair => fits (z t.1) (a t.1) t.2) :=
    fits_code (hz.comp fst) (ha.comp fst) snd
  have hr := pairs_code hz ((hs.not.or hf).and ((const (!full)).or (hf.not.or hs)))
  exact (agree_code hz ha).and (((cells_code hz).all (hb.and hw).not).and
    (((cells_code hz).any (hb.or hw)).and ((anyPair_code hz hs).and hr)))

theorem colour_code (hz : Realized z) (he : Realized e) (hi : Realized i) (hp : Realized p) :
    Realized (fun x => colour (z x) (e x) (i x) (p x)) :=
  (cells_code hz).any ((delta_code (hz.comp fst) (snd.pair (hi.comp fst)) (hp.comp fst)).and
    ((he.comp fst).testBit snd))

theorem hit_code (hz : Realized z) (ha : Realized a) (he : Realized e) :
    Realized (fun x => hit (z x) (a x) (e x)) := by
  have hc : Realized (fun t : (α × Pair) × ℕ => colour (z t.1.1) (e t.1.1) t.2 t.1.2) :=
    colour_code (hz.comp fst.left) (he.comp fst.left) snd fst.right
  have hb : Realized (fun t : (α × Pair) × ℕ => black (z t.1.1) (a t.1.1) t.2) :=
    black_code (hz.comp fst.left) (ha.comp fst.left) snd
  have hw : Realized (fun t : (α × Pair) × ℕ => white (z t.1.1) (a t.1.1) t.2) :=
    white_code (hz.comp fst.left) (ha.comp fst.left) snd
  have hu := (cells_code (hz.comp fst)).all ((hb.not.or hc).and (hw.and hc).not)
  exact anyPair_code hz ((shift_code (hz.comp fst) (ha.comp fst) snd).and hu)

theorem body_code (full : Bool) (hz : Realized z) :
    Realized (fun x => body (z x) full) := by
  have hs : Realized (fun t : (α × ℕ) × ℕ => hit (z t.1.1) t.2 t.1.2) :=
    hit_code (hz.comp fst.left) snd fst.right
  have h := same_code (bit_code (hz.comp fst).right.right.left snd)
    ((rules_code (hz.comp fst)).any hs)
  exact ((count_code hz).le hz.right.left.little).and
    (((rules_code hz).all (rule_code full (hz.comp fst) snd)).and
      (hz.right.right.left.rangeLen.all h))

theorem check_code (full : Bool) : Realized (check full) :=
  (snd.right.right.len.eqNum ((count_code ident).mul (stride_code ident))).and
    (((count_code ident).le snd.right.left.len).and (body_code full ident))

end Grid.FixedCheck
