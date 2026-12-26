import Grid.RouterCode

/-! A fixed program generating every wire of the width-three reduction. -/
namespace Grid.Routing.Clause
open Grid.Complexity Grid.Complexity.Projection ThreeSAT Expr

def feed (s : Shape) (p : Port (expand s)) : Input :=
  ⟨s.1,s.2,p.1.val,slotCode p.2.1,p.2.2.1.val,flag p.2.2.2⟩

def row := reg .row
def slot := reg .slot
def varId := reg .index
def signed := reg .sign
def base := sum (.reg .m) (.reg .k)
def start := sum base (.lit 4)
def offset := diff row start
def number := binary .div offset (.lit 2)
def auxId := sum (sum (.reg .m) number) (.lit 2)

def fixed (x : Expr) (b : Bool) :=
  branch (Expr.eq varId x) (Expr.eq signed (if b then .lit 1 else .lit 0)) (.lit 0)

def fetch (r : Expr) :=
  branch (lt varId (.lit 2)) (.lit 0)
    (branch (lt (diff varId (.lit 2)) (.reg .m))
      (sum (.lit 2) (sum (product (.lit 2)
        (sum (product (.reg .m) (sum (product (.lit 3) number) r))
          (diff varId (.lit 2)))) signed))
      (.lit 0))

def first := branch (Expr.eq slot (.lit 0)) (fixed (.lit 0) true)
  (fixed (sum row (.lit 1)) false)
def second := branch (Expr.eq slot (.lit 0)) (fixed (.lit 0) false)
  (branch (Expr.eq row (sum base (.lit 3))) (fixed (sum base (.lit 2)) false)
    (fixed (.lit 1) true))
def even := branch (Expr.eq slot (.lit 0)) (fixed (.lit 0) false)
  (branch (Expr.eq slot (.lit 1)) (fetch (.lit 0)) (fixed auxId true))
def odd := branch (Expr.eq slot (.lit 0)) (fixed auxId false) (fetch slot)
def program :=
  branch (lt row (sum base (.lit 2))) first
    (branch (lt row start) second
      (branch (Expr.eq (binary .mod offset (.lit 2)) (.lit 1)) odd even))

theorem fixed_eval {s : Shape} {p : Port (expand s)} {x : Expr} {i : Fin (N s.1 s.2)}
    (b : Bool) (hx : eval (feed s p) x = i.val) :
    eval (feed s p) (fixed x b) =
    code (addr s) (symbolRoute s (.inl (i,b)) p.2.2) := by
  rw [fixed,branch_eq,hx]
  rcases p with ⟨r,t,j,d⟩
  have he : decide ((i,b) = (j,d)) = decide (j.val = i.val ∧ d = b) := by
    apply decide_eq_decide.mpr
    simp [Fin.ext_iff,eq_comm]
  simp only [code,symbolRoute,he,feed,varId,signed,Expr.eq,eval,Op.exec,Reg.get]
  by_cases e : j.val = i.val <;> cases b <;> cases d <;> simp [e,flag,eval]

theorem fetch_eval {s : Shape} {p : Port (expand s)} {x : Expr}
    {j : Fin s.2} {r : Slot} (hj : eval (feed s p) number = j.val)
    (hr : eval (feed s p) x = slotCode r) :
    eval (feed s p) (fetch x) =
    code (addr s) (symbolRoute s (.inr (j,r)) p.2.2) := by
  rw [fetch,branch_lt,branch_lt]
  simp only [sum,product,eval,Op.exec,hr,hj]
  simp only [varId,diff,signed,feed,eval,Op.exec,Reg.get,symbolRoute]
  split
  next h =>
    rw [dif_neg (by omega)]
    rfl
  next h =>
    split
    next h' =>
      rw [dif_pos ⟨by omega,h'⟩]
      change (p.1.val - (s.1+s.2+4))/2 = j.val at hj
      simp only [code,addr,← hj]
      rfl
    next h' =>
      rw [dif_neg (by omega)]
      rfl


theorem correct (s : Shape) (p : Port (expand s)) :
    eval (feed s p) program = code (addr s) (clauseRoute s p) := by
  have ha : eval (feed s p) row = p.1.val := rfl
  have hb : eval (feed s p) (sum base (.lit 2)) = s.1+s.2+2 := rfl
  have hc : eval (feed s p) start = s.1+s.2+4 := rfl
  have hd : eval (feed s p) (sum base (.lit 3)) = s.1+s.2+3 := rfl
  have he : eval (feed s p) (binary .mod offset (.lit 2)) = (p.1.val-(s.1+s.2+4))%2 := rfl
  have hi : eval (feed s p) (.lit 1) = 1 := rfl
  rw [program,branch_lt,branch_lt,ha,hb,hc,clauseRoute,sourceIndex]

  have hs : eval (feed s p) slot = slotCode p.2.1 := rfl
  have hz : eval (feed s p) (.lit 0) = 0 := rfl
  split
  next h =>
    rw [first,branch_eq,hs,hz]
    rcases p with ⟨i,(_|(_|_)),l⟩ <;> simp [link,slotCode] <;> exact fixed_eval _ rfl
  next h =>
    split
    next h' =>
      rw [second,branch_eq,branch_eq,ha,hd,hs,hz]
      by_cases hj : p.1.val = s.1+s.2+3
      · rw [if_pos hj,decide_eq_true hj]
        rcases p with ⟨i,(_|(_|_)),l⟩ <;> simp [link,slotCode] <;> exact fixed_eval _ rfl
      · rw [if_neg hj,decide_eq_false hj]
        rcases p with ⟨i,(_|(_|_)),l⟩ <;> simp [link,slotCode] <;> exact fixed_eval _ rfl
    next h' =>
      rw [branch_eq,he,hi]
      split
      next hpar =>
        rw [decide_eq_true hpar,odd,branch_eq,hs,hz]
        rcases p with ⟨i,(_|(_|_)),l⟩ <;> simp [link,slotCode]
        · exact fixed_eval _ rfl
        · exact fetch_eval rfl rfl
        · exact fetch_eval rfl rfl
      next hpar =>
        rw [decide_eq_false hpar,even,branch_eq,branch_eq,hs,hz,hi]
        rcases p with ⟨i,(_|(_|_)),l⟩ <;> simp [link,slotCode]
        · exact fixed_eval _ rfl
        · exact fetch_eval rfl rfl
        · exact fixed_eval _ rfl

end Grid.Routing.Clause
