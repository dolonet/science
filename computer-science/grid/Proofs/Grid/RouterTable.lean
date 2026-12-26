import Grid.RouterCode

/-! Interleave the two endpoints in the low-order bits of the table index.
An image with both endpoints set has index 4j+3. -/
namespace Grid.Routing.Table
open Grid.Complexity Grid.Complexity.Projection Expr

def index : (m : ℕ) → Image m → ℕ
  | 0,_ => 0
  | 1,a => flag (a 0)
  | m+2,a => 4*index m (inside a) + (2*flag (a 0)+flag (a (Fin.last (m+1))))

theorem index_lt : ∀ (m : ℕ) (a : Image m), index m a < 2^m
  | 0,_ => by simp [index]
  | 1,a => by rw [index,pow_one]; exact flag_lt _
  | m+2,a => by
    have := index_lt m (inside a)
    have := flag_lt (a 0)
    have := flag_lt (a (Fin.last (m+1)))
    rw [index,pow_add]
    omega

theorem flag_inj : Function.Injective flag := by
  intro b c; cases b <;> cases c <;> decide

theorem index_inj : ∀ m : ℕ, Function.Injective (index m)
  | 0 => by intro a b _; funext i; exact Fin.elim0 i
  | 1 => by
    intro a b h
    rw [index,index] at h
    funext i
    rw [Subsingleton.elim i (0:Fin 1)]
    exact flag_inj h
  | m+2 => by
    intro a b h
    rw [index,index] at h
    have bound (p q : Bool) : 2*flag p + flag q < 4 :=
      by have := flag_lt p; have := flag_lt q; omega
    obtain ⟨he,h'⟩ := flatten (bound _ _) (bound _ _) h
    obtain ⟨hl,hr⟩ := flatten (flag_lt _) (flag_lt _) h'
    have hm := index_inj m he
    exact funext (allCells (P:=fun i => a i = b i) (flag_inj hl) (flag_inj hr)
      (fun i => congrFun hm i))

def address (s : Shape) : TablePort s → ℕ
  | .inl a => index s.1 a
  | .inr i => 2^s.1 + i.val

theorem address_inj (s : Shape) : Function.Injective (address s) := by
  rintro (a|i) (b|j) he <;> simp only [address] at he
  · rw [index_inj _ he]
  · have := index_lt _ a; omega
  · have := index_lt _ b; omega
  · rw [Fin.ext (Nat.add_left_cancel he)]

theorem address_lt (s : Shape) (p : TablePort s) : address s p < 2^s.1+s.2 := by
  rcases p with a|i
  · exact (index_lt _ a).trans_le (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left i.isLt _

theorem address_exact (s : Shape) :
    Finset.univ.image (address s) = Finset.range (2^s.1+s.2) := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr (fun p _ => Finset.mem_range.mpr (address_lt s p))
  · rw [Finset.card_image_of_injective _ (address_inj s),Finset.card_univ,Finset.card_range,
      Fintype.card_sum,table_card,Fintype.card_fin]

def feed (s : Shape) (p : TablePort (enlarge s)) : Input :=
  ⟨2^s.1,s.2,address (enlarge s) p,0,0,0⟩

def row := reg .row
def block := product (.lit 4) (.reg .m)
def program := branch (lt row block)
  (branch (Expr.eq (binary .mod row (.lit 4)) (.lit 3))
    (sum (.lit 2) (binary .div row (.lit 4))) (.lit 0))
  (sum (.lit 2) (sum (.reg .m) (diff row block)))

theorem correct (s : Shape) (p : TablePort (enlarge s)) :
    eval (feed s p) program = code (address s) (tableRoute s p) := by
  have he : eval (feed s p) row = address (enlarge s) p := rfl
  have hb : eval (feed s p) block = 4*2^s.1 := rfl
  rw [program,branch_lt,he,hb]
  rcases p with a|i
  · have ha : address (enlarge s) (.inl a) < 4*2^s.1 := by
      rw [address,show 4*2^s.1 = 2^(s.1+2) by rw [pow_add,mul_comm];rfl]
      exact index_lt _ _
    rw [if_pos ha,branch_eq,tableRoute]
    let j := index s.1 (inside a)
    let k := 2*flag (a (0 : Fin (s.1+2)))+flag (a (Fin.last (s.1+1)))
    have e : address (enlarge s) (.inl a) = 4*j+k := by
      dsimp only [address,enlarge]
      rw [index]
    have hm : eval (feed s (.inl a)) (binary .mod row (.lit 4)) = (4*j+k)%4 := by
      change address (enlarge s) (.inl a) % 4 = _; rw [e]
    have hd : eval (feed s (.inl a)) (sum (.lit 2) (binary .div row (.lit 4))) =
        2+(4*j+k)/4 := by
      change 2 + address (enlarge s) (.inl a)/4 = _; rw [e]
    rw [hm,hd]
    have eq : eval (feed s (.inl a)) (.lit 3) = 3 := rfl
    have eq' : eval (feed s (.inl a)) (.lit 0) = 0 := rfl
    rw [eq,eq']
    dsimp only [k]
    cases a (0 : Fin (s.1+2)) <;> cases a (Fin.last (s.1+1)) <;>
      simp only [flag,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true,
        code,address] <;> split <;> dsimp only [j] at * <;> omega
  · have e : address (enlarge s) (.inr i) = 4*2^s.1+i.val := by
      simp only [address,enlarge,pow_add]; rw [mul_comm];rfl
    rw [e,if_neg (by omega),tableRoute]
    change 2+(2^s.1+(address (enlarge s) (.inr i) - 4*2^s.1)) = 2+(2^s.1+i.val)
    rw [e,Nat.add_sub_cancel_left]

end Grid.Routing.Table
