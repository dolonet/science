import Grid.FiniteLowerBasic
import Grid.FiniteLowerPack

/-! Pairing preserves the common argument by copying it once, then
invokes both certified programs on separate fixed tracks. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun BudgetRun
variable {α β γ : Type} [a : Data α] [b : Data β] [c : Data γ]
variable {f : α → β} {g : α → γ}

private def room (p : Implementation f) (q : Implementation g) := p.extra+q.extra+5

private theorem ne {f : α → β} {g : α → γ} (p : Implementation f) (q : Implementation g)
    (i j : ℕ) (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :
    (⟨i,by unfold room; omega⟩ : Fin (room p q+2)) ≠ ⟨j,by unfold room; omega⟩ :=
  fun H => hne (congrArg Fin.val H)

private def copyTracks (p : Implementation f) (q : Implementation g) :
    TreeTracks (room p q+2) :=
  ⟨3,0,2,ne p q 3 0 (by decide) (by decide) (by decide),
    ne p q 3 2 (by decide) (by decide) (by decide),
    ne p q 0 2 (by decide) (by decide) (by decide)⟩

private def inP (p : Implementation f) (q : Implementation g) : Fin (p.extra+2) ↪ Fin (room p q+2) :=
  sites p.extra 6 0 4 (by change 0<6; decide) (by change 4<6; decide) (by unfold room; omega)
    (ne p q 0 4 (by decide) (by decide) (by decide))

private def inQ (p : Implementation f) (q : Implementation g) : Fin (q.extra+2) ↪ Fin (room p q+2) :=
  sites q.extra 6 2 5 (by change 2<6; decide) (by change 5<6; decide) (by unfold room; omega)
    (ne p q 2 5 (by decide) (by decide) (by decide))

private abbrev bank (k : ℕ) (h : Head) (out : List Bool) : Ports k := ⟨h,fun _ => [],out⟩

private theorem bank_empty (k : ℕ) (h : Head) (out : List Bool) (i : Fin k) :
    (bank k h out).write i [] = bank k h out := Ports.write_self _ _

private def pairCode (p : Implementation f) (q : Implementation g) : Block (room p q+2) Unit :=
  ((((copyTracks p q).clone.sequence (p.code.embed (inP p q))).sequence
    (q.code.embed (inQ p q))).sequence (Block.pack 4 5 1 3))

private theorem pair_run (p : Implementation f) (q : Implementation g) (x : α) (h : Head) (out : List Bool) :
    ∃ n ≤ 5*(encode a x).length+2+p.factor*(width x+1)^p.exponent+
      q.factor*(width x+1)^q.exponent+4*((encode b (f x)).length+(encode c (g x)).length)+6,
      (pairCode p q).Run n ⟨h,startStack (room p q) a x,out⟩ ()
        ⟨h,endStack (room p q) (.pair b c) (f x,g x),out⟩ := by
  let k := room p q+2
  let s := bank k h out
  have ne02 : (0 : Fin k) ≠ 2 := ne p q 0 2 (by decide) (by decide) (by decide)
  have ne24 : (2 : Fin k) ≠ 4 := ne p q 2 4 (by decide) (by decide) (by decide)
  have ne45 : (4 : Fin k) ≠ 5 := ne p q 4 5 (by decide) (by decide) (by decide)
  have ne15 : (1 : Fin k) ≠ 5 := ne p q 1 5 (by decide) (by decide) (by decide)
  have ne14 : (1 : Fin k) ≠ 4 := ne p q 1 4 (by decide) (by decide) (by decide)
  have ne43 : (4 : Fin k) ≠ 3 := ne p q 4 3 (by decide) (by decide) (by decide)
  have ne53 : (5 : Fin k) ≠ 3 := ne p q 5 3 (by decide) (by decide) (by decide)
  have ne31 : (3 : Fin k) ≠ 1 := ne p q 3 1 (by decide) (by decide) (by decide)
  let X := encode a x
  let Y := encode b (f x)
  let Z := encode c (g x)
  let t := (s.write 0 X).write 2 X
  let u := (s.write 2 X).write 4 Y
  let v := (s.write 4 Y).write 5 Z
  have H := (copyTracks p q).clone_run s X []
  have hb₃ : s.write 3 [] = s := bank_empty k h out 3
  have hb₂ : s.write 2 [] = s := bank_empty k h out 2
  have H' : (s.write 0 X).write 2 [] = s.write 0 X := by
    rw [Ports.write_swap _ (ne02),hb₂]
  simp only [copyTracks,TreeTracks.bank,hb₃,H',List.append_nil] at H
  have H0 : t.stack ((inP p q) 0) = X := by
    simp [inP,t,Ports.stack_write_other _ (ne02)]
  have HE (j : Fin (p.extra+2)) (hj : j ≠ 0) : t.stack ((inP p q) j) = [] := by
    have e₀ : (inP p q) j ≠ 0 := fun h => hj ((inP p q).injective (h.trans (by simp [inP])))
    have e₂ : (inP p q) j ≠ 2 := by
      intro eq
      by_cases hj1 : j = 1
      · subst j
        have E : (4 : Fin k) = 2 := by simpa only [inP,sites_one] using eq
        exact ne24.symm E
      · have E : 6 ≤ ((inP p q) j).val := by unfold inP; exact sites_rest hj hj1
        rw [eq] at E
        exact (by decide : ¬ 6 ≤ 2) E
    simp only [t,Ports.stack_write_other _ e₂,Ports.stack_write_other _ e₀]
  obtain ⟨n,hn,HP⟩ := p.invoke (inP p q) x t H0 HE
  have hP : (t.write ((inP p q) 0) []).write ((inP p q) 1) Y = u := by
    simp only [inP,sites_zero,sites_one,t,u,Ports.write_swap (s.write 0 X) (ne02.symm),
      Ports.write_twice]
    simp [s,bank_empty]
  rw [hP] at HP
  have HQ0 : u.stack ((inQ p q) 0) = X := by
    simp only [inQ,sites_zero,u,Ports.stack_write_other _ (ne24),
      Ports.stack_write_same]
  have HQE (j : Fin (q.extra+2)) (hj : j ≠ 0) : u.stack ((inQ p q) j) = [] := by
    have e₂ : (inQ p q) j ≠ 2 := fun h => hj ((inQ p q).injective (h.trans (by simp [inQ])))
    have e₄ : (inQ p q) j ≠ 4 := by
      intro eq
      by_cases hj1 : j = 1
      · subst j
        have E : (5 : Fin k) = 4 := by simpa only [inQ,sites_one] using eq
        exact ne45.symm E
      · have E : 6 ≤ ((inQ p q) j).val := by unfold inQ; exact sites_rest hj hj1
        rw [eq] at E
        exact (by decide : ¬ 6 ≤ 4) E
    simp only [u,Ports.stack_write_other _ e₄,Ports.stack_write_other _ e₂]
  obtain ⟨m,hm,HQ⟩ := q.invoke (inQ p q) x u HQ0 HQE
  have hQ : (u.write ((inQ p q) 0) []).write ((inQ p q) 1) Z = v := by
    simp only [inQ,sites_zero,sites_one,u,v,Ports.write_swap (s.write 2 X) (ne24.symm),
      Ports.write_twice]
    simp [s,bank_empty]
  rw [hQ] at HQ
  have ht : v.stack 3 = [] := (Ports.stack_write_other _ (ne53.symm) _).trans
    (Ports.stack_write_other _ (ne43.symm) _)
  have HZ := Block.pack_run (i:=4) (j:=5) (dest:=1) (tmp:=3) (ne45)
    (ne14.symm) (ne15.symm)
    (ne43) (ne53)
    (ne31) v ht
  simp only [v,Ports.stack_write_other _ (ne45),Ports.stack_write_same,
    Ports.stack_write_other _ (ne15),
    Ports.stack_write_other _ (ne14),Ports.write_twice] at HZ
  have HH : (s.write 4 Y).write 5 [] = s.write 4 Y := by
    exact Ports.write_swap _ (ne45) _ _ |>.trans
      (congrArg (fun w => w.write 4 Y) (bank_empty k h out 5))
  rw [HH] at HZ
  have HE' : ((s.write 4 Y).write 4 []).write 1 (enclose (Y++Z)++s.stack 1) =
      (⟨h,endStack (room p q) (.pair b c) (f x,g x),out⟩ : Ports k) := by
    simp only [Ports.write_twice]
    rw [show s.write 4 [] = s from bank_empty k h out 4]
    simp only [List.append_nil]
    rfl
  rw [HE'] at HZ
  have E := Block.sequence_run _ _ (Block.sequence_run _ _ (Block.sequence_run _ _ H HP) HQ) HZ
  refine ⟨_,?_,E⟩
  change 5*X.length+2+n+m+(4*(Y.length+Z.length)+6) ≤
    5*X.length+2+p.factor*(width x+1)^p.exponent+q.factor*(width x+1)^q.exponent+4*(Y.length+Z.length)+6
  omega

def Implementation.callTime (p : Implementation f) (n : ℕ) :=
  p.factor*(n+1)^p.exponent

def Implementation.callWidth (p : Implementation f) (n : ℕ) :=
  coefficient a*(n+1)+p.callTime n

theorem Implementation.time_poly (p : Implementation f) : Poly p.callTime :=
  bound_mul (bound_const p.factor) (bound_pow _ (bound_add bound_first (bound_const 1)))

theorem Implementation.width_poly (p : Implementation f) : Poly p.callWidth :=
  bound_add (bound_mul (bound_const (coefficient a)) (bound_add bound_first (bound_const 1))) p.time_poly

theorem Implementation.symbolsBound (p : Implementation f) (x : α) :
    (encode b (f x)).length ≤ coefficient b*p.callWidth (width x) :=
  (upper_length b _).trans (Nat.mul_le_mul_left _ (p.outputSize x))

theorem Implementation.pair (p : Implementation f) (q : Implementation g) :
    Nonempty (Implementation (fun x => (f x,g x))) := by
  let limit (n : ℕ) := 5*(coefficient a*(n+1))+2+p.callTime n+q.callTime n+
    4*(coefficient b*p.callWidth n+coefficient c*q.callWidth n)+6
  have P₀ : Poly (fun n => coefficient a*(n+1)) :=
    bound_mul (bound_const (coefficient a)) (bound_add bound_first (bound_const 1))
  have P₁ := bound_add (bound_mul (bound_const (coefficient b)) p.width_poly)
    (bound_mul (bound_const (coefficient c)) q.width_poly)
  have PP : Poly limit := bound_add (bound_add (bound_add (bound_add (bound_add
    (bound_mul (bound_const 5) P₀) (bound_const 2)) p.time_poly) q.time_poly)
    (bound_mul (bound_const 4) P₁)) (bound_const 6)
  obtain ⟨K,d,hK⟩ := PP
  refine ⟨⟨room p q,pairCode p q,K,d,fun x h out => ?_⟩⟩
  obtain ⟨n,hn,H⟩ := pair_run p q x h out
  have L := Nat.mul_le_mul_left 5 (upper_length a x)
  have H' := Nat.mul_le_mul_left 4 (Nat.add_le_add (p.symbolsBound x) (q.symbolsBound x))
  have ht : n ≤ limit (width x) :=
    hn.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add L le_rfl) le_rfl) le_rfl) H') le_rfl)
  exact ⟨n,ht.trans (by simpa only [Nat.add_zero] using hK (width x) 0),H⟩

end Grid.FiniteLower
