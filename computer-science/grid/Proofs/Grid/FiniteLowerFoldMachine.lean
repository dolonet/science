import Grid.FiniteLowerFoldData
import Grid.FiniteLowerFoldSelect
import Grid.FiniteLowerFoldBound

/-! A physical loop keeps a single serialized state between visits.
Each visit produces a tagged packet. Its true branch moves the new
state to the old input track. Its false branch writes the answer. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun BudgetRun
variable {α β γ : Type} [a : Data α] [b : Data β] [c : Data γ]

private abbrev D := FoldInput α β γ
private abbrev Packet := Bool × FoldInput α β γ × γ

private def flipTag (b : Bool) : Unit ⊕ Unit := if b then .inl () else .inr ()

private def cycleSite (k : ℕ) : Fin (k+2) ↪ Fin (k+5) :=
  sites k 5 0 1 (by change 0<5; decide) (by change 1<5; decide) (by omega)
    (by intro h; have H := congrArg Fin.val h; change (0 : ℕ) = 1 at H; omega)

private def beginVisit (k : ℕ) : Block (k+5) (Unit ⊕ Unit) :=
  (foldSelector k).result flipTag

private def returnVisit (k : ℕ) : Block (k+5) (Option Unit) :=
  (beginVisit k).branch ((Block.moveAll 2 3 0).result (fun _ => none))
    ((Block.moveAll 2 3 1).result (fun _ => some ()))

def visitCode {f : D (α:=α) (β:=β) (γ:=γ) → Packet (α:=α) (β:=β) (γ:=γ)}
    (p : Implementation f) : Block (p.extra+5) (Option Unit) :=
  (p.code.embed (cycleSite p.extra)).sequence (returnVisit p.extra)

private theorem fewTracks (k : ℕ) (i j : ℕ) (hi : i<5) (hj : j<5) (H : i≠j) :
    (⟨i,by omega⟩ : Fin (k+5)) ≠ ⟨j,by omega⟩ :=
  fun h => H (congrArg Fin.val h)

private theorem selectorMove {α β : Type} [a : Data α] [b : Data β]
    (k : ℕ) (flag : Bool) (x : α) (y : β) (h : Head) (out : List Bool) :
    ∃ n ≤ (9*coefficient (.pair .bit (.pair a b))+12)*(width (flag,x,y)+1)+2,
      (returnVisit k).Run n ⟨h,single 1 (encode (.pair .bit (.pair a b)) (flag,x,y)),out⟩
        (if flag then none else some ())
        ⟨h,if flag then single 0 (encode a x) else single 1 (encode b y),out⟩ := by
  obtain ⟨n,hn,H⟩ := foldSelector_run k flag x y h out
  have H' := Block.result_run _ flipTag H
  have hL : (encode (.pair .bit (.pair a b)) (flag,x,y)).length =
      (encode a x).length+(encode b y).length+7 := by
    simp only [encode,enclose_length,List.length_append,List.length_singleton]
    omega
  have hh := upper_length (.pair .bit (.pair a b)) (flag,x,y)
  rw [hL] at hh
  have ne23 : (2 : Fin (k+5)) ≠ 3 := fewTracks k 2 3 (by decide) (by decide) (by decide)
  have ne30 : (3 : Fin (k+5)) ≠ 0 := fewTracks k 3 0 (by decide) (by decide) (by decide)
  have ne20 : (2 : Fin (k+5)) ≠ 0 := fewTracks k 2 0 (by decide) (by decide) (by decide)
  have ne31 : (3 : Fin (k+5)) ≠ 1 := fewTracks k 3 1 (by decide) (by decide) (by decide)
  have ne21 : (2 : Fin (k+5)) ≠ 1 := fewTracks k 2 1 (by decide) (by decide) (by decide)
  let r : Block (k+5) (Option Unit) := (Block.moveAll 2 3 0).result (fun _ => (none : Option Unit))
  let s : Block (k+5) (Option Unit) := (Block.moveAll 2 3 1).result (fun _ => some ())
  cases flag with
  | true =>
    let u : Ports (k+5) := ⟨h,single 2 (encode a x),out⟩
    have H₃ : u.stack 3 = [] := Memory.write_other _ ne23.symm (encode a x)
    have H₀ : u.stack 0 = [] := Memory.write_other _ ne20.symm (encode a x)
    have M := Block.moveAll_distinct ne23 ne30 ne20 u H₃
    change (Block.moveAll 2 3 0).Run (4*(encode a x).length+2) u ()
      ((u.write 2 []).write 0 (encode a x++u.stack 0)) at M
    have endEq : (u.write 2 []).write 0 (encode a x++u.stack 0) = (⟨h,single 0 (encode a x),out⟩ : Ports (k+5)) := by
      rw [H₀,List.append_nil]
      simp only [u,Ports.write,Memory.write_twice]
      have he : Memory.write (fun _ : Fin (k+5) => []) 2 [] = fun _ => [] := Memory.write_self (fun _ => []) _
      rw [he]
    rw [endEq] at M
    refine ⟨n+(4*(encode a x).length+2),?_,Block.branch_left _ r s H' (Block.result_run _ _ M)⟩
    simp only [Nat.add_mul,Nat.mul_assoc] at hn ⊢
    omega
  | false =>
    let u : Ports (k+5) := ⟨h,single 2 (encode b y),out⟩
    have H₃ : u.stack 3 = [] := Memory.write_other _ ne23.symm (encode b y)
    have H₁ : u.stack 1 = [] := Memory.write_other _ ne21.symm (encode b y)
    have M := Block.moveAll_distinct ne23 ne31 ne21 u H₃
    change (Block.moveAll 2 3 1).Run (4*(encode b y).length+2) u ()
      ((u.write 2 []).write 1 (encode b y++u.stack 1)) at M
    have endEq : (u.write 2 []).write 1 (encode b y++u.stack 1) = (⟨h,single 1 (encode b y),out⟩ : Ports (k+5)) := by
      rw [H₁,List.append_nil]
      simp only [u,Ports.write,Memory.write_twice]
      have he : Memory.write (fun _ : Fin (k+5) => []) 2 [] = fun _ => [] := Memory.write_self (fun _ => []) _
      rw [he]
    rw [endEq] at M
    refine ⟨n+(4*(encode b y).length+2),?_,Block.branch_right _ r s H' (Block.result_run _ _ M)⟩
    simp only [Nat.add_mul,Nat.mul_assoc] at hn ⊢
    omega

private def packetCoefficient : ℕ :=
  coefficient (.pair .bit (.pair (.pair a (.pair (.seq b) c)) c))

def visitTime {f : D (α:=α) (β:=β) (γ:=γ) → Packet (α:=α) (β:=β) (γ:=γ)}
    (p : Implementation f) (n : ℕ) : ℕ :=
  p.callTime n + (9*packetCoefficient (a:=a) (b:=b) (c:=c)+12)*p.callWidth n+2

theorem visitTime_poly {f : D (α:=α) (β:=β) (γ:=γ) → Packet (α:=α) (β:=β) (γ:=γ)}
    (p : Implementation f) : Poly (visitTime p) :=
  bound_add (bound_add p.time_poly (bound_mul (bound_const _) p.width_poly)) (bound_const 2)

theorem visitTime_mono {f : D (α:=α) (β:=β) (γ:=γ) → Packet (α:=α) (β:=β) (γ:=γ)}
    (p : Implementation f) {n m : ℕ} (h : n ≤ m) : visitTime p n ≤ visitTime p m := by
  have H : p.callTime n ≤ p.callTime m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)
  have G : p.callWidth n ≤ p.callWidth m :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)) H
  exact Nat.add_le_add_right (Nat.add_le_add H (Nat.mul_le_mul_left _ G)) _

theorem visit_run {f : D (α:=α) (β:=β) (γ:=γ) → Packet (α:=α) (β:=β) (γ:=γ)}
    (p : Implementation f) (x : D (α:=α) (β:=β) (γ:=γ)) (h : Head) (out : List Bool) :
    ∃ n ≤ visitTime p (width x),
      (visitCode p).Run n ⟨h,startStack (p.extra+3) inferInstance x,out⟩
        (if (f x).1 then none else some ())
        ⟨h,if (f x).1 then startStack (p.extra+3) inferInstance (f x).2.1
          else endStack (p.extra+3) c (f x).2.2,out⟩ := by
  let k := p.extra
  let g := cycleSite k
  let s : Ports (k+5) := ⟨h,startStack (k+3) inferInstance x,out⟩
  have hz : g 0 = 0 := rfl
  have ho : g 1 = 1 := rfl
  have ha : s.stack (g 0) = encode inferInstance x := by simp [s,hz,startStack]
  have hb (j : Fin (p.extra+2)) (hj : j ≠ 0) : s.stack (g j) = [] :=
    Memory.write_other (fun _ => []) (fun he => hj (g.injective (he.trans hz.symm))) (encode inferInstance x)
  obtain ⟨n,hn,H⟩ := p.invoke g x s ha hb
  have he : (s.write (g 0) []).write (g 1) (encode inferInstance (f x)) =
      (⟨h,single 1 (encode inferInstance (f x)),out⟩ : Ports (k+5)) := by
    simp [s,hz,ho,Ports.write,startStack]
  rw [he] at H
  obtain ⟨m,hm,G⟩ := selectorMove k (f x).1 (f x).2.1 (f x).2.2 h out
  have hf : ((f x).1,(f x).2.1,(f x).2.2) = f x := by cases f x; rfl
  have GG : (returnVisit k).Run m ⟨h,single 1 (encode inferInstance (f x)),out⟩
      (if (f x).1 then none else some ())
      ⟨h,if (f x).1 then startStack (k+3) inferInstance (f x).2.1 else endStack (k+3) c (f x).2.2,out⟩ := by
    simpa only [hf,startStack,endStack] using G
  have t := Block.sequence_run _ _ H GG
  refine ⟨n+m,?_,t⟩
  have hM : m ≤ (9*packetCoefficient (a:=a) (b:=b) (c:=c)+12) * (width (f x)+1)+2 := by
    simpa only [packetCoefficient,hf] using hm
  have hW : width (f x)+1 ≤ p.callWidth (width x) := p.outputSize x
  unfold visitTime
  rw [Nat.add_assoc (p.callTime (width x))]
  exact Nat.add_le_add hn (hM.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hW) 2))

private def stages {f : α × β × γ → γ} (p : Implementation (foldVisit f)) (h : Head) (out : List Bool) :
    FoldStages (k:=p.extra+5) f where
  step := visitCode p
  state := fun cx xs s => ⟨h,startStack (p.extra+3) inferInstance (cx,xs,s),out⟩
  finish := fun s => ⟨h,endStack (p.extra+3) c s,out⟩
  time := visitTime p
  finalTime := visitTime p
  time_poly := visitTime_poly p
  final_poly := visitTime_poly p
  more := by
    intro cx x xs s M ht
    obtain ⟨n,hn,H⟩ := visit_run p (cx,x::xs,s) h out
    exact ⟨n,hn.trans (visitTime_mono p ht),H⟩
  stop := by
    intro cx s M ht
    obtain ⟨n,hn,H⟩ := visit_run p (cx,[],s) h out
    have H' : width (cx,([] : List β),s) ≤ M := by
      simpa only [pair_width,nil_width,Nat.zero_add] using ht
    exact ⟨n,hn.trans (visitTime_mono p H'),H⟩

theorem Implementation.fold {f : α × β × γ → γ} (p : Implementation f) {K d : ℕ}
    (hi : Increments f K d) : Nonempty (Implementation (accumulate f)) := by
  obtain ⟨P⟩ := foldVisit_impl p
  -- The constants depend only on the visit code and the growth allowance.
  let cap (M : ℕ) := M+stateAllowance K d M
  have hc : Poly cap := bound_add bound_first (stateAllowance_poly K d)
  let t (M : ℕ) := M*visitTime P (cap M)+visitTime P (cap M)
  have ht : Poly t := bound_add (bound_mul bound_first (bound_comp (visitTime_poly P) hc))
    (bound_comp (visitTime_poly P) hc)
  obtain ⟨A,e,hA⟩ := ht
  refine ⟨⟨P.extra+3,(visitCode P).cycle,A,e,?_⟩⟩
  rintro ⟨cx,xs,s⟩ h out
  let M := width (cx,xs,s)
  have hM : width cx+width xs+width s = M := by simp [M,Nat.add_assoc]
  have hL : xs.length ≤ M := (length_le xs).trans (by omega)
  obtain ⟨n,hn,H⟩ := (stages P h out).runWithAllowance K d M hi cx xs s (by omega) (by
    unfold stateAllowance stateCap
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hL))
  have hk : n ≤ t M := hn.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hL) le_rfl)
  exact ⟨n,hk.trans (by simpa only [Nat.add_zero] using hA M 0),H⟩

end Grid.FiniteLower
