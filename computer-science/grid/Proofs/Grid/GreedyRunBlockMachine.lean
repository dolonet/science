import Grid.GreedyRunBlockCode

/-! One abstract work step reads one block, rewrites that block, then
moves exactly one block in the requested direction. The finite state
holds a single abstract command and the bounded current digit. -/
namespace Grid.GreedyRun.BlockCode
open ApproxRun Control
variable {S Γ : Type} [g : FiniteCode Γ]

abbrev Digits (Γ : Type) [FiniteCode Γ] := Fin (width Γ)
abbrev ReadState (S Γ : Type) [FiniteCode Γ] := S × Digits Γ × Γ
abbrev WriteState (S Γ : Type) [FiniteCode Γ] := S × Γ × Move × Digits Γ
abbrev ShiftState (S Γ : Type) [FiniteCode Γ] := S × Move × Digits Γ
abbrev Phase (S Γ : Type) [FiniteCode Γ] := S ⊕ (ReadState S Γ ⊕ (WriteState S Γ ⊕ ShiftState S Γ))

def ready (q : S) : Phase S Γ := Sum.inl q
def reading (q : S) (j : Digits Γ) (seen : Γ) : Phase S Γ := Sum.inr (Sum.inl (q,j,seen))
def writing (q : S) (a : Γ) (m : Move) (j : Digits Γ) : Phase S Γ := Sum.inr (Sum.inr (Sum.inl (q,a,m,j)))
def shifting (q : S) (m : Move) (j : Digits Γ) : Phase S Γ := Sum.inr (Sum.inr (Sum.inr (q,m,j)))

def first (b : Γ) : Digits Γ := ⟨0,width_pos b⟩
def last (b : Γ) : Digits Γ := ⟨width Γ-1,by have := width_pos b; omega⟩

def finishRead (M : Machine S Γ) (q : S) (i : Mark) (j : Digits Γ) (x : Γ) (w : Mark) :
    Command (Phase S Γ) Mark :=
  let a := M.command q i x
  ⟨writing a.next a.symbol a.workMove j,a.inputMove,w,.stay,a.emit⟩

def halt (M : Machine S Γ) : Phase S Γ → Bool
  | .inl q => M.halt q
  | _ => false

def command (M : Machine S Γ) : Phase S Γ → Mark → Mark → Command (Phase S Γ) Mark
  | .inl q,_,w => ⟨reading q (first M.blank) M.blank,.stay,w,.stay,none⟩
  | .inr (.inl (q,j,seen)),i,w =>
    let x := recognize seen j w
    if h : j.val+1 < width Γ then ⟨reading q ⟨j.val+1,h⟩ x,.stay,w,.right,none⟩
    else finishRead M q i j x w
  | .inr (.inr (.inl (q,x,m,j))),_,_ =>
    let b := marker M.blank x j
    if j.val = 0 then ⟨shifting q m (last M.blank),.stay,b,.stay,none⟩
    else ⟨writing q x m ⟨j.val-1,by have := j.isLt; omega⟩,.stay,b,.left,none⟩
  | .inr (.inr (.inr (q,m,j))),_,w =>
    if h : j.val = 0 then ⟨ready q,.stay,w,m,none⟩
    else ⟨shifting q m ⟨j.val-1,by have := j.isLt; omega⟩,.stay,w,m,none⟩

def lower (M : Machine S Γ) : Machine (Phase S Γ) Mark := ⟨ready M.start,.blank,halt M,command M⟩

abbrev BitConfig (S Γ : Type) [FiniteCode Γ] := Config (Phase S Γ) Mark

def freeze (s : Config S Γ) (out : Tape Mark) : BitConfig S Γ :=
  ⟨ready s.control,s.input,out,s.out⟩

def Encodes (M : Machine S Γ) (s : Config S Γ) (out : Tape Mark) : Prop :=
  Stored .blank (profile M.blank (s.work.observe M.blank)) 0 out

private theorem keep_cell (t : Tape Mark) : {t with cell := t.cell} = t := by cases t; rfl

private def guess (b x : Γ) (j : Digits Γ) : Γ := if (g.code x).val < j.val then x else b

private theorem read_full (M : Machine S Γ) (q : S) (h : Head) (out : List Bool)
    (f : ℤ → Γ) (r : ℕ) (j : Digits Γ) (hr : j.val+r = width Γ)
    (t : Tape Mark) (T : Stored .blank (profile M.blank f) j.val t) :
    let a := M.command q h.cell (f 0)
    ∃ t', Steps (lower M) r ⟨reading q j (guess M.blank (f 0) j),h,t,out⟩
        ⟨writing a.next a.symbol a.workMove (last M.blank),h.move a.inputMove,t',Config.push a.emit out⟩ ∧
      Stored .blank (profile M.blank f) (last M.blank).val t' := by
  induction r generalizing j t with
  | zero => have := j.isLt; omega
  | succ r ih =>
    have hb : t.cell = marker M.blank (f 0) j := T.at_cell.trans (profile_cell _ _ _)
    have hg : recognize (guess M.blank (f 0) j) j t.cell =
        if (g.code (f 0)).val < j.val+1 then f 0 else M.blank := by rw [hb,guess,recognize_mark]
    let a := M.command q h.cell (f 0)
    by_cases hj : j.val+1 < width Γ
    · let j' : Digits Γ := ⟨j.val+1,hj⟩
      have tt : Stored .blank (profile M.blank f) j'.val (t.move .blank .right) := by
        simpa [j',Virtual.offset] using T.move .right
      obtain ⟨t',H,hT⟩ := ih j' (by dsimp [j']; omega) _ tt
      refine ⟨t',Steps.cons (s:=⟨reading q j (guess M.blank (f 0) j),h,t,out⟩) rfl ?_,hT⟩
      have he : (lower M).step ⟨reading q j (guess M.blank (f 0) j),h,t,out⟩ =
          ⟨reading q j' (guess M.blank (f 0) j'),h,t.move .blank .right,out⟩ := by
        simp only [Machine.step,lower,reading,command,dif_pos hj,hg,Head.move,keep_cell,Config.push]
        rfl
      rwa [he]
    · have hJ : j = last M.blank := by apply Fin.ext; simp [last]; omega
      have hR : r = 0 := by omega
      have hX : (g.code (f 0)).val < j.val+1 := by
        have hf : (g.code (f 0)).val < width Γ := (g.code (f 0)).isLt
        omega
      subst r
      refine ⟨t,?_ ,hJ ▸ T⟩
      have he : (lower M).step ⟨reading q j (guess M.blank (f 0) j),h,t,out⟩ =
          ⟨writing a.next a.symbol a.workMove (last M.blank),h.move a.inputMove,t,Config.push a.emit out⟩ := by
        simp only [Machine.step,lower,reading,command,dif_neg hj,hg,if_pos hX,finishRead,Tape.move,keep_cell]
        rw [hJ]
      rw [← he]
      exact Steps.single rfl

private theorem write_full (M : Machine S Γ) (q : S) (h : Head) (out : List Bool)
    (f : ℤ → Γ) (x : Γ) (m : Move) (j : ℕ) (hj : j < width Γ)
    (t : Tape Mark) (T : Stored .blank (patch M.blank f x (j+1)) j t) :
    ∃ t', Steps (lower M) (j+1) ⟨writing q x m ⟨j,hj⟩,h,t,out⟩
        ⟨shifting q m (last M.blank),h,t',out⟩ ∧
      Stored .blank (profile M.blank (assign f 0 x)) 0 t' := by
  induction j generalizing t with
  | zero =>
    let t' := {t with cell := marker M.blank x (⟨0,hj⟩ : Digits Γ)}
    have ht := T.write (marker M.blank x (⟨0,hj⟩ : Digits Γ))
    have he := patch_write M.blank f x (⟨0,hj⟩ : Digits Γ)
    simp only at he
    rw [he,patch_finish] at ht
    refine ⟨t',?_ ,ht⟩
    have H := Steps.single (M:=lower M) (s:=⟨writing q x m ⟨0,hj⟩,h,t,out⟩) rfl
    simpa [lower,Machine.step,command,writing,shifting,t',Tape.move,Head.move,Config.push] using H
  | succ j ih =>
    let t' := {t with cell := marker M.blank x (⟨j+1,hj⟩ : Digits Γ)}
    have ht := T.write (marker M.blank x (⟨j+1,hj⟩ : Digits Γ))
    have he := patch_write M.blank f x (⟨j+1,hj⟩ : Digits Γ)
    simp only at he
    rw [he] at ht
    have Ht : Stored .blank (patch M.blank f x (j+1)) j (t'.move .blank .left) := by
      simpa [Virtual.offset, t'] using ht.move .left
    obtain ⟨t'',H,hT⟩ := ih (by omega) _ Ht
    refine ⟨t'',Steps.cons (s:=⟨writing q x m ⟨j+1,hj⟩,h,t,out⟩) rfl ?_,hT⟩
    simpa [lower,Machine.step,command,writing,shifting,t',Head.move,Config.push] using H

private theorem shift_full (M : Machine S Γ) (q : S) (h : Head) (out : List Bool)
    (f : ℤ → Mark) (p : ℤ) (m : Move) (j : ℕ) (hj : j < width Γ)
    (t : Tape Mark) (T : Stored .blank f p t) :
    ∃ t', Steps (lower M) (j+1) ⟨shifting q m ⟨j,hj⟩,h,t,out⟩ ⟨ready q,h,t',out⟩ ∧
      Stored .blank f (p+(j+1:ℕ)*Virtual.offset m) t' := by
  induction j generalizing p t with
  | zero =>
    refine ⟨t.move .blank m,?_ ,?_⟩
    · have H := Steps.single (M:=lower M) (s:=⟨shifting q m ⟨0,hj⟩,h,t,out⟩) rfl
      simpa [lower,Machine.step,command,shifting,ready,keep_cell,Head.move,Config.push] using H
    · simpa using T.move m
  | succ j ih =>
    obtain ⟨t',H,hT⟩ := ih (p+Virtual.offset m) (by omega) (t.move .blank m) (T.move m)
    refine ⟨t',Steps.cons (s:=⟨shifting q m ⟨j+1,hj⟩,h,t,out⟩) rfl ?_,?_⟩
    · simpa [lower,Machine.step,command,shifting,keep_cell,Head.move,Config.push] using H
    · have he : p+Virtual.offset m+((j+1:ℕ):ℤ)*Virtual.offset m =
          p+((j+1+1:ℕ):ℤ)*Virtual.offset m := by push_cast; ring
      rwa [he] at hT

theorem lower_one (M : Machine S Γ) (s : Config S Γ) (work : Tape Mark)
    (hs : M.halt s.control = false) (H : Encodes M s work) :
    ∃ work', Steps (lower M) (1+width Γ+width Γ+width Γ) (freeze s work) (freeze (M.step s) work') ∧
      Encodes M (M.step s) work' := by
  let b := M.blank
  let f := s.work.observe b
  let a := M.command s.control s.input.cell s.work.cell
  have hw := width_pos b
  have he : (lower M).step (freeze s work) =
      ⟨reading s.control (first b) (guess b (f 0) (first b)),s.input,work,s.out⟩ := by
    simp [Machine.step,lower,command,freeze,ready,first,guess,Tape.move,Head.move,keep_cell,Config.push,b]
  have h₀ : Steps (lower M) 1 (freeze s work) _ := Steps.single hs
  rw [he] at h₀
  obtain ⟨u,h₁,hU⟩ := read_full M s.control s.input s.out f (width Γ) (first b) (by simp [first]) work H
  have hlast : (last b).val+1 = width Γ := by simp [last]; omega
  have hU' : Stored .blank (patch b f a.symbol ((last b).val+1)) (last b).val u := by
    simpa only [hlast,patch_start] using hU
  obtain ⟨v,h₂,hV⟩ := write_full M a.next (s.input.move a.inputMove) (Config.push a.emit s.out)
    f a.symbol a.workMove (last b).val (last b).isLt u hU'
  obtain ⟨w,h₃,hW⟩ := shift_full M a.next (s.input.move a.inputMove) (Config.push a.emit s.out)
    (profile b (assign f 0 a.symbol)) 0 a.workMove (last b).val (last b).isLt v hV
  refine ⟨w,?_ ,?_⟩
  · have H := ((h₀.append h₁).append h₂).append h₃
    simpa only [hlast] using H
  · have hSrc : Stored b f 0 s.work := by intro x; simp [f]
    have hNext := (hSrc.write a.symbol).move a.workMove
    rw [Int.zero_add] at hNext
    change Stored b (assign f 0 a.symbol) (Virtual.offset a.workMove) (M.step s).work at hNext
    intro j
    have hW' : Stored .blank (profile b (assign f 0 a.symbol))
        ((width Γ:ℤ)*Virtual.offset a.workMove) w := by simpa only [hlast,Int.zero_add] using hW
    rw [hW' j,add_comm,mul_comm (width Γ:ℤ),profile_shift]
    congr 1
    funext x
    simpa only [add_comm x (Virtual.offset a.workMove)] using (hNext x).symm
    simp

theorem lower_simulate (M : Machine S Γ) (fuel : ℕ) (s : Config S Γ) (work : Tape Mark)
    (H : Encodes M s work) (out : List Bool) (ho : M.simulate fuel s = some out) :
    ∃ k ≤ fuel*(1+width Γ+width Γ+width Γ), ∃ t,
      Steps (lower M) k (freeze s work) t ∧ (lower M).halt t.control = true ∧ t.out.reverse = out := by
  induction fuel generalizing s work with
  | zero =>
    simp only [Machine.simulate] at ho
    split at ho
    · rename_i h
      exact ⟨0,Nat.zero_le _,freeze s work,.nil _,h,Option.some.inj ho⟩
    · contradiction
  | succ fuel ih =>
    by_cases h : M.halt s.control = true
    · simp only [Machine.simulate,h,if_true] at ho
      exact ⟨0,Nat.zero_le _,freeze s work,.nil _,h,Option.some.inj ho⟩
    · have h' := Bool.eq_false_of_not_eq_true h
      simp only [Machine.simulate,h,if_false] at ho
      obtain ⟨work',hs,hW⟩ := lower_one M s work h' H
      obtain ⟨k,hk,t,ht,hT,hout⟩ := ih (M.step s) work' hW ho
      refine ⟨(1+width Γ+width Γ+width Γ)+k,?_ ,t,hs.append ht,hT,hout⟩
      rw [Nat.succ_mul]
      omega

variable [FiniteCode S]

def lowerBit (M : Machine S Γ) : BitMachine := (lower M).toBit

theorem lowerBit_result (M : Machine S Γ) (fuel : ℕ) (bits out : List Bool)
    (ho : M.simulate fuel (M.init bits) = some out) (fuel' : ℕ)
    (hk : fuel*(1+width Γ+width Γ+width Γ) ≤ fuel') :
    (lowerBit M).simulate fuel' ((lowerBit M).initial bits) = some out := by
  have H : Encodes M (M.init bits) (Tape.empty .blank) := by
    have he : profile M.blank ((M.init bits).work.observe M.blank) = fun _ => .blank := by
      funext i
      have hb : (M.init bits).work.observe M.blank = fun _ => M.blank := by
        funext i
        simpa [Machine.init] using Stored.empty M.blank i
      rw [hb,profile_blank]
    rw [Encodes,he]
    exact Stored.empty Mark.blank
  obtain ⟨k,hk',t,ht,hh,he⟩ := lower_simulate M fuel _ _ H out ho
  have hK := hk'.trans hk
  have hr := ht.result hh (fuel'-k)
  rw [Nat.add_sub_of_le hK,he] at hr
  change (lower M).toBit.simulate fuel' ((lower M).toBit.initial bits) = _
  rw [(lower M).toBit_init rfl,(lower M).toBit_simulate rfl]
  exact hr

end Grid.GreedyRun.BlockCode
