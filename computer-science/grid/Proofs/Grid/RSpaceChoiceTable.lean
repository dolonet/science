import Grid.RSpaceChoice

/-! Compile the end-of-witness bit into finite control. Once end was
chosen, later requests can only take the end branch, independent of
nondeterministic choices at those labels. -/
namespace Grid.Register.RSpace.Choice
open Closed

def code {n : ℕ} (p : Fin n) (ended : Bool) : Fin (2*n) :=
  ⟨2*p.val+ended.toNat,by have := Bool.toNat_le ended; have := p.isLt; omega⟩

def pc {n : ℕ} (q : Fin (2*n)) : Fin n := ⟨q.val/2,by have := q.isLt; omega⟩
def atEnd {n : ℕ} (q : Fin (2*n)) : Bool := decide (q.val % 2 = 1)

@[simp] theorem pc_code {n : ℕ} (p : Fin n) (b : Bool) : pc (code p b) = p := by
  apply Fin.ext
  change (2*p.val+b.toNat)/2 = p.val
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

@[simp] theorem ended_code {n : ℕ} (p : Fin n) (b : Bool) : atEnd (code p b) = b := by
  change decide ((2*p.val+b.toNat)%2 = 1) = b
  cases b
  · exact decide_eq_false (by simp [Bool.toNat])
  · exact decide_eq_true (by simp [Bool.toNat]; omega)

def checkedWithEnd (m : Table r) (rd : Head r → Symbol) (j : Fin 3)
    (q : Fin (2*(m.length+2))) : Option (LocalCommand r (2*(m.length+2))) := do
  let p ← m.get? (pc q).val
  match p with
  | .local p =>
    let c ← p.checked (m.length+2) rd
    return ⟨code c.next (atEnd q),c.effect,c.emit⟩
  | .request zero one eof =>
    let pick := if atEnd q then (2 : Fin 3) else j
    let k := destination zero one eof pick
    if hk : k < m.length+2 then return ⟨code ⟨k,hk⟩ (pick.val == 2),.stay,none⟩ else none

def physical (m : Table r) (a : Fin (m.length+2)) : TrackGraph.Program r (2*(m.length+2)) 3 :=
  ⟨code ⟨0,by omega⟩ false,{code a true,code a false},fun q rd j => checkedWithEnd m rd j q⟩

theorem requestBit (m : Table r) (a : Fin (m.length+2)) (s : Store r) (p : Fin (m.length+2))
    (z o f : ℕ) (H : m.get? p.val = some (.request z o f)) (b : Bool)
    (hb : (if b then o else z) < m.length+2) :
    (physical m a).Step (code p false,s) (code ⟨if b then o else z,hb⟩ false,s) := by
  cases b with
  | false =>
    have hb' : z < m.length+2 := hb
    refine ⟨0,⟨code ⟨z,hb⟩ false,.stay,none⟩,?_,rfl⟩
    simp [physical,checkedWithEnd,H,destination,hb']
  | true =>
    have hb' : o < m.length+2 := hb
    refine ⟨1,⟨code ⟨o,hb⟩ false,.stay,none⟩,?_,rfl⟩
    simp [physical,checkedWithEnd,H,destination,hb']

theorem requestEnd (m : Table r) (a : Fin (m.length+2)) (s : Store r) (p : Fin (m.length+2))
    (z o f : ℕ) (H : m.get? p.val = some (.request z o f)) (b : Bool) (hf : f < m.length+2) :
    (physical m a).Step (code p b,s) (code ⟨f,hf⟩ true,s) := by
  refine ⟨2,⟨code ⟨f,hf⟩ true,.stay,none⟩,?_,rfl⟩
  simp [physical,checkedWithEnd,H,destination,hf]

theorem sticky_end (m : Table r) (a : Fin (m.length+2)) {s t : TrackGraph.State r (2*(m.length+2))}
    (h : (physical m a).Step s t) (hs : atEnd s.1 = true) : atEnd t.1 = true := by
  obtain ⟨j,c,hc,rfl⟩ := h
  unfold physical checkedWithEnd at hc
  simp only [hs, if_true] at hc
  cases hp : m.get? (pc s.1).val with
  | none => simp [hp,Bind.bind,Option.bind] at hc
  | some p =>
    cases p with
    | «local» p =>
      cases hp' : p.checked (m.length+2) (TrackGraph.Program.read s.2) with
      | none => simp [hp,hp',Bind.bind,Option.bind] at hc
      | some x =>
        simp only [hp,Bind.bind,Option.bind,hp',Option.some.injEq] at hc
        change some ⟨code x.next true,x.effect,x.emit⟩ = some c at hc
        rw [← Option.some.inj hc]
        simp [TrackGraph.Program.applyCommand]
    | request z o f =>
      simp only [hp,Bind.bind,Option.bind] at hc
      by_cases hf : f < m.length+2
      · have he : c = ⟨code ⟨f,hf⟩ true,.stay,none⟩ := by
          simpa [destination,hs,hf,Pure.pure] using hc.symm
        rw [he]
        simp [TrackGraph.Program.applyCommand]
      · simp [destination,hs,hf] at hc

end Grid.Register.RSpace.Choice
