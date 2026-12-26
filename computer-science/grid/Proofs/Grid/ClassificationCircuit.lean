import Grid.ClassificationTheorem

/-! A bit-exact circuit writer for each polarity suffices for every
sign cap in the Horn and dual Horn cases. -/
namespace Grid.Classification
open Languages Recognize RectReader
open TimeCircuit (PolynomialDecider)
variable {L : Language} {q a r : ℕ}

def Prints (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L) (polarity : Bool) : Prop :=
  ∃ t n, ∃ M : Closed.FiniteMachine t n, ∃ A : ℕ, ∀ x : Bits,
    ∃ (out : Bits) (s : Closed.State t), RegLocal.circuitBook P x polarity = some out ∧
      M.Path ⟨0,Closed.Store.start t x⟩ out s ∧ M.stepState s = none ∧
      (∀ seen u, M.Path ⟨0,Closed.Store.start t x⟩ seen u →
        Closed.Machine.cells u.store ≤ A*LogGraph.logWidth x.length)

theorem signed_program (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L)
    (b : Bool) (hp : Prints P b) (p q : ℕ)
    (hr : ∀ x out, RegLocal.circuitBook P x b = some out → Physical.Direct.Row out p q 3 (L x)) :
    LogWriter L (signsAtMost p q) 3 := by
  obtain ⟨t,n,M,A,h⟩ := hp
  obtain ⟨K,d,hK⟩ := Languages.circuit_size P
  refine ⟨t,n,M,A,K,d,fun x => ?_⟩
  obtain ⟨out,s,he,hm,ht,hb⟩ := h x
  have H := hr x out he
  exact ⟨out,s,hm,ht,hb,hK x b out he,
    row_format H (fun _ _ _ _ hw => decide_eq_true hw),sign_row H⟩

theorem circuit_of_prints
    (h : ∀ {L : Language} {q a r : ℕ} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L)
      (b : Bool), Prints P b) : Circuit := by
  intro L hL j
  obtain ⟨q,a,r,⟨P⟩⟩ := hL
  constructor
  · apply signed_program P true (h P true)
    intro x out he
    obtain ⟨y,hy,hr⟩ := (Physical.Direct.circuit P x j).1
    rw [← RegLocal.circuitBook_value,he] at hy
    exact (Option.some.inj hy).symm ▸ hr
  · apply signed_program P false (h P false)
    intro x out he
    obtain ⟨y,hy,hr⟩ := (Physical.Direct.circuit P x j).2
    rw [← RegLocal.circuitBook_value,he] at hy
    exact (Option.some.inj hy).symm ▸ hr

end Grid.Classification
