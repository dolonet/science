import Grid.FiniteSyntax

/-! Composition rules for building a single closed program. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

namespace Realized
variable {f : α → β} {g : α → γ}

theorem congr (h : Realized f) {u : α → β} (he : ∀ a, f a = u a) : Realized u :=
  (funext he : f = u) ▸ h

theorem ident : Realized (fun x : α => x) := ⟨.ident,trivial,fun _ => rfl⟩
theorem const (b : β) : Realized (fun _ : α => b) := ⟨.literal b,trivial,fun _ => rfl⟩
theorem fst : Realized (fun x : α × β => x.1) := ⟨.fst,trivial,fun _ => rfl⟩
theorem snd : Realized (fun x : α × β => x.2) := ⟨.snd,trivial,fun _ => rfl⟩

theorem comp {h : β → γ} (hh : Realized h) (hf : Realized f) :
    Realized (fun x => h (f x)) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hh
  exact ⟨.compose q p,⟨hq,hp⟩,fun x => (eq _).trans (congrArg h (ep x))⟩

theorem pair (hf : Realized f) (hg : Realized g) : Realized (fun x => (f x,g x)) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨.pair p q,⟨hp,hq⟩,fun x => congrArg₂ Prod.mk (ep x) (eq x)⟩

theorem left {u : α → β × γ} (h : Realized u) : Realized (fun x => (u x).1) := fst.comp h
theorem right {u : α → β × γ} (h : Realized u) : Realized (fun x => (u x).2) := snd.comp h

theorem branch {p : α → Bool} {v : α → β} (hp : Realized p) (hf : Realized f)
    (hv : Realized v) : Realized (fun x => if p x then f x else v x) := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hf
  obtain ⟨c,hc,ec⟩ := hv
  refine ⟨.choose a b c,⟨ha,hb,hc⟩,fun x => ?_⟩
  simp only [Code.eval,ea,eb,ec]

theorem casesOpt {a : α → Option γ} {v : α × γ → β}
    (ha : Realized a) (hf : Realized f) (hv : Realized v) :
    Realized (fun x => match a x with | none => f x | some y => v (x,y)) := by
  have hh : Realized (fun x : α × Option γ =>
      match x.2 with | none => f x.1 | some y => v (x.1,y)) := by
    obtain ⟨b,hb,eb⟩ := hf
    obtain ⟨c,hc,ec⟩ := hv
    refine ⟨.applyOpt c b,⟨hc,hb⟩,fun x => ?_⟩
    cases x with
    | mk x y => cases y <;> first | exact eb _ | exact ec _
  exact hh.comp (ident.pair ha)

theorem fold {v : α × β × γ → γ} {l : α → List β} {u : α → γ}
    (hl : Realized l) (hu : Realized u) (hv : Realized v) {K d : ℕ} (h : Increments v K d) :
    Realized (fun x => (l x).foldl (fun s i => v (x,i,s)) (u x)) := by
  have hh : Realized (accumulate v) := by
    obtain ⟨b,hb,eb⟩ := hv
    have e : b.eval = v := funext eb
    exact ⟨.loop K d b,⟨hb,e.symm ▸ h⟩,fun x => congrArg (fun y => accumulate y x) e⟩
  exact hh.comp (ident.pair (hl.pair hu))

end Realized
end Grid.FiniteProgram
