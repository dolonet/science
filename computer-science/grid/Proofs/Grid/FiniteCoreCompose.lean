import Grid.FiniteCore

/-! Composition rules for building a single closed program. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

namespace Core
variable {f : α → β} {g : α → γ}

theorem congr (h : Core f) {u : α → β} (he : ∀ a, f a = u a) : Core u :=
  (funext he : f = u) ▸ h

theorem ident : Core (fun x : α => x) := ⟨.ident,trivial,trivial,fun _ => rfl⟩
theorem const (b : β) : Core (fun _ : α => b) := ⟨.literal b,trivial,trivial,fun _ => rfl⟩
theorem fst : Core (fun x : α × β => x.1) := ⟨.fst,trivial,trivial,fun _ => rfl⟩
theorem snd : Core (fun x : α × β => x.2) := ⟨.snd,trivial,trivial,fun _ => rfl⟩

theorem comp {h : β → γ} (hh : Core h) (hf : Core f) :
    Core (fun x => h (f x)) := by
  obtain ⟨p,hp,kp,ep⟩ := hf
  obtain ⟨q,hq,kq,eq⟩ := hh
  exact ⟨.compose q p,⟨hq,hp⟩,⟨kq,kp⟩,fun x => (eq _).trans (congrArg h (ep x))⟩

theorem pair (hf : Core f) (hg : Core g) : Core (fun x => (f x,g x)) := by
  obtain ⟨p,hp,kp,ep⟩ := hf
  obtain ⟨q,hq,kq,eq⟩ := hg
  exact ⟨.pair p q,⟨hp,hq⟩,⟨kp,kq⟩,fun x => congrArg₂ Prod.mk (ep x) (eq x)⟩

theorem left {u : α → β × γ} (h : Core u) : Core (fun x => (u x).1) := fst.comp h
theorem right {u : α → β × γ} (h : Core u) : Core (fun x => (u x).2) := snd.comp h

theorem branch {p : α → Bool} {v : α → β} (hp : Core p) (hf : Core f)
    (hv : Core v) : Core (fun x => if p x then f x else v x) := by
  obtain ⟨a,ha,ka,ea⟩ := hp
  obtain ⟨b,hb,kb,eb⟩ := hf
  obtain ⟨c,hc,kc,ec⟩ := hv
  refine ⟨.choose a b c,⟨ha,hb,hc⟩,⟨ka,kb,kc⟩,fun x => ?_⟩
  simp only [Code.eval,ea,eb,ec]

theorem casesOpt {a : α → Option γ} {v : α × γ → β}
    (ha : Core a) (hf : Core f) (hv : Core v) :
    Core (fun x => match a x with | none => f x | some y => v (x,y)) := by
  have hh : Core (fun x : α × Option γ =>
      match x.2 with | none => f x.1 | some y => v (x.1,y)) := by
    obtain ⟨b,hb,kb,eb⟩ := hf
    obtain ⟨c,hc,kc,ec⟩ := hv
    refine ⟨.applyOpt c b,⟨hc,hb⟩,⟨kc,kb⟩,fun x => ?_⟩
    cases x with
    | mk x y => cases y <;> first | exact eb _ | exact ec _
  exact hh.comp (ident.pair ha)

theorem fold {v : α × β × γ → γ} {l : α → List β} {u : α → γ}
    (hl : Core l) (hu : Core u) (hv : Core v) {K d : ℕ} (h : Increments v K d) :
    Core (fun x => (l x).foldl (fun s i => v (x,i,s)) (u x)) := by
  have hh : Core (accumulate v) := by
    obtain ⟨b,hb,kb,eb⟩ := hv
    have e : b.eval = v := funext eb
    exact ⟨.loop K d b,⟨hb,e.symm ▸ h⟩,kb,fun x => congrArg (fun y => accumulate y x) e⟩
  exact hh.comp (ident.pair (hl.pair hu))

end Core
end Grid.FiniteProgram
