import LightFamily

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {L : I → ℕ} {t : ∀ i, ShortFamily (K i) (L i)}
  {S : ∀ i, Finset (Option (K i))}
  {m : ∀ i, Option (K i) × Option (K i) → Option (K i)}

theorem FieldTime.walkIndex (field : FieldTime x e)
    (hc : ValueTime x e (fun i => (t i).c)) (hw : WordsTime x e (fun i => (t i).w))
    (hs : TestTime x (fun i => (e i).option) (fun i a => a ∈ S i))
    (hm : MapTime x (fun i => (e i).option.prod (e i).option) (fun i => (e i).option) m)
    (hit : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, m i (a,b) ∈ (t i).images a) :
    ∃ f : ∀ i, (Option (K i) × Option (K i)) → K i,
      MapTime x (fun i => (e i).option.prod (e i).option) e f ∧
      ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, Andreev.Word.walk (t i).c ((t i).w (f i (a,b))) a =
        m i (a,b) := by
  let ok (i : I) (p : Option (K i) × Option (K i)) (v : K i) : Prop :=
    if p.1 ∈ S i ∧ p.2 ∈ S i then
      Andreev.Word.walk (t i).c ((t i).w v) p.1 = m i p
    else v = 0
  have existsOK (i : I) (p : Option (K i) × Option (K i)) : ∃ v, ok i p v := by
    by_cases h : p.1 ∈ S i ∧ p.2 ∈ S i
    · simpa only [ok, if_pos h, ShortFamily.images, Finset.mem_image, Finset.mem_univ, true_and]
        using hit i p.1 h.1 p.2 h.2
    · exact ⟨0, by simp [ok, h]⟩
  let f (i : I) (p : Option (K i) × Option (K i)) :=
    (e i).first (ok i p) (existsOK i p)
  refine ⟨f, ?_, ?_⟩
  · have optionSize := field.size.option
    refine MapTime.build f (optionSize.prod optionSize) field.size ?_
    intro J B _ y s p env arg
    have size := field.size.pull s env
    have opt := optionSize.pull s env
    have first := arg.fst opt
    have last := arg.snd opt
    have inS := hs.pull s env
    have inside := (inS.apply first).truthAnd (inS.apply last)
    have target := (hm.pull s env).apply opt arg
    have test : TestTime y (fun j => e (s j)) (fun j v => ok (s j) (p j) v) := by
      refine TestTime.build _ size ?_
      intro T D _ u r v old hv
      have source := old.trans (env.reindex r)
      have fld := field.pull _ source
      have word := hw T (fun k => s (r k)) v source hv
      have walk := fld.walkTime (hc.pull _ source) word (first.pull r old)
      refine ((old.trans (inside.reindex r)).cond (walk.eq (target.pull r old))
        (hv.eq fld.zero)).congr (fun _ => rfl) ?_
      intro k
      by_cases h : (p (r k)).1 ∈ S (s (r k)) ∧ (p (r k)).2 ∈ S (s (r k))
      · simp [(truthBit_iff _).mpr h, ok, h]
      · have hb : truthBit ((p (r k)).1 ∈ S (s (r k)) ∧
            (p (r k)).2 ∈ S (s (r k))) = false :=
          Bool.eq_false_iff.mpr (fun ht => h ((truthBit_iff _).mp ht))
        simp [hb, ok, h]
    exact test.first size (fun j => existsOK (s j) (p j))
  · intro i a ha b hb
    simpa [f, ok, ha, hb] using (e i).first_spec (ok i (a,b)) (existsOK i (a,b))

#print axioms FieldTime.walkIndex

end Andreev.Bit
