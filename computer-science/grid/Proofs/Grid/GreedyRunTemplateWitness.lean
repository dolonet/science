import Grid.ApproxRunCodec
import Grid.GreedyRunFullRows

/-! Each finite row rule has an exact record in the optimizer's
output format. This proves pointwise satisfiability of the corrected
contract without assuming a way to find an optimum efficiently. -/
namespace Grid.GreedyRun.TemplateWitness
open ApproxRun Complexity

noncomputable def ofRule {n : ℕ} (p : Rule n (mode full)) : Template n := by
  classical
  exact ⟨fun i => decide (p.pattern i.val = some true),
    fun i => decide (p.pattern i.val = some false),fun i => decide (p.starts i.val)⟩

@[simp] theorem ofRule_starts {n : ℕ} (p : Rule n (mode full)) (s : Fin n) :
    (ofRule p).starts s = true ↔ p.starts s.val := by
  classical
  simp [ofRule]

theorem ofRule_pattern {n : ℕ} (p : Rule n (mode full)) (j : ℕ) :
    (ofRule p).pattern j = p.pattern j := by
  classical
  by_cases hj : j < n
  · rcases he : p.pattern j with _|⟨b⟩
    · simp [Template.pattern,Template.mask,hj,ofRule,he]
    · cases b <;> simp [Template.pattern,Template.mask,hj,ofRule,he]
  · have H : p.pattern j = none := by
      by_contra hn
      obtain ⟨s,hs⟩ := p.hasStart
      have hh := p.valid s hs j hn
      omega
    simp [Template.pattern,hj,H]

theorem ofRule_good {n : ℕ} (p : Rule n (mode full)) : (ofRule p).Good full where
  consistent i := by
    classical
    cases h : p.pattern i.val with
    | none => simp [ofRule,h]
    | some b => cases b <;> simp [ofRule,h]
  first := by rw [ofRule_pattern]; exact p.first
  anyStart := by
    obtain ⟨s,hs⟩ := p.hasStart
    exact ⟨⟨s,p.start_bound hs⟩,(ofRule_starts ..).mpr hs⟩
  fits s h := by
    apply ((ofRule p).fit_iff s).mpr
    have H := p.valid s.val ((ofRule_starts ..).mp h)
    simpa only [Fits,ofRule_pattern] using H
  allStarts hf s h := by
    have hm : mode full ≠ .R := by simp [mode,hf]
    apply (ofRule_starts ..).mpr
    apply p.complete hm
    have H := ((ofRule p).fit_iff s).mp h
    simpa only [Fits,ofRule_pattern] using H

theorem ofRule_accepts {n : ℕ} (p : Rule n (mode full)) (x : Image n) :
    (ofRule p).accepts x ↔ p.accepts x := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s.val,(ofRule_starts ..).mp hs,by simpa only [Rule.term,ofRule_pattern] using h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨⟨s,p.start_bound hs⟩,(ofRule_starts ..).mpr hs,
      by simpa only [Rule.term,ofRule_pattern] using h⟩

theorem dictionary_frames (T : Truth) (full : Bool) (k : ℕ)
    (H : Complexity.Dictionary (mode full) T.meaning k) :
    ∃ ts, ts.length ≤ k ∧ Feasible T full ts := by
  obtain ⟨r,hr,p,hp⟩ := H
  refine ⟨List.ofFn (ofRule ∘ p),by simpa only [List.length_ofFn] using hr,?_⟩
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp ha
    exact ofRule_good (p i)
  · intro x
    rw [hp x]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨ofRule (p i),(List.mem_ofFn _ _).mpr ⟨i,rfl⟩,(ofRule_accepts ..).mpr hi⟩
    · rintro ⟨a,ha,ha'⟩
      obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp ha
      exact ⟨i,(ofRule_accepts ..).mp ha'⟩

theorem feasible_dictionary (T : Truth) (full : Bool) (ts : List (Template T.arity))
    (hf : Feasible T full ts) : Complexity.Dictionary (mode full) T.meaning ts.length := by
  refine ⟨ts.length,le_rfl,fun i => (ts.get i).rule full (hf.1 _ (List.get_mem ..)),?_⟩
  intro x
  rw [hf.2 x]
  constructor
  · rintro ⟨a,ha,ha'⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem ha
    exact ⟨i,(Template.rule_accepts ..).mpr ha'⟩
  · rintro ⟨i,hi⟩
    exact ⟨ts.get i,List.get_mem ..,(Template.rule_accepts ..).mp hi⟩

theorem best_exists (T : Truth) (hn : 0 < T.arity) (full : Bool) :
    ∃ k, Best T full k := by
  classical
  have H : ∃ k, Complexity.Dictionary (mode full) T.meaning k :=
    ⟨_,feasible_dictionary T full _ (FullRows.rows_feasible T hn full)⟩
  exact ⟨Nat.find H,Nat.find_spec H,fun _ => Nat.find_min' H⟩

/-- Feasible responses achieving the optimum's bound are representable
on every positive-arity input. The output grammar adds no promise on
which finite optimum the optimizer returns. -/
theorem optimal_response (T : Truth) (hn : 0 < T.arity) (full : Bool) (k : ℕ)
    (H : Best T full k) :
    ∃ raw ts, readTemplates T.arity raw = some ts ∧ Feasible T full ts ∧ ts.length = k := by
  obtain ⟨ts,hk,hf⟩ := dictionary_frames T full k H.1
  exact ⟨serialize ts,ts,readTemplates_written hn ts,hf,
    Nat.le_antisymm hk (H.2 _ (feasible_dictionary T full ts hf))⟩

end Grid.GreedyRun.TemplateWitness
