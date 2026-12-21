import SafeCheck
import ComputePaths
import TimedRoutes

namespace Andreev.Bit

open Andreev.Word Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {N K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (N i)]
  {n : ∀ i, Numbering (N i)} {e : ∀ i, Numbering (K i)}
  {a b : ∀ i, N i → K i}
  {r : ∀ i, Option (K i) → Option (K i) → Finset (Option (K i))}
  {c : ∀ i, K i} {S : ∀ i, Finset (Option (K i))} {B : I → ℕ}

theorem FieldTime.selectPaths (field : FieldTime x e)
    (hc : ValueTime x e c) (hs : TestTime x (fun i => (e i).option) (fun i a => a ∈ S i))
    (hr : RouteTime x e r) (ht : ∀ i, Table (c i) (S i) (r i) (B i))
    (nz : ∀ i, c i ≠ 0) (pos : ∀ i, 1 ≤ B i)
    (l : SizeTime x n) (ha : MapTime x n e a) (hb : MapTime x n e b)
    (hab : ∀ i j, a i j ≠ b i j)
    (hq : ∀ i, (256 * (Fintype.card (N i) + 1) * B i)^2 ≤ Fintype.card (K i)) :
    ∃ (g : ∀ i, K i → Option (K i)) (P : ∀ i, N i → Finset (Option (K i))),
      MapTime x e (fun i => (e i).option) g ∧
      TestTime x (fun i => (n i).prod (e i).option) (fun i p => p.2 ∈ P i p.1) ∧
      ∀ i, (∀ j, g i (a i j) ∈ P i j ∧ g i (b i j) ∈ P i j ∧
        Joined (c i) (P i j) ∧ (P i j).card ≤ 2 * B i) ∧
        safePaths (a i) (b i) (c i) (P i) := by
  obtain ⟨σ,time,ok⟩ := hs.sampleTime field.size field.size.option (fun i => (ht i).1)
  let loc (i : I) (s : Seed (K i)) := σ i ∘ Andreev.Routing.label s
  let paths (i : I) (s : Seed (K i)) (j : N i) :=
    r i (loc i s (a i j)) (loc i s (b i j))
  let good (i : I) (s : Seed (K i)) := safePaths (a i) (b i) (c i) (paths i s)
  have ex (i : I) : ∃ s, good i s :=
    safe_seed (a i) (b i) (hab i) (ht i) (nz i) (pos i) (hq i) (σ i) (ok i).1 (ok i).2
  have test : TestTime x (fun i => (e i).seed) good := by
    refine TestTime.build _ field.size.seed ?_
    intro J D _ y u s env arg
    have fld := field.pull u env
    have idx := l.pull u env
    have left := ha.pull u env
    have right := hb.pull u env
    have hg := fld.locations arg (time.pull u env)
    have mem := (hr.pull u env).paths fld.size idx left right hg
    exact fld.safeCheck (hc.pull u env) idx left right mem
  let seed (i : I) := (e i).seed.first (good i) (ex i)
  have sites := field.locations (test.first field.size.seed ex) time
  refine ⟨fun i => loc i (seed i),fun i => paths i (seed i),sites,
    hr.paths field.size l ha hb sites,fun i => ⟨?_,(e i).seed.first_spec (good i) (ex i)⟩⟩
  intro j
  exact (ht i).2.1 _ ((ok i).1 _) _ ((ok i).1 _)

#print axioms FieldTime.selectPaths

end Andreev.Bit
