import GateWord

namespace Andreev.Unroll

open Andreev.Bit DG285.Grid

variable {I J : Type*} {A X Y : Type} [Fintype X] [Fintype Y]
  {x : I → List X} {y : J → List Y} {n r : I → ℕ} {g : ℕ}

/-- The sizes, table symbol and every source index are computed from
the input word, using one additional unary block number for the queries. -/
structure ProgramTime (x : I → List X) (p : ∀ i, Program A (n i) (r i)) : Prop where
  inputs : WordTime x (fun i => marks (n i))
  size : WordTime x (fun i => marks (r i))
  table : WordTime (fun k : (i : I) × Fin (r i) => wordPair (x k.1) (marks k.2.val))
    (fun k => [(p k.1).table k.2])
  ports : ∀ a : A, WordTime (fun k : (i : I) × Fin (r i) => wordPair (x k.1) (marks k.2.val))
    (fun k => marks ((p k.1).ports k.2 a).val)

variable {p : ∀ i, Program A (n i) (r i)}

theorem ProgramTime.query (h : ProgramTime x p) (f : J → I)
    (env : WordTime y (fun j => x (f j))) (t : ∀ j, Fin (r (f j)))
    (idx : WordTime y (fun j => marks (t j).val)) :
    WordTime y (fun j => [(p (f j)).table (t j)]) ∧
    ∀ a, WordTime y (fun j => marks ((p (f j)).ports (t j) a).val) := by
  let s (j : J) : (i : I) × Fin (r i) := ⟨f j,t j⟩
  exact ⟨(env.pair idx).trans (h.table.reindex s),
    fun a => (env.pair idx).trans ((h.ports a).reindex s)⟩

theorem block_gate_time [Fintype A] [DecidableEq A] (B : Library A g) (hg : 0 < g)
    {t j out : I → ℕ} (u : I → (A → Bool) → Bool) (i : I → Fin g)
    (ports : ∀ k, A → Fin (n k+1+t k))
    (e : ∀ k, j k = atGate (n k) g (t k) (i k).val)
    (hn : WordTime x (fun k => marks (n k)))
    (ht : WordTime x (fun k => marks (t k)))
    (ha : WordTime x (fun k => marks (out k)))
    (hw : ∀ b, WordTime x (fun k => marks (ports k b).val))
    (hu : WordTime x (fun k => [u k])) (hi : WordTime x (fun k => [i k])) :
    WordTime x (fun k => gateWord (out k)
      (translate hg (ports k) (i k) (e k) (B (u k) (i k)))) := by
  refine (hu.two hi Prod.mk).finiteCases ?_
  rintro ⟨f,a⟩
  let K := {k : I // (u k,i k) = (f,a)}
  have ea (k : K) : i k.val = a := congrArg Prod.snd k.property
  have ef (k : K) : u k.val = f := congrArg Prod.fst k.property
  have he (k : K) : j k.val = atGate (n k.val) g (t k.val) a.val := by rw [e,ea k]
  refine (translate_time hg a (B f a) (fun k : K => ports k.val) he
    (hn.reindex Subtype.val) (ht.reindex Subtype.val) (ha.reindex Subtype.val)
    (fun b => (hw b).reindex Subtype.val)).congr (fun _ => rfl) ?_
  intro k
  dsimp only
  simp only [ea k,ef k]
  have aux (b : Fin g) (eb : i k.val = b) (h : j k.val = atGate (n k.val) g (t k.val) b.val) :
      gateWord (out k.val) (translate hg (ports k.val) b h (B f b)) =
      gateWord (out k.val) (translate hg (ports k.val) (i k.val) (e k.val) (B f (i k.val))) := by
    subst b
    rfl
  exact aux a (ea k) (he k)

#print axioms ProgramTime.query
#print axioms block_gate_time

end Andreev.Unroll
