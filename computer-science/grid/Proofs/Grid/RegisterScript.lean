import Grid.RegisterSemantics

/-! Running the static syntax without constructing an expanded tree.
A consultation is supplied at every scope, including scopes with
freshly bound indices. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

variable {e : Engine} {v : ∀ i, Fin (x i).m → Bool}

def asks (x : Document l) (e : Engine) (u : Sub a b x.m x.t) (s : State a b) (f : Family) :=
  localCall (answer x.data (u.st s) f) e

def Free (e : Engine) (C : Context ι) := e = .plain ∨ ∀ i, (C i).vector = []

theorem Free.more (h : Free e C) (n : ι → ℕ) : Free e (indexed C n) :=
  h.imp_right fun he z => he z.1

def Consults (l : Limit) (e : Engine) :=
  ∀ {ι : Type} {a b : ℕ} {C : Context ι} {x : ι → Document l}
    {u : ∀ i, Sub a b (x i).m (x i).t}, Bound C x u → Free e C →
    ∀ (s : State a b) (f : Family), Runs e C (fun i => asks (x i) e (u i) s f)

def Visible (C : Context ι) (x : ι → Document l) (v : ∀ i, Fin (x i).m → Bool) :=
  (∀ i j, v i j = false) ∨ ∀ i j, v i j = bit (C i).vector j.val

theorem Visible.more (h : Visible C x v) (n : ι → ℕ) :
    Visible (indexed C n) (fun i => x i.1) (fun i => v i.1) := by
  rcases h with h|h
  · exact .inl (fun i => h i.1)
  · exact .inr (fun i => h i.1)

def interpret (x : Document l) (v : Fin x.m → Bool) (e : Engine)
    (u : Sub a b x.m x.t) (p : Script a b) :=
  (expand x.data v u p).eval (Direct.operation x.data e (answer x.data))

theorem script (F : Fields l) (Q : Consults l e) (p : Script a b)
    (h : Bound C x u) (hv : Visible C x v) (hw : Free e C) :
    Runs e C (fun i => interpret (x i) (v i) e (u i) p) := by
  induction p generalizing ι with
  | bit w => exact Runs.bit (Test.const w)
  | equal a b => exact Runs.bit (same_code F h a b)
  | narrow z k => exact Runs.bit (field_narrow F h z k)
  | consult s f => exact Q h hw s f
  | peek j =>
    have hp : Test C (fun i => v i ((u i).x j)) := by
      rcases hv with hf|hp
      · exact (Test.const false).congr (fun i => (hf i _).symm)
      · exact (h.cells j).peek.congr (fun i => (hp i _).symm)
    exact Runs.bit hp
  | flip _ ih => exact (ih h hv hw).flip
  | fork both _ _ ip iq => exact Runs.fork both (ip h hv hw) (iq h hv hw)
  | cells f p ih =>
    let n i := (x i).m
    exact Runs.many f (F.cells h.linked)
      (fun i j => interpret (x i) (v i) e ((u i).bindX j) p)
      (ih ((h.more n).bindX (fun z => z.2) (index C n)) (hv.more n) (hw.more n))
  | rows f p ih =>
    let n i := (x i).t
    have hc := row_code F (h.more n).linked (r:=fun z => z.2) (index C n)
    have ht := ih ((h.more n).bindY (fun z => z.2) (index C n)) (hv.more n) (hw.more n)
    have hh := Runs.branch hc ht (Runs.bit (Test.const (ReaderStep.every f)))
    apply (Runs.many f (F.terms h.linked)
      (fun i j => if rowOK (x i).data j then interpret (x i) (v i) e ((u i).bindY j) p
                  else ReaderStep.bit (ReaderStep.every f)) hh).congr
    intro i
    simp only [interpret,expand,Direct.raw,Dispatch.Tree.eval]
    apply congrArg (fun p : Fin (n i) → Step => ReaderStep.loop f p (n i) le_rfl)
    funext j
    split <;> rfl
  | refs z s p ih =>
    let n i := (x i).data.len (z.map (u i).y) s
    let r (i : ι) (j : Fin (n i)) := (x i).data.addr (z.map (u i).y) s j
    have hr := field_index F (h.more n) z s (fun j => j.2) (index C n)
    exact Runs.many .all (field_length F h z s)
      (fun i j => interpret (x i) (v i) e ((u i).bindX (r i j)) p)
      (ih ((h.more n).bindX (fun z => r z.1 z.2) hr) (hv.more n) (hw.more n))

end Grid.Register
