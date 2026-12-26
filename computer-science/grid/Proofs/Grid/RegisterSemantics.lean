import Grid.RegisterEquality

/-! Composition at the semantic boundary. Only queries delegated by
a compiled script on a valid input need to correspond to a geometric
question. The executable expressions are total on other states too. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

open Finset Succinct SuccinctCost Scan
variable {d B m t : ℕ} {X : Finset (Point (Fin d))} {r : List (Raw (Fin d) B)}
variable {D : Tape X r} {F : Book D}

def answer (A : Input B d m t) (u : State m t) (f : Family) (j : Direct.Job m) :=
  ((command A u f j).eval (base A) []).1

def root (A : Input B d m t) (e : Engine) (p : Program) :=
  (gen A e ⟨none,none,none,none,none,none⟩ p).eval (operation A e (answer A))

theorem eval_map {α β : Type} {g : α → β} {f : Dispatch.Action α} {h : Dispatch.Action β}
    (he : ∀ a, h (g a) = f a) (p : Dispatch.Tree α B) :
    (relabel g p).eval h = p.eval f := by
  induction p with
  | leaf a => exact he a
  | flip _ ih => simp only [relabel,Dispatch.Tree.eval,ih]
  | fork _ _ _ a b => simp only [relabel,Dispatch.Tree.eval,a,b]
  | many _ _ _ ih => simp only [relabel,Dispatch.Tree.eval,ih]

theorem answer_eq (P : Wire.Port F) (z : Wire.State X r) (f : Family) (j : Fetch.Job X) :
    answer (feed P) (erase z) f (question j) = Fetch.getBit P z f j := by
  rw [answer,command_code,coded,eval_map (base_eq P),Dispatch.lower_eval,
    (Fetch.perform_spec P z f j).1]
  rfl

theorem base_map (P : Wire.Port F) (e : Engine) (a : Dispatch.Op X r) :
    operation (feed P) e (answer (feed P)) (token a) = Dispatch.operation P e a := by
  cases a with
  | check z f => exact localCall_eq P z f _ e (answer_eq P z f)
  | _ => rfl

theorem root_fed (P : Wire.Port F) (e : Engine) (p : Program) (w : Bits) :
    (root (feed P) e p w).1 = Fetch.runTape P e p w := by
  let z : Wire.State X r := ⟨none,none,none,none,none,none⟩
  change ((gen (feed P) e (erase z) p).eval _ w).1 = _
  rw [gen_code,eval_map (base_map P e),Dispatch.compile_eval,Fetch.runTape_eq]
  rfl


theorem root_read (P : Wire.Port F) (e : Engine) (p : Program) :
    root (read P.bits (legal P)) e p = root (feed P) e p := by
  let K (z : BookTape.Layout) := z.cells ≤ z.bound ∧ z.terms ≤ z.bound ∧
    (∀ i : Fin z.terms, ∀ u, lengthAt P.bits (some i.val) u ≤ z.bound) ∧
    (∀ i : Fin z.terms, ∀ u j, j < lengthAt P.bits (some i.val) u →
      numberAt P.bits (some i.val) u j < z.cells)
  let eval (z : BookTape.Layout) (h : K z) :=
    root (B:=z.bound) (d:=z.dimension) (m:=z.cells) (t:=z.terms)
      ⟨P.bits,h.1,h.2.1,h.2.2.1,h.2.2.2⟩ e p
  have he (z w : BookTape.Layout) (hz : K z) (hw : K w) (h : z = w) :
      eval z hz = eval w hw := by subst w; rfl
  exact he (sizes P.bits) ⟨B,r.length,d,X.card,ScanDigits.width X.card⟩ (legal P)
    ⟨D.listing.cells,D.listing.terms,(feed P).lengths,(feed P).valid⟩ (Fetch.read_header _)

theorem root_eq (x : Document l) (e : Engine) (p : Program) (w : Bits) :
    (root x.data e p w).1 = Recognize.test l.policy e p x.bits w := by
  obtain ⟨d,B,n,r,D,F,hd,hn,hv,hr⟩ := (RectReader.exact_port l.policy x.bits).mp x.valid
  let P : Wire.Port F := ⟨x.bits,hv⟩
  change (root (read P.bits (legal P)) e p w).1 =
    (RectReader.checkRecognition l.policy P.bits e p w).getD e.reverse
  rw [root_read,root_fed,RectReader.checkRecognition_eq _ P hd hn hr]; rfl

end Grid.Register
