import PaperGraphConstruction
import PaperMenu

namespace Andreev.Bit.PaperGraph

open Andreev.Network Andreev.Projection Andreev.Bit.PaperMenu
open DG285.Membership.FieldInput

namespace Request

abbrev tests (i : Request) := Fin i.m → Bool → Prop

def scale (i : Request) := i.q + i.N

def colors (i : Request) (a : Fin i.n → ZMod 3) : List Bool :=
  array (Numbering.fin i.n) colorNum a

end Request

variable {I : Type} (s : I → Request)

abbrev Choice := Σ i : I, (s i).tests
abbrev Input := Σ a : Choice s, Colors (s a.1).graph a.2
abbrev Output (r : ∀ i, (s i).Table) := Σ a : Choice s, Fits (r a.1) a.2

/-- The first machine fixes the addresses and both lists before seeing
any tests. Selection accepts two bits per edge, possibly both zero.
Neither direction of the bijection needs the test mask on a promised input. -/
structure Cost (r : ∀ i, (s i).Table) : Prop where
  table : OrderTime (fun i => (s i).scale) (fun i => (s i).word)
    (fun i => lists (Numbering.fin (s i).m) (s i).number (r i))
  select : OrderTime (fun a : Choice s => (s a.1).scale)
    (fun a => wordPair (s a.1).word (mask (Numbering.fin (s a.1).m) a.2))
    (fun a => bits ((s a.1).number.prod (s a.1).number) (fun p => p.2 ∈ (r a.1).menu a.2 p.1))
  forward : OrderTime (fun a : Input s => (s a.1.1).scale)
    (fun a => wordPair (s a.1.1).word ((s a.1.1).colors a.2.val))
    (fun a => let P := (r a.1.1).forTests a.1.2 a.2
              coeffs (s a.1.1).number P.val P.property.1)
  inverse : OrderTime (fun a : Output s r => (s a.1.1).scale)
    (fun a => wordPair (s a.1.1).word (coeffs (s a.1.1).number a.2.val a.2.property.1))
    (fun a => (s a.1.1).colors (((r a.1.1).forTests a.1.2).symm a.2).val)

abbrev Timed (r : ∀ i, (s i).Table) : Prop := Request.TableTime s r

variable {s} {r : ∀ _i, (s _i).Table}

/-- Supply the same graph with extra input, retaining the very same table. -/
theorem Timed.extra (h : Timed s r) {J A : Type} [Fintype A] {y : J → List A}
    (j : J → I) (env : WordTime y (fun t => (s (j t)).word)) :
    GraphTableTime y (fun t => Numbering.fin (s (j t)).n)
      (fun t => watchNum (Numbering.fin (s (j t)).n) (Numbering.fin (s (j t)).m))
      (fun t => (s (j t)).number) (fun t => r (j t)) := by
  refine ⟨h.address.pull j env, h.cells.pull j env, h.bits.pull j env, ?_⟩
  intro L B _ z t a arg color
  exact h.forward L (fun l => j (t l)) a (arg.trans (env.reindex t)) color

theorem Timed.writes (h : Timed s r) :
    WordTime (fun i => (s i).word)
      (fun i => lists (Numbering.fin (s i).m) (s i).number (r i)) := by
  obtain ⟨addr, parts⟩ := h.originalRows (Request.graphTime s).edges (Request.fieldTime s).size
  exact WordTime.pair h.cells (WordTime.pair addr (WordTime.pair (parts false) (parts true)))

theorem Timed.selects (h : Timed s r) :
    WordTime (fun a : Choice s => wordPair (s a.1).word (mask (Numbering.fin (s a.1).m) a.2))
      (fun a => bits ((s a.1).number.prod (s a.1).number) (fun p => p.2 ∈ (r a.1).menu a.2 p.1)) := by
  let j (a : Choice s) := a.1
  have x := WordTime.self (fun a : Choice s =>
    wordPair (s a.1).word (mask (Numbering.fin (s a.1).m) a.2))
  have env := x.left
  exact (h.extra j env).testMenu ((Request.graphTime s).edges.pull j env)
    ((Request.fieldTime s).size.pull j env) (fun a => a.2)
    (fun b => by cases b; exact x.right.left; exact x.right.right)

#print axioms Cost
#print axioms Timed.extra
#print axioms Timed.writes
#print axioms Timed.selects

end Andreev.Bit.PaperGraph
