import PaperSitesControls
import ControlTail
import LinearAnswer

namespace Andreev.Paper

open Andreev.Bit Andreev.Bit.PaperSites Andreev.Two DG29.TraceControls

/-- The first readings of a polynomial under the local auxiliary constraints. -/
def twoReadingsFits (i : PaperSites.Request) {Y : Type} {T : Finset i.fld.K}
    (S : RowSystem i.fld.F i.fld.K i.X Y i.D i.R T)
    (a : i.X → i.fld.F) (Z : Poly i.fld.K i.ell) : Prop :=
  S.polyAuxiliary Z.val = 0 ∧ S.polyFirst Z.val = a

/-- Lemma 13. The full output tables, address count, and transfer guarantee
refer to the same row system. Only the reading and test tables can depend on weights. -/
theorem lemma13 :
    ∃ (q : ∀ i : PaperSites.Request, SquareField i.fld.F i.fld.K)
      (g : ∀ i, Geometry (q i) i.u i.activeReflection)
      (S : ∀ i, RowSystem i.fld.F i.fld.K i.X (g i).Aux i.D i.R (g i).T),
      GeometryTime PaperSites.Request.geometryWord PaperSites.Request.e PaperSites.Request.activeNumber
        (fun i => i.fld.f) (fun i => i.fld.k) g ∧
      OrderTime (fun i => i.fld.k.size) PaperSites.Request.word (fun i =>
        rowWord i.e (auxNumber i.activeNumber i.fld.f (g i)) i.fld.f i.fld.k (S i)) ∧
      ∀ i, (g i).T.card = 2 * i.ell ∧ (S i).site = i.part ∧ (S i).address = (g i).address ∧
        (∀ a, ∃! Z, twoReadingsFits i (S i) a Z) ∧
        (∀ a Z, twoReadingsFits i (S i) a Z →
          (S i).polySecond Z.val = neighbors i.u i.rho i.weight a) := by
  obtain ⟨q, g, S, geometry, time, spec⟩ := PaperSites.Request.twoReadings
  refine ⟨q, g, S, geometry, time, ?_⟩
  intro i
  obtain ⟨card, sites, addresses, transfer⟩ := spec i
  refine ⟨card, sites, addresses, ?_, ?_⟩
  · intro a
    obtain ⟨Z, aux, first, _, unique⟩ := transfer a
    exact ⟨Z, ⟨aux, first⟩, fun W h => unique W h.1 h.2⟩
  · intro a W fit
    obtain ⟨Z, _, _, second, unique⟩ := transfer a
    rw [unique W fit.1 fit.2]
    exact second

/-- The unprogrammed selected second readings. -/
def baseReadout (i : ControlRequest) (a : i.X → i.fld.F) : i.B → Bit :=
  fun j => i.coords (i.M a (i.bitSite j).1) (i.bitSite j).2

/-- Lemma 15. The listed checks, switches, and invertible shift are those
computed by the machine. The selected bits and all passing polynomials
use the same input basis and row system. -/
theorem lemma15 :
    ∃ c : ∀ i : ControlRequest, i.Answer,
      OrderTime (fun i => i.fld.k.size) ControlRequest.word (fun i => i.answerWord (c i)) ∧
      ∀ i,
        let result := c i
        let Φ : (result.switches → Bit) ≃ₗ[Bit] (i.B → Bit) := result.shift
        Nat.card result.checks = (4 * i.ell - Fintype.card i.D) * i.m ∧
        Nat.card result.switches = Fintype.card i.B ∧
        (∀ a u, ∃! U : Poly i.fld.K (3 * i.ell), result.Fits a u U) ∧
        (∀ a u U, result.Fits a u U →
          i.S.readout (3 * i.ell) i.coords i.pi U = baseReadout i a + Φ u) ∧
        (∀ v : result.switches, Function.Surjective (symbolCheck i.cardK i.T v.val.val.val)) ∧
        (∀ a u U, result.Fits a u U →
          ((∃ Z : Poly i.fld.K i.ell, ∀ t ∈ i.T, Z.val.eval t = squareRoot (U.val.eval t)) ↔ u = 0)) ∧
        (∀ a u U, result.Fits a u U → ∀ v : Outside i.T,
          check i.cardK i.ell i.T v.val U =
            check i.cardK i.ell i.T v.val (result.answer 0 u)) := by
  obtain ⟨c, time⟩ := ControlRequest.independent
  refine ⟨c, time, ?_⟩
  intro i
  let r := c i
  refine ⟨r.total, r.count, r.unique, fun a u U h => r.offset a u U h.1 h.2,
    r.both, fun _ _ _ h => r.root_samples_iff h, ?_⟩
  intro a u U h v
  rw [r.eq_answer h, r.answer_split, map_add, r.answer_zero a v, zero_add]
  rfl

#print axioms lemma13
#print axioms lemma15

end Andreev.Paper
