import ExactVisits
import ExactTime
import ExactDensity
import ExactPick
import ExactWalk
import RoutePredicate

namespace Andreev.Bit

open Andreev.Word

theorem ShortFamily.third {F : Type} [Field F] [Fintype F] [DecidableEq F] {l : ℕ}
    (t : ShortFamily F l) :
    Fintype.card (Option F) ^ 2 < 3 * ∑ x, (t.images x).card := by
  refine Andreev.ExactRoute.images_dense (fun i => walk t.c (t.w i))
    Fintype.card_option ?_
  intro i j h
  convert walk_agreement t.nz (fun eq => h (t.distinct eq)) using 4

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {L : I → ℕ}

/-- The two index maps give the route words in opposite directions.
The length estimate holds for every bound, including the actual maximum. -/
theorem FieldTime.exactRoutes (field : FieldTime x e)
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Fintype.card (K i) ≤ 2^L i)
    (hq : ∀ i, 2 + 4*(10*L i)^2 ≤ Fintype.card (K i)) :
    ∃ (t : ∀ i, ShortFamily (K i) (L i)) (S : ∀ i, Finset (Option (K i)))
      (f g : ∀ i, (Option (K i) × Option (K i)) → K i),
      let r := fun i a b => trail (t i).c a ((t i).w (f i (a,b))) ∪
        trail (t i).c b ((t i).w (g i (b,a)))
      ValueTime x e (fun i => (t i).c) ∧ WordsTime x e (fun i => (t i).w) ∧
      TestTime x (fun i => (e i).option) (fun i a => a ∈ S i) ∧
      MapTime x (fun i => (e i).option.prod (e i).option) e f ∧
      MapTime x (fun i => (e i).option.prod (e i).option) e g ∧
      RouteTime x e r ∧ ∀ i,
        (S i).card = (Fintype.card (K i) + 1 + 5) / 6 ∧
        ∀ D, (∀ a, ((t i).w a).length ≤ D) →
          (∀ a ∈ S i, ∀ b ∈ S i,
            walk (t i).c ((t i).w (f i (a,b))) a = walk (t i).c ((t i).w (g i (b,a))) b ∧
            ∃ p : List (Option (K i)), p.head? = some a ∧ p.getLast? = some b ∧
              p.Chain' (Andreev.ExactRoute.Adjacent (t i).c) ∧
              p.toFinset = r i a b ∧ p.length - 1 ≤ 2*D) ∧
          (∀ z, ((S i ×ˢ S i).filter fun p => z ∈ r i p.1 p.2).card ≤
            24*Fintype.card (K i)*(D+1)) := by
  obtain ⟨t,hc,hw⟩ := field.shortFamily len hl hlen hq
  have n := field.size.option
  have images := field.images hc hw
  obtain ⟨S,hs,hh⟩ := images.selectSix n (fun i => (t i).third)
  obtain ⟨m,hm,balanced⟩ := images.twelveTable n hs (fun i => (hh i).2)
  obtain ⟨f,hf,hit⟩ := field.walkIndex hc hw hs hm (fun i a ha b hb =>
    (Finset.mem_inter.mp ((balanced i).1 a ha b hb)).1)
  obtain ⟨g,hg,back⟩ := field.walkIndex hc hw hs (hm.swapDom n n n) (fun i b hb a ha =>
    (Finset.mem_inter.mp ((balanced i).1 a ha b hb)).2)
  refine ⟨t,S,f,g,hc,hw,hs,hf,hg,field.joinTrails hc hw hf hg,?_⟩
  intro i
  refine ⟨by simpa only [Fintype.card_option] using (hh i).1,?_⟩
  intro D hD
  constructor
  · intro a ha b hb
    have eq := (hit i a ha b hb).trans (back i b hb a ha).symm
    exact ⟨eq,Andreev.ExactRoute.exists_bounded_walk_of_meeting _ _ _ _ _ eq (hD _) (hD _)⟩
  · exact Andreev.ExactRoute.visits (t i).nz (t i).w hD (S i) (fun a b => m i (a,b))
      (balanced i) (fun a b => f i (a,b)) (fun b a => g i (b,a)) (hit i) (back i)

#print axioms ShortFamily.third
#print axioms FieldTime.exactRoutes

end Andreev.Bit
