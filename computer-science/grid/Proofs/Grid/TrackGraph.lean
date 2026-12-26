import Grid.TrackGraphCommand

/-! A logarithmic bound on the actual local work tracks gives a single
ordinary work tape of logarithmic length. Finite control makes one choice
per source step and carries only the scanned symbols of those tracks. -/
namespace Grid.TrackGraph

open Closed
variable {r q choices : ℕ}
variable (P : Program r q choices) (x : List Bool)

abbrev PhysicalReach (K : ℕ) (u : Picture r q x.length (span K x.length)) :=
  Relation.ReflTransGen (Picture.Step P x.get) (Picture.start K x.length) u

abbrev PhysicalAccepts (K : ℕ) := ∃ u, PhysicalReach P x K u ∧ accepting P u.control

private theorem track_bound {K : ℕ}
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    {s : State r q} (hs : P.Reach x s) (i : Fin r) :
    position (s.2.work i) < span K x.length := by
  have h := (position_le _).trans (H x s hs i)
  have hp : 0 < LogGraph.logWidth x.length := Nat.succ_pos _
  dsimp only [span]
  rw [Nat.add_mul,Nat.one_mul]
  omega

private theorem space_pos (K n : ℕ) : 0 < span K n :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

variable {P x}

private theorem macro_step {K : ℕ}
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    {s t : State r q} (hs : P.Reach x s) (hN : s.1 ∉ P.accepting) (ht : P.Step s t) :
    ∃ steps, Walk P x.get steps
      (readyAt s (P.reachable_source hs) (space_pos K x.length))
      (readyAt t (P.reachable_source (.tail hs ht)) (space_pos K x.length)) := by
  let hW := space_pos K x.length
  let h := P.reachable_source hs
  have hp := track_bound P x H hs
  obtain ⟨pfx,hp'⟩ := prepare P x s h hW hp hN
  obtain ⟨k,c,hc,rfl⟩ := ht
  have hn := track_bound P x H (.tail hs ⟨k,c,hc,rfl⟩)
  obtain ⟨v,j,hv,htail⟩ := command_tail P x s h hW c hp hn
  have he := (select_exact P x s h hW v).mpr ⟨k,c,hc,hv⟩
  have hw := hp'.walk.prepend (Walk.cons he htail.walk)
  exact ⟨_,hw⟩

private theorem physical_complete {K : ℕ}
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    (ha : P.Accepts x) : PhysicalAccepts P x K := by
  let hW := space_pos K x.length
  obtain ⟨t,ht,hq⟩ := ha
  have invariant {s : State r q} (hs : P.Reach x s) :
      PhysicalAccepts P x K ∨ PhysicalReach P x K (readyAt s (P.reachable_source hs) hW) := by
    induction hs with
    | refl => exact .inr ((boot P x K).walk.reach)
    | @tail s t hs ht ih =>
      rcases ih with ih|ih
      · exact .inl ih
      · by_cases Hs : s.1 ∈ P.accepting
        · exact .inl ⟨_,ih,Hs⟩
        · obtain ⟨_,h⟩ := macro_step H hs Hs ht
          exact .inr (ih.trans h.reach)
  rcases invariant ht with h|h
  · exact h
  · exact ⟨_,h,hq⟩

private theorem sound_from_ready {K : ℕ}
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    (u : Picture r q x.length (span K x.length)) (hu : accepting P u.control) (time : ℕ)
    (s : State r q) (hs : P.Reach x s)
    (hw : Walk P x.get time (readyAt s (P.reachable_source hs) (space_pos K x.length)) u) : P.Accepts x := by
  induction time using Nat.strong_induction_on generalizing s with
  | h time ih =>
    by_cases hN : s.1 ∈ P.accepting
    · exact ⟨s,hs,hN⟩
    · let h := P.reachable_source hs
      let hW := space_pos K x.length
      have hp := track_bound P x H hs
      obtain ⟨pfx,hh⟩ := prepare P x s h hW hp hN
      obtain ⟨j,hj,hwalk⟩ := hh.split hw hu
      cases hwalk with
      | nil => exact (show False from hu).elim
      | @cons v _ _ _ a g =>
        obtain ⟨k,c,hc,hv⟩ := (select_exact P x s h hW _).mp a
        let t := Program.applyCommand s c
        have hs' : P.Reach x t := .tail hs ⟨k,c,hc,rfl⟩
        have ht := track_bound P x H hs'
        obtain ⟨z,l,hz,hl⟩ := command_tail P x s h hW c hp ht
        have he : z = _ := Option.some.inj (hz.symm.trans hv)
        subst z
        obtain ⟨j',hj',hg⟩ := hl.split g hu
        exact ih j' (by omega) t hs' hg

private theorem physical_sound {K : ℕ}
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    (ha : PhysicalAccepts P x K) : P.Accepts x := by
  obtain ⟨u,hr,hu⟩ := ha
  obtain ⟨n,hw⟩ := Walk.of_reach hr
  have hb : Forces P x.get 1 (Picture.start K x.length)
      (readyAt (P.startOn x) rfl (space_pos K x.length)) := boot P x K
  obtain ⟨j,_,hj⟩ := hb.split hw hu
  exact sound_from_ready H _ hu j _ .refl hj

theorem exact (P : Program r q choices) (K : ℕ)
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    (x : List Bool) : LogGraph.Accepts (machine P K) x.get ↔ P.Accepts x :=
  (exact_picture P K x).trans ⟨physical_sound H,physical_complete H⟩

theorem inNL (P : Program r q choices) (H : P.LogBound) {L : Languages.Language}
    (h : ∀ x, L x ↔ P.Accepts x) : Languages.InNL L := by
  obtain ⟨K,hK⟩ := H
  exact ⟨_,_,machine P K,fun x => (h x).trans (exact P K hK x).symm⟩

end Grid.TrackGraph
