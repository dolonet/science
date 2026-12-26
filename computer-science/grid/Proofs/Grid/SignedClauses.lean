import Grid.SignedGraph

/-! A fresh internal bit per clause suffices to realize all eight sign patterns
with width three and at most two literals of each sign. -/
namespace Grid.Complexity.Guard
open Finset Row Succinct ThreeSAT
variable {m k : ℕ}

def clausesAt (j : Fin k) (c : Clause m) : Finset (Step (m+k)) :=
  let a := interior (c.1.1.castAdd k)
  let b := interior (c.2.1.1.castAdd k)
  let d := interior (c.2.2.1.castAdd k)
  let y := interior (j.natAdd m)
  match c.1.2,c.2.1.2,c.2.2.2 with
  | true, true, true => {fork (s _) a y, fork y b d}
  | true, true, false => {fork d a b}
  | true, false, true => {fork b a d}
  | true, false, false => {join b d a}
  | false, true, true => {fork a b d}
  | false, true, false => {join a d b}
  | false, false, true => {join a b d}
  | false, false, false => {join a b y, join y d (t _)}

def witness (z : Image m) (c : Clause m) :=
  if c.1.2 then !(z c.1.1) else z c.1.1 && z c.2.1.1

def restrictOld (k : ℕ) (x : Image (m+k+3)) : Image m :=
  fun i => x (interior (i.castAdd k))

theorem clausesAt_imp (j : Fin k) (c : Clause m) (x : Image (m+k+3))
    (hs : x (s _) = true) (ht : x (t _) = false)
    (hu : ∀ u ∈ clausesAt j c, ¬ fires u x) : satisfies (restrictOld k x) c := by
  rcases c with ⟨⟨a,p⟩,⟨b,q⟩,⟨d,r'⟩⟩
  cases p <;> cases q <;> cases r' <;>
    simp [clausesAt,forall_mem_insert,join_ok,fork_ok,hs,ht,
          satisfies,sat,restrictOld] at hu ⊢ <;>
    by_contra he <;> simp only [not_or,Bool.not_eq_true,Bool.not_eq_false] at he <;>
    obtain ⟨h₁,h₂,h₃⟩ := he <;> simp [h₁,h₂,h₃] at hu

def liftAll (F : Formula m k) (z : Image m) : Image (m+k+3) :=
  extend (Fin.addCases z (fun j => witness z (F j)))

theorem clausesAt_rev (F : Formula m k) (z : Image m) (j : Fin k)
    (hc : satisfies z (F j)) : ∀ u ∈ clausesAt j (F j), ¬ fires u (liftAll F z) := by
  obtain ⟨⟨a,p⟩,⟨b,q⟩,⟨d,r'⟩,he⟩ :
    ∃ a b d, F j = (a,b,d) := ⟨_,_,_,rfl⟩
  rw [he] at hc ⊢
  cases p <;> cases q <;> cases r' <;>
    simp [clausesAt,forall_mem_insert,join_ok,fork_ok,liftAll,he,witness,
          satisfies,sat] at hc ⊢ <;>
    rcases hc with h|h|h <;> simp [h]

  exact fun ha hb => ⟨ha,hb⟩

def clausesQ (F : Formula m k) := univ.biUnion (fun j => clausesAt j (F j))

theorem clausesQ_iff (F : Formula m k) : possible (clausesQ F) ↔ Sat F := by
  constructor
  · rintro ⟨x,hs,_,ht,h⟩
    exact ⟨restrictOld k x,fun j => clausesAt_imp j _ x hs ht
      (fun u hu => h u (mem_biUnion.mpr ⟨j,mem_univ _,hu⟩))⟩
  · rintro ⟨z,hz⟩
    refine ⟨liftAll F z,extend_s _,extend_r _,extend_t _,?_⟩
    intro u hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    exact clausesAt_rev F z j (hz j) _ hj

def limited {n : ℕ} (u : Step n) := u.pos.Nonempty ∧ bounded 2 2 3 u

theorem join_limited {n : ℕ} (a b c : Fin (n+3)) : limited (join a b c) :=
  ⟨by simp [join],(basic_join ..).mono le_rfl (by decide) le_rfl⟩

theorem fork_limited {n : ℕ} (a b c : Fin (n+3)) : limited (fork a b c) :=
  ⟨by simp [fork],(basic_fork ..).mono (by decide) le_rfl le_rfl⟩

theorem clausesAt_spec (j : Fin k) (c : Clause m) :
    (clausesAt j c).card ≤ 2 ∧ ∀ u ∈ clausesAt j c, limited u := by
  rcases c with ⟨⟨a,p⟩,⟨b,q⟩,⟨d,r'⟩⟩
  cases p <;> cases q <;> cases r' <;>
    simp [clausesAt,forall_mem_insert,join_limited,fork_limited] <;>
    exact (card_insert_le ..).trans (by simp)

theorem signed_unsat (F : Formula m k) :
    let Q := clausesQ F
    represents Q (¬ Sat F) ∧ Clean (cells (m+k+3)) (output Q) ∧
    (output Q).card ≤ m + 3*k + 4 ∧ ∀ u ∈ output Q, bounded 2 2 3 u := by
  have H : ∀ u ∈ clausesQ F, limited u := by
    intro u hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    exact (clausesAt_spec j _).2 u hj
  obtain ⟨hc,hl,hw⟩ := output_spec (by decide) (by decide) (by decide)
    (fun u hu => (H u hu).2)
  refine ⟨represent (fun u hu => (H u hu).1) (clausesQ_iff F).not,hc,hl.trans ?_,hw⟩
  have h : (clausesQ F).card ≤ k*2 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun j _ => (clausesAt_spec j _).1)).trans ?_)
    simp
  omega

end Grid.Complexity.Guard
