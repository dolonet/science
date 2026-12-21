import WalkTime
import WidthCode
import Prefixes

namespace Andreev.Bit

open Andreev.Word

universe u

variable {I : Type u} {A : Type} {x : I → List A}
  {K : I → Type} {e : ∀ i, Numbering (K i)} {L : I → ℕ}

theorem Numbering.size_card {V : Type} [Fintype V] (f : Numbering V) :
    f.size = Fintype.card V := by
  simpa using Fintype.card_congr f.elem

def candidateNum {V : Type} (f : Numbering V) (l : ℕ) :=
  f.prod (Numbering.fin (10*l))

def candidateCode {V : Type} (f : Numbering V) (l : ℕ) (z : V × Fin (10*l)) :=
  encode (widthBits (f.rank z.1).val l) ++ repeatedBlock z.2.val

theorem candidate_length {V : Type} (f : Numbering V) (l : ℕ) (z : V × Fin (10*l)) :
    (candidateCode f l z).length ≤ 34*l := by
  rw [candidateCode, List.length_append, repeatedBlock_length]
  have h := encode_length (widthBits (f.rank z.1).val l)
  rw [widthBits_length] at h
  have := z.2.isLt
  omega

/-- Uniform access to a word at a supplied rank. -/
def WordsTime (x : I → List A) (e : ∀ i, Numbering (K i)) (w : ∀ i, K i → List Bool) :=
  ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (s : J → I) (a : ∀ j, K (s j)),
    WordTime y (fun j => x (s j)) → ValueTime y (fun j => e (s j)) a →
    WordTime y (fun j => w (s j) (a j))

variable [Fintype A]

theorem WordsTime.pull {J : Type u} {B : Type} [Fintype B] {y : J → List B}
    {w : ∀ i, K i → List Bool} (h : WordsTime x e w)
    (s : J → I) (env : WordTime y (fun j => x (s j))) :
    WordsTime y (fun j => e (s j)) (fun j => w (s j)) := by
  intro T D _ z t a base arg
  exact h T (s ∘ t) a (base.trans (env.reindex t)) arg

theorem WordTime.blocks {n : I → ℕ} (h : WordTime x (fun i => marks (n i))) :
    WordTime x (fun i => repeatedBlock (n i)) := by
  refine (h.trans (WordTime.bind _ (fun _ => [false,true,true]))).congr (fun _ => rfl) ?_
  intro i
  induction n i with
  | zero => rfl
  | succ k ih => rw [marks_succ, List.cons_bind, ih, repeatedBlock]

theorem WordTime.candidateSize (hl : WordTime x (fun i => marks (L i))) (sz : SizeTime x e) :
    SizeTime x (fun i => candidateNum (e i) (L i)) :=
  sz.prod (WordTime.mul (WordTime.fixed x (marks 10)) hl)

theorem WordTime.candidateWords (hl : WordTime x (fun i => marks (L i))) (e : ∀ i, Numbering (K i)) :
    WordsTime x (fun i => candidateNum (e i) (L i)) (fun i => candidateCode (e i) (L i)) := by
  intro J B _ y s a env arg
  have l := env.trans (hl.reindex s)
  have size : SizeTime y (fun j => Numbering.fin (10*L (s j))) :=
    WordTime.mul (WordTime.fixed _ (marks 10)) l
  exact ((WordTime.widthCode (arg.fst size) l).encodeWord).append (WordTime.blocks (arg.snd size))

#print axioms Numbering.size_card
#print axioms candidateNum
#print axioms candidateCode
#print axioms candidate_length
#print axioms WordsTime
#print axioms WordsTime.pull
#print axioms WordTime.blocks
#print axioms WordTime.candidateSize
#print axioms WordTime.candidateWords

end Andreev.Bit
