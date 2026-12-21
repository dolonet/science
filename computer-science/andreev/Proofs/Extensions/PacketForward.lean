import NodeValues
import PacketInverse

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}
  [∀ i, DecidableEq (K i)] {t : ∀ i, Tune (q i)}
  {M : ∀ i, Matrix (V i) (V i) (F i)} {s : ∀ i, Setting (b i) (g i) (t i) (M i)}

variable [Fintype A] (h : SettingClock x v f k s)

open DG29.TraceControls

theorem SettingClock.forward {d : ∀ i, V i → F i} (hd : MapTime x v f d) :
    MapTime x (fun i => Numbering.fin (g i).A.card) k
      (fun i j => ((s i).poly (d i)).coeff j.val) := by
  let len (i : I) := (g i).A.card
  let cap (i : I) := len i - 1
  let U (i : I) : Poly (K i) (len i) := ⟨_, ((s i).poly_fits (d i)).1⟩
  have count (i : I) : len i = cap i + 1 := (Nat.sub_add_cancel (h.nodes.positive i)).symm
  have deg : WordTime x (fun i => marks (cap i)) :=
    h.nodes.count.sub (WordTime.fixed x (marks 1))
  have tower := h.nodes.field
  have rs : SizeTime x (fun i => Numbering.fin (r i)) := tower.length
  have rows := (h.nodes.sites.prod h.nodes.sites).prod rs
  refine (tapeBelow (x := x) (f := k) count U).mp ?_
  refine tower.ext.recoverTape rows deg h.nodes.nodes (fun i => (b i).inj) ?_ (h.values hd)
  intro i
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, mul_comm, ← pow_two,
    ← (g i).size]
  exact Nat.sub_lt (h.nodes.positive i) Nat.zero_lt_one

#print axioms SettingClock.forward

end Andreev.Bit
