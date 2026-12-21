import SettingClock
import PacketDataTime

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

variable {d : ∀ i, V i → F i}

theorem SettingClock.outputAt (hd : MapTime x v f d) {p : ∀ i, (V i × V i) × Fin (r i)}
    (hp : ValueTime x (fun i => ((v i).prod (v i)).prod (Numbering.fin (r i))) p) :
    ValueTime x k (fun i => ((s i).output (d i)).eval ((b i).node (p i))) := by
  have tower := h.nodes.field
  have len : SizeTime x (fun i => Numbering.fin (r i)) := tower.length
  have j := hp.fst len
  have l := hp.snd len
  have read := h.tune.read (h.knobs.apply tower.ext.size j) (h.nodes.inputStart hd j)
  refine (tower.iter read l).congr (fun _ => rfl) ?_
  intro i
  have eq := ((s i).output_data (d i)).2 (p i).1 (p i).2
  rw [Extension.step_apply] at eq
  exact congrArg (fun z => marks ((k i).rank z).val) eq.symm

theorem SettingClock.values (hd : MapTime x v f d) :
    MapTime x (fun i => ((v i).prod (v i)).prod (Numbering.fin (r i))) k
      (fun i j => ((s i).poly (d i)).eval ((b i).node j)) := by
  have ns := h.nodes
  have len : SizeTime x (fun i => Numbering.fin (r i)) := ns.field.length
  refine MapTime.build _ ((ns.sites.prod ns.sites).prod len) ns.field.ext.size ?_
  intro U C _ w u p env hp
  have H := h.pull u env
  have ops := H.nodes.field.ext
  have data := hd.pull u env
  refine (ops.add (H.outputAt data hp) (ops.mul H.tune.beta
    (H.nodes.inputNode data hp))).congr (fun _ => rfl) ?_
  intro i
  simp only [Setting.poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

#print axioms SettingClock.outputAt
#print axioms SettingClock.values

end Andreev.Bit
