import OddClock

namespace Andreev.OddPack

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}

theorem Clock.offsetsMap (h : Clock x f g) :
    MapTime x (fun _ => offsets) f (fun i => offset (g i).H (g i).T (g i).θ) := by
  refine MapTime.build _ (offsets_size x) h.ops.size ?_
  intro J B _ y r u env arg
  have ops := h.ops.pull r env
  have width := env.trans (h.width.reindex r)
  have height := env.trans (h.height.reindex r)
  have axis := h.axis.pull r env
  have finSize : SizeTime y (fun _ => Numbering.fin 2) := WordTime.fixed y (marks 2)
  have boolSize : SizeTime y (fun _ => Numbering.bool) := WordTime.fixed y (marks 2)
  have flagsSize := boolSize.prod finSize
  have tailSize := finSize.prod flagsSize
  change ValueTime y (fun _ => (Numbering.fin 64).prod
    ((Numbering.fin 2).prod (Numbering.bool.prod (Numbering.fin 2)))) u at arg
  have residue : WordTime y (fun j => marks (u j).1.val) := arg.fst tailSize
  have tail := arg.snd tailSize
  have top : WordTime y (fun j => marks (u j).2.1.val) := tail.fst flagsSize
  have flags := tail.snd flagsSize
  have carry : WordTime y (fun j => marks (u j).2.2.2.val) := flags.snd finSize
  have incoming : ValueTime y (fun j => f (r j))
      (fun j => ((u j).2.2.1.toNat : F (r j))) := by
    refine (ValueTime.cond (flags.fst finSize).toSymbol ops.one ops.zero).congr
      (fun _ => rfl) ?_
    intro j
    cases hb : (u j).2.2.1 <;> simp [hb, Bool.toNat]
  have next := (residue.add (WordTime.fixed y (marks 1))).mod (WordTime.fixed y (marks 64))
  have startTime := ops.natCast ((WordTime.fixed y (marks 128)).mul width)
  have twice := ops.mul (ops.natCast (WordTime.fixed y (marks 2))) (ops.natCast residue)
  have level := ops.sub (ops.sub (ops.natCast next) twice) (ops.natCast carry)
  have upper := ops.sub (ops.natCast carry) (ops.mul (ops.natCast height) (ops.natCast top))
  simpa only [offset, start, Nat.cast_ofNat] using
    ops.add (ops.add (ops.add (ops.neg startTime) (ops.mul (ops.natCast width) level))
      incoming) (ops.mul axis upper)

end Andreev.OddPack

#print axioms Andreev.OddPack.Clock.offsetsMap
