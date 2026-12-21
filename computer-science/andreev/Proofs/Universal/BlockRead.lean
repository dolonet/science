import ChildRead
import PrivateRead
import PackEmbedding

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two Andreev.Two.Affine

variable {F : Type} [Field F] [Algebra Bit F] [DecidableEq F] [CharP F 2]
  {m s d : ℕ}

theorem BitFrame.reads_block (e : BitFrame F m) (x : PackPoint s d ↪ F)
    (hx : ∀ i, x i = e.address i) (hm : d + 9 ≤ m) (f : PackPoint s d → F)
    (a : PackSite d) :
    e.reads x f (blockPoint s d a) =
      f (blockPoint s d (a.next false)) + e.alpha^(8 * packSlots d) *
      f (blockPoint s d (a.next true)) + e.alpha^(16 * packSlots d) * privateValue f a := by
  rw [reads, targetMap_active, e.neighbors_block x hx hm, e.added_block x hx, add_comm]

/-- Every first reading at the input, block and check sites is covered.
Private values for blocks without data are zero by the defining sum. -/
theorem BitFrame.reads_spec (e : BitFrame F m) (big : 2*s < 2^d) (room : d+12 ≤ m)
    (f : PackPoint s d → F) :
    let M := e.reads (e.embed big room)
    (∀ i, M f (.inl i) = 0) ∧
    (∀ i, M f (.inr (.inr i)) = f (.inl i)) ∧
    (∀ a, M f (blockPoint s d a) =
      f (blockPoint s d (a.next false)) + e.alpha^(8 * packSlots d) *
      f (blockPoint s d (a.next true)) + e.alpha^(16 * packSlots d) * privateValue f a) :=
  ⟨e.reads_input _ f,e.reads_check _ (e.embed_apply big room) f,
    e.reads_block _ (e.embed_apply big room) (by omega) f⟩

#print axioms BitFrame.reads_block
#print axioms BitFrame.reads_spec

end Andreev.Bit
