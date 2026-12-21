import Regions

namespace Andreev.Routing

variable {A Y Z : Type} [DecidableEq Y] [DecidableEq Z]

def trimLeft (F : Finset A) (l : A → Y) (r : A → Z) (x : ↥F) :
    (↥(F.image l)) ⊕ (↥(F.image r)) :=
  .inl ⟨l x, Finset.mem_image_of_mem _ x.property⟩

def trimRight (F : Finset A) (l : A → Y) (r : A → Z) (x : ↥F) :
    (↥(F.image l)) ⊕ (↥(F.image r)) :=
  .inr ⟨r x, Finset.mem_image_of_mem _ x.property⟩

end Andreev.Routing
