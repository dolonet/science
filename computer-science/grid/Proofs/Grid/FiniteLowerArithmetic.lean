import Grid.FiniteAdder
import Grid.FiniteLowerInterface

/-! The three physical numeric instructions use the same framed
interface as structural instructions. -/
namespace Grid.FiniteLower
open FiniteAdder

def arithmetic : Arithmetic where
  plus := ⟨3,add,32,1,fun x h out => by simpa only [pow_one] using add_run x h out⟩
  minus := ⟨3,sub,32,1,fun x h out => by simpa only [pow_one] using sub_run x h out⟩
  less := ⟨3,le,32,1,fun x h out => by simpa only [pow_one] using le_run x h out⟩

end Grid.FiniteLower
