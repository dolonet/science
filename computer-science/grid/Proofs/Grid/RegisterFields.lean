import Grid.RegisterPlain
import Grid.StaticExecFile

/-! The fields needed by scripts on valid inputs. They are read from
the same string in all calls, including calls under a local binder. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

structure Document (l : Limit) where
  bits : Bits
  valid : RectReader.valid l.policy bits = true

namespace Document
variable (x : Document l)
abbrev m := (sizes x.bits).cells
abbrev t := (sizes x.bits).terms
abbrev d := (sizes x.bits).dimension
abbrev B := (sizes x.bits).bound
def data : Input x.B x.d x.m x.t := read x.bits (accepts_layout x.valid)
def coordinate (r : Fin x.m) (j : Fin x.d) :=
  (ScanDigits.coordinate x.m (BookTape.readLayout x.bits).2.unread r j).value
end Document

def Linked (C : Context ι) (x : ι → Document l) :=
  ∀ i, (C i).input = (x i).bits

structure Fields (l : Limit) : Prop where
  valid : ∀ {ι : Type} (C : Context ι), Test C (fun i => RectReader.valid l.policy (C i).input)
  cells : ∀ {ι : Type} {C : Context ι} {x : ι → Document l}, Linked C x →
    Have C (fun i => (x i).m)
  terms : ∀ {ι : Type} {C : Context ι} {x : ι → Document l}, Linked C x →
    Have C (fun i => (x i).t)
  dimension : ∀ {ι : Type} {C : Context ι} {x : ι → Document l}, Linked C x →
    Have C (fun i => (x i).d)
  length : ∀ {ι : Type} {C : Context ι} {x : ι → Document l}, Linked C x →
    ∀ (r : ∀ i, Fin (x i).t), Have C (fun i => (r i).val) →
    ∀ s, Have C (fun i => (x i).data.len (some (r i)) s)
  number : ∀ {ι : Type} {C : Context ι} {x : ι → Document l}, Linked C x →
    ∀ (r : ∀ i, Fin (x i).t), Have C (fun i => (r i).val) →
    ∀ (s : Side) (j : ι → ℕ), Have C j → (∀ i, j i < (x i).data.len (some (r i)) s) →
      Have C (fun i => numberAt (x i).bits (some (r i).val) s (j i))
  coord : ∀ {ι : Type} {C : Context ι} {x : ι → Document l}, Linked C x →
    ∀ (r : ∀ i, Fin (x i).m), Have C (fun i => (r i).val) →
    ∀ (j : ∀ i, Fin (x i).d), Have C (fun i => (j i).val) →
      Have C (fun i => (x i).coordinate (r i) (j i))

end Grid.Register
