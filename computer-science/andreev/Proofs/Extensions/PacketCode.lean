import PacketInput
import PacketResult
import PacketLength
import CubicOrder
import SettingClock

namespace Andreev.Bit

open Andreev.Subfield

namespace PacketRequest

variable (i : PacketRequest)

structure Result where
  b : OrbitBasis i.a
  g : Front i.a
  t : Tune i.q
  s : Setting b g t i.M

variable {i} (u : Result i)

noncomputable def Result.out :=
  wordPair (List.ofFn fun j => truthBit (i.k.elem j ∈ u.b.rows u.g))
    (wordPair (List.ofFn fun j =>
      let p := (i.k.prod i.k).elem j
      truthBit (p.2 ∈ u.s.allowed p.1))
      (packetArray (i.v.prod (i.f.prod i.f)) i.k fun p =>
        siteSymbol u.g u.b u.t p.1 p.2))

def vector (i : PacketRequest) (d : i.V → i.F) := packetArray i.v i.f d

noncomputable def Result.coeffs (Z : u.s.Accepted) :=
  packetArray (Numbering.fin u.g.A.card) i.k (fun j => Z.val.val.coeff j.val)

variable (w : ∀ i : PacketRequest, Result i)

abbrev Inputs := (i : PacketRequest) × (i.V → i.F)
abbrev Fits := (i : PacketRequest) × (w i).s.Accepted

def Ready := SettingClock word v f k (fun i => (w i).s)

def Writes := OrderTime (fun i => i.k.size) word (fun i => (w i).out)

def Encodes := OrderTime (fun d : Inputs => d.1.k.size)
  (fun d => wordPair d.1.word (vector d.1 d.2))
  (fun d => (w d.1).coeffs ((w d.1).s.readings d.2))

def Decodes := OrderTime (fun Z : Fits w => Z.1.k.size)
  (fun Z => wordPair Z.1.word ((w Z.1).coeffs Z.2))
  (fun Z => vector Z.1 ((w Z.1).s.readings.symm Z.2))

theorem Result.rows : (u.b.rows u.g).card = i.r * Fintype.card i.V ^ 2 +
    2 * Fintype.card i.V ^ 2 := u.b.rows_card u.g

#print axioms Andreev.Bit.PacketRequest.Result
#print axioms Andreev.Bit.PacketRequest.Result.out
#print axioms Andreev.Bit.PacketRequest.Writes
#print axioms Andreev.Bit.PacketRequest.Encodes
#print axioms Andreev.Bit.PacketRequest.Decodes
#print axioms Andreev.Bit.PacketRequest.Result.rows

end PacketRequest
end Andreev.Bit
