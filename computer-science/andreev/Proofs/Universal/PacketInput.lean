import PacketSetup
import PacketEquiv
import OrderBound

namespace Andreev.Bit

open Andreev.Subfield

/-- Row-major table of ranks, in the supplied numberings. -/
def packetArray {X Y : Type} (e : Numbering X) (f : Numbering Y) (u : X → Y) :=
  numericTable (fun j => f.rank (u (e.elem j)))

def packetField {X : Type} [Field X] (e : Numbering X) :=
  wordPair (marks e.size) (wordPair
    (packetArray (e.prod e) e (fun z => z.1 + z.2))
    (packetArray (e.prod e) e (fun z => z.1 * z.2)))

structure PacketRequest where
  F : Type
  K : Type
  V : Type
  [base : Field F]
  [ext : Field K]
  [alg : Algebra F K]
  [bf : Fintype F]
  [ef : Fintype K]
  [vf : Fintype V]
  [dec : DecidableEq K]
  r : ℕ
  q : Extension F K r
  a : Sites q V
  M : Matrix V V F
  f : Numbering F
  k : Numbering K
  v : Numbering V

attribute [instance] PacketRequest.base PacketRequest.ext PacketRequest.alg
  PacketRequest.bf PacketRequest.ef PacketRequest.vf PacketRequest.dec

namespace PacketRequest

variable (i : PacketRequest)

def word :=
  wordPair (wordPair (packetField i.f) (packetField i.k))
    (wordPair (wordPair (packetArray i.f i.k (algebraMap i.F i.K)) (marks i.r))
      (wordPair (marks i.v.size) (wordPair (packetArray i.v i.k i.a.x)
        (packetArray (i.v.prod i.v) i.f (fun p => i.M p.1 p.2)))))

theorem field_length {X : Type} [Field X] (e : Numbering X) :
    (packetField e).length = e.size + (e.size ^ 3 + e.size ^ 3) := by
  simp only [packetField, packetArray, wordPair_length, marks_length, numericTable_length,
    Numbering.prod, pow_succ, pow_zero, one_mul]

end PacketRequest

#print axioms PacketRequest
#print axioms PacketRequest.word
#print axioms PacketRequest.field_length

end Andreev.Bit
