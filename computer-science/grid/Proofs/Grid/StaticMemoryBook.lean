import Grid.StaticMemoryHead

/-! A successful binary guard supplies the Book needed by the
coordinate-prefix and reference-frame theorems. The layout equality
and the port witnesses are proof data only. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge Succinct SuccinctCost
open ScanDigits (SignedRow)

structure GuardBook (x : List Bool) (z : BookTape.Layout) where
  d : ℕ
  B : ℕ
  sides : Fin d → ℤ
  rows : List (Raw (Fin d) B)
  tape : Tape (screen sides) rows
  book : Book tape
  positive : ∀ i, 1 ≤ sides i
  valid : x = BookTape.bookTape book
  layout : z = ⟨B,rows.length,d,(screen sides).card,ScanDigits.width (screen sides).card⟩

theorem guard_book (P : File) (x : List Bool) {z : BookTape.Layout}
    (h : (Binary.guard P x).value = some z) : Nonempty (GuardBook x z) := by
  obtain ⟨hv,hz⟩ := Binary.decoded P x h
  obtain ⟨d,B,n,l,D,F,_,hn,hx,_⟩ := (RectReader.exact_port P.limit.policy x).mp hv
  let Q : Wire.Port F := ⟨x,hx⟩
  exact ⟨⟨d,B,n,l,D,F,hn,hx,hz.trans (Fetch.read_header Q)⟩⟩

def castAddress {m n : ℕ} (h : m = n) (p : Direct.Arg m) : Direct.Arg n :=
  p.map fun s => ⟨s.row.cast h,s.negative⟩

@[simp] theorem castAddress_length {m n : ℕ} (h : m = n) (p : Direct.Arg m) :
    (castAddress h p).length = p.length := List.length_map _ _

theorem guard_query_budget (P : File) (x : List Bool) {z : BookTape.Layout}
    (h : (Binary.guard P x).value = some z) (p q : Direct.Arg z.cells) (k : ℕ) (hk : p.length+q.length ≤ k) :
    ∃ G : GuardBook x z, ∃ hc : z.cells = (screen G.sides).card,
      ∀ a : Fin G.d, ∀ r : Fin (screen G.sides).card, ∀ j v : ℕ,
        j ≤ ScanDigits.width (screen G.sides).card →
        ScanDigits.workspaceBits (N:=(screen G.sides).card) (coords G.tape)
          (castAddress hc p) (castAddress hc q) a r j v ≤ Fetch.queryBits x.length k := by
  obtain ⟨G⟩ := guard_book P x h
  have hc := congrArg BookTape.Layout.cells G.layout
  refine ⟨G,hc,fun a r j v hj => ?_⟩
  let W : Wire.Port G.book := ⟨x,G.valid⟩
  exact coordinate_frame W G.positive (castAddress hc p) (castAddress hc q) k
    (by simpa only [castAddress_length] using hk) a r j v hj

theorem absolute_head_fits (P : File) (x w : List Bool) {z : BookTape.Layout}
    (h : (Binary.guard P x).value = some z) (i K e : ℕ)
    (hi : i ≤ Dispatch.steps x.length P.grade) (H : Binary.limit P x.length ≤ K*(x.length+1)^e) :
    let A := returnedInput P x z h
    ∃ pos, pos < 2 ^ Live.probeWidth (2*K) e x.length ∧ pos ≤ w.length ∧
      (prefixCost A P w i).value.2 = w.drop pos := by
  let A := returnedInput P x z h
  obtain ⟨pos,hp,hw,he⟩ := absolute_head A (header_true P x h) P w i hi
  have hb : Wire.certificateLimit x.length P.grade ≤ K*(x.length+1)^e :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans H)
  refine ⟨pos,Live.bound_fits (2*K) e _ pos ?_,hw,he⟩
  rw [Nat.mul_assoc]
  exact hp.trans (Nat.mul_le_mul_left 2 hb)

end Grid.Physical.Static.Memory
