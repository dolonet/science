import Grid.GuardRunPolynomial
import Grid.LiveProbeSpace

/-! Fixed-width encoding of a guard movement prefix beside the
reader's coordinate and reference frames. This storage is separate
from the two controllers, which start after the guard. -/
namespace Grid.GuardRun
open Grid.RectReader Grid.ScanDigits Grid.BookTape
open Grid.Physical.Static (Limit)
open Grid.Physical.Live (probeWidth bound_fits)

def withCounter (M K e : ℕ) (fields : List ℕ) (count : ℕ) :=
  Grid.Scan.bitsOf (4*readerWord M) fields ++ encode (probeWidth K e M) count

def guardSpace (M K e : ℕ) := readerScratch M + probeWidth K e M

theorem counter_frame {M K e n : ℕ} (fields : List ℕ)
    (hf : fields.length ≤ readerSlots) (hw : ∀ a ∈ fields, a < 2^(4*readerWord M))
    (hn : n ≤ K*(M+1)^e) :
    let bits := withCounter M K e fields n
    bits.length ≤ guardSpace M K e ∧
      Grid.Scan.readWords (4*readerWord M) (bits.take (Grid.Scan.bitsOf (4*readerWord M) fields).length)
        fields.length = fields ∧
      decode (bits.drop (Grid.Scan.bitsOf (4*readerWord M) fields).length) = n := by
  obtain ⟨hl,hr⟩ := reader_payload (M:=M) fields hf hw
  dsimp only [withCounter]
  rw [List.take_left,List.drop_left,decode_encode (bound_fits K e M n hn)]
  exact ⟨by rw [List.length_append,encode_length,guardSpace]; exact Nat.add_le_add_right hl _,hr,rfl⟩

theorem guardSpace_log (K e : ℕ) :
    ∀ M, guardSpace M K e ≤ (128+K.size+e+1)*(M+2).size := by
  intro M
  have h : 1 ≤ (M+2).size := Nat.size_pos.mpr (by omega)
  have he := Nat.le_mul_of_pos_right (K.size+1) h
  unfold guardSpace probeWidth
  rw [reader_logarithmic,show 128+K.size+e+1=128+e+(K.size+1) by omega,
    add_mul (128+e) (K.size+1),add_mul 128 e]
  omega

theorem execution_frame (l : Limit) :
    ∃ K e : ℕ, ∀ bits : List Bool,
      (run l bits).value = valid l.policy bits ∧ (run l bits).visits ≤ K*(bits.length+1)^e ∧
      ∀ {h : Layout} {p : List Bool}, headersRead bits = some (h,p) → h.digitWidth = pointWidth h.cells →
        ∀ (r : Fin h.cells) (i : Fin h.dimension) (j : ℕ), j ≤ h.digitWidth →
        ∀ (c : Cursor), c.position+c.unread.length ≤ bits.length →
        ∀ t k u, t ≤ h.terms → k ≤ h.bound → u ≤ refsWidth h.bound →
        ∀ n, n ≤ (run l bits).visits →
        let fields := coordinateFrame h p r.val i.val j ++ referenceFrame h c t k u
        let packed := withCounter bits.length K e fields n
        packed.length ≤ (128+K.size+e+1)*(bits.length+2).size ∧
          Grid.Scan.readWords (4*readerWord bits.length)
            (packed.take (Grid.Scan.bitsOf (4*readerWord bits.length) fields).length) fields.length = fields ∧
          decode (packed.drop (Grid.Scan.bitsOf (4*readerWord bits.length) fields).length) = n := by
  obtain ⟨K,e,h⟩ := execution l
  refine ⟨K,e,fun bits => ⟨(h bits).1,(h bits).2,?_⟩⟩
  intro layout p hh hw r i j hj c hc t k u ht hk hu n hn
  let fs := coordinateFrame layout p r.val i.val j ++ referenceFrame layout c t k u
  have hf : fs.length ≤ readerSlots := by change 22 ≤ 32; decide
  have hfit : ∀ a ∈ fs, a < 2^(4*readerWord bits.length) := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact coordinateFrame_fits hh hw r i j hj a ha
    · exact referenceFrame_fits hh hw c hc t k u ht hk hu a ha
  obtain ⟨hl,hr,he⟩ := counter_frame fs hf hfit (K:=K) (e:=e) (hn.trans (h bits).2)
  exact ⟨hl.trans (guardSpace_log K e _),hr,he⟩

end Grid.GuardRun
