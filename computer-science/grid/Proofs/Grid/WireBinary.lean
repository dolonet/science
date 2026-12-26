import Grid.WireTranscript

/-! Composition with the binary request readers. Acceptance quantifies
one finite transcript. In the two deterministic modes it is empty.
The suffix property also applies to the counterexample verifier. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}

open Wire

def Flow.binary (F : Book D) (b : Engine) : {i : ℕ} → Flow X l i → ReaderStep Bool
  | _, .ask r f => oracle F r f b
  | _, .test p => ReaderStep.bit (p.answer D)
  | _, .branch w p q => ReaderStep.join w (p.binary F b) (q.binary F b)
  | _, .loop f _ p => ReaderStep.loop f (fun t => (p t).binary F b) _ le_rfl
  | _, .lift _ p => p.binary F b

theorem Flow.binary_exact (hn : ∀ i, 1 ≤ n i) (F : Book E) (b : Engine)
    (u : Leaf (screen n) l) (hu : ∀ r f, u r f = true ↔ checker r.frame f b)
    (p : Flow (screen n) l i) :
    ReaderStep.Exact (p.binary F b) (p.fixed E u) (bitCount (screen n) b * p.calls) := by
  induction p with
  | ask r f => rw [calls,mul_one]; exact oracle_exact hn F r f b _ (hu _ _)
  | test _ => rw [calls,mul_zero]; exact ReaderStep.exact_bit _
  | branch _ _ _ a c => rw [calls,mul_add]; exact ReaderStep.exact_join _ a c
  | @loop i m f _ p ih =>
    rw [binary,fixed,calls,Finset.mul_sum,← ReaderStep.total]
    exact ReaderStep.exact_loop _ _ _ _ ih _ _
  | lift _ _ ih => exact ih

def binaryProgram (F : Book D) (b : Engine) (p : Program) :=
  (emitFlow F b (blank X l) p).binary F b

theorem binary_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (b : Engine) (p : Program) :
    ((∃ s, (binaryProgram F b p s).1 = true) ↔ accepts E p b) ∧
    (accepts E p b → ∃ t : List Bool,
      t.length ≤ bitCount (screen n) b * (B+4)^rank p ∧
      ∀ s, binaryProgram F b p (t++s) = (true,s)) := by
  obtain ⟨v,hv⟩ := maximal_policy E b
  let a := emitFlow F b (blank (screen n) l) p
  let u := query E b v
  have ha : a.fixed E u = true ↔ accepts E p b := by
    rw [accepts_iff]
    exact (emit_read hn F b u _ p).symm ▸ read_spec E b u hv _ p
  obtain ⟨hs,t,ht,h⟩ := a.binary_exact hn F b u hv
  have he (hc : accepts E p b) (s) : binaryProgram F b p (t++s) = (true,s) :=
    (h s).trans (by rw [ha.mpr hc])
  exact ⟨⟨fun ⟨s,hc⟩ => ha.mp (hs s hc),fun hc => ⟨t++[],congrArg Prod.fst (he hc [])⟩⟩,
    fun hc => ⟨t,ht.trans_le (Nat.mul_le_mul_left _ (a.bounds.2.1.trans a.bounds.2.2)),he hc⟩⟩

theorem deterministic_binary (hn : ∀ i, 1 ≤ n i) (F : Book E) (p : Program)
    (h : b = .plain ∨ ∃ a, b = .horn a) :
    (binaryProgram F b p []).1 = true ↔ accepts E p b := by
  have hv : bitCount (screen n) b = 0 := by rcases h with rfl|⟨_,rfl⟩ <;> rfl
  obtain ⟨hs,hc⟩ := binary_spec hn F b p
  refine ⟨fun ht => hs.mp ⟨_,ht⟩,fun ht => ?_⟩
  obtain ⟨t,hl,hr⟩ := hc ht
  simp [hv] at hl
  subst t
  exact congrArg Prod.fst (hr [])

end Grid.Physical
