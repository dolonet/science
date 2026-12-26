import Grid.FlowLoops

/-! Each compiled program has a fixed grade. A test and a comparison
have different instructions. Only the latter consumes a witness. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}

def rank : Program → ℕ
  | .check t _ => atomGrade t + 2
  | .both p q | .either p q => max (rank p) (rank q) + 1
  | .cells _ p => rank p+1
  | .shifts _ p | .chooseA p | .chooseB p => rank p+2
  | .rows _ _ p | .inner _ _ p => max 18 (rank p)+3
  | .compare .. => 1

def emitFlow (F : Book D) (b : Engine) (r : Reg X l) :
    (p : Program) → Flow X l (rank p)
  | .check t w => .test (invert b.reverse (invert (!w) (test F r t)))
  | .both p q => .branch (!b.reverse) (emitFlow F b r p) (emitFlow F b r q)
  | .either p q => .branch b.reverse (emitFlow F b r p) (emitFlow F b r q)
  | .cells f p => .loop (select b f) D.listing.cells
      (fun j => emitFlow F b {r with x := some (D.cell j)} p)
  | .shifts f p => .offsets D (select b f) (fun z => emitFlow F b {r with z := some z} p)
  | .chooseA p => .indices F (select b .any) (fun t => emitFlow F b {r with a := some t} p)
  | .chooseB p => .indices F (select b .any) (fun t => emitFlow F b {r with b := some t} p)
  | .rows f s p => .items F r (select b f) s (fun t => emitFlow F b {r with t := t} p)
  | .inner f s p => .items F r (select b f) s (fun t => emitFlow F b {r with u := t} p)
  | .compare _ f => .ask r f

theorem emit_read (hn : ∀ i, 1 ≤ n i) (F : Book E) (b : Engine) (u : Leaf (screen n) l)
    (r : Reg (screen n) l) (p : Program) :
    (emitFlow F b r p).fixed E u = p.read E b u r := by
  induction p generalizing r with
  | compare _ _ => rfl
  | check t w =>
    have h : (test F r t).answer E = atom E r t :=
      Bool.eq_iff_iff.mpr ((test_hit hn F r t).trans (atom_eval E r t).symm)
    rw [emitFlow,Flow.fixed,invert_answer,invert_answer,h,Program.read]
    cases w <;> cases atom E r t <;> rfl
  | both _ _ a c | either _ _ a c =>
    rw [emitFlow,Flow.fixed,Program.read,a,c]
    cases b <;> rfl
  | cells _ _ ih =>
    rw [emitFlow,Flow.fixed,Program.read]
    simp only [ih]
    cases select b ‹Fold› <;> rfl
  | shifts _ _ ih => simp only [emitFlow,Flow.offsets_fixed,Program.read,ih]
  | chooseA _ ih | chooseB _ ih => simp only [emitFlow,Flow.indices_fixed,Program.read,ih]
  | rows _ _ _ ih | inner _ _ _ ih => simp only [emitFlow,Flow.items_fixed hn,Program.read,ih]

def runStream (F : Book D) (b : Engine) (p : Program) :=
  (emitFlow F b (blank X l) p).draw F b

theorem stream_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (b : Engine) (p : Program) :
    ((∃ s, (runStream F b p s).1 = true) ↔ accepts E p b) ∧
    (accepts E p b → ∃ t : List (Witness (screen n) b), t.length ≤ (B+4)^rank p ∧
      ∀ s, runStream F b p (t++s) = (true,s)) := by
  obtain ⟨u,hu,hw⟩ := local_reads hn F b
  let a := emitFlow F b (blank (screen n) l) p
  have ha : a.fixed E u = true ↔ accepts E p b := by
    rw [accepts_iff]
    exact (emit_read hn F b u _ p).symm ▸ read_spec E b u hu _ p
  obtain ⟨hs,t,ht,h⟩ := a.draw_exact F b u hw
  have he (hc : accepts E p b) (s) : runStream F b p (t++s) = (true,s) :=
    (h s).trans (by rw [ha.mpr hc])
  exact ⟨⟨fun ⟨s,hc⟩ => ha.mp (hs s hc),fun hc => ⟨t++[],congrArg Prod.fst (he hc [])⟩⟩,
    fun hc => ⟨t,ht.trans_le (a.bounds.2.1.trans a.bounds.2.2),he hc⟩⟩

end Grid.Physical
