import Grid.RSpacePathStageStep
import Grid.RSpacePathStagePad
import Grid.LPathEndpoints
import Grid.LPathUpper
import Grid.RSpaceChoiceTotal

/-! The bounded packet controller and the witness-to-branch bridge
complete the logarithmic-space upper bounds for the two path cases. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure scan)
open Grid.Register.RSpace
variable {r b : ℕ}

def pathSpace (n pad ruler cap a body accept : Expr) :=
  preSpace n pad ruler cap a + 11 + space body + space (flag accept)

theorem paths_of (prep : Prepares) (finish : Finishes) : Paths := by
  intro n pad ruler cap a body accept
  refine ⟨pathSpace n pad ruler cap a body accept,pathCap n pad ruler cap a body accept,
    pathCap_poly n pad ruler cap a body accept,?_⟩
  intro r b e se hr
  unfold pathSpace at hr
  have hroom : b+11 < r := by
    unfold space at hr
    omega
  obtain ⟨start,hs0⟩ := prep n pad ruler cap a (r:=r) e (by omega)
  obtain ⟨change,hc0⟩ := LBank.compiler body (r:=r) (packetEnv e) (by omega)
  obtain ⟨last,hf0⟩ := finish accept (r:=r) e (by omega)
  let main := Choice.Script.seq (pullPacket se.room hroom.le) (.deterministic (advance b change))
  let skip := discard se.room hroom.le
  refine ⟨.seq (.deterministic start) (.seq (countdown (reg (b+1)) main)
    (.seq (countdown (reg (b+2)) skip) (.deterministic last))),?_⟩
  intro s m w v x tail hs hA hv he hx htail
  let M := stageSize ruler cap a m
  let width := CircuitRun.binarySize (ruler.eval s)+2
  let src := Tape.start s.input
  change 1 + M + preBound n pad ruler cap a m + allowance body M + allowance (flag accept) M < 2^w at hA
  have hpos : 0 < w := by by_contra hn; rw [show w = 0 by omega,pow_zero] at hA; omega
  have hm : m ≤ M := stageSize_room ruler cap a m
  have hexp : 2^width ≤ M := stageSize_width hs ruler cap a
  have hwM : width ≤ M := (Nat.lt_two_pow width).le.trans hexp
  have hcap : cap.eval s ≤ M := (hs.bound cap).trans (by dsimp only [M,stageSize]; omega)
  have ha : a.eval s ≤ M := (hs.bound a).trans (by dsimp only [M,stageSize]; omega)
  obtain ⟨u,hu,su,hn,hp,hw,hc,oa,eu⟩ := hs0 s m w v hs (by omega) hv he
  have su' : Same b v u := su.down (by omega)
  have hue : Holds e s u := he.same su'
  have huB : u (budget r) = v (budget r) := su 1 (by have := se.room; omega)
  have hx' : x.length ≤ u (budget r) := huB ▸ hx
  have ht' : tail = [] ∨ x.length = u (budget r) := huB ▸ htail
  let tr := scanStep s body width (cap.eval s)
  let cl := RoundInv (r:=r) e s M width (cap.eval s) (pad.eval s)
  have hi : cl (n.eval s) (a.eval s) u := ⟨hue,hn,hp,hw,hc,oa,ha⟩
  have isRound : ∀ j a v, cl j a v → v (reg (b+1)) = j := fun _ _ _ h => h.2.1
  have trLen (a : ℕ) (x : Stream) : (tr a x).2.length ≤ x.length := by simp [tr,scanStep]
  have roundBody := advance_exact se hroom hc0 s m M w width (cap.eval s) (pad.eval s)
  obtain ⟨t,htt,hRt,st,et⟩ := countdown_exact (b:=b) src w _ main tr cl isRound trLen
    (fun j a v x tail => roundBody j a v x tail hs hm hcap hwM (by omega) hpos (by omega))
    (n.eval s) (a.eval s) u x tail hu hi hx' ht'
  let y := scan s body width (cap.eval s) (n.eval s) (a.eval s) x
  have hy : pass tr (n.eval s) (a.eval s) x = y := pass_scan ..
  have hlen : y.2.length ≤ x.length := hy ▸ pass_length trLen _ _ _
  simp only [hy] at hRt st et
  obtain ⟨hte,_,htpad,htw,_,htacc,hta⟩ := hRt
  obtain ⟨hyt,httail⟩ := st.next hx' ht' hlen
  let clp := PadInv (r:=r) e s width
  have hpi : clp (pad.eval s) y.1 t := ⟨hte,htpad,htw,htacc⟩
  have isPad : ∀ j a v, clp j a v → v (reg (b+2)) = j := fun _ _ _ h => h.2.1
  have padLen (a : ℕ) (x : Stream) : (padStep width a x).2.length ≤ x.length := by simp [padStep]
  obtain ⟨q,hq,hRq,sq,eq⟩ := countdown_exact (b:=b) src w _ skip (padStep width) clp isPad padLen
    (fun j a v x tail => discard_exact se hroom.le s w width j a v x tail (by omega) hpos)
    (pad.eval s) y.1 t y.2 tail htt hpi hyt httail
  have hz : pass (padStep width) (pad.eval s) y.1 y.2 = (y.1,y.2.drop (width * pad.eval s)) :=
    pass_pad ..
  simp only [hz] at hRq sq eq
  obtain ⟨hqe,_,_,hqa⟩ := hRq
  have hsM : SmallAll s M := ⟨hs.1.trans hm,hs.2.1.trans hm,fun j => (hs.2.2 j).trans hm⟩
  obtain ⟨f,hf,sf,of,ef⟩ := hf0 s M w q hsM (hqa ▸ hta) (by omega) hq hqe
  have hlen' : (y.2.drop (width*pad.eval s)).length ≤ y.2.length := by simp
  refine ⟨f,hf,((st.before su' se.room).trans sq hlen hlen').after sf se.room,?_,?_⟩
  · rw [of,hqa]; rfl
  · exact .seq (.det eu) (.seq et (.seq eq (.det ef)))

theorem paths : Paths := paths_of prepares finishes

theorem fromTotal : FromTotal := Choice.fromTotal

open Physical Recognize

theorem upper_closed (k : Target) :
    Languages.InNL (TargetLanguage (RectReader.widthAtMost 2) k) ∧
      Languages.InNL (TargetLanguage (RectReader.signsAtMost 1 1) k) :=
  upper paths fromTotal k

end Grid.LPath
