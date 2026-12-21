import CompactSignal
import RunRecords

namespace Andreev.Bit.Compact

variable {s d : ℕ}

theorem effective_program (big : 2*s < 2^d) (z : Records d) (x : Fin s → Bool)
    (p : Program s d) :
    (effective z x p).program s = (panel p).program s := by
  have ops (a : PackSite d) (b c : Bool) :
      effective z x p a (.inr (.inr (.inr (b,c)))) =
        panel p a (.inr (.inr (.inr (b,c)))) := by
    simp only [effective,signalPanel,Bool.false_xor,panel,expand,fill_high]
  have graph : ((effective z x p).program s).graph = ((panel p).program s).graph := by
    have ext {f g : PortNetwork} (ret : f.ret = g.ret) (send : f.send = g.send)
        (up : f.up = g.up) (down : f.down = g.down) : f = g := by
      cases f; cases g; cases ret; cases send; cases up; cases down; rfl
    apply ext
    · funext h v j
      simp only [Panel.program,effective_code]
    · funext h v b j
      simp only [Panel.program,effective_code]
    · funext h v b j
      simp only [Panel.program,effective_invert big]
    · funext h v b j
      simp only [Panel.program,effective_invert big]
  have ext {f g : RootProgram s} (w : f.graph = g.graph) (op : f.op = g.op)
      (flip : f.flip = g.flip) (pad : f.pad = g.pad) : f = g := by
    cases f; cases g; cases w; cases op; cases flip; cases pad; rfl
  exact ext graph (funext fun _ => funext fun _ => funext fun _ => ops _ _ _)
    (funext (effective_input big z x p)) (funext fun _ => ops _ _ _)

/-- The selected coordinates suffice for all local tests, even at sites
sharing words across consecutive groups of 64 levels. -/
theorem local_tests (big : 2*s < 2^d) (z : Records d) (x : Fin s → Bool)
    (p : Program s d) :
    (∀ a, SiteRule big a (z a) (panel (combine z x p) a)) ↔
      z = runRecords (panel p) x ∧ ((panel p).program s).accepts big x := by
  rw [← effective_observed,siteRule_iff,effective_program big,← pass_iff_run]
  exact (siteRule_iff big z x (panel p)).symm

#print axioms effective_program
#print axioms local_tests

end Andreev.Bit.Compact
