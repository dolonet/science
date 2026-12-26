import Grid.GreedyRunSmallMachine
import Grid.GreedyRunFrameFull

/-! The transfer is one fixed finite controller. It counts the input,
chooses the finite or virtual branch, and prints the DNF bitstream. -/
namespace Grid.GreedyRun.Physical
open ApproxRun Control
open Capture (Memory tracks)
open Stacks (Trace)

abbrev Label (cap : ℕ) (C : Catalogue) (M : BitMachine) :=
  Arity.Label cap ⊕ (Small.Label (2^cap) C ⊕ (Capture.Stage (Virtual.ProxyState M) ⊕
    (HeaderBuild.Label ⊕ (HeaderPrint.Label ⊕ FrameCode.Label))))

def count (q : Arity.Label cap) : Label cap C M := .inl q
def small (q : Small.Label (2^cap) C) : Label cap C M := .inr (.inl q)
def capture (q : Capture.Stage (Virtual.ProxyState M)) : Label cap C M := .inr (.inr (.inl q))
def build (q : HeaderBuild.Label) : Label cap C M := .inr (.inr (.inr (.inl q)))
def header (q : HeaderPrint.Label) : Label cap C M := .inr (.inr (.inr (.inr (.inl q))))
def frames (q : FrameCode.Label) : Label cap C M := .inr (.inr (.inr (.inr (.inr q))))

def sourceEntry (M : BitMachine) : Capture.Stage (Virtual.ProxyState M) :=
  Capture.ready (some (M.start,Sum.inl Virtual.Zone.lowEven)) Mark.blank

def next (cap : ℕ) (C : Catalogue) (M : BitMachine) :
    Label cap C M → Mark → Stacks.Op (Label cap C M) Mark tracks
  | .inl q,i =>
    if (Arity.machine cap).halt q then
      match q with
      | .inl (_,a) => if a.val < cap then .act (small ((Small.machine (2^cap) C).start)) .stay none
        else .act (capture (sourceEntry M)) .stay none
      | .inr _ => .act (capture (sourceEntry M)) .stay none
    else ((Arity.machine cap).command q i).map count
  | .inr (.inl q),i => ((Small.machine (2^cap) C).command q i).map small
  | .inr (.inr (.inl q)),i =>
    if (Capture.machine (Virtual.proxy M)).halt q then .act (build HeaderBuild.count) .stay none
    else ((Capture.machine (Virtual.proxy M)).command q i).map capture
  | .inr (.inr (.inr (.inl q))),i =>
    if HeaderBuild.machine.halt q then .act (header HeaderPrint.start) .stay none
    else (HeaderBuild.machine.command q i).map build
  | .inr (.inr (.inr (.inr (.inl q)))),i =>
    if HeaderPrint.machine.halt q then .act (frames FrameCode.start) .stay none
    else (HeaderPrint.machine.command q i).map header
  | .inr (.inr (.inr (.inr (.inr q)))),i => (FrameCode.machine.command q i).map frames

def halt (cap : ℕ) (C : Catalogue) (M : BitMachine) : Label cap C M → Bool
  | .inr (.inl q) => (Small.machine (2^cap) C).halt q
  | .inr (.inr (.inr (.inr (.inr q)))) => FrameCode.machine.halt q
  | _ => false

def machine (cap : ℕ) (C : Catalogue) (M : BitMachine) : Stacks.Machine (Label cap C M) Mark tracks :=
  ⟨count ((Arity.machine cap).start),halt cap C M,next cap C M⟩

def computeState (q : Label cap C M) (h : Head) (mem : Memory) (out : List Bool) :
    Stacks.State (Label cap C M) Mark tracks := ⟨q,h,mem,out⟩

theorem count_lift (cap : ℕ) (C : Catalogue) (M : BitMachine) {n : ℕ}
    {s t : Stacks.State (Arity.Label cap) Mark tracks} (H : Trace (Arity.machine cap) n s t) :
    Trace (machine cap C M) n (s.map count) (t.map count) :=
  H.map (machine cap C M) count (fun q i h => by simp [machine,count,halt,next,h])

theorem small_lift (cap : ℕ) (C : Catalogue) (M : BitMachine) {n : ℕ}
    {s t : Stacks.State (Small.Label (2^cap) C) Mark tracks} (H : Trace (Small.machine (2^cap) C) n s t) :
    Trace (machine cap C M) n (s.map small) (t.map small) :=
  H.map (machine cap C M) small (fun _ _ h => ⟨h,rfl⟩)

theorem capture_lift (cap : ℕ) (C : Catalogue) (M : BitMachine) {n : ℕ}
    {s t : Stacks.State (Capture.Stage (Virtual.ProxyState M)) Mark tracks}
    (H : Trace (Capture.machine (Virtual.proxy M)) n s t) :
    Trace (machine cap C M) n (s.map capture) (t.map capture) :=
  H.map (machine cap C M) capture (fun q i h => by simp [machine,capture,halt,next,h])

theorem build_lift (cap : ℕ) (C : Catalogue) (M : BitMachine) {n : ℕ}
    {s t : Stacks.State HeaderBuild.Label Mark tracks} (H : Trace HeaderBuild.machine n s t) :
    Trace (machine cap C M) n (s.map build) (t.map build) :=
  H.map (machine cap C M) build (fun q i h => by simp [machine,build,halt,next,h])

theorem header_lift (cap : ℕ) (C : Catalogue) (M : BitMachine) {n : ℕ}
    {s t : Stacks.State HeaderPrint.Label Mark tracks} (H : Trace HeaderPrint.machine n s t) :
    Trace (machine cap C M) n (s.map header) (t.map header) :=
  H.map (machine cap C M) header (fun q i h => by simp [machine,header,halt,next,h])

theorem frames_lift (cap : ℕ) (C : Catalogue) (M : BitMachine) {n : ℕ}
    {s t : Stacks.State FrameCode.Label Mark tracks} (H : Trace FrameCode.machine n s t) :
    Trace (machine cap C M) n (s.map frames) (t.map frames) :=
  H.map (machine cap C M) frames (fun _ _ h => ⟨h,rfl⟩)

theorem small_enter (cap : ℕ) (C : Catalogue) (M : BitMachine) (m : ℕ)
    (H : m < cap) (h : Head) (mem : Memory) (out : List Bool) :
    Trace (machine cap C M) 1 (computeState (count (Arity.done (Arity.capped cap m))) h mem out)
      (computeState (small ((Small.machine (2^cap) C).start)) h mem out) := by
  let s := computeState (C:=C) (M:=M) (count (Arity.done (Arity.capped cap m))) h mem out
  have ha : (Arity.capped cap m).val < cap := by simp [Arity.capped,min_eq_right H.le,H]
  have E : (machine cap C M).step s = computeState (small ((Small.machine (2^cap) C).start)) h mem out := by
    simp only [s,computeState,Stacks.Machine.step,machine,count,next,show (Arity.machine cap).halt (Sum.inl ((3 : Fin 4),Arity.capped cap m)) = true from rfl,
      Arity.done,if_true,if_pos ha,Head.move,Config.push]
  rw [← E]
  exact .single rfl

theorem capture_enter (cap : ℕ) (C : Catalogue) (M : BitMachine) (m : ℕ)
    (H : cap ≤ m) (h : Head) (mem : Memory) (out : List Bool) :
    Trace (machine cap C M) 1 (computeState (count (Arity.done (Arity.capped cap m))) h mem out)
      (computeState (capture (sourceEntry M)) h mem out) := by
  let s := computeState (C:=C) (M:=M) (count (Arity.done (Arity.capped cap m))) h mem out
  have ha : ¬ (Arity.capped cap m).val < cap := by simp [Arity.capped,min_eq_left H]
  have E : (machine cap C M).step s = computeState (capture (sourceEntry M)) h mem out := by
    simp only [s,computeState,Stacks.Machine.step,machine,count,next,show (Arity.machine cap).halt (Sum.inl ((3 : Fin 4),Arity.capped cap m)) = true from rfl,
      Arity.done,if_true,if_neg ha,Head.move,Config.push]
  rw [← E]
  exact .single rfl

theorem build_enter (cap : ℕ) (C : Catalogue) (M : BitMachine) (q : Capture.Stage (Virtual.ProxyState M))
    (H : (Capture.machine (Virtual.proxy M)).halt q = true) (h : Head) (mem : Memory) (out : List Bool) :
    Trace (machine cap C M) 1 (computeState (capture q) h mem out)
      (computeState (build HeaderBuild.count) h mem out) := by
  let s := computeState (cap:=cap) (C:=C) (capture (M:=M) q) h mem out
  have E : (machine cap C M).step s = computeState (build HeaderBuild.count) h mem out := by
    simp only [s,computeState,Stacks.Machine.step,machine,capture,next,H,if_true,Head.move,Config.push]
  rw [← E]
  exact .single rfl

theorem header_enter (cap : ℕ) (C : Catalogue) (M : BitMachine) (h : Head) (mem : Memory) (out : List Bool) :
    Trace (machine cap C M) 1 (computeState (build HeaderBuild.done) h mem out)
      (computeState (header HeaderPrint.start) h mem out) := .single rfl

theorem frames_enter (cap : ℕ) (C : Catalogue) (M : BitMachine) (h : Head) (mem : Memory) (out : List Bool) :
    Trace (machine cap C M) 1 (computeState (header HeaderPrint.done) h mem out)
      (computeState (frames FrameCode.start) h mem out) := .single rfl

end Grid.GreedyRun.Physical
