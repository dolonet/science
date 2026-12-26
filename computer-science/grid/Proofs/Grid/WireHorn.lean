import Grid.WirePath

/-! Indexed Horn propagation. Only the current vector is needed to
fill the next one. Row, assignment and address reads use their
respective sequential layouts. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

open SignedHorn

def needed (P : Port F) (r : State X l) (f : Family) (p q : Query X B 20) :
    Plan X B 34 :=
  .lift (by decide) (.flip (.both
    (field P r.t .pos (fun x => .flip (unit p q false x)))
    (.both (field P r.t .neg (fun x => .flip (unit p q true x)))
      (iterateRows P r f.source (i:=25) (fun u =>
        .flip (.both (clause P r f p u) (.flip (clause P r f q u))))))))

theorem needed_eq (P : Port F) (r : State X l) (f : Family) (p q : Query X B 20) :
    needed P r f p q = reason F (restore D r) f p q := by
  have he := rows_eq P r f.source (i:=25) (fun u =>
      .flip (.both (clause P r f p u) (.flip (clause P r f q u))))
      (fun u => .flip (rule F (restore D r) f p q u)) (by
        intro u; simp only [rule,clause_eq])
  simp only [needed,he,field_eq]
  rfl

def condition (P : Port F) (r : State X l) (f : Family) (v : Fin X.card → Bool) :
    Kind → Query X B 20
  | .horn => fun s x =>
    if s then .lift (by decide) (shade P r f v x) else .lift (by decide) (.bit true)
  | .dualHorn => fun s x =>
    if s then .lift (by decide) (onSite P r f x)
    else .lift (by decide) (alt (.flip (onSite P r f x)) (shade P r f v x))

def lastRound (P : Port F) (r : State X l) (f : Family) (v : Vec X) :
    Kind → Query X B 20
  | .horn => fun s x =>
    .lift (by decide) (invert (!s) (shade P r f (atBit (X:=X) v) x))
  | .dualHorn => fun s x =>
    if s then .lift (by decide)
      (.both (onSite P r f x) (.flip (shade P r f (atBit (X:=X) v) x)))
    else .lift (by decide)
      (alt (.flip (onSite P r f x)) (shade P r f (atBit (X:=X) v) x))

def change (P : Port F) (r : State X l) (f : Family) (kind : Kind)
    (v : Vec X) (j : Fin X.card) : Plan X B 38 :=
  .lift (by decide)
    (.both (live P r f j)
      (alt (.bit (atBit (X:=X) v j))
        (needed P r f (condition P r f (atBit (X:=X) v) kind) (excludeAt j kind))))

theorem change_eq (P : Port F) (r : State X l) (f : Family) (kind : Kind)
    (v : Vec X) (j : Fin X.card) :
    change P r f kind v j = update F (restore D r) f kind v j := by
  cases kind <;> simp only [change,live_eq,needed_eq,condition,site_eq,shade_eq,bodyTest,update]

def fillRounds (P : Port F) (r : State X l) (f : Family) (kind : Kind) :
    ℕ → Vec X
  | 0 => fill (fun _ => false)
  | m+1 =>
    let v := fillRounds P r f kind m
    fill (fun j => answer P (change P r f kind v j))

theorem fillRounds_eq (P : Port F) (r : State X l) (f : Family) (kind : Kind) (m : ℕ) :
    fillRounds P r f kind m = iterate F (restore D r) f kind m := by
  induction m with
  | zero => rfl
  | succ _ ih => simp only [fillRounds,change_eq,ih,answer_eq,iterate]

def horn (P : Port F) (r : State X l) (f : Family) (kind : Kind) :=
  let v := fillRounds P r f kind ((path P r f).fuel.val / 2)
  answer P (cleanTest P r f (lastRound P r f v kind))

theorem horn_eq (P : Port F) (r : State X l) (f : Family) (kind : Kind) :
    horn P r f kind = (hornRun F (restore D r) f kind).1 := by
  simp only [horn,answer_eq,clean_eq,path_eq,fillRounds_eq,hornRun,rounds,
    (round_run F (restore D r) f kind _).1]
  cases kind <;> simp only [lastRound,finalCheck,shade_eq,site_eq]

end Grid.Physical.Wire
