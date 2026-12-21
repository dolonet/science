import TapTime
import CompactDest
import SumDomain

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d m : I → ℕ}

private theorem tapSiteValue {w : ∀ i, Fin (2 ^ d i)} {j : I → ℕ}
    (word : ValueTime x (fun i => Numbering.fin (2 ^ d i)) w)
    (level : WordTime x (fun i => marks (j i))) :
    ValueTime x (fun i => siteNumber (d i)) (fun i => Compact.site (w i) (j i)) :=
  word.pair (level.mod (WordTime.fixed x (marks 64))) (WordTime.fixed x (marks 64))

private theorem tapRootValue (l : LayoutTime x s d) {j : I → ℕ}
    (arg : WordTime x (fun i => marks (j i))) :
    ValueTime x (fun i => siteNumber (d i)) (fun i => rootSite (d i) (j i)) := by
  refine ValueTime.pair
    (e := fun i => Numbering.fin (2 ^ d i)) (f := fun _ => Numbering.fin 64)
    (a := fun i => (rootSite (d i) (j i)).1) (b := fun i => (rootSite (d i) (j i)).2)
    ?_ (WordTime.fixed x (marks 0)) (WordTime.fixed x (marks 64))
  simpa [ValueTime, Numbering.rank, Numbering.fin, rootSite, blockWord] using
    l.depth.reverseBlock arg l.blocks

private theorem tapRecordSize (l : LayoutTime x s d) :
    SizeTime x (fun i => Numbering.bool.prod ((placeNumber (d i)).prod Numbering.bool)) :=
  SizeTime.bool.prod (l.placeSize.prod SizeTime.bool)

private theorem tapSelectorSize (l : LayoutTime x s d) :
    SizeTime x (fun i => (Numbering.fin (packSlots (d i))).prod (Numbering.fin 6)) :=
  (SizeTime.fin ((l.depth.div (WordTime.fixed x (marks 64))).add
    (WordTime.fixed x (marks 1)))).prod (WordTime.fixed x (marks 6))

private theorem tapSelectValue (l : LayoutTime x s d) {j : I → ℕ}
    (bound : ∀ i, j i ≤ d i) (level : WordTime x (fun i => marks (j i)))
    {k : I → Fin 6} (digit : ValueTime x (fun _ => Numbering.fin 6) k) :
    ValueTime x (fun i => Compact.wireNumber (d i))
      (fun i => .inr (.inr (.inl (Compact.bank (bound i),k i)))) := by
  have bank : ValueTime x (fun i => Numbering.fin (packSlots (d i)))
      (fun i => Compact.bank (bound i)) := level.div (WordTime.fixed x (marks 64))
  exact ValueTime.inr (tapRecordSize l) (ValueTime.inr (WordTime.fixed x (marks 1))
    (bank.pair digit (WordTime.fixed x (marks 6))).inl)

private theorem tapRootWireValue (l : LayoutTime x s d) {u v : I → Bool}
    (first : ValueTime x (fun _ => Numbering.bool) u)
    (second : ValueTime x (fun _ => Numbering.bool) v) :
    ValueTime x (fun i => Compact.wireNumber (d i)) (fun i => .inr (.inr (.inr (u i,v i)))) :=
  ValueTime.inr (tapRecordSize l) (ValueTime.inr (WordTime.fixed x (marks 1))
    (ValueTime.inr (tapSelectorSize l) (first.pair second SizeTime.bool)))

theorem LayoutTime.destTime (l : LayoutTime x s d) :
    MapTime x (fun i => Compact.tapNumber (s i) (d i))
      (fun i => (siteNumber (d i)).prod (Compact.wireNumber (d i)))
      (fun i => Compact.dest (s i) (d i)) := by
  let word (i : I) := Numbering.fin (2 ^ d i)
  let inner (i : I) := (Numbering.fin (d i)).prod (word i)
  let a (i : I) := (inner i).prod (Numbering.fin 6)
  let b (i : I) := (inner i).prod
    (Numbering.bool.prod ((Numbering.fin 2).prod Numbering.bool))
  let c (i : I) := (word i).prod (Numbering.fin 5)
  let g (i : I) := (Numbering.fin (s i + 1)).prod (Numbering.bool.prod Numbering.bool)
  let f (i : I) := (Numbering.fin (s i)).prod Numbering.bool
  let target (i : I) := (siteNumber (d i)).prod (Compact.wireNumber (d i))
  have words : SizeTime x word := l.blocks
  have inners : SizeTime x inner := (SizeTime.fin l.depth).prod words
  have bools : SizeTime x (fun _ => Numbering.bool) := SizeTime.bool
  have halves : SizeTime x (fun _ => Numbering.fin 2) := WordTime.fixed x (marks 2)
  have fives : SizeTime x (fun _ => Numbering.fin 5) := WordTime.fixed x (marks 5)
  have sixes : SizeTime x (fun _ => Numbering.fin 6) := WordTime.fixed x (marks 6)
  have sa : SizeTime x a := inners.prod sixes
  have sb : SizeTime x b := inners.prod (bools.prod (halves.prod bools))
  have sc : SizeTime x c := words.prod fives
  have sg : SizeTime x g :=
    (SizeTime.fin (l.bound.add (WordTime.fixed x (marks 1)))).prod (bools.prod bools)
  have sf : SizeTime x f := (SizeTime.fin l.bound).prod bools
  have st : SizeTime x target := l.siteSize.prod l.wireSize
  have ma : MapTime x a target (fun i tap => Compact.dest (s i) (d i) (.inl tap)) := by
    refine MapTime.build _ sa st ?_
    intro J B _ y r tap env arg
    have lu := l.pull r env
    have wt := words.pull r env
    have rows := arg.fst (sixes.pull r env)
    have level : WordTime y (fun j => marks (tap j).1.1.val) := rows.fst wt
    have wire := tapSelectValue lu (fun j => (tap j).1.1.isLt.le) level
      (arg.snd (sixes.pull r env))
    exact (tapSiteValue (rows.snd wt) level).pair wire lu.wireSize
  have mb : MapTime x b target (fun i tap => Compact.dest (s i) (d i) (.inr (.inl tap))) := by
    refine MapTime.build _ sb st ?_
    intro J B _ y r tap env arg
    have lu := l.pull r env
    have wt := words.pull r env
    have bt := bools.pull r env
    have ht := halves.pull r env
    have tails := bt.prod (ht.prod bt)
    have rows := arg.fst tails
    have level : WordTime y (fun j => marks (tap j).1.1.val) := rows.fst wt
    have word := rows.snd wt
    have flags := arg.snd tails
    have child := flags.fst (ht.prod bt)
    have rest := flags.snd (ht.prod bt)
    have bank : ValueTime y (fun j => Numbering.fin (packSlots (d (r j))))
        (fun j => Compact.bank (show (tap j).1.1.val + 1 ≤ d (r j) from (tap j).1.1.isLt)) :=
      (level.add (WordTime.fixed y (marks 1))).div (WordTime.fixed y (marks 64))
    have four : SizeTime y (fun _ => Numbering.fin 4) := WordTime.fixed y (marks 4)
    have leading : WordTime y (fun j => marks (Compact.leading (tap j).1.2)) :=
      ((WordTime.fixed y (marks 2)).mul word).div lu.blocks
    have pin : ValueTime y (fun _ => Numbering.fin 4)
        (fun j => Compact.childPin (tap j).1.2 (tap j).2.2.1) :=
      ((WordTime.fixed y (marks 2)).mul leading).add (rest.fst bt)
    have place := bank.pair pin four
    have record := child.pair (place.pair (rest.snd bt) bt) (lu.placeSize.prod bt)
    have wire : ValueTime y (fun j => Compact.wireNumber (d (r j)))
        (fun j => .inl ((tap j).2.1,
          (Compact.bank (show (tap j).1.1.val + 1 ≤ d (r j) from (tap j).1.1.isLt),
            Compact.childPin (tap j).1.2 (tap j).2.2.1), (tap j).2.2.2)) := record.inl
    exact (tapSiteValue word level).pair wire lu.wireSize
  have mc : MapTime x c target
      (fun i tap => Compact.dest (s i) (d i) (.inr (.inr (.inl tap)))) := by
    refine MapTime.build _ sc st ?_
    intro J B _ y r tap env arg
    have lu := l.pull r env
    have digit : ValueTime y (fun _ => Numbering.fin 6) (fun j => (tap j).2.castSucc) :=
      arg.snd (fives.pull r env)
    have wire := tapSelectValue lu (fun _ => le_rfl) lu.depth digit
    exact (tapSiteValue (arg.fst (fives.pull r env)) lu.depth).pair wire lu.wireSize
  have mg : MapTime x g target
      (fun i tap => Compact.dest (s i) (d i) (.inr (.inr (.inr (.inl tap))))) := by
    refine MapTime.build _ sg st ?_
    intro J B _ y r tap env arg
    have lu := l.pull r env
    have bt := bools.pull r env
    have index : WordTime y (fun j => marks (tap j).1.val) := arg.fst (bt.prod bt)
    have site := tapRootValue lu (lu.bound.add index)
    have flags := arg.snd (bt.prod bt)
    exact site.pair (tapRootWireValue lu (flags.fst bt) (flags.snd bt)) lu.wireSize
  have mf : MapTime x f target
      (fun i tap => Compact.dest (s i) (d i) (.inr (.inr (.inr (.inr tap))))) := by
    refine MapTime.build _ sf st ?_
    intro J B _ y r tap env arg
    have lu := l.pull r env
    have bt := bools.pull r env
    have input : WordTime y (fun j => marks (tap j).1.val) := arg.fst bt
    have privateInput : ValueTime y (fun j => Compact.wireNumber (d (r j)))
        (fun _ => .inr (.inl 0)) :=
      ValueTime.inr (tapRecordSize lu) (ValueTime.inl (WordTime.fixed y (marks 0)))
    have off : ValueTime y (fun _ => Numbering.bool) (fun _ => false) := WordTime.fixed y _
    have wire := ValueTime.cond (arg.snd bt).toSymbol privateInput (tapRootWireValue lu off off)
    exact (tapRootValue lu input).pair wire lu.wireSize
  exact MapTime.sumDom sa (sb.sum (sc.sum (sg.sum sf))) st ma
    (MapTime.sumDom sb (sc.sum (sg.sum sf)) st mb
      (MapTime.sumDom sc (sg.sum sf) st mc (MapTime.sumDom sg sf st mg mf)))

theorem LayoutTime.tapLocations (l : LayoutTime x s d)
    (ms : WordTime x (fun i => marks (m i))) (big : ∀ i, 2 * s i < 2 ^ d i)
    (fit : ∀ i, 22 * packSlots (d i) + 5 ≤ m i) :
    MapTime x (fun i => Compact.tapNumber (s i) (d i))
      (fun i => ((siteNumber (d i)).sum (Numbering.fin (s i))).prod (Numbering.fin (m i)))
      (fun i => Compact.embedding (big i) (fit i)) := by
  have widths := l.siteSize.prod l.wireSize
  have coord := SizeTime.fin ms
  refine MapTime.build _ l.tapSize ((l.siteSize.sum (SizeTime.fin l.bound)).prod coord) ?_
  intro J B _ y r tap env arg
  have mapped := (l.destTime.pull r env).apply (widths.pull r env) arg
  have wire := l.wireSize.pull r env
  have site := mapped.fst wire
  have bit : ValueTime y (fun j => Numbering.fin (m (r j)))
      (fun j => Compact.index (fit (r j)) (Compact.dest (s (r j)) (d (r j)) (tap j)).2) :=
    mapped.snd wire
  exact site.inl.pair bit (coord.pull r env)


/-- The selected coordinates in the numbering of all rows. -/
theorem LayoutTime.tapPointLocations (l : LayoutTime x s d)
    (ms : WordTime x (fun i => marks (m i))) (big : ∀ i, 2 * s i < 2 ^ d i)
    (fit : ∀ i, 22 * packSlots (d i) + 5 ≤ m i) :
    MapTime x (fun i => Compact.tapNumber (s i) (d i))
      (fun i => (pointNumber (s i) (d i)).prod (Numbering.fin (m i)))
      (fun i j => (.inr (Compact.embedding (big i) (fit i) j).1,
        (Compact.embedding (big i) (fit i) j).2)) := by
  have inputs := SizeTime.fin l.bound
  have coord := SizeTime.fin ms
  have size := (l.siteSize.sum inputs).prod coord
  refine MapTime.build _ l.tapSize (l.pointSize.prod coord) ?_
  intro J B _ y r tap env arg
  have mapped := ((l.tapLocations ms big fit).pull r env).apply (size.pull r env) arg
  have width := coord.pull r env
  exact (ValueTime.inr (inputs.pull r env) (mapped.fst width)).pair (mapped.snd width) width

end Andreev.Bit

#print axioms Andreev.Bit.LayoutTime.destTime
#print axioms Andreev.Bit.LayoutTime.tapLocations
#print axioms Andreev.Bit.LayoutTime.tapPointLocations
