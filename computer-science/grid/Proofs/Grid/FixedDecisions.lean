import Grid.FixedGreedySolver
import Grid.FixedParseComplete

/-! No parser or program is supplied as a hypothesis. The same file
format and rejection policy are used for both tasks. -/
namespace Grid.FixedDecisions

theorem certificate (row full : Bool) : FixedCheck.Certified (FixedCheck.target row full) :=
  FixedCheck.certifies row full (FixedParse.reader_code row)

theorem greedy (full : Bool) : FixedGreedy.Optimizes full :=
  FixedGreedy.optimizes full (FixedParse.reader_code false)

end Grid.FixedDecisions
