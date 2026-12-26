# Checking dictionary witnesses

This development covers the verifier in Proposition 17.
Import `Grid.VerifierUniform` to obtain both implementations and the
connection to the row reduction.

## Indexed program

`Grid.Verifier.Loop.verifyIndexed` takes the side lengths of a box, a
mode, a binary budget, a complete truth table and an array of records.
It returns a Boolean and a cost. Its forward computation uses finite
integer loops. The witness has two bit vectors on cells and a bit matrix
on ordered pairs of cells per record. Equal displacements must have
equal bits. Full mode requires every fitting shift. Specified mode allows
any nonempty subset. The budget counts records before removing duplicates.

Write d for the dimension, n for the product of the positive side lengths,
N for the table length 2^n, r for the record count and k for the number
of budget bits. The budget is little-endian. Cell indices are mixed-radix
numbers with the first axis varying fastest. Bit i of the row index gives
the colour of cell i. `coords_inj`, `bits_inj` and `row_mem` justify
these addresses. Inverse permutations occur only in the interpretation.

* `Loop.indexed_correct` proves that every dictionary representable within
  budget has an accepting witness with r at most N and conversely. This
  uses the manuscript's actual families of searches on the screen.
* `Loop.Layout.run_spec` characterizes acceptance of individual indexed
  witnesses. `Loop.metered_eq` identifies the metered and Boolean runs.
* `Loop.program_size` computes the exact number of nodes of the program
  expanded from the integer loops. The expression `Loop.work` is a
  polynomial in d, n, N, r and k. In its definition `foldSize s a`
  is 1 + s(a + 1), including one binary gate per iteration.
* `Loop.indexed_cost` bounds metered work by
  n d (3d + 1) + 7 work(d,n,N,N,k) + 1. This includes coordinate
  materialization and the arity check, including rejection for r > N.
  The input array dimensions and positivity of the side lengths are
  conditions on well-formed instances.

The indexed cost model charges one for a constant, indexed bit read,
address bit extraction, binary gate or count comparison. Testing equality
of two differences on an axis takes four coordinate reads, two subtractions
and a comparison. The coordinate pass charges a side read, a digit
division or remainder, and a pointer advance or final increment per
digit, plus one store. `Loop.coordinate_bound` bounds coordinates by n.
The cost describes these operations on the expanded loop program.
It excludes Lean runtime overhead, generation of the program syntax,
input parsing and translating indexed accesses into machine instructions.

## Boolean formula on raw witness bits

`Grid.Verifier.verify_spec` includes the record length check.
`coherent_iff` characterizes the canonical record encoding.
`budget_spec`, `legal_spec` and `accepts_spec` connect the binary
comparator, rule tests and image match to the mathematical predicates.
Every table entry is compared against the proposed dictionary.

`Grid.Verifier.rectangular_verifier` gives one formula per screen,
shift convention and budget length. A one-hot header selects the number
of records and unused bits must be zero. For m = N + k, witness length
is at most m + 1 + 2m² + m³. `Fixed.fixedBound` gives the degree-six
formula size bound. Every constant and input occurrence and each
binary gate costs one, without sharing. The geometric constants for
this second construction are fixed by the screen.

`row_spec`, `row_bounds` and `projected` use the actual table and
budget ports of the Min-DNF reduction. These results establish the
verification statements above. The full [machine statement](Proofs/Grid/SingleTargets.lean) uses a separate compilation to a listed one-tape machine and proves hardness directly from such machines. The two verifier bounds here can be read independently.
