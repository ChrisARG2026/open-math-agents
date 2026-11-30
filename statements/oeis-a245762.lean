import Mathlib

/-!
# A245762: Maximum number of edges in a C_4 free subgraph of the n-cube.

Source: https://oeis.org/A245762
Credit: @ChrisARG2026

The entry states that the sequence is related to the famous conjecture of Erdős, linking
Erdős Problem 86 (https://www.erdosproblems.com/86): if `a(n)` is the maximum number of edges in a
subgraph of the hypercube `Q_n` containing no 4-cycle, then `a(n) ≤ (1/2 + o(1)) n 2^(n-1)`
(equivalently, every subgraph of `Q_n` with at least `(1/2 + o(1)) n 2^(n-1)` edges contains a
`C_4`). Erdős proved the matching lower bound `a(n) ≥ (1/2 + c/n) n 2^(n-1)`; the best known
upper bound is about `0.603 n 2^(n-1)` (Baber; Balogh, Hu, Lidický and Liu), so the conjecture is
open. We state it in the form: for every `ε > 0`, for all sufficiently large `n`,
`a(n) ≤ (1/2 + ε) n 2^(n-1)`.

Conventions: `Q n` is the hypercube graph on `Fin n → Bool`, two vertices being adjacent when they
differ in exactly one coordinate. A subgraph is any `H ≤ Q n` (all vertices kept, a subset of the
edges), which is the usual meaning for edge counts. Containing a `C_4` means containing a (not
necessarily induced) copy of `cycleGraph 4`, i.e. `cycleGraph 4 ⊑ H`. `a n` is the supremum of the
edge counts of `C_4`-free subgraphs (a finite, nonempty set of values, bounded by `n 2^(n-1)`).
-/

namespace OMA.S_oeis_a245762

open Filter SimpleGraph

/-- The `n`-dimensional hypercube graph: vertices `Fin n → Bool`, adjacent when they differ in
exactly one coordinate. -/
def Q (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := (Finset.univ.filter fun i => x i ≠ y i).card = 1
  symm := ⟨fun x y h => by simpa only [ne_comm] using h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- A245762(n): the maximum number of edges in a subgraph of `Q n` with no `C_4`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ H : SimpleGraph (Fin n → Bool), H ≤ Q n ∧ ¬ (cycleGraph 4 ⊑ H) ∧
    H.edgeSet.ncard = k}

/-- Erdős' conjecture (Erdős Problem 86), as referenced in A245762:
`a(n) ≤ (1/2 + o(1)) n 2^(n-1)`. -/
theorem main : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (1 / 2 + ε) * n * 2 ^ (n - 1) := by
  sorry

end OMA.S_oeis_a245762
