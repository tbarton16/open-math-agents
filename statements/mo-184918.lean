import Mathlib

/-!
# The behavior of series involving special subsets of the prime numbers

Source: https://mathoverflow.net/questions/184918
Credit: @tbarton16

The edited question asks whether the series of reciprocals of primes `p`
whose gap to the next prime is strictly less than `log p / log (log p)`
converges. For each natural prime `p`, the next prime `q` is the least
natural prime strictly greater than `p`. The logarithms are natural, and
the gap `q - p`, the comparison, and the reciprocals are taken in the reals.
Every qualifying prime contributes `1 / p` once, with no additional lower
cutoff.

The conjectural answer to the edited question is no: the partial sums in
increasing prime order tend to positive infinity. Since the terms are
nonnegative, this is expressed by failure of summability.
-/

namespace OMA.S_mo_184918

def ShortGapPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧
    ∃ q : ℕ, IsLeast {r : ℕ | p < r ∧ Nat.Prime r} q ∧
      (q : ℝ) - (p : ℝ) < Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))

theorem main : ¬ Summable (fun p : {p : ℕ // ShortGapPrime p} =>
    (1 : ℝ) / (p.val : ℝ)) := by
  sorry

end OMA.S_mo_184918
