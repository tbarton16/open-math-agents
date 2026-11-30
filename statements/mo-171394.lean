import Mathlib

/-!
# Positive, Uni-modal, Log-concave Combinatorics

Source: https://mathoverflow.net/questions/171394
Credit: @tbarton16

Let `a` be a sequence of positive real numbers indexed by the natural numbers
starting at zero. It is uni-modal if there is a mode `m` such that
`a k < a (k + 1)` for every `k < m` and `a (k + 1) < a k` for every `k ≥ m`.
The mode may be zero, in which case the increasing part is empty.

Strict log-concavity means `a j / a (j + 1) > a (j - 1) / a j` for every
`j ≥ 1`. Since the terms are positive, this is stated by cross-multiplying
and writing `j = k + 1`.

Must every such sequence admit a natural number `n`, possibly zero, for which
the two sums of `choose n k * (a (k + 1) - a k) * (-1)^(n - k)` and
`choose n k * (a (k + 1) + a k) * (-1)^(n - k)`, each over `0 ≤ k ≤ n`,
have strictly opposite signs? The binomial coefficients are cast to real
numbers, and the exponents are natural numbers. Neither sum may be zero.

Equivalently, for the exponential generating function `f` of `a`, the
question asks whether `exp(-x) * (f' - f)` and `exp(-x) * (f' + f)` have
Taylor coefficients at zero of strictly opposite signs at some common order.
-/

namespace OMA.S_mo_171394

open scoped BigOperators

theorem main :
    ∀ a : ℕ → ℝ,
      (∀ k : ℕ, 0 < a k) →
      (∃ m : ℕ,
        (∀ k : ℕ, k < m → a k < a (k + 1)) ∧
        (∀ k : ℕ, m ≤ k → a (k + 1) < a k)) →
      (∀ k : ℕ, a k * a (k + 2) < (a (k + 1)) ^ 2) →
      ∃ n : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (a (k + 1) - a k) * (-1 : ℝ) ^ (n - k)) *
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (a (k + 1) + a k) * (-1 : ℝ) ^ (n - k)) < 0 := by
  sorry

end OMA.S_mo_171394
