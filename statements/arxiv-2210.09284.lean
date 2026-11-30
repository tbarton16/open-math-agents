import Mathlib

/-!
# Large sets avoiding infinite arithmetic / geometric progressions

Source: https://arxiv.org/abs/2210.09284
Credit: @tbarton16

Does every Lebesgue measurable set `E ⊆ ℝ` of positive Lebesgue measure
contain a similar copy of an infinite geometric progression? Question 1
asks for real numbers `x`, `s`, and `q` with `s ≠ 0` and `0 < q < 1` such
that `x + s * q ^ n` belongs to `E` for every integer `n ≥ 1`. ([arxiv.org](https://arxiv.org/pdf/2210.09284))

Measurability is taken in the completion of Lebesgue volume. The ratio,
translation, and nonzero scale may all depend on `E`, and the limit `x`
need not belong to `E`. Lean indexes the exponents from zero: the factor
of `q` from starting at one is absorbed into the nonzero scale. The
statement gives the affirmative answer.
-/

namespace OMA.S_arxiv_2210_09284

open MeasureTheory

theorem main :
    ∀ E : Set ℝ,
      @MeasurableSet (NullMeasurableSpace ℝ (volume : Measure ℝ)) inferInstance E →
      0 < volume E →
      ∃ x s q : ℝ, s ≠ 0 ∧ 0 < q ∧ q < 1 ∧
        ∀ n : ℕ, x + s * q ^ n ∈ E := by
  sorry

end OMA.S_arxiv_2210_09284
