import Mathlib

/-!
# Transcendency of certain integrals

Source: https://mathoverflow.net/questions/226802
Credit: @tbarton16

Let p be an even monic polynomial with rational coefficients of degree at
least 4. Can the integral of exp(-p(x)) from minus infinity to plus infinity
be an algebraic number? Is anything known about the transcendence of such
integrals?

The first conjunct states the affirmative answer to the existence question,
without excluding any admissible polynomial. The remaining conjuncts record
the two transcendence results identified in the source discussion: the
integrals for p = X^4 and p = X^6 are both transcendental.

Evenness means p composed with -X equals p, and the degree bound is inclusive.
The coefficients are mapped from ℚ to ℝ before evaluation. All integrals are
over the whole real line with respect to Lebesgue measure. An algebraic
example must have an integrable integrand and an integral algebraic over ℚ.
Transcendence is also taken over ℚ.
-/

namespace OMA.S_mo_226802

theorem main :
    let f (p : Polynomial ℚ) (x : ℝ) : ℝ :=
      Real.exp (-((p.map (algebraMap ℚ ℝ)).eval x))
    let I (p : Polynomial ℚ) : ℝ :=
      MeasureTheory.integral MeasureTheory.volume (f p)
    (∃ p : Polynomial ℚ,
      p.comp (-Polynomial.X) = p ∧
      p.Monic ∧
      4 ≤ p.natDegree ∧
      MeasureTheory.Integrable (f p) MeasureTheory.volume ∧
      IsAlgebraic ℚ (I p)) ∧
    Transcendental ℚ (I (Polynomial.X ^ 4)) ∧
    Transcendental ℚ (I (Polynomial.X ^ 6)) := by
  sorry

end OMA.S_mo_226802
