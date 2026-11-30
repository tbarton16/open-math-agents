import Mathlib

/-!
# Is every supersmooth function a local polynomial?

Source: https://mathoverflow.net/questions/182423
Credit: @tbarton16

Let `c < d` be real numbers and let `f : (c,d) → ℝ` be infinitely
differentiable. We represent `f` by a function on `ℝ` and require smoothness
only on `(c,d)`. Its values outside `(c,d)` do not affect the statement.

Call `f` a local polynomial if there is a countable family of open
subintervals of `(c,d)` whose union is dense in `(c,d)` and on each of which
`f` agrees everywhere with a real polynomial. The polynomial may vary from
one subinterval to another. Equivalently, the points with such an open
interval neighborhood are dense in the subspace topology of `(c,d)`;
subintervals with rational endpoints suffice for the countable family.

Call `f` Lebesgue supersmooth if, for every real sequence `a`, the sequence
`a n * f⁽ⁿ⁾(x)` tends to zero for Lebesgue-almost every `x` in `(c,d)`,
using Lebesgue measure restricted to that interval. Call `f` Baire
supersmooth if, for every real sequence `a`, the same convergence holds
except on a meager subset of `(c,d)` in its subspace topology. In each
definition the exceptional set may depend on `a`. The sequences are indexed
by natural numbers starting at zero, and the derivative of order zero is `f`.

Is every Lebesgue supersmooth function a local polynomial? Is every Baire
supersmooth function a local polynomial? The source gives no expected answer
to either question, so the statement asserts both implications. The source
also invites generalizations to higher dimensions and other notions of
smallness without specifying a further assertion.
-/

namespace OMA.S_mo_182423

open Filter MeasureTheory
open scoped ContDiff Topology

def IsLocalPolynomial (c d : ℝ) (f : ℝ → ℝ) : Prop :=
  Dense {x : Set.Ioo c d |
    ∃ u v : ℝ, x.val ∈ Set.Ioo u v ∧ Set.Ioo u v ⊆ Set.Ioo c d ∧
      ∃ p : Polynomial ℝ, Set.EqOn f (fun y => p.eval y) (Set.Ioo u v)}

theorem main :
    ∀ (c d : ℝ), c < d → ∀ (f : ℝ → ℝ),
      ContDiffOn ℝ ∞ f (Set.Ioo c d) →
        ((∀ a : ℕ → ℝ, ∀ᵐ x ∂(volume.restrict (Set.Ioo c d)),
            Tendsto (fun n : ℕ => a n * iteratedDeriv n f x) atTop (𝓝 (0 : ℝ))) →
          IsLocalPolynomial c d f) ∧
        ((∀ a : ℕ → ℝ, IsMeagre {x : Set.Ioo c d |
            ¬ Tendsto (fun n : ℕ => a n * iteratedDeriv n f x.val) atTop (𝓝 (0 : ℝ))}) →
          IsLocalPolynomial c d f) := by
  sorry

end OMA.S_mo_182423
