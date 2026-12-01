import Mathlib

/-!
# Homogeneous polynomial

Source: https://mathoverflow.net/questions/195491
Credit: @tbarton16

Can a homogeneous harmonic polynomial map `p(x) = (p₁(x), p₂(x), p₃(x))`
with `p(0) = 0` and odd degree `m ≥ 3` be injective on the unit ball `B³`
as a map into `ℝ³`?

Here `B³` is the open Euclidean ball of radius one centered at the origin.
The degree `m` is a natural number, and `Fin 3` indexes both the input
variables and the three output coordinates, starting at zero in Lean.
Each `pᵢ` is a real polynomial in the three input variables. Harmonicity
means that the sum of its three second formal partial derivatives is the
zero polynomial. Homogeneity of degree `m` means that
`pᵢ(t x) = t^m pᵢ(x)` for every coordinate `i`, every real scalar `t`, and
every `x` in `ℝ³`; this allows a coordinate polynomial to be zero.

The answer formalized here is no: for every such map there are two
distinct points of `B³` with the same image.
-/

namespace OMA.S_mo_195491

open scoped BigOperators

theorem main :
    ∀ (m : ℕ) (p : Fin 3 → MvPolynomial (Fin 3) ℝ),
      Odd m →
      3 ≤ m →
      (∀ i, (p i).IsHomogeneous m) →
      (∀ i, (∑ j : Fin 3, MvPolynomial.pderiv j (MvPolynomial.pderiv j (p i))) = 0) →
      let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
        fun x => WithLp.toLp 2 (fun i => MvPolynomial.eval x.ofLp (p i))
      f 0 = 0 → ¬ Set.InjOn f (Metric.ball 0 1) := by
  sorry

end OMA.S_mo_195491
