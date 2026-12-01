import Mathlib

/-!
# Classical Poincaré conjecture via 4D topology

Source: https://arxiv.org/abs/2103.16001
Credit: @tbarton16

Every homotopy 3-sphere is diffeomorphic to the 3-sphere.

A homotopy 3-sphere is a Hausdorff, second-countable smooth real
3-manifold without boundary whose underlying topological space is
homotopy equivalent to the standard 3-sphere. The standard 3-sphere
is the unit sphere centered at the origin in Euclidean 4-space, with
its standard smooth structure. The conclusion asks for a diffeomorphism,
not necessarily one realizing any particular homotopy equivalence.
-/

namespace OMA.S_arxiv_2103_16001

open scoped Manifold ContDiff

theorem main : ∀ (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M],
    Nonempty (ContinuousMap.HomotopyEquiv M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨(Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).trans
        (Fintype.card_fin 4)⟩
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) := by
  sorry

end OMA.S_arxiv_2103_16001
