import Mathlib

/-!
# The Klee Trick for subsets of ℝ³

Source: https://mathoverflow.net/questions/181158
Credit: @tbarton16

Let K be a metric space admitting a topological embedding into ℝⁿ. Define
Kleeₙ(K) to be the least admissible dimension m such that for every pair of
topological embeddings f₁, f₂ : K → ℝⁿ and every pair of topological embeddings
g₁, g₂ : ℝⁿ → ℝᵐ, there is a homeomorphism h : ℝᵐ → ℝᵐ satisfying
h(g₁(f₁(K))) = g₂(f₂(K)) as sets. The homeomorphism need not match the
parametrizations pointwise. There is no compactness or closed-image assumption,
and the gᵢ need not be coordinate inclusions.

The minimum uses the intended range of natural numbers m ≥ n, excluding the
smaller dimensions where there are no such gᵢ. Euclidean coordinates are indexed
by `Fin m` in dimension m.

Does there exist a metric space K admitting a topological embedding into ℝ³
such that Klee₃(K) = 5?
-/

namespace OMA.S_mo_181158

def KleeProperty (K : Type) [MetricSpace K] (n m : ℕ) : Prop :=
  ∀ (f₁ f₂ : K → EuclideanSpace ℝ (Fin n)),
    Topology.IsEmbedding f₁ → Topology.IsEmbedding f₂ →
    ∀ (g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      Topology.IsEmbedding g₁ → Topology.IsEmbedding g₂ →
      ∃ h : Homeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)),
        Set.image (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
          (Set.range (g₁ ∘ f₁)) = Set.range (g₂ ∘ f₂)

theorem main :
    ∃ (K : Type) (d : MetricSpace K),
      letI : MetricSpace K := d
      (∃ f : K → EuclideanSpace ℝ (Fin 3), Topology.IsEmbedding f) ∧
        IsLeast {m : ℕ | 3 ≤ m ∧ KleeProperty K 3 m} 5 := by
  sorry

end OMA.S_mo_181158
