import Mathlib

/-!
# Infinite counter-examples to Borsuk conjecture

Source: https://mathoverflow.net/questions/196319
Credit: @tbarton16

For a natural number `d`, work in `EuclideanSpace ℝ (Fin d)` with the
Euclidean metric. A Borsuk counterexample is a bounded set of positive
diameter that cannot be covered by `d + 1` subsets of strictly smaller
diameter than the original set. Diameter is the supremum of pairwise
distances, whether or not it is attained. A cover is indexed by
`Fin (d + 1)`, from `0` through `d`, and its union must be exactly the set
being covered. The pieces may overlap or be empty, with empty pieces
having diameter zero.

Does the real convex hull of every finite Borsuk counterexample give an
infinite Borsuk counterexample in the same dimension?

In the other direction, can the de Bruijn–Erdős theorem give finite
obstructions? For each real threshold `t` strictly below the diameter of
an infinite counterexample, ask for a finite subset that cannot be covered
by `d + 1` pieces of diameter at most `t`. For nonnegative `t`, the graph
used for coloring joins pairs at distance greater than `t`. The finite
witness can depend on `t`, and the bound is `t`, not the witness's own
diameter.

Finally, can there be a dimension with an infinite Borsuk counterexample
but no finite Borsuk counterexample anywhere in that dimension? In this
last question every candidate set is tested against its own diameter.
-/

namespace OMA.S_mo_196319

def HasDiameterCover {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (P : ℝ → Prop) : Prop :=
  ∃ C : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
    Set.iUnion C = S ∧ ∀ i, P (Metric.diam (C i))

def IsBorsukCounterexample {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Bornology.IsBounded S ∧
    0 < Metric.diam S ∧
    ¬ HasDiameterCover S (fun r => r < Metric.diam S)

theorem main :
    (∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
      S.Finite → IsBorsukCounterexample S →
        (convexHull ℝ S).Infinite ∧ IsBorsukCounterexample (convexHull ℝ S)) ∧
    (∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
      S.Infinite → IsBorsukCounterexample S →
        ∀ t : ℝ, t < Metric.diam S →
          ∃ F : Set (EuclideanSpace ℝ (Fin d)),
            F.Finite ∧ F ⊆ S ∧ ¬ HasDiameterCover F (fun r => r ≤ t)) ∧
    (∃ d : ℕ,
      (∃ S : Set (EuclideanSpace ℝ (Fin d)), S.Infinite ∧ IsBorsukCounterexample S) ∧
      ¬ (∃ F : Set (EuclideanSpace ℝ (Fin d)), F.Finite ∧ IsBorsukCounterexample F)) := by
  sorry

end OMA.S_mo_196319
