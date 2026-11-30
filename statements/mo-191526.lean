import Mathlib

/-!
# Families of Sets with Two Intersection Numbers

Source: https://mathoverflow.net/questions/191526
Credit: @tbarton16

For natural numbers `k` and `n` and a set `I` of natural numbers, a family
`F` of `k`-element subsets of `{1, …, n}` is `I`-intersecting if the size
of `A ∩ B` belongs to `I` for every two distinct members `A` and `B` of `F`.
The allowed sizes in `I` need not all occur.

The question is whether Delsarte's linear programming bound is not tight
in both of the following cases:
* For `n = 49`, `k = 13`, and `I = {1, 4}`, every such family has strictly
  fewer than 196 members.
* For `n = 21`, `k = 13`, and `I = {7, 9}`, every such family has strictly
  fewer than 105 members.

The ground set is represented by `Fin n`, with index `i` corresponding to
point `i.val + 1`. Both the family and its blocks are finite sets, so
neither blocks nor points within a block are counted with multiplicity.
-/

namespace OMA.S_mo_191526

theorem main :
    (∀ F : Finset (Finset (Fin 49)),
      (∀ A ∈ F, Finset.card A = 13) →
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        Finset.card (A ∩ B) ∈ ({1, 4} : Set ℕ)) →
      Finset.card F < 196) ∧
    (∀ F : Finset (Finset (Fin 21)),
      (∀ A ∈ F, Finset.card A = 13) →
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        Finset.card (A ∩ B) ∈ ({7, 9} : Set ℕ)) →
      Finset.card F < 105) := by
  sorry

end OMA.S_mo_191526
