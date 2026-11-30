import Mathlib

/-!
# More on the sum-freedom of the multiplicative inverse function

Source: https://arxiv.org/abs/2407.14660
Credit: @tbarton16

For positive integers n and k with 4 ≤ k ≤ n − 4, inclusive, and with k
coprime to n, the multiplicative inverse function on the field with 2^n
elements is conjectured not to be kth-order sum-free. Here kth-order
sum-freedom means that the sum of the function values on every
k-dimensional affine subspace over the field with two elements is nonzero.

Since affine subspaces not containing zero are already known to have
nonzero sum, the required witness for each such pair (n, k) is a linear
subspace of dimension k over the field with two elements whose inverse
sum is zero. The ambient field is `GaloisField 2 n`, with scalars `ZMod 2`.
The inverse function is x ↦ x^(2^n − 2), which in this range is ordinary
inversion on nonzero elements and takes zero to zero. Thus the sum is
taken over every element of the subspace once, including zero.
-/

namespace OMA.S_arxiv_2407_14660

open scoped BigOperators

theorem main : ∀ (n k : ℕ), 4 ≤ k → k ≤ n - 4 → Nat.Coprime k n →
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ V : Submodule (ZMod 2) (GaloisField 2 n),
      letI : Fintype ↥V := Fintype.ofFinite ↥V
      Module.finrank (ZMod 2) ↥V = k ∧
        (∑ x : ↥V, (x : GaloisField 2 n)⁻¹) = 0 := by
  sorry

end OMA.S_arxiv_2407_14660
