import Mathlib

/-!
# Diagonalization for sums of Hermitian matrices

Source: https://mathoverflow.net/questions/164209
Credit: @tbarton16

Let A and B be Hermitian n × n complex matrices with AB ≠ BA. Must there
exist distinct complex numbers u and v such that neither A + uB nor A + vB
is diagonalizable? The statement below gives the affirmative answer.
The source also asks whether there is a direct proof without the
Motzkin–Taussky theorem.

The size n ranges over the natural numbers, with rows and columns indexed
by `Fin n` (from 0 to n − 1). At n = 0 the noncommutativity hypothesis
cannot hold. Diagonalizability means similarity over ℂ to a diagonal
matrix by an invertible complex matrix, not necessarily a unitary one.
-/

namespace OMA.S_mo_164209

def IsDiagonalizable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ d : Fin n → ℂ, IsConj M (Matrix.diagonal d)

theorem main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
      A.IsHermitian → B.IsHermitian → A * B ≠ B * A →
        ∃ u v : ℂ, u ≠ v ∧
          ¬ IsDiagonalizable (A + u • B) ∧
          ¬ IsDiagonalizable (A + v • B) := by
  sorry

end OMA.S_mo_164209
