import Mathlib

/-!
# Does Kaplansky's Zero Divisor Conjecture hold valid for (torsion-free) residually finite groups?

Source: https://mathoverflow.net/questions/203667
Credit: @tbarton16

For every field K and every torsion-free residually finite group G, does the
group algebra K[G] have no zero divisors? That is, for all a and b in K[G],
does a * b = 0 imply a = 0 or b = 0? Here K[G] consists of finitely supported
formal K-linear combinations of elements of G, with multiplication induced
by the group law.

Torsion-free means that only the identity has finite order. Residually finite
means that each nonidentity element has nonidentity image under some
homomorphism to a finite group. The finite target groups may be taken in
`Type`, since any finite group can be transported to a group on `Fin n`.

The source also asks whether every idempotent e in K[G], meaning e * e = e,
is either 0 or 1. The idempotent clause is restricted to positive
characteristic p and to groups that are not residually finite p-groups.
Being residually a finite p-group means that every nonidentity element has
nonidentity image under some homomorphism to a finite p-group. The
zero-divisor clause is stated over fields of every characteristic.
-/

namespace OMA.S_mo_203667

def ResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (H : Type) (_ : Group H) (f : G →* H), Finite H ∧ f g ≠ 1

def ResiduallyFiniteP (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (H : Type) (_ : Group H) (f : G →* H),
      Finite H ∧ IsPGroup p H ∧ f g ≠ 1

theorem main :
    ∀ (K : Type*) [Field K] (G : Type*) [Group G] [IsMulTorsionFree G],
      ResiduallyFinite G →
        NoZeroDivisors (MonoidAlgebra K G) ∧
          (ringChar K ≠ 0 → ¬ ResiduallyFiniteP (ringChar K) G →
            ∀ e : MonoidAlgebra K G, IsIdempotentElem e → e = 0 ∨ e = 1) := by
  sorry

end OMA.S_mo_203667
