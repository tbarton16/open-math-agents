import Mathlib

/-!
# A twisted self-dual subgroup lattice

Source: https://mathoverflow.net/questions/177767
Credit: @tbarton16

A lattice is twisted self-dual if it admits an order-reversing bijection whose
inverse also reverses the order, but admits no such bijection whose square,
as a map on the underlying set, is the identity.

Is there a group whose lattice of all subgroups, ordered by inclusion, is
twisted self-dual? The statement asserts existence in the remaining open case:
every element of the group has finite order, some finitely generated subgroup
is infinite, and the subgroup lattice is not modular.
-/

namespace OMA.S_mo_177767

def TwistedSelfDual (X : Type*) [Lattice X] : Prop :=
  Nonempty (X ≃o Xᵒᵈ) ∧
    ¬ (∃ f : X ≃o Xᵒᵈ, Function.Involutive (fun x : X => OrderDual.ofDual (f x)))

theorem main :
    ∃ (G : Type*) (g : Group G),
      letI : Group G := g
      Monoid.IsTorsion G ∧
        (∃ H : Subgroup G, H.FG ∧ Infinite H) ∧
        ¬ IsModularLattice (Subgroup G) ∧
        TwistedSelfDual (Subgroup G) := by
  sorry

end OMA.S_mo_177767
