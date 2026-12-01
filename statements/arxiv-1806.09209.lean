import Mathlib

/-!
# Definability in the substructure ordering of finite directed graphs

Source: https://arxiv.org/abs/1806.09209
Credit: @tbarton16

Let D be the set of isomorphism types of finite directed graphs with nonempty
vertex sets. The edge relation is arbitrary: loops are allowed, and between
distinct vertices either, both, or neither of the directed edges may be present.
Labelled representatives have vertex sets `Fin (n + 1)` for `n : ℕ`, so all
positive vertex counts are included and the empty graph is excluded.

The substructure order puts G below H if G is isomorphic to the digraph induced
on some subset of the vertices of H. Equivalently, there is an injection from
G to H that preserves and reflects adjacency, including loops. The quotient
identifies graphs that admit induced embeddings in both directions. This is
exactly isomorphism, since the two embeddings force equal finite vertex counts
and hence are bijective.

The conjecture is that the automorphism group of this entire poset, with no
distinguished constants and with multiplication given by composition, is
isomorphic as a group to `(ℤ₂⁴ × S₄) ⋊_α ℤ₂`. The four binary factors are
grouped into two pairs, for pairs of distinct loopless vertices and pairs of
distinct looped vertices, respectively. Within each pair of factors, the first
generator exchanges the zero-edge and two-edge patterns, and the second reverses
the one-edge patterns. The symmetric group acts on the four patterns between
a loopless vertex and a looped vertex, recorded by two bits: first the edge
from the loopless vertex to the looped vertex, then the edge in the opposite
direction. The generator of the outer ℤ₂ toggles all loops. Its action α
exchanges the two pairs of binary factors and conjugates the permutation of
the mixed patterns by the swap of the two bits.
-/

namespace OMA.S_arxiv_1806_09209

abbrev LabelledDigraph := Σ n : ℕ, Digraph (Fin (n + 1))

abbrev Induced (G H : LabelledDigraph) : Prop :=
  Nonempty (RelEmbedding G.2.Adj H.2.Adj)

abbrev labelledPreorder : Preorder LabelledDigraph where
  le := Induced
  lt G H := Induced G H ∧ ¬ Induced H G
  le_refl G := ⟨RelEmbedding.refl G.2.Adj⟩
  le_trans _ _ _ h₁ h₂ :=
    Nonempty.elim h₁ fun f => Nonempty.elim h₂ fun g => ⟨f.trans g⟩
  lt_iff_le_not_ge _ _ := Iff.rfl

abbrev D : Type :=
  letI : Preorder LabelledDigraph := labelledPreorder
  letI : LE LabelledDigraph := labelledPreorder.toLE
  Antisymmetrization LabelledDigraph (· ≤ ·)

noncomputable def digraphOrder : PartialOrder D :=
  letI : Preorder LabelledDigraph := labelledPreorder
  letI : LE LabelledDigraph := labelledPreorder.toLE
  inferInstanceAs (PartialOrder (Antisymmetrization LabelledDigraph (· ≤ ·)))

abbrev C₂ := Multiplicative (ZMod 2)

abbrev ArcPattern := Bool × Bool

abbrev BaseGroup := ((C₂ × C₂) × (C₂ × C₂)) × Equiv.Perm ArcPattern

def swapArcs : Equiv.Perm ArcPattern :=
  Equiv.prodComm Bool Bool

def loopSwap : MulAut BaseGroup :=
  MulEquiv.prodCongr MulEquiv.prodComm (MulAut.conj swapArcs)

def loopFlipGenerator : C₂ :=
  Multiplicative.ofAdd (1 : ZMod 2)

def alpha : C₂ →* MulAut BaseGroup where
  toFun t := if t.toAdd = 0 then 1 else loopSwap
  map_one' := if_pos rfl
  map_mul' x y := by
    change (if (x * y).toAdd = 0 then 1 else loopSwap) =
      (if x.toAdd = 0 then 1 else loopSwap) * (if y.toAdd = 0 then 1 else loopSwap)
    have hloop : loopSwap * loopSwap = 1 := by
      have hs : swapArcs * swapArcs = 1 :=
        Equiv.ext fun ⟨_, _⟩ => rfl
      have hc : MulAut.conj swapArcs * MulAut.conj swapArcs = 1 := by
        rw [← map_mul, hs, map_one]
      apply MulEquiv.ext
      rintro ⟨⟨a, b⟩, σ⟩
      change ((a, b), (MulAut.conj swapArcs * MulAut.conj swapArcs) σ) = ((a, b), σ)
      exact congrArg (fun τ : MulAut (Equiv.Perm ArcPattern) => ((a, b), τ σ)) hc
    have hcases : ∀ z : C₂, z = 1 ∨ z = loopFlipGenerator := by
      change ∀ z : Fin 2, z = 0 ∨ z = 1
      decide
    have hzero : (1 : C₂).toAdd = 0 := rfl
    have hne : loopFlipGenerator.toAdd ≠ 0 := by decide
    have hsq : loopFlipGenerator * loopFlipGenerator = 1 := by decide
    rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl <;>
      simp [hzero, hne, hsq, hloop]

theorem main :
    letI : LE D := digraphOrder.toPreorder.toLE
    Nonempty ((D ≃o D) ≃* SemidirectProduct BaseGroup C₂ alpha) := by
  sorry

end OMA.S_arxiv_1806_09209
