import Mathlib

/-!
# A question on partial fraction decompositions

Source: https://mathoverflow.net/questions/178616
Credit: @tbarton16

Let `p ≥ 1` and `m ≥ 0` be natural numbers with `2m ≤ p`. A pole set in
`𝒮ₚ,ₘ` consists of the conjugate pairs `aₙ + i bₙ, aₙ - i bₙ` for
`1 ≤ n ≤ m`, followed by the real poles `aₘ₊₁, …, aₚ₋ₘ`. All `p - m`
real parts `aₙ` are negative and pairwise distinct, and all `m` numbers
`bₙ` are positive. In a `Fin p` family, the source index `n` is represented
by the zero-based index `n - 1`. Each pair is listed with positive imaginary
part first, and the real poles begin at zero-based index `2m`.

For `s ∈ 𝒮ₚ,ₘ`, the squares of the poles are distinct. Define `cₙ` by the
partial fraction decomposition
`1 / ∏ⱼ (x + sⱼ²) = ∑ₙ cₙ sₙ / (x + sₙ²)`, with indices from `1` to `p`.
Thus `cₙ` is the reciprocal of `sₙ ∏_{j ≠ n} (sⱼ² - sₙ²)`.

Take another admissible family `t` with the same real part as `s` at each
corresponding index and with a different set of poles. Keep the `cₙ` from
`s` and replace each `sₙ` in the partial fractions by `tₙ`. Putting the
result over the common denominator `∏ⱼ (x + tⱼ²)` gives the numerator
polynomial `Q`. The fixed-real-parts conjecture is that `Q` is nonconstant
for every such choice, meaning that it is not equal to the constant
polynomial of any complex number.
-/

namespace OMA.S_mo_178616

def realPartIndex {p : ℕ} (m : ℕ) (i : Fin p) : ℕ :=
  if i.val < 2 * m then i.val / 2 else i.val - m

def Admissible {p : ℕ} (m : ℕ) (s : Fin p → ℂ) : Prop :=
  (∀ i, (s i).re < 0) ∧
  (∀ i j, (s i).re = (s j).re ↔ realPartIndex m i = realPartIndex m j) ∧
  (∀ i, 2 * m ≤ i.val → (s i).im = 0) ∧
  (∀ i, i.val < 2 * m → i.val % 2 = 0 → 0 < (s i).im) ∧
  (∀ i j, i.val < 2 * m → i.val % 2 = 0 → j.val = i.val + 1 →
    (s j).im = -((s i).im))

noncomputable def partialFractionCoefficient {p : ℕ} (s : Fin p → ℂ)
    (i : Fin p) : ℂ :=
  (s i * ((Finset.univ.erase i).prod fun j => s j ^ 2 - s i ^ 2))⁻¹

noncomputable def Q {p : ℕ} (s t : Fin p → ℂ) : Polynomial ℂ :=
  Finset.univ.sum fun i : Fin p =>
    Polynomial.C (partialFractionCoefficient s i * t i) *
      (Finset.univ.erase i).prod (fun j => Polynomial.X + Polynomial.C (t j ^ 2))

theorem main :
    ∀ (p m : ℕ), 1 ≤ p → 2 * m ≤ p →
      ∀ (s t : Fin p → ℂ), Admissible m s → Admissible m t →
        (∀ i, (s i).re = (t i).re) →
        Set.range s ≠ Set.range t →
        ∀ k : ℂ, Q s t ≠ Polynomial.C k := by
  sorry

end OMA.S_mo_178616
