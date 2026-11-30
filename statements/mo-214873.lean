import Mathlib

/-!
# Bateman-Horn conjecture, continued

Source: https://mathoverflow.net/questions/214873
Credit: @tbarton16

Is there a simple argument that the infinite product defining the Hardy-Littlewood
constant in the Bateman-Horn conjecture converges, and what is a reasonable
estimate of its convergence speed? ([mathoverflow.net](https://mathoverflow.net/questions/214873/bateman-horn-conjecture-continued))

Fix a nonempty tuple of `k` integer polynomials, indexed by `Fin k` (from `0`
through `k - 1`), with positive leading coefficients. Each is irreducible over
the rationals, and no two differ by a nonzero rational constant factor.
For each prime `p`, let `ω(p)` count the distinct residue classes in `ZMod p`
at which the product of the polynomials vanishes. If the product reduces to
the zero polynomial, all `p` classes count. The tuple is admissible when
`ω(p) < p` for every prime `p`. ([ams.org](https://www.ams.org/journals/mcom/1962-16-079/S0025-5718-1962-0148632-7/S0025-5718-1962-0148632-7.pdf))

For a natural-number cutoff `X`, let `C(X)` be the product of
`(1 - ω(p) / p) / (1 - 1 / p)^k` over all primes `p ≤ X`, with empty product
equal to `1`. The assertion is that `C(X)` tends to a positive real constant
`C` as `X` tends to infinity and that `C(X) / C - 1` is `O(1 / log X)`, with
natural logarithm and an implied constant allowed to depend on the fixed
tuple. This concerns the constant, not the prime-counting asymptotic.
([ams.org](https://www.ams.org/journals/mcom/1962-16-079/S0025-5718-1962-0148632-7/S0025-5718-1962-0148632-7.pdf))
-/

namespace OMA.S_mo_214873

open scoped BigOperators

noncomputable def rootCount (F : Polynomial ℤ) (p : ℕ) (hp : Nat.Prime p) : ℕ := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fintype (ZMod p) := Fintype.ofEquiv (Fin p) (ZMod.finEquiv p).toEquiv
  exact (Finset.univ.filter fun a : ZMod p =>
    (F.map (Int.castRingHom (ZMod p))).IsRoot a).card

noncomputable def cutoffProduct {k : ℕ} (f : Fin k → Polynomial ℤ) (X : ℕ) : ℝ :=
  let F : Polynomial ℤ := ∏ i, f i
  Finset.prod (Nat.primesLE X).attach fun q =>
    let p : ℕ := q.val
    let hp : Nat.Prime p := (Nat.mem_primesLE.mp q.property).2
    (1 - (rootCount F p hp : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k

theorem main :
    ∀ (k : ℕ), 0 < k → ∀ (f : Fin k → Polynomial ℤ),
      (∀ i, 0 < (f i).leadingCoeff) →
      (∀ i, Irreducible ((f i).map (Int.castRingHom ℚ))) →
      (Pairwise fun i j : Fin k =>
        ¬ Associated ((f i).map (Int.castRingHom ℚ)) ((f j).map (Int.castRingHom ℚ))) →
      (∀ (p : ℕ) (hp : Nat.Prime p), rootCount (∏ i, f i) p hp < p) →
      ∃ C : ℝ, 0 < C ∧
        Filter.Tendsto (cutoffProduct f) Filter.atTop (nhds C) ∧
        Asymptotics.IsBigO Filter.atTop
          (fun X : ℕ => cutoffProduct f X / C - 1)
          (fun X : ℕ => 1 / Real.log (X : ℝ)) := by
  sorry

end OMA.S_mo_214873
