import Mathlib

/-!
# How are the infinity norm of Fourier transforms of sign vectors distributed?

Source: https://mathoverflow.net/questions/208877
Credit: @tbarton16

For each positive integer n, choose x uniformly from the 2^n sign vectors
in {−1, +1}^n. The time and frequency indices both run from 0 to n − 1.
With ω = exp(−2πi/n), the unnormalized discrete Fourier transform has entries
D_{s,t} = ω^(st). The infinity norm M_n = ‖Dx‖∞ is the maximum of the
complex moduli over all frequencies, including zero and, for even n, n/2.
In Lean, true represents +1 and false represents −1. The indices are
identified with their residue classes for `ZMod.dft`. The probability of
an event is its number of sign vectors divided by 2^n, counting each
vector separately. ([mathoverflow.net](https://mathoverflow.net/questions/208877/how-are-the-infinity-norm-of-fourier-transforms-of-sign-vectors-distributed))

The post asks how M_n is distributed and, in particular, whether the
probability of M_n ≤ 5√n is of order 2^(−n), of order n^c / 2^n, higher,
or lower. Both probability cutoffs below include equality. ([mathoverflow.net](https://mathoverflow.net/questions/208877/how-are-the-infinity-norm-of-fourier-transforms-of-sign-vectors-distributed))

The first clause gives the distribution on the scale of typical fluctuations:
at every real threshold y, the cumulative probability of
M_n²/n − log ⌊(n − 1)/2⌋ converges to exp(−exp(−y)), the standard Gumbel
cumulative distribution function. This is the Davis–Mikosch maximum
periodogram limit on this scale. Conjugate frequencies have equal moduli,
and the one or two real-frequency ordinates do not change the limit.
The logarithm is natural, and the dimensions n ≥ 3 are indexed by m + 3
so that the logarithm has a positive argument. ([projecteuclid.org](https://projecteuclid.org/journals/annals-of-probability/volume-27/issue-1/The-Maximum-of-the-Periodogram-of-a-Non-Gaussian-Sequence/10.1214/aop/1022677270.short))

The second clause addresses the fixed-cutoff comparison: the probability
of M_n ≤ 5√n divided by n^c / 2^n tends to positive infinity for every
fixed real c, including c = 0. This limit runs through all positive
dimensions, indexed by m + 1. It asserts neither an asymptotic equivalent
nor a limiting exponential rate at that cutoff.
-/

namespace OMA.S_mo_208877

noncomputable def signProbability (n : ℕ) (P : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n

noncomputable def fourierNorm (n : ℕ) [NeZero n] (x : Fin n → Bool) : ℝ :=
  ‖ZMod.dft (fun t : ZMod n =>
    if x ((ZMod.finEquiv n).symm t) then (1 : ℂ) else -1)‖

theorem main :
    (∀ y : ℝ,
      Filter.Tendsto
        (fun m : ℕ =>
          signProbability (m + 3) (fun x =>
            (@fourierNorm (m + 3) ⟨Nat.succ_ne_zero (m + 2)⟩ x) ^ 2 /
                ((m + 3 : ℕ) : ℝ) -
              Real.log ((((m + 2) / 2 : ℕ)) : ℝ) ≤ y))
        Filter.atTop (nhds (Real.exp (-Real.exp (-y))))) ∧
    (∀ c : ℝ,
      Filter.Tendsto
        (fun m : ℕ =>
          signProbability (m + 1) (fun x =>
            @fourierNorm (m + 1) ⟨Nat.succ_ne_zero m⟩ x ≤
              5 * Real.sqrt ((m + 1 : ℕ) : ℝ)) /
            (Real.rpow ((m + 1 : ℕ) : ℝ) c / (2 : ℝ) ^ (m + 1)))
        Filter.atTop Filter.atTop) := by
  sorry

end OMA.S_mo_208877
