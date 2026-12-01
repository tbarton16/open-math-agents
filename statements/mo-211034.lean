import Mathlib

/-!
# Explicit bounds for exceptional zeros and/or $L(1,\chi)$ for real $\chi$

Source: https://mathoverflow.net/questions/211034
Credit: @tbarton16

The question asks for an explicit upper bound on a possible exceptional real
zero for a real Dirichlet character of any modulus, not just a prime modulus.
The example of Ford, Luca, and Moree gives
$\beta \le 1 - 25\pi/(4\sqrt q(\log q)^2)$ for large prime $q$.
An explicit lower bound on $|L(1,\chi)|$ is also acceptable, and the question
asks for either a proof or a reference. ([mathoverflow.net](https://mathoverflow.net/questions/211034/explicit-bounds-for-exceptional-zeros-and-or-l1-chi-for-real-chi))

We state the zero-bound answer of Bennett, Martin, O’Bryant, and Rechnitzer:
for every natural modulus $q \ge 3$ and every real nonprincipal character
$\chi$ modulo $q$, any positive real zero $\beta$ satisfies
$\beta \le 1 - 40/(\sqrt q(\log q)^2)$. There is no primality or primitivity
restriction. A character is real if its value on every residue class has
zero imaginary part. The zero is of the analytically continued function
$L(s,\chi)$ at $s=\beta$, with $\beta$ viewed as a complex number, not of
the value $L(1,\chi)$. The logarithm is natural. ([personal.math.ubc.ca](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf))
-/

namespace OMA.S_mo_211034

theorem main :
    ∀ (q : ℕ) (hq : 3 ≤ q),
      letI : NeZero q := ⟨by omega⟩
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        (∀ a : ZMod q, (χ a).im = 0) →
        ∀ (β : ℝ), 0 < β →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 →
          β ≤ 1 - 40 / (Real.sqrt (q : ℝ) * (Real.log (q : ℝ)) ^ 2) := by
  sorry

end OMA.S_mo_211034
