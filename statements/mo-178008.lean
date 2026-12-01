import Mathlib

/-!
# Contour plots of Riemann zeta-function

Source: https://mathoverflow.net/questions/178008
Credit: @tbarton16

The figures suggest that the contours Re ζ(s) = 0 do not touch one another
in the half-plane Re s > 1, and likewise for the contours Im ζ(s) = 0.
The source asks whether there is an argument for this observation, possibly
conditional on the Riemann hypothesis.

A touch means a meeting of distinct local branches of the same zero level set.
Equivalently, the observation says that at every complex point s with Re s > 1,
if either the real part or the imaginary part of ζ(s) is zero, then the complex
derivative ζ′(s) is nonzero.
-/

namespace OMA.S_mo_178008

theorem main :
    ∀ s : ℂ, 1 < s.re →
      (Complex.re (riemannZeta s) = 0 ∨ Complex.im (riemannZeta s) = 0) →
      deriv riemannZeta s ≠ 0 := by
  sorry

end OMA.S_mo_178008
