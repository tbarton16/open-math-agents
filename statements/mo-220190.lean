import Mathlib

/-!
# On the relationship between the factorizations of an operator T and its second adjoint T**

Source: https://mathoverflow.net/questions/220190
Credit: @tbarton16

Let `X` and `Y` be Banach spaces over the same scalar field, real or complex, and
let `T : X → Y` be a bounded linear operator. For a real exponent `1 ≤ p < ∞`,
write `ℓₚ` for the space of p-summable scalar sequences indexed by `ℕ`, starting
at zero. Biduals are taken using continuous duals with their operator norms.

Suppose the second adjoint `T** : X** → Y**` is exactly `R ∘ S`, with
`S : X** → ℓₚ` compact and `R : ℓₚ → Y**` bounded linear. Must there exist a
compact operator `B : X → ℓₚ` and a bounded linear operator `A : ℓₚ → Y` with
`T = A ∘ B`? Compactness means that the image of the unit ball has compact
closure in the norm topology. Neither `R` nor `A` is required to be compact.
The source notes that the implication holds when `Y` is a dual space, by the
norm-one complementation of its canonical copy in `Y**`.
-/

namespace OMA.S_mo_220190

noncomputable def secondAdjoint {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
  let Tdual : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X :=
    (ContinuousLinearMap.compL 𝕜 X Y 𝕜).flip T
  (ContinuousLinearMap.compL 𝕜 (StrongDual 𝕜 Y) (StrongDual 𝕜 X) 𝕜).flip Tdual

theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜] (X : Type*) (Y : Type*)
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
      (T : X →L[𝕜] Y) (p : ENNReal) [Fact (1 ≤ p)],
      p < ⊤ →
      (∃ (S : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] lp (fun _ : ℕ => 𝕜) p)
         (R : lp (fun _ : ℕ => 𝕜) p →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y)),
        IsCompactOperator (⇑S) ∧ secondAdjoint T = R.comp S) →
      ∃ (B : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p)
        (A : lp (fun _ : ℕ => 𝕜) p →L[𝕜] Y),
        IsCompactOperator (⇑B) ∧ T = A.comp B := by
  sorry

end OMA.S_mo_220190
