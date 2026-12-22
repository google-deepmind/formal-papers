module

public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Fluctuation-Form Two-Point Numerical Fluxes and Entropy Shuffles

Reusable infrastructure for Castro–Renac fluctuation-form two-point numerical fluxes,
differential local consistency, and conservative/dissipative entropy shuffles for non-conservative
hyperbolic balance laws (Castro et al. 2013, Renac 2019, Chan 2019):

1. **Fluctuation-form two-point numerical fluxes**: `IsConsistentFluctMatrix`,
   `IsConsistentFluctFlux`, `IsConsistentFluctuation`, `fluctuationFlux`, consistency
   (`isConsistentFluctuation_fluctuationFlux`), and exact reductions to conservative two-point
   flux differencing (`fluctuationFlux_cons_eq`) and Renac's non-conservative fluctuation form
   (`fluctuationFlux_renac_eq`).
2. **Local consistency and differential calculus**: zero-factor matrix-vector product rule,
   chain-rule derivative of `h(q(x), x)` (`hasFDerivAt_comp_of_isConsistentFluctFlux`), right-leg
   local consistency (`hasFDerivAt_two_smul_fluctuationFlux_right`,
   `two_smul_fderiv_fluctuationFlux_right`), antisymmetric fluctuation pairing identity
   (`hasFDerivAt_fluctuationFlux_pairing`, `fderiv_fluctuationFlux_pairing_eq`), and
   conservative derivative reduction (`fderiv_fluctuationFlux_cons_eq`).
3. **Conservative and dissipative entropy shuffles**: `IsConservativeShuffle` (with reduction to
   Tadmor's entropy-conservative condition `isConservativeShuffle_cons_iff`),
   `fluctInterfaceEntropyProd`, `IsDissipativeShuffle`, `IsNormalDissipativeShuffle`, and
   matrix-dissipation sufficiency (`isNormalDissipativeShuffle_of_matrixDiss`).
4. **Non-vacuity and sharpness witnesses**: concrete 2-component non-conservative balance law on
   `ℝ` with state-dependent matrix $A(q, x)$ and space-dependent flux $h(q, x)$, verifying
   consistency, conservative shuffle, Rusanov normal dissipative shuffle, and negative
   counterexamples (`ncModel_witnesses`, `ncModel_sharpness_counterexamples`).

## Main declarations

- `NumericalAnalysis.SummationByParts`: `IsConsistentFluctMatrix`, `IsConsistentFluctFlux`,
  `IsConsistentFluctuation`, `fluctuationFlux`, `fluctuationFlux_cons_eq`,
  `fluctuationFlux_renac_eq`, `hasFDerivAt_comp_of_isConsistentFluctFlux`,
  `hasFDerivAt_two_smul_fluctuationFlux_right`, `two_smul_fderiv_fluctuationFlux_right`,
  `fderiv_fluctuationFlux_pairing_eq`, `fderiv_fluctuationFlux_cons_eq`, `IsConservativeShuffle`,
  `isConservativeShuffle_cons_iff`, `fluctInterfaceEntropyProd`, `IsDissipativeShuffle`,
  `IsNormalDissipativeShuffle`, `isNormalDissipativeShuffle_of_matrixDiss`, `ncModelA`, `ncModelH`,
  `ncModelEntropy`, `ncModelBeta`, `ncModelZeta`, `ncModelFluctA`, `ncModelFluctH`,
  `ncModelFluctD`, `ncModelRusanovD`, `ncModel_witnesses`, `ncModel_sharpness_counterexamples`.

## References

* Maciej Waruszewski, Jeremy E. Kozdon, Lucas C. Wilcox, Thomas H. Gibson, Francis X. Giraldo,
  *Entropy Stable Discontinuous Galerkin Methods for Balance Laws in Non-Conservative Form:
  Applications to the Euler Equations with Gravity*, arXiv:2110.15920 (2021) (source licensed
  under CC0 1.0).
-/

@[expose] public section

open scoped Matrix Topology

namespace NumericalAnalysis.SummationByParts

/-! ### 1. Fluctuation-Form Two-Point Numerical Fluxes and Special Cases -/

section FluctuationFluxDefs

variable {nc nd : ℕ} {X : Type*}

/-- Matrix consistency for a two-point fluctuation coefficient $\mathcal{A}$:
$2 \mathcal{A}(q, x, q, x) = A(q, x)$ on the admissible set $\Omega$. -/
def IsConsistentFluctMatrix (Ω : Set ((Fin nc → ℝ) × X))
    (A : (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ) : Prop :=
  ∀ q x, (q, x) ∈ Ω → (2 : ℝ) • 𝒜 q x q x = A q x

theorem isConsistentFluctMatrix_def (Ω : Set ((Fin nc → ℝ) × X))
    (A : (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ) :
    IsConsistentFluctMatrix Ω A 𝒜 =
      (∀ q x, (q, x) ∈ Ω → (2 : ℝ) • 𝒜 q x q x = A q x) := rfl

@[simp, grind =] theorem isConsistentFluctMatrix_iff (Ω : Set ((Fin nc → ℝ) × X))
    (A : (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ) :
    IsConsistentFluctMatrix Ω A 𝒜 ↔
      ∀ q x, (q, x) ∈ Ω → (2 : ℝ) • 𝒜 q x q x = A q x := Iff.rfl

theorem IsConsistentFluctMatrix.apply {Ω : Set ((Fin nc → ℝ) × X)}
    {A : (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ}
    {𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ}
    (hA : IsConsistentFluctMatrix Ω A 𝒜) {q : Fin nc → ℝ} {x : X} (hqx : (q, x) ∈ Ω) :
    (2 : ℝ) • 𝒜 q x q x = A q x := hA q x hqx

/-- Shrinking the admissible domain preserves matrix consistency. -/
theorem IsConsistentFluctMatrix.mono {Ω Ω' : Set ((Fin nc → ℝ) × X)}
    {A : (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ}
    {𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ}
    (hA : IsConsistentFluctMatrix Ω A 𝒜) (hsub : Ω' ⊆ Ω) :
    IsConsistentFluctMatrix Ω' A 𝒜 := fun q x hqx ↦ hA q x (hsub hqx)

/-- Vector consistency for a two-point fluctuation flux $\mathcal{H}$:
$\mathcal{H}(q, x, q, x) = h(q, x)$ on the admissible set $\Omega$. -/
def IsConsistentFluctFlux (Ω : Set ((Fin nc → ℝ) × X))
    (h : (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ)) : Prop :=
  ∀ q x, (q, x) ∈ Ω → ℋ q x q x = h q x

theorem isConsistentFluctFlux_def (Ω : Set ((Fin nc → ℝ) × X))
    (h : (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ)) :
    IsConsistentFluctFlux Ω h ℋ = (∀ q x, (q, x) ∈ Ω → ℋ q x q x = h q x) := rfl

@[simp, grind =] theorem isConsistentFluctFlux_iff (Ω : Set ((Fin nc → ℝ) × X))
    (h : (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ)) :
    IsConsistentFluctFlux Ω h ℋ ↔ ∀ q x, (q, x) ∈ Ω → ℋ q x q x = h q x := Iff.rfl

theorem IsConsistentFluctFlux.apply {Ω : Set ((Fin nc → ℝ) × X)}
    {h : (Fin nc → ℝ) → X → (Fin nd → ℝ)}
    {ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ)}
    (hH : IsConsistentFluctFlux Ω h ℋ) {q : Fin nc → ℝ} {x : X} (hqx : (q, x) ∈ Ω) :
    ℋ q x q x = h q x := hH q x hqx

/-- Shrinking the admissible domain preserves vector flux consistency. -/
theorem IsConsistentFluctFlux.mono {Ω Ω' : Set ((Fin nc → ℝ) × X)}
    {h : (Fin nc → ℝ) → X → (Fin nd → ℝ)}
    {ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ)}
    (hH : IsConsistentFluctFlux Ω h ℋ) (hsub : Ω' ⊆ Ω) :
    IsConsistentFluctFlux Ω' h ℋ := fun q x hqx ↦ hH q x (hsub hqx)

/-- Consistency of a general fluctuation-form numerical flux $\mathcal{D}$:
$\mathcal{D}(q, x, q, x) = 0$ on the admissible set $\Omega$. -/
def IsConsistentFluctuation (Ω : Set ((Fin nc → ℝ) × X))
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) : Prop :=
  ∀ q x, (q, x) ∈ Ω → 𝒟 q x q x = 0

theorem isConsistentFluctuation_def (Ω : Set ((Fin nc → ℝ) × X))
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) :
    IsConsistentFluctuation Ω 𝒟 = (∀ q x, (q, x) ∈ Ω → 𝒟 q x q x = 0) := rfl

@[simp, grind =] theorem isConsistentFluctuation_iff (Ω : Set ((Fin nc → ℝ) × X))
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) :
    IsConsistentFluctuation Ω 𝒟 ↔ ∀ q x, (q, x) ∈ Ω → 𝒟 q x q x = 0 := Iff.rfl

theorem IsConsistentFluctuation.apply {Ω : Set ((Fin nc → ℝ) × X)}
    {𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hD : IsConsistentFluctuation Ω 𝒟) {q : Fin nc → ℝ} {x : X} (hqx : (q, x) ∈ Ω) :
    𝒟 q x q x = 0 := hD q x hqx

/-- Shrinking the admissible domain preserves fluctuation consistency. -/
theorem IsConsistentFluctuation.mono {Ω Ω' : Set ((Fin nc → ℝ) × X)}
    {𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hD : IsConsistentFluctuation Ω 𝒟) (hsub : Ω' ⊆ Ω) :
    IsConsistentFluctuation Ω' 𝒟 := fun q x hqx ↦ hD q x (hsub hqx)

/-- Castro–Renac numerical flux in fluctuation form:
$\mathcal{D}(p, y, q, x) = \mathcal{A}(p, y, q, x)\mathcal{H}(p, y, q, x) +
\mathcal{A}(q, x, p, y)\mathcal{H}(q, x, p, y) -
(\mathcal{A}(p, y, q, x) + \mathcal{A}(q, x, p, y)) h(p, y)$. -/
def fluctuationFlux (h : (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    (ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) : Fin nc → ℝ :=
  𝒜 p y q x *ᵥ ℋ p y q x + 𝒜 q x p y *ᵥ ℋ q x p y - (𝒜 p y q x + 𝒜 q x p y) *ᵥ h p y

theorem fluctuationFlux_def (h : (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    (ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ)) :
    fluctuationFlux h 𝒜 ℋ = fun p y q x ↦
      𝒜 p y q x *ᵥ ℋ p y q x + 𝒜 q x p y *ᵥ ℋ q x p y - (𝒜 p y q x + 𝒜 q x p y) *ᵥ h p y := rfl

@[simp, grind =] theorem fluctuationFlux_apply (h : (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    (ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctuationFlux h 𝒜 ℋ p y q x =
      𝒜 p y q x *ᵥ ℋ p y q x + 𝒜 q x p y *ᵥ ℋ q x p y - (𝒜 p y q x + 𝒜 q x p y) *ᵥ h p y := rfl

/-- Factored difference form:
$\mathcal{D}(p, y, q, x) = \mathcal{A}(p, y, q, x)(\mathcal{H}(p, y, q, x) - h(p, y)) +
\mathcal{A}(q, x, p, y)(\mathcal{H}(q, x, p, y) - h(p, y))$. -/
theorem fluctuationFlux_eq_mulVec_sub (h : (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    (ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctuationFlux h 𝒜 ℋ p y q x =
      𝒜 p y q x *ᵥ (ℋ p y q x - h p y) + 𝒜 q x p y *ᵥ (ℋ q x p y - h p y) := by
  rw [fluctuationFlux_apply, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.add_mulVec]; abel

/-- On equal inputs $(q, x, q, x)$, `fluctuationFlux` vanishes whenever
$\mathcal{H}(q, x, q, x) = h(q, x)$. -/
theorem fluctuationFlux_self (h : (Fin nc → ℝ) → X → (Fin nd → ℝ))
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    (ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ))
    {q : Fin nc → ℝ} {x : X} (hH : ℋ q x q x = h q x) :
    fluctuationFlux h 𝒜 ℋ q x q x = 0 := by
  rw [fluctuationFlux_eq_mulVec_sub, hH, sub_self, Matrix.mulVec_zero, add_zero]

/-- Consistent flux components `IsConsistentFluctFlux Ω h ℋ` yield a consistent fluctuation
flux `IsConsistentFluctuation Ω (fluctuationFlux h 𝒜 ℋ)`. -/
theorem isConsistentFluctuation_fluctuationFlux {Ω : Set ((Fin nc → ℝ) × X)}
    {h : (Fin nc → ℝ) → X → (Fin nd → ℝ)}
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ)
    {ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ)}
    (hH : IsConsistentFluctFlux Ω h ℋ) :
    IsConsistentFluctuation Ω (fluctuationFlux h 𝒜 ℋ) :=
  fun _ _ hqx ↦ fluctuationFlux_self h 𝒜 ℋ (hH.apply hqx)

/-- The half-identity two-point fluctuation matrix `(2⁻¹ : ℝ) • 1` is consistent with `1`. -/
theorem isConsistentFluctMatrix_halfOne (nc : ℕ) (X : Type*) :
    IsConsistentFluctMatrix (Set.univ : Set ((Fin nc → ℝ) × X))
      (fun _ _ ↦ (1 : Matrix (Fin nc) (Fin nc) ℝ))
      (fun _ _ _ _ ↦ (2⁻¹ : ℝ) • (1 : Matrix (Fin nc) (Fin nc) ℝ)) := by
  intro q x _; rw [smul_smul]; norm_num

/-- Conservation-law reduction: when $A = I$ and $\mathcal{A} = \frac{1}{2} I$ with a symmetric
flux $\mathcal{F}$, `fluctuationFlux` reduces to $\mathcal{F}(p, y, q, x) - f(p, y)$. -/
theorem fluctuationFlux_cons_eq (f : (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (ℱ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    {p : Fin nc → ℝ} {y : X} {q : Fin nc → ℝ} {x : X}
    (hsym : ℱ q x p y = ℱ p y q x) :
    fluctuationFlux f (fun _ _ _ _ ↦ (2⁻¹ : ℝ) • (1 : Matrix (Fin nc) (Fin nc) ℝ)) ℱ
        p y q x = ℱ p y q x - f p y := by
  rw [fluctuationFlux_apply, hsym, Matrix.smul_mulVec, Matrix.one_mulVec, ← two_smul ℝ, smul_smul]
  have htwo : (2 : ℝ) * 2⁻¹ = 1 := by norm_num
  have hhalf : (2⁻¹ : ℝ) • (1 : Matrix (Fin nc) (Fin nc) ℝ) +
      (2⁻¹ : ℝ) • (1 : Matrix (Fin nc) (Fin nc) ℝ) = 1 := by
    rw [← two_smul ℝ, smul_smul, htwo, one_smul]
  rw [htwo, one_smul, hhalf, Matrix.one_mulVec]

/-- Renac reduction: when $h(q, x) = q$ and $\mathcal{H}(p, y, q, x) = q$, `fluctuationFlux`
reduces to $\mathcal{A}(p, y, q, x)(q - p)$. -/
theorem fluctuationFlux_renac_eq
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nc) ℝ)
    (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctuationFlux (fun r _ ↦ r) 𝒜 (fun _ _ s _ ↦ s) p y q x = 𝒜 p y q x *ᵥ (q - p) := by
  rw [fluctuationFlux_eq_mulVec_sub, sub_self, Matrix.mulVec_zero, add_zero]

/-- Averaged Renac reduction: when $h(q, x) = q$ and
$\mathcal{H}(p, y, q, x) = \frac{1}{2}(p + q)$, `fluctuationFlux` reduces to
$\frac{1}{2}(\mathcal{A}(p, y, q, x) + \mathcal{A}(q, x, p, y))(q - p)$, and to
$\mathcal{A}_R(p, y, q, x)(q - p)$ when
$\mathcal{A}(q, x, p, y) = \mathcal{A}(p, y, q, x) = \mathcal{A}_R(p, y, q, x)$. -/
theorem fluctuationFlux_renac_avg_eq
    (𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nc) ℝ)
    (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctuationFlux (fun r _ ↦ r) 𝒜 (fun r _ s _ ↦ (2⁻¹ : ℝ) • (r + s)) p y q x =
      (2⁻¹ : ℝ) • ((𝒜 p y q x + 𝒜 q x p y) *ᵥ (q - p)) := by
  rw [fluctuationFlux_eq_mulVec_sub]
  have h1 : (2⁻¹ : ℝ) • (p + q) - p = (2⁻¹ : ℝ) • (q - p) := by
    ext i; simp [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : (2⁻¹ : ℝ) • (q + p) - p = (2⁻¹ : ℝ) • (q - p) := by
    ext i; simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, Matrix.add_mulVec]

theorem fluctuationFlux_renac_eq_of_symm
    (𝒜R : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nc) ℝ)
    {p : Fin nc → ℝ} {y : X} {q : Fin nc → ℝ} {x : X} (hsym : 𝒜R q x p y = 𝒜R p y q x) :
    fluctuationFlux (fun r _ ↦ r) 𝒜R (fun r _ s _ ↦ (2⁻¹ : ℝ) • (r + s)) p y q x =
      𝒜R p y q x *ᵥ (q - p) := by
  rw [fluctuationFlux_renac_avg_eq, hsym, Matrix.add_mulVec, ← two_smul ℝ, smul_smul]
  norm_num

end FluctuationFluxDefs

/-! ### 2. Local Consistency and Differential Calculus of Fluctuation Fluxes -/

section LocalConsistency

variable {nc nd : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma hasFDerivAt_smul_zero {f g : X → ℝ} {x₀ : X} {Lg : X →L[ℝ] ℝ}
    (hf : ContinuousAt f x₀) (hg0 : g x₀ = 0) (hg : HasFDerivAt g Lg x₀) :
    HasFDerivAt (fun x ↦ f x * g x) (f x₀ • Lg) x₀ := by
  rw [hasFDerivAt_iff_isLittleO]
  have hf_sub : (fun x ↦ f x - f x₀) =o[𝓝 x₀] fun _ : X ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]; simpa [sub_self] using (hf.tendsto.sub_const (f x₀))
  have hprod : (fun x ↦ (f x - f x₀) * (g x - g x₀)) =o[𝓝 x₀] fun x ↦ x - x₀ := by
    simpa using (hf_sub.mul_isBigO hg.differentiableAt.isBigO_sub.norm_right).norm_right
  have hlin : (fun x ↦ f x₀ * (g x - g x₀ - Lg (x - x₀))) =o[𝓝 x₀] fun x ↦ x - x₀ :=
    (hasFDerivAt_iff_isLittleO.mp hg).const_mul_left (f x₀)
  have heq : (fun x ↦ f x * g x - f x₀ * g x₀ - (f x₀ • Lg) (x - x₀)) =
      fun x ↦ (f x - f x₀) * (g x - g x₀) + f x₀ * (g x - g x₀ - Lg (x - x₀)) := by
    ext x; simp only [hg0, mul_zero, sub_zero, smul_apply, smul_eq_mul]; ring
  rw [heq]; exact hprod.add hlin

private lemma hasFDerivAt_mulVec_zero {M : X → Matrix (Fin nc) (Fin nd) ℝ}
    {v : X → Fin nd → ℝ} {x₀ : X} {Lv : X →L[ℝ] (Fin nd → ℝ)}
    (hM : ∀ i j, ContinuousAt (fun x ↦ M x i j) x₀) (hv0 : v x₀ = 0) (hv : HasFDerivAt v Lv x₀) :
    HasFDerivAt (fun x ↦ M x *ᵥ v x)
      ((LinearMap.toContinuousLinearMap (M x₀).mulVecLin).comp Lv) x₀ := by
  have hv_pi : ∀ j : Fin nd, HasFDerivAt (fun x ↦ v x j)
      ((ContinuousLinearMap.proj (R := ℝ) j).comp Lv) x₀ := fun j ↦ by
    convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).hasFDerivAt.comp x₀ hv
    rfl
  let Lpi : X →L[ℝ] (Fin nc → ℝ) := ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin nd, M x₀ i j • ((ContinuousLinearMap.proj (R := ℝ) j).comp Lv)
  have hpi : HasFDerivAt (fun x ↦ M x *ᵥ v x) Lpi x₀ := by
    rw [hasFDerivAt_pi]; intro i
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      hasFDerivAt_smul_zero (hM i j) (congr_fun hv0 j) (hv_pi j)
    have heq_f : (fun x ↦ ∑ j : Fin nd, M x i j * v x j) = fun x ↦ (M x *ᵥ v x) i := by
      ext x; simp [Matrix.mulVec, dotProduct]
    rwa [heq_f] at hsum
  have hL : Lpi = (LinearMap.toContinuousLinearMap (M x₀).mulVecLin).comp Lv := by
    ext w i; simp [Lpi, Matrix.mulVec, dotProduct]
  rwa [hL] at hpi

private lemma hasFDerivAt_dotProduct_zero {p v : X → Fin nc → ℝ} {x₀ : X}
    {Lv : X →L[ℝ] (Fin nc → ℝ)} (hp : ContinuousAt p x₀) (hv0 : v x₀ = 0)
    (hv : HasFDerivAt v Lv x₀) :
    HasFDerivAt (fun x ↦ p x ⬝ᵥ v x)
      (∑ i : Fin nc, p x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp Lv)) x₀ := by
  have hv_pi : ∀ i : Fin nc, HasFDerivAt (fun x ↦ v x i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp Lv) x₀ := fun i ↦ by
    convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp x₀ hv
    rfl
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasFDerivAt_smul_zero ((continuous_apply i).continuousAt.comp hp) (congr_fun hv0 i) (hv_pi i)
  exact hsum

private lemma hasFDerivAt_legs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : X → X → F} {x₀ : X} {LG : (X × X) →L[ℝ] F}
    (hLG : HasFDerivAt (fun p : X × X ↦ G p.1 p.2) LG (x₀, x₀)) :
    HasFDerivAt (fun x ↦ G x x₀) (LG.comp (.inl ℝ X X)) x₀ ∧
    HasFDerivAt (fun x ↦ G x₀ x) (LG.comp (.inr ℝ X X)) x₀ ∧
    HasFDerivAt (fun x ↦ G x x) (LG.comp (.inl ℝ X X) + LG.comp (.inr ℝ X X)) x₀ := by
  have hL : HasFDerivAt (fun x : X ↦ (x, x₀)) (.inl ℝ X X) x₀ := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) x₀ x₀)
    have heq : (ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] X) = .inl ℝ X X := by ext v <;> rfl
    rwa [heq] at h
  have hR : HasFDerivAt (fun x : X ↦ (x₀, x)) (.inr ℝ X X) x₀ := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) x₀ x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀)
    have heq : (0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X) = .inr ℝ X X := by ext v <;> rfl
    rwa [heq] at h
  have hp : HasFDerivAt (fun x : X ↦ (x, x))
      ((ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)) x₀ :=
    (hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀)
  have hD : HasFDerivAt (fun x ↦ G x x) (LG.comp (.inl ℝ X X) + LG.comp (.inr ℝ X X)) x₀ := by
    have hcomp := HasFDerivAt.comp (g := fun p : X × X ↦ G p.1 p.2)
      (f := fun x : X ↦ (x, x)) x₀ hLG hp
    have heq : LG.comp ((ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)) =
        LG.comp (.inl ℝ X X) + LG.comp (.inr ℝ X X) := by
      ext v
      have hs : (v, v) = (v, (0 : X)) + ((0 : X), v) := by simp
      change LG (v, v) = LG (v, 0) + LG (0, v); rw [← map_add, ← hs]
    rwa [heq] at hcomp
  exact ⟨HasFDerivAt.comp (g := fun p : X × X ↦ G p.1 p.2) (f := fun x : X ↦ (x, x₀)) x₀ hLG hL,
    HasFDerivAt.comp (g := fun p : X × X ↦ G p.1 p.2) (f := fun x : X ↦ (x₀, x)) x₀ hLG hR, hD⟩

section FixedFluct

variable {Ω : Set ((Fin nc → ℝ) × X)}
  {A : (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ}
  {h : (Fin nc → ℝ) → X → (Fin nd → ℝ)}
  {𝒜 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nd) ℝ}
  {ℋ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nd → ℝ)}
  {q : X → Fin nc → ℝ} {x₀ : X} {LH : (X × X) →L[ℝ] (Fin nd → ℝ)}

/-- Chain-rule derivative of $x \mapsto h(q(x), x)$ induced by consistency
$\mathcal{H}(q, x, q, x) = h(q, x)$ on a neighborhood of $x_0$. -/
theorem hasFDerivAt_comp_of_isConsistentFluctFlux
    (hx₀ : ∀ᶠ x in 𝓝 x₀, (q x, x) ∈ Ω) (hH : IsConsistentFluctFlux Ω h ℋ)
    (hLH : HasFDerivAt (fun p : X × X ↦ ℋ (q p.1) p.1 (q p.2) p.2) LH (x₀, x₀)) :
    HasFDerivAt (fun x ↦ h (q x) x) (LH.comp (.inl ℝ X X) + LH.comp (.inr ℝ X X)) x₀ := by
  have hdiag := (hasFDerivAt_legs (G := fun y x ↦ ℋ (q y) y (q x) x) hLH).2.2
  exact hdiag.congr_of_eventuallyEq (hx₀.mono fun x hx ↦ (hH.apply hx).symm)

private lemma two_smul_mulVec_comp_eq {q₀ : Fin nc → ℝ} (hx : (q₀, x₀) ∈ Ω)
    (hA : IsConsistentFluctMatrix Ω A 𝒜) (L₁ L₂ : X →L[ℝ] (Fin nd → ℝ)) :
    (2 : ℝ) •
      ((LinearMap.toContinuousLinearMap (𝒜 q₀ x₀ q₀ x₀).mulVecLin).comp L₁ +
        (LinearMap.toContinuousLinearMap (𝒜 q₀ x₀ q₀ x₀).mulVecLin).comp L₂) =
      (LinearMap.toContinuousLinearMap (A q₀ x₀).mulVecLin).comp (L₁ + L₂) := by
  ext v i
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  rw [← hA.apply hx, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add]
  simp only [Pi.add_apply]

/-- Local consistency of `fluctuationFlux` in its right argument:
$2 D_x \mathcal{D}(q(x_0), x_0, q(x), x)|_{x = x_0} = A(q(x_0), x_0) D_x(h(q(x), x))|_{x = x_0}$. -/
theorem hasFDerivAt_two_smul_fluctuationFlux_right
    (hx₀ : ∀ᶠ x in 𝓝 x₀, (q x, x) ∈ Ω)
    (hA : IsConsistentFluctMatrix Ω A 𝒜) (hH : IsConsistentFluctFlux Ω h ℋ)
    (hc1 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x₀) x₀ (q x) x i j) x₀)
    (hc2 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x) x (q x₀) x₀ i j) x₀)
    (hLH : HasFDerivAt (fun p : X × X ↦ ℋ (q p.1) p.1 (q p.2) p.2) LH (x₀, x₀)) :
    HasFDerivAt (fun x ↦ (2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x)
      ((LinearMap.toContinuousLinearMap (A (q x₀) x₀).mulVecLin).comp
        (LH.comp (.inl ℝ X X) + LH.comp (.inr ℝ X X))) x₀ := by
  have hmem0 := hx₀.self_of_nhds
  obtain ⟨hL, hR, _⟩ := hasFDerivAt_legs (G := fun y x ↦ ℋ (q y) y (q x) x) hLH
  have hz0 : ℋ (q x₀) x₀ (q x₀) x₀ - h (q x₀) x₀ = 0 := by rw [hH.apply hmem0, sub_self]
  have hsum := ((hasFDerivAt_mulVec_zero hc1 hz0 (hR.sub_const _)).add
    (hasFDerivAt_mulVec_zero hc2 hz0 (hL.sub_const _))).const_smul (2 : ℝ)
  change HasFDerivAt (fun x ↦ (2 : ℝ) •
      (𝒜 (q x₀) x₀ (q x) x *ᵥ (ℋ (q x₀) x₀ (q x) x - h (q x₀) x₀) +
        𝒜 (q x) x (q x₀) x₀ *ᵥ (ℋ (q x) x (q x₀) x₀ - h (q x₀) x₀))) _ x₀ at hsum
  have hfun : (fun x ↦ (2 : ℝ) •
      (𝒜 (q x₀) x₀ (q x) x *ᵥ (ℋ (q x₀) x₀ (q x) x - h (q x₀) x₀) +
        𝒜 (q x) x (q x₀) x₀ *ᵥ (ℋ (q x) x (q x₀) x₀ - h (q x₀) x₀))) =
      fun x ↦ (2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x := by
    ext x i; rw [← fluctuationFlux_eq_mulVec_sub]
  have heq : LH.comp (.inr ℝ X X) + LH.comp (.inl ℝ X X) =
      LH.comp (.inl ℝ X X) + LH.comp (.inr ℝ X X) := add_comm _ _
  rwa [hfun, two_smul_mulVec_comp_eq hmem0 hA, heq] at hsum

/-- `fderiv` form of right-leg local consistency for `fluctuationFlux`:
$2 \, D_x\mathcal{D}(q(x_0), x_0, q(x), x)|_{x = x_0}(v) =
A(q(x_0), x_0)\, D_x(h(q(x), x))|_{x = x_0}(v)$. -/
theorem two_smul_fderiv_fluctuationFlux_right
    (hx₀ : ∀ᶠ x in 𝓝 x₀, (q x, x) ∈ Ω)
    (hA : IsConsistentFluctMatrix Ω A 𝒜) (hH : IsConsistentFluctFlux Ω h ℋ)
    (hc1 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x₀) x₀ (q x) x i j) x₀)
    (hc2 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x) x (q x₀) x₀ i j) x₀)
    (hLH : HasFDerivAt (fun p : X × X ↦ ℋ (q p.1) p.1 (q p.2) p.2) LH (x₀, x₀)) (v : X) :
    (2 : ℝ) • fderiv ℝ (fun x ↦ fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x) x₀ v =
      A (q x₀) x₀ *ᵥ fderiv ℝ (fun x ↦ h (q x) x) x₀ v := by
  have hd_fluc := hasFDerivAt_two_smul_fluctuationFlux_right hx₀ hA hH hc1 hc2 hLH
  have hd_h := hasFDerivAt_comp_of_isConsistentFluctFlux hx₀ hH hLH
  have hdiff : DifferentiableAt ℝ (fun x ↦ fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x) x₀ := by
    have h2 := hd_fluc.differentiableAt.const_smul (2⁻¹ : ℝ)
    change DifferentiableAt ℝ
      (fun x ↦ (2⁻¹ : ℝ) • ((2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x)) x₀ at h2
    have heq : (fun x ↦ (2⁻¹ : ℝ) • ((2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x)) =
        fun x ↦ fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x := by
      ext x i; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    rwa [heq] at h2
  have hev := congr_arg (fun L : X →L[ℝ] (Fin nc → ℝ) ↦ L v)
    ((fderiv_const_smul hdiff (2 : ℝ)) ▸ hd_fluc.fderiv)
  simpa [hd_h.fderiv, ← Matrix.mulVec_add] using hev

private lemma hasFDerivAt_two_smul_fluctuationFlux_left
    (hx₀ : ∀ᶠ x in 𝓝 x₀, (q x, x) ∈ Ω)
    (hA : IsConsistentFluctMatrix Ω A 𝒜) (hH : IsConsistentFluctFlux Ω h ℋ)
    (hc1 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x₀) x₀ (q x) x i j) x₀)
    (hc2 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x) x (q x₀) x₀ i j) x₀)
    (hLH : HasFDerivAt (fun p : X × X ↦ ℋ (q p.1) p.1 (q p.2) p.2) LH (x₀, x₀)) :
    HasFDerivAt (fun x ↦ (2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀)
      (-((LinearMap.toContinuousLinearMap (A (q x₀) x₀).mulVecLin).comp
        (LH.comp (.inl ℝ X X) + LH.comp (.inr ℝ X X)))) x₀ := by
  have hmem0 := hx₀.self_of_nhds
  obtain ⟨hL, hR, _⟩ := hasFDerivAt_legs (G := fun y x ↦ ℋ (q y) y (q x) x) hLH
  have hd_h := hasFDerivAt_comp_of_isConsistentFluctFlux hx₀ hH hLH
  have hv1 : HasFDerivAt (fun x ↦ ℋ (q x) x (q x₀) x₀ - h (q x) x)
      (-(LH.comp (.inr ℝ X X))) x₀ := by
    convert hL.sub hd_h using 1; abel
  have hv2 : HasFDerivAt (fun x ↦ ℋ (q x₀) x₀ (q x) x - h (q x) x)
      (-(LH.comp (.inl ℝ X X))) x₀ := by
    convert hR.sub hd_h using 1; abel
  have hz0 : ℋ (q x₀) x₀ (q x₀) x₀ - h (q x₀) x₀ = 0 := by rw [hH.apply hmem0, sub_self]
  have hsum := ((hasFDerivAt_mulVec_zero hc2 hz0 hv1).add
    (hasFDerivAt_mulVec_zero hc1 hz0 hv2)).const_smul (2 : ℝ)
  change HasFDerivAt (fun x ↦ (2 : ℝ) •
      (𝒜 (q x) x (q x₀) x₀ *ᵥ (ℋ (q x) x (q x₀) x₀ - h (q x) x) +
        𝒜 (q x₀) x₀ (q x) x *ᵥ (ℋ (q x₀) x₀ (q x) x - h (q x) x))) _ x₀ at hsum
  have hfun : (fun x ↦ (2 : ℝ) •
      (𝒜 (q x) x (q x₀) x₀ *ᵥ (ℋ (q x) x (q x₀) x₀ - h (q x) x) +
        𝒜 (q x₀) x₀ (q x) x *ᵥ (ℋ (q x₀) x₀ (q x) x - h (q x) x))) =
      fun x ↦ (2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀ := by
    ext x i; rw [← fluctuationFlux_eq_mulVec_sub]
  have hneg : -(LH.comp (.inr ℝ X X)) + -(LH.comp (.inl ℝ X X)) =
      -(LH.comp (.inl ℝ X X) + LH.comp (.inr ℝ X X)) := by abel
  rw [hfun, two_smul_mulVec_comp_eq hmem0 hA, hneg, ContinuousLinearMap.comp_neg] at hsum
  exact hsum

/-- Antisymmetric fluctuation pairing Fréchet derivative identity:
$D_x \bigl(p(x_0)^T \mathcal{D}(q(x_0), x_0, q(x), x) -
p(x)^T \mathcal{D}(q(x), x, q(x_0), x_0)\bigr)\big|_{x = x_0} =
p(x_0)^T A(q(x_0), x_0) D_x(h(q(x), x))|_{x = x_0}$. -/
theorem hasFDerivAt_fluctuationFlux_pairing
    (hx₀ : ∀ᶠ x in 𝓝 x₀, (q x, x) ∈ Ω)
    (hA : IsConsistentFluctMatrix Ω A 𝒜) (hH : IsConsistentFluctFlux Ω h ℋ)
    (hc1 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x₀) x₀ (q x) x i j) x₀)
    (hc2 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x) x (q x₀) x₀ i j) x₀)
    (hLH : HasFDerivAt (fun r : X × X ↦ ℋ (q r.1) r.1 (q r.2) r.2) LH (x₀, x₀))
    {p : X → Fin nc → ℝ} (hp : ContinuousAt p x₀) :
    HasFDerivAt
      (fun x ↦ p x₀ ⬝ᵥ fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x -
        p x ⬝ᵥ fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀)
      (∑ i : Fin nc, p x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp
        ((LinearMap.toContinuousLinearMap (A (q x₀) x₀).mulVecLin).comp
          (LH.comp (.inl ℝ X X) + LH.comp (.inr ℝ X X))))) x₀ := by
  let L0 : X →L[ℝ] (Fin nc → ℝ) :=
    (LinearMap.toContinuousLinearMap (A (q x₀) x₀).mulVecLin).comp
      (LH.comp (.inl ℝ X X) + LH.comp (.inr ℝ X X))
  have hdR : HasFDerivAt (fun x ↦ fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x)
      ((2⁻¹ : ℝ) • L0) x₀ := by
    have h1 :=
      (hasFDerivAt_two_smul_fluctuationFlux_right hx₀ hA hH hc1 hc2 hLH).const_smul (2⁻¹ : ℝ)
    change HasFDerivAt
      (fun x ↦ (2⁻¹ : ℝ) • ((2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x)) _ x₀ at h1
    have heq : (fun x ↦ (2⁻¹ : ℝ) • ((2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x)) =
        fun x ↦ fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x := by
      ext x i; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    rwa [heq] at h1
  have hdL : HasFDerivAt (fun x ↦ fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀)
      ((2⁻¹ : ℝ) • (-L0)) x₀ := by
    have h1 :=
      (hasFDerivAt_two_smul_fluctuationFlux_left hx₀ hA hH hc1 hc2 hLH).const_smul (2⁻¹ : ℝ)
    change HasFDerivAt
      (fun x ↦ (2⁻¹ : ℝ) • ((2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀)) _ x₀ at h1
    have heq : (fun x ↦ (2⁻¹ : ℝ) • ((2 : ℝ) • fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀)) =
        fun x ↦ fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀ := by
      ext x i; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    rwa [heq] at h1
  have hzero : fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x₀) x₀ = 0 :=
    fluctuationFlux_self h 𝒜 ℋ (hH.apply hx₀.self_of_nhds)
  have hdR_dot : HasFDerivAt (fun x ↦ p x₀ ⬝ᵥ fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x)
      (∑ i : Fin nc, p x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp ((2⁻¹ : ℝ) • L0)))
      x₀ := by
    have hpi : ∀ i : Fin nc, HasFDerivAt
        (fun x ↦ p x₀ i * fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x i)
        (p x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp ((2⁻¹ : ℝ) • L0))) x₀ :=
      fun i ↦ by simpa using
        ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x₀ hdR).const_mul (p x₀ i)
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hpi i
  have hsub := hdR_dot.sub (hasFDerivAt_dotProduct_zero
    (v := fun x ↦ fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀) hp hzero hdL)
  have hL : (∑ i : Fin nc, p x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp ((2⁻¹ : ℝ) • L0))) -
      ∑ i : Fin nc, p x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp ((2⁻¹ : ℝ) • (-L0))) =
      ∑ i : Fin nc, p x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp L0) := by
    ext v
    simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply, neg_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [hL] at hsub

/-- `fderiv` form of the antisymmetric fluctuation pairing identity:
$D_x\bigl(p(x_0)^T \mathcal{D}(q(x_0), x_0, q(x), x) -
p(x)^T \mathcal{D}(q(x), x, q(x_0), x_0)\bigr)\big|_{x = x_0}(v) =
p(x_0)^T (A(q(x_0), x_0) D_x(h(q(x), x))|_{x = x_0}(v))$. -/
theorem fderiv_fluctuationFlux_pairing_eq
    (hx₀ : ∀ᶠ x in 𝓝 x₀, (q x, x) ∈ Ω)
    (hA : IsConsistentFluctMatrix Ω A 𝒜) (hH : IsConsistentFluctFlux Ω h ℋ)
    (hc1 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x₀) x₀ (q x) x i j) x₀)
    (hc2 : ∀ i j, ContinuousAt (fun x ↦ 𝒜 (q x) x (q x₀) x₀ i j) x₀)
    (hLH : HasFDerivAt (fun r : X × X ↦ ℋ (q r.1) r.1 (q r.2) r.2) LH (x₀, x₀))
    {p : X → Fin nc → ℝ} (hp : ContinuousAt p x₀) (v : X) :
    fderiv ℝ
        (fun x ↦ p x₀ ⬝ᵥ fluctuationFlux h 𝒜 ℋ (q x₀) x₀ (q x) x -
          p x ⬝ᵥ fluctuationFlux h 𝒜 ℋ (q x) x (q x₀) x₀) x₀ v =
      p x₀ ⬝ᵥ (A (q x₀) x₀ *ᵥ fderiv ℝ (fun x ↦ h (q x) x) x₀ v) := by
  have hd_pair := hasFDerivAt_fluctuationFlux_pairing hx₀ hA hH hc1 hc2 hLH hp
  have hd_h := hasFDerivAt_comp_of_isConsistentFluctFlux hx₀ hH hLH
  rw [hd_pair.fderiv, hd_h.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    add_apply, smul_eq_mul, dotProduct]

end FixedFluct

/-- Conservation-law derivative equivalence: for the conservative fluctuation flux
$\mathcal{D}^{\mathrm{cons}}(p, y, q, x) = \mathcal{F}(p, y, q, x) - f(p, y)$, the right-leg
Fréchet derivative at $(x_0, x_0)$ coincides with that of $\mathcal{F}$. -/
theorem fderiv_fluctuationFlux_cons_eq (f : (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (ℱ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) (q : X → Fin nc → ℝ) (x₀ : X)
    (hsym : ∀ x, ℱ (q x) x (q x₀) x₀ = ℱ (q x₀) x₀ (q x) x) :
    fderiv ℝ (fun x ↦ fluctuationFlux f
        (fun _ _ _ _ ↦ (2⁻¹ : ℝ) • (1 : Matrix (Fin nc) (Fin nc) ℝ)) ℱ (q x₀) x₀ (q x) x) x₀ =
      fderiv ℝ (fun x ↦ ℱ (q x₀) x₀ (q x) x) x₀ := by
  have heq : (fun x ↦ fluctuationFlux f
      (fun _ _ _ _ ↦ (2⁻¹ : ℝ) • (1 : Matrix (Fin nc) (Fin nc) ℝ)) ℱ (q x₀) x₀ (q x) x) =
      fun x ↦ ℱ (q x₀) x₀ (q x) x - f (q x₀) x₀ := by
    ext x i; rw [fluctuationFlux_cons_eq f ℱ (hsym x)]
  rw [heq]; exact fderiv_sub_const (f (q x₀) x₀)

end LocalConsistency

/-! ### 3. Conservative and Dissipative Entropy Shuffles and Interface Production -/

section EntropyShuffles

variable {d nc : ℕ} {X : Type*}

/-- Conservative entropy shuffle relation for a directional fluctuation flux $\mathcal{D}$:
$\beta(p, y) \cdot \mathcal{D}(p, y, q, x) - \beta(q, x) \cdot \mathcal{D}(q, x, p, y) =
\zeta(q, x) - \zeta(p, y)$ for all $(p, y), (q, x) \in \Omega$. -/
def IsConservativeShuffle (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : (Fin nc → ℝ) → X → ℝ)
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) : Prop :=
  ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
    β p y ⬝ᵥ 𝒟 p y q x - β q x ⬝ᵥ 𝒟 q x p y = ζ q x - ζ p y

theorem isConservativeShuffle_def (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : (Fin nc → ℝ) → X → ℝ)
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) :
    IsConservativeShuffle Ω β ζ 𝒟 = (∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
      β p y ⬝ᵥ 𝒟 p y q x - β q x ⬝ᵥ 𝒟 q x p y = ζ q x - ζ p y) := rfl

@[simp, grind =] theorem isConservativeShuffle_iff (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : (Fin nc → ℝ) → X → ℝ)
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) :
    IsConservativeShuffle Ω β ζ 𝒟 ↔ ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
      β p y ⬝ᵥ 𝒟 p y q x - β q x ⬝ᵥ 𝒟 q x p y = ζ q x - ζ p y := Iff.rfl

theorem IsConservativeShuffle.apply {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : (Fin nc → ℝ) → X → ℝ}
    {𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hCS : IsConservativeShuffle Ω β ζ 𝒟) {p q : Fin nc → ℝ} {y x : X}
    (hpy : (p, y) ∈ Ω) (hqx : (q, x) ∈ Ω) :
    β p y ⬝ᵥ 𝒟 p y q x - β q x ⬝ᵥ 𝒟 q x p y = ζ q x - ζ p y := hCS p y q x hpy hqx

/-- Shrinking the admissible domain preserves the conservative entropy shuffle property. -/
theorem IsConservativeShuffle.mono {Ω Ω' : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : (Fin nc → ℝ) → X → ℝ}
    {𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hCS : IsConservativeShuffle Ω β ζ 𝒟) (hsub : Ω' ⊆ Ω) :
    IsConservativeShuffle Ω' β ζ 𝒟 := fun p y q x hpy hqx ↦ hCS p y q x (hsub hpy) (hsub hqx)

/-- Conservative reduction of the entropy shuffle: for a symmetric flux $\mathcal{F}$ with
$\mathcal{D}(p, y, q, x) = \mathcal{F}(p, y, q, x) - f(p, y)$, the conservative shuffle equals
Tadmor's condition
$(\beta(q, x) - \beta(p, y)) \cdot \mathcal{F}(q, x, p, y) = \psi(q, x) - \psi(p, y)$. -/
theorem isConservativeShuffle_cons_iff {Ω : Set ((Fin nc → ℝ) × X)}
    {f β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : (Fin nc → ℝ) → X → ℝ}
    {ℱ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hsym : ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω → ℱ p y q x = ℱ q x p y) :
    IsConservativeShuffle Ω β ζ (fun p y q x ↦ ℱ p y q x - f p y) ↔
      ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
        (β q x - β p y) ⬝ᵥ ℱ q x p y =
          (β q x ⬝ᵥ f q x - ζ q x) - (β p y ⬝ᵥ f p y - ζ p y) := by
  constructor <;> intro h p y q x hpy hqx <;> have h1 := h p y q x hpy hqx <;> dsimp only at h1 ⊢
  · rw [hsym p y q x hpy hqx, dotProduct_sub, dotProduct_sub] at h1; rw [sub_dotProduct]; linarith
  · rw [sub_dotProduct] at h1; rw [hsym p y q x hpy hqx, dotProduct_sub, dotProduct_sub]; linarith

/-- Spatially homogeneous Tadmor entropy-conservative two-point fluxes yield conservative
shuffles for $\mathcal{D}(p, y, q, x) = \mathcal{F}(p, q) - f(p)$. -/
theorem isConservativeShuffle_of_isEntropyConservativeFlux {Ωq : Set (Fin nc → ℝ)}
    {f : (Fin nc → ℝ) → (Fin nc → ℝ)} {ζ : (Fin nc → ℝ) → ℝ}
    {β : (Fin nc → ℝ) → (Fin nc → ℝ)} {ℱ : (Fin nc → ℝ) → (Fin nc → ℝ) → (Fin nc → ℝ)}
    (hEC : IsEntropyConservativeFlux Ωq f ζ β ℱ) :
    IsConservativeShuffle (Ωq ×ˢ (Set.univ : Set X)) (fun q _ ↦ β q) (fun q _ ↦ ζ q)
      (fun p _ q _ ↦ ℱ p q - f p) := by
  have hsym : ∀ p (y : X) q (x : X),
      (p, y) ∈ Ωq ×ˢ (Set.univ : Set X) → (q, x) ∈ Ωq ×ˢ (Set.univ : Set X) →
        ℱ p q = ℱ q p := fun _ _ _ _ hpy hqx ↦ hEC.isSymmetric.apply hpy.1 hqx.1
  rw [isConservativeShuffle_cons_iff hsym]
  intro p y q x hpy hqx; simpa [fluxPotential_apply] using hEC.tadmor_eq hqx.1 hpy.1

/-- Normal-weighted interface entropy production between left/interior state $(p, y)$ and
right/exterior state $(q, x)$ across an interface with outward normal $n$:
$\sum_i n_i \bigl((\zeta_i(q, x) - \zeta_i(p, y)) -
(\beta(p, y) \cdot \mathcal{D}^*_i(p, y, q, x) -
\beta(q, x) \cdot \mathcal{D}^*_i(q, x, p, y))\bigr)$. -/
def fluctInterfaceEntropyProd (β : (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) : ℝ :=
  ∑ i : Fin d, n i * ((ζ i q x - ζ i p y) - (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y))

theorem fluctInterfaceEntropyProd_def (β : (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctInterfaceEntropyProd β ζ 𝒟s n p y q x = ∑ i : Fin d,
      n i * ((ζ i q x - ζ i p y) - (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y)) := rfl

@[simp, grind =] theorem fluctInterfaceEntropyProd_apply (β : (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctInterfaceEntropyProd β ζ 𝒟s n p y q x = ∑ i : Fin d,
      n i * ((ζ i q x - ζ i p y) - (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y)) := rfl

/-- Swapping the two interface sides while negating the outward normal leaves
`fluctInterfaceEntropyProd` invariant. -/
theorem fluctInterfaceEntropyProd_swap (β : (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctInterfaceEntropyProd β ζ 𝒟s (-n) q x p y =
      fluctInterfaceEntropyProd β ζ 𝒟s n p y q x := by
  simp only [fluctInterfaceEntropyProd_apply, Pi.neg_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Conservative surface fluxes produce zero interface entropy production. -/
theorem fluctInterfaceEntropyProd_eq_zero_of_isConservativeShuffle
    {Ω : Set ((Fin nc → ℝ) × X)} {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hCS : ∀ i : Fin d, IsConservativeShuffle Ω β (ζ i) (𝒟s i))
    (n : Fin d → ℝ) {p q : Fin nc → ℝ} {y x : X} (hpy : (p, y) ∈ Ω) (hqx : (q, x) ∈ Ω) :
    fluctInterfaceEntropyProd β ζ 𝒟s n p y q x = 0 := by
  rw [fluctInterfaceEntropyProd_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [(hCS i).apply hpy hqx, sub_self, mul_zero]

/-- Dissipative entropy shuffle condition across a face with outward normal $n$:
$\sum_i n_i (\zeta_i(q, x) - \zeta_i(p, y)) \le
\sum_i n_i \bigl(\beta(p, y) \cdot \mathcal{D}^*_i(p, y, q, x) -
\beta(q, x) \cdot \mathcal{D}^*_i(q, x, p, y)\bigr)$. -/
def IsDissipativeShuffle (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) : Prop :=
  ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
    ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
      ∑ i : Fin d, n i * (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y)

theorem isDissipativeShuffle_def (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) (n : Fin d → ℝ) :
    IsDissipativeShuffle Ω β ζ 𝒟s n = (∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
        ∑ i : Fin d, n i * (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y)) := rfl

@[simp, grind =] theorem isDissipativeShuffle_iff (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) (n : Fin d → ℝ) :
    IsDissipativeShuffle Ω β ζ 𝒟s n ↔ ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
        ∑ i : Fin d, n i * (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y) := Iff.rfl

theorem IsDissipativeShuffle.apply {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {n : Fin d → ℝ} (hDS : IsDissipativeShuffle Ω β ζ 𝒟s n)
    {p q : Fin nc → ℝ} {y x : X} (hpy : (p, y) ∈ Ω) (hqx : (q, x) ∈ Ω) :
    ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
      ∑ i : Fin d, n i * (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y) := hDS p y q x hpy hqx

/-- Shrinking the admissible domain preserves the dissipative entropy shuffle property. -/
theorem IsDissipativeShuffle.mono {Ω Ω' : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {n : Fin d → ℝ} (hDS : IsDissipativeShuffle Ω β ζ 𝒟s n) (hsub : Ω' ⊆ Ω) :
    IsDissipativeShuffle Ω' β ζ 𝒟s n := fun p y q x hpy hqx ↦ hDS p y q x (hsub hpy) (hsub hqx)

/-- Nonpositivity of `fluctInterfaceEntropyProd` is equivalent to the dissipative shuffle
inequality at `(p, y, q, x)`. -/
theorem fluctInterfaceEntropyProd_nonpos_iff (β : (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctInterfaceEntropyProd β ζ 𝒟s n p y q x ≤ 0 ↔
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
        ∑ i : Fin d, n i * (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y) := by
  simp only [fluctInterfaceEntropyProd_apply, mul_sub, Finset.sum_sub_distrib, sub_nonpos]

/-- Under `IsDissipativeShuffle`, interface entropy production is nonpositive on $\Omega$. -/
theorem fluctInterfaceEntropyProd_nonpos {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {n : Fin d → ℝ} (hDS : IsDissipativeShuffle Ω β ζ 𝒟s n)
    {p q : Fin nc → ℝ} {y x : X} (hpy : (p, y) ∈ Ω) (hqx : (q, x) ∈ Ω) :
    fluctInterfaceEntropyProd β ζ 𝒟s n p y q x ≤ 0 :=
  (fluctInterfaceEntropyProd_nonpos_iff β ζ 𝒟s n p y q x).mpr (hDS.apply hpy hqx)

/-- Any family of directional conservative-shuffle fluxes satisfies the dissipative shuffle for
every normal vector $n$. -/
theorem isDissipativeShuffle_of_isConservativeShuffle {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hCS : ∀ i : Fin d, IsConservativeShuffle Ω β (ζ i) (𝒟s i)) (n : Fin d → ℝ) :
    IsDissipativeShuffle Ω β ζ 𝒟s n := by
  intro p y q x hpy hqx
  rw [← fluctInterfaceEntropyProd_nonpos_iff,
    fluctInterfaceEntropyProd_eq_zero_of_isConservativeShuffle hCS n hpy hqx]

/-- Normal-parameterized dissipative entropy shuffle for a normal surface fluctuation flux
$\mathcal{D}^*_n(n, p, y, q, x)$:
$\sum_i n_i (\zeta_i(q, x) - \zeta_i(p, y)) \le
\beta(p, y) \cdot \mathcal{D}^*_n(n, p, y, q, x) +
\beta(q, x) \cdot \mathcal{D}^*_n(-n, q, x, p, y)$. -/
def IsNormalDissipativeShuffle (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) : Prop :=
  ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
    ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
      β p y ⬝ᵥ 𝒟n n p y q x + β q x ⬝ᵥ 𝒟n (-n) q x p y

theorem isNormalDissipativeShuffle_def (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) (n : Fin d → ℝ) :
    IsNormalDissipativeShuffle Ω β ζ 𝒟n n = (∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
        β p y ⬝ᵥ 𝒟n n p y q x + β q x ⬝ᵥ 𝒟n (-n) q x p y) := rfl

@[simp, grind =] theorem isNormalDissipativeShuffle_iff (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) (n : Fin d → ℝ) :
    IsNormalDissipativeShuffle Ω β ζ 𝒟n n ↔ ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω →
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
        β p y ⬝ᵥ 𝒟n n p y q x + β q x ⬝ᵥ 𝒟n (-n) q x p y := Iff.rfl

theorem IsNormalDissipativeShuffle.apply {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {n : Fin d → ℝ} (hNDS : IsNormalDissipativeShuffle Ω β ζ 𝒟n n)
    {p q : Fin nc → ℝ} {y x : X} (hpy : (p, y) ∈ Ω) (hqx : (q, x) ∈ Ω) :
    ∑ i : Fin d, n i * (ζ i q x - ζ i p y) ≤
      β p y ⬝ᵥ 𝒟n n p y q x + β q x ⬝ᵥ 𝒟n (-n) q x p y := hNDS p y q x hpy hqx

/-- Shrinking the admissible domain preserves `IsNormalDissipativeShuffle`. -/
theorem IsNormalDissipativeShuffle.mono {Ω Ω' : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {n : Fin d → ℝ} (hNDS : IsNormalDissipativeShuffle Ω β ζ 𝒟n n) (hsub : Ω' ⊆ Ω) :
    IsNormalDissipativeShuffle Ω' β ζ 𝒟n n :=
  fun p y q x hpy hqx ↦ hNDS p y q x (hsub hpy) (hsub hqx)

/-- Equivalence between `IsDissipativeShuffle` for directional fluxes `𝒟s` and
`IsNormalDissipativeShuffle` for the normal contraction `∑ i, m i • 𝒟s i`. -/
theorem isDissipativeShuffle_iff_normal (Ω : Set ((Fin nc → ℝ) × X))
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)) (n : Fin d → ℝ) :
    IsDissipativeShuffle Ω β ζ 𝒟s n ↔ IsNormalDissipativeShuffle Ω β ζ
      (fun m p y q x ↦ ∑ i : Fin d, m i • 𝒟s i p y q x) n := by
  have heq : ∀ p y q x,
      β p y ⬝ᵥ (∑ i : Fin d, n i • 𝒟s i p y q x) +
        β q x ⬝ᵥ (∑ i : Fin d, (-n) i • 𝒟s i q x p y) =
      ∑ i : Fin d, n i * (β p y ⬝ᵥ 𝒟s i p y q x - β q x ⬝ᵥ 𝒟s i q x p y) := fun p y q x ↦ by
    simp only [dotProduct_sum, Pi.neg_apply, neg_smul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [isDissipativeShuffle_iff, isNormalDissipativeShuffle_iff, heq]

/-- Matrix-dissipation sufficiency: augmenting a conservative-shuffle normal flux
$\mathcal{D}_n = \sum_i n_i \mathcal{D}^{\mathrm{ec}}_i$ with symmetric dissipation
$-\frac{1}{2} H_n (\beta(q, x) - \beta(p, y))$, where $H_{-n}(q, x, p, y) = H_n(p, y, q, x)$
and $H_n(p, y, q, x) \succeq 0$, yields a normal dissipative shuffle flux. -/
theorem isNormalDissipativeShuffle_of_matrixDiss {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟ec : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {H : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → Matrix (Fin nc) (Fin nc) ℝ}
    (hCS : ∀ i : Fin d, IsConservativeShuffle Ω β (ζ i) (𝒟ec i)) {n : Fin d → ℝ}
    (hHsym : ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω → H (-n) q x p y = H n p y q x)
    (hHpsd : ∀ p y q x, (p, y) ∈ Ω → (q, x) ∈ Ω → (H n p y q x).PosSemidef) :
    IsNormalDissipativeShuffle Ω β ζ (fun m p y q x ↦
      (∑ i : Fin d, m i • 𝒟ec i p y q x) - (2⁻¹ : ℝ) • (H m p y q x *ᵥ (β q x - β p y))) n := by
  intro p y q x hpy hqx
  have hcons : β p y ⬝ᵥ (∑ i : Fin d, n i • 𝒟ec i p y q x) +
      β q x ⬝ᵥ (∑ i : Fin d, (-n) i • 𝒟ec i q x p y) =
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) := by
    simp only [dotProduct_sum, Pi.neg_apply, neg_smul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← (hCS i).apply hpy hqx]; ring
  have h1 : β p y ⬝ᵥ ((∑ i : Fin d, n i • 𝒟ec i p y q x) -
        (2⁻¹ : ℝ) • (H n p y q x *ᵥ (β q x - β p y))) +
      β q x ⬝ᵥ ((∑ i : Fin d, (-n) i • 𝒟ec i q x p y) -
        (2⁻¹ : ℝ) • (H (-n) q x p y *ᵥ (β p y - β q x))) =
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) +
        (2⁻¹ : ℝ) * ((β q x - β p y) ⬝ᵥ (H n p y q x *ᵥ (β q x - β p y))) := by
    rw [hHsym p y q x hpy hqx]
    have hjmp : β p y - β q x = -(β q x - β p y) := by abel
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hjmp, Matrix.mulVec_neg, dotProduct_neg, sub_dotProduct] at *; linarith
  have hquad : 0 ≤ (β q x - β p y) ⬝ᵥ (H n p y q x *ᵥ (β q x - β p y)) := by
    simpa using (hHpsd p y q x hpy hqx).dotProduct_mulVec_nonneg (β q x - β p y)
  linarith

end EntropyShuffles

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- State-dependent non-conservative matrix coefficient
$A(q, x) = \mathrm{diag}(1, \frac{1}{2} q_1)$. -/
noncomputable def ncModelA (q : Fin 2 → ℝ) (_ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2⁻¹ * q 1) else 0

@[simp, grind =] theorem ncModelA_apply (q : Fin 2 → ℝ) (x : ℝ) (i j : Fin 2) :
    ncModelA q x i j = if i = j then (if i = 0 then 1 else 2⁻¹ * q 1) else 0 := rfl

/-- Spatially varying vector flux $h(q, x) = (\frac{1}{2} q_1^2, q_0 + x)$. -/
noncomputable def ncModelH (q : Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  ![2⁻¹ * q 1 ^ 2, q 0 + x]

@[simp, grind =] theorem ncModelH_apply (q : Fin 2 → ℝ) (x : ℝ) (i : Fin 2) :
    ncModelH q x i = if i = 0 then 2⁻¹ * q 1 ^ 2 else q 0 + x := by fin_cases i <;> rfl

/-- Convex, spatially varying entropy $\eta(q, x) = \frac{1}{2}((q_0 + x)^2 + q_1^2)$. -/
noncomputable def ncModelEntropy (q : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  2⁻¹ * ((q 0 + x) ^ 2 + q 1 ^ 2)

@[simp, grind =] theorem ncModelEntropy_apply (q : Fin 2 → ℝ) (x : ℝ) :
    ncModelEntropy q x = 2⁻¹ * ((q 0 + x) ^ 2 + q 1 ^ 2) := rfl

/-- Entropy variables $\beta(q, x) = \nabla_q \eta(q, x) = (q_0 + x, q_1)$. -/
def ncModelBeta (q : Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ := ![q 0 + x, q 1]

@[simp, grind =] theorem ncModelBeta_apply (q : Fin 2 → ℝ) (x : ℝ) (i : Fin 2) :
    ncModelBeta q x i = if i = 0 then q 0 + x else q 1 := by fin_cases i <;> rfl

/-- Entropy flux $\zeta(q, x) = \frac{1}{2}(q_0 + x) q_1^2$. -/
noncomputable def ncModelZeta (q : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  2⁻¹ * (q 0 + x) * q 1 ^ 2

@[simp, grind =] theorem ncModelZeta_apply (q : Fin 2 → ℝ) (x : ℝ) :
    ncModelZeta q x = 2⁻¹ * (q 0 + x) * q 1 ^ 2 := rfl

/-- Two-point fluctuation coefficient
$\mathcal{A}(p, y, q, x) = \mathrm{diag}(\frac{1}{2}, \frac{1}{4} p_1)$. -/
noncomputable def ncModelFluctA (p : Fin 2 → ℝ) (_ : ℝ) (_ : Fin 2 → ℝ) (_ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 2⁻¹ else 4⁻¹ * p 1) else 0

@[simp, grind =] theorem ncModelFluctA_apply (p : Fin 2 → ℝ) (y : ℝ) (q : Fin 2 → ℝ) (x : ℝ)
    (i j : Fin 2) :
    ncModelFluctA p y q x i j = if i = j then (if i = 0 then 2⁻¹ else 4⁻¹ * p 1) else 0 := rfl

/-- Two-point fluctuation flux $\mathcal{H}(p, y, q, x) = (\frac{1}{4}(p_1^2 + q_1^2), q_0 + x)$. -/
noncomputable def ncModelFluctH (p : Fin 2 → ℝ) (_ : ℝ) (q : Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  ![4⁻¹ * (p 1 ^ 2 + q 1 ^ 2), q 0 + x]

@[simp, grind =] theorem ncModelFluctH_apply (p : Fin 2 → ℝ) (y : ℝ) (q : Fin 2 → ℝ) (x : ℝ)
    (i : Fin 2) :
    ncModelFluctH p y q x i = if i = 0 then 4⁻¹ * (p 1 ^ 2 + q 1 ^ 2) else q 0 + x := by
  fin_cases i <;> rfl

/-- Induced Castro–Renac fluctuation numerical flux for the 2-component non-conservative model. -/
noncomputable def ncModelFluctD (p : Fin 2 → ℝ) (y : ℝ) (q : Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  fluctuationFlux ncModelH ncModelFluctA ncModelFluctH p y q x

/-- Normal Rusanov dissipative surface fluctuation flux for the 2-component non-conservative
model:
$\mathcal{D}_n(m, p, y, q, x) = m_0 \mathcal{D}_{\mathrm{ec}}(p, y, q, x) -
\frac{1}{2}(\beta(q, x) - \beta(p, y))$. -/
noncomputable def ncModelRusanovD (m : Fin 1 → ℝ) (p : Fin 2 → ℝ) (y : ℝ) (q : Fin 2 → ℝ)
    (x : ℝ) : Fin 2 → ℝ :=
  m 0 • ncModelFluctD p y q x - (2⁻¹ : ℝ) • (ncModelBeta q x - ncModelBeta p y)

@[simp, grind =] theorem ncModelRusanovD_apply (m : Fin 1 → ℝ) (p : Fin 2 → ℝ) (y : ℝ)
    (q : Fin 2 → ℝ) (x : ℝ) (i : Fin 2) :
    ncModelRusanovD m p y q x i =
      m 0 * ncModelFluctD p y q x i - 2⁻¹ * (ncModelBeta q x i - ncModelBeta p y i) := rfl

@[simp, grind =] theorem ncModelFluctD_apply (p : Fin 2 → ℝ) (y : ℝ) (q : Fin 2 → ℝ) (x : ℝ)
    (i : Fin 2) :
    ncModelFluctD p y q x i =
      if i = 0 then 4⁻¹ * (q 1 ^ 2 - p 1 ^ 2) else 4⁻¹ * p 1 * (q 0 + x - (p 0 + y)) := by
  fin_cases i <;>
    simp [ncModelFluctD, fluctuationFlux_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Exact gradient witness $\nabla_q \eta(q, x) = \beta(q, x)$. -/
theorem hasFDerivAt_ncModelEntropy (q : Fin 2 → ℝ) (x : ℝ) :
    HasFDerivAt (fun r ↦ ncModelEntropy r x)
      ((q 0 + x) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        q 1 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) q := by
  have hp0 : HasFDerivAt (fun r : Fin 2 → ℝ ↦ r 0 + x)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) q := by
    convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.add_const x
    rfl
  have h0 : HasFDerivAt (fun r : Fin 2 → ℝ ↦ (r 0 + x) * (r 0 + x))
      ((2 * (q 0 + x)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) q := by
    convert hp0.mul hp0 using 1
    ext v; simp [smul_eq_mul]; ring
  have hp1 : HasFDerivAt (fun r : Fin 2 → ℝ ↦ r 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) q := by
    convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    rfl
  have h1 : HasFDerivAt (fun r : Fin 2 → ℝ ↦ r 1 * r 1)
      ((2 * q 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) q := by
    convert hp1.mul hp1 using 1
    ext v; simp [smul_eq_mul]; ring
  have hsum := (h0.add h1).const_smul (2⁻¹ : ℝ)
  convert hsum using 1
  · ext r; simp [ncModelEntropy, sq]
  · ext v; simp; ring

theorem fderiv_ncModelEntropy (q : Fin 2 → ℝ) (x : ℝ) (v : Fin 2 → ℝ) :
    fderiv ℝ (fun r ↦ ncModelEntropy r x) q v = ncModelBeta q x ⬝ᵥ v := by
  rw [(hasFDerivAt_ncModelEntropy q x).fderiv]
  simp [ncModelBeta, dotProduct, Fin.sum_univ_two]

/-- Non-vacuity witnesses for the 2-component non-conservative balance law: matrix/flux
consistency, fluctuation consistency, conservative shuffle, and Rusanov dissipative shuffle. -/
theorem ncModel_witnesses (n : Fin 1 → ℝ) :
    IsConsistentFluctMatrix Set.univ ncModelA ncModelFluctA ∧
    IsConsistentFluctFlux Set.univ ncModelH ncModelFluctH ∧
    IsConsistentFluctuation Set.univ ncModelFluctD ∧
    IsConservativeShuffle Set.univ ncModelBeta ncModelZeta ncModelFluctD ∧
    IsNormalDissipativeShuffle Set.univ ncModelBeta (fun _ ↦ ncModelZeta) ncModelRusanovD n := by
  have hA : IsConsistentFluctMatrix Set.univ ncModelA ncModelFluctA := by
    intro q x _; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have hH : IsConsistentFluctFlux Set.univ ncModelH ncModelFluctH := by
    intro q x _; ext i; fin_cases i <;> simp; ring
  have hD : IsConsistentFluctuation Set.univ ncModelFluctD :=
    isConsistentFluctuation_fluctuationFlux ncModelFluctA hH
  have hCS : IsConservativeShuffle Set.univ ncModelBeta ncModelZeta ncModelFluctD := by
    intro p y q x _ _
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hNDS :
      IsNormalDissipativeShuffle Set.univ ncModelBeta (fun _ ↦ ncModelZeta) ncModelRusanovD n := by
    have hpsd : ∀ (p : Fin 2 → ℝ) (y : ℝ) (q : Fin 2 → ℝ) (x : ℝ),
        (p, y) ∈ Set.univ → (q, x) ∈ Set.univ →
        (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := fun _ _ _ _ _ _ ↦ by
      simpa using (Matrix.PosSemidef.diagonal (n := Fin 2) (R := ℝ) fun _ ↦ zero_le_one)
    have h0 := isNormalDissipativeShuffle_of_matrixDiss
      (H := fun _ _ _ _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ hCS) (n := n)
      (fun _ _ _ _ _ _ ↦ rfl) hpsd
    intro p y q x hpy hqx
    have hp := h0 p y q x hpy hqx
    simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, ncModelRusanovD_apply,
      ncModelBeta_apply] at hp ⊢
    linarith
  exact ⟨hA, hH, hD, hCS, hNDS⟩

/-- Sharpness counterexamples: (1) flipping dissipation sign fails `IsNormalDissipativeShuffle`;
(2) reversing the inequality in `IsDissipativeShuffle` (`≤` replaced by `≥`) fails on
`ncModelRusanovD`; (3) zero fluctuation matrix fails `IsConsistentFluctMatrix`. -/
theorem ncModel_sharpness_counterexamples :
    ¬ IsNormalDissipativeShuffle Set.univ ncModelBeta (fun _ ↦ ncModelZeta)
        (fun m p y q x ↦
          m 0 • ncModelFluctD p y q x + (2⁻¹ : ℝ) • (ncModelBeta q x - ncModelBeta p y))
        ![1] ∧
    ¬ (∀ p y q x, (p, y) ∈ (Set.univ : Set ((Fin 2 → ℝ) × ℝ)) → (q, x) ∈ Set.univ →
        ncModelBeta p y ⬝ᵥ ncModelRusanovD ![1] p y q x +
          ncModelBeta q x ⬝ᵥ ncModelRusanovD (-(![1] : Fin 1 → ℝ)) q x p y ≤
        ∑ i : Fin 1, (![1] : Fin 1 → ℝ) i * (ncModelZeta q x - ncModelZeta p y)) ∧
    ¬ IsConsistentFluctMatrix Set.univ ncModelA (fun _ _ _ _ ↦ 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h ![0, 0] 0 ![1, 0] 0 (Set.mem_univ _) (Set.mem_univ _)
    simp [dotProduct] at h0
    norm_num at h0
  · have h0 := h ![0, 0] 0 ![1, 0] 0 (Set.mem_univ _) (Set.mem_univ _)
    simp [dotProduct] at h0
    norm_num at h0
  · have h0 := congr_fun (congr_fun (h ![0, 0] 0 (Set.mem_univ _)) 0) 0
    simp at h0

end Witnesses

end NumericalAnalysis.SummationByParts
