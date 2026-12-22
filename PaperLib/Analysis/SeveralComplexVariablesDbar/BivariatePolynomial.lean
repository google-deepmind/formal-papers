module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.ZMod.Defs

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Bivariate Mixed Real-Analytic Polynomials, Homogeneous PSH Bumping, and Regularized Log-PSH Maps
Under standard Lean axioms, infrastructure on `EuclideanSpace ℂ (Fin m)` for finite-type bumping
and Newton–Puiseux resolution in several complex variables:
1. **Bivariate mixed polynomials**: `Complex.BivarMixedPoly`, `Complex.mixedPolyEval`,
   `Complex.hermitianPart`, `Complex.IsPluriharmonicFreeBivarPoly`, `Complex.stdQuadBivarPoly`,
   `Complex.HasHomogeneousHolomorphicHarmonicCurve`.
2. **Real-homogeneous PSH models & obstructions**: `Complex.IsRealHomogeneous`,
   `Complex.IsHarmonicOnComplexLine`, `Complex.IsBumpableHomogeneousPSH`, radial-gap and
   sphere-positive bumpability theorems, and harmonic-line sharpness obstructions.
3. **Sheared Newton–Puiseux maps & `Complex.IsRegLogPSH`**: `Complex.shearCLM`,
   `Complex.monomialPowerMap`, `Complex.monomialRootSection`, `Complex.fsCoordMap`,
   `Complex.galoisAct`, `Complex.galoisAverage`, `Complex.branchedPushforward`,
   `Complex.shearedBranchedPushforward`, and (under standard Lean axioms) `IsRegLogPSH` permanence
   laws. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Convolution ENNReal Topology

namespace Complex

/-! ### Bivariate mixed real-analytic polynomials -/

section BivarMixedPoly

/-- Formal bivariate mixed real-analytic polynomial in $z_0, \bar z_0, z_1, \bar z_1$ on
$\mathbb{C}^2$, represented as a finitely supported complex coefficient function on $\mathbb{N}^4$.
-/
abbrev BivarMixedPoly : Type := Finsupp (ℕ × ℕ × ℕ × ℕ) ℂ
/-- Complex evaluation of `P : BivarMixedPoly` at `z ∈ EuclideanSpace ℂ (Fin 2)`. -/
def mixedPolyEval (P : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  P.sum fun a c ↦
    c * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 * z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2
/-- Explicit unfolding of `Complex.mixedPolyEval`. -/
theorem mixedPolyEval_def (P : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval P z = P.sum fun a c ↦ c * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
      z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2 := rfl
/-- Evaluating the zero bivariate mixed polynomial yields `0`. -/
@[simp, grind =] theorem mixedPolyEval_zero (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval 0 z = 0 := by simp [mixedPolyEval]
/-- Evaluation of a single monomial `Finsupp.single a c` at `z`. -/
@[simp, grind =] theorem mixedPolyEval_single (a : ℕ × ℕ × ℕ × ℕ) (c : ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) : mixedPolyEval (Finsupp.single a c) z =
      c * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
        z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2 := by
  rw [mixedPolyEval_def, Finsupp.sum_single_index]; ring
/-- Additivity of `Complex.mixedPolyEval` in the polynomial argument. -/
@[simp, grind =] theorem mixedPolyEval_add (P Q : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (P + Q) z = mixedPolyEval P z + mixedPolyEval Q z := by
  rw [mixedPolyEval_def, mixedPolyEval_def, mixedPolyEval_def,
    Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)]
/-- Complex scalar homogeneity of `Complex.mixedPolyEval`. -/
@[simp, grind =] theorem mixedPolyEval_smul (c : ℂ) (P : BivarMixedPoly)
    (z : EuclideanSpace ℂ (Fin 2)) : mixedPolyEval (c • P) z = c * mixedPolyEval P z := by
  rw [mixedPolyEval_def, mixedPolyEval_def, Finsupp.sum_smul_index' (fun _ ↦ by ring)]
  simp only [Finsupp.sum, smul_eq_mul, mul_assoc, Finset.mul_sum]
/-- Every bivariate mixed polynomial evaluates to a smooth (`C^∞` over `ℝ`) function on
$\mathbb{C}^2$. -/
theorem contDiff_mixedPolyEval (P : BivarMixedPoly) : ContDiff ℝ ∞ (mixedPolyEval P) := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff
  exact ContDiff.sum fun a _ ↦
    ((((contDiff_const.mul ((hp 0).pow a.1)).mul
      ((Complex.conjCLE.contDiff.comp (hp 0)).pow a.2.1)).mul
      ((hp 1).pow a.2.2.1)).mul ((Complex.conjCLE.contDiff.comp (hp 1)).pow a.2.2.2))
/-- Every bivariate mixed polynomial evaluation is continuous on $\mathbb{C}^2$. -/
theorem continuous_mixedPolyEval (P : BivarMixedPoly) : Continuous (mixedPolyEval P) :=
  (contDiff_mixedPolyEval P).continuous
/-- Real (Hermitian) part `(mixedPolyEval P z).re` of a bivariate mixed polynomial. -/
def hermitianPart (P : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) : ℝ := (mixedPolyEval P z).re
/-- Explicit unfolding of `Complex.hermitianPart`. -/
theorem hermitianPart_def (P : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart P z = (mixedPolyEval P z).re := rfl
/-- Evaluation of `Complex.hermitianPart`. -/
@[simp, grind =] theorem hermitianPart_apply (P : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart P z = (mixedPolyEval P z).re := rfl
/-- The Hermitian part of the zero bivariate mixed polynomial vanishes. -/
@[grind =] theorem hermitianPart_zero (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart 0 z = 0 := by simp [hermitianPart]
/-- Additivity of `Complex.hermitianPart` in the polynomial argument. -/
@[grind =] theorem hermitianPart_add (P Q : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (P + Q) z = hermitianPart P z + hermitianPart Q z := by simp [hermitianPart]
/-- `hermitianPart P` is smooth (`C^∞` over `ℝ`) on $\mathbb{C}^2$. -/
theorem contDiff_hermitianPart (P : BivarMixedPoly) : ContDiff ℝ ∞ (hermitianPart P) :=
  Complex.reCLM.contDiff.comp (contDiff_mixedPolyEval P)
/-- `hermitianPart P` is continuous on $\mathbb{C}^2$. -/
theorem continuous_hermitianPart (P : BivarMixedPoly) : Continuous (hermitianPart P) :=
  (contDiff_hermitianPart P).continuous
/-- A bivariate mixed polynomial `P` is **pluriharmonic-free** if every monomial in `P.support`
has positive holomorphic degree $a + c \ge 1$ and positive antiholomorphic degree $b + d \ge 1$. -/
def IsPluriharmonicFreeBivarPoly (P : BivarMixedPoly) : Prop :=
  ∀ a ∈ P.support, 1 ≤ a.1 + a.2.2.1 ∧ 1 ≤ a.2.1 + a.2.2.2
/-- Explicit unfolding of `Complex.IsPluriharmonicFreeBivarPoly`. -/
theorem isPluriharmonicFreeBivarPoly_def (P : BivarMixedPoly) :
    IsPluriharmonicFreeBivarPoly P =
      (∀ a ∈ P.support, 1 ≤ a.1 + a.2.2.1 ∧ 1 ≤ a.2.1 + a.2.2.2) := rfl
/-- Characterization of `Complex.IsPluriharmonicFreeBivarPoly`. -/
@[simp, grind =] theorem isPluriharmonicFreeBivarPoly_iff {P : BivarMixedPoly} :
    IsPluriharmonicFreeBivarPoly P ↔
      ∀ a ∈ P.support, 1 ≤ a.1 + a.2.2.1 ∧ 1 ≤ a.2.1 + a.2.2.2 := Iff.rfl
/-- Every pluriharmonic-free bivariate mixed polynomial vanishes at `0`. -/
theorem IsPluriharmonicFreeBivarPoly.mixedPolyEval_zero {P : BivarMixedPoly}
    (hP : IsPluriharmonicFreeBivarPoly P) : mixedPolyEval P 0 = 0 := by
  refine Finset.sum_eq_zero fun ⟨p, q, r, s⟩ ha ↦ ?_
  have h1 := (hP (p, q, r, s) ha).1; dsimp only at h1 ⊢
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [zero_pow (by omega : r ≠ 0)]
  · simp [zero_pow hp.ne']
/-- The Hermitian part of every pluriharmonic-free bivariate mixed polynomial vanishes at `0`. -/
theorem IsPluriharmonicFreeBivarPoly.hermitianPart_zero {P : BivarMixedPoly}
    (hP : IsPluriharmonicFreeBivarPoly P) : hermitianPart P 0 = 0 := by
  rw [hermitianPart_apply, hP.mixedPolyEval_zero, Complex.zero_re]
/-- Standard quadratic bivariate mixed polynomial $|z_0|^2 + |z_1|^2$ on $\mathbb{C}^2$. -/
noncomputable def stdQuadBivarPoly : BivarMixedPoly :=
  Finsupp.single (1, 1, 0, 0) 1 + Finsupp.single (0, 0, 1, 1) 1
/-- Explicit unfolding of `Complex.stdQuadBivarPoly`. -/
theorem stdQuadBivarPoly_def :
    stdQuadBivarPoly = Finsupp.single (1, 1, 0, 0) 1 + Finsupp.single (0, 0, 1, 1) 1 := rfl
/-- Evaluating `Complex.stdQuadBivarPoly` at `z` yields `‖z‖²`. -/
@[simp, grind =] theorem mixedPolyEval_stdQuadBivarPoly (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval stdQuadBivarPoly z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [stdQuadBivarPoly_def, mixedPolyEval_add, mixedPolyEval_single, mixedPolyEval_single,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [pow_one, pow_zero, one_mul, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_add, Complex.ofReal_pow]
/-- The Hermitian part of `Complex.stdQuadBivarPoly` at `z` equals `‖z‖²`. -/
@[grind =] theorem hermitianPart_stdQuadBivarPoly (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart stdQuadBivarPoly z = ‖z‖ ^ 2 := by
  rw [hermitianPart_apply, mixedPolyEval_stdQuadBivarPoly, Complex.ofReal_re]
/-- Positive witness: `stdQuadBivarPoly` ($|z_0|^2 + |z_1|^2$) is pluriharmonic-free. -/
theorem isPluriharmonicFreeBivarPoly_stdQuadBivarPoly :
    IsPluriharmonicFreeBivarPoly stdQuadBivarPoly := fun a ha ↦ by
  by_cases h1 : a = (1, 1, 0, 0)
  · subst h1; decide
  · by_cases h2 : a = (0, 0, 1, 1)
    · subst h2; decide
    · exact absurd (by rw [stdQuadBivarPoly_def, add_apply, Finsupp.single_eq_of_ne h1,
        Finsupp.single_eq_of_ne h2, add_zero]) (Finsupp.mem_support_iff.1 ha)
/-- Negative witness: the purely holomorphic monomial $z_0^2$ fails
`Complex.IsPluriharmonicFreeBivarPoly`. -/
theorem not_isPluriharmonicFreeBivarPoly_holoMonomial :
    ¬ IsPluriharmonicFreeBivarPoly (Finsupp.single (2, 0, 0, 0) (1 : ℂ)) := fun h ↦ by
  have hdeg := (h (2, 0, 0, 0) (by simp)).2; dsimp only at hdeg; omega
/-- Existence of a nonconstant complex-homogeneous holomorphic map $g : \mathbb{C}^2 \to \mathbb{C}$
of degree $d \ge 1$ whose unit level set $\{g = 1\}$ contains an immersed holomorphic curve germ
$\psi : U \to \mathbb{C}^2$ along which $P$ is harmonic. -/
def HasHomogeneousHolomorphicHarmonicCurve (P : EuclideanSpace ℂ (Fin 2) → ℝ) : Prop :=
  ∃ (d : ℕ) (g : EuclideanSpace ℂ (Fin 2) → ℂ) (U : Set ℂ)
    (ψ : ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ d ∧ Differentiable ℂ g ∧
    (∀ (ζ : ℂ) (zw : EuclideanSpace ℂ (Fin 2)), g (ζ • zw) = ζ ^ d * g zw) ∧ IsOpen U ∧
    AnalyticOnNhd ℂ ψ U ∧ (∃ w₀ ∈ U, deriv ψ w₀ ≠ 0) ∧ (∀ w ∈ U, g (ψ w) = 1) ∧
    InnerProductSpace.HarmonicOnNhd (P ∘ ψ) U
/-- Explicit unfolding of `Complex.HasHomogeneousHolomorphicHarmonicCurve`. -/
theorem hasHomogeneousHolomorphicHarmonicCurve_def (P : EuclideanSpace ℂ (Fin 2) → ℝ) :
    HasHomogeneousHolomorphicHarmonicCurve P =
      (∃ (d : ℕ) (g : EuclideanSpace ℂ (Fin 2) → ℂ) (U : Set ℂ)
        (ψ : ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ d ∧ Differentiable ℂ g ∧
        (∀ (ζ : ℂ) (zw : EuclideanSpace ℂ (Fin 2)), g (ζ • zw) = ζ ^ d * g zw) ∧ IsOpen U ∧
        AnalyticOnNhd ℂ ψ U ∧ (∃ w₀ ∈ U, deriv ψ w₀ ≠ 0) ∧ (∀ w ∈ U, g (ψ w) = 1) ∧
        InnerProductSpace.HarmonicOnNhd (P ∘ ψ) U) := rfl
/-- Characterization of `Complex.HasHomogeneousHolomorphicHarmonicCurve`. -/
@[simp, grind =] theorem hasHomogeneousHolomorphicHarmonicCurve_iff
    {P : EuclideanSpace ℂ (Fin 2) → ℝ} :
    HasHomogeneousHolomorphicHarmonicCurve P ↔
      ∃ (d : ℕ) (g : EuclideanSpace ℂ (Fin 2) → ℂ) (U : Set ℂ)
        (ψ : ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ d ∧ Differentiable ℂ g ∧
        (∀ (ζ : ℂ) (zw : EuclideanSpace ℂ (Fin 2)), g (ζ • zw) = ζ ^ d * g zw) ∧ IsOpen U ∧
        AnalyticOnNhd ℂ ψ U ∧ (∃ w₀ ∈ U, deriv ψ w₀ ≠ 0) ∧ (∀ w ∈ U, g (ψ w) = 1) ∧
        InnerProductSpace.HarmonicOnNhd (P ∘ ψ) U := Iff.rfl
/-- Positive witness: $(z_0, z_1) \mapsto \|z_0\|^2$ is constant along $\{z_0 = 1\}$ via
$\zeta \mapsto (1, \zeta)$. -/
theorem hasHomogeneousHolomorphicHarmonicCurve_coordZeroSq :
    HasHomogeneousHolomorphicHarmonicCurve
      (fun zw : EuclideanSpace ℂ (Fin 2) ↦ ‖zw.ofLp 0‖ ^ 2) := by
  let ψ : ℂ → EuclideanSpace ℂ (Fin 2) :=
    fun ζ ↦ EuclideanSpace.single 0 1 + ζ • EuclideanSpace.single 1 1
  refine ⟨1, EuclideanSpace.proj (𝕜 := ℂ) 0, univ, ψ, le_rfl,
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable, fun ζ zw ↦ by simp,
    isOpen_univ, fun _ _ ↦ analyticAt_const.add (analyticAt_id.smul analyticAt_const),
    ⟨0, mem_univ 0, ?_⟩, fun _ _ ↦ by simp [ψ], ?_⟩
  · have hd : HasDerivAt ψ (0 + (1 : ℂ) • EuclideanSpace.single 1 1) 0 :=
      (hasDerivAt_const (0 : ℂ) _).add ((hasDerivAt_id (0 : ℂ)).smul_const _)
    rw [hd.deriv, zero_add, one_smul]
    intro h0; have h1 := congrArg (fun x ↦ x.ofLp 1) h0; simp at h1
  · rw [show ((fun zw : EuclideanSpace ℂ (Fin 2) ↦ ‖zw.ofLp 0‖ ^ 2) ∘ ψ) = fun _ ↦ 1 from
      funext fun _ ↦ by simp [ψ]]
    exact InnerProductSpace.harmonicOnNhd_const 1
/-- Negative witness: `hermitianPart stdQuadBivarPoly` has Laplacian $4\|\psi'(w_0)\|^2 > 0$ along
any immersed holomorphic curve germ. -/
theorem not_hasHomogeneousHolomorphicHarmonicCurve_stdQuadBivarPoly :
    ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart stdQuadBivarPoly) := by
  rintro ⟨_, _, U, ψ, _, _, _, _, hψ_an, ⟨w₀, hw₀U, hderiv_ne⟩, _, hharm⟩
  have hψi : ∀ i : Fin 2, AnalyticAt ℂ (fun w ↦ (ψ w).ofLp i) w₀ := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt (ψ w₀)).comp (hψ_an w₀ hw₀U)
  have hΔ : Laplacian.laplacian (hermitianPart stdQuadBivarPoly ∘ ψ) w₀ =
      4 * ‖deriv (fun w ↦ (ψ w).ofLp 0) w₀‖ ^ 2 + 4 * ‖deriv (fun w ↦ (ψ w).ofLp 1) w₀‖ ^ 2 := by
    rw [show (hermitianPart stdQuadBivarPoly ∘ ψ) =
        (fun w ↦ ‖(ψ w).ofLp 0‖ ^ 2) + (fun w ↦ ‖(ψ w).ofLp 1‖ ^ 2) from funext fun w ↦ by
          simp only [Function.comp_apply, hermitianPart_stdQuadBivarPoly, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, Pi.add_apply],
      ((hψi 0).contDiffAt.restrict_scalars ℝ |>.norm_sq ℝ).laplacian_add
        ((hψi 1).contDiffAt.restrict_scalars ℝ |>.norm_sq ℝ),
      TauCeti.laplacian_norm_sq_of_analyticAt (hψi 0),
      TauCeti.laplacian_norm_sq_of_analyticAt (hψi 1)]
  have hd : ∀ i : Fin 2, deriv (fun w ↦ (ψ w).ofLp i) w₀ = (deriv ψ w₀).ofLp i := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.comp_hasDerivAt w₀
      (hψ_an w₀ hw₀U).differentiableAt.hasDerivAt).deriv
  have hnorm : ‖deriv ψ w₀‖ ^ 2 =
      ‖deriv (fun w ↦ (ψ w).ofLp 0) w₀‖ ^ 2 + ‖deriv (fun w ↦ (ψ w).ofLp 1) w₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← hd 0, ← hd 1]
  have hΔ0 : Laplacian.laplacian (hermitianPart stdQuadBivarPoly ∘ ψ) w₀ = 0 :=
    (hharm w₀ hw₀U).2.self_of_nhds
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hderiv_ne)]
end BivarMixedPoly

/-! ### Real-homogeneous PSH models, radial gaps, and harmonic-line obstructions -/
section HomogeneousModels
/-- `H` is **real-homogeneous of degree `d`** if `H (t • z) = t ^ d * H z` for all `0 ≤ t`. -/
def IsRealHomogeneous (m : ℕ) (d : ℝ) (H : EuclideanSpace ℂ (Fin m) → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ z : EuclideanSpace ℂ (Fin m), H (t • z) = t ^ d * H z
/-- Explicit unfolding of `Complex.IsRealHomogeneous`. -/
theorem isRealHomogeneous_def (m : ℕ) (d : ℝ) (H : EuclideanSpace ℂ (Fin m) → ℝ) :
    IsRealHomogeneous m d H =
      (∀ t : ℝ, 0 ≤ t → ∀ z : EuclideanSpace ℂ (Fin m), H (t • z) = t ^ d * H z) := rfl
/-- Characterization of `Complex.IsRealHomogeneous`. -/
@[simp, grind =] theorem isRealHomogeneous_iff {m : ℕ} {d : ℝ} {H : EuclideanSpace ℂ (Fin m) → ℝ} :
    IsRealHomogeneous m d H ↔
      ∀ t : ℝ, 0 ≤ t → ∀ z : EuclideanSpace ℂ (Fin m), H (t • z) = t ^ d * H z := Iff.rfl
/-- Every positively real-homogeneous function of degree `d > 0` vanishes at `0`. -/
theorem IsRealHomogeneous.map_zero {m : ℕ} {d : ℝ} {H : EuclideanSpace ℂ (Fin m) → ℝ}
    (hH : IsRealHomogeneous m d H) (hd : 0 < d) : H 0 = 0 := by
  have h0 := hH 0 le_rfl 0; rwa [zero_smul, Real.zero_rpow hd.ne', zero_mul] at h0
/-- Radial factorization `H z = ‖z‖ ^ d * H (‖z‖⁻¹ • z)` away from `0`. -/
theorem IsRealHomogeneous.eq_norm_rpow_mul {m : ℕ} {d : ℝ} {H : EuclideanSpace ℂ (Fin m) → ℝ}
    (hH : IsRealHomogeneous m d H) {z : EuclideanSpace ℂ (Fin m)} (hz : z ≠ 0) :
    H z = ‖z‖ ^ d * H (‖z‖⁻¹ • z) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 := hH ‖z‖ hpos.le (‖z‖⁻¹ • z); rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h1
/-- Real-homogeneity is preserved by scalar multiplication. -/
theorem IsRealHomogeneous.const_mul {m : ℕ} {d : ℝ} {H : EuclideanSpace ℂ (Fin m) → ℝ}
    (hH : IsRealHomogeneous m d H) (c : ℝ) : IsRealHomogeneous m d (fun z ↦ c * H z) :=
  fun t ht z ↦ by dsimp only; rw [hH t ht z]; ring
/-- Real-homogeneity is preserved by addition. -/
theorem IsRealHomogeneous.add {m : ℕ} {d : ℝ} {H₁ H₂ : EuclideanSpace ℂ (Fin m) → ℝ}
    (h₁ : IsRealHomogeneous m d H₁) (h₂ : IsRealHomogeneous m d H₂) :
    IsRealHomogeneous m d (fun z ↦ H₁ z + H₂ z) :=
  fun t ht z ↦ by dsimp only; rw [h₁ t ht z, h₂ t ht z]; ring
/-- Positive witness: `z ↦ ‖z‖ ^ k` is real-homogeneous of degree `k`. -/
theorem isRealHomogeneous_norm_pow (m k : ℕ) :
    IsRealHomogeneous m (k : ℝ) (fun z : EuclideanSpace ℂ (Fin m) ↦ ‖z‖ ^ k) := fun t ht z ↦ by
  dsimp only; rw [norm_smul, Real.norm_of_nonneg ht, mul_pow, Real.rpow_natCast]
/-- Negative witness: constant `1` is not real-homogeneous of positive degree `d > 0`. -/
theorem not_isRealHomogeneous_const_one (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ¬ IsRealHomogeneous m d (fun _ : EuclideanSpace ℂ (Fin m) ↦ (1 : ℝ)) := fun h ↦ by
  have h0 := h.map_zero hd; norm_num at h0
private lemma inv_norm_smul_mem_sphere {m : ℕ} {z : EuclideanSpace ℂ (Fin m)} (hz : z ≠ 0) :
    (‖z‖⁻¹ • z) ∈ sphere (0 : EuclideanSpace ℂ (Fin m)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
/-- `H` is **harmonic along the complex line `ℂ • v`** if `v ≠ 0` and both `ζ ↦ H (ζ • v)` and
`ζ ↦ -H (ζ • v)` are plurisubharmonic on `univ`. -/
def IsHarmonicOnComplexLine (m : ℕ) (H : EuclideanSpace ℂ (Fin m) → ℝ)
    (v : EuclideanSpace ℂ (Fin m)) : Prop :=
  v ≠ 0 ∧ IsPlurisubharmonicOn (fun ζ : ℂ ↦ (H (ζ • v) : EReal)) univ ∧
    IsPlurisubharmonicOn (fun ζ : ℂ ↦ (-H (ζ • v) : EReal)) univ
/-- Explicit unfolding of `Complex.IsHarmonicOnComplexLine`. -/
theorem isHarmonicOnComplexLine_def (m : ℕ) (H : EuclideanSpace ℂ (Fin m) → ℝ)
    (v : EuclideanSpace ℂ (Fin m)) : IsHarmonicOnComplexLine m H v =
      (v ≠ 0 ∧ IsPlurisubharmonicOn (fun ζ : ℂ ↦ (H (ζ • v) : EReal)) univ ∧
        IsPlurisubharmonicOn (fun ζ : ℂ ↦ (-H (ζ • v) : EReal)) univ) := rfl
/-- Characterization of `Complex.IsHarmonicOnComplexLine`. -/
@[simp, grind =] theorem isHarmonicOnComplexLine_iff {m : ℕ} {H : EuclideanSpace ℂ (Fin m) → ℝ}
    {v : EuclideanSpace ℂ (Fin m)} : IsHarmonicOnComplexLine m H v ↔
      v ≠ 0 ∧ IsPlurisubharmonicOn (fun ζ : ℂ ↦ (H (ζ • v) : EReal)) univ ∧
        IsPlurisubharmonicOn (fun ζ : ℂ ↦ (-H (ζ • v) : EReal)) univ := Iff.rfl
/-- Direction vector of a harmonic complex line is nonzero. -/
theorem IsHarmonicOnComplexLine.ne_zero {m : ℕ} {H : EuclideanSpace ℂ (Fin m) → ℝ}
    {v : EuclideanSpace ℂ (Fin m)} (h : IsHarmonicOnComplexLine m H v) : v ≠ 0 := h.1
/-- Exact circle mean-value property along a harmonic complex line. -/
theorem IsHarmonicOnComplexLine.circleAverage_eq {m : ℕ} {H : EuclideanSpace ℂ (Fin m) → ℝ}
    (hH_cont : Continuous H) {v : EuclideanSpace ℂ (Fin m)}
    (h : IsHarmonicOnComplexLine m H v) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun ζ : ℂ ↦ H ((c + ζ) • v)) 0 r = H (c • v) := by
  have hcont : Continuous fun ζ : ℂ ↦ H (ζ • v) :=
    hH_cont.comp (continuous_id.smul continuous_const)
  have hle₁ := h.2.1.le_circleAverage_of_pos hcont.continuousOn (mem_univ c) (v := (1 : ℂ)) hr
    (subset_univ _)
  have hle₂ := h.2.2.le_circleAverage_of_pos hcont.neg.continuousOn (mem_univ c) (v := (1 : ℂ)) hr
    (subset_univ _)
  simp only [Pi.neg_apply, smul_eq_mul, mul_one] at hle₁ hle₂
  rw [show Real.circleAverage (fun ζ : ℂ ↦ -H ((c + ζ) • v)) 0 r =
      -Real.circleAverage (fun ζ : ℂ ↦ H ((c + ζ) • v)) 0 r by
    simpa [smul_eq_mul] using Real.circleAverage_fun_smul (c := (0 : ℂ)) (R := r) (a := (-1 : ℝ))
      (f := fun ζ : ℂ ↦ H ((c + ζ) • v))] at hle₂
  linarith
/-- A continuous function vanishing at `0` and strictly positive away from `0` has no harmonic
complex line through `0`. -/
theorem not_isHarmonicOnComplexLine_of_pos_away_zero {m : ℕ} {H : EuclideanSpace ℂ (Fin m) → ℝ}
    (hH_cont : Continuous H) (hH0 : H 0 = 0)
    (hpos : ∀ z : EuclideanSpace ℂ (Fin m), z ≠ 0 → 0 < H z)
    (v : EuclideanSpace ℂ (Fin m)) : ¬ IsHarmonicOnComplexLine m H v := fun hv ↦ by
  have havg := hv.circleAverage_eq hH_cont 0 zero_lt_one
  simp only [zero_add, zero_smul, hH0] at havg
  have hcont : Continuous fun ζ : ℂ ↦ H (ζ • v) :=
    hH_cont.comp (continuous_id.smul continuous_const)
  obtain ⟨ζ₀, hζ₀_sph, hζ₀_min⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hc_pos : 0 < H (ζ₀ • v) :=
    hpos (ζ₀ • v) (smul_ne_zero (fun h0 ↦ by subst h0; simp at hζ₀_sph) hv.ne_zero)
  have hge : H (ζ₀ • v) ≤ Real.circleAverage (fun ζ : ℂ ↦ H (ζ • v)) 0 1 := by
    rw [← Real.circleAverage_const (H (ζ₀ • v)) (0 : ℂ) 1]
    exact Real.circleAverage_mono (circleIntegrable_const _ 0 1)
      hcont.continuousOn.circleIntegrable' fun ζ hζ ↦ isMinOn_iff.mp hζ₀_min ζ (by simpa using hζ)
  linarith
private lemma re_leviForm_eq_zero_of_harmonicOnNhd {g : ℂ → ℝ} {U : Set ℂ}
    (hharm : InnerProductSpace.HarmonicOnNhd g U) {z : ℂ} (hz : z ∈ U) (w : ℂ) :
    (TauCeti.leviForm g z w w).re = 0 := by
  have hΔ0 : Laplacian.laplacian g z = 0 := (hharm z hz).2.self_of_nhds
  have hlap : Laplacian.laplacian g z = 4 * (TauCeti.leviForm g z 1 1).re := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
      Complex.orthonormalBasisOneI) z, Fin.sum_univ_two]
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
      iteratedFDeriv_two_apply, TauCeti.leviForm_def, LinearMap.BilinForm.re_leviForm_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, mul_one]; ring
  have hhom : TauCeti.leviForm g z w w = ((‖w‖ ^ 2 : ℝ) : ℂ) * TauCeti.leviForm g z 1 1 := by
    conv_lhs => rw [show w = w • (1 : ℂ) by simp]
    rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hhom, Complex.re_ofReal_mul, show (TauCeti.leviForm g z 1 1).re = 0 by linarith, mul_zero]
private lemma isPlurisubharmonicOn_neg_of_harmonicOnNhd {g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hharm : InnerProductSpace.HarmonicOnNhd g U) :
    IsPlurisubharmonicOn (fun ζ : ℂ ↦ (-g ζ : EReal)) U :=
  (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hharm.contDiffOn.neg).2 fun ζ hζ v ↦ by
    change 0 ≤ (TauCeti.leviForm (-g) ζ v v).re
    rw [TauCeti.leviForm_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_re,
      re_leviForm_eq_zero_of_harmonicOnNhd hharm hζ v, neg_zero]
/-- Classical `C²` harmonic functions on a complex line satisfy `IsHarmonicOnComplexLine`. -/
theorem isHarmonicOnComplexLine_of_harmonicOnNhd {m : ℕ} {H : EuclideanSpace ℂ (Fin m) → ℝ}
    {v : EuclideanSpace ℂ (Fin m)} (hv : v ≠ 0)
    (hharm : InnerProductSpace.HarmonicOnNhd (fun ζ : ℂ ↦ H (ζ • v)) univ) :
    IsHarmonicOnComplexLine m H v :=
  ⟨hv, (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hharm.contDiffOn).2
      fun _ hz w ↦ (re_leviForm_eq_zero_of_harmonicOnNhd hharm hz w).ge,
    isPlurisubharmonicOn_neg_of_harmonicOnNhd isOpen_univ hharm⟩
/-- `H` is **homogeneously PSH bumpable** of degree `2 * k`: some continuous `2 * k`-homogeneous
PSH `G` smooth off `{0}` and harmonic lines satisfies `G ≤ H - ε|H|`, strictly off those lines. -/
def IsBumpableHomogeneousPSH (m k : ℕ) (H : EuclideanSpace ℂ (Fin m) → ℝ) : Prop :=
  ∃ (G : EuclideanSpace ℂ (Fin m) → ℝ) (ε : ℝ), 0 < ε ∧ Continuous G ∧
    ContDiffOn ℝ ∞ G {z | z ≠ 0 ∧ ¬ IsHarmonicOnComplexLine m H z} ∧
    IsRealHomogeneous m (2 * k : ℝ) G ∧ IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ ∧
    (∀ z, G z ≤ H z - ε * |H z|) ∧
    (∀ z, z ≠ 0 → ¬ IsHarmonicOnComplexLine m H z → G z < H z - ε * |H z|)
/-- Explicit unfolding of `Complex.IsBumpableHomogeneousPSH`. -/
theorem isBumpableHomogeneousPSH_def (m k : ℕ) (H : EuclideanSpace ℂ (Fin m) → ℝ) :
    IsBumpableHomogeneousPSH m k H = (∃ (G : EuclideanSpace ℂ (Fin m) → ℝ) (ε : ℝ), 0 < ε ∧
      Continuous G ∧ ContDiffOn ℝ ∞ G {z | z ≠ 0 ∧ ¬ IsHarmonicOnComplexLine m H z} ∧
      IsRealHomogeneous m (2 * k : ℝ) G ∧ IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ ∧
      (∀ z, G z ≤ H z - ε * |H z|) ∧
      (∀ z, z ≠ 0 → ¬ IsHarmonicOnComplexLine m H z → G z < H z - ε * |H z|)) := rfl
/-- Characterization of `Complex.IsBumpableHomogeneousPSH`. -/
@[simp, grind =] theorem isBumpableHomogeneousPSH_iff {m k : ℕ} {H : EuclideanSpace ℂ (Fin m) → ℝ} :
    IsBumpableHomogeneousPSH m k H ↔ ∃ (G : EuclideanSpace ℂ (Fin m) → ℝ) (ε : ℝ), 0 < ε ∧
      Continuous G ∧ ContDiffOn ℝ ∞ G {z | z ≠ 0 ∧ ¬ IsHarmonicOnComplexLine m H z} ∧
      IsRealHomogeneous m (2 * k : ℝ) G ∧ IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ ∧
      (∀ z, G z ≤ H z - ε * |H z|) ∧
      (∀ z, z ≠ 0 → ¬ IsHarmonicOnComplexLine m H z → G z < H z - ε * |H z|) := Iff.rfl
/-- On `EuclideanSpace ℂ (Fin m)`, `z ↦ ‖z‖ ^ 2` is plurisubharmonic on `univ`. -/
theorem isPlurisubharmonicOn_norm_sq_euclideanSpace (m : ℕ) :
    IsPlurisubharmonicOn (fun z : EuclideanSpace ℂ (Fin m) ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) univ := by
  have hsum : ∀ s : Finset (Fin m), IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin m) ↦ ((∑ i ∈ s, ‖z.ofLp i‖ ^ 2 : ℝ) : EReal)) univ := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using isPlurisubharmonicOn_coe_const (V := EuclideanSpace ℂ (Fin m)) 0 univ
    | @insert a s ha ih =>
      exact (((isPlurisubharmonicOn_norm_rpow (V := EuclideanSpace ℂ (Fin m)) isOpen_univ
        (EuclideanSpace.proj (𝕜 := ℂ) a).differentiable.differentiableOn two_pos).congr
        fun _ _ ↦ by simp only [Real.rpow_two]; rfl).add ih).congr
        fun _ _ ↦ by rw [Pi.add_apply, ← EReal.coe_add, Finset.sum_insert ha]; rfl
  exact (hsum Finset.univ).congr fun z _ ↦ by rw [EuclideanSpace.norm_sq_eq]
/-- On `EuclideanSpace ℂ (Fin m)`, every even power `z ↦ ‖z‖ ^ (2 * k)` is PSH on `univ`. -/
theorem isPlurisubharmonicOn_norm_pow_euclideanSpace (m k : ℕ) :
    IsPlurisubharmonicOn (fun z : EuclideanSpace ℂ (Fin m) ↦ ((‖z‖ ^ (2 * k) : ℝ) : EReal)) univ :=
  (((isPlurisubharmonicOn_norm_sq_euclideanSpace m).comp_convexOn_monotone
    (continuous_norm.pow 2).continuousOn (χ := fun t : ℝ ↦ (max t 0) ^ k)
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
        max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
          (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
          (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
      simpa [smul_eq_mul] using (pow_le_pow_left₀ (le_max_right _ 0) hmax k).trans
        ((convexOn_pow k).2 (le_max_right x 0) (le_max_right y 0) ha hb hab)⟩
    (fun _ _ hxy ↦ pow_le_pow_left₀ (le_max_right _ 0) (max_le_max_right 0 hxy) k)).2).congr
    fun z _ ↦ by simp only [max_eq_left (sq_nonneg ‖z‖), ← pow_mul]
/-- **Uniform radial gap for strictly ordered homogeneous functions.** If `H, P` are continuous and
real-homogeneous of degree `2 * k` (`1 ≤ k`) with `H < P` on the unit sphere, then there exists
`c > 0` with `H z + c * ‖z‖ ^ (2 * k) ≤ P z` for all `z`. -/
theorem exists_pos_radial_gap_of_strict_homogeneous {m k : ℕ} (hk : 1 ≤ k)
    {H P : EuclideanSpace ℂ (Fin m) → ℝ} (hH_cont : Continuous H) (hP_cont : Continuous P)
    (hH_hom : IsRealHomogeneous m (2 * k : ℝ) H) (hP_hom : IsRealHomogeneous m (2 * k : ℝ) P)
    (hlt : ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin m)) 1, H z < P z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℂ (Fin m), H z + c * ‖z‖ ^ (2 * k) ≤ P z := by
  have hd_pos : (0 : ℝ) < (2 * k : ℕ) := by positivity
  have hd_eq : (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    obtain rfl : z = 0 := Subsingleton.elim z 0
    rw [hH_hom.map_zero (hd_eq ▸ hd_pos), hP_hom.map_zero (hd_eq ▸ hd_pos), norm_zero,
      zero_pow (by omega : 2 * k ≠ 0)]; norm_num
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    obtain ⟨u₀, hu₀_sph, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin m)) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr zero_le_one) (hP_cont.sub hH_cont).continuousOn
    refine ⟨P u₀ - H u₀, sub_pos.mpr (hlt u₀ hu₀_sph), fun z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz; rw [hH_hom.map_zero (hd_eq ▸ hd_pos), hP_hom.map_zero (hd_eq ▸ hd_pos),
        norm_zero, zero_pow (by omega : 2 * k ≠ 0)]; norm_num
    · have hmin := isMinOn_iff.mp hu₀_min _ (inv_norm_smul_mem_sphere hz)
      rw [hH_hom.eq_norm_rpow_mul hz, hP_hom.eq_norm_rpow_mul hz, hd_eq, Real.rpow_natCast]
      dsimp only [Pi.sub_apply] at hmin; nlinarith [pow_nonneg (norm_nonneg z) (2 * k)]
/-- A bumpable degree-`2 * k` homogeneous function without harmonic complex lines admits a uniform
radial PSH gap `G z + c * ‖z‖ ^ (2 * k) ≤ H z` (`c > 0`). -/
theorem exists_pos_radial_gap_of_isBumpableHomogeneousPSH {m k : ℕ} (hk : 1 ≤ k)
    {H : EuclideanSpace ℂ (Fin m) → ℝ} (hH_cont : Continuous H)
    (hH_hom : IsRealHomogeneous m (2 * k : ℝ) H)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine m H v) (hbump : IsBumpableHomogeneousPSH m k H) :
    ∃ (G : EuclideanSpace ℂ (Fin m) → ℝ) (c : ℝ), 0 < c ∧ Continuous G ∧
      IsRealHomogeneous m (2 * k : ℝ) G ∧ IsPlurisubharmonicOn (fun z ↦ (G z : EReal)) univ ∧
      ∀ z, G z + c * ‖z‖ ^ (2 * k) ≤ H z := by
  obtain ⟨G, ε, hε, hG_cont, _, hG_hom, hG_psh, _, hstrict⟩ := hbump
  obtain ⟨c, hc, hgap⟩ :=
    exists_pos_radial_gap_of_strict_homogeneous hk hG_cont hH_cont hG_hom hH_hom fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; simp at hz
      linarith [hstrict z hz0 (hno_harm z), mul_nonneg hε.le (abs_nonneg (H z))]
  exact ⟨G, c, hc, hG_cont, hG_hom, hG_psh, hgap⟩
/-- **Unconditional homogeneous PSH bumpability for sphere-positive models.** If `H` is continuous,
real-homogeneous of degree `2 * k` (`1 ≤ k`), and strictly positive on the unit sphere, then
`IsBumpableHomogeneousPSH m k H`. -/
theorem isBumpableHomogeneousPSH_of_pos_on_sphere {m k : ℕ} (hk : 1 ≤ k)
    {H : EuclideanSpace ℂ (Fin m) → ℝ} (hH_cont : Continuous H)
    (hH_hom : IsRealHomogeneous m (2 * k : ℝ) H)
    (hpos : ∀ z ∈ sphere (0 : EuclideanSpace ℂ (Fin m)) 1, 0 < H z) :
    IsBumpableHomogeneousPSH m k H := by
  have hd_pos : (0 : ℝ) < (2 * k : ℕ) := by positivity
  have hd_eq : (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, 1, zero_lt_one, continuous_const, contDiffOn_const, fun _ _ _ ↦ by simp,
      isPlurisubharmonicOn_coe_const 0 univ, fun z ↦ ?_,
      fun z hz _ ↦ absurd (Subsingleton.elim z 0) hz⟩
    obtain rfl : z = 0 := Subsingleton.elim z 0; rw [hH_hom.map_zero (hd_eq ▸ hd_pos)]; simp
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    obtain ⟨u₀, hu₀_sph, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin m)) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr zero_le_one) hH_cont.continuousOn
    let c : ℝ := H u₀; have hc_pos : 0 < c := hpos u₀ hu₀_sph
    let G : EuclideanSpace ℂ (Fin m) → ℝ := fun z ↦ (c / 4) * ‖z‖ ^ (2 * k)
    have hG_smooth : ContDiff ℝ ∞ G := by
      rw [show G = fun z ↦ (c / 4) * (‖z‖ ^ 2) ^ k from funext fun _ ↦ by simp only [G, ← pow_mul]]
      exact contDiff_const.mul ((contDiff_norm_sq ℝ).pow k)
    have hstrict : ∀ z : EuclideanSpace ℂ (Fin m), z ≠ 0 → G z < H z - (1 / 2) * |H z| := by
      intro z hz
      have hHu : c ≤ H (‖z‖⁻¹ • z) := isMinOn_iff.mp hu₀_min _ (inv_norm_smul_mem_sphere hz)
      have hHz : H z = ‖z‖ ^ (2 * k) * H (‖z‖⁻¹ • z) := by
        rw [hH_hom.eq_norm_rpow_mul hz, hd_eq, Real.rpow_natCast]
      have hpow : 0 < ‖z‖ ^ (2 * k) := pow_pos (norm_pos_iff.mpr hz) (2 * k)
      rw [abs_of_pos (hHz ▸ mul_pos hpow (hc_pos.trans_le hHu))]; dsimp only [G]; nlinarith
    refine ⟨G, 1 / 2, by norm_num, hG_smooth.continuous, hG_smooth.contDiffOn,
      by simpa only [hd_eq] using (isRealHomogeneous_norm_pow m (2 * k)).const_mul (c / 4),
      ((isPlurisubharmonicOn_norm_pow_euclideanSpace m k).const_mul (c := c / 4)
        (by linarith)).congr fun _ _ ↦ by dsimp only [G]; rw [← EReal.coe_mul],
      fun z ↦ ?_, fun z hz _ ↦ hstrict z hz⟩
    by_cases hz : z = 0
    · subst hz; rw [hH_hom.map_zero (hd_eq ▸ hd_pos)]; simp [G, zero_pow (by omega : 2 * k ≠ 0)]
    · exact (hstrict z hz).le
/-- **Sharpness obstruction for harmonic complex lines.** If `P` vanishes along a nonzero complex
line `ℂ • v`, no globally PSH function `H` with `0 ≤ H 0` and `ε > 0` can satisfy
`H z ≤ P z - ε * ‖z‖ ^ (2 * k)` everywhere. -/
theorem not_exists_radial_psh_bump_of_vanish_on_line {m k : ℕ} {P : EuclideanSpace ℂ (Fin m) → ℝ}
    {v : EuclideanSpace ℂ (Fin m)} (hv : v ≠ 0) (hvan : ∀ ζ : ℂ, P (ζ • v) = 0) :
    ¬ ∃ (H : EuclideanSpace ℂ (Fin m) → ℝ) (ε : ℝ),
      0 < ε ∧ IsPlurisubharmonicOn (fun z ↦ (H z : EReal)) univ ∧ 0 ≤ H 0 ∧
        ∀ z, H z ≤ P z - ε * ‖z‖ ^ (2 * k) := by
  rintro ⟨H, ε, hε_pos, hH_psh, hH0, hle⟩
  have hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      (H (0 + circleMap 0 1 θ • v) : EReal) ≤ (-(ε * ‖v‖ ^ (2 * k)) : ℝ) := fun θ _ ↦ by
    rw [EReal.coe_le_coe_iff, zero_add]
    have h := hle (circleMap 0 1 θ • v)
    rwa [hvan _, zero_sub, norm_smul, norm_circleMap_zero, abs_one, one_mul] at h
  have h0_le := EReal.coe_le_coe_iff.1
    (hH_psh.le_of_forall_circle_le (mem_univ 0) (subset_univ _) hM)
  linarith [mul_pos hε_pos (pow_pos (norm_pos_iff.mpr hv) (2 * k))]
/-- Plurisubharmonicity of $(z_0, z_1) \mapsto \|z_0\|^{2k}$ on $\mathbb{C}^2$. -/
theorem isPlurisubharmonicOn_coordZeroPow (k : ℕ) : IsPlurisubharmonicOn
    (fun z : EuclideanSpace ℂ (Fin 2) ↦ ((‖z.ofLp 0‖ ^ (2 * k) : ℝ) : EReal)) univ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using isPlurisubharmonicOn_coe_const (V := EuclideanSpace ℂ (Fin 2)) 1 univ
  · exact (isPlurisubharmonicOn_norm_rpow (V := EuclideanSpace ℂ (Fin 2)) isOpen_univ
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable.differentiableOn
      (p := ((2 * k : ℕ) : ℝ)) (by positivity)).congr fun _ _ ↦ by
        simp only [Real.rpow_natCast]; rfl
private lemma single_one_ne_zero : (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2)) ≠ 0 :=
  fun h0 ↦ by have h1 := congrArg (fun x ↦ x.ofLp 1) h0; simp at h1
/-- Harmonicity of $(z_0, z_1) \mapsto \|z_0\|^{2k}$ ($k \ge 1$) along the $z_1$-axis. -/
theorem isHarmonicOnComplexLine_coordZeroPow {k : ℕ} (hk : 1 ≤ k) :
    IsHarmonicOnComplexLine 2 (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z.ofLp 0‖ ^ (2 * k))
      (EuclideanSpace.single 1 1) := by
  have h0_val : ∀ ζ : ℂ, ‖(ζ • (EuclideanSpace.single 1 1 : EuclideanSpace ℂ (Fin 2))).ofLp 0‖ ^
      (2 * k) = 0 := fun _ ↦ by simp [zero_pow (by omega : 2 * k ≠ 0)]
  exact ⟨single_one_ne_zero,
    (isPlurisubharmonicOn_coe_const (V := ℂ) 0 univ).congr fun ζ _ ↦ by dsimp only; rw [h0_val ζ],
    (isPlurisubharmonicOn_coe_const (V := ℂ) 0 univ).congr fun ζ _ ↦ by
      dsimp only; rw [h0_val ζ]; simp⟩
/-- Concrete $\mathbb{C}^2$ harmonic-line counterexample: $(z_0, z_1) \mapsto \|z_0\|^{2k}$
($k \ge 1$) admits no homogeneous plurisubharmonic radial bump on $\mathbb{C}^2$. -/
theorem not_exists_radial_psh_bump_coordZeroPow {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ (H : EuclideanSpace ℂ (Fin 2) → ℝ) (ε : ℝ), 0 < ε ∧
      IsPlurisubharmonicOn (fun z ↦ (H z : EReal)) univ ∧ IsRealHomogeneous 2 (2 * k : ℝ) H ∧
        ∀ z, H z ≤ ‖z.ofLp 0‖ ^ (2 * k) - ε * ‖z‖ ^ (2 * k) := by
  rintro ⟨H, ε, hε, hH_psh, hH_hom, hle⟩
  exact not_exists_radial_psh_bump_of_vanish_on_line single_one_ne_zero
    (fun _ ↦ by simp [zero_pow (by omega : 2 * k ≠ 0)])
    ⟨H, ε, hε, hH_psh, (hH_hom.map_zero (by positivity)).symm.le, hle⟩
end HomogeneousModels

/-! ### Sheared Newton–Puiseux coordinate maps and Galois branched pushforwards -/

section ShearedPuiseuxMaps

/-- Complex-linear shear equivalence `(u, v) ↦ (u + τ * v, v)` with inverse `shearCLM (-τ)`. -/
noncomputable def shearCLM (τ : ℂ) :
    EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun uv := WithLp.toLp 2 ![uv.ofLp 0 + τ * uv.ofLp 1, uv.ofLp 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_add]; ring
  invFun uv := WithLp.toLp 2 ![uv.ofLp 0 + (-τ) * uv.ofLp 1, uv.ofLp 1]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
/-- Explicit unfolding of `Complex.shearCLM`. -/
theorem shearCLM_def (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    shearCLM τ uv = WithLp.toLp 2 ![uv.ofLp 0 + τ * uv.ofLp 1, uv.ofLp 1] := rfl
/-- First coordinate of `Complex.shearCLM τ uv`. -/
@[simp, grind =] theorem shearCLM_ofLp_zero (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    (shearCLM τ uv).ofLp 0 = uv.ofLp 0 + τ * uv.ofLp 1 := rfl
/-- Second coordinate of `Complex.shearCLM τ uv`. -/
@[simp, grind =] theorem shearCLM_ofLp_one (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    (shearCLM τ uv).ofLp 1 = uv.ofLp 1 := rfl
/-- The inverse of `Complex.shearCLM τ` is `Complex.shearCLM (-τ)`. -/
@[simp, grind =] theorem shearCLM_symm (τ : ℂ) : (shearCLM τ).symm = shearCLM (-τ) := by
  ext uv i; fin_cases i <;> rfl
/-- Right cancellation `shearCLM τ (shearCLM (-τ) uv) = uv`. -/
@[simp, grind =] theorem shearCLM_neg_comp (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    shearCLM τ (shearCLM (-τ) uv) = uv := by ext i; fin_cases i <;> simp
/-- Left cancellation `shearCLM (-τ) (shearCLM τ uv) = uv`. -/
@[simp, grind =] theorem shearCLM_comp_neg (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    shearCLM (-τ) (shearCLM τ uv) = uv := by ext i; fin_cases i <;> simp
/-- Coordinatewise monomial power map `(u, v) ↦ (u ^ a 0, v ^ a 1)`. -/
def monomialPowerMap (a : Fin 2 → ℕ) (uv : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ uv.ofLp i ^ a i
/-- Explicit unfolding of `Complex.monomialPowerMap`. -/
theorem monomialPowerMap_def (a : Fin 2 → ℕ) (uv : EuclideanSpace ℂ (Fin 2)) :
    monomialPowerMap a uv = WithLp.toLp 2 (fun i ↦ uv.ofLp i ^ a i) := rfl
/-- Coordinatewise evaluation of `Complex.monomialPowerMap`. -/
@[simp, grind =] theorem monomialPowerMap_ofLp (a : Fin 2 → ℕ) (uv : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) : (monomialPowerMap a uv).ofLp i = uv.ofLp i ^ a i := rfl
/-- `monomialPowerMap a` is continuous on $\mathbb{C}^2$. -/
theorem continuous_monomialPowerMap (a : Fin 2 → ℕ) : Continuous (monomialPowerMap a) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.pow (a i))
/-- Principal-branch coordinatewise `(a i)`-th root right-inverse section of `monomialPowerMap a`.
-/
noncomputable def monomialRootSection (a : Fin 2 → ℕ) (uv : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦
  if uv.ofLp i = 0 then 0 else Complex.exp (Complex.log (uv.ofLp i) / (a i : ℂ))
/-- Explicit unfolding of `Complex.monomialRootSection`. -/
theorem monomialRootSection_def (a : Fin 2 → ℕ) (uv : EuclideanSpace ℂ (Fin 2)) :
    monomialRootSection a uv = WithLp.toLp 2 (fun i ↦
      if uv.ofLp i = 0 then 0 else Complex.exp (Complex.log (uv.ofLp i) / (a i : ℂ))) := rfl
/-- Coordinatewise evaluation of `Complex.monomialRootSection`. -/
@[simp, grind =] theorem monomialRootSection_ofLp (a : Fin 2 → ℕ) (uv : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) : (monomialRootSection a uv).ofLp i =
      if uv.ofLp i = 0 then 0 else Complex.exp (Complex.log (uv.ofLp i) / (a i : ℂ)) := rfl
/-- When `∀ i, 0 < a i`, `monomialRootSection a` is a right inverse of `monomialPowerMap a`. -/
theorem monomialPowerMap_monomialRootSection {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    (uv : EuclideanSpace ℂ (Fin 2)) : monomialPowerMap a (monomialRootSection a uv) = uv := by
  ext i; rw [monomialPowerMap_ofLp, monomialRootSection_ofLp]
  by_cases hi : uv.ofLp i = 0
  · simp [hi, zero_pow (ha i).ne']
  · simp only [hi, ↓reduceIte, ← exp_natCast_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (ha i).ne'), Complex.exp_log hi]
/-- Sheared Newton–Puiseux coordinate map `(u, v) ↦ (u ^ k + τ * v ^ l, v ^ l)`. -/
noncomputable def fsCoordMap (k l : ℕ) (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) := shearCLM τ (monomialPowerMap ![k, l] uv)
/-- Explicit unfolding of `Complex.fsCoordMap`. -/
theorem fsCoordMap_def (k l : ℕ) (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    fsCoordMap k l τ uv = shearCLM τ (monomialPowerMap ![k, l] uv) := rfl
/-- First coordinate of `Complex.fsCoordMap k l τ uv`. -/
@[simp, grind =] theorem fsCoordMap_ofLp_zero (k l : ℕ) (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    (fsCoordMap k l τ uv).ofLp 0 = uv.ofLp 0 ^ k + τ * uv.ofLp 1 ^ l := rfl
/-- Second coordinate of `Complex.fsCoordMap k l τ uv`. -/
@[simp, grind =] theorem fsCoordMap_ofLp_one (k l : ℕ) (τ : ℂ) (uv : EuclideanSpace ℂ (Fin 2)) :
    (fsCoordMap k l τ uv).ofLp 1 = uv.ofLp 1 ^ l := rfl
/-- Coordinatewise root-of-unity deck-group action rotating coordinate `i` by
`exp (2 * π * I * (α i).val / a i)`. -/
noncomputable def galoisAct (a : Fin 2 → ℕ) (α : (i : Fin 2) → ZMod (a i))
    (uv : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦
  Complex.exp (2 * Real.pi * I * ((α i).val : ℂ) / (a i : ℂ)) * uv.ofLp i
/-- Explicit unfolding of `Complex.galoisAct`. -/
theorem galoisAct_def (a : Fin 2 → ℕ) (α : (i : Fin 2) → ZMod (a i))
    (uv : EuclideanSpace ℂ (Fin 2)) : galoisAct a α uv = WithLp.toLp 2 (fun i ↦
      Complex.exp (2 * Real.pi * I * ((α i).val : ℂ) / (a i : ℂ)) * uv.ofLp i) := rfl
/-- Coordinatewise evaluation of `Complex.galoisAct`. -/
@[simp, grind =] theorem galoisAct_ofLp (a : Fin 2 → ℕ) (α : (i : Fin 2) → ZMod (a i))
    (uv : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) : (galoisAct a α uv).ofLp i =
      Complex.exp (2 * Real.pi * I * ((α i).val : ℂ) / (a i : ℂ)) * uv.ofLp i := rfl
/-- The identity deck element `0` acts trivially under `Complex.galoisAct`. -/
@[simp, grind =] theorem galoisAct_zero (a : Fin 2 → ℕ) (uv : EuclideanSpace ℂ (Fin 2)) :
    galoisAct a 0 uv = uv := by ext i; simp
private noncomputable def galoisActCLM (a : Fin 2 → ℕ) (α : (i : Fin 2) → ZMod (a i)) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := galoisAct a α
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] }
    1 (fun uv ↦ by
      change ‖galoisAct a α uv‖ ≤ 1 * ‖uv‖; rw [one_mul]
      have hnorm : ‖galoisAct a α uv‖ ^ 2 = ‖uv‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [galoisAct_ofLp, norm_mul,
          show (2 * Real.pi * I * ((α i).val : ℂ) / (a i : ℂ)) =
            ((2 * Real.pi * ((α i).val : ℝ) / (a i : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      nlinarith [norm_nonneg (galoisAct a α uv), norm_nonneg uv])
/-- Deck-group homomorphism law `galoisAct a (α + β) uv = galoisAct a α (galoisAct a β uv)`. -/
theorem galoisAct_add {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    (α β : (i : Fin 2) → ZMod (a i)) (uv : EuclideanSpace ℂ (Fin 2)) :
    galoisAct a (α + β) uv = galoisAct a α (galoisAct a β uv) := by
  ext i; have : NeZero (a i) := ⟨(ha i).ne'⟩
  have hne : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).ne'
  simp only [galoisAct_ofLp, Pi.add_apply, ← mul_assoc, ← Complex.exp_add]; congr 1
  set q : ℕ := ((α i).val + (β i).val) / a i
  have h1 : ((α i + β i).val : ℂ) + (a i : ℂ) * (q : ℂ) = ((α i).val : ℂ) + ((β i).val : ℂ) := by
    exact_mod_cast (by rw [ZMod.val_add, Nat.mod_add_div] :
      (α i + β i).val + a i * q = (α i).val + (β i).val)
  rw [show 2 * ↑Real.pi * I * ↑(α i + β i).val / ↑(a i) =
      (2 * ↑Real.pi * I * ↑(α i).val / ↑(a i) + 2 * ↑Real.pi * I * ↑(β i).val / ↑(a i)) +
        ((-(q : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * I) by
    rw [Int.cast_neg, Int.cast_natCast]; field_simp [hne]
    rw [show ((α i + β i).val : ℂ) = ((α i).val : ℂ) + ((β i).val : ℂ) - (a i : ℂ) * (q : ℂ) by
      linear_combination h1]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- `monomialPowerMap a` is invariant under `galoisAct a`. -/
theorem monomialPowerMap_galoisAct {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    (α : (i : Fin 2) → ZMod (a i)) (uv : EuclideanSpace ℂ (Fin 2)) :
    monomialPowerMap a (galoisAct a α uv) = monomialPowerMap a uv := by
  ext i; have hne : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).ne'
  rw [monomialPowerMap_ofLp, galoisAct_ofLp, mul_pow, ← exp_natCast_mul, monomialPowerMap_ofLp,
    show (a i : ℂ) * (2 * Real.pi * I * ((α i).val : ℂ) / (a i : ℂ)) =
      ((α i).val : ℕ) * (2 * Real.pi * I) by field_simp [hne],
    Complex.exp_nat_mul_two_pi_mul_I, one_mul]
/-- Transitivity of `galoisAct a` on every fiber of `monomialPowerMap a`. -/
theorem exists_galoisAct_eq_of_monomialPowerMap_eq {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    {u v : EuclideanSpace ℂ (Fin 2)} (huv : monomialPowerMap a u = monomialPowerMap a v) :
    ∃ α : (i : Fin 2) → ZMod (a i), galoisAct a α u = v := by
  have hcoord : ∀ i : Fin 2, ∃ αi : ZMod (a i),
      Complex.exp (2 * Real.pi * I * (αi.val : ℂ) / (a i : ℂ)) * u.ofLp i = v.ofLp i := fun i ↦ by
    have : NeZero (a i) := ⟨(ha i).ne'⟩
    have hpow : u.ofLp i ^ a i = v.ofLp i ^ a i := congrArg (fun x ↦ x.ofLp i) huv
    by_cases hu : u.ofLp i = 0
    · rw [hu, zero_pow (ha i).ne'] at hpow
      exact ⟨0, by simp [hu, eq_zero_of_pow_eq_zero hpow.symm]⟩
    · set ζ : ℂ := v.ofLp i / u.ofLp i
      have hζ_pow : ζ ^ a i = 1 := by rw [div_pow, ← hpow, div_self (pow_ne_zero (a i) hu)]
      have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (ha i).ne'] at hζ_pow; exact zero_ne_one hζ_pow
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp
        (by rw [exp_natCast_mul, Complex.exp_log hζ_ne, hζ_pow] :
          Complex.exp (a i * Complex.log ζ) = 1)
      let αi : ZMod (a i) := (k : ZMod (a i))
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k (αi.val : ℤ) (a i)).mp
        (by simp [αi] : (k : ZMod (a i)) = ((αi.val : ℤ) : ZMod (a i)))
      have hcast : ((αi.val : ℂ) - (k : ℂ)) = (a i : ℂ) * (m : ℂ) := by exact_mod_cast hm
      exact ⟨αi, by
        rw [show 2 * Real.pi * I * (αi.val : ℂ) / (a i : ℂ) =
            Complex.log ζ + (m : ℂ) * (2 * Real.pi * I) by
          field_simp [Nat.cast_ne_zero.mpr (ha i).ne']
          linear_combination (2 * (Real.pi : ℂ) * I) * hcast - hk,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hζ_ne,
          div_mul_cancel₀ _ hu]⟩
  choose α hα using hcoord; exact ⟨α, by ext i; exact hα i⟩
/-- Galois average of `f` over `∏ i, ZMod (a i)` when `∀ i, 0 < a i` (and `0` otherwise). -/
noncomputable def galoisAverage (a : Fin 2 → ℕ) (f : EuclideanSpace ℂ (Fin 2) → ℝ)
    (uv : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  if h : ∀ i, 0 < a i then
    have : ∀ i, NeZero (a i) := fun i ↦ ⟨(h i).ne'⟩
    ((a 0 * a 1 : ℕ) : ℝ)⁻¹ * ∑ α : (i : Fin 2) → ZMod (a i), f (galoisAct a α uv)
  else 0
/-- Explicit unfolding of `Complex.galoisAverage`. -/
theorem galoisAverage_def (a : Fin 2 → ℕ) (f : EuclideanSpace ℂ (Fin 2) → ℝ)
    (uv : EuclideanSpace ℂ (Fin 2)) : galoisAverage a f uv = if h : ∀ i, 0 < a i then
      have : ∀ i, NeZero (a i) := fun i ↦ ⟨(h i).ne'⟩
      ((a 0 * a 1 : ℕ) : ℝ)⁻¹ * ∑ α : (i : Fin 2) → ZMod (a i), f (galoisAct a α uv) else 0 := rfl
/-- Evaluation formula for `galoisAverage` under `∀ i, 0 < a i`. -/
theorem galoisAverage_apply {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    (f : EuclideanSpace ℂ (Fin 2) → ℝ) (uv : EuclideanSpace ℂ (Fin 2)) :
    have : ∀ i, NeZero (a i) := fun i ↦ ⟨(ha i).ne'⟩
    galoisAverage a f uv =
      ((a 0 * a 1 : ℕ) : ℝ)⁻¹ * ∑ α : (i : Fin 2) → ZMod (a i), f (galoisAct a α uv) := by
  simp [galoisAverage, ha]
/-- Deck-group invariance of `galoisAverage`. -/
theorem galoisAverage_galoisAct {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    (f : EuclideanSpace ℂ (Fin 2) → ℝ) (β : (i : Fin 2) → ZMod (a i))
    (uv : EuclideanSpace ℂ (Fin 2)) :
    galoisAverage a f (galoisAct a β uv) = galoisAverage a f uv := by
  have : ∀ i, NeZero (a i) := fun i ↦ ⟨(ha i).ne'⟩
  rw [galoisAverage_apply ha, galoisAverage_apply ha]; congr 1
  exact (Finset.sum_congr rfl fun α _ ↦ by rw [← galoisAct_add ha α β uv]; rfl).trans
    (Equiv.sum_comp (Equiv.addRight β) (fun γ ↦ f (galoisAct a γ uv)))
/-- Branched pushforward of `f` along `monomialPowerMap a`. -/
noncomputable def branchedPushforward (a : Fin 2 → ℕ) (f : EuclideanSpace ℂ (Fin 2) → ℝ)
    (uv : EuclideanSpace ℂ (Fin 2)) : ℝ := galoisAverage a f (monomialRootSection a uv)
/-- Explicit unfolding of `Complex.branchedPushforward`. -/
theorem branchedPushforward_def (a : Fin 2 → ℕ) (f : EuclideanSpace ℂ (Fin 2) → ℝ)
    (uv : EuclideanSpace ℂ (Fin 2)) :
    branchedPushforward a f uv = galoisAverage a f (monomialRootSection a uv) := rfl
/-- Evaluation of `Complex.branchedPushforward`. -/
@[simp, grind =] theorem branchedPushforward_apply (a : Fin 2 → ℕ)
    (f : EuclideanSpace ℂ (Fin 2) → ℝ) (uv : EuclideanSpace ℂ (Fin 2)) :
    branchedPushforward a f uv = galoisAverage a f (monomialRootSection a uv) := rfl
/-- Pulling back `branchedPushforward a f` along `monomialPowerMap a` recovers
`galoisAverage a f`. -/
theorem branchedPushforward_monomialPowerMap {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    (f : EuclideanSpace ℂ (Fin 2) → ℝ) (uv : EuclideanSpace ℂ (Fin 2)) :
    branchedPushforward a f (monomialPowerMap a uv) = galoisAverage a f uv := by
  obtain ⟨β, hβ⟩ := exists_galoisAct_eq_of_monomialPowerMap_eq ha
    (monomialPowerMap_monomialRootSection ha (monomialPowerMap a uv)).symm
  rw [branchedPushforward_apply, ← hβ, galoisAverage_galoisAct ha]
/-- Sheared branched pushforward of `f` along `fsCoordMap k l τ`. -/
noncomputable def shearedBranchedPushforward (k l : ℕ) (τ : ℂ)
    (f : EuclideanSpace ℂ (Fin 2) → ℝ) (uv : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  branchedPushforward ![k, l] f (shearCLM (-τ) uv)
/-- Explicit unfolding of `Complex.shearedBranchedPushforward`. -/
theorem shearedBranchedPushforward_def (k l : ℕ) (τ : ℂ) (f : EuclideanSpace ℂ (Fin 2) → ℝ)
    (uv : EuclideanSpace ℂ (Fin 2)) :
    shearedBranchedPushforward k l τ f uv = branchedPushforward ![k, l] f (shearCLM (-τ) uv) := rfl
/-- Evaluation of `Complex.shearedBranchedPushforward`. -/
@[simp, grind =] theorem shearedBranchedPushforward_apply (k l : ℕ) (τ : ℂ)
    (f : EuclideanSpace ℂ (Fin 2) → ℝ) (uv : EuclideanSpace ℂ (Fin 2)) :
    shearedBranchedPushforward k l τ f uv = branchedPushforward ![k, l] f (shearCLM (-τ) uv) := rfl
end ShearedPuiseuxMaps

/-! ### Regularized log-plurisubharmonic functions (`IsRegLogPSH`) -/

section RegLogPSH

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
/-- `f : E → ℝ` is **regularized log-plurisubharmonic** if `f` is continuous, nonnegative, and
`z ↦ (Real.log (f z + ε) : EReal)` is plurisubharmonic on `univ` for every `ε > 0`. -/
def IsRegLogPSH (f : E → ℝ) : Prop :=
  Continuous f ∧ (∀ z, 0 ≤ f z) ∧
    ∀ ε : ℝ, 0 < ε → IsPlurisubharmonicOn (fun z ↦ (Real.log (f z + ε) : EReal)) univ
/-- Explicit unfolding of `Complex.IsRegLogPSH`. -/
theorem isRegLogPSH_def (f : E → ℝ) :
    IsRegLogPSH f = (Continuous f ∧ (∀ z, 0 ≤ f z) ∧
      ∀ ε : ℝ, 0 < ε → IsPlurisubharmonicOn (fun z ↦ (Real.log (f z + ε) : EReal)) univ) := rfl
/-- Characterization of `Complex.IsRegLogPSH`. -/
@[simp, grind =] theorem isRegLogPSH_iff {f : E → ℝ} :
    IsRegLogPSH f ↔ Continuous f ∧ (∀ z, 0 ≤ f z) ∧
      ∀ ε : ℝ, 0 < ε → IsPlurisubharmonicOn (fun z ↦ (Real.log (f z + ε) : EReal)) univ := Iff.rfl
/-- A regularized log-PSH function is continuous. -/
theorem IsRegLogPSH.continuous {f : E → ℝ} (hf : IsRegLogPSH f) : Continuous f := hf.1
/-- A regularized log-PSH function is everywhere nonnegative. -/
theorem IsRegLogPSH.nonneg {f : E → ℝ} (hf : IsRegLogPSH f) (z : E) : 0 ≤ f z := hf.2.1 z
/-- For every `ε > 0`, `z ↦ (Real.log (f z + ε) : EReal)` is plurisubharmonic on `univ`. -/
theorem IsRegLogPSH.plurisubharmonicOn_log_add_pos {f : E → ℝ} (hf : IsRegLogPSH f)
    {ε : ℝ} (hε : 0 < ε) :
    IsPlurisubharmonicOn (fun z ↦ (Real.log (f z + ε) : EReal)) univ := hf.2.2 ε hε
/-- Congruence of `IsRegLogPSH` under pointwise equality. -/
theorem IsRegLogPSH.congr {f g : E → ℝ} (hf : IsRegLogPSH f) (h : ∀ z, f z = g z) :
    IsRegLogPSH g := (funext h) ▸ hf
/-- Every nonnegative constant function is `IsRegLogPSH`. -/
theorem isRegLogPSH_const {c : ℝ} (hc : 0 ≤ c) : IsRegLogPSH (fun _ : E ↦ c) :=
  ⟨continuous_const, fun _ ↦ hc, fun ε _ ↦ isPlurisubharmonicOn_coe_const (Real.log (c + ε)) univ⟩
/-- Negative witness: constant `-1` fails `IsRegLogPSH`. -/
theorem not_isRegLogPSH_neg_one : ¬ IsRegLogPSH (fun _ : E ↦ (-1 : ℝ)) := fun h ↦ by
  linarith [h.nonneg 0]
private lemma log_sum_exp_variational_le {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) :
    p * a + q * b - (p * Real.log p + q * Real.log q) ≤ Real.log (Real.exp a + Real.exp b) := by
  set S : ℝ := Real.exp a + Real.exp b; have hS : 0 < S := by positivity
  have hterm : ∀ {x r : ℝ}, 0 < r → r * (x - Real.log r - Real.log S) ≤ Real.exp x / S - r :=
    fun {x r} hr ↦ by
      have h := Real.add_one_le_exp (x - Real.log r - Real.log S)
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log hr, Real.exp_log hS, div_div] at h
      have hc : r * (Real.exp x / (r * S) - 1) = Real.exp x / S - r := by
        field_simp [hr.ne', hS.ne']
      linarith [mul_le_mul_of_nonneg_left (by linarith : x - Real.log r - Real.log S ≤
        Real.exp x / (r * S) - 1) hr.le]
  have hsum : Real.exp a / S + Real.exp b / S = 1 := by rw [← add_div, div_self hS.ne']
  have hid : p * a + q * b - (p * Real.log p + q * Real.log q) - Real.log S =
      p * (a - Real.log p - Real.log S) + q * (b - Real.log q - Real.log S) +
        (p + q - 1) * Real.log S := by ring
  rw [hpq, sub_self, zero_mul, add_zero] at hid
  linarith [hterm hp (x := a), hterm hq (x := b)]
private lemma log_sum_exp_variational_eq (a b : ℝ) :
    let S := Real.exp a + Real.exp b; let p := Real.exp a / S; let q := Real.exp b / S
    p * a + q * b - (p * Real.log p + q * Real.log q) = Real.log S := by
  intro S p q; have hS : 0 < S := by positivity
  have hpq : p + q = 1 := by dsimp only [p, q]; rw [← add_div, div_self hS.ne']
  rw [Real.log_div (Real.exp_pos a).ne' hS.ne', Real.log_div (Real.exp_pos b).ne' hS.ne',
    Real.log_exp, Real.log_exp]; linear_combination Real.log S * hpq
private lemma convexOn_log_exp_add (ε : ℝ) (hε : 0 < ε) :
    ConvexOn ℝ univ (fun t : ℝ ↦ Real.log (Real.exp t + ε)) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  set t := α * x + β * y; set S := Real.exp t + ε; have hS : 0 < S := by positivity
  set p := Real.exp t / S; set q := ε / S
  have hpq : p + q = 1 := by dsimp only [p, q, S]; rw [← add_div, div_self hS.ne']
  have heq := log_sum_exp_variational_eq t (Real.log ε); dsimp only at heq
  have hx := log_sum_exp_variational_le (a := x) (b := Real.log ε)
    (div_pos (Real.exp_pos t) hS) (div_pos hε hS) hpq
  have hy := log_sum_exp_variational_le (a := y) (b := Real.log ε)
    (div_pos (Real.exp_pos t) hS) (div_pos hε hS) hpq
  rw [Real.exp_log hε] at heq hx hy
  have hlin : p * t + q * Real.log ε - (p * Real.log p + q * Real.log q) =
      α * (p * x + q * Real.log ε - (p * Real.log p + q * Real.log q)) +
        β * (p * y + q * Real.log ε - (p * Real.log p + q * Real.log q)) := by
    dsimp only [t]; linear_combination -(q * Real.log ε - (p * Real.log p + q * Real.log q)) * hαβ
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hx hα, mul_le_mul_of_nonneg_left hy hβ]
/-- Pointwise sums of `IsRegLogPSH` functions remain `IsRegLogPSH` (via log-sum-exp convexity). -/
theorem IsRegLogPSH.add {f g : E → ℝ} (hf : IsRegLogPSH f) (hg : IsRegLogPSH g) :
    IsRegLogPSH (fun z ↦ f z + g z) := by
  refine ⟨hf.continuous.add hg.continuous, fun z ↦ add_nonneg (hf.nonneg z) (hg.nonneg z),
    fun ε hε ↦ ?_⟩
  have hcont_sum : Continuous fun z : E ↦ Real.log (f z + g z + ε) :=
    ((hf.continuous.add hg.continuous).add continuous_const).log fun z ↦ by
      dsimp only [Pi.add_apply]; linarith [hf.nonneg z, hg.nonneg z]
  refine (isPlurisubharmonicOn_coe_iff hcont_sum.continuousOn).2 fun z _ v _ ↦ ?_
  let u : E → ℝ := fun w ↦ Real.log (f w + ε / 2); let r : E → ℝ := fun w ↦ Real.log (g w + ε / 2)
  have hexp : ∀ w : E, Real.exp (u w) + Real.exp (r w) = f w + g w + ε := fun w ↦ by
    rw [Real.exp_log (by linarith [hf.nonneg w]), Real.exp_log (by linarith [hg.nonneg w])]; ring
  set S₀ : ℝ := Real.exp (u z) + Real.exp (r z); have hS₀ : 0 < S₀ := by positivity
  set p : ℝ := Real.exp (u z) / S₀; set q : ℝ := Real.exp (r z) / S₀
  have hp : 0 < p := div_pos (Real.exp_pos _) hS₀; have hq : 0 < q := div_pos (Real.exp_pos _) hS₀
  have hpq : p + q = 1 := by dsimp only [p, q, S₀]; rw [← add_div, div_self hS₀.ne']
  set c : ℝ := p * Real.log p + q * Real.log q
  have hφ_c : Continuous fun w : E ↦ p * u w + q * r w - c :=
    ((continuous_const.mul ((hf.continuous.add continuous_const).log fun w ↦ by
      dsimp only [Pi.add_apply]; linarith [hf.nonneg w])).add
      (continuous_const.mul ((hg.continuous.add continuous_const).log fun w ↦ by
        dsimp only [Pi.add_apply]; linarith [hg.nonneg w]))).sub continuous_const
  have hφ_psh : IsPlurisubharmonicOn (fun w ↦ ((p * u w + q * r w - c : ℝ) : EReal)) univ :=
    ((((hf.plurisubharmonicOn_log_add_pos (half_pos hε)).const_mul hp.le).add
      ((hg.plurisubharmonicOn_log_add_pos (half_pos hε)).const_mul hq.le)).add
      (isPlurisubharmonicOn_coe_const (-c) univ)).congr fun w _ ↦ by
        simp only [Pi.add_apply, u, r, ← EReal.coe_mul, ← EReal.coe_add]; congr 1
  have hline : Continuous fun ζ : ℂ ↦ z + ζ • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have havg := hφ_psh.le_circleAverage hφ_c.continuousOn (mem_univ z) (v := v) (subset_univ _)
  have hmono : Real.circleAverage (fun ζ ↦ p * u (z + ζ • v) + q * r (z + ζ • v) - c) 0 1 ≤
      Real.circleAverage (fun ζ ↦ Real.log (f (z + ζ • v) + g (z + ζ • v) + ε)) 0 1 :=
    Real.circleAverage_mono (hφ_c.comp hline).continuousOn.circleIntegrable'
      (hcont_sum.comp hline).continuousOn.circleIntegrable' fun ζ _ ↦ by
        rw [← hexp]; exact log_sum_exp_variational_le hp hq hpq
  have hbase : Real.log (f z + g z + ε) = p * u z + q * r z - c := by
    rw [← hexp z]; exact (log_sum_exp_variational_eq (u z) (r z)).symm
  linarith
/-- Nonnegative scalar multiples of `IsRegLogPSH` functions remain `IsRegLogPSH`. -/
theorem IsRegLogPSH.const_mul {f : E → ℝ} (hf : IsRegLogPSH f) {c : ℝ} (hc : 0 ≤ c) :
    IsRegLogPSH (fun z ↦ c * f z) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using isRegLogPSH_const (E := E) le_rfl
  · refine ⟨continuous_const.mul hf.continuous, fun z ↦ mul_nonneg hc (hf.nonneg z), fun ε hε ↦ ?_⟩
    exact ((isPlurisubharmonicOn_coe_const (V := E) (Real.log c) univ).add
      (hf.plurisubharmonicOn_log_add_pos (div_pos hε hc_pos))).congr fun z _ ↦ by
        have hpos : 0 < f z + ε / c := by linarith [hf.nonneg z, div_pos hε hc_pos]
        rw [Pi.add_apply, ← EReal.coe_add, ← Real.log_mul hc_pos.ne' hpos.ne',
          mul_add, mul_div_cancel₀ ε hc_pos.ne']
/-- Precomposition with a continuous `ℂ`-linear map preserves `IsRegLogPSH`. -/
theorem IsRegLogPSH.comp_continuousLinearMap {f : E → ℝ} (hf : IsRegLogPSH f) (L : F →L[ℂ] E) :
    IsRegLogPSH (fun z ↦ f (L z)) :=
  ⟨hf.continuous.comp L.continuous, fun z ↦ hf.nonneg (L z), fun ε hε ↦ by
    simpa only [preimage_univ] using
      (hf.plurisubharmonicOn_log_add_pos hε).comp_continuousLinearMap L⟩
private lemma tendsto_inv_nat_add_one : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
private lemma inv_succ_le_inv (n : ℕ) : (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by
  push_cast; exact inv_anti₀ (by positivity) (by linarith)
private lemma isPlurisubharmonicOn_coe_of_antitone_tendsto {U : Set E} {u : ℕ → E → ℝ} {g : E → ℝ}
    (hpsh : ∀ n, IsPlurisubharmonicOn (fun z ↦ (u n z : EReal)) U)
    (hanti : ∀ n, ∀ z ∈ U, u (n + 1) z ≤ u n z)
    (htend : ∀ z ∈ U, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z))) :
    IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) U := by
  refine (isPlurisubharmonicOn_iInf_of_antitone hpsh
    fun n z hz ↦ EReal.coe_le_coe_iff.2 (hanti n z hz)).congr fun z hz ↦ ?_
  refine le_antisymm ?_ (le_iInf fun n ↦ EReal.coe_le_coe_iff.2 (le_of_tendsto (htend z hz)
    ((eventually_ge_atTop n).mono fun _ hk ↦
      antitone_nat_of_succ_le (f := fun m ↦ u m z) (fun m ↦ hanti m z hz) hk)))
  by_contra! hlt
  obtain ⟨r, har, hri⟩ := EReal.exists_rat_btwn_of_lt hlt
  obtain ⟨n, hn⟩ := ((htend z hz).eventually (gt_mem_nhds
    (EReal.coe_lt_coe_iff.1 (by exact_mod_cast har)))).exists
  exact ((iInf_le (fun k ↦ (u k z : EReal)) n).trans_lt (EReal.coe_lt_coe_iff.2 hn)).not_ge
    (by exact_mod_cast hri.le)
/-- Nonnegative real powers `f ^ p` (`0 ≤ p`) preserve `IsRegLogPSH`. -/
theorem IsRegLogPSH.rpow {f : E → ℝ} (hf : IsRegLogPSH f) {p : ℝ} (hp : 0 ≤ p) :
    IsRegLogPSH (fun z ↦ f z ^ p) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simpa using isRegLogPSH_const (E := E) zero_le_one
  · refine ⟨hf.continuous.rpow_const fun _ ↦ Or.inr hp, fun z ↦ Real.rpow_nonneg (hf.nonneg z) p,
      fun ε hε ↦ ?_⟩
    let χ : ℝ → ℝ := fun t ↦ Real.log (Real.exp (p * t) + ε)
    have hχ_mono : Monotone χ := fun _ _ hxy ↦ Real.log_le_log (by positivity)
      (add_le_add (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hp)) le_rfl)
    have hχ_conv : ConvexOn ℝ univ χ := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simpa only [χ, smul_eq_mul, show p * (a * x + b * y) = a * (p * x) + b * (p * y) by ring]
        using (convexOn_log_exp_add ε hε).2 (mem_univ (p * x)) (mem_univ (p * y)) ha hb hab⟩
    refine isPlurisubharmonicOn_coe_of_antitone_tendsto
      (u := fun n z ↦ Real.log ((f z + ((n : ℝ) + 1)⁻¹) ^ p + ε)) (fun n ↦ ?_) (fun n z _ ↦ ?_)
      (fun z _ ↦ (Real.continuousAt_log
        (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (hf.nonneg z) p) hε).ne').tendsto.comp
        (((by simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one :
          Tendsto (fun n : ℕ ↦ f z + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (f z))).rpow_const (Or.inr hp)).add
          tendsto_const_nhds))
    · have hδ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      exact ((hf.plurisubharmonicOn_log_add_pos hδ).comp_convexOn_monotone
        ((hf.continuous.add continuous_const).log fun z ↦ by
          dsimp only [Pi.add_apply]; linarith [hf.nonneg z]).continuousOn hχ_conv hχ_mono).2.congr
        fun z _ ↦ by
          simp only [χ, Pi.add_apply]
          rw [mul_comm p, ← Real.rpow_def_of_pos (by linarith [hf.nonneg z])]
    · have hnn : 0 ≤ f z + ((n + 1 : ℕ) + 1 : ℝ)⁻¹ := by
        linarith [hf.nonneg z, (by positivity : (0 : ℝ) < ((n + 1 : ℕ) + 1 : ℝ)⁻¹)]
      exact Real.log_le_log (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hnn p) hε)
        (add_le_add (Real.rpow_le_rpow hnn (add_le_add le_rfl (inv_succ_le_inv n)) hp) le_rfl)
/-- Natural-number powers of `IsRegLogPSH` functions remain `IsRegLogPSH`. -/
theorem IsRegLogPSH.pow {f : E → ℝ} (hf : IsRegLogPSH f) (k : ℕ) :
    IsRegLogPSH (fun z ↦ f z ^ k) :=
  (hf.rpow (Nat.cast_nonneg k)).congr fun z ↦ Real.rpow_natCast (f z) k
/-- For any holomorphic function `g : E → ℂ` and exponent `k : ℕ`, `z ↦ ‖g z‖ ^ k` satisfies
`Complex.IsRegLogPSH`. -/
theorem isRegLogPSH_norm_pow_comp {g : E → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
    IsRegLogPSH (fun z ↦ ‖g z‖ ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using isRegLogPSH_const (E := E) zero_le_one
  · refine ⟨hg.continuous.norm.pow k, fun z ↦ pow_nonneg (norm_nonneg _) k, fun ε hε ↦ ?_⟩
    have hlog_psh := (isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      hg.differentiableOn).const_mul (Nat.cast_nonneg k)
    have hχ_mono : Monotone (fun t : ℝ ↦ Real.log (Real.exp t + ε)) := fun _ _ hxy ↦
      Real.log_le_log (by positivity) (add_le_add (Real.exp_le_exp.2 hxy) le_rfl)
    refine isPlurisubharmonicOn_coe_of_antitone_tendsto
      (u := fun n z ↦ Real.log (max (‖g z‖ ^ k) (((n : ℝ) + 1)⁻¹) + ε)) (fun n ↦ ?_)
      (fun n z _ ↦ Real.log_le_log
        (add_pos_of_nonneg_of_pos ((pow_nonneg (norm_nonneg _) k).trans (le_max_left _ _)) hε)
        (add_le_add (max_le_max_left _ (inv_succ_le_inv n)) le_rfl))
      (fun z _ ↦ (Real.continuousAt_log (by positivity)).tendsto.comp (by
        have hm := (tendsto_const_nhds (x := ‖g z‖ ^ k)).max tendsto_inv_nat_add_one
        rw [max_eq_left (pow_nonneg (norm_nonneg (g z)) k)] at hm; exact hm.add tendsto_const_nhds))
    have hδ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hmax_eq : ∀ z : E, max (((k : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖g z‖))
        (Real.log (((n : ℝ) + 1)⁻¹) : EReal) =
        (Real.log (max (‖g z‖ ^ k) (((n : ℝ) + 1)⁻¹)) : EReal) := fun z ↦ by
      by_cases hgz : g z = 0
      · rw [hgz, norm_zero, zero_pow hk.ne', ENNReal.ofReal_zero, ENNReal.log_zero,
          EReal.coe_mul_bot_of_pos (Nat.cast_pos.mpr hk), max_eq_right bot_le, max_eq_right hδ.le]
      · have hpos : 0 < ‖g z‖ := norm_pos_iff.mpr hgz
        rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, ← Real.log_pow,
          ← (by rcases le_total (‖g z‖ ^ k) (((n : ℝ) + 1)⁻¹) with hle | hle
                · rw [max_eq_right hle, max_eq_right (Real.log_le_log (pow_pos hpos k) hle)]
                · rw [max_eq_left hle, max_eq_left (Real.log_le_log hδ hle)] :
            max (Real.log (‖g z‖ ^ k)) (Real.log (((n : ℝ) + 1)⁻¹)) =
              Real.log (max (‖g z‖ ^ k) (((n : ℝ) + 1)⁻¹)))]
        exact (EReal.coe_strictMono.monotone.map_max).symm
    exact (((hlog_psh.max (isPlurisubharmonicOn_coe_const (V := E)
        (Real.log (((n : ℝ) + 1)⁻¹)) univ)).congr fun z _ ↦ hmax_eq z).comp_convexOn_monotone
      (((hg.continuous.norm.pow k).max continuous_const).log fun _ ↦
        (lt_of_lt_of_le hδ (le_max_right _ _)).ne').continuousOn
      (convexOn_log_exp_add ε hε) hχ_mono).2.congr fun z _ ↦ by
        dsimp only; rw [Real.exp_log (lt_of_lt_of_le hδ (le_max_right _ _))]; rfl
/-- On `EuclideanSpace ℂ (Fin m)`, every power `z ↦ ‖z‖ ^ k` (`k : ℕ`) satisfies `IsRegLogPSH`. -/
theorem isRegLogPSH_norm_pow (m k : ℕ) :
    IsRegLogPSH (fun z : EuclideanSpace ℂ (Fin m) ↦ ‖z‖ ^ k) := by
  have hsum : ∀ s : Finset (Fin m),
      IsRegLogPSH (fun z : EuclideanSpace ℂ (Fin m) ↦ ∑ i ∈ s, ‖z.ofLp i‖ ^ 2) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using isRegLogPSH_const (E := EuclideanSpace ℂ (Fin m)) le_rfl
    | @insert a s ha ih =>
      exact ((isRegLogPSH_norm_pow_comp (EuclideanSpace.proj (𝕜 := ℂ) a).differentiable 2).add
        ih).congr fun _ ↦ by rw [Finset.sum_insert ha]; rfl
  refine (((hsum Finset.univ).congr fun z ↦ (EuclideanSpace.norm_sq_eq z).symm).rpow
    (p := (k : ℝ) / 2) (by positivity)).congr fun z ↦ ?_
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
/-- On any subset `U ⊆ E` where `f` is strictly positive, `z ↦ (Real.log (f z) : EReal)` is
plurisubharmonic on `U`. -/
theorem IsRegLogPSH.plurisubharmonicOn_log_of_pos {f : E → ℝ} (hf : IsRegLogPSH f) {U : Set E}
    (hpos : ∀ z ∈ U, 0 < f z) : IsPlurisubharmonicOn (fun z ↦ (Real.log (f z) : EReal)) U :=
  isPlurisubharmonicOn_coe_of_antitone_tendsto (u := fun n z ↦ Real.log (f z + ((n : ℝ) + 1)⁻¹))
    (fun _ ↦ (hf.plurisubharmonicOn_log_add_pos (by positivity)).mono (subset_univ U))
    (fun n z hz ↦ Real.log_le_log
      (by linarith [hpos z hz, (by positivity : (0 : ℝ) < ((n + 1 : ℕ) + 1 : ℝ)⁻¹)])
      (add_le_add le_rfl (inv_succ_le_inv n)))
    (fun z hz ↦ (Real.continuousAt_log (hpos z hz).ne').tendsto.comp
      (by simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one))
end RegLogPSH

/-! ### Branched pushforward permanence of `IsRegLogPSH` -/

section BranchedPushforwardPSH

/-- Galois averaging preserves `Complex.IsRegLogPSH`. -/
theorem IsRegLogPSH.galoisAverage {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    {f : EuclideanSpace ℂ (Fin 2) → ℝ} (hf : IsRegLogPSH f) :
    IsRegLogPSH (Complex.galoisAverage a f) := by
  have : ∀ i, NeZero (a i) := fun i ↦ ⟨(ha i).ne'⟩
  have hsum : ∀ s : Finset ((i : Fin 2) → ZMod (a i)),
      IsRegLogPSH (fun uv ↦ ∑ α ∈ s, f (galoisAct a α uv)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using isRegLogPSH_const (E := EuclideanSpace ℂ (Fin 2)) le_rfl
    | @insert α s hα ih =>
      exact ((hf.comp_continuousLinearMap (galoisActCLM a α)).add ih).congr fun _ ↦ by
        rw [Finset.sum_insert hα]; rfl
  exact ((hsum Finset.univ).const_mul (c := ((a 0 * a 1 : ℕ) : ℝ)⁻¹) (by positivity)).congr
    fun uv ↦ (galoisAverage_apply ha f uv).symm
private lemma continuous_branchedPushforward {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    {f : EuclideanSpace ℂ (Fin 2) → ℝ} (hF_cont : Continuous (galoisAverage a f)) :
    Continuous (branchedPushforward a f) := by
  refine continuous_iff_seqContinuous.2 fun w w₀ hw ↦ ?_
  let u : ℕ → EuclideanSpace ℂ (Fin 2) := fun n ↦ monomialRootSection a (w n)
  have hu_pi : ∀ n, monomialPowerMap a (u n) = w n := fun n ↦
    monomialPowerMap_monomialRootSection ha (w n)
  obtain ⟨M, _, hM⟩ := (isBounded_range_of_tendsto w hw).exists_pos_norm_le
  have hM_nn : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
  have hu_bdd : ∀ n, u n ∈ closedBall (0 : EuclideanSpace ℂ (Fin 2)) (2 * max M 1) := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    have hcoord : ∀ i : Fin 2, ‖(u n).ofLp i‖ ≤ max M 1 := fun i ↦ by
      have hpow : ‖(u n).ofLp i‖ ^ a i = ‖(w n).ofLp i‖ := by
        simpa [monomialPowerMap_ofLp, norm_pow] using congrArg (fun x ↦ ‖x.ofLp i‖) (hu_pi n)
      have hwi : ‖(w n).ofLp i‖ ≤ max M 1 :=
        (PiLp.norm_apply_le (w n) i).trans ((hM (w n) ⟨n, rfl⟩).trans (le_max_left M 1))
      by_cases h1 : ‖(u n).ofLp i‖ ≤ 1
      · exact h1.trans (le_max_right M 1)
      · push Not at h1; exact (le_self_pow₀ h1.le (ha i).ne').trans (hpow.trans_le hwi)
    have hsq : ‖u n‖ ^ 2 ≤ (2 * max M 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [hcoord 0, hcoord 1, norm_nonneg ((u n).ofLp 0), norm_nonneg ((u n).ofLp 1)]
    nlinarith [norm_nonneg (u n)]
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨u₀, _, ψ, hψ_mono, hψ_tend⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 2))
    (2 * max M 1)).tendsto_subseq fun k ↦ hu_bdd (φ k)
  have ht2 : Tendsto (fun k ↦ monomialPowerMap a (u (φ (ψ k)))) atTop (𝓝 w₀) := by
    simp_rw [hu_pi]; exact hw.comp (hφ.comp hψ_mono.tendsto_atTop)
  have hF_eq : galoisAverage a f u₀ = branchedPushforward a f w₀ := by
    rw [← tendsto_nhds_unique (((continuous_monomialPowerMap a).tendsto u₀).comp hψ_tend) ht2,
      branchedPushforward_monomialPowerMap ha]
  exact ⟨ψ, by simpa only [Function.comp_def, hF_eq, branchedPushforward_apply] using
    (hF_cont.tendsto u₀).comp hψ_tend⟩
private lemma continuous_circleAverage_add {F : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hF : Continuous F) (v : EuclideanSpace ℂ (Fin 2)) :
    Continuous fun x : EuclideanSpace ℂ (Fin 2) ↦
      Real.circleAverage (fun ζ : ℂ ↦ F (x + ζ • v)) 0 1 := by
  simp only [Real.circleAverage_def, smul_eq_mul]
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun x θ ↦ F (x + circleMap 0 1 θ • v)) (hF.comp (continuous_fst.add
      (((continuous_circleMap 0 1).comp continuous_snd).smul continuous_const))) 0 (2 * Real.pi))
private lemma exists_contDiff_psh_approx {H : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hH_cont : Continuous H) (hH_psh : IsPlurisubharmonicOn (fun u ↦ (H u : EReal)) univ)
    {K : Set (EuclideanSpace ℂ (Fin 2))} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ G : EuclideanSpace ℂ (Fin 2) → ℝ, ContDiff ℝ 2 G ∧
      IsPlurisubharmonicOn (fun u ↦ (G u : EReal)) univ ∧ ∀ u ∈ K, |G u - H u| ≤ η := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall
    (0 : EuclideanSpace ℂ (Fin 2)) (R + 1)).uniformContinuousOn_of_continuous hH_cont.continuousOn)
    η hη
  have hrOut : 0 < min δ 1 := lt_min hδ_pos zero_lt_one
  let φ : ContDiffBump (0 : EuclideanSpace ℂ (Fin 2)) :=
    ⟨min δ 1 / 2, min δ 1, half_pos hrOut, half_lt_self hrOut⟩
  let G : EuclideanSpace ℂ (Fin 2) → ℝ :=
    (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H
  have hG_c2 : ContDiff ℝ 2 G := φ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (n := 2)) hH_cont.locallyIntegrable
  refine ⟨G, hG_c2, ?_, fun u hu ↦ by
    simpa only [Real.dist_eq] using φ.dist_normed_convolution_le (μ := volume)
      hH_cont.aestronglyMeasurable (x₀ := u) (ε := η) fun x hx ↦ by
        have h1 : ‖x - u‖ < 1 := by
          simpa [dist_eq_norm] using (mem_ball.mp hx).trans_le (min_le_right δ 1)
        have htri : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := by simpa using norm_add_le (x - u) u
        exact (hδ x (by rw [mem_closedBall_zero_iff]; linarith [hR.2 u hu]) u
          (by rw [mem_closedBall_zero_iff]; linarith [hR.2 u hu])
          ((mem_ball.mp hx).trans_le (min_le_left δ 1))).le⟩
  refine (isPlurisubharmonicOn_coe_iff hG_c2.continuous.continuousOn).2 fun u _ w _ ↦ ?_
  let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let F_int : EuclideanSpace ℂ (Fin 2) × ℝ → ℝ :=
    fun p ↦ φ.normed volume p.1 * H (u - p.1 + circleMap 0 1 p.2 • w)
  have hF_c : Continuous F_int := (φ.continuous_normed.comp continuous_fst).mul (hH_cont.comp
    ((continuous_const.sub continuous_fst).add
      (((continuous_circleMap 0 1).comp continuous_snd).smul continuous_const)))
  have hF_int : Integrable F_int (volume.prod μθ) := by
    let B : Set (EuclideanSpace ℂ (Fin 2) × ℝ) :=
      closedBall (0 : EuclideanSpace ℂ (Fin 2)) (min δ 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    refine ((integrable_indicator_iff (s := B) (isClosed_closedBall.measurableSet.prod
      measurableSet_Icc)).2 (hF_c.continuousOn.integrableOn_compact
        ((isCompact_closedBall 0 (min δ 1)).prod isCompact_Icc))).congr ?_
    filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)] with p hp2
    by_cases hmem : p ∈ B
    · simp [hmem]
    · simp only [Set.indicator_of_notMem hmem]; by_contra hne
      exact hmem ⟨ball_subset_closedBall ((φ.support_normed_eq (μ := volume)) ▸
        left_ne_zero_of_mul (Ne.symm hne)), Ioc_subset_Icc_self hp2⟩
  have hG_avg : Real.circleAverage (fun ζ : ℂ ↦ G (u + ζ • w)) 0 1 = ∫ y, φ.normed volume y *
      Real.circleAverage (fun ζ : ℂ ↦ H (u - y + ζ • w)) 0 1 ∂volume := by
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      show ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), G (u + circleMap 0 1 θ • w) =
          ∫ θ, (∫ y, F_int (y, θ) ∂volume) ∂μθ from setIntegral_congr_fun measurableSet_Ioc
        fun θ _ ↦ by
          simp only [G, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, F_int]
          congr 1; ext y; congr 2; abel,
      ← MeasureTheory.integral_integral_swap hF_int, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [F_int, Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, MeasureTheory.integral_const_mul]; ring
  rw [show G u = ∫ y, φ.normed volume y * H (u - y) ∂volume from by
    simp only [G, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul], hG_avg]
  exact MeasureTheory.integral_mono
    ((φ.continuous_normed.mul (hH_cont.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right)
    ((φ.continuous_normed.mul ((continuous_circleAverage_add hH_cont w).comp
      (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right)
    fun y ↦ mul_le_mul_of_nonneg_left (hH_psh.le_circleAverage hH_cont.continuousOn
      (mem_univ (u - y)) (subset_univ _)) (φ.nonneg_normed y)
private lemma isPlurisubharmonicOn_comp_holomorphic {H : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hH_cont : Continuous H) (hH_psh : IsPlurisubharmonicOn (fun u ↦ (H u : EReal)) univ)
    {U : Set ℂ} (hU : IsOpen U) {σ : ℂ → EuclideanSpace ℂ (Fin 2)} (hσ : DifferentiableOn ℂ σ U) :
    IsPlurisubharmonicOn (fun ζ : ℂ ↦ (H (σ ζ) : EReal)) U := by
  have hcomp_c : ContinuousOn (fun ζ ↦ H (σ ζ)) U := hH_cont.comp_continuousOn hσ.continuousOn
  refine (isPlurisubharmonicOn_coe_iff hcomp_c).2 fun ζ₀ hζ₀ w hD ↦ ?_
  suffices ∀ η : ℝ, 0 < η →
      H (σ ζ₀) ≤ Real.circleAverage (fun ζ ↦ H (σ (ζ₀ + ζ • w))) 0 1 + 2 * η by
    by_contra! hlt
    linarith [this ((H (σ ζ₀) - Real.circleAverage (fun ζ ↦ H (σ (ζ₀ + ζ • w))) 0 1) / 4)
      (by linarith)]
  intro η hη
  obtain ⟨G, hG_c2, hG_psh, hG_approx⟩ := exists_contDiff_psh_approx hH_cont hH_psh
    (((isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)).image_of_continuousOn
      (hσ.continuousOn.mono hD)) hη
  have hG_levi := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hG_c2.contDiffOn).1
    hG_psh
  have hσ_an : AnalyticOnNhd ℂ σ U := hσ.analyticOnNhd hU
  have hGσ_c2 : ContDiffOn ℝ 2 (G ∘ σ) U := fun ζ hζ ↦
    (hG_c2.contDiffAt.comp ζ ((hσ_an ζ hζ).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  have hG_avg := ((isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hGσ_c2).2 fun ζ hζ v ↦ by
      rw [TauCeti.leviForm_comp_apply hG_c2.contDiffAt (hσ_an ζ hζ).contDiffAt v v]
      exact hG_levi (σ ζ) (mem_univ _) (fderiv ℂ σ ζ v)).le_circleAverage hGσ_c2.continuousOn hζ₀ hD
  dsimp only [Function.comp_apply] at hG_avg
  have h0_le : H (σ ζ₀) - η ≤ G (σ ζ₀) := by linarith [(abs_le.1
    (hG_approx (σ ζ₀) ⟨ζ₀, ⟨0, mem_closedBall_self zero_le_one, by simp⟩, rfl⟩)).1]
  have hline_c : Continuous fun ζ : ℂ ↦ ζ₀ + ζ • w :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hH_ci : CircleIntegrable (fun ζ : ℂ ↦ H (σ (ζ₀ + ζ • w))) 0 1 := (hcomp_c.comp
    hline_c.continuousOn fun ζ hζ ↦ hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩
    ).circleIntegrable'
  have havg_le : Real.circleAverage (fun ζ ↦ G (σ (ζ₀ + ζ • w))) 0 1 ≤
      Real.circleAverage (fun ζ ↦ H (σ (ζ₀ + ζ • w))) 0 1 + η := by
    rw [← Real.circleAverage_const η (0 : ℂ) 1,
      ← Real.circleAverage_fun_add hH_ci (circleIntegrable_const η 0 1)]
    exact Real.circleAverage_mono ((hGσ_c2.continuousOn.comp hline_c.continuousOn
        fun ζ hζ ↦ hD ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩).circleIntegrable')
      (hH_ci.add (circleIntegrable_const η 0 1)) fun ζ hζ ↦ by linarith [(abs_le.1 (hG_approx _
        ⟨ζ₀ + ζ • w, ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩, rfl⟩)).2]
  linarith
private lemma tendsto_ofReal_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_nat_add_one
private lemma subharmonic_zero_of_continuous_punctured {φ : ℂ → ℝ} (hφ_cont : Continuous φ)
    (p : Fin 2 → ℂ) (hφ_psh : IsPlurisubharmonicOn (fun ζ ↦ (φ ζ : EReal))
      (ball (0 : ℂ) 1 \ ({p 0, p 1} : Set ℂ))) : φ 0 ≤ Real.circleAverage φ 0 1 := by
  classical
  have hg_abs : ContinuousOn φ (sphere (0 : ℂ) |(1 : ℝ)|) := by simpa using hφ_cont.continuousOn
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral φ 0 1) φ
  have hPb : ∀ ζ ∈ ball (0 : ℂ) 1, P ζ = TauCeti.planarPoissonIntegral φ 0 1 ζ :=
    fun _ hζ ↦ piecewise_eq_of_mem _ _ _ hζ
  have hPs : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = φ ζ := fun _ hζ ↦ piecewise_eq_of_notMem _ _ _ (by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact lt_irrefl 1)
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (ball (0 : ℂ) 1) := fun ζ hζ ↦
    (InnerProductSpace.harmonicAt_congr_nhds (by
      filter_upwards [isOpen_ball.mem_nhds hζ] with w hw using hPb w hw)).2
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable' ζ (by
        simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
        exact (mem_ball_zero_iff.1 hζ).ne))
  have hP_cont : ContinuousOn P (closedBall (0 : ℂ) 1) := fun ζ hζ ↦ by
    by_cases hζb : ζ ∈ ball (0 : ℂ) 1
    · exact (hP_harm ζ hζb).1.continuousAt.continuousWithinAt
    · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by simpa using hζs)
      simp only [abs_one] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun w hw ↦ (hPb w hw).symm
        ))).sup (hφ_cont.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  have hP0 : P 0 = Real.circleAverage φ 0 1 := by
    rw [hPb 0 (mem_ball_self zero_lt_one), TauCeti.planarPoissonIntegral_def]
    exact Real.circleAverage_congr_sphere fun ζ hζ ↦ by
      simp [poissonKernel_def, show ‖ζ‖ = 1 by simpa using hζ]
  have hnegP_psh := isPlurisubharmonicOn_neg_of_harmonicOnNhd isOpen_ball hP_harm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hφ_cont.continuousOn.sub hP_cont)
  let c : Fin 2 → ℝ := fun i ↦ max (Real.log (1 + ‖p i‖)) 0
  have hle_punct : ∀ ζ₀ ∈ ball (0 : ℂ) 1 \ ({p 0, p 1} : Set ℂ), φ ζ₀ ≤ P ζ₀ := by
    intro ζ₀ ⟨hζ₀_ball, hζ₀_notS⟩
    have hne : ∀ i : Fin 2, ζ₀ ≠ p i := fun i h ↦
      hζ₀_notS (by fin_cases i <;> [exact Or.inl h; exact Or.inr h])
    have hη_bound : ∀ η : ℝ, 0 < η →
        φ ζ₀ - P ζ₀ + η * (Real.log ‖ζ₀ - p 0‖ + Real.log ‖ζ₀ - p 1‖ - (c 0 + c 1)) ≤ 0 := by
      intro η hη
      let r : ℝ := min (Real.exp (-((max M 0 + 1) / η))) (min (‖ζ₀ - p 0‖ / 2) (‖ζ₀ - p 1‖ / 2))
      have hr_pos : 0 < r := lt_min (Real.exp_pos _) (lt_min
        (half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne 0))))
        (half_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne 1)))))
      let K : Set ℂ := closedBall (0 : ℂ) 1 \ (ball (p 0) r ∪ ball (p 1) r)
      have hK_comp : IsCompact K :=
        (isCompact_closedBall (0 : ℂ) 1).diff (isOpen_ball.union isOpen_ball)
      have hK_ne : ∀ z ∈ K, ∀ i : Fin 2, z ≠ p i := fun z hz i h ↦ hz.2 (by
        fin_cases i <;> [exact Or.inl (h ▸ mem_ball_self hr_pos);
          exact Or.inr (h ▸ mem_ball_self hr_pos)])
      have hζ₀_K : ζ₀ ∈ K := ⟨ball_subset_closedBall hζ₀_ball, fun h ↦ h.elim
        (fun h0 ↦ by
          have : r ≤ ‖ζ₀ - p 0‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          rw [mem_ball, dist_eq_norm] at h0; linarith [norm_pos_iff.2 (sub_ne_zero.2 (hne 0))])
        (fun h1 ↦ by
          have : r ≤ ‖ζ₀ - p 1‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
          rw [mem_ball, dist_eq_norm] at h1; linarith [norm_pos_iff.2 (sub_ne_zero.2 (hne 1))])⟩
      have hK_int : interior K ⊆ ball (0 : ℂ) 1 \ ({p 0, p 1} : Set ℂ) := fun z hz ↦
        ⟨by have h1 := interior_mono (sdiff_subset : K ⊆ closedBall (0 : ℂ) 1)
            rw [interior_closedBall (0 : ℂ) one_ne_zero] at h1; exact h1 hz,
         fun hmem ↦ hmem.elim (hK_ne _ (interior_subset hz) 0) (hK_ne _ (interior_subset hz) 1)⟩
      let v : ℂ → ℝ := fun ζ ↦
        φ ζ - P ζ + η * (Real.log ‖ζ - p 0‖ + Real.log ‖ζ - p 1‖ - (c 0 + c 1))
      have hv_cont : ContinuousOn v K :=
        ((hφ_cont.continuousOn.sub hP_cont).mono sdiff_subset).add (continuousOn_const.mul
          ((((continuous_id.sub continuous_const).norm.continuousOn.log
            fun z hz ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 (hK_ne z hz 0))).add
            ((continuous_id.sub continuous_const).norm.continuousOn.log
              fun z hz ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 (hK_ne z hz 1)))).sub
            continuousOn_const))
      have hv_psh : IsPlurisubharmonicOn (fun ζ ↦ (v ζ : EReal)) (interior K) := by
        have hlogp : ∀ i : Fin 2, IsPlurisubharmonicOn
            (fun z : ℂ ↦ (η : EReal) * ENNReal.log (ENNReal.ofReal ‖z - p i‖)) (interior K) :=
          fun i ↦ (((isPlurisubharmonicOn_log_ofReal_norm isOpen_univ (differentiable_id.sub
            (differentiable_const (p i))).differentiableOn).const_mul hη.le).mono
            (subset_univ (interior K))).congr fun _ _ ↦ rfl
        refine ((((hφ_psh.mono hK_int).add (hnegP_psh.mono (hK_int.trans sdiff_subset))).add
          (hlogp 0)).add (hlogp 1)).add (isPlurisubharmonicOn_coe_const (-(η * (c 0 + c 1)))
          (interior K)) |>.congr fun z hz ↦ ?_
        have h0 := hK_ne z (interior_subset hz) 0; have h1 := hK_ne z (interior_subset hz) 1
        simp only [Pi.add_apply, v, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 h0)),
          ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 h1)), ← EReal.coe_neg,
          ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring
      obtain ⟨z_star, hz_fr, hz_max⟩ := hv_psh.exists_mem_frontier_forall_le hK_comp ⟨ζ₀, hζ₀_K⟩
        ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hv_cont).upperSemicontinuousOn
      have hz_K : z_star ∈ K := hK_comp.isClosed.frontier_subset hz_fr
      have hlog_le : ∀ i : Fin 2, Real.log ‖z_star - p i‖ ≤ c i := fun i ↦
        (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 (hK_ne z_star hz_K i)))
          ((norm_sub_le z_star (p i)).trans (add_le_add (mem_closedBall_zero_iff.1 hz_K.1) le_rfl))
        ).trans (le_max_left _ _)
      refine (EReal.coe_le_coe_iff.1 (hz_max ζ₀ hζ₀_K)).trans ?_
      by_cases hnorm1 : ‖z_star‖ = 1
      · dsimp only [v, id_eq]
        rw [hPs z_star (mem_sphere_zero_iff_norm.2 hnorm1), sub_self, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hη.le (by linarith [hlog_le 0, hlog_le 1])
      · have hz_ball : z_star ∈ ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz_K.1) hnorm1)
        have hnear : ∃ i : Fin 2, ‖z_star - p i‖ ≤ r := by
          by_contra! hboth; apply (hK_comp.isClosed.frontier_eq ▸ hz_fr).2
          refine mem_interior.2 ⟨ball (0 : ℂ) 1 ∩ ((closedBall (p 0) r)ᶜ ∩ (closedBall (p 1) r)ᶜ),
            fun w ⟨hwb, hw0, hw1⟩ ↦ ⟨ball_subset_closedBall hwb, fun h ↦ h.elim
              (fun hb ↦ hw0 (ball_subset_closedBall hb))
              (fun hb ↦ hw1 (ball_subset_closedBall hb))⟩,
            isOpen_ball.inter (isClosed_closedBall.isOpen_compl.inter
              isClosed_closedBall.isOpen_compl),
            ⟨hz_ball, by simpa [mem_closedBall, dist_eq_norm] using hboth 0,
              by simpa [mem_closedBall, dist_eq_norm] using hboth 1⟩⟩
        have hM_z : |φ z_star - P z_star| ≤ M := by simpa [Real.norm_eq_abs] using hM z_star hz_K.1
        have hdiff_le : φ z_star - P z_star ≤ max M 0 :=
          (le_abs_self _).trans (hM_z.trans (le_max_left M 0))
        have hlog_r : Real.log r ≤ -((max M 0 + 1) / η) :=
          (Real.log_le_log hr_pos (min_le_left _ _)).trans_eq (Real.log_exp _)
        obtain ⟨i, hi⟩ := hnear
        have hsum_le : Real.log ‖z_star - p 0‖ + Real.log ‖z_star - p 1‖ - (c 0 + c 1) ≤
            -((max M 0 + 1) / η) := by
          have hi_log : Real.log ‖z_star - p i‖ ≤ -((max M 0 + 1) / η) :=
            (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 (hK_ne z_star hz_K i))) hi).trans hlog_r
          have hc0 : 0 ≤ c 0 := le_max_right _ _; have hc1 : 0 ≤ c 1 := le_max_right _ _
          fin_cases i <;> (dsimp at hi_log; linarith [hlog_le 0, hlog_le 1])
        have hmul_eq : η * -((max M 0 + 1) / η) = -(max M 0 + 1) := by field_simp [hη.ne']
        dsimp only [v, id_eq]; linarith [mul_le_mul_of_nonneg_left hsum_le hη.le]
    by_contra! hgt
    set B := |Real.log ‖ζ₀ - p 0‖ + Real.log ‖ζ₀ - p 1‖ - (c 0 + c 1)| + 1
    have hB : 0 < B := by positivity
    have hη_pos : 0 < (φ ζ₀ - P ζ₀) / (2 * B) := div_pos (sub_pos.2 hgt) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [neg_abs_le (Real.log ‖ζ₀ - p 0‖ + Real.log ‖ζ₀ - p 1‖ - (c 0 + c 1))] :
        -B ≤ Real.log ‖ζ₀ - p 0‖ + Real.log ‖ζ₀ - p 1‖ - (c 0 + c 1)) hη_pos.le
    have h2 : (φ ζ₀ - P ζ₀) / (2 * B) * (-B) = -((φ ζ₀ - P ζ₀) / 2) := by field_simp [hB.ne']
    linarith [hη_bound _ hη_pos]
  rw [← hP0]; let seq : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hne_ev : ∀ i : Fin 2, ∀ᶠ n in atTop, seq n ≠ p i := fun i ↦ by
    by_cases h0 : p i = 0
    · exact Eventually.of_forall fun n ↦ by
        rw [h0]; simp only [seq, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]; positivity
    · exact tendsto_ofReal_inv_nat_add_one.eventually_ne (Ne.symm h0)
  have hev : ∀ᶠ n in atTop, seq n ∈ ball (0 : ℂ) 1 \ ({p 0, p 1} : Set ℂ) := by
    filter_upwards [tendsto_ofReal_inv_nat_add_one.eventually (isOpen_ball.mem_nhds
      (mem_ball_self zero_lt_one)), hne_ev 0, hne_ev 1] with n hb h0 h1 using
      ⟨hb, fun h ↦ h.elim h0 h1⟩
  exact le_of_tendsto_of_tendsto ((hφ_cont.tendsto 0).comp tendsto_ofReal_inv_nat_add_one)
    ((hP_cont.continuousAt (closedBall_mem_nhds 0 zero_lt_one)).tendsto.comp
      tendsto_ofReal_inv_nat_add_one) (hev.mono fun n hn ↦ hle_punct (seq n) hn)
/-- Branched pushforwards along `monomialPowerMap a` (`∀ i, 0 < a i`) preserve `IsRegLogPSH`
globally across the coordinate ramification loci `{u = 0} ∪ {v = 0}`. -/
theorem IsRegLogPSH.branchedPushforward {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    {f : EuclideanSpace ℂ (Fin 2) → ℝ} (hf : IsRegLogPSH f) :
    IsRegLogPSH (Complex.branchedPushforward a f) := by
  have hF_reg : IsRegLogPSH (Complex.galoisAverage a f) := IsRegLogPSH.galoisAverage ha hf
  have hg_cont := continuous_branchedPushforward ha hF_reg.continuous
  have hg_nn : ∀ uv, 0 ≤ Complex.branchedPushforward a f uv := fun _ ↦ hF_reg.nonneg _
  refine ⟨hg_cont, hg_nn, fun ε hε ↦ ?_⟩
  let h : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ Real.log (Complex.branchedPushforward a f z + ε)
  let H : EuclideanSpace ℂ (Fin 2) → ℝ := fun u ↦ Real.log (Complex.galoisAverage a f u + ε)
  have hh_cont : Continuous h := (hg_cont.add continuous_const).log fun z ↦ by
    dsimp only [Pi.add_apply]; linarith [hg_nn z]
  have hH_cont : Continuous H := (hF_reg.continuous.add continuous_const).log fun u ↦ by
    dsimp only [Pi.add_apply]; linarith [hF_reg.nonneg u]
  have hH_psh := hF_reg.plurisubharmonicOn_log_add_pos hε
  have hh_pi : ∀ u, h (monomialPowerMap a u) = H u := fun u ↦ by
    simp only [h, H, branchedPushforward_monomialPowerMap ha]
  refine (isPlurisubharmonicOn_coe_iff hh_cont.continuousOn).2 fun z _ v _ ↦ ?_
  have hgeneric : ∀ z' : EuclideanSpace ℂ (Fin 2), (∀ i : Fin 2, z'.ofLp i ≠ 0 ∨ v.ofLp i ≠ 0) →
      h z' ≤ Real.circleAverage (fun ζ : ℂ ↦ h (z' + ζ • v)) 0 1 := by
    intro z' hz'; classical
    let p : Fin 2 → ℂ := fun i ↦ if v.ofLp i = 0 then 2 else -(z'.ofLp i) / v.ofLp i
    have havoid : ∀ ζ : ℂ, ζ ∉ ({p 0, p 1} : Set ℂ) → ∀ i : Fin 2, (z' + ζ • v).ofLp i ≠ 0 := by
      intro ζ hζ i h0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      by_cases hvi : v.ofLp i = 0
      · rw [hvi, mul_zero, add_zero] at h0; exact (hz' i).elim (· h0) (· hvi)
      · have hζ_eq : ζ = p i := by
          dsimp only [p]; rw [ite_eq_right_iff.2 fun h ↦ absurd h hvi, eq_div_iff hvi]
          linear_combination h0
        exact hζ (by fin_cases i <;> [exact Or.inl hζ_eq; exact Or.inr hζ_eq])
    have hline_cont : Continuous fun ζ : ℂ ↦ h (z' + ζ • v) :=
      hh_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hline_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (h (z' + ζ • v) : EReal))
        (ball (0 : ℂ) 1 \ ({p 0, p 1} : Set ℂ)) := by
      refine (isPlurisubharmonicOn_coe_iff hline_cont.continuousOn).2 fun ζ₀ _ w hD ↦ ?_
      by_cases hw : w = 0
      · subst hw; simp [Real.circleAverage_const]
      · have hcb_sub : closedBall ζ₀ ‖w‖ ⊆ ball (0 : ℂ) 1 \ ({p 0, p 1} : Set ℂ) := fun ζ hζ ↦
          hD ⟨(ζ - ζ₀) / w, by
            rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 hw)]
            simpa [mem_closedBall, dist_eq_norm] using hζ,
            by dsimp only [smul_eq_mul]; rw [div_mul_cancel₀ _ hw, add_sub_cancel]⟩
        have hsum_lt1 : ‖ζ₀‖ + ‖w‖ < 1 := by
          by_cases hζ₀0 : ζ₀ = 0
          · subst hζ₀0; simpa using (hcb_sub (by simp [mem_closedBall])).1
          · let q : ℂ := ((1 + ‖w‖ / ‖ζ₀‖ : ℝ) : ℂ) * ζ₀
            have hq_mem : q ∈ closedBall ζ₀ ‖w‖ := by
              rw [mem_closedBall, dist_eq_norm, show q - ζ₀ = ((‖w‖ / ‖ζ₀‖ : ℝ) : ℂ) * ζ₀ by
                  dsimp only [q]; push_cast; ring, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (div_nonneg (norm_nonneg w) (norm_nonneg ζ₀)),
                div_mul_cancel₀ _ (norm_ne_zero_iff.2 hζ₀0)]
            have hq_norm : ‖q‖ = ‖ζ₀‖ + ‖w‖ := by
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖w‖ / ‖ζ₀‖),
                add_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hζ₀0)]
            simpa [mem_ball_zero_iff, hq_norm] using (hcb_sub hq_mem).1
        have hp_gt : ∀ i : Fin 2, ‖w‖ < ‖ζ₀ - p i‖ := fun i ↦ by
          by_contra! hle; exact (hcb_sub (by simpa [mem_closedBall, dist_eq_norm'] using hle)).2
            (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl])
        set m : ℝ := min (1 - (‖ζ₀‖ + ‖w‖)) (min (‖ζ₀ - p 0‖ - ‖w‖) (‖ζ₀ - p 1‖ - ‖w‖))
        let δ : ℝ := m / 2
        have hδ_pos : 0 < δ := half_pos (lt_min (sub_pos.2 hsum_lt1)
          (lt_min (sub_pos.2 (hp_gt 0)) (sub_pos.2 (hp_gt 1))))
        let U : Set ℂ := ball ζ₀ (‖w‖ + δ)
        have hball_sub : U ⊆ ball (0 : ℂ) 1 \ ({p 0, p 1} : Set ℂ) := fun ζ hζ ↦ by
          have hdist : ‖ζ - ζ₀‖ < ‖w‖ + δ := by simpa [U, mem_ball, dist_eq_norm] using hζ
          have hδ1 : 2 * δ ≤ 1 - (‖ζ₀‖ + ‖w‖) := by
            dsimp only [δ]; linarith [min_le_left (1 - (‖ζ₀‖ + ‖w‖))
              (min (‖ζ₀ - p 0‖ - ‖w‖) (‖ζ₀ - p 1‖ - ‖w‖))]
          have hδp : 2 * δ ≤ min (‖ζ₀ - p 0‖ - ‖w‖) (‖ζ₀ - p 1‖ - ‖w‖) := by
            dsimp only [δ]; linarith [min_le_right (1 - (‖ζ₀‖ + ‖w‖))
              (min (‖ζ₀ - p 0‖ - ‖w‖) (‖ζ₀ - p 1‖ - ‖w‖))]
          have htri : ‖ζ‖ ≤ ‖ζ - ζ₀‖ + ‖ζ₀‖ := by simpa using norm_add_le (ζ - ζ₀) ζ₀
          refine ⟨mem_ball_zero_iff.2 (by linarith), fun hmem ↦ hmem.elim
            (fun h0 ↦ by rw [h0, norm_sub_rev] at hdist; linarith [hδp.trans (min_le_left _ _)])
            (fun h1 ↦ by rw [h1, norm_sub_rev] at hdist; linarith [hδp.trans (min_le_right _ _)])⟩
        have hU_sc : IsSimplyConnected U := by
          have : ContractibleSpace U :=
            (convex_ball ζ₀ (‖w‖ + δ)).contractibleSpace ⟨ζ₀, mem_ball_self (by positivity)⟩
          exact SimplyConnectedSpace.ofContractible _
        have hroots : ∀ i : Fin 2, ∃ σi : ℂ → ℂ, DifferentiableOn ℂ σi U ∧
            EqOn (fun ζ ↦ σi ζ ^ a i) (fun ζ ↦ (z' + ζ • v).ofLp i) U := fun i ↦
          TauCeti.exists_differentiableOn_pow_eq hU_sc isOpen_ball
            ((differentiable_const (z'.ofLp i)).add
              (differentiable_id.mul (differentiable_const (v.ofLp i)))).differentiableOn
            (by rintro ⟨ζ, hζU, hζ0⟩; exact havoid ζ (hball_sub hζU).2 i hζ0) (ha i).ne'
        choose σc hσc_diff hσc_eq using hroots
        let σ : ℂ → EuclideanSpace ℂ (Fin 2) := fun ζ ↦ WithLp.toLp 2 fun i ↦ σc i ζ
        have hσ_diff : DifferentiableOn ℂ σ U := ((PiLp.continuousLinearEquiv 2 ℂ
          (fun _ : Fin 2 ↦ ℂ)).symm.differentiable).comp_differentiableOn
          (differentiableOn_pi.2 hσc_diff)
        have hD_U : (fun ζ : ℂ ↦ ζ₀ + ζ • w) '' closedBall (0 : ℂ) 1 ⊆ U := by
          rintro _ ⟨ζ, hζ, rfl⟩; rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
          linarith [mul_le_of_le_one_left (norm_nonneg w) (mem_closedBall_zero_iff.1 hζ)]
        have havg := (isPlurisubharmonicOn_comp_holomorphic hH_cont hH_psh isOpen_ball
          hσ_diff).le_circleAverage (hH_cont.comp_continuousOn hσ_diff.continuousOn)
          (mem_ball_self (by positivity)) hD_U
        dsimp only [Function.comp_apply] at havg
        have hEq_U : ∀ ζ ∈ U, H (σ ζ) = h (z' + ζ • v) := fun ζ hζU ↦ by
          rw [← hh_pi]; congr 1; ext i; rw [monomialPowerMap_ofLp]; exact hσc_eq i hζU
        rw [hEq_U ζ₀ (mem_ball_self (by positivity))] at havg
        exact havg.trans_eq (Real.circleAverage_congr_sphere fun ζ hζ ↦
          hEq_U _ (hD_U ⟨ζ, sphere_subset_closedBall (by simpa using hζ), rfl⟩))
    simpa using subharmonic_zero_of_continuous_punctured hline_cont p hline_psh
  let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let pert : ℕ → EuclideanSpace ℂ (Fin 2) := fun n ↦ z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • e1
  have hpert : Tendsto pert atTop (𝓝 z) := by
    simpa [pert] using tendsto_const_nhds.add (tendsto_ofReal_inv_nat_add_one.smul_const e1)
  have hev_nz : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 2, (pert n).ofLp i ≠ 0 ∨ v.ofLp i ≠ 0 := by
    have hcoord : ∀ i : Fin 2, ∀ᶠ n : ℕ in atTop, (pert n).ofLp i ≠ 0 := fun i ↦ by
      by_cases hzi : z.ofLp i = 0
      · exact Eventually.of_forall fun n ↦ by
          simp only [pert, e1, PiLp.add_apply, PiLp.smul_apply, hzi, zero_add, smul_eq_mul,
            mul_one, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]; positivity
      · exact (((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.tendsto z).comp hpert).eventually_ne hzi
    filter_upwards [hcoord 0, hcoord 1] with n h0 h1 i
    fin_cases i <;> [exact Or.inl h0; exact Or.inl h1]
  exact le_of_tendsto_of_tendsto ((hh_cont.tendsto z).comp hpert)
    (((continuous_circleAverage_add hh_cont v).tendsto z).comp hpert)
    (hev_nz.mono fun n hn ↦ hgeneric (pert n) hn)
/-- **Sheared branched pushforward permanence of `IsRegLogPSH`.** If `0 < k`, `0 < l`, and
`f : EuclideanSpace ℂ (Fin 2) → ℝ` satisfies `IsRegLogPSH`, then
`shearedBranchedPushforward k l τ f` satisfies `IsRegLogPSH` globally on $\mathbb{C}^2$. -/
theorem IsRegLogPSH.shearedBranchedPushforward {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (τ : ℂ)
    {f : EuclideanSpace ℂ (Fin 2) → ℝ} (hf : IsRegLogPSH f) :
    IsRegLogPSH (Complex.shearedBranchedPushforward k l τ f) := by
  have ha : ∀ i : Fin 2, 0 < (![k, l] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  exact (hf.branchedPushforward ha).comp_continuousLinearMap (shearCLM (-τ)).toContinuousLinearMap
end BranchedPushforwardPSH

end Complex
