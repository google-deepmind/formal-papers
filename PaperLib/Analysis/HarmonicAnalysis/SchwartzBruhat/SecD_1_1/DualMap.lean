module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.Fourier.PontryaginTopology
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Group.OpenSubgroup
import TauCeti.MeasureTheory.Group.SigmaCompactSupport
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.PeakFunction
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Pontryagin Duality Pairing, Contravariant Functoriality, and Analytic Helpers

Foundational algebraic, topological, and measure-theoretic API for Pontryagin duals of locally
compact abelian groups prior to the Plancherel theorem:

1. **Duality pairing** (`PontryaginDual.dualityPairing`): joint continuity on weakly locally
   compact monoids and multiplicative/inversion laws.
2. **Contravariant functoriality**: `PontryaginDual.map_continuousMonoidHom_id` and
   `PontryaginDual.mapEquiv` induced by `G ≃ₜ* H`.
3. **Canonical evaluation homomorphism**: `PontryaginDual.evalChar`, `PontryaginDual.eval`,
   `PontryaginDual.eval_naturality`, compact-discrete transport across double-dual isomorphisms,
   and pointwise Fourier transform evaluation at `eval G x` and `eval G x⁻¹`.
4. **Simultaneous `L¹ ∩ L²` approximation and local-vanishing lemmas**:
   `MeasureTheory.exists_continuous_hasCompactSupport_norm_sub_lt_l1_l2`, `L¹` and locally
   integrable local-vanishing criteria against `C_c(X, ℂ)`, and the `L¹`–`C₀` uniqueness corollary.
5. **σ-compact open subgroup support and Fourier Fubini**:
   `Integrable.exists_openSubgroup_isSigmaCompact_ae_eq_zero` and the Fubini swap identities on
   arbitrary Hausdorff LCA groups with regular measures.
6. **Concrete nontrivial witnesses**: injectivity of `PontryaginDual.eval` on `Circle`,
   `Multiplicative ℤ`, and `Multiplicative ℝ`, nontriviality of `PontryaginDual.mapEquiv` under
   circle inversion, and a joint non-vacuity witness on `Multiplicative ℝ`.

## Main declarations

* `PontryaginDual.dualityPairing`, `PontryaginDual.continuous_dualityPairing`
* `PontryaginDual.map_continuousMonoidHom_id`, `PontryaginDual.mapEquiv`,
  `PontryaginDual.mapEquiv_refl`, `PontryaginDual.mapEquiv_trans`
* `PontryaginDual.evalChar`, `PontryaginDual.eval`, `PontryaginDual.eval_naturality`
* `PontryaginDual.compactSpace_iff_discreteTopology_of_continuousMulEquiv_doubleDual`,
  `PontryaginDual.discreteTopology_iff_compactSpace_of_continuousMulEquiv_doubleDual`
* `MeasureTheory.fourierTransform_eval_apply`, `MeasureTheory.fourierTransform_eval_inv_apply`,
  `MeasureTheory.fourierTransform_eval_inv_eq_star`
* `MeasureTheory.exists_continuous_hasCompactSupport_norm_sub_lt_l1_l2`
* `MeasureTheory.ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular`,
  `MeasureTheory.ae_restrict_eq_zero_of_forall_integral_mul_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_forall_integral_mul_eq_zero_of_isSigmaCompact_support`,
  `MeasureTheory.ae_eq_of_integrable_of_c0_of_forall_integral_mul_eq`
* `MeasureTheory.Integrable.exists_openSubgroup_isSigmaCompact_ae_eq_zero`,
  `MeasureTheory.integral_fourierTransform_mul_eq_integral_mul_fourierTransform`,
  `MeasureTheory.integral_fourierTransform_mul_eq_integral_mul_fourierTransform_inv`
* `PontryaginDual.eval_circle_injective`, `PontryaginDual.eval_circle_nontrivial`,
  `PontryaginDual.eval_multiplicativeInt_injective`,
  `PontryaginDual.eval_multiplicativeReal_injective`,
  `PontryaginDual.mapEquiv_circle_inv_nontrivial`,
  `MeasureTheory.exists_nonzero_fourierTransform_fubini_multiplicativeReal`

## Source correspondence

Foundation for Pontryagin duality functoriality, double-dual evaluation, and $L^1 \cap L^2$ harmonic
analysis helpers on Hausdorff locally compact abelian groups.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal ZeroAtInfty

/-! ### Section 1: Duality pairing -/

namespace PontryaginDual

section DualityPairing

variable {G : Type*} [Monoid G] [TopologicalSpace G]

variable (G) in
/-- The canonical duality pairing `G × PontryaginDual G → Circle` sending `(g, χ)` to `χ g`. -/
def dualityPairing : G × PontryaginDual G → Circle := fun p ↦ p.2 p.1

variable (G) in
/-- Definitional unfolding of `PontryaginDual.dualityPairing`. -/
theorem dualityPairing_def : dualityPairing G = fun p ↦ p.2 p.1 := rfl

/-- Evaluation formula for `PontryaginDual.dualityPairing`. -/
@[simp, grind =]
theorem dualityPairing_apply (g : G) (χ : PontryaginDual G) :
    dualityPairing G (g, χ) = χ g := rfl

/-- Joint continuity of `PontryaginDual.dualityPairing` on a weakly locally compact topological
monoid. -/
theorem continuous_dualityPairing [WeaklyLocallyCompactSpace G] :
    Continuous (dualityPairing G) :=
  (continuous_eval (F := G →ₜ* Circle)).comp continuous_swap

/-- The duality pairing is multiplicative in the group argument. -/
theorem dualityPairing_mul_left (g₁ g₂ : G) (χ : PontryaginDual G) :
    dualityPairing G (g₁ * g₂, χ) = dualityPairing G (g₁, χ) * dualityPairing G (g₂, χ) :=
  _root_.map_mul χ g₁ g₂

/-- The duality pairing is multiplicative in the character argument. -/
theorem dualityPairing_mul_right (g : G) (χ₁ χ₂ : PontryaginDual G) :
    dualityPairing G (g, χ₁ * χ₂) = dualityPairing G (g, χ₁) * dualityPairing G (g, χ₂) := rfl

/-- The duality pairing evaluates to `1` at the identity of `G`. -/
theorem dualityPairing_one_left (χ : PontryaginDual G) : dualityPairing G (1, χ) = 1 :=
  _root_.map_one χ

/-- The duality pairing evaluates to `1` at the trivial character. -/
theorem dualityPairing_one_right (g : G) : dualityPairing G (g, 1) = 1 := rfl

/-- Inversion in the character argument inverts the duality pairing. -/
theorem dualityPairing_inv_right (g : G) (χ : PontryaginDual G) :
    dualityPairing G (g, χ⁻¹) = (dualityPairing G (g, χ))⁻¹ := rfl

end DualityPairing

section DualityPairingGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Inversion in the group argument inverts the duality pairing. -/
theorem dualityPairing_inv_left (g : G) (χ : PontryaginDual G) :
    dualityPairing G (g⁻¹, χ) = (dualityPairing G (g, χ))⁻¹ := map_inv χ g

end DualityPairingGroup

/-! ### Section 2: Contravariant functoriality -/

section Functoriality

variable {A G H K : Type*}
  [Monoid A] [TopologicalSpace A]
  [Monoid G] [TopologicalSpace G]
  [Monoid H] [TopologicalSpace H]
  [Monoid K] [TopologicalSpace K]

/-- `PontryaginDual.map` sends the identity homomorphism to the identity homomorphism. -/
theorem map_continuousMonoidHom_id :
    PontryaginDual.map (ContinuousMonoidHom.id A) =
      ContinuousMonoidHom.id (PontryaginDual A) :=
  ContinuousMonoidHom.ext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

/-- A continuous multiplicative isomorphism `e : G ≃ₜ* H` induces a contravariant continuous
multiplicative isomorphism `PontryaginDual H ≃ₜ* PontryaginDual G`. -/
def mapEquiv (e : G ≃ₜ* H) : PontryaginDual H ≃ₜ* PontryaginDual G where
  toFun := PontryaginDual.map e.toContinuousMonoidHom
  invFun := PontryaginDual.map e.symm.toContinuousMonoidHom
  left_inv χ := PontryaginDual.ext fun h ↦ by
    change χ (e (e.symm h)) = χ h
    rw [e.apply_symm_apply]
  right_inv ψ := PontryaginDual.ext fun g ↦ by
    change ψ (e.symm (e g)) = ψ g
    rw [e.symm_apply_apply]
  map_mul' := _root_.map_mul (PontryaginDual.map e.toContinuousMonoidHom)
  continuous_toFun := map_continuous (PontryaginDual.map e.toContinuousMonoidHom)
  continuous_invFun := map_continuous (PontryaginDual.map e.symm.toContinuousMonoidHom)

/-- Underlying continuous homomorphism of `PontryaginDual.mapEquiv`. -/
theorem mapEquiv_toContinuousMonoidHom (e : G ≃ₜ* H) :
    (mapEquiv e).toContinuousMonoidHom = PontryaginDual.map e.toContinuousMonoidHom := rfl

/-- Evaluation formula for `PontryaginDual.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_apply (e : G ≃ₜ* H) (χ : PontryaginDual H) (g : G) :
    mapEquiv e χ g = χ (e g) := rfl

/-- Inverse evaluation formula for `PontryaginDual.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_symm_apply (e : G ≃ₜ* H) (ψ : PontryaginDual G) (h : H) :
    (mapEquiv e).symm ψ h = ψ (e.symm h) := rfl

/-- The inverse of `PontryaginDual.mapEquiv e` is `PontryaginDual.mapEquiv e.symm`. -/
theorem mapEquiv_symm (e : G ≃ₜ* H) : (mapEquiv e).symm = mapEquiv e.symm := rfl

/-- `PontryaginDual.mapEquiv` sends the identity isomorphism to the identity isomorphism. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv (ContinuousMulEquiv.refl G) = ContinuousMulEquiv.refl (PontryaginDual G) :=
  ContinuousMulEquiv.ext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

/-- `PontryaginDual.mapEquiv` reverses composition of continuous multiplicative isomorphisms. -/
@[simp]
theorem mapEquiv_trans (e₁ : G ≃ₜ* H) (e₂ : H ≃ₜ* K) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₂).trans (mapEquiv e₁) :=
  ContinuousMulEquiv.ext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

end Functoriality

/-! ### Section 3: Canonical evaluation homomorphism into the double dual -/

section EvalChar

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- Evaluation at `g : G` as a continuous character of `PontryaginDual G`. -/
def evalChar (g : G) : PontryaginDual (PontryaginDual G) where
  toFun χ := χ g
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_eval_const (F := G →ₜ* Circle) g

/-- Definitional unfolding of `PontryaginDual.evalChar`. -/
theorem evalChar_def (g : G) (χ : PontryaginDual G) : evalChar g χ = χ g := rfl

/-- Evaluation formula for `PontryaginDual.evalChar`. -/
@[simp, grind =]
theorem evalChar_apply (g : G) (χ : PontryaginDual G) : evalChar g χ = χ g := rfl

/-- Evaluation at the identity element `1 : G` is the trivial character of `PontryaginDual G`. -/
@[simp]
theorem evalChar_one : evalChar (1 : G) = 1 :=
  PontryaginDual.ext fun χ ↦ _root_.map_one χ

/-- Evaluation is multiplicative in `g : G`. -/
@[simp]
theorem evalChar_mul (g₁ g₂ : G) : evalChar (g₁ * g₂) = evalChar g₁ * evalChar g₂ :=
  PontryaginDual.ext fun χ ↦ _root_.map_mul χ g₁ g₂

end EvalChar

section EvalCharGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Evaluation sends inverses in `G` to inverse characters in
`PontryaginDual (PontryaginDual G)`. -/
@[simp]
theorem evalChar_inv (g : G) : evalChar g⁻¹ = (evalChar g)⁻¹ :=
  PontryaginDual.ext fun χ ↦ map_inv χ g

end EvalCharGroup

section EvalHom

variable {G H : Type*}
  [Monoid G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
  [Monoid H] [TopologicalSpace H] [WeaklyLocallyCompactSpace H]

variable (G) in
/-- The canonical continuous homomorphism `G →ₜ* PontryaginDual (PontryaginDual G)` sending
`g` to evaluation `χ ↦ χ g`. -/
def eval : G →ₜ* PontryaginDual (PontryaginDual G) where
  toFun := evalChar
  map_one' := evalChar_one
  map_mul' := evalChar_mul
  continuous_toFun :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry evalChar
      (continuous_dualityPairing (G := G))

variable (G) in
/-- Definitional unfolding of `PontryaginDual.eval`. -/
theorem eval_def (g : G) : eval G g = evalChar g := rfl

/-- Evaluation formula for `PontryaginDual.eval`. -/
@[simp, grind =]
theorem eval_apply_apply (g : G) (χ : PontryaginDual G) : eval G g χ = χ g := rfl

/-- **Naturality of `PontryaginDual.eval`**: for every continuous homomorphism `φ : G →ₜ* H`, the
double dual map `PontryaginDual.map (PontryaginDual.map φ)` intertwines `eval G` and `eval H`. -/
theorem eval_naturality (φ : G →ₜ* H) :
    (PontryaginDual.map (PontryaginDual.map φ)).comp (eval G) = (eval H).comp φ :=
  ContinuousMonoidHom.ext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

end EvalHom

section CompactDiscreteTransport

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- Across a continuous multiplicative isomorphism `G ≃ₜ* PontryaginDual (PontryaginDual G)`,
`G` is compact if and only if `PontryaginDual G` is discrete. -/
theorem compactSpace_iff_discreteTopology_of_continuousMulEquiv_doubleDual
    (e : G ≃ₜ* PontryaginDual (PontryaginDual G)) :
    CompactSpace G ↔ DiscreteTopology (PontryaginDual G) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ e.symm.toHomeomorph.compactSpace⟩

/-- Across a continuous multiplicative isomorphism `G ≃ₜ* PontryaginDual (PontryaginDual G)`,
`G` is discrete if and only if `PontryaginDual G` is compact. -/
theorem discreteTopology_iff_compactSpace_of_continuousMulEquiv_doubleDual
    (e : G ≃ₜ* PontryaginDual (PontryaginDual G)) :
    DiscreteTopology G ↔ CompactSpace (PontryaginDual G) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ e.toHomeomorph.isEmbedding.discreteTopology⟩

end CompactDiscreteTransport

end PontryaginDual

/-! ### Section 4: Pointwise Fourier transform at canonical double-dual characters -/

namespace MeasureTheory

section FourierTransformEval

variable {G : Type*} [Monoid G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
  [MeasurableSpace (PontryaginDual G)]

/-- Evaluating the Fourier transform on `PontryaginDual G` at `PontryaginDual.eval G x` integrates
against the positive character `χ ↦ (χ x : ℂ)`. -/
theorem fourierTransform_eval_apply (ν : Measure (PontryaginDual G))
    (F : PontryaginDual G → ℂ) (x : G) :
    fourierTransform ν F (PontryaginDual.eval G x) = ∫ χ, F χ * (χ x : ℂ) ∂ν :=
  rfl

end FourierTransformEval

section FourierTransformEvalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
  [MeasurableSpace (PontryaginDual G)]

/-- Evaluating the Fourier transform on `PontryaginDual G` at `PontryaginDual.eval G x⁻¹`
integrates against `χ ↦ (χ x⁻¹ : ℂ)`. -/
theorem fourierTransform_eval_inv_apply (ν : Measure (PontryaginDual G))
    (F : PontryaginDual G → ℂ) (x : G) :
    fourierTransform ν F (PontryaginDual.eval G x⁻¹) = ∫ χ, F χ * (χ x⁻¹ : ℂ) ∂ν :=
  rfl

/-- Evaluating the Fourier transform on `PontryaginDual G` at `PontryaginDual.eval G x⁻¹`
integrates against the conjugated character `χ ↦ star (χ x : ℂ)`. -/
theorem fourierTransform_eval_inv_eq_star (ν : Measure (PontryaginDual G))
    (F : PontryaginDual G → ℂ) (x : G) :
    fourierTransform ν F (PontryaginDual.eval G x⁻¹) = ∫ χ, F χ * star (χ x : ℂ) ∂ν := by
  rw [fourierTransform_eval_inv_apply]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  dsimp only
  rw [map_inv, Circle.coe_inv_eq_conj, RCLike.star_def]

end FourierTransformEvalGroup

/-! ### Section 5: Simultaneous `L¹ ∩ L²` approximation and local-vanishing lemmas -/

section RadialTruncHelpers

/-- Smooth radial truncation of `z : ℂ` to the closed disk of radius `M > 0`. -/
private def radialTrunc (M : ℝ) (z : ℂ) : ℂ := ((M / max M ‖z‖ : ℝ) : ℂ) * z

private theorem radialTrunc_zero (M : ℝ) : radialTrunc M 0 = 0 := by simp [radialTrunc]

private theorem continuous_radialTrunc {M : ℝ} (hM : 0 < M) : Continuous (radialTrunc M) :=
  (Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_const.max continuous_norm) fun z ↦
      (lt_of_lt_of_le hM (le_max_left M ‖z‖)).ne')).mul continuous_id

private theorem radialTrunc_of_norm_le {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : ‖z‖ ≤ M) :
    radialTrunc M z = z := by simp [radialTrunc, max_eq_left hz, div_self hM.ne']

private theorem norm_radialTrunc_le {M : ℝ} (hM : 0 < M) (z : ℂ) : ‖radialTrunc M z‖ ≤ M := by
  rw [radialTrunc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hM.le (le_trans hM.le (le_max_left M ‖z‖))),
    div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le hM (le_max_left M ‖z‖))]
  exact mul_le_mul_of_nonneg_left (le_max_right M ‖z‖) hM.le

private theorem norm_radialTrunc_le_norm {M : ℝ} (hM : 0 < M) (z : ℂ) :
    ‖radialTrunc M z‖ ≤ ‖z‖ := by
  rw [radialTrunc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hM.le (le_trans hM.le (le_max_left M ‖z‖)))]
  exact mul_le_of_le_one_left (norm_nonneg z)
    ((div_le_one (lt_of_lt_of_le hM (le_max_left M ‖z‖))).mpr (le_max_left M ‖z‖))

private theorem norm_sub_radialTrunc_le_norm {M : ℝ} (hM : 0 < M) (z : ℂ) :
    ‖z - radialTrunc M z‖ ≤ ‖z‖ := by
  have hmax : 0 < max M ‖z‖ := lt_of_lt_of_le hM (le_max_left M ‖z‖)
  have hdiv_le : M / max M ‖z‖ ≤ 1 := (div_le_one hmax).mpr (le_max_left M ‖z‖)
  have hfac : z - radialTrunc M z = ((1 - M / max M ‖z‖ : ℝ) : ℂ) * z := by
    simp only [radialTrunc, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hdiv_le)]
  exact mul_le_of_le_one_left (norm_nonneg z)
    (by linarith [div_nonneg hM.le hmax.le])

private theorem norm_radialTrunc_sub_le {M : ℝ} (hM : 0 < M) (z w : ℂ) :
    ‖radialTrunc M z - radialTrunc M w‖ ≤ ‖z - w‖ := by
  have hsq : ∀ (a b : ℝ) (u v : ℂ), ‖(a : ℂ) * u - (b : ℂ) * v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 - 2 * a * b * (u * star v).re + b ^ 2 * ‖v‖ ^ 2 := fun a b u v ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ u v : ℂ, (u * star v).re ≤ ‖u‖ * ‖v‖ := fun u v ↦
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have huv_eq : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u * star v).re + ‖v‖ ^ 2 :=
    fun u v ↦ by simpa using hsq 1 1 u v
  have hcase : ∀ u v : ℂ, ‖u‖ ≤ M → M ≤ ‖v‖ →
      ‖radialTrunc M u - radialTrunc M v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := fun u v hu hv ↦ by
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hM hv
    have hrv : radialTrunc M v = ((M / ‖v‖ : ℝ) : ℂ) * v := by
      simp [radialTrunc, max_eq_right hv]
    rw [radialTrunc_of_norm_le hM hu, hrv]
    have hlhs : ‖u - ((M / ‖v‖ : ℝ) : ℂ) * v‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * (M / ‖v‖) * (u * star v).re + M ^ 2 := by
      have h1 := hsq 1 (M / ‖v‖) u v
      have h2 : (M / ‖v‖) ^ 2 * ‖v‖ ^ 2 = M ^ 2 := by field_simp [hvpos.ne']
      have h1_mul : ((1 : ℝ) : ℂ) * u = u := by simp
      rw [h1_mul, h2] at h1; simpa using h1
    rw [hlhs, huv_eq u v]
    have hcoef : 0 ≤ 1 - M / ‖v‖ := sub_nonneg.mpr ((div_le_one hvpos).mpr hv)
    have hprod := mul_le_mul_of_nonneg_left (hre u v) hcoef
    have hsimp : (1 - M / ‖v‖) * (‖u‖ * ‖v‖) = (‖v‖ - M) * ‖u‖ := by field_simp [hvpos.ne']
    nlinarith
  have hmain : ‖radialTrunc M z - radialTrunc M w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    by_cases hz : ‖z‖ ≤ M
    · by_cases hw : ‖w‖ ≤ M
      · rw [radialTrunc_of_norm_le hM hz, radialTrunc_of_norm_le hM hw]
      · exact hcase z w hz (le_of_not_ge hw)
    · by_cases hw : ‖w‖ ≤ M
      · rw [norm_sub_rev (radialTrunc M z), norm_sub_rev z]; exact hcase w z hw (le_of_not_ge hz)
      · have hz' : M ≤ ‖z‖ := le_of_not_ge hz; have hw' : M ≤ ‖w‖ := le_of_not_ge hw
        have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hM hz'
        have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hM hw'
        have hrz : radialTrunc M z = ((M / ‖z‖ : ℝ) : ℂ) * z := by
          simp [radialTrunc, max_eq_right hz']
        have hrw : radialTrunc M w = ((M / ‖w‖ : ℝ) : ℂ) * w := by
          simp [radialTrunc, max_eq_right hw']
        rw [hrz, hrw, hsq (M / ‖z‖) (M / ‖w‖) z w, huv_eq z w]
        have hzz : (M / ‖z‖) ^ 2 * ‖z‖ ^ 2 = M ^ 2 := by field_simp [hzpos.ne']
        have hww : (M / ‖w‖) ^ 2 * ‖w‖ ^ 2 = M ^ 2 := by field_simp [hwpos.ne']
        rw [hzz, hww]
        have hcoef : 0 ≤ 1 - (M / ‖z‖) * (M / ‖w‖) := by
          have h1 : M / ‖z‖ ≤ 1 := (div_le_one hzpos).mpr hz'
          have h2 : M / ‖w‖ ≤ 1 := (div_le_one hwpos).mpr hw'
          nlinarith [div_nonneg hM.le hzpos.le]
        have hprod := mul_le_mul_of_nonneg_left (hre z w) hcoef
        have hsimp : (1 - (M / ‖z‖) * (M / ‖w‖)) * (‖z‖ * ‖w‖) = ‖z‖ * ‖w‖ - M ^ 2 := by
          field_simp [hzpos.ne', hwpos.ne']
        nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  nlinarith [norm_nonneg (radialTrunc M z - radialTrunc M w), norm_nonneg (z - w)]

private theorem eLpNorm_two_le_ofReal_of_integral_sq_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {h : X → ℂ} (hh : MemLp h 2 μ) {r : ℝ} (hr : 0 ≤ r)
    (hint : ∫ x, ‖h x‖ ^ 2 ∂μ ≤ r ^ 2) :
    eLpNorm h 2 μ ≤ ENNReal.ofReal r := by
  have hsq : Integrable (fun x ↦ ‖h x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have heq : eLpNorm h 2 μ = (ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hh.aestronglyMeasurable]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2, ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.rpow_two, pow_two, pow_two, ENNReal.ofReal_mul (norm_nonneg _)]
  rw [heq]
  calc (ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂μ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (r ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint) (by positivity)
    _ = ENNReal.ofReal ((r ^ 2) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by positivity)
    _ = ENNReal.ofReal r := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr]

end RadialTruncHelpers

section SimultaneousApproximation

variable {X : Type*} [TopologicalSpace X] [R1Space X] [WeaklyLocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]

/-- **Simultaneous `L¹ ∩ L²` approximation by `C_c(X, ℂ)`**: on a weakly locally compact `R₁` Borel
space with regular measure `μ`, any function `f ∈ L¹(μ) ∩ L²(μ)` can be simultaneously approximated
in `L¹` and `L²` to within any `ε > 0` by a compactly supported continuous function `g : X → ℂ`. -/
theorem exists_continuous_hasCompactSupport_norm_sub_lt_l1_l2
    {f : X → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℂ, Continuous g ∧ HasCompactSupport g ∧
      (∫ x, ‖f x - g x‖ ∂μ < ε) ∧ eLpNorm (f - g) 2 μ < ENNReal.ofReal ε := by
  let F : ℕ → X → ℂ := fun n x ↦ radialTrunc ((n : ℝ) + 1) (f x)
  have hF_asm : ∀ n, AEStronglyMeasurable (F n) μ := fun n ↦
    (continuous_radialTrunc (by positivity : (0 : ℝ) < (n : ℝ) + 1)).comp_aestronglyMeasurable
      hf₁.aestronglyMeasurable
  have hF_tendsto : ∀ x, Tendsto (fun n : ℕ ↦ ‖f x - F n x‖) atTop (𝓝 0) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖f x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : ‖f x‖ ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_le (α := ℝ)).mpr hn]
    simp [F, radialTrunc_of_norm_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) hle]
  have hl1_lim : Tendsto (fun n : ℕ ↦ ∫ x, ‖f x - F n x‖ ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ := by simp
    rw [h0]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun n ↦ (hf₁.aestronglyMeasurable.sub (hF_asm n)).norm) hf₁.norm
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_radialTrunc_le_norm (by positivity) (f x)) (.of_forall hF_tendsto)
  have hl2_lim : Tendsto (fun n : ℕ ↦ ∫ x, ‖f x - F n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
      (fun n ↦ ((hf₁.aestronglyMeasurable.sub (hF_asm n)).norm).pow 2)
      ((memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).mp hf₂)
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ by simpa using (hF_tendsto x).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_radialTrunc_le_norm (by positivity) (f x)) 2
  obtain ⟨N, hN1, hN2⟩ :=
    ((hl1_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).and
      (hl2_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 3) ^ 2)))).exists
  set M : ℝ := (N : ℝ) + 1; have hM : 0 < M := by positivity
  set f₁ : X → ℂ := F N
  have hf₁_int : Integrable f₁ μ :=
    hf₁.norm.mono' (hF_asm N) (.of_forall fun x ↦ norm_radialTrunc_le_norm hM (f x))
  have hf₁_L2 : MemLp f₁ 2 μ :=
    hf₂.of_le (hF_asm N) (.of_forall fun x ↦ norm_radialTrunc_le_norm hM (f x))
  set δ : ℝ := min (ε / 3) ((ε / 3) ^ 2 / (2 * M))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hmf₁ : MemLp f₁ 1 μ := memLp_one_iff_integrable.mpr hf₁_int
  obtain ⟨g₀, hg₀_supp, hg₀_dist, hg₀_cont, hg₀_lp⟩ :=
    hmf₁.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hδ).ne'
  have hg₀_int : Integrable g₀ μ := memLp_one_iff_integrable.mp hg₀_lp
  set g : X → ℂ := fun x ↦ radialTrunc M (g₀ x)
  have hg_cont : Continuous g := (continuous_radialTrunc hM).comp hg₀_cont
  have hg_supp : HasCompactSupport g := hg₀_supp.comp_left (radialTrunc_zero M)
  have hg_int : Integrable g μ := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_L2 : MemLp g 2 μ := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hg₀_l1 : ∫ x, ‖f₁ x - g₀ x‖ ∂μ ≤ δ := by
    have h_eq : (fun x ↦ ‖f₁ x - g₀ x‖) = fun x ↦ ‖(f₁ - g₀) x‖ := rfl
    rw [h_eq, integral_norm_eq_lintegral_eNorm (hf₁_int.sub hg₀_int).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm (hf₁_int.sub hg₀_int).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hg₀_dist
  have hpt_lip : ∀ x, ‖f₁ x - g x‖ ≤ ‖f₁ x - g₀ x‖ := fun x ↦ by
    have hfix : radialTrunc M (f₁ x) = f₁ x :=
      radialTrunc_of_norm_le hM (norm_radialTrunc_le hM (f x))
    simpa only [hfix, g] using norm_radialTrunc_sub_le hM (f₁ x) (g₀ x)
  have hf₁g_l1 : ∫ x, ‖f₁ x - g x‖ ∂μ ≤ δ :=
    (integral_mono (hf₁_int.sub hg_int).norm (hf₁_int.sub hg₀_int).norm hpt_lip).trans hg₀_l1
  have hf₁g_l2_int : ∫ x, ‖f₁ x - g x‖ ^ 2 ∂μ ≤ (ε / 3) ^ 2 := by
    have hsq_int : Integrable (fun x ↦ ‖f₁ x - g x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hf₁_L2.sub hg_L2).aestronglyMeasurable).mp
        (hf₁_L2.sub hg_L2)
    calc ∫ x, ‖f₁ x - g x‖ ^ 2 ∂μ
        ≤ ∫ x, (2 * M) * ‖f₁ x - g x‖ ∂μ :=
          integral_mono hsq_int ((hf₁_int.sub hg_int).norm.const_mul (2 * M)) fun x ↦ by
            rw [sq]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            calc ‖f₁ x - g x‖ ≤ ‖f₁ x‖ + ‖g x‖ := norm_sub_le _ _
              _ ≤ M + M := add_le_add (norm_radialTrunc_le hM (f x)) (norm_radialTrunc_le hM (g₀ x))
              _ = 2 * M := by ring
      _ = (2 * M) * ∫ x, ‖f₁ x - g x‖ ∂μ := integral_const_mul _ _
      _ ≤ (2 * M) * δ := mul_le_mul_of_nonneg_left hf₁g_l1 (by positivity)
      _ ≤ (2 * M) * ((ε / 3) ^ 2 / (2 * M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (ε / 3) ^ 2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨g, hg_cont, hg_supp, ?_, ?_⟩
  · calc ∫ x, ‖f x - g x‖ ∂μ
        ≤ ∫ x, (‖f x - f₁ x‖ + ‖f₁ x - g x‖) ∂μ :=
          integral_mono (hf₁.sub hg_int).norm
            ((hf₁.sub hf₁_int).norm.add (hf₁_int.sub hg_int).norm) fun x ↦ by
              simpa [sub_add_sub_cancel] using norm_add_le (f x - f₁ x) (f₁ x - g x)
      _ = (∫ x, ‖f x - f₁ x‖ ∂μ) + ∫ x, ‖f₁ x - g x‖ ∂μ :=
          integral_add (hf₁.sub hf₁_int).norm (hf₁_int.sub hg_int).norm
      _ < ε / 3 + ε / 3 := add_lt_add_of_lt_of_le hN1 (hf₁g_l1.trans (min_le_left _ _))
      _ < ε := by linarith
  · have hsplit : f - g = (f - f₁) + (f₁ - g) := by ext x; simp
    have h1 := eLpNorm_two_le_ofReal_of_integral_sq_le (hf₂.sub hf₁_L2) (by positivity) hN2.le
    have h2 := eLpNorm_two_le_ofReal_of_integral_sq_le (hf₁_L2.sub hg_L2) (by positivity)
      hf₁g_l2_int
    calc eLpNorm (f - g) 2 μ = eLpNorm ((f - f₁) + (f₁ - g)) 2 μ := by rw [hsplit]
      _ ≤ eLpNorm (f - f₁) 2 μ + eLpNorm (f₁ - g) 2 μ := eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := add_le_add h1 h2
      _ = ENNReal.ofReal (ε / 3 + ε / 3) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

/-- **Vanishing criterion in `L¹` against `C_c(X, ℂ)`**: on a weakly locally compact `R₁` Borel
space with regular measure `μ`, an integrable function `w : X → ℂ` orthogonal to every compactly
supported continuous function vanishes `μ`-almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular
    {w : X → ℂ} (hw : Integrable w μ)
    (h : ∀ ψ : X → ℂ, Continuous ψ → HasCompactSupport ψ → ∫ x, ψ x * w x ∂μ = 0) :
    w =ᵐ[μ] 0 := by
  have hint_le : ∀ ε : ℝ, 0 < ε → ∫ x, ‖w x‖ ∂μ ≤ 2 * ε := by
    intro ε hε
    have hmw : MemLp w 1 μ := memLp_one_iff_integrable.mpr hw
    obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_lp⟩ :=
      hmw.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
        ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
    have hg_int : Integrable g μ := memLp_one_iff_integrable.mp hg_lp
    have hwg_l1 : ∫ x, ‖w x - g x‖ ∂μ ≤ ε := by
      have hwg_eq : (fun x ↦ ‖w x - g x‖) = fun x ↦ ‖(w - g) x‖ := rfl
      rw [hwg_eq, integral_norm_eq_lintegral_eNorm (hw.sub hg_int).aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm (hw.sub hg_int).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hε.le hg_dist
    let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hδ_pos : ∀ n, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
    let ψ : ℕ → X → ℂ := fun n x ↦ star (g x) / ((‖g x‖ + δ n : ℝ) : ℂ)
    have hψ_cont : ∀ n, Continuous (ψ n) := fun n ↦
      (continuous_star.comp hg_cont).div
        (Complex.continuous_ofReal.comp (hg_cont.norm.add continuous_const)) fun x ↦
        Complex.ofReal_ne_zero.mpr (by linarith [norm_nonneg (g x), hδ_pos n])
    have hψ_supp : ∀ n, HasCompactSupport (ψ n) := fun n ↦
      HasCompactSupport.of_support_subset_isCompact hg_supp fun x hx ↦
        subset_tsupport g fun h0 ↦ hx (by simp [ψ, h0])
    have hψ_norm : ∀ n x, ‖ψ n x‖ ≤ 1 := fun n x ↦ by
      rw [norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [norm_nonneg (g x), hδ_pos n])]
      exact (div_le_one (by linarith [norm_nonneg (g x), hδ_pos n])).mpr (by linarith [hδ_pos n])
    have hreal_cont : ∀ n, Continuous (fun x ↦ ‖g x‖ ^ 2 / (‖g x‖ + δ n)) := fun n ↦
      (hg_cont.norm.pow 2).div (hg_cont.norm.add continuous_const) fun x ↦ by
        change ‖g x‖ + δ n ≠ 0; linarith [norm_nonneg (g x), hδ_pos n]
    have hreal_bd : ∀ n x, ‖‖g x‖ ^ 2 / (‖g x‖ + δ n)‖ ≤ ‖g x‖ := fun n x ↦ by
      have hpos : 0 < ‖g x‖ + δ n := by linarith [norm_nonneg (g x), hδ_pos n]
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hpos.le), sq, mul_div_assoc]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hpos).mpr (by linarith [hδ_pos n]))
    have hstep : ∀ n, ∫ x, ‖g x‖ ^ 2 / (‖g x‖ + δ n) ∂μ ≤ ε := fun n ↦ by
      have hψg_int : Integrable (fun x ↦ ψ n x * g x) μ :=
        hg_int.norm.mono' ((hψ_cont n).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hψ_norm n x))
      have hψw_int : Integrable (fun x ↦ ψ n x * w x) μ :=
        hw.norm.mono' ((hψ_cont n).aestronglyMeasurable.mul hw.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hψ_norm n x))
      have hreal_int : Integrable (fun x ↦ ‖g x‖ ^ 2 / (‖g x‖ + δ n)) μ :=
        hg_int.norm.mono' (hreal_cont n).aestronglyMeasurable (.of_forall (hreal_bd n))
      have hnonneg : 0 ≤ ∫ x, ‖g x‖ ^ 2 / (‖g x‖ + δ n) ∂μ :=
        integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (by linarith [norm_nonneg (g x), hδ_pos n])
      have hval : ∫ x, ψ n x * g x ∂μ = ((∫ x, ‖g x‖ ^ 2 / (‖g x‖ + δ n) ∂μ : ℝ) : ℂ) := by
        have hmul : (fun x ↦ ψ n x * g x) = fun x ↦ ((‖g x‖ ^ 2 / (‖g x‖ + δ n) : ℝ) : ℂ) := by
          ext x; dsimp only [ψ]
          rw [div_mul_eq_mul_div, RCLike.star_def, Complex.conj_mul', Complex.ofReal_div,
            Complex.ofReal_pow]
        rw [hmul]; exact Complex.ofRealCLM.integral_comp_comm hreal_int
      have hsub : ∫ x, ψ n x * g x ∂μ = ∫ x, ψ n x * (g x - w x) ∂μ := by
        have h0 := h (ψ n) (hψ_cont n) (hψ_supp n)
        rw [← sub_zero (∫ x, ψ n x * g x ∂μ), ← h0, ← integral_sub hψg_int hψw_int]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
      calc ∫ x, ‖g x‖ ^ 2 / (‖g x‖ + δ n) ∂μ
          = ‖((∫ x, ‖g x‖ ^ 2 / (‖g x‖ + δ n) ∂μ : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
        _ = ‖∫ x, ψ n x * (g x - w x) ∂μ‖ := by rw [← hval, hsub]
        _ ≤ ∫ x, ‖ψ n x * (g x - w x)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖w x - g x‖ ∂μ :=
            integral_mono (hψg_int.sub hψw_int |>.congr (.of_forall fun x ↦ by
              dsimp only [Pi.sub_apply]; ring)).norm (hw.sub hg_int).norm fun x ↦ by
              rw [norm_mul, norm_sub_rev (g x)]
              exact mul_le_of_le_one_left (norm_nonneg _) (hψ_norm n x)
        _ ≤ ε := hwg_l1
    have hlim : Tendsto (fun n ↦ ∫ x, ‖g x‖ ^ 2 / (‖g x‖ + δ n) ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
        (fun n ↦ (hreal_cont n).aestronglyMeasurable) hg_int.norm
        (fun n ↦ .of_forall (hreal_bd n)) (.of_forall fun x ↦ ?_)
      by_cases hgx : ‖g x‖ = 0
      · simp [hgx]
      · have hδ0 : Tendsto δ atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hdiv : Tendsto (fun n ↦ ‖g x‖ ^ 2 / (‖g x‖ + δ n)) atTop
            (𝓝 (‖g x‖ ^ 2 / (‖g x‖ + 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add hδ0) (by simpa using hgx)
        have htarget : ‖g x‖ ^ 2 / (‖g x‖ + 0) = ‖g x‖ := by
          rw [add_zero, sq, mul_div_cancel_right₀ _ hgx]
        simpa only [htarget] using hdiv
    have hg_le : ∫ x, ‖g x‖ ∂μ ≤ ε := le_of_tendsto hlim (Eventually.of_forall hstep)
    calc ∫ x, ‖w x‖ ∂μ ≤ ∫ x, (‖w x - g x‖ + ‖g x‖) ∂μ :=
          integral_mono hw.norm ((hw.sub hg_int).norm.add hg_int.norm) fun x ↦ by
            simpa [sub_add_cancel] using norm_add_le (w x - g x) (g x)
      _ = (∫ x, ‖w x - g x‖ ∂μ) + ∫ x, ‖g x‖ ∂μ := integral_add (hw.sub hg_int).norm hg_int.norm
      _ ≤ ε + ε := add_le_add hwg_l1 hg_le
      _ = 2 * ε := by ring
  have hint_zero : ∫ x, ‖w x‖ ∂μ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      have hle := hint_le (ε / 2) (half_pos hε); linarith) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hae_norm : (fun x ↦ ‖w x‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hw.norm).mp hint_zero
  filter_upwards [hae_norm] with x hx; exact norm_eq_zero.mp hx

end SimultaneousApproximation

section LocalVanishing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]

/-- **Local vanishing criterion on compact sets**: if `w : X → ℂ` is locally integrable on a
locally compact Hausdorff Borel space with regular measure `μ` and orthogonal to every compactly
supported continuous function, then `w` vanishes `μ`-almost everywhere on every compact set `K`. -/
theorem ae_restrict_eq_zero_of_forall_integral_mul_eq_zero
    {w : X → ℂ} (hw : LocallyIntegrable w μ)
    (h : ∀ ψ : X → ℂ, Continuous ψ → HasCompactSupport ψ → ∫ x, ψ x * w x ∂μ = 0)
    {K : Set X} (hK : IsCompact K) :
    w =ᵐ[μ.restrict K] 0 := by
  obtain ⟨χ, hχ1, -, hχ_supp, -⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  let χC : X → ℂ := fun x ↦ (χ x : ℂ)
  have hχC_cont : Continuous χC := Complex.continuous_ofReal.comp χ.continuous
  have hχC_supp : HasCompactSupport χC := hχ_supp.comp_left Complex.ofReal_zero
  have hw'_int : Integrable (fun x ↦ χC x * w x) μ := by
    simpa only [smul_eq_mul] using hw.integrable_smul_left_of_hasCompactSupport hχC_cont hχC_supp
  have hw'_orth : ∀ ψ : X → ℂ, Continuous ψ → HasCompactSupport ψ →
      ∫ x, ψ x * (χC x * w x) ∂μ = 0 := fun ψ hψc hψs ↦ by
    simpa only [mul_assoc] using h (fun x ↦ ψ x * χC x) (hψc.mul hχC_cont) hψs.mul_right
  have hw'_zero : (fun x ↦ χC x * w x) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular hw'_int hw'_orth
  filter_upwards [ae_restrict_of_ae hw'_zero, self_mem_ae_restrict hK.isClosed.measurableSet]
    with x hx hxK
  have h1 : χC x = 1 := by simp [χC, hχ1 hxK]
  simpa [h1] using hx

/-- **Global vanishing on σ-compact support**: if `w : X → ℂ` is locally integrable, vanishes
`μ`-almost everywhere outside a σ-compact set `S`, and is orthogonal to every compactly supported
continuous function, then `w =ᵐ[μ] 0`. -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero_of_isSigmaCompact_support
    {w : X → ℂ} (hw : LocallyIntegrable w μ)
    {S : Set X} (hS : IsSigmaCompact S) (hSc : w =ᵐ[μ.restrict Sᶜ] 0)
    (h : ∀ ψ : X → ℂ, Continuous ψ → HasCompactSupport ψ → ∫ x, ψ x * w x ∂μ = 0) :
    w =ᵐ[μ] 0 := by
  obtain ⟨K, hKc, hKU⟩ := hS
  have hS_ae : w =ᵐ[μ.restrict S] 0 := by
    rw [← hKU, ae_eq_restrict_iUnion_iff]
    exact fun n ↦ ae_restrict_eq_zero_of_forall_integral_mul_eq_zero hw h (hKc n)
  exact ae_of_ae_restrict_of_ae_restrict_compl S hS_ae hSc

omit [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem isSigmaCompact_support_of_zeroAtInfty (g : C₀(X, ℂ)) :
    IsSigmaCompact (Function.support g) := by
  let K : ℕ → Set X := fun n ↦ {x : X | ((n : ℝ) + 1)⁻¹ ≤ ‖g x‖}
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨C, hCc, hCsub⟩ := Filter.mem_cocompact.mp
      (g.zero_at_infty' (Metric.ball_mem_nhds 0 hpos))
    refine hCc.of_isClosed_subset (isClosed_le continuous_const g.continuous.norm) fun x hx ↦ ?_
    by_contra hxC
    have hlt : ‖g x‖ < ((n : ℝ) + 1)⁻¹ := by
      simpa [Metric.mem_ball, dist_zero_right] using hCsub hxC
    exact not_lt_of_ge hx hlt
  have hEq : Function.support g = ⋃ n, K n := by
    ext x
    simp only [Function.mem_support, mem_iUnion, mem_ofPred_eq, K]
    refine ⟨fun hne ↦ ?_, fun ⟨_, hn⟩ ↦
      norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by positivity)) hn)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
    exact ⟨n, by simpa [one_div] using hn.le⟩
  rw [hEq]
  exact isSigmaCompact_iUnion_of_isCompact K hKc

/-- **Uniqueness of `L¹` against `C₀(X, ℂ)` via `C_c(X, ℂ)` pairings**: if `f ∈ L¹(X, μ)` and
`g ∈ C₀(X, ℂ)` have the same integral against every compactly supported continuous test function
`ψ : X → ℂ`, then `f =ᵐ[μ] g`. -/
theorem ae_eq_of_integrable_of_c0_of_forall_integral_mul_eq
    {f : X → ℂ} (hf : Integrable f μ) (g : C₀(X, ℂ))
    (h : ∀ ψ : X → ℂ, Continuous ψ → HasCompactSupport ψ →
      ∫ x, ψ x * f x ∂μ = ∫ x, ψ x * g x ∂μ) :
    f =ᵐ[μ] g := by
  obtain ⟨S₁, hS₁, hfS₁⟩ := hf.aefinStronglyMeasurable.exists_isSigmaCompact
  have hS₂ : IsSigmaCompact (Function.support g) := isSigmaCompact_support_of_zeroAtInfty g
  have hgS₂ : (g : X → ℂ) =ᵐ[μ.restrict (Function.support g)ᶜ] 0 := by
    have hsupp_eq : (Function.support (g : X → ℂ))ᶜ = {x : X | g x = 0} := by ext x; simp
    have hmeas : MeasurableSet (Function.support (g : X → ℂ))ᶜ := by
      rw [hsupp_eq]; exact (isClosed_eq g.continuous continuous_const).measurableSet
    exact (ae_restrict_iff' hmeas).mpr (.of_forall fun x hx ↦ by
      simpa [Function.mem_support] using hx)
  have hSc : (fun x ↦ f x - g x) =ᵐ[μ.restrict (S₁ ∪ Function.support g)ᶜ] 0 := by
    have hf' := ae_restrict_of_ae_restrict_of_subset
      (compl_subset_compl.mpr (Set.subset_union_left (s := S₁) (t := Function.support g))) hfS₁
    have hg' := ae_restrict_of_ae_restrict_of_subset
      (compl_subset_compl.mpr (Set.subset_union_right (s := S₁) (t := Function.support g))) hgS₂
    filter_upwards [hf', hg'] with x hfx hgx; simp [hfx, hgx]
  have hw_orth : ∀ ψ : X → ℂ, Continuous ψ → HasCompactSupport ψ →
      ∫ x, ψ x * (f x - g x) ∂μ = 0 := fun ψ hψc hψs ↦ by
    have hψf : Integrable (fun x ↦ ψ x * f x) μ := by
      simpa only [smul_eq_mul] using
        hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hψc hψs
    have hψg : Integrable (fun x ↦ ψ x * g x) μ :=
      (hψc.mul g.continuous).integrable_of_hasCompactSupport hψs.mul_right
    have heq : (fun x ↦ ψ x * (f x - g x)) = fun x ↦ ψ x * f x - ψ x * g x :=
      funext fun x ↦ mul_sub _ _ _
    rw [heq, integral_sub hψf hψg, h ψ hψc hψs, sub_self]
  have hS12 : IsSigmaCompact (S₁ ∪ Function.support g) := by
    rw [Set.union_eq_iUnion]; exact isSigmaCompact_iUnion _ fun b ↦ Bool.rec hS₂ hS₁ b
  have hdiff := ae_eq_zero_of_forall_integral_mul_eq_zero_of_isSigmaCompact_support
    (hf.locallyIntegrable.sub g.continuous.locallyIntegrable) hS12 hSc hw_orth
  filter_upwards [hdiff] with x hx; exact sub_eq_zero.mp hx

end LocalVanishing

/-! ### Section 6: σ-compact open subgroup support and Fourier Fubini -/

section OpenSubgroupSupport

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G]

/-- Every integrable function on a weakly locally compact Hausdorff group with a regular measure
vanishes almost everywhere outside a σ-compact open subgroup. -/
theorem Integrable.exists_openSubgroup_isSigmaCompact_ae_eq_zero
    {μ : Measure G} [μ.InnerRegularCompactLTTop] {f : G → ℂ} (hf : Integrable f μ) :
    ∃ H : OpenSubgroup G, IsSigmaCompact (H : Set G) ∧ f =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
  obtain ⟨H, hH, hfH⟩ := exists_openSubgroup_isSigmaCompact_forall_ae_eq_zero (μ := μ)
    (f := fun _ : Unit ↦ f) (fun _ ↦ hf.aefinStronglyMeasurable)
  exact ⟨H, hH, hfH ()⟩

end OpenSubgroupSupport

section FourierFubini

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- Auxiliary Fubini helper for pairing an integrable function on `G` with an integrable function
on `PontryaginDual G` against a continuous bounded kernel `K : G × PontryaginDual G → ℂ`. -/
private theorem integral_mul_integral_swap_of_continuous_kernel
    {μ : Measure G} [μ.Regular] {ν : Measure (PontryaginDual G)} [ν.Regular]
    {f : G → ℂ} (hf : Integrable f μ) {k : PontryaginDual G → ℂ} (hk : Integrable k ν)
    {K : G × PontryaginDual G → ℂ} (hK_cont : Continuous K) (hK_bd : ∀ p, ‖K p‖ ≤ 1) :
    ∫ χ, k χ * (∫ g, f g * K (g, χ) ∂μ) ∂ν = ∫ g, f g * (∫ χ, k χ * K (g, χ) ∂ν) ∂μ := by
  obtain ⟨H, hH, hfH⟩ := hf.exists_openSubgroup_isSigmaCompact_ae_eq_zero
  obtain ⟨Λ, hΛ, hkΛ⟩ := hk.exists_openSubgroup_isSigmaCompact_ae_eq_zero
  let μH : Measure H := μ.comap ((↑) : H → G)
  let νΛ : Measure Λ := ν.comap ((↑) : Λ → PontryaginDual G)
  have _ : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.mp hH
  have _ : SigmaCompactSpace Λ := isSigmaCompact_iff_sigmaCompactSpace.mp hΛ
  have _ : SigmaFinite μH := H.sigmaFinite_comap μ hH
  have _ : SigmaFinite νΛ := Λ.sigmaFinite_comap ν hΛ
  have hf_H : Integrable (fun g : H ↦ f g) μH :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero H.isOpen.measurableSet hfH).mp hf
  have hk_Λ : Integrable (fun χ : Λ ↦ k χ) νΛ :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero Λ.isOpen.measurableSet hkΛ).mp hk
  have hK_asm : AEStronglyMeasurable
      (fun p : Λ × H ↦ K ((p.2 : G), (p.1 : PontryaginDual G))) (νΛ.prod μH) :=
    aestronglyMeasurable_prod_of_continuous_of_sigmaCompact νΛ μH <|
      hK_cont.comp ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst))
  have hprod_int : Integrable
      (fun p : Λ × H ↦ k p.1 * (f p.2 * K ((p.2 : G), (p.1 : PontryaginDual G))))
      (νΛ.prod μH) := by
    refine (hk_Λ.norm.mul_prod hf_H.norm).mono'
      (hk_Λ.aestronglyMeasurable.comp_fst.mul
        (hf_H.aestronglyMeasurable.comp_snd.mul hK_asm)) (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (norm_nonneg _) (hK_bd _)) (norm_nonneg _)
  have hlhs_compl : (fun χ ↦ k χ * (∫ g, f g * K (g, χ) ∂μ)) =ᵐ[ν.restrict (Λ : Set _)ᶜ] 0 := by
    filter_upwards [hkΛ] with χ hχ; simp [hχ]
  have hrhs_compl : (fun g ↦ f g * (∫ χ, k χ * K (g, χ) ∂ν)) =ᵐ[μ.restrict (H : Set _)ᶜ] 0 := by
    filter_upwards [hfH] with g hg; simp [hg]
  rw [Λ.integral_eq_comap hlhs_compl, H.integral_eq_comap hrhs_compl]
  have hinner_g : ∀ χ : Λ, k χ * (∫ g, f g * K (g, (χ : PontryaginDual G)) ∂μ) =
      ∫ g : H, k χ * (f g * K ((g : G), (χ : PontryaginDual G))) ∂μH := fun χ ↦ by
    have hfg_compl :
        (fun g ↦ f g * K (g, (χ : PontryaginDual G))) =ᵐ[μ.restrict (H : Set _)ᶜ] 0 := by
      filter_upwards [hfH] with g hg; simp [hg]
    rw [H.integral_eq_comap hfg_compl, ← integral_const_mul]
  have hinner_χ : ∀ g : H, f g * (∫ χ, k χ * K ((g : G), χ) ∂ν) =
      ∫ χ : Λ, k χ * (f g * K ((g : G), (χ : PontryaginDual G))) ∂νΛ := fun g ↦ by
    have hkχ_compl : (fun χ ↦ k χ * K ((g : G), χ)) =ᵐ[ν.restrict (Λ : Set _)ᶜ] 0 := by
      filter_upwards [hkΛ] with χ hχ; simp [hχ]
    rw [Λ.integral_eq_comap hkχ_compl, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun χ ↦ by dsimp only; ring)
  simp_rw [hinner_g, hinner_χ]
  exact integral_integral_swap hprod_int

/-- **Fubini swap for the $L^1$ Fourier transform**: on a Hausdorff LCA group `G` with regular
measures `μ` on `G` and `ν` on `PontryaginDual G`, for any `f ∈ L¹(G, μ)` and
`k ∈ L¹(PontryaginDual G, ν)`,
`∫ χ, k χ * fourierTransform μ f χ ∂ν = ∫ g, f g * (∫ χ, k χ * (χ g : ℂ) ∂ν) ∂μ`. -/
theorem integral_fourierTransform_mul_eq_integral_mul_fourierTransform
    {μ : Measure G} [μ.Regular] {ν : Measure (PontryaginDual G)} [ν.Regular]
    {f : G → ℂ} (hf : Integrable f μ) {k : PontryaginDual G → ℂ} (hk : Integrable k ν) :
    ∫ χ, k χ * fourierTransform μ f χ ∂ν = ∫ g, f g * (∫ χ, k χ * (χ g : ℂ) ∂ν) ∂μ :=
  integral_mul_integral_swap_of_continuous_kernel hf hk
    (K := fun p ↦ (PontryaginDual.dualityPairing G p : ℂ))
    (continuous_subtypeVal.comp PontryaginDual.continuous_dualityPairing)
    (fun p ↦ by rw [Circle.norm_coe])

/-- **Inverse-character Fubini swap for the $L^1$ Fourier transform**: on a Hausdorff LCA group `G`
with regular measures `μ` on `G` and `ν` on `PontryaginDual G`, for any `f ∈ L¹(G, μ)` and
`k ∈ L¹(PontryaginDual G, ν)`,
`∫ χ, k χ * fourierTransform μ f χ⁻¹ ∂ν = ∫ g, f g * (∫ χ, k χ * (χ g⁻¹ : ℂ) ∂ν) ∂μ`. -/
theorem integral_fourierTransform_mul_eq_integral_mul_fourierTransform_inv
    {μ : Measure G} [μ.Regular] {ν : Measure (PontryaginDual G)} [ν.Regular]
    {f : G → ℂ} (hf : Integrable f μ) {k : PontryaginDual G → ℂ} (hk : Integrable k ν) :
    ∫ χ, k χ * fourierTransform μ f χ⁻¹ ∂ν = ∫ g, f g * (∫ χ, k χ * (χ g⁻¹ : ℂ) ∂ν) ∂μ := by
  have hK_cont : Continuous (fun p : G × PontryaginDual G ↦ ((p.2 p.1⁻¹ : Circle) : ℂ)) :=
    continuous_subtypeVal.comp
      (PontryaginDual.continuous_dualityPairing.comp (continuous_inv.prodMap continuous_id))
  have hswap := integral_mul_integral_swap_of_continuous_kernel hf hk hK_cont
    (fun p ↦ by rw [Circle.norm_coe])
  have hlhs : (fun χ ↦ k χ * fourierTransform μ f χ⁻¹) =
      fun χ ↦ k χ * ∫ g, f g * ((χ g⁻¹ : Circle) : ℂ) ∂μ := by
    ext χ; congr 1; rw [fourierTransform_def]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only; congr 1; exact congrArg Subtype.val (map_inv χ g).symm
  rw [hlhs]; exact hswap

end FourierFubini

end MeasureTheory

/-! ### Section 7: Concrete nontrivial witnesses -/

namespace PontryaginDual

section Witnesses

/-- The canonical evaluation map `PontryaginDual.eval Circle` is injective, witnessed by the
identity character on `Circle`. -/
theorem eval_circle_injective : Function.Injective (PontryaginDual.eval Circle) := fun _ _ h ↦
  DFunLike.congr_fun h (ContinuousMonoidHom.id Circle)

/-- Nontriviality witness: `PontryaginDual.eval Circle` distinguishes `-1` and `1`. -/
theorem eval_circle_nontrivial :
    PontryaginDual.eval Circle (-1) ≠ PontryaginDual.eval Circle 1 := by
  intro h
  have hcoe : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
    congrArg Subtype.val (eval_circle_injective h)
  norm_num at hcoe

/-- The canonical evaluation map `PontryaginDual.eval (Multiplicative ℤ)` is injective, witnessed by
monomial characters from `TauCeti.circleEquivPontryaginDualInt`. -/
theorem eval_multiplicativeInt_injective :
    Function.Injective (PontryaginDual.eval (Multiplicative ℤ)) := by
  intro m n h; by_contra hne
  have hdiff_ne : (m.toAdd - n.toAdd : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr fun heq ↦ hne (Multiplicative.toAdd.injective heq)
  let θ : ℝ := Real.pi / (m.toAdd - n.toAdd : ℝ)
  let χ : PontryaginDual (Multiplicative ℤ) := TauCeti.circleEquivPontryaginDualInt (Circle.exp θ)
  have hχ : χ m = χ n := by simpa using DFunLike.congr_fun h χ
  have hratio : χ (m * n⁻¹) = 1 := by rw [_root_.map_mul, map_inv, hχ, mul_inv_cancel]
  have hval : (χ (m * n⁻¹) : ℂ) = -1 := by
    have hpow : χ (m * n⁻¹) = Circle.exp θ ^ (m.toAdd - n.toAdd) := by
      simp [χ, toAdd_mul, toAdd_inv, sub_eq_add_neg]
    rw [hpow, ← Circle.exp_intCast_mul, Circle.coe_exp]
    have hmul : ((m.toAdd - n.toAdd : ℤ) : ℝ) * θ = Real.pi := by
      dsimp only [θ]; push_cast; exact mul_div_cancel₀ Real.pi hdiff_ne
    rw [hmul]; exact Complex.exp_pi_mul_I
  have h1 : (χ (m * n⁻¹) : ℂ) = 1 := congrArg Subtype.val hratio
  rw [hval] at h1; norm_num at h1

/-- The canonical evaluation map `PontryaginDual.eval (Multiplicative ℝ)` is injective, witnessed by
exponential characters `PontryaginDual.realExpChar`. -/
theorem eval_multiplicativeReal_injective :
    Function.Injective (PontryaginDual.eval (Multiplicative ℝ)) := by
  intro x y h; by_contra hne
  have hdiff_ne : x.toAdd - y.toAdd ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hne (Multiplicative.toAdd.injective heq)
  let t : ℝ := Real.pi / (x.toAdd - y.toAdd)
  have hχ : realExpChar t x = realExpChar t y := by simpa using DFunLike.congr_fun h (realExpChar t)
  have hratio : realExpChar t (x * y⁻¹) = 1 := by rw [_root_.map_mul, map_inv, hχ, mul_inv_cancel]
  have hval : (realExpChar t (x * y⁻¹) : ℂ) = -1 := by
    simp only [realExpChar_apply, toAdd_mul, toAdd_inv, Circle.coe_exp, t]
    have hmul : Real.pi / (x.toAdd - y.toAdd) * (x.toAdd + -y.toAdd) = Real.pi := by
      rw [← sub_eq_add_neg]; exact div_mul_cancel₀ Real.pi hdiff_ne
    rw [hmul]; exact Complex.exp_pi_mul_I
  have h1 : (realExpChar t (x * y⁻¹) : ℂ) = 1 := congrArg Subtype.val hratio
  rw [hval] at h1; norm_num at h1

/-- Nontriviality witness for `PontryaginDual.mapEquiv`: pulling back the identity character on
`Circle` along continuous inversion yields a character distinct from the identity character. -/
theorem mapEquiv_circle_inv_nontrivial :
    let e : Circle ≃ₜ* Circle :=
      { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv,
        map_mul' := fun z w ↦ by rw [mul_inv_rev, mul_comm],
        continuous_toFun := continuous_inv, continuous_invFun := continuous_inv }
    PontryaginDual.mapEquiv e (ContinuousMonoidHom.id Circle) ≠ ContinuousMonoidHom.id Circle := by
  intro e h
  have hcoe : (((Circle.exp (Real.pi / 2))⁻¹ : Circle) : ℂ) =
      ((Circle.exp (Real.pi / 2) : Circle) : ℂ) :=
    congrArg Subtype.val (DFunLike.congr_fun h (Circle.exp (Real.pi / 2)))
  have hexp : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I]; simp
  rw [Circle.coe_inv_eq_conj, hexp, Complex.conj_I] at hcoe
  have him := congrArg Complex.im hcoe
  norm_num at him

end Witnesses

end PontryaginDual

namespace MeasureTheory

section AnalyticWitness

/-- Joint non-vacuity witness on the noncompact, nondiscrete, nontrivial LCA group
`Multiplicative ℝ`: equipped with Borel σ-algebras and regular Haar measures on both
`Multiplicative ℝ` and `PontryaginDual (Multiplicative ℝ)`, there exists a nonzero compactly
supported continuous function `f` whose Fourier transform at `1` equals `1` and for which the
Fourier Fubini identity holds against every integrable dual function. -/
theorem exists_nonzero_fourierTransform_fubini_multiplicativeReal :
    ∃ (_ : MeasurableSpace (Multiplicative ℝ)) (_ : BorelSpace (Multiplicative ℝ))
      (_ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)))
      (_ : BorelSpace (PontryaginDual (Multiplicative ℝ)))
      (μ : Measure (Multiplicative ℝ)) (ν : Measure (PontryaginDual (Multiplicative ℝ))),
      μ.IsHaarMeasure ∧ μ.Regular ∧ ν.IsHaarMeasure ∧ ν.Regular ∧
        ∃ f : Multiplicative ℝ → ℂ, Continuous f ∧ HasCompactSupport f ∧
          fourierTransform μ f 1 = 1 ∧
          ∀ k : PontryaginDual (Multiplicative ℝ) → ℂ, Integrable k ν →
            ∫ χ, k χ * fourierTransform μ f χ ∂ν =
              ∫ g, f g * (∫ χ, k χ * (χ g : ℂ) ∂ν) ∂μ := by
  let _ : MeasurableSpace (Multiplicative ℝ) := borel (Multiplicative ℝ)
  have _ : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℝ)) :=
    borel (PontryaginDual (Multiplicative ℝ))
  have _ : BorelSpace (PontryaginDual (Multiplicative ℝ)) := ⟨rfl⟩
  let μ : Measure (Multiplicative ℝ) := Measure.haar
  let ν : Measure (PontryaginDual (Multiplicative ℝ)) := Measure.haar
  obtain ⟨φ, -, -, hφ_int1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : Multiplicative ℝ))
  let f : Multiplicative ℝ → ℂ := fun g ↦ (φ g : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp φ.continuous
  have hf_supp : HasCompactSupport f := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_int : Integrable f μ := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hφ_int : Integrable (φ : Multiplicative ℝ → ℝ) μ :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, μ, ν,
    inferInstance, inferInstance, inferInstance, inferInstance, f, hf_cont, hf_supp, ?_,
    fun k hk ↦ integral_fourierTransform_mul_eq_integral_mul_fourierTransform hf_int hk⟩
  rw [fourierTransform_def]
  have h1 : (fun g ↦ f g * ((1 : PontryaginDual (Multiplicative ℝ)) g : ℂ)) =
      fun g ↦ (φ g : ℂ) := by ext g; simp [f]
  have hreal : (∫ g, (φ g : ℂ) ∂μ) = ((∫ g, φ g ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hφ_int
  rw [h1, hreal, hφ_int1, Complex.ofReal_one]

end AnalyticWitness

end MeasureTheory
