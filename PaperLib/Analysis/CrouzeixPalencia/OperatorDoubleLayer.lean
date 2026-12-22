module

public import PaperLib.Analysis.CrouzeixPalencia.ConjugateCauchy

import TauCeti.Analysis.Contour.Cycle.Fubini
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.StarConvex

/-!
# Positive Operator Double-Layer Kernel and Symmetrized Cauchy Bound

Develops the positive self-adjoint operator double-layer kernel `μ(σ, ν, A)` and proves `‖f(A) +
g(A)*‖ ≤ 2 ‖f‖_∞`.

## Main declarations

- `ContinuousLinearMap.operatorDoubleLayerKernel`.
- `ContinuousLinearMap.isPositive_operatorDoubleLayerKernel`.
- `Complex.SmoothConvexBoundary.integral_operatorDoubleLayerKernel_eq_two`.
- `Complex.SmoothConvexBoundary.symmetrizedCauchyOp_eq_evalOnOpen_add_adjoint`.
- `Complex.SmoothConvexBoundary.norm_symmetrizedCauchyOp_le`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Real Interval InnerProductSpace

namespace ContinuousLinearMap

section OperatorDoubleLayerKernel
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operator double-layer potential kernel
$\mu(\sigma, A) = \frac{1}{2\pi}\bigl(\nu(\sigma - A)^{-1} +
\overline{\nu}((\sigma - A)^{-1})^*\bigr)$. -/
noncomputable def operatorDoubleLayerKernel (A : H →L[ℂ] H) (σ ν : ℂ) : H →L[ℂ] H :=
  ((2 * Real.pi)⁻¹ : ℝ) •
    (ν • resolvent A σ + star ν • (resolvent A σ).adjoint)

/-- Definitional expansion of `ContinuousLinearMap.operatorDoubleLayerKernel`. -/
theorem operatorDoubleLayerKernel_def (A : H →L[ℂ] H) (σ ν : ℂ) :
    A.operatorDoubleLayerKernel σ ν =
      ((2 * Real.pi)⁻¹ : ℝ) •
        (ν • resolvent A σ + star ν • (resolvent A σ).adjoint) :=
  rfl

@[simp]
theorem operatorDoubleLayerKernel_zero_right (A : H →L[ℂ] H) (σ : ℂ) :
    A.operatorDoubleLayerKernel σ 0 = 0 := by
  simp [operatorDoubleLayerKernel_def]

/-- Adjoint identity $((\sigma - A)^{-1})^* = (\overline{\sigma} - A^*)^{-1}$ on the resolvent set.
-/
theorem adjoint_resolvent_eq (A : H →L[ℂ] H) {σ : ℂ} (hσ : σ ∈ resolventSet ℂ A) :
    (resolvent A σ).adjoint = resolvent A.adjoint (star σ) := by
  obtain ⟨u, hu_eq⟩ := spectrum.mem_resolventSet_iff.mp hσ
  have hstar_sub : star (algebraMap ℂ (H →L[ℂ] H) σ - A) =
      algebraMap ℂ (H →L[ℂ] H) (star σ) - A.adjoint := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_sub, star_smul,
      star_one, star_eq_adjoint]
  let su : (H →L[ℂ] H)ˣ :=
    { val := star (u : H →L[ℂ] H)
      inv := star ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
      val_inv := by rw [← star_mul, Units.inv_mul, star_one]
      inv_val := by rw [← star_mul, Units.mul_inv, star_one] }
  have hsu_val : (su : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) (star σ) - A.adjoint := by
    change star (u : H →L[ℂ] H) = _; rw [hu_eq, hstar_sub]
  rw [resolvent, resolvent, ← hu_eq, ← hsu_val, Ring.inverse_unit,
    Ring.inverse_unit, ← star_eq_adjoint]
  rfl

/-- Representation $\mu(\sigma, A) = \frac{1}{2\pi}\bigl(\nu(\sigma - A)^{-1} +
\overline{\nu}(\overline{\sigma} - A^*)^{-1}\bigr)$. -/
theorem operatorDoubleLayerKernel_eq_resolvent_adjoint (A : H →L[ℂ] H) {σ : ℂ} (ν : ℂ)
    (hσ : σ ∈ resolventSet ℂ A) :
    A.operatorDoubleLayerKernel σ ν =
      ((2 * Real.pi)⁻¹ : ℝ) •
        (ν • resolvent A σ + star ν • resolvent A.adjoint (star σ)) := by
  rw [operatorDoubleLayerKernel_def, adjoint_resolvent_eq A hσ]

/-- Self-adjointness of $\mu(\sigma, A)$. -/
theorem isSelfAdjoint_operatorDoubleLayerKernel (A : H →L[ℂ] H) (σ ν : ℂ) :
    IsSelfAdjoint (A.operatorDoubleLayerKernel σ ν) := by
  rw [IsSelfAdjoint, operatorDoubleLayerKernel_def,
    RCLike.real_smul_eq_coe_smul (K := ℂ), star_smul, star_add, star_smul, star_smul,
    star_star, ← star_eq_adjoint, star_star, star_eq_adjoint, add_comm]
  congr 1; simp

/-- Resolvent membership whenever $\overline{W(A)} \subseteq \Pi_\sigma$. -/
theorem mem_resolventSet_of_closure_numericalRange_subset_tangentHalfPlane (A : H →L[ℂ] H)
    {σ ν : ℂ} (hA : closure A.numericalRange ⊆ Complex.tangentHalfPlane σ ν) :
    σ ∈ resolventSet ℂ A :=
  spectrum.notMem_iff.mp fun hσ ↦
    Complex.self_notMem_tangentHalfPlane σ ν
      (hA (A.spectrum_subset_closure_numericalRange hσ))

/-- Quadratic form identity for $\mu(\sigma, A)$ on the resolvent set. -/
theorem re_inner_operatorDoubleLayerKernel_eq (A : H →L[ℂ] H) {σ : ℂ} (ν : ℂ)
    (hσ : σ ∈ resolventSet ℂ A) (x : H) :
    (⟪x, A.operatorDoubleLayerKernel σ ν x⟫_ℂ).re =
      (1 / Real.pi) *
        (ν * star (σ * ⟪resolvent A σ x, resolvent A σ x⟫_ℂ -
          ⟪resolvent A σ x, A (resolvent A σ x)⟫_ℂ)).re := by
  let y : H := resolvent A σ x
  have hxy : (σ • (1 : H →L[ℂ] H) - A) y = x := by
    have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) σ - A) := spectrum.mem_resolventSet_iff.mp hσ
    have hmul : (algebraMap ℂ (H →L[ℂ] H) σ - A) * resolvent A σ = 1 :=
      Ring.mul_inverse_cancel _ hu
    have happ := congrArg (fun T : H →L[ℂ] H ↦ T x) hmul
    simp only [mul_apply_eq_comp, sub_apply,
      smul_apply, one_apply_eq_self,
      Algebra.algebraMap_eq_smul_one] at happ
    exact happ
  have hy_in : ⟪y, x⟫_ℂ = σ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ := by
    rw [← hxy, sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_right, inner_smul_right]
  rw [operatorDoubleLayerKernel_def, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_apply, add_apply,
    smul_apply, smul_apply,
    inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    adjoint_inner_right]
  have hconj : ⟪x, y⟫_ℂ = star ⟪y, x⟫_ℂ := (inner_conj_symm x y).symm
  rw [hconj, hy_in]
  let z : ℂ := ν * star (σ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ)
  have hsum : ν * star (σ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ) +
      star ν * (σ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ) = 2 * (z.re : ℂ) := by
    have hst : star ν * (σ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ) = star z := by
      dsimp only [z]; rw [star_mul, star_star, mul_comm]
    rw [hst]
    change z + (starRingEnd ℂ) z = 2 * (z.re : ℂ)
    rw [Complex.add_conj]; push_cast; ring
  rw [hsum]
  have hc : RCLike.ofReal ((2 * Real.pi)⁻¹ : ℝ) * (2 * (z.re : ℂ)) =
      (((1 / Real.pi) * z.re : ℝ) : ℂ) := by
    change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (2 * (z.re : ℂ)) = (((1 / Real.pi) * z.re : ℝ) : ℂ)
    push_cast; field_simp [Real.pi_ne_zero]
  rw [hc, Complex.ofReal_re]

/-- **Strict Positivity of $\mu(\sigma, A)$**: if
$\overline{W(A)} \subseteq \Pi_\sigma$, then $\mathrm{Re}\langle x, \mu(\sigma, A) x \rangle
> 0$ for every $x \ne 0$. -/
theorem re_inner_operatorDoubleLayerKernel_pos (A : H →L[ℂ] H) {σ ν : ℂ}
    (hA : closure A.numericalRange ⊆ Complex.tangentHalfPlane σ ν) {x : H} (hx : x ≠ 0) :
    0 < (⟪x, A.operatorDoubleLayerKernel σ ν x⟫_ℂ).re := by
  have hσ := A.mem_resolventSet_of_closure_numericalRange_subset_tangentHalfPlane hA
  rw [A.re_inner_operatorDoubleLayerKernel_eq ν hσ x]
  let y : H := resolvent A σ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) σ - A) := spectrum.mem_resolventSet_iff.mp hσ
    have hmul : (algebraMap ℂ (H →L[ℂ] H) σ - A) * resolvent A σ = 1 :=
      Ring.mul_inverse_cancel _ hu
    have happ := congrArg (fun T : H →L[ℂ] H ↦ T x) hmul
    simp only [mul_apply_eq_comp, one_apply_eq_self] at happ
    change ((algebraMap ℂ (H →L[ℂ] H) σ - A) y) = x at happ
    rw [hy0, map_zero] at happ
    exact hx happ.symm
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let u : H := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hy_norm, inv_mul_cancel₀ hy_norm.ne']
  have hw_hp : 0 < (ν * star (σ - ⟪u, A u⟫_ℂ)).re :=
    hA (subset_closure (A.inner_apply_self_mem_numericalRange hu_norm))
  have hscale : σ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) * (σ - ⟪u, A u⟫_ℂ) := by
    have hy_u : y = ((‖y‖ : ℝ) : ℂ) • u := by
      dsimp only [u]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) ‖y‖⁻¹]
      symm
      change ((‖y‖ : ℝ) : ℂ) • (((‖y‖⁻¹ : ℝ) : ℂ) • y) = y
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy_norm.ne', Complex.ofReal_one,
        one_smul]
    conv_lhs => rw [hy_u]
    rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu_norm, Complex.conj_ofReal]
    simp only [RCLike.ofReal_one]
    push_cast; ring
  rw [hscale, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have hre_scale : (ν * (star (σ - ⟪u, A u⟫_ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))).re =
      ‖y‖ ^ 2 * (ν * star (σ - ⟪u, A u⟫_ℂ)).re := by
    have hc : ν * (star (σ - ⟪u, A u⟫_ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        ((‖y‖ ^ 2 : ℝ) : ℂ) * (ν * star (σ - ⟪u, A u⟫_ℂ)) := by ring
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_scale]
  positivity

/-- **Operator Positivity of $\mu(\sigma, A)$**: if
$\overline{W(A)} \subseteq \Pi_\sigma$, then $\mu(\sigma, A)$ is a positive self-adjoint operator.
-/
theorem isPositive_operatorDoubleLayerKernel (A : H →L[ℂ] H) {σ ν : ℂ}
    (hA : closure A.numericalRange ⊆ Complex.tangentHalfPlane σ ν) :
    (A.operatorDoubleLayerKernel σ ν).IsPositive := by
  rw [isPositive_def']
  refine ⟨A.isSelfAdjoint_operatorDoubleLayerKernel σ ν, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply]
  by_cases hx : x = 0
  · subst hx; simp
  · have hre := (A.re_inner_operatorDoubleLayerKernel_pos hA hx).le
    have hsym : ⟪A.operatorDoubleLayerKernel σ ν x, x⟫_ℂ =
        ⟪x, A.operatorDoubleLayerKernel σ ν x⟫_ℂ :=
      (A.isSelfAdjoint_operatorDoubleLayerKernel σ ν).isSymmetric x x
    simpa [hsym] using hre

omit [CompleteSpace H] in
/-- Quadratic AM-GM inequality for positive operators: if $T \ge 0$, then
$2|\langle x, T y \rangle| \le \mathrm{Re}\langle x, T x \rangle +
\mathrm{Re}\langle y, T y \rangle$ for all $x, y \in H$. -/
theorem two_mul_norm_inner_le_re_inner_add {T : H →L[ℂ] H} (hT : T.IsPositive) (x y : H) :
    2 * ‖⟪x, T y⟫_ℂ‖ ≤ (⟪x, T x⟫_ℂ).re + (⟪y, T y⟫_ℂ).re := by
  let α : ℂ := ⟪x, T y⟫_ℂ
  let ω : ℂ := if α = 0 then 1 else α / ‖α‖
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs with hα
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hα)]
  have hω_prod : (star ω * α).re = ‖α‖ := by
    dsimp only [ω]
    split_ifs with hα
    · simp [hα]
    · have h1 : star (α / (‖α‖ : ℂ)) * α = ((‖α‖ : ℝ) : ℂ) := by
        have hsq : star α * α = (‖α‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul']
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
          div_mul_eq_mul_div, hsq]
        have hn0 : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
        field_simp [hn0]
      rw [h1, Complex.ofReal_re]
  have hnonneg : 0 ≤ (⟪ω • x - y, T (ω • x - y)⟫_ℂ).re := hT.re_inner_nonneg_right _
  have hsymm : ⟪y, T (ω • x)⟫_ℂ = star ⟪ω • x, T y⟫_ℂ := by
    rw [← hT.inner_left_eq_inner_right (ω • x) y]
    exact (inner_conj_symm y (T (ω • x))).symm
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm, map_smul,
    inner_smul_left, inner_smul_right, inner_smul_left] at hnonneg
  have hω1 : (star ω * (ω * ⟪x, T x⟫_ℂ)).re = (⟪x, T x⟫_ℂ).re := by
    rw [← mul_assoc]
    have huu : star ω * ω = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hω_norm, Complex.ofReal_one, one_pow]
    rw [huu, one_mul]
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re] at hnonneg
  rw [← Complex.star_def] at hnonneg
  linarith [hω_prod, hω1]

/-- General operator double-layer norm bound: if $s \mapsto \mu(s) \in B(H)$ is
interval-integrable with $\mu(s) \ge 0$ and
$\mathrm{Re}\langle u, (\int_a^b \mu(s)\,ds) u \rangle \le M$ for all unit vectors $u$, then
$\bigl\|\int_a^b \varphi(s) \mu(s)\,ds\bigr\| \le M \sup_{s \in [a, b]} |\varphi(s)|$. -/
theorem norm_doubleLayerOp_le_of_mass_le {a b M C_φ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hCφ : 0 ≤ C_φ) {μ : ℝ → H →L[ℂ] H} {φ : ℝ → ℂ}
    (hμ_int : IntervalIntegrable μ volume a b)
    (hφμ_int : IntervalIntegrable (fun s ↦ φ s • μ s) volume a b)
    (hμ_pos : ∀ s ∈ Icc a b, (μ s).IsPositive)
    (hmass : ∀ u : H, ‖u‖ = 1 → (⟪u, (∫ s in a..b, μ s) u⟫_ℂ).re ≤ M)
    (hφ_le : ∀ s ∈ Icc a b, ‖φ s‖ ≤ C_φ) :
    ‖∫ s in a..b, φ s • μ s‖ ≤ M * C_φ := by
  let S : H →L[ℂ] H := ∫ s in a..b, φ s • μ s
  refine S.opNorm_le_bound (mul_nonneg hM hCφ) fun y ↦ ?_
  by_cases hy0 : y = 0
  · subst hy0; simp
  by_cases hSy0 : S y = 0
  · rw [hSy0, norm_zero]; positivity
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hSy_pos : 0 < ‖S y‖ := norm_pos_iff.mpr hSy0
  let x' : H := ‖S y‖⁻¹ • S y
  let y' : H := ‖y‖⁻¹ • y
  have hx'_norm : ‖x'‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hSy_pos, inv_mul_cancel₀ hSy_pos.ne']
  have hy'_norm : ‖y'‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
  let L : H → H → (H →L[ℂ] H) →L[ℝ] ℂ := fun u v ↦
    ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)).restrictScalars ℝ
  have hL_apply : ∀ (u v : H) (T : H →L[ℂ] H), L u v T = ⟪u, T v⟫_ℂ := fun _ _ _ ↦ rfl
  have hinner_S : ⟪x', S y'⟫_ℂ = ∫ s in a..b, φ s * ⟪x', μ s y'⟫_ℂ := by
    have hcomm := (L x' y').intervalIntegral_comp_comm hφμ_int
    simpa only [hL_apply, smul_apply, inner_smul_right] using hcomm.symm
  have hint_xy : IntervalIntegrable (fun s ↦ ⟪x', μ s y'⟫_ℂ) volume a b :=
    Complex.clm_comp_intervalIntegrable (L x' y') hμ_int
  have hint_prod : IntervalIntegrable (fun s ↦ φ s * ⟪x', μ s y'⟫_ℂ) volume a b :=
    (Complex.clm_comp_intervalIntegrable (L x' y') hφμ_int).congr fun s _ ↦ by
      simp [hL_apply, inner_smul_right]
  have hint_xx : IntervalIntegrable (fun s ↦ (⟪x', μ s x'⟫_ℂ).re) volume a b :=
    Complex.clm_comp_intervalIntegrable (Complex.reCLM.comp (L x' x')) hμ_int
  have hint_yy : IntervalIntegrable (fun s ↦ (⟪y', μ s y'⟫_ℂ).re) volume a b :=
    Complex.clm_comp_intervalIntegrable (Complex.reCLM.comp (L y' y')) hμ_int
  have hmass_u : ∀ u : H, ‖u‖ = 1 → ∫ s in a..b, (⟪u, μ s u⟫_ℂ).re ≤ M := by
    intro u hu
    have hcomm := (Complex.reCLM.comp (L u u)).intervalIntegral_comp_comm hμ_int
    change (∫ s in a..b, (⟪u, μ s u⟫_ℂ).re) = (⟪u, (∫ s in a..b, μ s) u⟫_ℂ).re at hcomm
    rw [hcomm]
    exact hmass u hu
  have hint_norm_le : ∫ s in a..b, ‖⟪x', μ s y'⟫_ℂ‖ ≤ M := by
    have hmono : ∫ s in a..b, 2 * ‖⟪x', μ s y'⟫_ℂ‖ ≤
        ∫ s in a..b, ((⟪x', μ s x'⟫_ℂ).re + (⟪y', μ s y'⟫_ℂ).re) :=
      intervalIntegral.integral_mono_on hab (hint_xy.norm.const_mul 2) (hint_xx.add hint_yy)
        fun s hs ↦ two_mul_norm_inner_le_re_inner_add (hμ_pos s hs) x' y'
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_xx hint_yy] at hmono
    linarith [hmass_u x' hx'_norm, hmass_u y' hy'_norm]
  have hunit_bound : ‖⟪x', S y'⟫_ℂ‖ ≤ M * C_φ := by
    rw [hinner_S]
    calc ‖∫ s in a..b, φ s * ⟪x', μ s y'⟫_ℂ‖
        ≤ ∫ s in a..b, ‖φ s * ⟪x', μ s y'⟫_ℂ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, C_φ * ‖⟪x', μ s y'⟫_ℂ‖ := by
          refine intervalIntegral.integral_mono_on hab hint_prod.norm
            (hint_xy.norm.const_mul C_φ) fun s hs ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hφ_le s hs) (norm_nonneg _)
      _ = C_φ * ∫ s in a..b, ‖⟪x', μ s y'⟫_ℂ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ M * C_φ := by
          rw [mul_comm M C_φ]
          exact mul_le_mul_of_nonneg_left hint_norm_le hCφ
  have hlhs_val : ‖⟪x', S y'⟫_ℂ‖ = ‖S y‖ * ‖y‖⁻¹ := by
    dsimp only [x', y']
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) ‖S y‖⁻¹,
      RCLike.real_smul_eq_coe_smul (K := ℂ) ‖y‖⁻¹, map_smul, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.conj_ofReal, norm_mul, norm_mul, norm_pow,
      RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hSy_pos), abs_of_pos (inv_pos.mpr hy_pos),
      abs_of_pos hSy_pos]
    field_simp [hSy_pos.ne', hy_pos.ne']
  rw [hlhs_val] at hunit_bound
  have hmul := mul_le_mul_of_nonneg_right hunit_bound hy_pos.le
  rwa [inv_mul_cancel_right₀ hy_pos.ne'] at hmul

end OperatorDoubleLayerKernel
end ContinuousLinearMap

namespace Complex
namespace SmoothConvexBoundary
variable {Ω : Set ℂ} (B : SmoothConvexBoundary Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operator Cauchy transform $C(\varphi, A) = \frac{1}{2\pi i} \int_0^L \varphi(\sigma(s))
\sigma'(s) (\sigma(s) - A)^{-1}\,ds \in B(H)$. -/
noncomputable def operatorCauchy (φ : ℂ → ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∫ s in (0 : ℝ)..B.arcLength,
      (φ (B.param s) * deriv B.param s) • resolvent A (B.param s)

omit [CompleteSpace H] in
/-- Definitional expansion of `SmoothConvexBoundary.operatorCauchy`. -/
theorem operatorCauchy_def (φ : ℂ → ℂ) (A : H →L[ℂ] H) :
    B.operatorCauchy φ A =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∫ s in (0 : ℝ)..B.arcLength,
          (φ (B.param s) * deriv B.param s) • resolvent A (B.param s) :=
  rfl

/-- Symmetrized Cauchy operator $S(\varphi, A) = C(\varphi, A) + C(\overline{\varphi}, A)^*$. -/
noncomputable def symmetrizedCauchyOp (φ : ℂ → ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  B.operatorCauchy φ A + (B.operatorCauchy (star ∘ φ) A).adjoint

/-- Definitional expansion of `SmoothConvexBoundary.symmetrizedCauchyOp`. -/
theorem symmetrizedCauchyOp_def (φ : ℂ → ℂ) (A : H →L[ℂ] H) :
    B.symmetrizedCauchyOp φ A =
      B.operatorCauchy φ A + (B.operatorCauchy (star ∘ φ) A).adjoint :=
  rfl

/-- Every boundary point $\sigma(s) \in \partial \Omega$ lies in the resolvent set of $A$ whenever
$\overline{W(A)} \subseteq \Omega$. -/
theorem param_mem_resolventSet {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω) (s : ℝ) :
    B.param s ∈ resolventSet ℂ A :=
  A.mem_resolventSet_of_closure_numericalRange_subset_tangentHalfPlane
    fun _ hz ↦ B.mem_tangentHalfPlane_of_mem (hA hz) s

/-- Continuity of $s \mapsto (\sigma(s) - A)^{-1}$ along the boundary when
$\overline{W(A)} \subseteq \Omega$. -/
theorem continuous_resolvent_param {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω) :
    Continuous (fun s ↦ resolvent A (B.param s)) :=
  (spectrum.differentiableOn_resolvent A).continuousOn.comp_continuous B.continuous_param
    (B.param_mem_resolventSet hA)

/-- Continuity of $s \mapsto \mu(\sigma(s), A)$ along the boundary when
$\overline{W(A)} \subseteq \Omega$. -/
theorem continuous_operatorDoubleLayerKernel {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω) :
    Continuous (fun s ↦ A.operatorDoubleLayerKernel (B.param s) (B.outwardNormal s)) := by
  have hres := B.continuous_resolvent_param hA
  have hadj : Continuous (fun s ↦ (resolvent A (B.param s)).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hres
  simp_rw [A.operatorDoubleLayerKernel_def]
  exact (continuous_const (y := ((2 * Real.pi)⁻¹ : ℝ))).smul
    ((B.continuous_outwardNormal.smul hres).add
      ((continuous_star.comp B.continuous_outwardNormal).smul hadj))

/-- **Symmetrized Cauchy Integral Representation**: for
$\overline{W(A)} \subseteq \Omega$ and $\varphi \in \mathcal{C}(\partial \Omega)$,
$S(\varphi, A) = \int_0^L \varphi(\sigma(s)) \mu(\sigma(s), A)\,ds$. -/
theorem symmetrizedCauchyOp_eq_integral_operatorDoubleLayerKernel {φ : ℂ → ℂ} {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) (hφ : ContinuousOn φ (frontier Ω)) :
    B.symmetrizedCauchyOp φ A =
      ∫ s in (0 : ℝ)..B.arcLength,
        φ (B.param s) • A.operatorDoubleLayerKernel (B.param s) (B.outwardNormal s) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  let L : H → H → (H →L[ℂ] H) →L[ℝ] ℂ := fun u v ↦
    ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)).restrictScalars ℝ
  have hL_apply : ∀ (u v : H) (T : H →L[ℂ] H), L u v T = ⟪u, T v⟫_ℂ := fun _ _ _ ↦ rfl
  have hφ_cont : Continuous (fun s ↦ φ (B.param s)) :=
    hφ.comp_continuous B.continuous_param B.param_mem_frontier
  have hres_cont := B.continuous_resolvent_param hA
  have hint_φ : IntervalIntegrable
      (fun s ↦ (φ (B.param s) * deriv B.param s) • resolvent A (B.param s))
      volume 0 B.arcLength :=
    ((hφ_cont.mul B.continuous_deriv_param).smul hres_cont).intervalIntegrable 0 B.arcLength
  have hint_cφ : IntervalIntegrable
      (fun s ↦ (star (φ (B.param s)) * deriv B.param s) • resolvent A (B.param s))
      volume 0 B.arcLength :=
    (((continuous_star.comp hφ_cont).mul B.continuous_deriv_param).smul
      hres_cont).intervalIntegrable 0 B.arcLength
  have hint_dl : IntervalIntegrable
      (fun s ↦ φ (B.param s) • A.operatorDoubleLayerKernel (B.param s) (B.outwardNormal s))
      volume 0 B.arcLength :=
    (hφ_cont.smul (B.continuous_operatorDoubleLayerKernel hA)).intervalIntegrable 0 B.arcLength
  rw [symmetrizedCauchyOp_def, add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (B.operatorCauchy (star ∘ φ) A x) y]
  have hc1 := (L x y).intervalIntegral_comp_comm hint_φ
  have hc2 := (L y x).intervalIntegral_comp_comm hint_cφ
  have hc3 := (L x y).intervalIntegral_comp_comm hint_dl
  simp only [hL_apply] at hc1 hc2 hc3
  rw [operatorCauchy_def, operatorCauchy_def, smul_apply, smul_apply, inner_smul_right,
    inner_smul_right]
  dsimp only [Function.comp_apply]
  rw [← hc1, ← hc2, ← hc3, map_mul]
  have hint_sc2 : IntervalIntegrable
      (fun s ↦ ⟪y, ((star (φ (B.param s)) * deriv B.param s) •
        resolvent A (B.param s)) x⟫_ℂ) volume 0 B.arcLength :=
    clm_comp_intervalIntegrable (L y x) hint_cφ
  have hconj_comm :=
    ((Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm hint_sc2).symm
  change (starRingEnd ℂ) (∫ s in (0 : ℝ)..B.arcLength, _) =
    ∫ s in (0 : ℝ)..B.arcLength, (starRingEnd ℂ) _ at hconj_comm
  rw [hconj_comm, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hint_a : IntervalIntegrable
      (fun s ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ⟪x, ((φ (B.param s) * deriv B.param s) • resolvent A (B.param s)) y⟫_ℂ)
      volume 0 B.arcLength :=
    (clm_comp_intervalIntegrable (L x y) hint_φ).const_mul _
  have hint_b : IntervalIntegrable
      (fun s ↦ (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (starRingEnd ℂ)
          ⟪y, ((star (φ (B.param s)) * deriv B.param s) •
            resolvent A (B.param s)) x⟫_ℂ)
      volume 0 B.arcLength :=
    (clm_comp_intervalIntegrable Complex.conjCLE.toContinuousLinearMap hint_sc2).const_mul _
  rw [← intervalIntegral.integral_add hint_a hint_b]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [B.deriv_param_eq_I_mul_outwardNormal s, smul_apply,
    smul_apply, smul_apply,
    ContinuousLinearMap.operatorDoubleLayerKernel_def,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply,
    add_apply, smul_apply,
    smul_apply, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (resolvent A (B.param s) x) y]
  simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.star_def, star_star]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi0, Complex.I_ne_zero]
  ring_nf
  simp

/-! ### Part 2: Radial Cycle Representation, Riesz–Dunford Bridge, and Szegő Idempotence -/

/-- Radial contraction contour integral representation of `evalOnOpen`: for `[Nontrivial H]`,
$z_0 \in \Omega$, $\delta > 0$ such that every $z \in \overline{W(A)}$ has
$\mathrm{ball}(z, \delta) \subseteq \Omega$, and $r \in (1/2, 1)$ sufficiently close to $1$,
$f(A) = \frac{1}{2\pi i} \int_0^L f(\gamma_r(s))\gamma_r'(s)(\gamma_r(s) - A)^{-1}\,ds$. -/
private theorem radial_resolvent_integral_eq_evalOnOpen {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1)
    (hw_in : ∀ z ∈ closure A.numericalRange, z₀ + ((r : ℂ)⁻¹) * (z - z₀) ∈ Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∫ s in (0 : ℝ)..B.arcLength,
        (f (z₀ + (r : ℂ) * (B.param s - z₀)) * ((r : ℂ) * deriv B.param s)) •
          resolvent A (z₀ + (r : ℂ) * (B.param s - z₀))) =
      A.evalOnOpen B.isOpen_domain hA f hf := by
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  let γ : ℝ → ℂ := fun s ↦ z₀ + (r : ℂ) * (B.param s - z₀)
  have hγ_c1 : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_const.mul
      ((B.contDiff_param.of_le (m := 1) (by decide)).sub contDiff_const))
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 B.arcLength :=
    hγ_c1.contDiffOn.absolutelyContinuousOnInterval
  have hγ_deriv : ∀ s : ℝ, deriv γ s = (r : ℂ) * deriv B.param s := by
    intro s
    have hd : HasDerivAt γ ((r : ℂ) * deriv B.param s) s := by
      change HasDerivAt (fun t ↦ z₀ + (r : ℂ) * (B.param t - z₀)) _ s
      exact (((B.differentiable_param s).hasDerivAt.sub_const z₀).const_mul (r : ℂ)).const_add z₀
    exact hd.deriv
  have hγ_closed : γ 0 = γ B.arcLength := by
    dsimp only [γ]; have hp := B.periodic_param 0; rw [zero_add] at hp; rw [hp]
  have hγ_in_Ω : ∀ s : ℝ, γ s ∈ Ω := by
    intro s
    have hc : γ s = (1 - r) • z₀ + r • B.param s := by
      dsimp only [γ]; simp only [Complex.real_smul]; push_cast; ring
    rw [hc]
    exact interior_subset (B.convex_domain.combo_interior_closure_mem_interior
      (by rwa [B.isOpen_domain.interior_eq]) (B.param_mem_closure s)
      (sub_pos.mpr hr1) hr0.le (sub_add_cancel 1 r))
  have hγ_avoid : ∀ z ∈ closure A.numericalRange, ∀ s : ℝ, γ s ≠ z := by
    intro z hz s heq
    have hw_eq : B.param s = z₀ + ((r : ℂ)⁻¹) * (z - z₀) := by
      dsimp only [γ] at heq
      have h1 : (r : ℂ) * (B.param s - z₀) = z - z₀ := by linear_combination heq
      calc B.param s = z₀ + ((r : ℂ)⁻¹) * ((r : ℂ) * (B.param s - z₀)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hrc0, one_mul, add_sub_cancel]
        _ = z₀ + ((r : ℂ)⁻¹) * (z - z₀) := by rw [h1]
    exact B.param_notMem_domain s (hw_eq ▸ hw_in z hz)
  have hγ_wind : ∀ z ∈ spectrum ℂ A, TauCeti.Contour.windingNumber γ 0 B.arcLength z = 1 := by
    intro z hz
    have hz_K : z ∈ closure A.numericalRange := A.spectrum_subset_closure_numericalRange hz
    let w_z : ℂ := z₀ + ((r : ℂ)⁻¹) * (z - z₀)
    have hw_Ω : w_z ∈ Ω := hw_in z hz_K
    have hker : ∀ s : ℝ, (γ s - z)⁻¹ * deriv γ s = (B.param s - w_z)⁻¹ * deriv B.param s := by
      intro s
      rw [hγ_deriv s]
      have hsub : γ s - z = (r : ℂ) * (B.param s - w_z) := by
        dsimp only [γ, w_z]
        calc z₀ + (r : ℂ) * (B.param s - z₀) - z
            = (r : ℂ) * B.param s - (r : ℂ) * z₀ - ((r : ℂ) * (r : ℂ)⁻¹) * (z - z₀) := by
                rw [mul_inv_cancel₀ hrc0, one_mul]; ring
          _ = (r : ℂ) * (B.param s - (z₀ + (r : ℂ)⁻¹ * (z - z₀))) := by ring
      rw [hsub, mul_inv]
      calc ((r : ℂ)⁻¹ * (B.param s - w_z)⁻¹) * ((r : ℂ) * deriv B.param s)
          = ((r : ℂ)⁻¹ * (r : ℂ)) * ((B.param s - w_z)⁻¹ * deriv B.param s) := by ring
        _ = (B.param s - w_z)⁻¹ * deriv B.param s := by rw [inv_mul_cancel₀ hrc0, one_mul]
    have hbase_int : IntervalIntegrable (fun s ↦ (γ s - z)⁻¹ * deriv γ s) volume 0 B.arcLength := by
      simp_rw [hker]
      refine ContinuousOn.intervalIntegrable
        (ContinuousOn.mul ?_ B.continuous_deriv_param.continuousOn)
      exact (B.continuous_param.continuousOn.sub continuousOn_const).inv₀
        fun s _ ↦ sub_ne_zero.mpr (B.param_ne_of_mem hw_Ω s)
    rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_c1.continuous.continuousOn
      (fun s _ ↦ hγ_avoid z hz_K s) hbase_int]
    simp_rw [hker]
    rw [B.winding_integral_eq w_z hw_Ω, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  let Γ : TauCeti.Contour.Cycle :=
    FreeAddCommGroup.of (TauCeti.Contour.AbsolutelyContinuousClosedCurve.of γ hγ_ac hγ_closed)
  have hΓ_in : Γ.IsIn (Ω \ spectrum ℂ A) := by
    rw [TauCeti.Contour.Cycle.isIn_of_raw_iff]
    intro s _
    exact ⟨hγ_in_Ω s, fun hs_sp ↦
      hγ_avoid (γ s) (A.spectrum_subset_closure_numericalRange hs_sp) s rfl⟩
  have hΓ_nh : Γ.IsNullHomologous Ω := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_of_raw_iff]
    exact AbsolutelyContinuousOnInterval.isNullHomologous_of_starConvex hγ_ac
      (B.convex_domain.starConvex hz₀) hγ_closed fun s _ ↦ hγ_in_Ω s
  have hΓ_wind : ∀ z ∈ spectrum ℂ A, TauCeti.Contour.Cycle.windingNumber z Γ = 1 := by
    intro z hz
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw γ hγ_ac hγ_closed z]
    exact hγ_wind z hz
  rw [A.evalOnOpen_def,
    TauCeti.holomorphicCalculusOn_eq_integral A ⟨Ω, B.isOpen_domain⟩
      (A.spectrum_subset_closure_numericalRange.trans hA)
      (TauCeti.HolomorphicFunctions.of ⟨Ω, B.isOpen_domain⟩ f hf) Γ hΓ_in hΓ_nh hΓ_wind,
    TauCeti.Contour.Cycle.integral_of_raw γ hγ_ac hγ_closed]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hext : TauCeti.HolomorphicFunctions.extend
      (TauCeti.HolomorphicFunctions.of ⟨Ω, B.isOpen_domain⟩ f hf) (γ s) = f (γ s) := by
    simpa [TauCeti.HolomorphicFunctions.of_apply] using
      TauCeti.HolomorphicFunctions.extend_apply
        (TauCeti.HolomorphicFunctions.of ⟨Ω, B.isOpen_domain⟩ f hf) ⟨γ s, hγ_in_Ω s⟩
  rw [hext, hγ_deriv s, smul_smul, mul_comm (f (γ s))]

omit [CompleteSpace H] in
/-- Existence of a uniform radial margin $r_0 \in [3/4, 1)$ such that for every $r \in [r_0, 1)$,
$z_0 + r^{-1}(z - z_0) \in \Omega$ for all $z \in \overline{W(A)}$. -/
private theorem exists_radial_margin_for_numericalRange (B : SmoothConvexBoundary Ω)
    {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω) {z₀ : ℂ} :
    ∃ r₀ : ℝ, 3 / 4 ≤ r₀ ∧ r₀ < 1 ∧
      ∀ r : ℝ, r₀ ≤ r → r < 1 →
        ∀ z ∈ closure A.numericalRange, z₀ + ((r : ℂ)⁻¹) * (z - z₀) ∈ Ω := by
  let K : Set ℂ := closure A.numericalRange
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨3 / 4, le_rfl, by norm_num, fun _ _ _ z hz ↦ ?_⟩
    simp [K, hK_empty] at hz
  have hK_compact : IsCompact K := A.isBounded_numericalRange.isCompact_closure
  have hex_rad : ∀ z : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ (z ∈ K → Metric.ball z ρ ⊆ Ω) := by
    intro z
    by_cases hz : z ∈ K
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp B.isOpen_domain z (hA hz)
      exact ⟨ρ, hρ_pos, fun _ ↦ hρ_sub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hz h)⟩
  choose rad hrad_pos hrad_sub using hex_rad
  obtain ⟨F, hF_cov⟩ := hK_compact.elim_nhds_subcover (fun z ↦ Metric.ball z (rad z / 2))
    fun z _ ↦ Metric.ball_mem_nhds z (half_pos (hrad_pos z))
  have hF_ne : F.Nonempty := by
    obtain ⟨w, hw⟩ := hK_ne
    have hw_u := hF_cov.2 hw
    simp only [Set.mem_iUnion] at hw_u
    obtain ⟨c, hcF, _⟩ := hw_u
    exact ⟨c, hcF⟩
  let δ : ℝ := F.inf' hF_ne fun c ↦ rad c / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun c _ ↦ half_pos (hrad_pos c)
  have hball_sub : ∀ z ∈ K, Metric.ball z δ ⊆ Ω := by
    intro z hz w hw
    have hz_u := hF_cov.2 hz
    simp only [Set.mem_iUnion] at hz_u
    obtain ⟨c, hcF, hzc⟩ := hz_u
    have hδ_le : δ ≤ rad c / 2 := Finset.inf'_le (f := fun x ↦ rad x / 2) hcF
    have hdist : dist w c < rad c := by
      have htri := dist_triangle w z c
      rw [Metric.mem_ball] at hw hzc
      linarith
    exact hrad_sub c (hF_cov.1 c hcF) hdist
  obtain ⟨R₀, hR₀_le⟩ := hK_compact.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const : Continuous fun _ : ℂ ↦ z₀)).continuousOn
  let R_K : ℝ := max R₀ 1
  have hRK_pos : 0 < R_K := lt_max_of_lt_right zero_lt_one
  let r₀ : ℝ := max (3 / 4) (1 - δ / (4 * R_K))
  refine ⟨r₀, le_max_left _ _, max_lt (by norm_num) (sub_lt_self 1 (by positivity)),
    fun r hr_ge hr_lt z hz ↦ ?_⟩
  apply hball_sub z hz
  rw [Metric.mem_ball, dist_eq_norm]
  have hr_pos : 1 / 2 < r := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hr_ge)
  have hdiff : z₀ + ((r : ℂ)⁻¹) * (z - z₀) - z = (((1 - r) / r : ℝ) : ℂ) * (z - z₀) := by
    have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast; field_simp [hrc0]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (sub_pos.mpr hr_lt) (by linarith))]
  have h1mr : 1 - r ≤ δ / (4 * R_K) := by
    have hle : 1 - δ / (4 * R_K) ≤ r := (le_max_right _ _).trans hr_ge
    linarith
  have hdiv_le : (1 - r) / r ≤ δ / (2 * R_K) := by
    rw [div_le_iff₀ (by linarith)]
    calc 1 - r ≤ δ / (4 * R_K) := h1mr
      _ = (δ / (2 * R_K)) * (1 / 2) := by ring
      _ ≤ (δ / (2 * R_K)) * r :=
          mul_le_mul_of_nonneg_left hr_pos.le (by positivity)
  calc ((1 - r) / r) * ‖z - z₀‖
      ≤ (δ / (2 * R_K)) * R_K :=
        mul_le_mul hdiv_le ((hR₀_le z hz).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    _ = δ / 2 := by field_simp [hRK_pos.ne']
    _ < δ := half_lt_self hδ_pos

/-- **Riesz–Dunford Bridge**: for $\overline{W(A)} \subseteq \Omega$ and
$f \in \mathcal{A}(\Omega)$, $C(f, A) = f(A)$. -/
theorem operatorCauchy_eq_evalOnOpen {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    B.operatorCauchy f A = A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn := by
  obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
  obtain ⟨r₀, hr₀_lo, hr₀_hi, hmargin⟩ := B.exists_radial_margin_for_numericalRange hA (z₀ := z₀)
  let Φ : ℝ × ℝ → ℂ := fun p ↦ z₀ + (p.1 : ℂ) * (B.param p.2 - z₀)
  have hΦ_cont : Continuous Φ :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      ((B.continuous_param.comp continuous_snd).sub continuous_const))
  let D_box : Set (ℝ × ℝ) := Icc r₀ 1 ×ˢ Icc (0 : ℝ) B.arcLength
  have hD_compact : IsCompact D_box := isCompact_Icc.prod isCompact_Icc
  have hΦ_cl : ∀ p ∈ D_box, Φ p ∈ closure Ω := by
    rintro ⟨t, s⟩ ⟨ht, _⟩
    have hc : Φ (t, s) = (1 - t) • z₀ + t • B.param s := by
      dsimp only [Φ]; simp only [Complex.real_smul]; push_cast; ring
    rw [hc]
    exact B.convex_domain.closure (subset_closure hz₀) (B.param_mem_closure s)
      (sub_nonneg.mpr ht.2) (by linarith [ht.1]) (sub_add_cancel 1 t)
  have hΦ_res : ∀ p ∈ D_box, Φ p ∈ resolventSet ℂ A := by
    rintro ⟨t, s⟩ ⟨ht, _⟩
    rcases ht.2.eq_or_lt with rfl | ht_lt
    · dsimp only [Φ]
      rw [Complex.ofReal_one, one_mul, add_sub_cancel]
      exact B.param_mem_resolventSet hA s
    · refine spectrum.notMem_iff.mp fun hsp ↦ ?_
      have hz_K : Φ (t, s) ∈ closure A.numericalRange :=
        A.spectrum_subset_closure_numericalRange hsp
      have hw_Ω := hmargin t ht.1 ht_lt (Φ (t, s)) hz_K
      have htc0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
      have hw_eq : z₀ + ((t : ℂ)⁻¹) * (Φ (t, s) - z₀) = B.param s := by
        dsimp only [Φ]
        rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ htc0, one_mul, add_sub_cancel]
      exact B.param_notMem_domain s (hw_eq ▸ hw_Ω)
  let G : ℝ × ℝ → H →L[ℂ] H := fun p ↦
    (f (Φ p) * ((p.1 : ℂ) * deriv B.param p.2)) • resolvent A (Φ p)
  have hG_cont : ContinuousOn G D_box := by
    have hf_comp : ContinuousOn (fun p ↦ f (Φ p)) D_box :=
      hf.continuousOn.comp hΦ_cont.continuousOn hΦ_cl
    have hd_comp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * deriv B.param p.2) D_box :=
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (B.continuous_deriv_param.comp continuous_snd)).continuousOn
    have hres_comp : ContinuousOn (fun p ↦ resolvent A (Φ p)) D_box :=
      (spectrum.differentiableOn_resolvent A).continuousOn.comp hΦ_cont.continuousOn hΦ_res
    exact (hf_comp.mul hd_comp).smul hres_comp
  have hG_uc := Metric.uniformContinuousOn_iff.mp
    (hD_compact.uniformContinuousOn_of_continuous hG_cont)
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hG_uc (ε / B.arcLength) (div_pos hε B.arcLength_pos)
  let r : ℝ := max ((r₀ + 1) / 2) (1 - δ / 2)
  have hr_ge : r₀ ≤ r := (by linarith : r₀ ≤ (r₀ + 1) / 2).trans (le_max_left _ _)
  have hr_lt : r < 1 := max_lt (by linarith) (sub_lt_self 1 (half_pos hδ_pos))
  have hr_pos : 0 < r := by linarith
  rw [dist_eq_norm,
    ← B.radial_resolvent_integral_eq_evalOnOpen hA hz₀ hr_pos hr_lt (hmargin r hr_ge hr_lt)
      hf.differentiableOn,
    operatorCauchy_def, ← smul_sub, norm_smul]
  have hinv_le : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hint_1 : IntervalIntegrable (fun s ↦ G (1, s)) volume 0 B.arcLength :=
    (hG_cont.comp (Continuous.prodMk_right 1).continuousOn fun s hs ↦ by
      rw [uIcc_of_le B.arcLength_pos.le] at hs
      exact ⟨⟨by linarith, le_rfl⟩, hs⟩).intervalIntegrable
  have hint_r : IntervalIntegrable (fun s ↦ G (r, s)) volume 0 B.arcLength :=
    (hG_cont.comp (Continuous.prodMk_right r).continuousOn fun s hs ↦ by
      rw [uIcc_of_le B.arcLength_pos.le] at hs
      exact ⟨⟨hr_ge, hr_lt.le⟩, hs⟩).intervalIntegrable
  have hg1_eq : (fun s ↦ (f (B.param s) * deriv B.param s) • resolvent A (B.param s)) =
      fun s ↦ G (1, s) := by
    ext s; dsimp only [G, Φ]; simp
  rw [hg1_eq]
  change ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
    ‖(∫ s in (0 : ℝ)..B.arcLength, G (1, s)) - (∫ s in (0 : ℝ)..B.arcLength, G (r, s))‖ ≤ ε
  rw [← intervalIntegral.integral_sub hint_1 hint_r]
  have hint_le : ‖∫ s in (0 : ℝ)..B.arcLength, (G (1, s) - G (r, s))‖ ≤
      (ε / B.arcLength) * |B.arcLength - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le B.arcLength_pos.le] at hs
    have hs_Icc : s ∈ Icc (0 : ℝ) B.arcLength := Ioc_subset_Icc_self hs
    rw [← dist_eq_norm]
    have hdist_1r : dist ((1 : ℝ), s) (r, s) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hr_lt)]
      have hle : 1 - δ / 2 ≤ r := le_max_right _ _
      linarith [half_lt_self hδ_pos]
    exact (hδ (1, s) ⟨⟨by linarith, le_rfl⟩, hs_Icc⟩ (r, s) ⟨⟨hr_ge, hr_lt.le⟩, hs_Icc⟩
      hdist_1r).le
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
        ‖∫ s in (0 : ℝ)..B.arcLength, (G (1, s) - G (r, s))‖
      ≤ 1 * ((ε / B.arcLength) * |B.arcLength - 0|) :=
        mul_le_mul hinv_le hint_le (norm_nonneg _) zero_le_one
    _ = ε := by
        rw [one_mul, sub_zero, abs_of_pos B.arcLength_pos,
          div_mul_cancel₀ _ B.arcLength_pos.ne']

/-- **Operator Double-Layer Mass Identity**: for
$\overline{W(A)} \subseteq \Omega$, $\int_0^L \mu(\sigma(s), A)\,ds = 2 I$. -/
theorem integral_operatorDoubleLayerKernel_eq_two {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) :
    ∫ s in (0 : ℝ)..B.arcLength,
      A.operatorDoubleLayerKernel (B.param s) (B.outwardNormal s) =
      (2 : ℝ) • (1 : H →L[ℂ] H) := by
  have h1 := B.symmetrizedCauchyOp_eq_integral_operatorDoubleLayerKernel hA
    (continuousOn_const (c := (1 : ℂ)))
  simp only [one_smul] at h1
  rw [← h1, symmetrizedCauchyOp_def]
  have hc1 : B.operatorCauchy (fun _ ↦ (1 : ℂ)) A = 1 := by
    rw [B.operatorCauchy_eq_evalOnOpen hA diffContOnCl_const, A.evalOnOpen_one]
  have hstar1 : (star ∘ fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by ext; simp
  rw [hstar1, hc1, ← ContinuousLinearMap.star_eq_adjoint, star_one]
  ext x
  simp [two_smul]

/-- Evaluation of $(\sigma - w)^{-1}$ on $\Omega$ for $\sigma \notin \Omega$ equals the resolvent
$(\sigma - A)^{-1}$. -/
private theorem evalOnOpen_inv_sub_eq_resolvent {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) {σ : ℂ} (hσ : σ ∉ Ω)
    (hq : DifferentiableOn ℂ (fun w ↦ (σ - w)⁻¹) Ω) :
    A.evalOnOpen B.isOpen_domain hA (fun w ↦ (σ - w)⁻¹) hq = resolvent A σ := by
  let q : ℂ → ℂ := fun w ↦ (σ - w)⁻¹
  let lin : ℂ → ℂ := fun w ↦ σ - id w
  have hlin : DifferentiableOn ℂ lin Ω := (differentiableOn_const σ).sub differentiableOn_id
  have hlin_eval : A.evalOnOpen B.isOpen_domain hA lin hlin =
      algebraMap ℂ (H →L[ℂ] H) σ - A := by
    rw [A.evalOnOpen_sub B.isOpen_domain hA (differentiableOn_const σ) differentiableOn_id,
      A.evalOnOpen_const, A.evalOnOpen_id, Algebra.algebraMap_eq_smul_one]
  have hmul_r : (algebraMap ℂ (H →L[ℂ] H) σ - A) * A.evalOnOpen B.isOpen_domain hA q hq = 1 := by
    rw [← hlin_eval, ← A.evalOnOpen_mul B.isOpen_domain hA hlin hq]
    have hcongr : TauCeti.HolomorphicFunctions.of ⟨Ω, B.isOpen_domain⟩ (fun z ↦ lin z * q z)
        (hlin.mul hq) =
        TauCeti.HolomorphicFunctions.of ⟨Ω, B.isOpen_domain⟩ (fun _ ↦ 1)
          (differentiableOn_const 1) := by
      apply Subtype.ext; ext ⟨w, hw⟩
      simp only [TauCeti.HolomorphicFunctions.of_apply, lin, q, id_eq]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr fun heq ↦ hσ (heq ▸ hw))
    rw [A.evalOnOpen_def, hcongr, ← A.evalOnOpen_def B.isOpen_domain hA, A.evalOnOpen_one]
  have hmul_l : A.evalOnOpen B.isOpen_domain hA q hq * (algebraMap ℂ (H →L[ℂ] H) σ - A) = 1 := by
    rw [← hlin_eval, ← A.evalOnOpen_mul B.isOpen_domain hA hq hlin]
    have hcongr : TauCeti.HolomorphicFunctions.of ⟨Ω, B.isOpen_domain⟩ (fun z ↦ q z * lin z)
        (hq.mul hlin) =
        TauCeti.HolomorphicFunctions.of ⟨Ω, B.isOpen_domain⟩ (fun _ ↦ 1)
          (differentiableOn_const 1) := by
      apply Subtype.ext; ext ⟨w, hw⟩
      simp only [TauCeti.HolomorphicFunctions.of_apply, lin, q, id_eq]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr fun heq ↦ hσ (heq ▸ hw))
    rw [A.evalOnOpen_def, hcongr, ← A.evalOnOpen_def B.isOpen_domain hA, A.evalOnOpen_one]
  let u : (H →L[ℂ] H)ˣ :=
    { val := algebraMap ℂ (H →L[ℂ] H) σ - A
      inv := A.evalOnOpen B.isOpen_domain hA q hq
      val_inv := hmul_r
      inv_val := hmul_l }
  have hu_eq : (u : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) σ - A := rfl
  rw [resolvent, ← hu_eq, Ring.inverse_unit]
  rfl

/-- **Szegő Idempotence**: for $\overline{W(A)} \subseteq \Omega$ and
$f \in \mathcal{A}(\Omega)$, $C(\overline{f}, A) = g(A)$ where
$g = B.\text{conjugateCauchyExtension } f \in \mathcal{A}(\Omega)$. -/
theorem operatorCauchy_conj_eq_evalOnOpen_conjugateCauchyExtension {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    B.operatorCauchy (star ∘ f) A =
      A.evalOnOpen B.isOpen_domain hA (B.conjugateCauchyExtension f)
        (B.diffContOnCl_conjugateCauchyExtension hf).differentiableOn := by
  obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
  obtain ⟨r, hr_lo, hr_lt, hmargin⟩ := B.exists_radial_margin_for_numericalRange hA (z₀ := z₀)
  have hr_pos : 0 < r := by linarith
  let γ : ℝ → ℂ := fun t ↦ z₀ + (r : ℂ) * (B.param t - z₀)
  have hγ_c1 : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_const.mul
      ((B.contDiff_param.of_le (m := 1) (by decide)).sub contDiff_const))
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 B.arcLength :=
    hγ_c1.contDiffOn.absolutelyContinuousOnInterval
  have hγ_closed : γ 0 = γ B.arcLength := by
    dsimp only [γ]; have hp := B.periodic_param 0; rw [zero_add] at hp; rw [hp]
  have hγ_deriv : ∀ t : ℝ, deriv γ t = (r : ℂ) * deriv B.param t := by
    intro t
    have hd : HasDerivAt γ ((r : ℂ) * deriv B.param t) t := by
      change HasDerivAt (fun u ↦ z₀ + (r : ℂ) * (B.param u - z₀)) _ t
      exact (((B.differentiable_param t).hasDerivAt.sub_const z₀).const_mul (r : ℂ)).const_add z₀
    exact hd.deriv
  have hB_ac : AbsolutelyContinuousOnInterval B.param 0 B.arcLength :=
    (B.contDiff_param.of_le (m := 1) (by decide)).contDiffOn.absolutelyContinuousOnInterval
  have hB_closed : B.param 0 = B.param B.arcLength := by
    have hp := B.periodic_param 0; rw [zero_add] at hp; exact hp.symm
  let C_bdry : TauCeti.Contour.Cycle :=
    FreeAddCommGroup.of (TauCeti.Contour.AbsolutelyContinuousClosedCurve.of B.param hB_ac hB_closed)
  let D_rad : TauCeti.Contour.Cycle :=
    FreeAddCommGroup.of (TauCeti.Contour.AbsolutelyContinuousClosedCurve.of γ hγ_ac hγ_closed)
  have htrace_C : C_bdry.trace ⊆ frontier Ω := by
    rw [TauCeti.Contour.Cycle.trace_of_raw]
    rintro _ ⟨s, _, rfl⟩; exact B.param_mem_frontier s
  have hγ_in_Ω : ∀ t : ℝ, γ t ∈ Ω := by
    intro t
    have hc : γ t = (1 - r) • z₀ + r • B.param t := by
      dsimp only [γ]; simp only [Complex.real_smul]; push_cast; ring
    rw [hc]
    exact interior_subset (B.convex_domain.combo_interior_closure_mem_interior
      (by rwa [B.isOpen_domain.interior_eq]) (B.param_mem_closure t)
      (sub_pos.mpr hr_lt) hr_pos.le (sub_add_cancel 1 r))
  have hγ_res : ∀ t : ℝ, γ t ∈ resolventSet ℂ A := fun t ↦
    spectrum.notMem_iff.mp fun hsp ↦ by
    have hz_K := A.spectrum_subset_closure_numericalRange hsp
    have hw_Ω := hmargin r le_rfl hr_lt (γ t) hz_K
    have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hw_eq : z₀ + ((r : ℂ)⁻¹) * (γ t - z₀) = B.param t := by
      dsimp only [γ]
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hrc0, one_mul, add_sub_cancel]
    exact B.param_notMem_domain t (hw_eq ▸ hw_Ω)
  have htrace_D : D_rad.trace ⊆ Ω ∩ resolventSet ℂ A := by
    rw [TauCeti.Contour.Cycle.trace_of_raw]
    rintro _ ⟨t, _, rfl⟩; exact ⟨hγ_in_Ω t, hγ_res t⟩
  let F : ℂ → ℂ → H →L[ℂ] H := fun σ w ↦
    (star (f σ) * (σ - w)⁻¹) • resolvent A w
  have hF_cont : ContinuousOn (Function.uncurry F) (C_bdry.trace ×ˢ D_rad.trace) := by
    have hcf : ContinuousOn (fun p : ℂ × ℂ ↦ star (f p.1)) (C_bdry.trace ×ˢ D_rad.trace) :=
      (continuous_star.comp_continuousOn
        (hf.continuousOn.mono frontier_subset_closure)).comp continuousOn_fst
        fun p hp ↦ htrace_C hp.1
    have hinv : ContinuousOn (fun p : ℂ × ℂ ↦ (p.1 - p.2)⁻¹) (C_bdry.trace ×ˢ D_rad.trace) :=
      (continuousOn_fst.sub continuousOn_snd).inv₀ fun p hp ↦ sub_ne_zero.mpr fun heq ↦ by
        have hfr := htrace_C hp.1
        rw [B.isOpen_domain.frontier_eq] at hfr
        exact hfr.2 (heq ▸ (htrace_D hp.2).1)
    have hres : ContinuousOn (fun p : ℂ × ℂ ↦ resolvent A p.2)
        (C_bdry.trace ×ˢ D_rad.trace) :=
      (spectrum.differentiableOn_resolvent A).continuousOn.comp continuousOn_snd
        fun p hp ↦ (htrace_D hp.2).2
    exact (hcf.mul hinv).smul hres
  have hswap := TauCeti.Contour.Cycle.integral_integral_swap hF_cont
  have hlhs_eq : B.operatorCauchy (star ∘ f) A =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral
            (fun σ ↦ TauCeti.Contour.Cycle.integral (F σ) D_rad) C_bdry) := by
    rw [TauCeti.Contour.Cycle.integral_of_raw B.param hB_ac hB_closed,
      ← intervalIntegral.integral_smul, operatorCauchy_def]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hres_s : resolvent A (B.param s) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral (fun w ↦ (B.param s - w)⁻¹ • resolvent A w)
            D_rad := by
      have hq_s : DifferentiableOn ℂ (fun w ↦ (B.param s - w)⁻¹) Ω :=
        ((differentiableOn_const (B.param s)).sub differentiableOn_id).inv fun w hw ↦
          sub_ne_zero.mpr (B.param_ne_of_mem hw s)
      rw [← B.evalOnOpen_inv_sub_eq_resolvent hA (B.param_notMem_domain s) hq_s,
        ← B.radial_resolvent_integral_eq_evalOnOpen hA hz₀ hr_pos hr_lt (hmargin r le_rfl hr_lt),
        TauCeti.Contour.Cycle.integral_of_raw γ hγ_ac hγ_closed]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hγ_deriv t, smul_smul, mul_comm ((B.param s - γ t)⁻¹)]
    have hpull : TauCeti.Contour.Cycle.integral (F (B.param s)) D_rad =
        star (f (B.param s)) •
          TauCeti.Contour.Cycle.integral (fun w ↦ (B.param s - w)⁻¹ • resolvent A w)
            D_rad := by
      have hcongr_F : TauCeti.Contour.Cycle.integral (F (B.param s)) D_rad =
          TauCeti.Contour.Cycle.integral
            (fun w ↦ star (f (B.param s)) • ((B.param s - w)⁻¹ • resolvent A w))
            D_rad := by
        refine TauCeti.Contour.Cycle.integral_congr fun w _ ↦ ?_
        dsimp only [F]; rw [mul_smul]
      rw [hcongr_F, TauCeti.Contour.Cycle.integral_smul]
    rw [hpull, hres_s, Function.comp_apply, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hrhs_eq : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun w ↦ TauCeti.Contour.Cycle.integral (fun σ ↦ F σ w) C_bdry) D_rad) =
      A.evalOnOpen B.isOpen_domain hA (B.conjugateCauchyExtension f)
        (B.diffContOnCl_conjugateCauchyExtension hf).differentiableOn := by
    rw [← B.radial_resolvent_integral_eq_evalOnOpen hA hz₀ hr_pos hr_lt (hmargin r le_rfl hr_lt)
      (B.diffContOnCl_conjugateCauchyExtension hf).differentiableOn]
    congr 1
    rw [TauCeti.Contour.Cycle.integral_of_raw γ hγ_ac hγ_closed, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hinner : TauCeti.Contour.Cycle.integral (fun σ ↦ F σ (γ t)) C_bdry =
        (2 * (Real.pi : ℂ) * Complex.I * B.conjugateCauchyExtension f (γ t)) •
          resolvent A (γ t) := by
      rw [TauCeti.Contour.Cycle.integral_smul_const,
        B.conjugateCauchyExtension_of_mem (hγ_in_Ω t), B.cauchyTransform_def, ← mul_assoc,
        mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul,
        TauCeti.Contour.Cycle.integral_of_raw B.param hB_ac hB_closed]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_eq_mul, Function.comp_apply]
      ring
    rw [hinner, hγ_deriv t, smul_smul, smul_smul]
    dsimp only [γ]
    congr 1
    have h2pi := Complex.two_pi_I_ne_zero
    field_simp [h2pi]
  rw [hlhs_eq, hswap, hrhs_eq]

/-- Algebraic identification $S(f, A) = f(A) + g(A)^*$. -/
theorem symmetrizedCauchyOp_eq_evalOnOpen_add_adjoint {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    B.symmetrizedCauchyOp f A =
      A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn +
        (A.evalOnOpen B.isOpen_domain hA (B.conjugateCauchyExtension f)
          (B.diffContOnCl_conjugateCauchyExtension hf).differentiableOn).adjoint := by
  rw [symmetrizedCauchyOp_def, B.operatorCauchy_eq_evalOnOpen hA hf,
    B.operatorCauchy_conj_eq_evalOnOpen_conjugateCauchyExtension hA hf]

/-- For $\overline{W(A)} \subseteq \Omega$
and $\varphi \in \mathcal{C}(\partial \Omega)$,
$\|S(\varphi, A)\| \le 2 \|\varphi\|_{\partial \Omega}$. -/
theorem norm_symmetrizedCauchyOp_le {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ (frontier Ω)) :
    ‖B.symmetrizedCauchyOp φ A‖ ≤ 2 * uniformNormOn φ (frontier Ω) := by
  rw [B.symmetrizedCauchyOp_eq_integral_operatorDoubleLayerKernel hA hφ]
  have hK_fr : IsCompact (frontier Ω) :=
    B.isBounded_domain.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  have hφ_cont : Continuous (fun s ↦ φ (B.param s)) :=
    hφ.comp_continuous B.continuous_param B.param_mem_frontier
  have hμ_cont := B.continuous_operatorDoubleLayerKernel hA
  refine ContinuousLinearMap.norm_doubleLayerOp_le_of_mass_le B.arcLength_pos.le (by norm_num)
    (uniformNormOn_nonneg φ (frontier Ω))
    (hμ_cont.intervalIntegrable 0 B.arcLength)
    ((hφ_cont.smul hμ_cont).intervalIntegrable 0 B.arcLength)
    (fun s _ ↦ A.isPositive_operatorDoubleLayerKernel
      fun _ hz ↦ B.mem_tangentHalfPlane_of_mem (hA hz) s)
    (fun u hu ↦ ?_)
    (fun s _ ↦ norm_le_uniformNormOn_of_isCompact hK_fr hφ (B.param_mem_frontier s))
  rw [B.integral_operatorDoubleLayerKernel_eq_two hA,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply,
    one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  norm_num

end SmoothConvexBoundary
end Complex
