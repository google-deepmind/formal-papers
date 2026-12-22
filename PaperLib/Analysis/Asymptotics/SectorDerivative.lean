module

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import PaperLib.Analysis.Complex.SectorPolynomial
public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rotated Complex Sectors, Proportional Cauchy Bounds, and Sectorial Differentiation

This module builds on `Complex.rotatedOpenSector` and `Complex.rotatedClosedSector` (from
`PaperLib.Analysis.Complex.SectorPolynomial`) to develop truncated rotated complex sectors,
proportional-radius subsector disk inclusions, proportional Cauchy derivative bounds for
holomorphic functions with power growth or decay at infinity, sectorial filters at infinity,
holomorphic differentiation of rotated complex power scales, Wasow's Theorem 8.8 on term-by-term
differentiation of finite-order and all-orders Poincaré asymptotic expansions along integer
inverse-power and rotated fractional complex-power scales, and concrete rational and
boundary-shrinking sharpness witnesses.

## Main declarations

- **Truncated rotated complex sectors and rotation/ray API (`Complex`)**:
  `Complex.truncatedRotatedOpenSector`, `Complex.truncatedRotatedClosedSector`,
  `Complex.isOpen_truncatedRotatedOpenSector`, `Complex.isClosed_truncatedRotatedClosedSector`,
  `Complex.sectorRay_mem_rotatedOpenSector`, `Complex.sectorRay_mem_rotatedClosedSector`.
- **Proportional subsector disk inclusion and Cauchy derivative bounds (`Complex`)**:
  `Complex.exists_closedBall_subset_truncatedRotatedOpenSector`,
  `Complex.norm_deriv_le_rpow_of_truncatedRotatedOpenSector`,
  `Complex.norm_iteratedDeriv_le_rpow_of_truncatedRotatedOpenSector`.
- **Sectorial filters at infinity and rotated complex-power scales (`Asymptotics`)**:
  `Asymptotics.sectorAtInfFilter`, `Asymptotics.closedSectorAtInfFilter`,
  `Asymptotics.sectorAtInfFilter_neBot`, `Asymptotics.closedSectorAtInfFilter_neBot`,
  `Asymptotics.sectorCpowScale`, `Asymptotics.isAsymptoticScale_inv_pow_sectorAtInfFilter`,
  `Asymptotics.isAsymptoticScale_sectorCpowScale_sectorAtInfFilter`,
  `Asymptotics.hasDerivAt_sectorCpowScale_of_mem_rotatedOpenSector`,
  `Asymptotics.iteratedDeriv_sectorCpowScale_of_mem_rotatedOpenSector`.
- **Wasow's sectorial differentiation theorem (`Asymptotics`)**:
  `Asymptotics.HasPoincareExpansion.deriv_sector_inv_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.deriv_sector_inv_pow`,
  `Asymptotics.HasPoincareExpansion.iteratedDeriv_sector_inv_pow`,
  `Asymptotics.HasAllOrdersPoincareExpansion.iteratedDeriv_sector_inv_pow`,
  `Asymptotics.HasPoincareExpansion.deriv_sectorCpowScale`,
  `Asymptotics.HasAllOrdersPoincareExpansion.deriv_sectorCpowScale`,
  `Asymptotics.HasPoincareExpansion.iteratedDeriv_sectorCpowScale`,
  `Asymptotics.HasAllOrdersPoincareExpansion.iteratedDeriv_sectorCpowScale`.
- **Rational positive witness and boundary-shrinking sharpness counterexample (`Asymptotics`)**:
  `Asymptotics.hasAllOrdersPoincareExpansion_inv_one_add_closedSectorAtInfFilter`,
  `Asymptotics.hasAllOrdersPoincareExpansion_deriv_inv_one_add_closedSectorAtInfFilter`,
  `Asymptotics.hasPoincareExpansion_inv_mul_exp_neg_sq`,
  `Asymptotics.not_isBigO_deriv_inv_mul_exp_neg_sq`,
  `Asymptotics.not_hasPoincareExpansion_deriv_inv_mul_exp_neg_sq`.

## References

* Joshua Holroyd, Nalini Joshi, *On the Perturbed Second Painlevé Equation*, arXiv:2209.01523
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Metric Filter Finset
open scoped Topology BigOperators

namespace Complex

/-! ### 1. Rotated and Truncated Complex Sectors -/

section RotatedSectors

private lemma norm_exp_neg_ofReal_mul_I (θ : ℝ) :
    ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
  have hrew : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hrew, norm_exp_ofReal_mul_I]

private lemma exp_mul_I_mem_closedSector {ω s : ℝ} (hs : |s| ≤ ω) :
    Complex.exp ((s : ℂ) * Complex.I) ∈ closedSector ω := by
  rw [mem_closedSector_iff]; right
  rcases lt_or_ge ω Real.pi with hω | hω
  · have h := abs_lt.mp (hs.trans_lt hω)
    have harg : (Complex.exp ((s : ℂ) * Complex.I)).arg = s := by
      rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I ⟨h.1, h.2.le⟩
    rwa [harg]
  · exact (abs_arg_le_pi _).trans hω

private lemma ofReal_mul_mem_closedSector {ω t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ closedSector ω) : (t : ℂ) * z ∈ closedSector ω := by
  rw [mem_closedSector_iff] at hz ⊢
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · left; simp
  · rcases hz with rfl | harg
    · left; simp
    · right; rwa [arg_ofReal_mul ht_pos z]

/-- The truncated rotated open sector
$\Sigma(\theta_0, \delta; R) = \{z \in \Sigma(\theta_0, \delta) : \|z\| > R\}$. -/
def truncatedRotatedOpenSector (θ₀ δ R : ℝ) : Set ℂ :=
  {z : ℂ | R < ‖z‖ ∧ z ∈ rotatedOpenSector θ₀ δ}

lemma truncatedRotatedOpenSector_def (θ₀ δ R : ℝ) :
    truncatedRotatedOpenSector θ₀ δ R = {z : ℂ | R < ‖z‖ ∧ z ∈ rotatedOpenSector θ₀ δ} := rfl

@[simp, grind =]
lemma mem_truncatedRotatedOpenSector_iff {θ₀ δ R : ℝ} {z : ℂ} :
    z ∈ truncatedRotatedOpenSector θ₀ δ R ↔ R < ‖z‖ ∧ z ∈ rotatedOpenSector θ₀ δ := Iff.rfl

/-- The truncated rotated closed sector
$\overline{\Sigma}(\theta_0, \delta; R) =
\{z \in \overline{\Sigma}(\theta_0, \delta) : \|z\| \ge R\}$. -/
def truncatedRotatedClosedSector (θ₀ δ R : ℝ) : Set ℂ :=
  {z : ℂ | R ≤ ‖z‖ ∧ z ∈ rotatedClosedSector θ₀ δ}

lemma truncatedRotatedClosedSector_def (θ₀ δ R : ℝ) :
    truncatedRotatedClosedSector θ₀ δ R = {z : ℂ | R ≤ ‖z‖ ∧ z ∈ rotatedClosedSector θ₀ δ} := rfl

@[simp, grind =]
lemma mem_truncatedRotatedClosedSector_iff {θ₀ δ R : ℝ} {z : ℂ} :
    z ∈ truncatedRotatedClosedSector θ₀ δ R ↔ R ≤ ‖z‖ ∧ z ∈ rotatedClosedSector θ₀ δ := Iff.rfl

@[simp]
lemma truncatedRotatedOpenSector_zero_left (δ R : ℝ) :
    truncatedRotatedOpenSector 0 δ R = truncatedSector δ R := by
  ext z; simp [mem_truncatedSector_iff]

/-- Every truncated rotated open sector $\Sigma(\theta_0, \delta; R)$ is open in $\mathbb{C}$. -/
theorem isOpen_truncatedRotatedOpenSector (θ₀ δ R : ℝ) :
    IsOpen (truncatedRotatedOpenSector θ₀ δ R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_rotatedOpenSector θ₀ δ)

/-- Every truncated rotated closed sector $\overline{\Sigma}(\theta_0, \delta; R)$ is closed in
$\mathbb{C}$. -/
theorem isClosed_truncatedRotatedClosedSector (θ₀ δ R : ℝ) :
    IsClosed (truncatedRotatedClosedSector θ₀ δ R) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_rotatedClosedSector θ₀ δ)

lemma zero_mem_rotatedClosedSector (θ₀ δ : ℝ) : (0 : ℂ) ∈ rotatedClosedSector θ₀ δ := by simp

lemma ne_zero_of_mem_rotatedOpenSector {θ₀ δ : ℝ} {z : ℂ}
    (hz : z ∈ rotatedOpenSector θ₀ δ) : z ≠ 0 :=
  (mem_rotatedOpenSector_iff.mp hz).1

lemma ne_zero_of_mem_truncatedRotatedOpenSector {θ₀ δ R : ℝ} {z : ℂ}
    (hz : z ∈ truncatedRotatedOpenSector θ₀ δ R) : z ≠ 0 :=
  ne_zero_of_mem_rotatedOpenSector hz.2

lemma rotatedOpenSector_subset_rotatedClosedSector (θ₀ δ : ℝ) :
    rotatedOpenSector θ₀ δ ⊆ rotatedClosedSector θ₀ δ :=
  fun _ hz ↦ mul_exp_neg_mem_closedSector_iff.mp
    (openSector_subset_closedSector δ (mul_exp_neg_mem_openSector_iff.mpr hz))

lemma rotatedClosedSector_diff_zero_subset_rotatedOpenSector {θ₀ δ' δ : ℝ} (hδ : δ' < δ)
    {z : ℂ} (hz : z ∈ rotatedClosedSector θ₀ δ') (hz0 : z ≠ 0) :
    z ∈ rotatedOpenSector θ₀ δ := by
  rw [mem_rotatedOpenSector_iff]
  exact ⟨hz0, ((mem_rotatedClosedSector_iff.mp hz).resolve_left hz0).trans_lt hδ⟩

lemma rotatedOpenSector_mono {θ₀ δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    rotatedOpenSector θ₀ δ₁ ⊆ rotatedOpenSector θ₀ δ₂ :=
  fun _ hz ↦ mul_exp_neg_mem_openSector_iff.mp
    (openSector_mono h (mul_exp_neg_mem_openSector_iff.mpr hz))

lemma rotatedClosedSector_mono {θ₀ δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    rotatedClosedSector θ₀ δ₁ ⊆ rotatedClosedSector θ₀ δ₂ :=
  fun _ hz ↦ mul_exp_neg_mem_closedSector_iff.mp
    (closedSector_mono h (mul_exp_neg_mem_closedSector_iff.mpr hz))

lemma truncatedRotatedOpenSector_mono {θ₀ δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₂ ≤ R₁) :
    truncatedRotatedOpenSector θ₀ δ₁ R₁ ⊆ truncatedRotatedOpenSector θ₀ δ₂ R₂ :=
  fun _ hz ↦ ⟨lt_of_le_of_lt hR hz.1, rotatedOpenSector_mono hδ hz.2⟩

lemma truncatedRotatedClosedSector_mono {θ₀ δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₂ ≤ R₁) :
    truncatedRotatedClosedSector θ₀ δ₁ R₁ ⊆ truncatedRotatedClosedSector θ₀ δ₂ R₂ :=
  fun _ hz ↦ ⟨hR.trans hz.1, rotatedClosedSector_mono hδ hz.2⟩

lemma truncatedRotatedOpenSector_subset_rotatedOpenSector (θ₀ δ R : ℝ) :
    truncatedRotatedOpenSector θ₀ δ R ⊆ rotatedOpenSector θ₀ δ := fun _ hz ↦ hz.2

lemma truncatedRotatedClosedSector_subset_rotatedClosedSector (θ₀ δ R : ℝ) :
    truncatedRotatedClosedSector θ₀ δ R ⊆ rotatedClosedSector θ₀ δ := fun _ hz ↦ hz.2

lemma truncatedRotatedOpenSector_subset_truncatedRotatedClosedSector (θ₀ δ R : ℝ) :
    truncatedRotatedOpenSector θ₀ δ R ⊆ truncatedRotatedClosedSector θ₀ δ R :=
  fun _ hz ↦ ⟨hz.1.le, rotatedOpenSector_subset_rotatedClosedSector θ₀ δ hz.2⟩

lemma truncatedRotatedClosedSector_subset_truncatedRotatedOpenSector {θ₀ δ' δ R₀ R₁ : ℝ}
    (hδ : δ' < δ) (hR₀ : 0 ≤ R₀) (hR : R₀ < R₁) :
    truncatedRotatedClosedSector θ₀ δ' R₁ ⊆ truncatedRotatedOpenSector θ₀ δ R₀ :=
  fun _ hz ↦ ⟨hR.trans_le hz.1, rotatedClosedSector_diff_zero_subset_rotatedOpenSector hδ hz.2
    (norm_pos_iff.mp ((hR₀.trans_lt hR).trans_le hz.1))⟩

private lemma sectorRay_mul_exp_neg_eq (θ₀ γ t : ℝ) :
    sectorRay γ t * Complex.exp (-(θ₀ : ℂ) * Complex.I) = sectorRay (γ - θ₀) t := by
  rw [sectorRay_def, sectorRay_def, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- An oriented ray $\rho_\gamma(t) = t \mathrm{e}^{\mathrm{i}\gamma}$ with $t > 0$ and
$|\gamma - \theta_0| < \delta$ belongs to $\Sigma(\theta_0, \delta)$. -/
theorem sectorRay_mem_rotatedOpenSector {θ₀ δ γ t : ℝ} (ht : 0 < t) (hγ : |γ - θ₀| < δ) :
    sectorRay γ t ∈ rotatedOpenSector θ₀ δ := by
  rw [← mul_exp_neg_mem_openSector_iff, sectorRay_mul_exp_neg_eq]
  exact sectorRay_mem_openSector ht hγ

/-- An oriented ray $\rho_\gamma(t) = t \mathrm{e}^{\mathrm{i}\gamma}$ with $t \ge 0$ and
$|\gamma - \theta_0| \le \delta$ belongs to $\overline{\Sigma}(\theta_0, \delta)$. -/
theorem sectorRay_mem_rotatedClosedSector {θ₀ δ γ t : ℝ} (ht : 0 ≤ t) (hγ : |γ - θ₀| ≤ δ) :
    sectorRay γ t ∈ rotatedClosedSector θ₀ δ := by
  rw [← mul_exp_neg_mem_closedSector_iff, sectorRay_mul_exp_neg_eq, sectorRay_def]
  exact ofReal_mul_mem_closedSector ht (exp_mul_I_mem_closedSector hγ)

private lemma mul_exp_mul_I_mul_exp_neg (θ₀ α : ℝ) (z : ℂ) :
    z * Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((θ₀ + α : ℝ) : ℂ) * Complex.I) =
      z * Complex.exp (-(θ₀ : ℂ) * Complex.I) := by
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

lemma mul_exp_mul_I_mem_rotatedOpenSector_iff (θ₀ δ α : ℝ) (z : ℂ) :
    z * Complex.exp ((α : ℂ) * Complex.I) ∈ rotatedOpenSector (θ₀ + α) δ ↔
      z ∈ rotatedOpenSector θ₀ δ := by
  rw [← mul_exp_neg_mem_openSector_iff, ← mul_exp_neg_mem_openSector_iff,
    mul_exp_mul_I_mul_exp_neg]

lemma exp_mul_I_mul_mem_rotatedOpenSector_iff (θ₀ δ α : ℝ) (z : ℂ) :
    Complex.exp ((α : ℂ) * Complex.I) * z ∈ rotatedOpenSector (θ₀ + α) δ ↔
      z ∈ rotatedOpenSector θ₀ δ := by
  rw [mul_comm, mul_exp_mul_I_mem_rotatedOpenSector_iff]

lemma mul_exp_mul_I_mem_rotatedClosedSector_iff (θ₀ δ α : ℝ) (z : ℂ) :
    z * Complex.exp ((α : ℂ) * Complex.I) ∈ rotatedClosedSector (θ₀ + α) δ ↔
      z ∈ rotatedClosedSector θ₀ δ := by
  rw [← mul_exp_neg_mem_closedSector_iff, ← mul_exp_neg_mem_closedSector_iff,
    mul_exp_mul_I_mul_exp_neg]

lemma exp_mul_I_mul_mem_rotatedClosedSector_iff (θ₀ δ α : ℝ) (z : ℂ) :
    Complex.exp ((α : ℂ) * Complex.I) * z ∈ rotatedClosedSector (θ₀ + α) δ ↔
      z ∈ rotatedClosedSector θ₀ δ := by
  rw [mul_comm, mul_exp_mul_I_mem_rotatedClosedSector_iff]

lemma mul_exp_mul_I_mem_truncatedRotatedOpenSector_iff (θ₀ δ R α : ℝ) (z : ℂ) :
    z * Complex.exp ((α : ℂ) * Complex.I) ∈ truncatedRotatedOpenSector (θ₀ + α) δ R ↔
      z ∈ truncatedRotatedOpenSector θ₀ δ R := by
  rw [mem_truncatedRotatedOpenSector_iff, mem_truncatedRotatedOpenSector_iff,
    mul_exp_mul_I_mem_rotatedOpenSector_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one]

lemma mul_exp_mul_I_mem_truncatedRotatedClosedSector_iff (θ₀ δ R α : ℝ) (z : ℂ) :
    z * Complex.exp ((α : ℂ) * Complex.I) ∈ truncatedRotatedClosedSector (θ₀ + α) δ R ↔
      z ∈ truncatedRotatedClosedSector θ₀ δ R := by
  rw [mem_truncatedRotatedClosedSector_iff, mem_truncatedRotatedClosedSector_iff,
    mul_exp_mul_I_mem_rotatedClosedSector_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one]

end RotatedSectors

/-! ### 2. Proportional-Ball Inclusion and Sectorial Cauchy Derivative Bounds -/

section ProportionalCauchy

/-- **Proportional-ball subsector inclusion**: for $\theta_0 \in \mathbb{R}$ and
$0 \le \delta' < \delta \le \pi$, there exists $c \in (0, 1)$ such that for every $R \ge 0$ and
every nonzero $z \in \overline{\Sigma}(\theta_0, \delta')$ satisfying
$(1 - c)^{-1} R < \|z\|$, the closed ball $\overline{B}(z, c \|z\|)$ is contained in
$\Sigma(\theta_0, \delta; R)$. -/
theorem exists_closedBall_subset_truncatedRotatedOpenSector (θ₀ : ℝ) {δ' δ : ℝ}
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ ⦃R : ℝ⦄, 0 ≤ R →
      ∀ ⦃z : ℂ⦄, z ∈ rotatedClosedSector θ₀ δ' → z ≠ 0 → (1 - c)⁻¹ * R < ‖z‖ →
        closedBall z (c * ‖z‖) ⊆ truncatedRotatedOpenSector θ₀ δ R := by
  let η : ℝ := min ((δ - δ') / 2) (Real.pi / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hη_lt_pi2 : η < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  let t : ℝ := Real.tan η
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hη_pos hη_lt_pi2
  let c : ℝ := t / (2 + t)
  have hc_pos : 0 < c := by positivity
  have hc_lt_one : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt_one
  have hc_ratio : c / (1 - c) = t / 2 := by
    dsimp only [c]; field_simp [(by linarith : (2 + t : ℝ) ≠ 0)]; ring
  refine ⟨c, ⟨hc_pos, hc_lt_one⟩, fun R hR z hz hz0 hzn w hw ↦ ?_⟩
  have hdist : ‖w - z‖ ≤ c * ‖z‖ := by simpa [mem_closedBall, dist_eq_norm] using hw
  have htri : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
    simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (z - w) w
  have hR_lt_w : R < ‖w‖ := by
    calc R = (1 - c) * ((1 - c)⁻¹ * R) := by rw [← mul_assoc, mul_inv_cancel₀ h1c_pos.ne', one_mul]
      _ < (1 - c) * ‖z‖ := mul_lt_mul_of_pos_left hzn h1c_pos
      _ ≤ ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_lt hR_lt_w)
  refine ⟨hR_lt_w, ?_⟩
  let e : ℂ := Complex.exp (-(θ₀ : ℂ) * Complex.I)
  have he_norm : ‖e‖ = 1 := by simpa [e, neg_mul] using norm_exp_neg_ofReal_mul_I θ₀
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  let z₀ : ℂ := z * e
  let w₀ : ℂ := w * e
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero hz0 he0
  have hw₀_ne : w₀ ≠ 0 := mul_ne_zero hw0 he0
  have hz₀_arg : |z₀.arg| ≤ δ' := (mem_rotatedClosedSector_iff.mp hz).resolve_left hz0
  let u : ℂ := w₀ / z₀
  have hu_mul : z₀ * u = w₀ := mul_div_cancel₀ w₀ hz₀_ne
  have hu_ne : u ≠ 0 := div_ne_zero hw₀_ne hz₀_ne
  have hu_sub : ‖u - 1‖ ≤ c := by
    have hrew : u - 1 = (w - z) * e / z₀ := by
      dsimp only [u, w₀, z₀]; rw [div_sub_one hz₀_ne, sub_mul]
    rw [hrew, norm_div, norm_mul, he_norm, mul_one]
    have hzn_eq : ‖z₀‖ = ‖z‖ := by dsimp only [z₀]; rw [norm_mul, he_norm, mul_one]
    rwa [div_le_iff₀ (norm_pos_iff.mpr hz₀_ne), hzn_eq]
  have hu_re : 1 - c ≤ u.re := by
    have h1 : (1 - u).re ≤ ‖1 - u‖ := (le_abs_self _).trans (Complex.abs_re_le_norm (1 - u))
    rw [norm_sub_rev] at h1; simp only [Complex.sub_re, Complex.one_re] at h1; linarith
  have hu_re_pos : 0 < u.re := h1c_pos.trans_le hu_re
  have hu_im : |u.im| ≤ c := by simpa using (Complex.abs_im_le_norm (u - 1)).trans hu_sub
  have hu_arg_lt_pi2 : |u.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re_pos)
  have htan_eq : Real.tan |u.arg| = |u.im| / u.re := by
    rw [Real.tan_eq_sin_div_cos, ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (abs_arg_le_pi u),
      Real.cos_abs, ← Complex.norm_mul_sin_arg u, ← Complex.norm_mul_cos_arg u, abs_mul,
      abs_of_nonneg (norm_nonneg u), mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hu_ne)]
  have htan_lt : Real.tan |u.arg| < Real.tan η := by
    calc Real.tan |u.arg| = |u.im| / u.re := htan_eq
      _ ≤ c / (1 - c) := div_le_div₀ hc_pos.le hu_im h1c_pos hu_re
      _ = t / 2 := hc_ratio
      _ < t := by linarith
  have hu_arg_lt_η : |u.arg| < η := by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], hη_lt_pi2⟩
      ⟨by linarith [abs_nonneg u.arg, Real.pi_pos], hu_arg_lt_pi2⟩ hge) htan_lt
  have hη_lt : η < δ - δ' := (min_le_left _ _).trans_lt (by linarith)
  have hsum_arg : |z₀.arg + u.arg| < δ := by linarith [abs_add_le z₀.arg u.arg]
  have hsum_pi := abs_lt.mp (hsum_arg.trans_le hδπ)
  rw [mem_rotatedOpenSector_iff]
  refine ⟨hw0, ?_⟩
  change |w₀.arg| < δ
  rwa [← hu_mul, arg_mul hz₀_ne hu_ne ⟨hsum_pi.1, hsum_pi.2.le⟩]

private lemma rpow_sphere_bound {c α : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {z w : ℂ} (hz0 : z ≠ 0)
    (hw : w ∈ sphere z (c * ‖z‖)) :
    ‖w‖ ^ α ≤ max ((1 + c) ^ α) ((1 - c) ^ α) * ‖z‖ ^ α := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  have h1cp : 0 < 1 + c := by linarith [hc.1]
  have hwz : ‖w - z‖ = c * ‖z‖ := by simpa [mem_sphere, dist_eq_norm] using hw
  have hlb : (1 - c) * ‖z‖ ≤ ‖w‖ := by
    have htri : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
      simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (z - w) w
    linarith
  have hub : ‖w‖ ≤ (1 + c) * ‖z‖ := by
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (w - z) z
    linarith
  rcases le_or_gt 0 α with hα | hα
  · calc ‖w‖ ^ α ≤ ((1 + c) * ‖z‖) ^ α := Real.rpow_le_rpow (norm_nonneg w) hub hα
      _ = (1 + c) ^ α * ‖z‖ ^ α := Real.mul_rpow h1cp.le hzn.le
      _ ≤ max ((1 + c) ^ α) ((1 - c) ^ α) * ‖z‖ ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hzn.le α)
  · calc ‖w‖ ^ α ≤ ((1 - c) * ‖z‖) ^ α :=
          Real.rpow_le_rpow_of_nonpos (mul_pos h1c hzn) hlb hα.le
      _ = (1 - c) ^ α * ‖z‖ ^ α := Real.mul_rpow h1c.le hzn.le
      _ ≤ max ((1 + c) ^ α) ((1 - c) ^ α) * ‖z‖ ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hzn.le α)

private lemma sphere_rpow_bound_setup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {θ₀ δ' δ R₀ α M : ℝ} (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (hR₀ : 0 ≤ R₀)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (truncatedRotatedOpenSector θ₀ δ R₀))
    (hbound : ∀ w ∈ truncatedRotatedOpenSector θ₀ δ R₀, ‖f w‖ ≤ M * ‖w‖ ^ α) :
    ∃ c > 0, ∃ R₁ > R₀, ∃ B ≥ 0, ∀ z ∈ truncatedRotatedClosedSector θ₀ δ' R₁,
      0 < ‖z‖ ∧ DiffContOnCl ℂ f (ball z (c * ‖z‖)) ∧
        ∀ w ∈ sphere z (c * ‖z‖), ‖f w‖ ≤ B * ‖z‖ ^ α := by
  obtain ⟨c, hc, hball⟩ := exists_closedBall_subset_truncatedRotatedOpenSector θ₀ hδ'0 hδ'δ hδπ
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  have h1c_inv : 1 < (1 - c)⁻¹ := one_lt_inv_iff₀.mpr ⟨h1c, sub_lt_self 1 hc.1⟩
  let R₁ : ℝ := (1 - c)⁻¹ * (R₀ + 1)
  have hR₁_gt : R₀ < R₁ := by
    calc R₀ < 1 * (R₀ + 1) := by linarith
      _ < (1 - c)⁻¹ * (R₀ + 1) := mul_lt_mul_of_pos_right h1c_inv (by positivity)
  let M' : ℝ := max M 0
  let K : ℝ := max ((1 + c) ^ α) ((1 - c) ^ α)
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hc.1]) α) (le_max_left _ _)
  refine ⟨c, hc.1, R₁, hR₁_gt, M' * K, mul_nonneg (le_max_right _ _) hK_pos.le, fun z hz ↦ ?_⟩
  have hzn_pos : 0 < ‖z‖ := (hR₀.trans_lt hR₁_gt).trans_le hz.1
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzn_pos
  have hzn_gt : (1 - c)⁻¹ * R₀ < ‖z‖ :=
    (mul_lt_mul_of_pos_left (by linarith : R₀ < R₀ + 1) (inv_pos.mpr h1c)).trans_le hz.1
  have hsub := hball hR₀ hz.2 hz0 hzn_gt
  refine ⟨hzn_pos, (hf.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl,
    fun w hw ↦ ?_⟩
  calc ‖f w‖ ≤ M * ‖w‖ ^ α := hbound w (hsub (sphere_subset_closedBall hw))
    _ ≤ M' * ‖w‖ ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg w) α)
    _ ≤ M' * (K * ‖z‖ ^ α) :=
        mul_le_mul_of_nonneg_left (rpow_sphere_bound hc hz0 hw) (le_max_right _ _)
    _ = M' * K * ‖z‖ ^ α := (mul_assoc _ _ _).symm

/-- **Proportional-radius Cauchy bound for the first derivative**: if $0 \le \delta' < \delta \le
\pi$, $0 \le R_0$, and a normed-space-valued function $f : \mathbb{C} \to E$ is holomorphic on
$\Sigma(\theta_0, \delta; R_0)$ with $\|f(w)\| \le M \|w\|^\alpha$ there, then there exist
$R_1 > R_0$ and $M_1 \ge 0$ such that $\|f'(z)\| \le M_1 \|z\|^{\alpha - 1}$ for all
$z \in \overline{\Sigma}(\theta_0, \delta'; R_1)$. -/
theorem norm_deriv_le_rpow_of_truncatedRotatedOpenSector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {θ₀ δ' δ R₀ α M : ℝ} (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (hR₀ : 0 ≤ R₀)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (truncatedRotatedOpenSector θ₀ δ R₀))
    (hbound : ∀ w ∈ truncatedRotatedOpenSector θ₀ δ R₀, ‖f w‖ ≤ M * ‖w‖ ^ α) :
    ∃ R₁ > R₀, ∃ M₁ ≥ 0,
      ∀ z ∈ truncatedRotatedClosedSector θ₀ δ' R₁, ‖deriv f z‖ ≤ M₁ * ‖z‖ ^ (α - 1) := by
  obtain ⟨c, hc, R₁, hR₁, B, hB, hsetup⟩ :=
    sphere_rpow_bound_setup hδ'0 hδ'δ hδπ hR₀ hf hbound
  refine ⟨R₁, hR₁, B / c, div_nonneg hB hc.le, fun z hz ↦ ?_⟩
  obtain ⟨hzn, hdiff, hsphere⟩ := hsetup z hz
  calc ‖deriv f z‖ ≤ B * ‖z‖ ^ α / (c * ‖z‖) :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (mul_pos hc hzn) hdiff hsphere
    _ = B / c * (‖z‖ ^ α / ‖z‖ ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; field_simp [hc.ne', hzn.ne']
    _ = B / c * ‖z‖ ^ (α - 1) := by rw [← Real.rpow_sub hzn]

/-- **Proportional-radius Cauchy bound for iterated derivatives**: if $0 \le \delta' < \delta \le
\pi$, $0 \le R_0$, and $f : \mathbb{C} \to E$ into a complex Banach space $E$ is holomorphic on
$\Sigma(\theta_0, \delta; R_0)$ with $\|f(w)\| \le M \|w\|^\alpha$ there, then for every
$k \in \mathbb{N}$ there exist $R_1 > R_0$ and $M_k \ge 0$ such that
$\|f^{(k)}(z)\| \le M_k \|z\|^{\alpha - k}$ for all
$z \in \overline{\Sigma}(\theta_0, \delta'; R_1)$. -/
theorem norm_iteratedDeriv_le_rpow_of_truncatedRotatedOpenSector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {θ₀ δ' δ R₀ α M : ℝ} (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (hR₀ : 0 ≤ R₀)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (truncatedRotatedOpenSector θ₀ δ R₀))
    (hbound : ∀ w ∈ truncatedRotatedOpenSector θ₀ δ R₀, ‖f w‖ ≤ M * ‖w‖ ^ α) (k : ℕ) :
    ∃ R₁ > R₀, ∃ M_k ≥ 0, ∀ z ∈ truncatedRotatedClosedSector θ₀ δ' R₁,
      ‖iteratedDeriv k f z‖ ≤ M_k * ‖z‖ ^ (α - (k : ℝ)) := by
  obtain ⟨c, hc, R₁, hR₁, B, hB, hsetup⟩ :=
    sphere_rpow_bound_setup hδ'0 hδ'δ hδπ hR₀ hf hbound
  let M_k : ℝ := (k.factorial : ℝ) * B / c ^ k
  refine ⟨R₁, hR₁, M_k,
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (pow_nonneg hc.le k), fun z hz ↦ ?_⟩
  obtain ⟨hzn, hdiff, hsphere⟩ := hsetup z hz
  have hpow : (c * ‖z‖) ^ k = c ^ k * ‖z‖ ^ (k : ℝ) := by rw [mul_pow, Real.rpow_natCast]
  calc ‖iteratedDeriv k f z‖ ≤ (k.factorial : ℝ) * (B * ‖z‖ ^ α) / (c * ‖z‖) ^ k :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (mul_pos hc hzn) hdiff hsphere
    _ = M_k * (‖z‖ ^ α / ‖z‖ ^ (k : ℝ)) := by
        dsimp only [M_k]; rw [hpow]
        field_simp [(pow_pos hc k).ne', (Real.rpow_pos_of_pos hzn k).ne']
    _ = M_k * ‖z‖ ^ (α - (k : ℝ)) := by rw [← Real.rpow_sub hzn]

end ProportionalCauchy

end Complex

namespace Asymptotics

/-! ### 3. Sectorial Filters at Infinity and Rotated Power Scales -/

section FiltersAndScales

/-- The open sectorial filter at infinity
$\mathcal{F}_\infty(\theta_0, \delta) =
\|{\cdot}\|^{-1}(\mathcal{F}_{+\infty}) \sqcap \mathcal{P}(\Sigma(\theta_0, \delta))$. -/
noncomputable def sectorAtInfFilter (θ₀ δ : ℝ) : Filter ℂ :=
  Filter.comap norm Filter.atTop ⊓ Filter.principal (Complex.rotatedOpenSector θ₀ δ)

lemma sectorAtInfFilter_def (θ₀ δ : ℝ) :
    sectorAtInfFilter θ₀ δ =
      Filter.comap norm Filter.atTop ⊓ Filter.principal (Complex.rotatedOpenSector θ₀ δ) := rfl

/-- The closed sectorial filter at infinity
$\overline{\mathcal{F}}_\infty(\theta_0, \delta) =
\|{\cdot}\|^{-1}(\mathcal{F}_{+\infty}) \sqcap \mathcal{P}(\overline{\Sigma}(\theta_0, \delta))$.
-/
noncomputable def closedSectorAtInfFilter (θ₀ δ : ℝ) : Filter ℂ :=
  Filter.comap norm Filter.atTop ⊓ Filter.principal (Complex.rotatedClosedSector θ₀ δ)

lemma closedSectorAtInfFilter_def (θ₀ δ : ℝ) :
    closedSectorAtInfFilter θ₀ δ =
      Filter.comap norm Filter.atTop ⊓ Filter.principal (Complex.rotatedClosedSector θ₀ δ) := rfl

lemma truncatedRotatedOpenSector_mem_sectorAtInfFilter (θ₀ δ R : ℝ) :
    Complex.truncatedRotatedOpenSector θ₀ δ R ∈ sectorAtInfFilter θ₀ δ :=
  Filter.inter_mem_inf (Filter.preimage_mem_comap (Filter.Ioi_mem_atTop R))
    (Filter.mem_principal_self _)

lemma truncatedRotatedClosedSector_mem_closedSectorAtInfFilter (θ₀ δ R : ℝ) :
    Complex.truncatedRotatedClosedSector θ₀ δ R ∈ closedSectorAtInfFilter θ₀ δ :=
  Filter.inter_mem_inf (Filter.preimage_mem_comap (Filter.Ici_mem_atTop R))
    (Filter.mem_principal_self _)

/-- Eventual characterization of `sectorAtInfFilter θ₀ δ` via truncated rotated open sectors. -/
theorem eventually_sectorAtInfFilter_iff {θ₀ δ : ℝ} {p : ℂ → Prop} :
    (∀ᶠ z in sectorAtInfFilter θ₀ δ, p z) ↔
      ∃ R : ℝ, ∀ z ∈ Complex.truncatedRotatedOpenSector θ₀ δ R, p z := by
  rw [sectorAtInfFilter_def, Filter.eventually_inf_principal, Filter.eventually_comap,
    Filter.eventually_atTop]
  exact ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun z hz ↦ hR ‖z‖ hz.1.le z rfl hz.2⟩,
    fun ⟨R, hR⟩ ↦ ⟨R + 1, fun _ hr z hzr hz ↦ hR z ⟨by linarith, hz⟩⟩⟩

/-- Eventual characterization of `closedSectorAtInfFilter θ₀ δ` via truncated rotated closed
sectors. -/
theorem eventually_closedSectorAtInfFilter_iff {θ₀ δ : ℝ} {p : ℂ → Prop} :
    (∀ᶠ z in closedSectorAtInfFilter θ₀ δ, p z) ↔
      ∃ R : ℝ, ∀ z ∈ Complex.truncatedRotatedClosedSector θ₀ δ R, p z := by
  rw [closedSectorAtInfFilter_def, Filter.eventually_inf_principal, Filter.eventually_comap,
    Filter.eventually_atTop]
  exact ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun z hz ↦ hR ‖z‖ hz.1 z rfl hz.2⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, fun _ hr z hzr hz ↦ hR z ⟨hzr ▸ hr, hz⟩⟩⟩

private lemma tendsto_sectorRay_sectorAtInfFilter {θ₀ δ γ : ℝ} (hγ : |γ - θ₀| < δ) :
    Tendsto (Complex.sectorRay γ) atTop (sectorAtInfFilter θ₀ δ) := by
  rw [sectorAtInfFilter_def, Filter.tendsto_inf, Filter.tendsto_comap_iff, Filter.tendsto_principal]
  exact ⟨tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
      (Complex.norm_sectorRay γ ht).symm),
    (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ Complex.sectorRay_mem_rotatedOpenSector ht hγ⟩

private lemma tendsto_sectorRay_closedSectorAtInfFilter {θ₀ δ γ : ℝ} (hγ : |γ - θ₀| ≤ δ) :
    Tendsto (Complex.sectorRay γ) atTop (closedSectorAtInfFilter θ₀ δ) := by
  rw [closedSectorAtInfFilter_def, Filter.tendsto_inf, Filter.tendsto_comap_iff,
    Filter.tendsto_principal]
  exact ⟨tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
      (Complex.norm_sectorRay γ ht).symm),
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ Complex.sectorRay_mem_rotatedClosedSector ht hγ⟩

/-- For $\delta > 0$, the open sectorial filter at infinity $\mathcal{F}_\infty(\theta_0, \delta)$
is nontrivial. -/
theorem sectorAtInfFilter_neBot {θ₀ δ : ℝ} (hδ : 0 < δ) : (sectorAtInfFilter θ₀ δ).NeBot :=
  (tendsto_sectorRay_sectorAtInfFilter (γ := θ₀) (by simpa using hδ)).neBot

/-- For $\delta \ge 0$, the closed sectorial filter at infinity
$\overline{\mathcal{F}}_\infty(\theta_0, \delta)$ is nontrivial. -/
theorem closedSectorAtInfFilter_neBot {θ₀ δ : ℝ} (hδ : 0 ≤ δ) :
    (closedSectorAtInfFilter θ₀ δ).NeBot :=
  (tendsto_sectorRay_closedSectorAtInfFilter (γ := θ₀) (by simpa using hδ)).neBot

lemma sectorAtInfFilter_le_closedSectorAtInfFilter (θ₀ δ : ℝ) :
    sectorAtInfFilter θ₀ δ ≤ closedSectorAtInfFilter θ₀ δ :=
  inf_le_inf_left _
    (Filter.principal_mono.mpr (Complex.rotatedOpenSector_subset_rotatedClosedSector θ₀ δ))

lemma sectorAtInfFilter_mono {θ₀ δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    sectorAtInfFilter θ₀ δ₁ ≤ sectorAtInfFilter θ₀ δ₂ :=
  inf_le_inf_left _ (Filter.principal_mono.mpr (Complex.rotatedOpenSector_mono h))

lemma closedSectorAtInfFilter_mono {θ₀ δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    closedSectorAtInfFilter θ₀ δ₁ ≤ closedSectorAtInfFilter θ₀ δ₂ :=
  inf_le_inf_left _ (Filter.principal_mono.mpr (Complex.rotatedClosedSector_mono h))

/-- When $\delta' < \delta$, the closed sectorial filter
$\overline{\mathcal{F}}_\infty(\theta_0, \delta')$ is finer than the open sectorial filter
$\mathcal{F}_\infty(\theta_0, \delta)$. -/
theorem closedSectorAtInfFilter_le_sectorAtInfFilter {θ₀ δ' δ : ℝ} (h : δ' < δ) :
    closedSectorAtInfFilter θ₀ δ' ≤ sectorAtInfFilter θ₀ δ := by
  rw [Filter.le_def]; intro s hs
  obtain ⟨R, hR⟩ := eventually_sectorAtInfFilter_iff.mp hs
  exact eventually_closedSectorAtInfFilter_iff.mpr
    ⟨max R 0 + 1, fun z hz ↦ hR z (Complex.truncatedRotatedOpenSector_mono le_rfl (le_max_left R 0)
      (Complex.truncatedRotatedClosedSector_subset_truncatedRotatedOpenSector h (le_max_right R 0)
        (by linarith) hz))⟩

/-- The rotated fractional complex-power scale
$\psi_{\theta_0, \gamma, \beta, n}(z) = (z \mathrm{e}^{-\mathrm{i}\theta_0})^{\gamma - \beta n}$. -/
noncomputable def sectorCpowScale (θ₀ γ β : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (z * Complex.exp (-((θ₀ : ℂ) * Complex.I))) ^ (((γ - β * (n : ℝ)) : ℝ) : ℂ)

lemma sectorCpowScale_def (θ₀ γ β : ℝ) :
    sectorCpowScale θ₀ γ β = fun (n : ℕ) z ↦
      (z * Complex.exp (-((θ₀ : ℂ) * Complex.I))) ^ (((γ - β * (n : ℝ)) : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma sectorCpowScale_apply (θ₀ γ β : ℝ) (n : ℕ) (z : ℂ) :
    sectorCpowScale θ₀ γ β n z =
      (z * Complex.exp (-((θ₀ : ℂ) * Complex.I))) ^ (((γ - β * (n : ℝ)) : ℝ) : ℂ) := rfl

/-- For every nonzero $z \in \mathbb{C}$,
$\|\psi_{\theta_0, \gamma, \beta, n}(z)\| = \|z\|^{\gamma - \beta n}$. -/
theorem norm_sectorCpowScale_of_ne_zero (θ₀ γ β : ℝ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖sectorCpowScale θ₀ γ β n z‖ = ‖z‖ ^ (γ - β * (n : ℝ)) := by
  have he_norm : ‖Complex.exp (-((θ₀ : ℂ) * Complex.I))‖ = 1 := by
    have hrew : -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hw0 : z * Complex.exp (-((θ₀ : ℂ) * Complex.I)) ≠ 0 :=
    mul_ne_zero hz (Complex.exp_ne_zero _)
  rw [sectorCpowScale_apply, Complex.norm_cpow_of_ne_zero hw0]; simp [he_norm]

/-- Every term of `sectorCpowScale θ₀ γ β` is nonzero away from $0 \in \mathbb{C}$. -/
theorem sectorCpowScale_ne_zero (θ₀ γ β : ℝ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sectorCpowScale θ₀ γ β n z ≠ 0 :=
  norm_pos_iff.mp <| by
    rw [norm_sectorCpowScale_of_ne_zero θ₀ γ β n hz]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _

private lemma isAsymptoticScale_inv_pow_comap_norm_atTop :
    IsAsymptoticScale (Filter.comap (norm : ℂ → ℝ) Filter.atTop) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) := by
  rw [isAsymptoticScale_iff]; intro n
  have h1 : ∀ᶠ z : ℂ in Filter.comap norm Filter.atTop, 1 ≤ ‖z‖ :=
    Filter.preimage_mem_comap (Filter.Ici_mem_atTop (1 : ℝ))
  refine isLittleO_of_tendsto'
    (h1.mono fun z hz h0 ↦
      absurd (inv_eq_zero.mp h0) (pow_ne_zero n (norm_pos_iff.mp (by linarith)))) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_inv_atTop_zero.comp tendsto_comap).congr' (h1.mono fun z hz ↦ ?_)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq : (z ^ (n + 1))⁻¹ / (z ^ n)⁻¹ = z⁻¹ := by field_simp [hz0]; ring
  dsimp only [Function.comp_apply]; rw [hq, norm_inv]

/-- Reciprocal integer powers $\varphi_n(z) = (z^n)^{-1}$ form an asymptotic scale along
`sectorAtInfFilter θ₀ δ`. -/
theorem isAsymptoticScale_inv_pow_sectorAtInfFilter (θ₀ δ : ℝ) :
    IsAsymptoticScale (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) := by
  rw [isAsymptoticScale_iff]
  exact fun n ↦
    ((isAsymptoticScale_iff.mp isAsymptoticScale_inv_pow_comap_norm_atTop) n).mono inf_le_left

/-- Reciprocal integer powers $\varphi_n(z) = (z^n)^{-1}$ form an asymptotic scale along
`closedSectorAtInfFilter θ₀ δ`. -/
theorem isAsymptoticScale_inv_pow_closedSectorAtInfFilter (θ₀ δ : ℝ) :
    IsAsymptoticScale (closedSectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) := by
  rw [isAsymptoticScale_iff]
  exact fun n ↦
    ((isAsymptoticScale_iff.mp isAsymptoticScale_inv_pow_comap_norm_atTop) n).mono inf_le_left

private lemma isAsymptoticScale_sectorCpowScale_comap_norm_atTop (θ₀ γ : ℝ) {β : ℝ}
    (hβ : 0 < β) :
    IsAsymptoticScale (Filter.comap (norm : ℂ → ℝ) Filter.atTop) (sectorCpowScale θ₀ γ β) := by
  rw [isAsymptoticScale_iff]; intro n
  have h1 : ∀ᶠ z : ℂ in Filter.comap norm Filter.atTop, 1 ≤ ‖z‖ :=
    Filter.preimage_mem_comap (Filter.Ici_mem_atTop (1 : ℝ))
  refine isLittleO_of_tendsto'
    (h1.mono fun z hz h0 ↦
      absurd h0 (sectorCpowScale_ne_zero θ₀ γ β n (norm_pos_iff.mp (by linarith)))) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ((tendsto_rpow_neg_atTop hβ).comp tendsto_comap).congr' (h1.mono fun z hz ↦ ?_)
  have hzn : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzn
  dsimp only [Function.comp_apply]
  rw [norm_div, norm_sectorCpowScale_of_ne_zero θ₀ γ β (n + 1) hz0,
    norm_sectorCpowScale_of_ne_zero θ₀ γ β n hz0, ← Real.rpow_sub hzn]
  congr 1; push_cast; ring

/-- For $\beta > 0$, `sectorCpowScale θ₀ γ β` is an asymptotic scale along
`sectorAtInfFilter θ₀ δ`. -/
theorem isAsymptoticScale_sectorCpowScale_sectorAtInfFilter (θ₀ γ : ℝ) {β : ℝ} (hβ : 0 < β)
    (δ : ℝ) : IsAsymptoticScale (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) := by
  rw [isAsymptoticScale_iff]
  exact fun n ↦
    ((isAsymptoticScale_iff.mp (isAsymptoticScale_sectorCpowScale_comap_norm_atTop θ₀ γ hβ))
      n).mono inf_le_left

/-- For $\beta > 0$, `sectorCpowScale θ₀ γ β` is an asymptotic scale along
`closedSectorAtInfFilter θ₀ δ`. -/
theorem isAsymptoticScale_sectorCpowScale_closedSectorAtInfFilter (θ₀ γ : ℝ) {β : ℝ} (hβ : 0 < β)
    (δ : ℝ) : IsAsymptoticScale (closedSectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) := by
  rw [isAsymptoticScale_iff]
  exact fun n ↦
    ((isAsymptoticScale_iff.mp (isAsymptoticScale_sectorCpowScale_comap_norm_atTop θ₀ γ hβ))
      n).mono inf_le_left

/-- Exact `HasDerivAt` of `sectorCpowScale θ₀ γ β n` at any point $z \in \Sigma(\theta_0, \delta)$
when $\delta \le \pi$. -/
theorem hasDerivAt_sectorCpowScale_of_mem_rotatedOpenSector {θ₀ δ : ℝ} (hδ : δ ≤ Real.pi)
    (γ β : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ Complex.rotatedOpenSector θ₀ δ) :
    HasDerivAt (sectorCpowScale θ₀ γ β n)
      ((((γ - β * (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-((θ₀ : ℂ) * Complex.I)) *
        sectorCpowScale θ₀ (γ - 1) β n z) z := by
  have hslit : z * Complex.exp (-((θ₀ : ℂ) * Complex.I)) ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane hδ
      (by simpa only [neg_mul] using Complex.mul_exp_neg_mem_openSector_iff.mpr hz)
  have hlin : HasDerivAt (fun w : ℂ ↦ w * Complex.exp (-((θ₀ : ℂ) * Complex.I)))
      (Complex.exp (-((θ₀ : ℂ) * Complex.I))) z := by
    simpa only [one_mul] using (hasDerivAt_id' z).mul_const (Complex.exp (-((θ₀ : ℂ) * Complex.I)))
  have hexp : (((γ - β * (n : ℝ)) : ℝ) : ℂ) - 1 = (((γ - 1 - β * (n : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  refine (hlin.cpow_const hslit).congr_deriv ?_
  rw [sectorCpowScale_apply, hexp]; ring

/-- Pointwise derivative formula for `sectorCpowScale θ₀ γ β n` on $\Sigma(\theta_0, \delta)$ when
$\delta \le \pi$. -/
theorem deriv_sectorCpowScale_of_mem_rotatedOpenSector {θ₀ δ : ℝ} (hδ : δ ≤ Real.pi)
    (γ β : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ Complex.rotatedOpenSector θ₀ δ) :
    deriv (sectorCpowScale θ₀ γ β n) z =
      (((γ - β * (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-((θ₀ : ℂ) * Complex.I)) *
        sectorCpowScale θ₀ (γ - 1) β n z :=
  (hasDerivAt_sectorCpowScale_of_mem_rotatedOpenSector hδ γ β n hz).deriv

/-- When $\delta \le \pi$, `sectorCpowScale θ₀ γ β n` is holomorphic on
$\Sigma(\theta_0, \delta)$. -/
theorem differentiableOn_sectorCpowScale {θ₀ δ : ℝ} (hδ : δ ≤ Real.pi) (γ β : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (sectorCpowScale θ₀ γ β n) (Complex.rotatedOpenSector θ₀ δ) :=
  fun _ hz ↦ (hasDerivAt_sectorCpowScale_of_mem_rotatedOpenSector hδ γ β n
    hz).differentiableAt.differentiableWithinAt

/-- Exact $k$-th complex derivative formula for `sectorCpowScale θ₀ γ β n` on
$\Sigma(\theta_0, \delta)$ when $\delta \le \pi$. -/
theorem iteratedDeriv_sectorCpowScale_of_mem_rotatedOpenSector {θ₀ δ : ℝ} (hδ : δ ≤ Real.pi)
    (γ β : ℝ) (n k : ℕ) {z : ℂ} (hz : z ∈ Complex.rotatedOpenSector θ₀ δ) :
    iteratedDeriv k (sectorCpowScale θ₀ γ β n) z =
      (∏ j ∈ range k, (((γ - (j : ℝ) - β * (n : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k *
        sectorCpowScale θ₀ (γ - (k : ℝ)) β n z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have heq : iteratedDeriv k (sectorCpowScale θ₀ γ β n) =ᶠ[𝓝 z]
        fun w ↦ ((∏ j ∈ range k, (((γ - (j : ℝ) - β * (n : ℝ)) : ℝ) : ℂ)) *
          Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k) *
          sectorCpowScale θ₀ (γ - (k : ℝ)) β n w := by
      filter_upwards [(Complex.isOpen_rotatedOpenSector θ₀ δ).mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, heq.deriv_eq,
      (((hasDerivAt_sectorCpowScale_of_mem_rotatedOpenSector hδ (γ - (k : ℝ)) β n
        hz).const_mul _)).deriv, prod_range_succ, pow_succ]
    have hshift : γ - (k : ℝ) - 1 = γ - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hshift]; ring

end FiltersAndScales

/-! ### 4. Wasow's Sectorial Differentiation Theorem -/

section WasowDifferentiation

private lemma hasDerivAt_inv_pow_of_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (w ^ n)⁻¹) (-(n : ℂ) * (z ^ (n + 1))⁻¹) z := by
  rcases n with _ | m
  · simpa using hasDerivAt_const z (1 : ℂ)
  · refine ((hasDerivAt_pow (m + 1) z).inv (pow_ne_zero (m + 1) hz)).congr_deriv ?_
    have hzm : z ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hz
    rw [pow_succ z (m + 1)]; field_simp [hz, hzm]; push_cast; ring

private lemma differentiableOn_inv_pow_truncated (θ₀ δ R : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ (w ^ n)⁻¹) (Complex.truncatedRotatedOpenSector θ₀ δ R) :=
  fun _ hw ↦ by
    have hw0 := Complex.ne_zero_of_mem_truncatedRotatedOpenSector hw
    exact (hasDerivAt_inv_pow_of_ne_zero n hw0).differentiableAt.differentiableWithinAt

private lemma iteratedDeriv_inv_pow_of_ne_zero (k n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv k (fun w : ℂ ↦ (w ^ n)⁻¹) z =
      (∏ j ∈ range k, -(((n + j : ℕ) : ℂ))) * (z ^ (n + k))⁻¹ := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have heq : iteratedDeriv k (fun w : ℂ ↦ (w ^ n)⁻¹) =ᶠ[𝓝 z]
        fun w ↦ (∏ j ∈ range k, -(((n + j : ℕ) : ℂ))) * (w ^ (n + k))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, heq.deriv_eq,
      ((hasDerivAt_inv_pow_of_ne_zero (n + k) hz).const_mul _).deriv,
      prod_range_succ, Nat.add_assoc]; ring

section FirstDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma deriv_poincare_of_rpow_norm
    {θ₀ δ' δ R₀ α : ℝ} {φ ψ : ℕ → ℂ → ℂ} {f : ℂ → E} {c d : ℕ → E} {N M_ord : ℕ}
    (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) φ f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi)
    (hφ_diff : ∀ n ∈ range N,
      DifferentiableOn ℂ (φ n) (Complex.truncatedRotatedOpenSector θ₀ δ (max R₀ 0)))
    (hφ_norm : ∀ ⦃w : ℂ⦄, w ≠ 0 → ‖φ N w‖ = ‖w‖ ^ α)
    (hψ_norm : ∀ ⦃z : ℂ⦄, z ≠ 0 → ‖ψ M_ord z‖ = ‖z‖ ^ (α - 1))
    (hsum_deriv : ∀ ⦃z : ℂ⦄, z ∈ Complex.rotatedOpenSector θ₀ δ →
      HasDerivAt (fun w : ℂ ↦ ∑ n ∈ range N, φ n w • c n)
        (∑ m ∈ range M_ord, ψ m z • d m) z) :
    HasPoincareExpansion (closedSectorAtInfFilter θ₀ δ') ψ (deriv f) d M_ord := by
  rw [hasPoincareExpansion_iff, isBigO_iff] at h ⊢
  obtain ⟨M, hM_ev⟩ := h
  obtain ⟨R_b, hR_b⟩ := eventually_sectorAtInfFilter_iff.mp hM_ev
  let R' : ℝ := max (max R₀ 0) R_b
  have hR'_max0 : max R₀ 0 ≤ R' := le_max_left _ _
  have hR'0 : 0 ≤ R' := (le_max_right R₀ 0).trans hR'_max0
  have hR'_R₀ : R₀ ≤ R' := (le_max_left R₀ 0).trans hR'_max0
  have hR'_Rb : R_b ≤ R' := le_max_right _ _
  let U : Set ℂ := Complex.truncatedRotatedOpenSector θ₀ δ R'
  have hfU : DifferentiableOn ℂ f U :=
    hf.mono (Complex.truncatedRotatedOpenSector_mono le_rfl hR'_R₀)
  let rem : ℂ → E := fun w ↦ f w - ∑ n ∈ range N, φ n w • c n
  have hrem_diff : DifferentiableOn ℂ rem U :=
    hfU.sub (DifferentiableOn.fun_sum fun n hn ↦
      ((hφ_diff n hn).mono (Complex.truncatedRotatedOpenSector_mono le_rfl hR'_max0)).smul_const
        (c n))
  have hrem_bound : ∀ w ∈ U, ‖rem w‖ ≤ M * ‖w‖ ^ α := fun w hw ↦ by
    have hb := hR_b w (Complex.truncatedRotatedOpenSector_mono le_rfl hR'_Rb hw)
    rwa [hφ_norm (Complex.ne_zero_of_mem_truncatedRotatedOpenSector hw)] at hb
  obtain ⟨R₁, hR₁_gt, M₁, _, hM₁⟩ :=
    Complex.norm_deriv_le_rpow_of_truncatedRotatedOpenSector hδ'0 hδ'δ hδπ hR'0 hrem_diff
      hrem_bound
  refine ⟨M₁, eventually_closedSectorAtInfFilter_iff.mpr ⟨R₁, fun z hz ↦ ?_⟩⟩
  have hzU : z ∈ U :=
    Complex.truncatedRotatedClosedSector_subset_truncatedRotatedOpenSector hδ'δ hR'0 hR₁_gt hz
  have hz0 : z ≠ 0 := Complex.ne_zero_of_mem_truncatedRotatedOpenSector hzU
  have hf_at : HasDerivAt f (deriv f z) z :=
    (hfU.differentiableAt
      ((Complex.isOpen_truncatedRotatedOpenSector θ₀ δ R').mem_nhds hzU)).hasDerivAt
  rw [← (hf_at.sub (hsum_deriv hzU.2)).deriv, hψ_norm hz0]
  exact hM₁ z hz

/-- **Wasow's Theorem 8.8 (first derivative, integer inverse-power scale, closed subsector)**:
if $f : \mathbb{C} \to E$ is holomorphic on $\Sigma(\theta_0, \delta; R_0)$ with
$0 \le \delta' < \delta \le \pi$ and admits an order-$N$ Poincaré expansion along
$\mathcal{F}_\infty(\theta_0, \delta)$ with respect to $(z^n)^{-1}$ and coefficients $c$, then
`deriv f` admits an order-$(N + 1)$ Poincaré expansion along
$\overline{\mathcal{F}}_\infty(\theta_0, \delta')$ with coefficients $0$ at $0$ and
$-n c_n$ at $n + 1$. -/
theorem HasPoincareExpansion.deriv_sector_inv_pow {θ₀ δ' δ R₀ : ℝ} {f : ℂ → E} {c : ℕ → E} {N : ℕ}
    (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasPoincareExpansion (closedSectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (deriv f) (fun | 0 => 0 | n + 1 => -((n : ℂ) • c n)) (N + 1) :=
  deriv_poincare_of_rpow_norm (α := -(N : ℝ)) h hf hδ'0 hδ'δ hδπ
    (fun n _ ↦ differentiableOn_inv_pow_truncated θ₀ δ (max R₀ 0) n)
    (fun w _ ↦ by rw [norm_inv, norm_pow, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg w)])
    (fun z _ ↦ by
      rw [norm_inv, norm_pow, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg z)]
      congr 1; push_cast; ring)
    (fun _ hz ↦ by
      have hz0 := Complex.ne_zero_of_mem_rotatedOpenSector hz
      rw [sum_range_succ', smul_zero, add_zero]
      exact HasDerivAt.fun_sum fun n _ ↦
        ((hasDerivAt_inv_pow_of_ne_zero n hz0).smul_const (c n)).congr_deriv
          (by dsimp only; rw [neg_mul, neg_smul, mul_comm, ← smul_smul, smul_neg]))

/-- Open-subsector corollary of `HasPoincareExpansion.deriv_sector_inv_pow`. -/
theorem HasPoincareExpansion.deriv_sector_inv_pow_open {θ₀ δ' δ R₀ : ℝ} {f : ℂ → E} {c : ℕ → E}
    {N : ℕ} (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasPoincareExpansion (sectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (deriv f) (fun | 0 => 0 | n + 1 => -((n : ℂ) • c n)) (N + 1) := by
  rw [hasPoincareExpansion_iff]
  exact (hasPoincareExpansion_iff.mp (h.deriv_sector_inv_pow hf hδ'0 hδ'δ hδπ)).mono
    (sectorAtInfFilter_le_closedSectorAtInfFilter θ₀ δ')

/-- **Wasow's Theorem 8.8 (all orders, first derivative, integer inverse-power scale)**. -/
theorem HasAllOrdersPoincareExpansion.deriv_sector_inv_pow {θ₀ δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) f c)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasAllOrdersPoincareExpansion (closedSectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (deriv f) (fun | 0 => 0 | n + 1 => -((n : ℂ) • c n)) := fun N ↦
  ((h N).deriv_sector_inv_pow hf hδ'0 hδ'δ hδπ).mono
    (isAsymptoticScale_inv_pow_closedSectorAtInfFilter θ₀ δ') (Nat.le_succ N)

/-- Open-subsector corollary of `HasAllOrdersPoincareExpansion.deriv_sector_inv_pow`. -/
theorem HasAllOrdersPoincareExpansion.deriv_sector_inv_pow_open {θ₀ δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) f c)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (deriv f) (fun | 0 => 0 | n + 1 => -((n : ℂ) • c n)) := fun N ↦ by
  rw [hasPoincareExpansion_iff]
  exact (hasPoincareExpansion_iff.mp ((h.deriv_sector_inv_pow hf hδ'0 hδ'δ hδπ) N)).mono
    (sectorAtInfFilter_le_closedSectorAtInfFilter θ₀ δ')

/-- **Wasow's Theorem 8.8 (first derivative, rotated fractional power scale, closed subsector)**. -/
theorem HasPoincareExpansion.deriv_sectorCpowScale {θ₀ γ β δ' δ R₀ : ℝ} {f : ℂ → E} {c : ℕ → E}
    {N : ℕ} (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasPoincareExpansion (closedSectorAtInfFilter θ₀ δ') (sectorCpowScale θ₀ (γ - 1) β) (deriv f)
      (fun n ↦ ((((γ - β * (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-((θ₀ : ℂ) * Complex.I))) • c n)
      N :=
  deriv_poincare_of_rpow_norm (α := γ - β * (N : ℝ)) h hf hδ'0 hδ'δ hδπ
    (fun n _ ↦ (differentiableOn_sectorCpowScale hδπ γ β n).mono
      (Complex.truncatedRotatedOpenSector_subset_rotatedOpenSector θ₀ δ (max R₀ 0)))
    (fun _ hw ↦ norm_sectorCpowScale_of_ne_zero θ₀ γ β N hw)
    (fun _ hz ↦ by rw [norm_sectorCpowScale_of_ne_zero θ₀ (γ - 1) β N hz]; congr 1; ring)
    (fun _ hz ↦ HasDerivAt.fun_sum fun n _ ↦
      ((hasDerivAt_sectorCpowScale_of_mem_rotatedOpenSector hδπ γ β n hz).smul_const
        (c n)).congr_deriv (by rw [mul_comm (_ * _), ← smul_smul]))

/-- Open-subsector corollary of `HasPoincareExpansion.deriv_sectorCpowScale`. -/
theorem HasPoincareExpansion.deriv_sectorCpowScale_open {θ₀ γ β δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E} {N : ℕ}
    (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasPoincareExpansion (sectorAtInfFilter θ₀ δ') (sectorCpowScale θ₀ (γ - 1) β) (deriv f)
      (fun n ↦ ((((γ - β * (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-((θ₀ : ℂ) * Complex.I))) • c n)
      N := by
  rw [hasPoincareExpansion_iff]
  exact (hasPoincareExpansion_iff.mp (h.deriv_sectorCpowScale hf hδ'0 hδ'δ hδπ)).mono
    (sectorAtInfFilter_le_closedSectorAtInfFilter θ₀ δ')

/-- **Wasow's Theorem 8.8 (all orders, first derivative, rotated fractional power scale)**. -/
theorem HasAllOrdersPoincareExpansion.deriv_sectorCpowScale {θ₀ γ β δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) f c)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasAllOrdersPoincareExpansion (closedSectorAtInfFilter θ₀ δ') (sectorCpowScale θ₀ (γ - 1) β)
      (deriv f)
      (fun n ↦ ((((γ - β * (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-((θ₀ : ℂ) * Complex.I))) • c n) :=
  fun N ↦ (h N).deriv_sectorCpowScale hf hδ'0 hδ'δ hδπ

/-- Open-subsector corollary of `HasAllOrdersPoincareExpansion.deriv_sectorCpowScale`. -/
theorem HasAllOrdersPoincareExpansion.deriv_sectorCpowScale_open {θ₀ γ β δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) f c)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ') (sectorCpowScale θ₀ (γ - 1) β)
      (deriv f)
      (fun n ↦ ((((γ - β * (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-((θ₀ : ℂ) * Complex.I))) • c n) :=
  fun N ↦ (h N).deriv_sectorCpowScale_open hf hδ'0 hδ'δ hδπ

end FirstDeriv

section IteratedDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma iteratedDeriv_poincare_of_rpow_norm
    {θ₀ δ' δ R₀ α : ℝ} {φ ψ : ℕ → ℂ → ℂ} {f : ℂ → E} {c d : ℕ → E} {N M_ord : ℕ} (k : ℕ)
    (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) φ f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi)
    (hφ_diff : ∀ n ∈ range N,
      DifferentiableOn ℂ (φ n) (Complex.truncatedRotatedOpenSector θ₀ δ (max R₀ 0)))
    (hφ_norm : ∀ ⦃w : ℂ⦄, w ≠ 0 → ‖φ N w‖ = ‖w‖ ^ α)
    (hψ_norm : ∀ ⦃z : ℂ⦄, z ≠ 0 → ‖ψ M_ord z‖ = ‖z‖ ^ (α - (k : ℝ)))
    (hsum_iter : ∀ ⦃z : ℂ⦄, z ∈ Complex.rotatedOpenSector θ₀ δ →
      (∀ n ∈ range N, ContDiffAt ℂ k (φ n) z) →
      iteratedDeriv k (fun w : ℂ ↦ ∑ n ∈ range N, φ n w • c n) z =
        ∑ m ∈ range M_ord, ψ m z • d m) :
    HasPoincareExpansion (closedSectorAtInfFilter θ₀ δ') ψ (iteratedDeriv k f) d M_ord := by
  rw [hasPoincareExpansion_iff, isBigO_iff] at h ⊢
  obtain ⟨M, hM_ev⟩ := h
  obtain ⟨R_b, hR_b⟩ := eventually_sectorAtInfFilter_iff.mp hM_ev
  let R' : ℝ := max (max R₀ 0) R_b
  have hR'_max0 : max R₀ 0 ≤ R' := le_max_left _ _
  have hR'0 : 0 ≤ R' := (le_max_right R₀ 0).trans hR'_max0
  have hR'_R₀ : R₀ ≤ R' := (le_max_left R₀ 0).trans hR'_max0
  have hR'_Rb : R_b ≤ R' := le_max_right _ _
  let U : Set ℂ := Complex.truncatedRotatedOpenSector θ₀ δ R'
  have hU_open : IsOpen U := Complex.isOpen_truncatedRotatedOpenSector θ₀ δ R'
  have hfU : DifferentiableOn ℂ f U :=
    hf.mono (Complex.truncatedRotatedOpenSector_mono le_rfl hR'_R₀)
  have hφU : ∀ n ∈ range N, DifferentiableOn ℂ (φ n) U := fun n hn ↦
    (hφ_diff n hn).mono (Complex.truncatedRotatedOpenSector_mono le_rfl hR'_max0)
  let S : ℂ → E := fun w ↦ ∑ n ∈ range N, φ n w • c n
  have hSU : DifferentiableOn ℂ S U :=
    DifferentiableOn.fun_sum fun n hn ↦ (hφU n hn).smul_const (c n)
  let rem : ℂ → E := fun w ↦ f w - S w
  have hrem_bound : ∀ w ∈ U, ‖rem w‖ ≤ M * ‖w‖ ^ α := fun w hw ↦ by
    have hb := hR_b w (Complex.truncatedRotatedOpenSector_mono le_rfl hR'_Rb hw)
    rwa [hφ_norm (Complex.ne_zero_of_mem_truncatedRotatedOpenSector hw)] at hb
  obtain ⟨R₁, hR₁_gt, M_k, _, hM_k⟩ :=
    Complex.norm_iteratedDeriv_le_rpow_of_truncatedRotatedOpenSector hδ'0 hδ'δ hδπ hR'0
      (hfU.sub hSU) hrem_bound k
  refine ⟨M_k, eventually_closedSectorAtInfFilter_iff.mpr ⟨R₁, fun z hz ↦ ?_⟩⟩
  have hzU : z ∈ U :=
    Complex.truncatedRotatedClosedSector_subset_truncatedRotatedOpenSector hδ'δ hR'0 hR₁_gt hz
  have hz0 : z ≠ 0 := Complex.ne_zero_of_mem_truncatedRotatedOpenSector hzU
  have hf_cd : ContDiffAt ℂ k f z := (hfU.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds hzU)
  have hS_cd : ContDiffAt ℂ k S z := (hSU.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds hzU)
  have hφ_cd : ∀ n ∈ range N, ContDiffAt ℂ k (φ n) z := fun n hn ↦
    ((hφU n hn).contDiffOn hU_open).contDiffAt (hU_open.mem_nhds hzU)
  have hrem_iter : iteratedDeriv k rem z =
      iteratedDeriv k f z - ∑ m ∈ range M_ord, ψ m z • d m := by
    dsimp only [rem, S]
    rw [iteratedDeriv_fun_sub hf_cd hS_cd, hsum_iter hzU.2 hφ_cd]
  rw [← hrem_iter, hψ_norm hz0]
  exact hM_k z hz

/-- **Wasow's Theorem 8.8 (iterated derivative, finite order, integer inverse-power scale)**. -/
theorem HasPoincareExpansion.iteratedDeriv_sector_inv_pow {θ₀ δ' δ R₀ : ℝ} {f : ℂ → E} {c : ℕ → E}
    {N : ℕ} (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (k : ℕ) :
    HasPoincareExpansion (closedSectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (iteratedDeriv k f)
      (fun m ↦ if m < k then 0 else (∏ j ∈ range k, -(((m - k + j : ℕ) : ℂ))) • c (m - k))
      (N + k) :=
  iteratedDeriv_poincare_of_rpow_norm (α := -(N : ℝ)) k h hf hδ'0 hδ'δ hδπ
    (fun n _ ↦ differentiableOn_inv_pow_truncated θ₀ δ (max R₀ 0) n)
    (fun w _ ↦ by rw [norm_inv, norm_pow, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg w)])
    (fun z _ ↦ by
      rw [norm_inv, norm_pow, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg z)]
      congr 1; push_cast; ring)
    (fun z hz hφ_cd ↦ by
      have hz0 := Complex.ne_zero_of_mem_rotatedOpenSector hz
      rw [iteratedDeriv_fun_sum fun n hn ↦ (hφ_cd n hn).smul_const (c n)]
      have hlhs : (∑ n ∈ range N, iteratedDeriv k (fun w : ℂ ↦ (w ^ n)⁻¹ • c n) z) =
          ∑ n ∈ range N,
            (z ^ (n + k))⁻¹ • ((∏ j ∈ range k, -(((n + j : ℕ) : ℂ))) • c n) :=
        sum_congr rfl fun n hn ↦ by
          rw [iteratedDeriv_smul_const (hφ_cd n hn) (c n),
            iteratedDeriv_inv_pow_of_ne_zero k n hz0, mul_comm, ← smul_smul]
      rw [hlhs, Nat.add_comm N k, sum_range_add]
      have hlow : ∑ m ∈ range k, (z ^ m)⁻¹ •
            (if m < k then (0 : E)
             else (∏ j ∈ range k, -(((m - k + j : ℕ) : ℂ))) • c (m - k)) = 0 :=
        sum_eq_zero fun m hm ↦ by have hmk : m < k := mem_range.mp hm; simp [hmk]
      rw [hlow, zero_add]
      refine sum_congr rfl fun n _ ↦ ?_
      simp [Nat.add_comm k n])

/-- Open-subsector corollary of `HasPoincareExpansion.iteratedDeriv_sector_inv_pow`. -/
theorem HasPoincareExpansion.iteratedDeriv_sector_inv_pow_open {θ₀ δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E} {N : ℕ}
    (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (k : ℕ) :
    HasPoincareExpansion (sectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (iteratedDeriv k f)
      (fun m ↦ if m < k then 0 else (∏ j ∈ range k, -(((m - k + j : ℕ) : ℂ))) • c (m - k))
      (N + k) := by
  rw [hasPoincareExpansion_iff]
  exact (hasPoincareExpansion_iff.mp (h.iteratedDeriv_sector_inv_pow hf hδ'0 hδ'δ hδπ k)).mono
    (sectorAtInfFilter_le_closedSectorAtInfFilter θ₀ δ')

/-- **Wasow's Theorem 8.8 (all orders, iterated derivative, integer inverse-power scale)**. -/
theorem HasAllOrdersPoincareExpansion.iteratedDeriv_sector_inv_pow {θ₀ δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) f c)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (k : ℕ) :
    HasAllOrdersPoincareExpansion (closedSectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (iteratedDeriv k f)
      (fun m ↦ if m < k then 0 else (∏ j ∈ range k, -(((m - k + j : ℕ) : ℂ))) • c (m - k)) :=
  fun N ↦ ((h N).iteratedDeriv_sector_inv_pow hf hδ'0 hδ'δ hδπ k).mono
    (isAsymptoticScale_inv_pow_closedSectorAtInfFilter θ₀ δ') (Nat.le_add_right N k)

/-- Open-subsector corollary of `HasAllOrdersPoincareExpansion.iteratedDeriv_sector_inv_pow`. -/
theorem HasAllOrdersPoincareExpansion.iteratedDeriv_sector_inv_pow_open {θ₀ δ' δ R₀ : ℝ}
    {f : ℂ → E} {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹) f c)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (k : ℕ) :
    HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (iteratedDeriv k f)
      (fun m ↦ if m < k then 0 else (∏ j ∈ range k, -(((m - k + j : ℕ) : ℂ))) • c (m - k)) :=
  fun N ↦ by
    rw [hasPoincareExpansion_iff]
    exact (hasPoincareExpansion_iff.mp
      ((h.iteratedDeriv_sector_inv_pow hf hδ'0 hδ'δ hδπ k) N)).mono
      (sectorAtInfFilter_le_closedSectorAtInfFilter θ₀ δ')

/-- **Wasow's Theorem 8.8 (iterated derivative, finite order, rotated fractional power scale)**. -/
theorem HasPoincareExpansion.iteratedDeriv_sectorCpowScale {θ₀ γ β δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E} {N : ℕ}
    (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (k : ℕ) :
    HasPoincareExpansion (closedSectorAtInfFilter θ₀ δ')
      (sectorCpowScale θ₀ (γ - (k : ℝ)) β) (iteratedDeriv k f)
      (fun n ↦ ((∏ j ∈ range k, (((γ - (j : ℝ) - β * (n : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k) • c n) N :=
  iteratedDeriv_poincare_of_rpow_norm (α := γ - β * (N : ℝ)) k h hf hδ'0 hδ'δ hδπ
    (fun n _ ↦ (differentiableOn_sectorCpowScale hδπ γ β n).mono
      (Complex.truncatedRotatedOpenSector_subset_rotatedOpenSector θ₀ δ (max R₀ 0)))
    (fun _ hw ↦ norm_sectorCpowScale_of_ne_zero θ₀ γ β N hw)
    (fun _ hz ↦ by
      rw [norm_sectorCpowScale_of_ne_zero θ₀ (γ - (k : ℝ)) β N hz]; congr 1; ring)
    (fun _ hz hφ_cd ↦ by
      rw [iteratedDeriv_fun_sum fun n hn ↦ (hφ_cd n hn).smul_const (c n)]
      refine sum_congr rfl fun n hn ↦ ?_
      rw [iteratedDeriv_smul_const (hφ_cd n hn) (c n),
        iteratedDeriv_sectorCpowScale_of_mem_rotatedOpenSector hδπ γ β n k hz,
        mul_comm (_ * _), ← smul_smul])

/-- Open-subsector corollary of `HasPoincareExpansion.iteratedDeriv_sectorCpowScale`. -/
theorem HasPoincareExpansion.iteratedDeriv_sectorCpowScale_open {θ₀ γ β δ' δ R₀ : ℝ} {f : ℂ → E}
    {c : ℕ → E} {N : ℕ}
    (h : HasPoincareExpansion (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) f c N)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (k : ℕ) :
    HasPoincareExpansion (sectorAtInfFilter θ₀ δ')
      (sectorCpowScale θ₀ (γ - (k : ℝ)) β) (iteratedDeriv k f)
      (fun n ↦ ((∏ j ∈ range k, (((γ - (j : ℝ) - β * (n : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k) • c n) N := by
  rw [hasPoincareExpansion_iff]
  exact (hasPoincareExpansion_iff.mp (h.iteratedDeriv_sectorCpowScale hf hδ'0 hδ'δ hδπ k)).mono
    (sectorAtInfFilter_le_closedSectorAtInfFilter θ₀ δ')

/-- **Wasow's Theorem 8.8 (all orders, iterated derivative, rotated fractional power scale)**. -/
theorem HasAllOrdersPoincareExpansion.iteratedDeriv_sectorCpowScale {θ₀ γ β δ' δ R₀ : ℝ}
    {f : ℂ → E} {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) f c)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (k : ℕ) :
    HasAllOrdersPoincareExpansion (closedSectorAtInfFilter θ₀ δ')
      (sectorCpowScale θ₀ (γ - (k : ℝ)) β) (iteratedDeriv k f)
      (fun n ↦ ((∏ j ∈ range k, (((γ - (j : ℝ) - β * (n : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k) • c n) :=
  fun N ↦ (h N).iteratedDeriv_sectorCpowScale hf hδ'0 hδ'δ hδπ k

/-- Open-subsector corollary of `HasAllOrdersPoincareExpansion.iteratedDeriv_sectorCpowScale`. -/
theorem HasAllOrdersPoincareExpansion.iteratedDeriv_sectorCpowScale_open {θ₀ γ β δ' δ R₀ : ℝ}
    {f : ℂ → E} {c : ℕ → E}
    (h : HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (sectorCpowScale θ₀ γ β) f c)
    (hf : DifferentiableOn ℂ f (Complex.truncatedRotatedOpenSector θ₀ δ R₀))
    (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) (k : ℕ) :
    HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ')
      (sectorCpowScale θ₀ (γ - (k : ℝ)) β) (iteratedDeriv k f)
      (fun n ↦ ((∏ j ∈ range k, (((γ - (j : ℝ) - β * (n : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-((θ₀ : ℂ) * Complex.I)) ^ k) • c n) :=
  fun N ↦ (h N).iteratedDeriv_sectorCpowScale_open hf hδ'0 hδ'δ hδπ k

end IteratedDeriv

end WasowDifferentiation

/-! ### 5. Rational Positive Witness and Boundary-Shrinking Sharpness Counterexample -/

section Witnesses

/-- The rational function $z \mapsto (1 + z)^{-1}$ is holomorphic on
$\Sigma(\theta_0, \delta; 1)$ for every $\theta_0, \delta \in \mathbb{R}$. -/
theorem differentiableOn_inv_one_add_truncatedRotatedOpenSector (θ₀ δ : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z)⁻¹) (Complex.truncatedRotatedOpenSector θ₀ δ 1) := by
  refine (differentiableOn_id.const_add (1 : ℂ)).inv fun z hz ↦ ?_
  dsimp only [id]
  have htri : ‖z‖ ≤ ‖1 + z‖ + ‖(-1 : ℂ)‖ := by
    simpa [add_assoc] using norm_add_le (1 + z) (-1 : ℂ)
  rw [norm_neg, norm_one] at htri
  exact norm_pos_iff.mp (by linarith [hz.1])

/-- For every $\theta_0, \delta \in \mathbb{R}$, $z \mapsto (1 + z)^{-1}$ admits an all-orders
Poincaré expansion along $\overline{\mathcal{F}}_\infty(\theta_0, \delta)$ with respect to
$(z^n)^{-1}$ and coefficients $c_0 = 0$, $c_{n+1} = (-1)^n$. -/
theorem hasAllOrdersPoincareExpansion_inv_one_add_closedSectorAtInfFilter (θ₀ δ : ℝ) :
    HasAllOrdersPoincareExpansion (closedSectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (fun z : ℂ ↦ (1 + z)⁻¹) (fun | 0 => 0 | n + 1 => (-1 : ℂ) ^ n) := by
  rw [hasAllOrdersPoincareExpansion_iff]; intro N
  rcases N with _ | m
  · rw [hasPoincareExpansion_zero, isBigO_iff]
    refine ⟨1, eventually_closedSectorAtInfFilter_iff.mpr ⟨2, fun z hz ↦ ?_⟩⟩
    have htri : ‖z‖ ≤ ‖1 + z‖ + ‖(-1 : ℂ)‖ := by
      simpa [add_assoc] using norm_add_le (1 + z) (-1 : ℂ)
    rw [norm_neg, norm_one] at htri
    rw [pow_zero, inv_one, norm_one, mul_one, norm_inv]
    exact inv_le_one_of_one_le₀ (by linarith [hz.1])
  · rw [hasPoincareExpansion_iff, isBigO_iff]
    refine ⟨2, eventually_closedSectorAtInfFilter_iff.mpr ⟨2, fun z hz ↦ ?_⟩⟩
    have hzn : 2 ≤ ‖z‖ := hz.1
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have htri : ‖z‖ ≤ ‖1 + z‖ + ‖(-1 : ℂ)‖ := by
      simpa [add_assoc] using norm_add_le (1 + z) (-1 : ℂ)
    rw [norm_neg, norm_one] at htri
    have h1z_lb : ‖z‖ / 2 ≤ ‖1 + z‖ := by linarith
    have h1z_ne : (1 : ℂ) + z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hsum : ∑ k ∈ range (m + 1), (z ^ k)⁻¹ •
          (match k with | 0 => (0 : ℂ) | n + 1 => (-1 : ℂ) ^ n) =
        z⁻¹ * ∑ j ∈ range m, (-z⁻¹) ^ j := by
      rw [sum_range_succ', smul_zero, add_zero, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only; rw [smul_eq_mul, pow_succ', mul_inv, ← inv_pow, neg_pow]; ring
    have hident : (1 + z)⁻¹ - z⁻¹ * ∑ j ∈ range m, (-z⁻¹) ^ j = (1 + z)⁻¹ * (-z⁻¹) ^ m := by
      apply mul_right_cancel₀ h1z_ne
      have hfactor : z⁻¹ * (1 + z) = 1 - (-z⁻¹) := by field_simp [hz0]; ring
      calc ((1 + z)⁻¹ - z⁻¹ * ∑ j ∈ range m, (-z⁻¹) ^ j) * (1 + z)
          = (1 + z)⁻¹ * (1 + z) - (∑ j ∈ range m, (-z⁻¹) ^ j) * (z⁻¹ * (1 + z)) := by ring
        _ = 1 - (1 - (-z⁻¹) ^ m) := by
            rw [inv_mul_cancel₀ h1z_ne, hfactor, geom_sum_mul_neg (-z⁻¹) m]
        _ = (-z⁻¹) ^ m * ((1 + z)⁻¹ * (1 + z)) := by rw [inv_mul_cancel₀ h1z_ne]; ring
        _ = (1 + z)⁻¹ * (-z⁻¹) ^ m * (1 + z) := by ring
    have hinv_le : ‖1 + z‖⁻¹ ≤ 2 * ‖z‖⁻¹ := (inv_anti₀ (by positivity) h1z_lb).trans_eq (by ring)
    rw [hsum, hident, norm_mul, norm_pow, norm_neg, norm_inv, norm_inv, pow_succ', mul_inv,
      norm_mul, norm_inv, norm_inv, norm_pow, inv_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hinv_le (by positivity)

/-- Open-sector counterpart of
`hasAllOrdersPoincareExpansion_inv_one_add_closedSectorAtInfFilter`. -/
theorem hasAllOrdersPoincareExpansion_inv_one_add_sectorAtInfFilter (θ₀ δ : ℝ) :
    HasAllOrdersPoincareExpansion (sectorAtInfFilter θ₀ δ) (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (fun z : ℂ ↦ (1 + z)⁻¹) (fun | 0 => 0 | n + 1 => (-1 : ℂ) ^ n) := fun N ↦ by
  rw [hasPoincareExpansion_iff]
  exact (hasPoincareExpansion_iff.mp
    ((hasAllOrdersPoincareExpansion_inv_one_add_closedSectorAtInfFilter θ₀ δ) N)).mono
    (sectorAtInfFilter_le_closedSectorAtInfFilter θ₀ δ)

/-- Applying Wasow's Theorem 8.8 to $(1 + z)^{-1}$ yields the differentiated all-orders Poincaré
expansion of `deriv (fun z : ℂ ↦ (1 + z)⁻¹)` on every proper closed subsector
$0 \le \delta' < \delta \le \pi$. -/
theorem hasAllOrdersPoincareExpansion_deriv_inv_one_add_closedSectorAtInfFilter
    {θ₀ δ' δ : ℝ} (hδ'0 : 0 ≤ δ') (hδ'δ : δ' < δ) (hδπ : δ ≤ Real.pi) :
    HasAllOrdersPoincareExpansion (closedSectorAtInfFilter θ₀ δ') (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (deriv (fun z : ℂ ↦ (1 + z)⁻¹))
      (fun | 0 => 0 | 1 => 0 | n + 2 => (-1 : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ)) := by
  have h := (hasAllOrdersPoincareExpansion_inv_one_add_sectorAtInfFilter θ₀ δ).deriv_sector_inv_pow
    (differentiableOn_inv_one_add_truncatedRotatedOpenSector θ₀ δ) hδ'0 hδ'δ hδπ
  intro N
  refine (h N).congr_coeff fun m _ ↦ ?_
  rcases m with _ | _ | n
  · rfl
  · simp
  · dsimp only; rw [smul_eq_mul, pow_succ]; ring

/-- The function $g(z) = z^{-1} \mathrm{e}^{-z^2}$ is holomorphic on every open sector
$\Sigma_\omega$. -/
theorem differentiableOn_inv_mul_exp_neg_sq_openSector (ω : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹ * Complex.exp (-(z ^ 2))) (Complex.openSector ω) :=
  (differentiableOn_id.inv fun _ hz ↦ (Complex.mem_openSector_iff.mp hz).1).mul
    (differentiableOn_id.pow 2).neg.cexp

/-- On the sector $\Sigma_{\pi / 4}$, $g(z) = z^{-1} \mathrm{e}^{-z^2}$ satisfies the global decay
bound $\|g(z)\| \le \|z\|^{-1}$. -/
theorem norm_inv_mul_exp_neg_sq_le_on_openSector_pi_div_four {z : ℂ}
    (hz : z ∈ Complex.openSector (Real.pi / 4)) :
    ‖z⁻¹ * Complex.exp (-(z ^ 2))‖ ≤ ‖z‖⁻¹ := by
  have hz2 : z ^ 2 ∈ Complex.openSector (Real.pi / 2) := by
    simpa only [sq, show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring] using
      Complex.mul_mem_openSector_add hz hz (by linarith [Real.pi_pos])
  have hre : 0 < (z ^ 2).re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (Complex.mem_openSector_iff.mp hz2).2).resolve_right
      (Complex.mem_openSector_iff.mp hz2).1
  rw [norm_mul, norm_inv, Complex.norm_exp, Complex.neg_re]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg z))
    (Real.exp_le_one_iff.mpr (by linarith))

/-- On $\Sigma_{\pi / 4} = \Sigma(0, \pi / 4)$, $g(z) = z^{-1} \mathrm{e}^{-z^2}$ admits the
order-$1$ Poincaré expansion $g(z) = O(z^{-1})$ (with $c = 0$) along
`sectorAtInfFilter 0 (Real.pi / 4)`. -/
theorem hasPoincareExpansion_inv_mul_exp_neg_sq :
    HasPoincareExpansion (sectorAtInfFilter 0 (Real.pi / 4)) (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
      (fun z : ℂ ↦ z⁻¹ * Complex.exp (-(z ^ 2))) 0 1 := by
  rw [hasPoincareExpansion_iff, isBigO_iff]
  refine ⟨1, eventually_sectorAtInfFilter_iff.mpr ⟨0, fun z hz ↦ ?_⟩⟩
  have hz_sec : z ∈ Complex.openSector (Real.pi / 4) := by simpa using hz.2
  simpa using norm_inv_mul_exp_neg_sq_le_on_openSector_pi_div_four hz_sec

private lemma hasDerivAt_inv_mul_exp_neg_sq {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ w⁻¹ * Complex.exp (-(w ^ 2)))
      ((-(z ^ 2)⁻¹ - 2) * Complex.exp (-(z ^ 2))) z := by
  have hd1 : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz
  have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w ^ 2)))
      (Complex.exp (-(z ^ 2)) * (-2 * z)) z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ -(w ^ 2)) (-2 * z) z :=
      (hasDerivAt_pow 2 z).fun_neg.congr_deriv (by rw [Nat.cast_ofNat, pow_one]; ring)
    exact hsq.cexp
  refine (hd1.mul hd2).congr_deriv ?_
  have hcancel : z⁻¹ * (Complex.exp (-(z ^ 2)) * (-2 * z)) = -2 * Complex.exp (-(z ^ 2)) := by
    field_simp [hz]
  calc -(z ^ 2)⁻¹ * Complex.exp (-(z ^ 2)) + z⁻¹ * (Complex.exp (-(z ^ 2)) * (-2 * z))
      = -(z ^ 2)⁻¹ * Complex.exp (-(z ^ 2)) + (-2 * Complex.exp (-(z ^ 2))) := by rw [hcancel]
    _ = (-(z ^ 2)⁻¹ - 2) * Complex.exp (-(z ^ 2)) := by ring

private lemma sectorRay_sq_re (θ t : ℝ) :
    (Complex.sectorRay θ t ^ 2).re = t ^ 2 * Real.cos (2 * θ) := by
  have hsq : Complex.sectorRay θ t ^ 2 =
      ((t ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.sectorRay_def, mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_pow]
    congr 1; congr 1; push_cast; ring
  rw [hsq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma boundary_seq_mem_and_deriv_lb {n : ℕ} (hn : 2 ≤ n) :
    let zn := Complex.sectorRay (Real.pi / 4 - ((n : ℝ) ^ 3)⁻¹) (n : ℝ)
    zn ∈ Complex.openSector (Real.pi / 4) ∧ ‖zn‖ = (n : ℝ) ∧
      Real.exp (-1) ≤ ‖deriv (fun w : ℂ ↦ w⁻¹ * Complex.exp (-(w ^ 2))) zn‖ := by
  intro zn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3_ge8 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hn_ge2 3
  have hinv3_pos : 0 < ((n : ℝ) ^ 3)⁻¹ := by positivity
  have hinv3_le : ((n : ℝ) ^ 3)⁻¹ ≤ 1 / 8 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 8) hn3_ge8).trans_eq (by norm_num)
  have hpi4_ge : 1 / 2 ≤ Real.pi / 4 := by linarith [Real.two_le_pi]
  let θ : ℝ := Real.pi / 4 - ((n : ℝ) ^ 3)⁻¹
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_abs : |θ| < Real.pi / 4 := by rw [abs_of_pos hθ_pos]; dsimp only [θ]; linarith
  have hzn_mem : zn ∈ Complex.openSector (Real.pi / 4) :=
    Complex.sectorRay_mem_openSector hn_pos hθ_abs
  have hzn_norm : ‖zn‖ = (n : ℝ) := Complex.norm_sectorRay θ hn_pos.le
  have hzn_ne : zn ≠ 0 := (Complex.mem_openSector_iff.mp hzn_mem).1
  refine ⟨hzn_mem, hzn_norm, ?_⟩
  rw [(hasDerivAt_inv_mul_exp_neg_sq hzn_ne).deriv, norm_mul, Complex.norm_exp, Complex.neg_re]
  have hpref : 1 ≤ ‖-(zn ^ 2)⁻¹ - 2‖ := by
    have hrew : -(zn ^ 2)⁻¹ - 2 = -((2 : ℂ) + (zn ^ 2)⁻¹) := by ring
    rw [hrew, norm_neg]
    have htri := norm_sub_le ((2 : ℂ) + (zn ^ 2)⁻¹) ((zn ^ 2)⁻¹)
    rw [add_sub_cancel_right, Complex.norm_ofNat, norm_inv, norm_pow, hzn_norm] at htri
    have hinv2_le : ((n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  have hsq_re : (zn ^ 2).re ≤ 1 := by
    have h2θ : 2 * θ = Real.pi / 2 - 2 * ((n : ℝ) ^ 3)⁻¹ := by dsimp only [θ]; ring
    dsimp only [zn]
    rw [sectorRay_sq_re θ (n : ℝ), h2θ, Real.cos_pi_div_two_sub]
    calc (n : ℝ) ^ 2 * Real.sin (2 * ((n : ℝ) ^ 3)⁻¹)
        ≤ (n : ℝ) ^ 2 * (2 * ((n : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by positivity)
      _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 := (div_le_one hn_pos).mpr hn_ge2
  calc Real.exp (-1) = 1 * Real.exp (-1) := (one_mul _).symm
    _ ≤ ‖-(zn ^ 2)⁻¹ - 2‖ * Real.exp (-(zn ^ 2).re) :=
        mul_le_mul hpref (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (norm_nonneg _)

/-- **Sharpness of subsector shrinking**: on the unshrunk sector $\Sigma_{\pi / 4}$, the derivative
of $g(z) = z^{-1} \mathrm{e}^{-z^2}$ fails to satisfy $g'(z) = O((z^2)^{-1})$ along
`sectorAtInfFilter 0 (Real.pi / 4)`. -/
theorem not_isBigO_deriv_inv_mul_exp_neg_sq :
    ¬ (deriv (fun z : ℂ ↦ z⁻¹ * Complex.exp (-(z ^ 2))) =O[sectorAtInfFilter 0 (Real.pi / 4)]
        fun z : ℂ ↦ (z ^ 2)⁻¹) := by
  intro hbig
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hbig
  obtain ⟨R, hR⟩ := eventually_sectorAtInfFilter_iff.mp hC_ev
  have hce_nonneg : 0 ≤ |C| * Real.exp 1 := mul_nonneg (abs_nonneg C) (Real.exp_pos 1).le
  let B : ℝ := max R (|C| * Real.exp 1 + 2)
  obtain ⟨n, hnB⟩ := exists_nat_gt B
  have hn_gt2 : (2 : ℝ) < (n : ℝ) :=
    ((by linarith : (2 : ℝ) ≤ |C| * Real.exp 1 + 2).trans (le_max_right _ _)).trans_lt hnB
  have hn2 : 2 ≤ n := by exact_mod_cast hn_gt2.le
  obtain ⟨hmem, hnorm, hlb⟩ := boundary_seq_mem_and_deriv_lb hn2
  let zn := Complex.sectorRay (Real.pi / 4 - ((n : ℝ) ^ 3)⁻¹) (n : ℝ)
  have hub := hR zn ⟨(le_max_left R _).trans_lt (hnB.trans_eq hnorm.symm), by simpa using hmem⟩
  rw [norm_inv, norm_pow, hnorm] at hub
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_gt_ce : |C| * Real.exp 1 < (n : ℝ) :=
    (lt_of_lt_of_le (by linarith : |C| * Real.exp 1 < |C| * Real.exp 1 + 2)
      (le_max_right _ _)).trans hnB
  have hlt : C * ((n : ℝ) ^ 2)⁻¹ < Real.exp (-1) := by
    have hle1 : C * ((n : ℝ) ^ 2)⁻¹ ≤ |C| / (n : ℝ) ^ 2 := by
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
    have hlt2 : |C| / (n : ℝ) ^ 2 < Real.exp (-1) := by
      rw [div_lt_iff₀ (sq_pos_of_pos hn_pos), Real.exp_neg, ← div_eq_inv_mul,
        lt_div_iff₀' (Real.exp_pos 1)]
      nlinarith [abs_nonneg C]
    exact hle1.trans_lt hlt2
  linarith

/-- On the unshrunk sector $\Sigma_{\pi / 4}$, the derivative of $g(z) = z^{-1} \mathrm{e}^{-z^2}$
admits no order-$1$ Poincaré expansion along `sectorAtInfFilter 0 (Real.pi / 4)` for any
coefficient sequence $d : \mathbb{N} \to \mathbb{C}$. -/
theorem not_hasPoincareExpansion_deriv_inv_mul_exp_neg_sq (d : ℕ → ℂ) :
    ¬ HasPoincareExpansion (sectorAtInfFilter 0 (Real.pi / 4)) (fun n (z : ℂ) ↦ (z ^ n)⁻¹)
        (deriv (fun z : ℂ ↦ z⁻¹ * Complex.exp (-(z ^ 2)))) d 1 := by
  intro h
  have hlim : Tendsto (fun z : ℂ ↦ deriv (fun w : ℂ ↦ w⁻¹ * Complex.exp (-(w ^ 2))) z - d 0)
      (sectorAtInfFilter 0 (Real.pi / 4)) (𝓝 0) := by
    have ho : (fun z : ℂ ↦ deriv (fun w : ℂ ↦ w⁻¹ * Complex.exp (-(w ^ 2))) z - d 0) =o[
        sectorAtInfFilter 0 (Real.pi / 4)] (fun _ : ℂ ↦ (1 : ℂ)) := by
      have hbig := hasPoincareExpansion_iff.mp h
      simpa using hbig.trans_isLittleO
        ((isAsymptoticScale_iff.mp (isAsymptoticScale_inv_pow_sectorAtInfFilter 0 (Real.pi / 4))) 0)
    simpa using (isLittleO_one_iff ℂ).mp ho
  have hreal_tendsto : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop
      (sectorAtInfFilter 0 (Real.pi / 4)) :=
    (tendsto_sectorRay_sectorAtInfFilter (θ₀ := 0) (δ := Real.pi / 4) (γ := 0)
      (by simp [Real.pi_pos])).congr fun t ↦ by simp [Complex.sectorRay_def]
  have hreal_zero : Tendsto
      (fun t : ℝ ↦ deriv (fun w : ℂ ↦ w⁻¹ * Complex.exp (-(w ^ 2))) (t : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 3 * Real.exp (-t)) ?_
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 3)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [(hasDerivAt_inv_mul_exp_neg_sq ht0).deriv, norm_mul, Complex.norm_exp, Complex.neg_re]
    have hre : (((t : ℂ) ^ 2)).re = t ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 : ‖-((t : ℂ) ^ 2)⁻¹ - 2‖ ≤ 3 := by
      have htri := norm_sub_le (-((t : ℂ) ^ 2)⁻¹) (2 : ℂ)
      rw [norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_ofNat] at htri
      have hinv : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      linarith
    rw [hre]
    exact mul_le_mul h1 (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
  have hd0 : d 0 = 0 := by
    have hlim_d0 : Tendsto (fun t : ℝ ↦ deriv (fun w : ℂ ↦ w⁻¹ * Complex.exp (-(w ^ 2))) (t : ℂ))
        atTop (𝓝 (d 0)) := by
      simpa [Function.comp_apply] using
        (hlim.comp hreal_tendsto).add (tendsto_const_nhds (x := d 0))
    exact tendsto_nhds_unique hlim_d0 hreal_zero
  simp_rw [hd0, sub_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero] at hlim
  have hev : ∀ᶠ z : ℂ in sectorAtInfFilter 0 (Real.pi / 4),
      ‖deriv (fun w : ℂ ↦ w⁻¹ * Complex.exp (-(w ^ 2))) z‖ < Real.exp (-1) :=
    hlim.eventually (gt_mem_nhds (Real.exp_pos (-1)))
  obtain ⟨R, hR⟩ := eventually_sectorAtInfFilter_iff.mp hev
  obtain ⟨n, hnR⟩ := exists_nat_gt (max R 2)
  have hn2 : 2 ≤ n := by exact_mod_cast ((le_max_right R 2).trans_lt hnR).le
  obtain ⟨hmem, hnorm, hlb⟩ := boundary_seq_mem_and_deriv_lb hn2
  let zn := Complex.sectorRay (Real.pi / 4 - ((n : ℝ) ^ 3)⁻¹) (n : ℝ)
  have hlt := hR zn ⟨(le_max_left R 2).trans_lt (hnR.trans_eq hnorm.symm), by simpa using hmem⟩
  linarith

end Witnesses

end Asymptotics
