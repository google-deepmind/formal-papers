module

public import PaperLib.Probability.Independence.PositiveAssociation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Newman's Covariance and Characteristic Function Inequalities

This module develops the covariance and characteristic function inequalities of Newman (1980) and
Newman–Wright (1981) for positively associated real random families
(`ProbabilityTheory.IsPosAssociated`) under standard Lean axioms:

1. **Coordinatewise-Lipschitz covariance domination**: decomposing coordinatewise order-Lipschitz
   maps into sums and differences of coordinatewise nondecreasing maps bounds the absolute
   covariance `|cov[f (X ∘ τ₁), g (X ∘ τ₂); P]|` by the bilinear Lipschitz-weighted sum of
   coordinate covariances, specializing in one variable to `LipschitzWith` maps.
2. **Symmetric monotone clamping and Newman's characteristic function inequality**: combining
   symmetric clamping `x ↦ max (-M) (min M x)` (for which both `τ_M` and `id - τ_M` are continuous
   and monotone) with an indicator Fubini identity on `(-M, M]` and unit-modulus complex rotation
   yields Newman's multivariate characteristic function bound with the exact sharp constant `1 / 2`
   over off-diagonal pairs `j ≠ h` (`= 1` over ordered pairs `j < h`), both in expectation form and
   for `MeasureTheory.charFun` on `EuclideanSpace ℝ ι`.
3. **Sum characteristic function bound and independence criterion**: specializing to diagonal
   frequency vectors bounds the characteristic function defect of finite sums by
   `t ^ 2 / 2 * (Var[∑ X_j; P] - ∑ Var[X_j; P])`, and shows that pairwise uncorrelated positively
   associated `L^2(P)` random variables are mutually independent (`iIndepFun`).
4. **Rademacher sharpness and necessity witnesses**: on `TauCeti.Probability.rademacherMeasure`,
   the comonotonic pair `(id, id)` achieves asymptotic ratio `1` as `t → 0` (ruling out any
   constant `< 1 / 2`), whereas the negatively correlated pair `(id, -id)` violates the
   variance-difference bound at every nonzero frequency `t ≠ 0`.

## Main declarations

* `ProbabilityTheory.IsPosAssociated.abs_covariance_comp_fintype_le`,
  `ProbabilityTheory.IsPosAssociated.abs_covariance_comp_le`,
  `ProbabilityTheory.IsPosAssociated.abs_covariance_comp_lipschitzWith_le`,
  `ProbabilityTheory.IsPosAssociated.abs_covariance_comp_le_of_abs_sub_le`.
* `ProbabilityTheory.IsPosAssociated.covariance_clamp_le`,
  `ProbabilityTheory.IsPosAssociated.norm_integral_cexp_sum_sub_prod_le_fin`,
  `ProbabilityTheory.IsPosAssociated.norm_integral_cexp_sum_sub_prod_le`,
  `ProbabilityTheory.IsPosAssociated.norm_integral_cexp_finsetSum_sub_prod_le`,
  `ProbabilityTheory.IsPosAssociated.norm_charFun_map_toLp_sub_prod_charFun_le`.
* `ProbabilityTheory.variance_fun_finsetSum_sub_sum_variance`,
  `ProbabilityTheory.variance_fun_sum_sub_sum_variance`,
  `ProbabilityTheory.IsPosAssociated.norm_charFun_map_sum_sub_prod_charFun_le`,
  `ProbabilityTheory.IsPosAssociated.norm_charFun_map_finsetSum_sub_prod_charFun_le`,
  `ProbabilityTheory.IsPosAssociated.iIndepFun_of_covariance_eq_zero`,
  `ProbabilityTheory.IsPosAssociated.iIndepFun_iff_variance_sum_eq`.
* `ProbabilityTheory.norm_charFun_sum_replicate_pair_rademacherMeasure`,
  `ProbabilityTheory.tendsto_norm_charFun_sum_div_newman_bound_rademacherMeasure`,
  `ProbabilityTheory.exists_gt_of_lt_half_newman_charFun_rademacherMeasure`,
  `ProbabilityTheory.not_norm_charFun_sum_le_variance_diff_pair_neg_rademacherMeasure`.

## References

* Akim Adekpedjou, Aladji Babacar Niang, Chérif Mamadou Moctar Traoré, Gane samb Lo, *Central
  limit theorems for associated possibly moving partial sums and application to the
  non-stationary invariance principle*, arXiv:2108.10906 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Coordinatewise-Lipschitz monotone decomposition and covariance domination -/

section LipschitzCovariance

variable {Ω ι κ₁ κ₂ : Type*} [MeasurableSpace Ω]

private lemma two_mul_max_zero_sub (r : ℝ) : 2 * max r 0 - r = |r| := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, abs_of_nonneg hr]; ring
  · rw [max_eq_right hr, abs_of_nonpos hr]; ring

private lemma abs_apply_le_of_order_lipschitz [Fintype κ₁] {f : (κ₁ → ℝ) → ℝ} {L : κ₁ → ℝ}
    (hf_lip : ∀ x y : κ₁ → ℝ, (∀ j, x j ≤ y j) → |f y - f x| ≤ ∑ j : κ₁, L j * (y j - x j))
    (x : κ₁ → ℝ) :
    |f x| ≤ |f 0| + ∑ j : κ₁, L j * |x j| := by
  let u : κ₁ → ℝ := fun j ↦ max (x j) 0
  have hxu : ∀ j, x j ≤ u j := fun j ↦ le_max_left (x j) 0
  have h0u : ∀ j, (0 : ℝ) ≤ u j := fun j ↦ le_max_right (x j) 0
  have h1 := hf_lip x u hxu
  have h2 := hf_lip 0 u h0u
  simp only [Pi.zero_apply] at h2
  have htri : |f x| ≤ |f 0| + |f u - f x| + |f u - f 0| := by
    have hsub1 := abs_sub_le (f x) (f u) 0
    have hsub2 := abs_sub_le (f u) (f 0) 0
    rw [sub_zero, sub_zero, abs_sub_comm (f x) (f u)] at hsub1
    rw [sub_zero, sub_zero] at hsub2
    linarith
  have hsum : (∑ j : κ₁, L j * (u j - x j)) + (∑ j : κ₁, L j * (u j - 0)) =
      ∑ j : κ₁, L j * |x j| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (u j - x j) + (u j - 0) = 2 * max (x j) 0 - x j := by dsimp [u]; ring
    rw [← mul_add, hj, two_mul_max_zero_sub]
  linarith

private lemma memLp_comp_of_order_lipschitz [Fintype κ₁] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : κ₁ → Ω → ℝ} (hZ : ∀ j, MemLp (Z j) 2 P) {f : (κ₁ → ℝ) → ℝ} (hfm : Measurable f)
    {L : κ₁ → ℝ}
    (hf_lip : ∀ x y : κ₁ → ℝ, (∀ j, x j ≤ y j) → |f y - f x| ≤ ∑ j : κ₁, L j * (y j - x j)) :
    MemLp (fun ω ↦ f (fun j ↦ Z j ω)) 2 P := by
  have hΦ : AEMeasurable (fun ω (j : κ₁) ↦ Z j ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hZ j).aemeasurable
  have hmaj : MemLp (fun ω ↦ |f 0| + ∑ j : κ₁, |L j| * |Z j ω|) 2 P :=
    (memLp_const |f 0|).add
      (memLp_finsetSum Finset.univ fun j _ ↦ (hZ j).norm.const_mul |L j|)
  refine hmaj.mono (hfm.comp_aemeasurable hΦ).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hb := abs_apply_le_of_order_lipschitz hf_lip (fun j ↦ Z j ω)
  have hle : ∑ j : κ₁, L j * |Z j ω| ≤ ∑ j : κ₁, |L j| * |Z j ω| :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (le_abs_self (L j)) (abs_nonneg _)
  have hnn : 0 ≤ |f 0| + ∑ j : κ₁, |L j| * |Z j ω| :=
    add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  linarith

private lemma monotone_linear_add_of_order_lipschitz [Fintype κ₁]
    {f : (κ₁ → ℝ) → ℝ} {L : κ₁ → ℝ}
    (hf_lip : ∀ x y : κ₁ → ℝ, (∀ j, x j ≤ y j) → |f y - f x| ≤ ∑ j : κ₁, L j * (y j - x j)) :
    Monotone (fun x : κ₁ → ℝ ↦ (∑ j : κ₁, L j * x j) + f x) := by
  intro x y hxy
  have h1 := (abs_le.mp (hf_lip x y hxy)).1
  have hsum : ∑ j : κ₁, L j * (y j - x j) =
      (∑ j : κ₁, L j * y j) - ∑ j : κ₁, L j * x j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

private lemma monotone_linear_sub_of_order_lipschitz [Fintype κ₁]
    {f : (κ₁ → ℝ) → ℝ} {L : κ₁ → ℝ}
    (hf_lip : ∀ x y : κ₁ → ℝ, (∀ j, x j ≤ y j) → |f y - f x| ≤ ∑ j : κ₁, L j * (y j - x j)) :
    Monotone (fun x : κ₁ → ℝ ↦ (∑ j : κ₁, L j * x j) - f x) := by
  intro x y hxy
  have h2 := (abs_le.mp (hf_lip x y hxy)).2
  have hsum : ∑ j : κ₁, L j * (y j - x j) =
      (∑ j : κ₁, L j * y j) - ∑ j : κ₁, L j * x j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Newman's coordinatewise-Lipschitz covariance inequality** (finite-index form): if
`X : ι → Ω → ℝ` is positively associated on a probability space `(Ω, P)` and measurable maps
`f : (κ₁ → ℝ) → ℝ` , `g : (κ₂ → ℝ) → ℝ` satisfy coordinatewise order-Lipschitz bounds with weights
`L : κ₁ → ℝ` and `M : κ₂ → ℝ` , then for any `τ₁ : κ₁ → ι` and `τ₂ : κ₂ → ι` with `L^2(P)`
coordinates, `|cov[f (X ∘ τ₁), g (X ∘ τ₂); P]|` is bounded by
`∑ j, ∑ h, L j * M h * cov[X (τ₁ j), X (τ₂ h); P]` . -/
theorem IsPosAssociated.abs_covariance_comp_fintype_le [Fintype κ₁] [Fintype κ₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsPosAssociated X P)
    (τ₁ : κ₁ → ι) (τ₂ : κ₂ → ι)
    (hX₁ : ∀ j, MemLp (X (τ₁ j)) 2 P) (hX₂ : ∀ h, MemLp (X (τ₂ h)) 2 P)
    {f : (κ₁ → ℝ) → ℝ} {g : (κ₂ → ℝ) → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    {L : κ₁ → ℝ} {M : κ₂ → ℝ}
    (hf_lip : ∀ x y : κ₁ → ℝ, (∀ j, x j ≤ y j) → |f y - f x| ≤ ∑ j : κ₁, L j * (y j - x j))
    (hg_lip : ∀ x y : κ₂ → ℝ, (∀ h, x h ≤ y h) → |g y - g x| ≤ ∑ h : κ₂, M h * (y h - x h)) :
    |cov[fun ω ↦ f (fun j ↦ X (τ₁ j) ω), fun ω ↦ g (fun h ↦ X (τ₂ h) ω); P]| ≤
      ∑ j : κ₁, ∑ h : κ₂, L j * M h * cov[X (τ₁ j), X (τ₂ h); P] := by
  let Lf : (κ₁ → ℝ) → ℝ := fun x ↦ ∑ j : κ₁, L j * x j
  let Mg : (κ₂ → ℝ) → ℝ := fun y ↦ ∑ h : κ₂, M h * y h
  have hLf_meas : Measurable Lf :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hMg_meas : Measurable Mg :=
    Finset.measurable_sum Finset.univ fun h _ ↦ measurable_const.mul (measurable_pi_apply h)
  let F : Ω → ℝ := fun ω ↦ f (fun j ↦ X (τ₁ j) ω)
  let G : Ω → ℝ := fun ω ↦ g (fun h ↦ X (τ₂ h) ω)
  let LF : Ω → ℝ := fun ω ↦ ∑ j : κ₁, L j * X (τ₁ j) ω
  let MG : Ω → ℝ := fun ω ↦ ∑ h : κ₂, M h * X (τ₂ h) ω
  have hF2 : MemLp F 2 P := memLp_comp_of_order_lipschitz hX₁ hfm hf_lip
  have hG2 : MemLp G 2 P := memLp_comp_of_order_lipschitz hX₂ hgm hg_lip
  have hLF2 : MemLp LF 2 P := memLp_finsetSum Finset.univ fun j _ ↦ (hX₁ j).const_mul (L j)
  have hMG2 : MemLp MG 2 P := memLp_finsetSum Finset.univ fun h _ ↦ (hX₂ h).const_mul (M h)
  let Z : κ₁ ⊕ κ₂ → Ω → ℝ := Sum.elim (fun j ↦ X (τ₁ j)) (fun h ↦ X (τ₂ h))
  have hZ_pos : IsPosAssociated Z P := by
    have h_eq : Z = fun s ↦ X (Sum.elim τ₁ τ₂ s) := by ext (j | h) ω <;> rfl
    rw [h_eq]
    exact hX.reindex (Sum.elim τ₁ τ₂)
  have h_pair_nonneg : ∀ (u : (κ₁ → ℝ) → ℝ) (v : (κ₂ → ℝ) → ℝ),
      Monotone u → Monotone v → Measurable u → Measurable v →
      MemLp (fun ω ↦ u (fun j ↦ X (τ₁ j) ω)) 2 P →
      MemLp (fun ω ↦ v (fun h ↦ X (τ₂ h) ω)) 2 P →
      0 ≤ cov[fun ω ↦ u (fun j ↦ X (τ₁ j) ω), fun ω ↦ v (fun h ↦ X (τ₂ h) ω); P] := by
    intro u v hu hv hum hvm hu2 hv2
    let p₁ : (κ₁ ⊕ κ₂ → ℝ) → (κ₁ → ℝ) := fun z j ↦ z (Sum.inl j)
    let p₂ : (κ₁ ⊕ κ₂ → ℝ) → (κ₂ → ℝ) := fun z h ↦ z (Sum.inr h)
    have hp₁_meas : Measurable p₁ :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inl j)
    have hp₂_meas : Measurable p₂ :=
      measurable_pi_iff.mpr fun h ↦ measurable_pi_apply (Sum.inr h)
    exact hZ_pos.covariance_comp_fintype_nonneg
      (hu.comp fun _ _ hxy j ↦ hxy (Sum.inl j))
      (hv.comp fun _ _ hxy h ↦ hxy (Sum.inr h))
      (hum.comp hp₁_meas) (hvm.comp hp₂_meas) hu2 hv2
  let Fp : Ω → ℝ := LF + F
  let Fm : Ω → ℝ := LF - F
  let Gp : Ω → ℝ := MG + G
  let Gm : Ω → ℝ := MG - G
  have hFp2 : MemLp Fp 2 P := hLF2.add hF2
  have hFm2 : MemLp Fm 2 P := hLF2.sub hF2
  have hGp2 : MemLp Gp 2 P := hMG2.add hG2
  have hGm2 : MemLp Gm 2 P := hMG2.sub hG2
  have hA : 0 ≤ cov[Fp, Gp; P] := h_pair_nonneg (fun x ↦ Lf x + f x) (fun y ↦ Mg y + g y)
    (monotone_linear_add_of_order_lipschitz hf_lip)
    (monotone_linear_add_of_order_lipschitz hg_lip)
    (hLf_meas.add hfm) (hMg_meas.add hgm) hFp2 hGp2
  have hB : 0 ≤ cov[Fp, Gm; P] := h_pair_nonneg (fun x ↦ Lf x + f x) (fun y ↦ Mg y - g y)
    (monotone_linear_add_of_order_lipschitz hf_lip)
    (monotone_linear_sub_of_order_lipschitz hg_lip)
    (hLf_meas.add hfm) (hMg_meas.sub hgm) hFp2 hGm2
  have hC : 0 ≤ cov[Fm, Gp; P] := h_pair_nonneg (fun x ↦ Lf x - f x) (fun y ↦ Mg y + g y)
    (monotone_linear_sub_of_order_lipschitz hf_lip)
    (monotone_linear_add_of_order_lipschitz hg_lip)
    (hLf_meas.sub hfm) (hMg_meas.add hgm) hFm2 hGp2
  have hD : 0 ≤ cov[Fm, Gm; P] := h_pair_nonneg (fun x ↦ Lf x - f x) (fun y ↦ Mg y - g y)
    (monotone_linear_sub_of_order_lipschitz hf_lip)
    (monotone_linear_sub_of_order_lipschitz hg_lip)
    (hLf_meas.sub hfm) (hMg_meas.sub hgm) hFm2 hGm2
  have hF_eq : F = (1 / 2 : ℝ) • (Fp - Fm) := by ext ω; dsimp [Fp, Fm]; ring
  have hG_eq : G = (1 / 2 : ℝ) • (Gp - Gm) := by ext ω; dsimp [Gp, Gm]; ring
  have hLF_eq : LF = (1 / 2 : ℝ) • (Fp + Fm) := by ext ω; dsimp [Fp, Fm]; ring
  have hMG_eq : MG = (1 / 2 : ℝ) • (Gp + Gm) := by ext ω; dsimp [Gp, Gm]; ring
  have hcov_FG : cov[F, G; P] =
      (1 / 4 : ℝ) * (cov[Fp, Gp; P] - cov[Fp, Gm; P] - cov[Fm, Gp; P] + cov[Fm, Gm; P]) := by
    rw [hF_eq, hG_eq, covariance_smul_left, covariance_smul_right,
      covariance_sub_sub hFp2 hFm2 hGp2 hGm2]
    ring
  have hcov_LM : cov[LF, MG; P] =
      (1 / 4 : ℝ) * (cov[Fp, Gp; P] + cov[Fp, Gm; P] + cov[Fm, Gp; P] + cov[Fm, Gm; P]) := by
    rw [hLF_eq, hMG_eq, covariance_smul_left, covariance_smul_right,
      covariance_add_left hFp2 hFm2 (hGp2.add hGm2),
      covariance_add_right hFp2 hGp2 hGm2, covariance_add_right hFm2 hGp2 hGm2]
    ring
  have hcov_sum : cov[LF, MG; P] =
      ∑ j : κ₁, ∑ h : κ₂, L j * M h * cov[X (τ₁ j), X (τ₂ h); P] := by
    dsimp [LF, MG]
    rw [covariance_fun_sum_fun_sum (fun j ↦ (hX₁ j).const_mul (L j))
      (fun h ↦ (hX₂ h).const_mul (M h))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  rw [← hcov_sum]
  change |cov[F, G; P]| ≤ cov[LF, MG; P]
  rw [hcov_FG, hcov_LM, abs_le]
  constructor <;> linarith

/-- **Newman's coordinatewise-Lipschitz covariance inequality** (`Fin`-tuple form): for
`τ₁ : Fin m → ι` and `τ₂ : Fin k → ι` , coordinatewise order-Lipschitz measurable maps
`f : (Fin m → ℝ) → ℝ` and `g : (Fin k → ℝ) → ℝ` satisfy
`|cov[f (X ∘ τ₁), g (X ∘ τ₂); P]| ≤ ∑ j, ∑ h, L j * M h * cov[X (τ₁ j), X (τ₂ h); P]` . -/
theorem IsPosAssociated.abs_covariance_comp_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsPosAssociated X P) {m k : ℕ}
    (τ₁ : Fin m → ι) (τ₂ : Fin k → ι)
    (hX₁ : ∀ j, MemLp (X (τ₁ j)) 2 P) (hX₂ : ∀ h, MemLp (X (τ₂ h)) 2 P)
    {f : (Fin m → ℝ) → ℝ} {g : (Fin k → ℝ) → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    {L : Fin m → ℝ} {M : Fin k → ℝ}
    (hf_lip : ∀ x y : Fin m → ℝ, (∀ j, x j ≤ y j) → |f y - f x| ≤ ∑ j : Fin m, L j * (y j - x j))
    (hg_lip : ∀ x y : Fin k → ℝ, (∀ h, x h ≤ y h) →
      |g y - g x| ≤ ∑ h : Fin k, M h * (y h - x h)) :
    |cov[fun ω ↦ f (fun j ↦ X (τ₁ j) ω), fun ω ↦ g (fun h ↦ X (τ₂ h) ω); P]| ≤
      ∑ j : Fin m, ∑ h : Fin k, L j * M h * cov[X (τ₁ j), X (τ₂ h); P] := by
  exact hX.abs_covariance_comp_fintype_le τ₁ τ₂ hX₁ hX₂ hfm hgm hf_lip hg_lip

/-- **Univariate Lipschitz covariance inequality for positively associated coordinates**: if
`f, g : ℝ → ℝ` satisfy `LipschitzWith Kf f` and `LipschitzWith Kg g` , then for any `L^2(P)`
coordinates `X i, X j` of a positively associated family on a probability space `(Ω, P)` ,
`|cov[f ∘ X i, g ∘ X j; P]| ≤ Kf * Kg * cov[X i, X j; P]` . -/
theorem IsPosAssociated.abs_covariance_comp_lipschitzWith_le
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsPosAssociated X P)
    (i j : ι) (hi : MemLp (X i) 2 P) (hj : MemLp (X j) 2 P)
    {Kf Kg : ℝ≥0} {f g : ℝ → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    |cov[fun ω ↦ f (X i ω), fun ω ↦ g (X j ω); P]| ≤
      (Kf : ℝ) * (Kg : ℝ) * cov[X i, X j; P] := by
  have hb := hX.abs_covariance_comp_le (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j)
    (fun _ ↦ hi) (fun _ ↦ hj)
    (f := fun x : Fin 1 → ℝ ↦ f (x 0)) (g := fun y : Fin 1 → ℝ ↦ g (y 0))
    (hf.continuous.measurable.comp (measurable_pi_apply 0))
    (hg.continuous.measurable.comp (measurable_pi_apply 0))
    (L := fun _ ↦ (Kf : ℝ)) (M := fun _ ↦ (Kg : ℝ))
    (fun x y hxy ↦ by
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      calc |f (y 0) - f (x 0)|
        _ = dist (f (y 0)) (f (x 0)) := (Real.dist_eq _ _).symm
        _ ≤ (Kf : ℝ) * dist (y 0) (x 0) := hf.dist_le_mul (y 0) (x 0)
        _ = (Kf : ℝ) * (y 0 - x 0) := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hxy 0))])
    (fun x y hxy ↦ by
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      calc |g (y 0) - g (x 0)|
        _ = dist (g (y 0)) (g (x 0)) := (Real.dist_eq _ _).symm
        _ ≤ (Kg : ℝ) * dist (y 0) (x 0) := hg.dist_le_mul (y 0) (x 0)
        _ = (Kg : ℝ) * (y 0 - x 0) := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hxy 0))])
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hb

/-- Real-constant univariate Lipschitz covariance inequality for positively associated
coordinates. -/
theorem IsPosAssociated.abs_covariance_comp_le_of_abs_sub_le
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : IsPosAssociated X P)
    (i j : ι) (hi : MemLp (X i) 2 P) (hj : MemLp (X j) 2 P)
    {L M : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x y : ℝ, x ≤ y → |f y - f x| ≤ L * (y - x))
    (hg : ∀ x y : ℝ, x ≤ y → |g y - g x| ≤ M * (y - x)) :
    |cov[fun ω ↦ f (X i ω), fun ω ↦ g (X j ω); P]| ≤ L * M * cov[X i, X j; P] := by
  have hL : 0 ≤ L := by have h01 := hf 0 1 zero_le_one; linarith [abs_nonneg (f 1 - f 0)]
  have hM : 0 ≤ M := by have h01 := hg 0 1 zero_le_one; linarith [abs_nonneg (g 1 - g 0)]
  let Kf : ℝ≥0 := ⟨L, hL⟩
  let Kg : ℝ≥0 := ⟨M, hM⟩
  have hf_lip : LipschitzWith Kf f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hf x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hf y x hyx
  have hg_lip : LipschitzWith Kg g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (g x) (g y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hg x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hg y x hyx
  exact hX.abs_covariance_comp_lipschitzWith_le i j hi hj hf_lip hg_lip

end LipschitzCovariance

/-! ### Symmetric monotone clamping and Newman's characteristic function inequality -/

section NewmanCharacteristicFunction

variable {Ω ι : Type*} [MeasurableSpace Ω]

private def clampReal (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma continuous_clampReal (M : ℝ) : Continuous (clampReal M) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma monotone_clampReal (M : ℝ) : Monotone (clampReal M) :=
  monotone_const.max (monotone_const.min monotone_id)

private lemma sub_clampReal_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    x - clampReal M x = min 0 (x + M) + max 0 (x - M) := by
  dsimp [clampReal]
  rcases le_total x (-M) with hx1 | hx1
  · have hxM : x ≤ M := hx1.trans (by linarith)
    rw [min_eq_right hxM, max_eq_left hx1, min_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring
  · rcases le_total x M with hx2 | hx2
    · rw [min_eq_right hx2, max_eq_right hx1, min_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
    · rw [min_eq_left hx2, max_eq_right (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring

private lemma monotone_id_sub_clampReal {M : ℝ} (hM : 0 ≤ M) :
    Monotone (fun x : ℝ ↦ x - clampReal M x) := by
  intro x y hxy
  dsimp only
  rw [sub_clampReal_eq hM x, sub_clampReal_eq hM y]
  exact add_le_add (min_le_min_left 0 (by linarith)) (max_le_max_left 0 (by linarith))

private lemma abs_clampReal_le_self {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampReal M x| ≤ M := by
  dsimp [clampReal]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clampReal_le_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampReal M x| ≤ |x| := by
  dsimp [clampReal]
  rw [abs_le]
  exact ⟨(le_min (by linarith [abs_nonneg x]) (neg_abs_le x)).trans (le_max_right _ _),
    max_le (by linarith [abs_nonneg x]) ((min_le_right _ x).trans (le_abs_self x))⟩

private lemma memLp_clampReal_comp {P : Measure Ω} {F : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : MemLp F 2 P) : MemLp (fun ω ↦ clampReal M (F ω)) 2 P :=
  hF.mono ((continuous_clampReal M).comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_clampReal_le_abs hM (F ω))

private lemma tendsto_clampReal_nat_add_one (x : ℝ) :
    Tendsto (fun k : ℕ ↦ clampReal ((k : ℝ) + 1) x) atTop (𝓝 x) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun k hk ↦ ?_
  have h_abs : |x| ≤ (k : ℝ) + 1 := by
    have hk' : (Nat.ceil |x| : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith [Nat.le_ceil |x|]
  dsimp [clampReal]
  rw [min_eq_right ((le_abs_self x).trans h_abs), max_eq_right (by linarith [neg_abs_le x])]

/-- **Symmetric clamping covariance domination**: for `0 ≤ M` and square-integrable coordinates
`X j, X h` of a positively associated family on a finite measure space `(Ω, P)` , clamping each
coordinate to `[-M, M]` via `x ↦ max (-M) (min M x)` yields a nonnegative covariance bounded above
by `cov[X j, X h; P]` . -/
theorem IsPosAssociated.covariance_clamp_le {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} (hX : IsPosAssociated X P) {M : ℝ} (hM : 0 ≤ M) (j h : ι)
    (hj : MemLp (X j) 2 P) (hh : MemLp (X h) 2 P) :
    cov[fun ω ↦ max (-M) (min M (X j ω)), fun ω ↦ max (-M) (min M (X h ω)); P] ≤
      cov[X j, X h; P] := by
  let Uj : Ω → ℝ := fun ω ↦ clampReal M (X j ω)
  let Uh : Ω → ℝ := fun ω ↦ clampReal M (X h ω)
  let Rj : Ω → ℝ := fun ω ↦ X j ω - clampReal M (X j ω)
  let Rh : Ω → ℝ := fun ω ↦ X h ω - clampReal M (X h ω)
  have hUj : MemLp Uj 2 P := memLp_clampReal_comp hM hj
  have hUh : MemLp Uh 2 P := memLp_clampReal_comp hM hh
  have hRj : MemLp Rj 2 P := hj.sub hUj
  have hRh : MemLp Rh 2 P := hh.sub hUh
  have h_rem_meas : Measurable (fun x : ℝ ↦ x - clampReal M x) :=
    measurable_id.sub (continuous_clampReal M).measurable
  have hUR : 0 ≤ cov[Uj, Rh; P] :=
    hX.covariance_comp_nonneg ![j, h]
      (fun _ _ hxy ↦ monotone_clampReal M (hxy 0))
      (fun _ _ hxy ↦ monotone_id_sub_clampReal hM (hxy 1))
      ((continuous_clampReal M).measurable.comp (measurable_pi_apply 0))
      (h_rem_meas.comp (measurable_pi_apply 1)) hUj hRh
  have hRU : 0 ≤ cov[Rj, Uh; P] :=
    hX.covariance_comp_nonneg ![j, h]
      (fun _ _ hxy ↦ monotone_id_sub_clampReal hM (hxy 0))
      (fun _ _ hxy ↦ monotone_clampReal M (hxy 1))
      (h_rem_meas.comp (measurable_pi_apply 0))
      ((continuous_clampReal M).measurable.comp (measurable_pi_apply 1)) hRj hUh
  have hRR : 0 ≤ cov[Rj, Rh; P] :=
    hX.covariance_comp_nonneg ![j, h]
      (fun _ _ hxy ↦ monotone_id_sub_clampReal hM (hxy 0))
      (fun _ _ hxy ↦ monotone_id_sub_clampReal hM (hxy 1))
      (h_rem_meas.comp (measurable_pi_apply 0))
      (h_rem_meas.comp (measurable_pi_apply 1)) hRj hRh
  have hXj_eq : X j = Uj + Rj := by ext ω; dsimp [Uj, Rj]; ring
  have hXh_eq : X h = Uh + Rh := by ext ω; dsimp [Uh, Rh]; ring
  have h_decomp : cov[X j, X h; P] =
      cov[Uj, Uh; P] + cov[Uj, Rh; P] + cov[Rj, Uh; P] + cov[Rj, Rh; P] := by
    rw [hXj_eq, hXh_eq, covariance_add_left hUj hRj (hUh.add hRh),
      covariance_add_right hUj hUh hRh, covariance_add_right hRj hUh hRh]
    ring
  change cov[Uj, Uh; P] ≤ cov[X j, X h; P]
  linarith

private noncomputable def indLe (v y : ℝ) : ℝ := if v ≤ y then 1 else 0

private lemma monotone_indLe (v : ℝ) : Monotone (indLe v) := by
  intro y₁ y₂ hy
  dsimp [indLe]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hy) h2
  · norm_num
  · exact le_rfl

private lemma measurable_indLe (v : ℝ) : Measurable (indLe v) := by
  have h_eq : indLe v = (Set.Ici v).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; simp [indLe, Set.indicator_apply]
  rw [h_eq]
  exact measurable_const.indicator measurableSet_Ici

private lemma abs_indLe_le_one (v y : ℝ) : |indLe v y| ≤ 1 := by
  dsimp [indLe]; split_ifs <;> norm_num

private lemma set_Iic_inter_Ioc_eq {M y : ℝ} (hyM : y ≤ M) :
    Set.Iic y ∩ Set.Ioc (-M) M = Set.Ioc (-M) y := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
  exact ⟨fun ⟨hvy, hMv, _⟩ ↦ ⟨hMv, hvy⟩, fun ⟨hMv, hvy⟩ ↦ ⟨hvy, hMv, hvy.trans hyM⟩⟩

private lemma integral_indLe_Ioc {M y : ℝ} (hMy : -M ≤ y) (hyM : y ≤ M) :
    ∫ v in Set.Ioc (-M) M, indLe v y = y + M := by
  have h_ind : (fun v ↦ indLe v y) = (Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) := by
    ext v; simp [indLe, Set.indicator_apply]
  rw [h_ind, MeasureTheory.integral_indicator measurableSet_Iic, Measure.restrict_restrict
    measurableSet_Iic, set_Iic_inter_Ioc_eq hyM, integral_const, Measure.real_def,
    Measure.restrict_apply_univ, ← Measure.real_def, Real.volume_real_Ioc_of_le hMy, smul_eq_mul,
    mul_one, sub_neg_eq_add]

private lemma integral_cexp_deriv_indLe_Ioc (s : ℝ) {M y : ℝ} (hMy : -M ≤ y) (hyM : y ≤ M) :
    (∫ v in Set.Ioc (-M) M,
        (s : ℂ) * Complex.I * Complex.exp ((s : ℂ) * (v : ℂ) * Complex.I) * (indLe v y : ℂ)) =
      Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) -
        Complex.exp ((s : ℂ) * ((-M : ℝ) : ℂ) * Complex.I) := by
  let ψ : ℝ → ℂ := fun v ↦ (s : ℂ) * Complex.I * Complex.exp ((s : ℂ) * (v : ℂ) * Complex.I)
  have h_ind : (fun v ↦ ψ v * (indLe v y : ℂ)) = (Set.Iic y).indicator ψ := by
    ext v
    by_cases hvy : v ≤ y <;> simp [indLe, hvy]
  change (∫ v in Set.Ioc (-M) M, ψ v * (indLe v y : ℂ)) = _
  rw [h_ind, MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, set_Iic_inter_Ioc_eq hyM,
    ← intervalIntegral.integral_of_le hMy]
  have hderiv : ∀ v ∈ Set.uIcc (-M) y,
      HasDerivAt (fun x : ℝ ↦ Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)) (ψ v) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ (s : ℂ) * (x : ℂ) * Complex.I) ((s : ℂ) * Complex.I) v := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (s : ℂ)).mul_const Complex.I
    exact h1.cexp.congr_deriv (by dsimp [ψ]; ring)
  have hint : IntervalIntegrable ψ volume (-M) y :=
    Continuous.intervalIntegrable (by dsimp [ψ]; fun_prop) (-M) y
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma norm_exp_ofReal_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hprod : Complex.exp ((y : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) =
      Complex.exp ((x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; rw [Complex.ofReal_sub]; ring
  have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, hprod]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private lemma monotone_linear_sub_re_mul_cexp {m : ℕ} (t : Fin m → ℝ) {α : ℂ} (hα : ‖α‖ = 1) :
    Monotone (fun z : Fin m → ℝ ↦
      (∑ j : Fin m, |t j| * z j) -
        (α * Complex.exp (∑ j : Fin m, (t j : ℂ) * (z j : ℂ) * Complex.I)).re) := by
  intro z₁ z₂ hz
  dsimp only
  have hexp_eq : ∀ z : Fin m → ℝ,
      Complex.exp (∑ j : Fin m, (t j : ℂ) * (z j : ℂ) * Complex.I) =
        Complex.exp (((∑ j : Fin m, t j * z j : ℝ) : ℂ) * Complex.I) := fun z ↦ by
    congr 1; push_cast; rw [Finset.sum_mul]
  rw [hexp_eq z₁, hexp_eq z₂]
  set θ₁ : ℝ := ∑ j : Fin m, t j * z₁ j
  set θ₂ : ℝ := ∑ j : Fin m, t j * z₂ j
  have hre : (α * Complex.exp ((θ₂ : ℂ) * Complex.I)).re -
        (α * Complex.exp ((θ₁ : ℂ) * Complex.I)).re ≤
      ∑ j : Fin m, |t j| * (z₂ j - z₁ j) := by
    calc (α * Complex.exp ((θ₂ : ℂ) * Complex.I)).re -
          (α * Complex.exp ((θ₁ : ℂ) * Complex.I)).re
      _ = (α * (Complex.exp ((θ₂ : ℂ) * Complex.I) -
            Complex.exp ((θ₁ : ℂ) * Complex.I))).re := by
          rw [mul_sub, Complex.sub_re]
      _ ≤ |(α * (Complex.exp ((θ₂ : ℂ) * Complex.I) -
            Complex.exp ((θ₁ : ℂ) * Complex.I))).re| := le_abs_self _
      _ ≤ ‖α * (Complex.exp ((θ₂ : ℂ) * Complex.I) -
            Complex.exp ((θ₁ : ℂ) * Complex.I))‖ := Complex.abs_re_le_norm _
      _ ≤ |θ₂ - θ₁| := by
          rw [norm_mul, hα, one_mul]
          exact norm_exp_ofReal_mul_I_sub_le θ₂ θ₁
      _ = |∑ j : Fin m, t j * (z₂ j - z₁ j)| := by
          dsimp [θ₁, θ₂]; rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
      _ ≤ ∑ j : Fin m, |t j * (z₂ j - z₁ j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |t j| * (z₂ j - z₁ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hz j))]
  have hsum : ∑ j : Fin m, |t j| * (z₂ j - z₁ j) =
      (∑ j : Fin m, |t j| * z₂ j) - ∑ j : Fin m, |t j| * z₁ j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

private lemma covariance_eq_integral_sub_left_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {U W : Ω → ℝ} (hU : MemLp U 2 P) (hW : MemLp W 2 P) :
    cov[U, W; P] = ∫ ω, (U ω - ∫ x, U x ∂P) * W ω ∂P := by
  let mU : ℝ := ∫ x, U x ∂P
  have hUW : Integrable (fun ω ↦ U ω * W ω) P := hU.integrable_mul hW
  have hmUW : Integrable (fun ω ↦ mU * W ω) P := (hW.integrable one_le_two).const_mul mU
  have hexp : (fun ω ↦ (U ω - mU) * W ω) = fun ω ↦ U ω * W ω - mU * W ω := by ext ω; ring
  rw [covariance_eq_sub hU hW]
  change (∫ ω, U ω * W ω ∂P) - mU * (∫ ω, W ω ∂P) = ∫ ω, (U ω - mU) * W ω ∂P
  rw [hexp, integral_sub hUW hmUW, integral_const_mul]

private lemma norm_eq_re_star_div_norm_mul (c : ℂ) :
    ‖c‖ = ((if c = 0 then (1 : ℂ) else star c / (‖c‖ : ℂ)) * c).re := by
  split_ifs with hc
  · simp [hc]
  · have hnorm_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hmul : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [div_mul_eq_mul_div, hmul, Complex.div_ofReal_re, Complex.ofReal_re, sq,
      mul_div_cancel_right₀ _ hnorm_ne]

private lemma norm_star_div_norm_ite (c : ℂ) :
    ‖if c = 0 then (1 : ℂ) else star c / (‖c‖ : ℂ)‖ = 1 := by
  split_ifs with hc
  · simp
  · have hnorm_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
      div_self hnorm_ne]

private lemma norm_integral_cexp_sub_mean_mul_indLe_le {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {Z : Fin m → Ω → ℝ} {Y : Ω → ℝ}
    (hZY : IsPosAssociated (Sum.elim Z (fun _ : Unit ↦ Y)) P)
    (hZ_meas : ∀ j, Measurable (Z j)) (hY_meas : Measurable Y)
    (hZj2 : ∀ j, MemLp (Z j) 2 P) (t : Fin m → ℝ) (v : ℝ) :
    let F : Ω → ℂ := fun ω ↦ Complex.exp (∑ j : Fin m, (t j : ℂ) * (Z j ω : ℂ) * Complex.I)
    ‖∫ ω, (F ω - ∫ x, F x ∂P) * (indLe v (Y ω) : ℂ) ∂P‖ ≤
      ∑ j : Fin m, |t j| * cov[Z j, fun ω ↦ indLe v (Y ω); P] := by
  intro F
  let mF : ℂ := ∫ x, F x ∂P
  have hF_meas : Measurable F := by dsimp [F]; fun_prop
  have hF_norm : ∀ ω, ‖F ω‖ = 1 := fun ω ↦ by
    dsimp [F]
    have hexp : (∑ j : Fin m, (t j : ℂ) * (Z j ω : ℂ) * Complex.I) =
        ((∑ j : Fin m, t j * Z j ω : ℝ) : ℂ) * Complex.I := by push_cast; rw [Finset.sum_mul]
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I _
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ (hF_norm ω).le)
  have hmF_le : ‖mF‖ ≤ 1 :=
    (MeasureTheory.norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω ↦ (hF_norm ω).le)).trans_eq (by simp)
  let c : ℂ := ∫ ω, (F ω - mF) * (indLe v (Y ω) : ℂ) ∂P
  let α : ℂ := if c = 0 then 1 else star c / (‖c‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := norm_star_div_norm_ite c
  let hα_fun : (Fin m → ℝ) → ℝ := fun z ↦
    (α * Complex.exp (∑ j : Fin m, (t j : ℂ) * (z j : ℂ) * Complex.I)).re
  let U : Ω → ℝ := fun ω ↦ hα_fun (fun j ↦ Z j ω)
  let W : Ω → ℝ := fun ω ↦ indLe v (Y ω)
  have hU2 : MemLp U 2 P :=
    MemLp.of_bound
      ((Complex.continuous_re.measurable.comp
        (measurable_const.mul hF_meas)).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by
        change ‖(α * F ω).re‖ ≤ 1
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hα_norm, hF_norm, one_mul]))
  have hW2 : MemLp W 2 P :=
    MemLp.of_bound ((measurable_indLe v).comp hY_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_indLe_le_one v (Y ω))
  have h_re_eq : (α * c).re = cov[U, W; P] := by
    have h_int_W : Integrable (fun ω ↦ (F ω - mF) * (W ω : ℂ)) P :=
      Integrable.of_bound
        ((hF_meas.sub measurable_const).mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_indLe v).comp hY_meas))).aestronglyMeasurable 2
        (Eventually.of_forall fun ω ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsub : ‖F ω - mF‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hF_norm ω, hmF_le])
          have hind : |W ω| ≤ 1 := abs_indLe_le_one v (Y ω)
          nlinarith [norm_nonneg (F ω - mF), abs_nonneg (W ω)])
    have hmU : (α * mF).re = ∫ x, U x ∂P := by
      dsimp [mF, U, hα_fun, F]
      rw [← integral_const_mul, ← RCLike.re_to_complex, ← integral_re (hF_int.const_mul α)]
      rfl
    change (α * ∫ ω, (F ω - mF) * (W ω : ℂ) ∂P).re = cov[U, W; P]
    rw [← integral_const_mul, ← RCLike.re_to_complex,
      ← integral_re (h_int_W.const_mul α), covariance_eq_integral_sub_left_mul hU2 hW2]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hmul_eq : α * ((F ω - mF) * (W ω : ℂ)) = (W ω : ℂ) * (α * F ω - α * mF) := by ring
    rw [hmul_eq, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.sub_re, hmU, mul_comm]
  have h_mono_diff : Monotone (fun z : Fin m → ℝ ↦ (∑ j : Fin m, |t j| * z j) - hα_fun z) :=
    monotone_linear_sub_re_mul_cexp t hα_norm
  have h_meas_diff : Measurable (fun z : Fin m → ℝ ↦ (∑ j : Fin m, |t j| * z j) - hα_fun z) := by
    refine (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)).sub ?_
    dsimp [hα_fun]; fun_prop
  let LZ : Ω → ℝ := fun ω ↦ ∑ j : Fin m, |t j| * Z j ω
  have hLZ2 : MemLp LZ 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hZj2 j).const_mul |t j|
  have h_pos_cov : 0 ≤ cov[LZ - U, W; P] := by
    let p₁ : (Fin m ⊕ Unit → ℝ) → (Fin m → ℝ) := fun z j ↦ z (Sum.inl j)
    have hp₁ : Measurable p₁ :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inl j)
    exact hZY.covariance_comp_fintype_nonneg
      (h_mono_diff.comp fun _ _ hxy j ↦ hxy (Sum.inl j))
      ((monotone_indLe v).comp fun _ _ hxy ↦ hxy (Sum.inr ()))
      (h_meas_diff.comp hp₁)
      ((measurable_indLe v).comp (measurable_pi_apply (Sum.inr ())))
      (hLZ2.sub hU2) hW2
  rw [covariance_sub_left hLZ2 hU2 hW2] at h_pos_cov
  have hLZ_cov : cov[LZ, W; P] = ∑ j : Fin m, |t j| * cov[Z j, W; P] := by
    dsimp [LZ]
    rw [covariance_fun_sum_left (fun j ↦ (hZj2 j).const_mul |t j|) hW2]
    exact Finset.sum_congr rfl fun j _ ↦ covariance_const_mul_left |t j|
  change ‖c‖ ≤ _
  rw [norm_eq_re_star_div_norm_mul c]
  change (α * c).re ≤ _
  linarith

private lemma integrable_and_integral_cov_indLe_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    {M : ℝ} (hX_bdd : ∀ ω, |X ω| ≤ M) (hY_bdd : ∀ ω, |Y ω| ≤ M) :
    let μM : Measure ℝ := volume.restrict (Set.Ioc (-M) M)
    Integrable (fun v ↦ cov[X, fun ω ↦ indLe v (Y ω); P]) μM ∧
    (∫ v, cov[X, fun ω ↦ indLe v (Y ω); P] ∂μM) = cov[X, Y; P] := by
  intro μM
  have hX2 : MemLp X 2 P :=
    MemLp.of_bound hX_meas.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hX_bdd ω)
  have hY2 : MemLp Y 2 P :=
    MemLp.of_bound hY_meas.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_bdd ω)
  have h_ind_pair_meas : Measurable (fun p : Ω × ℝ ↦ indLe p.2 (Y p.1)) := by
    have h_eq : (fun p : Ω × ℝ ↦ indLe p.2 (Y p.1)) =
        {p : Ω × ℝ | p.2 ≤ Y p.1}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; simp [indLe, Set.indicator_apply]
    rw [h_eq]
    exact measurable_const.indicator (measurableSet_le measurable_snd (hY_meas.comp measurable_fst))
  let mX : ℝ := ∫ x, X x ∂P
  have hmX_le : |mX| ≤ M := by
    have hb := MeasureTheory.norm_integral_le_of_norm_le (f := X) (μ := P) (integrable_const M)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hX_bdd ω)
    simpa [mX, Real.norm_eq_abs] using hb
  let G : Ω → ℝ → ℝ := fun ω v ↦ (X ω - mX) * indLe v (Y ω)
  have hG_meas : Measurable (Function.uncurry G) :=
    ((hX_meas.comp measurable_fst).sub measurable_const).mul h_ind_pair_meas
  have hG_int : Integrable (Function.uncurry G) (P.prod μM) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun p ↦ by
        change ‖(X p.1 - mX) * indLe p.2 (Y p.1)‖ ≤ 2 * M
        rw [Real.norm_eq_abs, abs_mul]
        have hsub : |X p.1 - mX| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hX_bdd p.1, hmX_le])
        have hind : |indLe p.2 (Y p.1)| ≤ 1 := abs_indLe_le_one _ _
        nlinarith [abs_nonneg (X p.1 - mX), abs_nonneg (indLe p.2 (Y p.1))])
  have h_eq_G : (fun v ↦ cov[X, fun ω ↦ indLe v (Y ω); P]) = fun v ↦ ∫ ω, G ω v ∂P := by
    ext v
    have hW2 : MemLp (fun ω ↦ indLe v (Y ω)) 2 P :=
      MemLp.of_bound ((measurable_indLe v).comp hY_meas).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_indLe_le_one v (Y ω))
    exact covariance_eq_integral_sub_left_mul hX2 hW2
  rw [h_eq_G]
  refine ⟨hG_int.integral_prod_right, ?_⟩
  rw [← MeasureTheory.integral_integral_swap hG_int]
  have h_inner : ∀ ω : Ω, (∫ v, G ω v ∂μM) = (X ω - mX) * (Y ω + M) := fun ω ↦ by
    obtain ⟨hMy, hyM⟩ := abs_le.mp (hY_bdd ω)
    dsimp [G, μM]
    rw [integral_const_mul, integral_indLe_Ioc hMy hyM]
  simp_rw [h_inner]
  have h_cov_M := covariance_eq_integral_sub_left_mul hX2 (W := fun ω ↦ Y ω + M)
    (hY2.add (memLp_const M))
  rw [← h_cov_M, covariance_add_const_right (hY2.integrable one_le_two) M]

private lemma norm_integral_cexp_mul_sub_le_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {Z : Fin m → Ω → ℝ} {Y : Ω → ℝ}
    (hZY : IsPosAssociated (Sum.elim Z (fun _ : Unit ↦ Y)) P)
    (hZ_meas : ∀ j, Measurable (Z j)) (hY_meas : Measurable Y)
    {M : ℝ} (hZ_bdd : ∀ j ω, |Z j ω| ≤ M) (hY_bdd : ∀ ω, |Y ω| ≤ M)
    (t : Fin m → ℝ) (s : ℝ) :
    ‖(∫ ω, Complex.exp (∑ j : Fin m, (t j : ℂ) * (Z j ω : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * (Y ω : ℂ) * Complex.I) ∂P) -
        (∫ ω, Complex.exp (∑ j : Fin m, (t j : ℂ) * (Z j ω : ℂ) * Complex.I) ∂P) *
          (∫ ω, Complex.exp ((s : ℂ) * (Y ω : ℂ) * Complex.I) ∂P)‖ ≤
      ∑ j : Fin m, |t j * s| * cov[Z j, Y; P] := by
  let μM : Measure ℝ := volume.restrict (Set.Ioc (-M) M)
  let F : Ω → ℂ := fun ω ↦ Complex.exp (∑ j : Fin m, (t j : ℂ) * (Z j ω : ℂ) * Complex.I)
  let EY : Ω → ℂ := fun ω ↦ Complex.exp ((s : ℂ) * (Y ω : ℂ) * Complex.I)
  let c₀ : ℂ := Complex.exp ((s : ℂ) * ((-M : ℝ) : ℂ) * Complex.I)
  let ψ : ℝ → ℂ := fun v ↦ (s : ℂ) * Complex.I * Complex.exp ((s : ℂ) * (v : ℂ) * Complex.I)
  let mF : ℂ := ∫ ω, F ω ∂P
  have hF_meas : Measurable F := by dsimp [F]; fun_prop
  have hEY_meas : Measurable EY := by dsimp [EY]; fun_prop
  have hψ_meas : Measurable ψ := by dsimp [ψ]; fun_prop
  have hF_norm : ∀ ω, ‖F ω‖ = 1 := fun ω ↦ by
    dsimp [F]
    have hexp : (∑ j : Fin m, (t j : ℂ) * (Z j ω : ℂ) * Complex.I) =
        ((∑ j : Fin m, t j * Z j ω : ℝ) : ℂ) * Complex.I := by push_cast; rw [Finset.sum_mul]
    rw [hexp]; exact Complex.norm_exp_ofReal_mul_I _
  have hEY_norm : ∀ ω, ‖EY ω‖ = 1 := fun ω ↦ by
    dsimp [EY]; rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
  have hψ_norm : ∀ v, ‖ψ v‖ = |s| := fun v ↦ by
    dsimp [ψ]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ (hF_norm ω).le)
  have hEY_int : Integrable EY P :=
    Integrable.of_bound hEY_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ (hEY_norm ω).le)
  have hFEY_int : Integrable (fun ω ↦ F ω * EY ω) P :=
    Integrable.of_bound (hF_meas.mul hEY_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [norm_mul, hF_norm, hEY_norm, mul_one])
  have hmF_le : ‖mF‖ ≤ 1 :=
    (MeasureTheory.norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω ↦ (hF_norm ω).le)).trans_eq (by simp)
  have h_ind_pair_meas : Measurable (fun p : Ω × ℝ ↦ indLe p.2 (Y p.1)) := by
    have h_eq : (fun p : Ω × ℝ ↦ indLe p.2 (Y p.1)) =
        {p : Ω × ℝ | p.2 ≤ Y p.1}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; simp [indLe, Set.indicator_apply]
    rw [h_eq]
    exact measurable_const.indicator (measurableSet_le measurable_snd (hY_meas.comp measurable_fst))
  let K : Ω → ℝ → ℂ := fun ω v ↦ ψ v * ((F ω - mF) * (indLe v (Y ω) : ℂ))
  have hK_meas : Measurable (Function.uncurry K) :=
    (hψ_meas.comp measurable_snd).mul
      (((hF_meas.comp measurable_fst).sub measurable_const).mul
        (Complex.continuous_ofReal.measurable.comp h_ind_pair_meas))
  have hK_int : Integrable (Function.uncurry K) (P.prod μM) :=
    Integrable.of_bound hK_meas.aestronglyMeasurable (2 * |s|)
      (Eventually.of_forall fun p ↦ by
        change ‖ψ p.2 * ((F p.1 - mF) * (indLe p.2 (Y p.1) : ℂ))‖ ≤ 2 * |s|
        rw [norm_mul, hψ_norm p.2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsub : ‖F p.1 - mF‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hF_norm p.1, hmF_le])
        have hind : |indLe p.2 (Y p.1)| ≤ 1 := abs_indLe_le_one _ _
        have hprod2 : ‖F p.1 - mF‖ * |indLe p.2 (Y p.1)| ≤ 2 := by
          calc ‖F p.1 - mF‖ * |indLe p.2 (Y p.1)|
            _ ≤ ‖F p.1 - mF‖ * 1 := mul_le_mul_of_nonneg_left hind (norm_nonneg _)
            _ ≤ 2 := by linarith
        calc |s| * (‖F p.1 - mF‖ * |indLe p.2 (Y p.1)|)
          _ ≤ |s| * 2 := mul_le_mul_of_nonneg_left hprod2 (abs_nonneg s)
          _ = 2 * |s| := mul_comm _ _)
  have h_cov_id : (∫ ω, F ω * EY ω ∂P) - mF * (∫ ω, EY ω ∂P) =
      ∫ v, ψ v * (∫ ω, (F ω - mF) * (indLe v (Y ω) : ℂ) ∂P) ∂μM := by
    have h1 : (∫ ω, F ω * EY ω ∂P) - mF * (∫ ω, EY ω ∂P) =
        ∫ ω, (F ω - mF) * (EY ω - c₀) ∂P := by
      let g₁ : Ω → ℂ := fun ω ↦ F ω * EY ω - mF * EY ω
      let g₂ : Ω → ℂ := fun ω ↦ (F ω - mF) * c₀
      have hg₁ : Integrable g₁ P := hFEY_int.sub (hEY_int.const_mul mF)
      have hg₂ : Integrable g₂ P := (hF_int.sub (integrable_const mF)).mul_const c₀
      have hexp : (fun ω ↦ (F ω - mF) * (EY ω - c₀)) = fun ω ↦ g₁ ω - g₂ ω := by
        ext ω; dsimp [g₁, g₂]; ring
      rw [hexp, integral_sub hg₁ hg₂]
      dsimp [g₁, g₂]
      rw [integral_sub hFEY_int (hEY_int.const_mul mF), integral_const_mul, integral_mul_const,
        integral_sub hF_int (integrable_const mF), integral_const, probReal_univ, one_smul]
      dsimp [mF]; ring
    rw [h1]
    have h2 : ∀ ω : Ω, (F ω - mF) * (EY ω - c₀) = ∫ v, K ω v ∂μM := fun ω ↦ by
      obtain ⟨hMy, hyM⟩ := abs_le.mp (hY_bdd ω)
      have h_ey := (integral_cexp_deriv_indLe_Ioc s hMy hyM).symm
      change (F ω - mF) * (EY ω - c₀) = _
      rw [h_ey, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp [K, ψ]; ring
    simp_rw [h2]
    rw [MeasureTheory.integral_integral_swap hK_int]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp [K]; rw [integral_const_mul]
  have hZj2 : ∀ j : Fin m, MemLp (Z j) 2 P := fun j ↦
    MemLp.of_bound (hZ_meas j).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_bdd j ω)
  let cv : ℝ → ℂ := fun v ↦ ∫ ω, (F ω - mF) * (indLe v (Y ω) : ℂ) ∂P
  have hcv_le : ∀ v : ℝ,
      ‖cv v‖ ≤ ∑ j : Fin m, |t j| * cov[Z j, fun ω ↦ indLe v (Y ω); P] := fun v ↦
    norm_integral_cexp_sub_mean_mul_indLe_le hZY hZ_meas hY_meas hZj2 t v
  have h_cov_int : ∀ j : Fin m,
      Integrable (fun v ↦ cov[Z j, fun ω ↦ indLe v (Y ω); P]) μM ∧
      (∫ v, cov[Z j, fun ω ↦ indLe v (Y ω); P] ∂μM) = cov[Z j, Y; P] := fun j ↦
    integrable_and_integral_cov_indLe_of_bdd (hZ_meas j) hY_meas (hZ_bdd j) hY_bdd
  let g_maj : ℝ → ℝ := fun v ↦ ∑ j : Fin m, |t j * s| * cov[Z j, fun ω ↦ indLe v (Y ω); P]
  have hg_maj_int : Integrable g_maj μM :=
    integrable_finsetSum Finset.univ fun j _ ↦ (h_cov_int j).1.const_mul |t j * s|
  change ‖(∫ ω, F ω * EY ω ∂P) - mF * (∫ ω, EY ω ∂P)‖ ≤ _
  rw [h_cov_id]
  refine (MeasureTheory.norm_integral_le_of_norm_le hg_maj_int
    (Eventually.of_forall fun v ↦ ?_)).trans_eq ?_
  · change ‖ψ v * cv v‖ ≤ g_maj v
    rw [norm_mul, hψ_norm]
    calc |s| * ‖cv v‖
      _ ≤ |s| * ∑ j : Fin m, |t j| * cov[Z j, fun ω ↦ indLe v (Y ω); P] :=
        mul_le_mul_of_nonneg_left (hcv_le v) (abs_nonneg s)
      _ = ∑ j : Fin m, |t j * s| * cov[Z j, fun ω ↦ indLe v (Y ω); P] := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul]; ring
  · dsimp [g_maj]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (h_cov_int j).1.const_mul |t j * s|]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, (h_cov_int j).2]

private lemma filter_lt_castSucc_eq (n : ℕ) (j : Fin n) :
    Finset.univ.filter (· < j.castSucc) =
      (Finset.univ.filter (· < j)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · have hne : h ≠ Fin.last n := (hlt.trans (Fin.castSucc_lt_last j)).ne
    refine ⟨h.castPred hne, ?_, Fin.castSucc_castPred h hne⟩
    rwa [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred]
  · rintro ⟨a, ha, rfl⟩
    exact Fin.castSucc_lt_castSucc_iff.mpr ha

private lemma filter_lt_last_eq (n : ℕ) :
    Finset.univ.filter (· < Fin.last n) =
      Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  refine ⟨fun hlt ↦ ⟨h.castPred hlt.ne, Fin.castSucc_castPred h hlt.ne⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact Fin.castSucc_lt_last a

private lemma norm_integral_cexp_sum_sub_prod_le_of_bdd {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ {n : ℕ} {Y : Fin n → Ω → ℝ},
      IsPosAssociated Y P → (∀ j, Measurable (Y j)) →
      ∀ {M : ℝ}, (∀ j ω, |Y j ω| ≤ M) → (t : Fin n → ℝ) →
      ‖(∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (Y j ω : ℂ) * Complex.I) ∂P) -
          ∏ j : Fin n, ∫ ω, Complex.exp ((t j : ℂ) * (Y j ω : ℂ) * Complex.I) ∂P‖ ≤
        ∑ j : Fin n, ∑ h ∈ Finset.univ.filter (· < j), |t h * t j| * cov[Y h, Y j; P]
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, Y, hY, hY_meas, _, hY_bdd, t => by
    let Z : Fin n → Ω → ℝ := fun h ↦ Y h.castSucc
    let W : Ω → ℝ := Y (Fin.last n)
    let t' : Fin n → ℝ := fun h ↦ t h.castSucc
    let s : ℝ := t (Fin.last n)
    let F : Ω → ℂ := fun ω ↦ Complex.exp (∑ h : Fin n, (t' h : ℂ) * (Z h ω : ℂ) * Complex.I)
    let EW : Ω → ℂ := fun ω ↦ Complex.exp ((s : ℂ) * (W ω : ℂ) * Complex.I)
    let Pn : ℂ := ∏ h : Fin n, ∫ ω, Complex.exp ((t' h : ℂ) * (Z h ω : ℂ) * Complex.I) ∂P
    have h_lhs1 : (∫ ω, Complex.exp (∑ j : Fin (n + 1), (t j : ℂ) * (Y j ω : ℂ) * Complex.I) ∂P) =
        ∫ ω, F ω * EW ω ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [F, EW, Z, W, t', s]
      rw [Fin.sum_univ_castSucc, Complex.exp_add]
    have h_lhs2 : (∏ j : Fin (n + 1), ∫ ω, Complex.exp ((t j : ℂ) * (Y j ω : ℂ) * Complex.I) ∂P) =
        Pn * (∫ ω, EW ω ∂P) := Fin.prod_univ_castSucc _
    have hEW_le : ‖∫ ω, EW ω ∂P‖ ≤ 1 := by
      refine (MeasureTheory.norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
        (Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      dsimp [EW]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    have hZW_pos : IsPosAssociated (Sum.elim Z (fun _ : Unit ↦ W)) P := by
      have h_eq : Sum.elim Z (fun _ : Unit ↦ W) =
          fun u ↦ Y (Sum.elim Fin.castSucc (fun _ ↦ Fin.last n) u) := by
        ext (h | _) ω <;> rfl
      rw [h_eq]
      exact hY.reindex _
    have hstep1 : ‖(∫ ω, F ω * EW ω ∂P) - (∫ ω, F ω ∂P) * (∫ ω, EW ω ∂P)‖ ≤
        ∑ h : Fin n, |t' h * s| * cov[Z h, W; P] :=
      norm_integral_cexp_mul_sub_le_of_bdd hZW_pos (fun h ↦ hY_meas h.castSucc)
        (hY_meas (Fin.last n)) (fun h ω ↦ hY_bdd h.castSucc ω) (fun ω ↦ hY_bdd (Fin.last n) ω)
        t' s
    have hstep2 : ‖(∫ ω, F ω ∂P) * (∫ ω, EW ω ∂P) - Pn * (∫ ω, EW ω ∂P)‖ ≤
        ∑ j : Fin n, ∑ h ∈ Finset.univ.filter (· < j), |t' h * t' j| * cov[Z h, Z j; P] := by
      rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hEW_le).trans
        (norm_integral_cexp_sum_sub_prod_le_of_bdd (hY.reindex Fin.castSucc)
          (fun h ↦ hY_meas h.castSucc) (fun h ω ↦ hY_bdd h.castSucc ω) t')
    have h_rhs : ∑ j : Fin (n + 1),
          ∑ h ∈ Finset.univ.filter (· < j), |t h * t j| * cov[Y h, Y j; P] =
        (∑ j : Fin n, ∑ h ∈ Finset.univ.filter (· < j), |t' h * t' j| * cov[Z h, Z j; P]) +
          ∑ h : Fin n, |t' h * s| * cov[Z h, W; P] := by
      rw [Fin.sum_univ_castSucc, filter_lt_last_eq, Finset.sum_map]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [filter_lt_castSucc_eq, Finset.sum_map]
      rfl
    rw [h_lhs1, h_lhs2, h_rhs]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((∫ ω, F ω ∂P) * (∫ ω, EW ω ∂P)) _).trans
      (by linarith)

private lemma sum_filter_lt_eq_sum_filter_gt {n : ℕ} (a : Fin n → Fin n → ℝ) :
    (∑ j : Fin n, ∑ h ∈ Finset.univ.filter (· < j), a h j) =
      ∑ j : Fin n, ∑ h ∈ Finset.univ.filter (j < ·), a j h := by
  simp_rw [Finset.sum_filter]
  exact Finset.sum_comm

private lemma sum_filter_lt_eq_half_sum_erase {n : ℕ} {a : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, a i j = a j i) :
    (∑ j : Fin n, ∑ h ∈ Finset.univ.filter (j < ·), a j h) =
      (1 / 2 : ℝ) * ∑ j : Fin n, ∑ h ∈ Finset.univ.erase j, a j h := by
  have h_erase : ∀ j : Fin n,
      (∑ h ∈ Finset.univ.erase j, a j h) =
        (∑ h ∈ Finset.univ.filter (j < ·), a j h) +
          ∑ h ∈ Finset.univ.filter (· < j), a j h := fun j ↦ by
    have hdisj : Disjoint (Finset.univ.filter (j < ·)) (Finset.univ.filter (· < j)) :=
      Finset.disjoint_filter.mpr fun h _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : Finset.univ.erase j =
        Finset.univ.filter (j < ·) ∪ Finset.univ.filter (· < j) := by
      ext h
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
        Finset.mem_filter]
      exact ⟨fun hne ↦ (lt_or_gt_of_ne hne).symm,
        fun hor ↦ hor.elim (fun hlt ↦ hlt.ne') (fun hlt ↦ hlt.ne)⟩
    rw [hunion, Finset.sum_union hdisj]
  have h_tot : (∑ j : Fin n, ∑ h ∈ Finset.univ.erase j, a j h) =
      2 * ∑ j : Fin n, ∑ h ∈ Finset.univ.filter (j < ·), a j h := by
    simp_rw [h_erase, Finset.sum_add_distrib]
    have h_swap : (∑ j : Fin n, ∑ h ∈ Finset.univ.filter (· < j), a j h) =
        ∑ j : Fin n, ∑ h ∈ Finset.univ.filter (j < ·), a j h := by
      calc (∑ j : Fin n, ∑ h ∈ Finset.univ.filter (· < j), a j h)
        _ = ∑ j : Fin n, ∑ h ∈ Finset.univ.filter (· < j), a h j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h _ ↦ hsym j h
        _ = ∑ j : Fin n, ∑ h ∈ Finset.univ.filter (j < ·), a j h :=
          sum_filter_lt_eq_sum_filter_gt a
    linarith
  linarith

/-- **Newman's characteristic function inequality** (ordered-pair `Fin n` expectation form): for a
positively associated family `X : Fin n → Ω → ℝ` in `L^2(P)` on a probability space `(Ω, P)` and
any frequency tuple `t : Fin n → ℝ` ,
`‖E[exp(i ∑_j t_j X_j)] - ∏_j E[exp(i t_j X_j)]‖ ≤ ∑_{j < h} |t_j t_h| cov[X_j, X_h; P]` . -/
theorem IsPosAssociated.norm_integral_cexp_sum_sub_prod_le_fin
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : IsPosAssociated X P) (h2 : ∀ j, MemLp (X j) 2 P) (t : Fin n → ℝ) :
    ‖(∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P) -
        ∏ j : Fin n, ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P‖ ≤
      ∑ j : Fin n, ∑ h ∈ Finset.univ.filter (j < ·), |t j * t h| * cov[X j, X h; P] := by
  let Xm : Fin n → Ω → ℝ := fun j ↦ (h2 j).aemeasurable.mk (X j)
  have hXm_ae : ∀ j, X j =ᵐ[P] Xm j := fun j ↦ (h2 j).aemeasurable.ae_eq_mk
  have hXm_meas : ∀ j, Measurable (Xm j) := fun j ↦ (h2 j).aemeasurable.measurable_mk
  have hXm_pos : IsPosAssociated Xm P := hX.congr hXm_ae
  have hXm2 : ∀ j, MemLp (Xm j) 2 P := fun j ↦ (h2 j).ae_eq (hXm_ae j)
  have h_all_ae : ∀ᵐ ω ∂P, ∀ j : Fin n, X j ω = Xm j ω := ae_all_iff.mpr hXm_ae
  have h_sum_eq : (∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P) =
      ∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (Xm j ω : ℂ) * Complex.I) ∂P :=
    integral_congr_ae (h_all_ae.mono fun ω hω ↦ by dsimp only; simp_rw [hω])
  have h_prod_eq : (∏ j : Fin n, ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P) =
      ∏ j : Fin n, ∫ ω, Complex.exp ((t j : ℂ) * (Xm j ω : ℂ) * Complex.I) ∂P :=
    Finset.prod_congr rfl fun j _ ↦
      integral_congr_ae ((hXm_ae j).mono fun ω hω ↦ by dsimp only; rw [hω])
  have h_cov_eq : ∀ j h : Fin n, cov[X j, X h; P] = cov[Xm j, Xm h; P] := fun j h ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hXm_ae j, hXm_ae h] with ω hωj hωh
    rw [hωj, hωh, integral_congr_ae (hXm_ae j), integral_congr_ae (hXm_ae h)]
  rw [h_sum_eq, h_prod_eq]
  simp_rw [h_cov_eq]
  let Yk : ℕ → Fin n → Ω → ℝ := fun k j ω ↦ clampReal ((k : ℝ) + 1) (Xm j ω)
  have h_tendsto_sum : Tendsto
      (fun k : ℕ ↦ ∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (Yk k j ω : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (Xm j ω : ℂ) * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ?_) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · have hm : Measurable (fun ω ↦ Complex.exp
          (∑ j : Fin n, (t j : ℂ) * (Yk k j ω : ℂ) * Complex.I)) := by
        refine Complex.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
        have hj : Measurable (Yk k j) := (continuous_clampReal _).measurable.comp (hXm_meas j)
        fun_prop
      exact hm.aestronglyMeasurable
    · have hexp : (∑ j : Fin n, (t j : ℂ) * (Yk k j ω : ℂ) * Complex.I) =
          ((∑ j : Fin n, t j * Yk k j ω : ℝ) : ℂ) * Complex.I := by push_cast; rw [Finset.sum_mul]
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    · refine Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
      exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_clampReal_nat_add_one (Xm j ω))).const_mul (t j : ℂ)).mul_const Complex.I
  have h_tendsto_coord : ∀ j : Fin n, Tendsto
      (fun k : ℕ ↦ ∫ ω, Complex.exp ((t j : ℂ) * (Yk k j ω : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp ((t j : ℂ) * (Xm j ω : ℂ) * Complex.I) ∂P)) := fun j ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ?_) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · have hj : Measurable (Yk k j) := (continuous_clampReal _).measurable.comp (hXm_meas j)
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · exact Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_clampReal_nat_add_one (Xm j ω))).const_mul (t j : ℂ)).mul_const Complex.I)
  have h_tendsto_lhs : Tendsto
      (fun k : ℕ ↦
        ‖(∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (Yk k j ω : ℂ) * Complex.I) ∂P) -
          ∏ j : Fin n, ∫ ω, Complex.exp ((t j : ℂ) * (Yk k j ω : ℂ) * Complex.I) ∂P‖)
      atTop
      (𝓝 ‖(∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (Xm j ω : ℂ) * Complex.I) ∂P) -
          ∏ j : Fin n, ∫ ω, Complex.exp ((t j : ℂ) * (Xm j ω : ℂ) * Complex.I) ∂P‖) :=
    continuous_norm.continuousAt.tendsto.comp
      (h_tendsto_sum.sub (tendsto_finsetProd Finset.univ fun j _ ↦ h_tendsto_coord j))
  refine le_of_tendsto' h_tendsto_lhs fun k ↦ ?_
  have hMk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hYk_pos : IsPosAssociated (Yk k) P :=
    hXm_pos.comp_monotone_coord (fun _ ↦ clampReal ((k : ℝ) + 1))
      (fun _ ↦ monotone_clampReal _) (fun _ ↦ (continuous_clampReal _).measurable)
  have hYk_meas : ∀ j, Measurable (Yk k j) := fun j ↦
    (continuous_clampReal _).measurable.comp (hXm_meas j)
  have hYk_bdd : ∀ j ω, |Yk k j ω| ≤ (k : ℝ) + 1 := fun j ω ↦
    abs_clampReal_le_self hMk (Xm j ω)
  refine (norm_integral_cexp_sum_sub_prod_le_of_bdd hYk_pos hYk_meas hYk_bdd t).trans ?_
  rw [← sum_filter_lt_eq_sum_filter_gt (fun i j ↦ |t i * t j| * cov[Xm i, Xm j; P])]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (hXm_pos.covariance_clamp_le hMk h j (hXm2 h) (hXm2 j)) (abs_nonneg _)

/-- **Newman's characteristic function inequality** (symmetric finite-index expectation form with
sharp constant `1 / 2` on `j ≠ h` ): for a positively associated `L^2(P)` family `X : ι → Ω → ℝ`
over a finite index type `ι` on a probability space `(Ω, P)` and `t : ι → ℝ` ,
`‖E[exp(i ∑_j t_j X_j)] - ∏_j E[exp(i t_j X_j)]‖ ≤ (1 / 2) ∑_j ∑_{h ≠ j} |t_j t_h| cov[X_j, X_h]`
. -/
theorem IsPosAssociated.norm_integral_cexp_sum_sub_prod_le
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsPosAssociated X P) (h2 : ∀ i, MemLp (X i) 2 P) (t : ι → ℝ) :
    ‖(∫ ω, Complex.exp (∑ j : ι, (t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P) -
        ∏ j : ι, ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P‖ ≤
      (1 / 2 : ℝ) * ∑ j : ι, ∑ h ∈ Finset.univ.erase j, |t j * t h| * cov[X j, X h; P] := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfin := (hX.reindex e.symm).norm_integral_cexp_sum_sub_prod_le_fin
    (fun j ↦ h2 (e.symm j)) (fun j ↦ t (e.symm j))
  rw [sum_filter_lt_eq_half_sum_erase
    (fun i j ↦ by rw [mul_comm (t (e.symm i)) (t (e.symm j)), covariance_comm])] at hfin
  have h_sum_lhs : ∀ ω : Ω,
      (∑ j : Fin (Fintype.card ι), (t (e.symm j) : ℂ) * (X (e.symm j) ω : ℂ) * Complex.I) =
        ∑ j : ι, (t j : ℂ) * (X j ω : ℂ) * Complex.I := fun ω ↦
    e.symm.sum_comp fun j ↦ (t j : ℂ) * (X j ω : ℂ) * Complex.I
  have h_prod_lhs :
      (∏ j : Fin (Fintype.card ι),
          ∫ ω, Complex.exp ((t (e.symm j) : ℂ) * (X (e.symm j) ω : ℂ) * Complex.I) ∂P) =
        ∏ j : ι, ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P :=
    e.symm.prod_comp fun j ↦ ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P
  have h_rhs :
      (∑ j : Fin (Fintype.card ι),
          ∑ h ∈ Finset.univ.erase j,
            |t (e.symm j) * t (e.symm h)| * cov[X (e.symm j), X (e.symm h); P]) =
        ∑ j : ι, ∑ h ∈ Finset.univ.erase j, |t j * t h| * cov[X j, X h; P] := by
    have h_inner : ∀ j : Fin (Fintype.card ι),
        (∑ h ∈ Finset.univ.erase j,
            |t (e.symm j) * t (e.symm h)| * cov[X (e.symm j), X (e.symm h); P]) =
          ∑ h ∈ Finset.univ.erase (e.symm j),
            |t (e.symm j) * t h| * cov[X (e.symm j), X h; P] := fun j ↦
      Finset.sum_bij (fun h _ ↦ e.symm h)
        (fun h hh ↦ Finset.mem_erase.mpr
          ⟨e.symm.injective.ne (Finset.mem_erase.mp hh).1, Finset.mem_univ _⟩)
        (fun _ _ _ _ h12 ↦ e.symm.injective h12)
        (fun b hb ↦ ⟨e b, Finset.mem_erase.mpr
          ⟨fun h_eq ↦ (Finset.mem_erase.mp hb).1 (by rw [← h_eq, e.symm_apply_apply]),
            Finset.mem_univ _⟩, e.symm_apply_apply b⟩)
        (fun _ _ ↦ rfl)
    simp_rw [h_inner]
    exact e.symm.sum_comp fun j ↦ ∑ h ∈ Finset.univ.erase j, |t j * t h| * cov[X j, X h; P]
  simp_rw [h_sum_lhs] at hfin
  rwa [h_prod_lhs, h_rhs] at hfin

/-- **Newman's characteristic function inequality** (`Finset` expectation form over an arbitrary
index type `ι` ). -/
theorem IsPosAssociated.norm_integral_cexp_finsetSum_sub_prod_le
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : IsPosAssociated X P) {s : Finset ι} (h2 : ∀ i ∈ s, MemLp (X i) 2 P) (t : ι → ℝ) :
    ‖(∫ ω, Complex.exp (∑ j ∈ s, (t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P) -
        ∏ j ∈ s, ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P‖ ≤
      (1 / 2 : ℝ) * ∑ j ∈ s, ∑ h ∈ s.erase j, |t j * t h| * cov[X j, X h; P] := by
  have hsub := (hX.reindex (Subtype.val : ↥s → ι)).norm_integral_cexp_sum_sub_prod_le
    (fun u ↦ h2 u.val u.property) (fun u ↦ t u.val)
  have h_sum_lhs : ∀ ω : Ω,
      (∑ u : ↥s, (t u.val : ℂ) * (X u.val ω : ℂ) * Complex.I) =
        ∑ j ∈ s, (t j : ℂ) * (X j ω : ℂ) * Complex.I := fun ω ↦
    Finset.sum_coe_sort s fun j ↦ (t j : ℂ) * (X j ω : ℂ) * Complex.I
  have h_prod_lhs :
      (∏ u : ↥s, ∫ ω, Complex.exp ((t u.val : ℂ) * (X u.val ω : ℂ) * Complex.I) ∂P) =
        ∏ j ∈ s, ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P :=
    Finset.prod_coe_sort s fun j ↦ ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P
  have h_rhs :
      (∑ u : ↥s, ∑ v ∈ Finset.univ.erase u, |t u.val * t v.val| * cov[X u.val, X v.val; P]) =
        ∑ j ∈ s, ∑ h ∈ s.erase j, |t j * t h| * cov[X j, X h; P] := by
    have h_inner : ∀ u : ↥s,
        (∑ v ∈ Finset.univ.erase u, |t u.val * t v.val| * cov[X u.val, X v.val; P]) =
          ∑ h ∈ s.erase u.val, |t u.val * t h| * cov[X u.val, X h; P] := fun u ↦
      Finset.sum_bij (fun v _ ↦ v.val)
        (fun v hv ↦ Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr
            (Finset.mem_erase.mp hv).1, v.property⟩)
        (fun _ _ _ _ h12 ↦ Subtype.ext h12)
        (fun h hh ↦ ⟨⟨h, Finset.mem_of_mem_erase hh⟩,
          Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hh).1 (congrArg Subtype.val heq),
            Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    simp_rw [h_inner]
    exact Finset.sum_coe_sort s fun j ↦ ∑ h ∈ s.erase j, |t j * t h| * cov[X j, X h; P]
  simp_rw [h_sum_lhs] at hsub
  rwa [h_prod_lhs, h_rhs] at hsub

/-- **Newman's multivariate `charFun` inequality on `EuclideanSpace ℝ ι` **: for a positively
associated `L^2(P)` family `X : ι → Ω → ℝ` over a finite index type `ι` on a probability space
`(Ω, P)` and any frequency vector `t : EuclideanSpace ℝ ι` ,
`‖charFun (P.map (toLp 2 (X · ω))) t - ∏ j, charFun (P.map (X j)) (t.ofLp j)‖` is at most
`(1 / 2) ∑_j ∑_{h ≠ j} |t.ofLp j * t.ofLp h| * cov[X j, X h; P]` . -/
theorem IsPosAssociated.norm_charFun_map_toLp_sub_prod_charFun_le
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsPosAssociated X P) (h2 : ∀ i, MemLp (X i) 2 P)
    (t : EuclideanSpace ℝ ι) :
    ‖charFun (P.map fun ω ↦ WithLp.toLp 2 fun j : ι ↦ X j ω) t -
        ∏ j : ι, charFun (P.map (X j)) (t.ofLp j)‖ ≤
      (1 / 2 : ℝ) *
        ∑ j : ι, ∑ h ∈ Finset.univ.erase j, |t.ofLp j * t.ofLp h| * cov[X j, X h; P] := by
  have hΦ_aem : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun j : ι ↦ X j ω) P :=
    (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (h2 j).aemeasurable)
  have h_joint : charFun (P.map fun ω ↦ WithLp.toLp 2 fun j : ι ↦ X j ω) t =
      ∫ ω, Complex.exp (∑ j : ι, (t.ofLp j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply, integral_map hΦ_aem (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hinner : ⟪WithLp.toLp 2 fun j : ι ↦ X j ω, t⟫ = ∑ j : ι, t.ofLp j * X j ω := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    dsimp only
    rw [hinner]
    congr 1; push_cast; rw [Finset.sum_mul]
  have h_marg : ∀ j : ι, charFun (P.map (X j)) (t.ofLp j) =
      ∫ ω, Complex.exp ((t.ofLp j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P := fun j ↦ by
    rw [charFun_apply_real, integral_map (h2 j).aemeasurable (by fun_prop)]
  rw [h_joint, Finset.prod_congr rfl fun j _ ↦ h_marg j]
  exact hX.norm_integral_cexp_sum_sub_prod_le h2 t.ofLp

end NewmanCharacteristicFunction

/-! ### Sum characteristic function bound and Newman's uncorrelated-independence theorem -/

section SumAndIndependence

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Off-diagonal covariance decomposition of the variance of a `Finset` sum on a finite measure
space: `Var[∑_{j ∈ s} X_j; P] - ∑_{j ∈ s} Var[X_j; P] = ∑_{j ∈ s} ∑_{h ∈ s \ {j}} cov[X_j, X_h]` .
-/
theorem variance_fun_finsetSum_sub_sum_variance [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} {s : Finset ι} (h2 : ∀ i ∈ s, MemLp (X i) 2 P) :
    Var[fun ω ↦ ∑ j ∈ s, X j ω; P] - ∑ j ∈ s, Var[X j; P] =
      ∑ j ∈ s, ∑ h ∈ s.erase j, cov[X j, X h; P] := by
  rw [variance_fun_sum' h2]
  have h_split : ∀ j ∈ s,
      (∑ h ∈ s, cov[X j, X h; P]) = Var[X j; P] + ∑ h ∈ s.erase j, cov[X j, X h; P] :=
    fun j hj ↦ by
      rw [← Finset.add_sum_erase s (fun h ↦ cov[X j, X h; P]) hj,
        covariance_self (h2 j hj).aemeasurable]
  rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib, add_sub_cancel_left]

/-- Off-diagonal covariance decomposition of the variance of a finite-type sum on a finite measure
space: `Var[∑_j X_j; P] - ∑_j Var[X_j; P] = ∑_j ∑_{h ≠ j} cov[X_j, X_h; P]` . -/
theorem variance_fun_sum_sub_sum_variance [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ} (h2 : ∀ i, MemLp (X i) 2 P) :
    Var[fun ω ↦ ∑ j : ι, X j ω; P] - ∑ j : ι, Var[X j; P] =
      ∑ j : ι, ∑ h ∈ Finset.univ.erase j, cov[X j, X h; P] := by
  exact variance_fun_finsetSum_sub_sum_variance fun i _ ↦ h2 i

/-- **Newman's sum characteristic function inequality** (`Finset` form): for a positively
associated family `X : ι → Ω → ℝ` on a probability space `(Ω, P)` with `X i ∈ L^2(P)` (`i ∈ s`),
`‖charFun (P.map (∑_{j ∈ s} X_j)) t - ∏_{j ∈ s} charFun (P.map X_j) t‖` is bounded by
`(t ^ 2 / 2) * (Var[∑_{j ∈ s} X_j; P] - ∑_{j ∈ s} Var[X_j; P])` . -/
theorem IsPosAssociated.norm_charFun_map_finsetSum_sub_prod_charFun_le
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : IsPosAssociated X P) {s : Finset ι} (h2 : ∀ i ∈ s, MemLp (X i) 2 P) (t : ℝ) :
    ‖charFun (P.map fun ω ↦ ∑ j ∈ s, X j ω) t -
        ∏ j ∈ s, charFun (P.map (X j)) t‖ ≤
      t ^ 2 / 2 * (Var[fun ω ↦ ∑ j ∈ s, X j ω; P] - ∑ j ∈ s, Var[X j; P]) := by
  classical
  have hS_aem : AEMeasurable (fun ω ↦ ∑ j ∈ s, X j ω) P :=
    (memLp_finsetSum s h2).aemeasurable
  have h_sum : charFun (P.map fun ω ↦ ∑ j ∈ s, X j ω) t =
      ∫ ω, Complex.exp (∑ j ∈ s, (t : ℂ) * (X j ω : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hS_aem (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
  have h_marg : ∀ j ∈ s, charFun (P.map (X j)) t =
      ∫ ω, Complex.exp ((t : ℂ) * (X j ω : ℂ) * Complex.I) ∂P := fun j hj ↦ by
    rw [charFun_apply_real, integral_map (h2 j hj).aemeasurable (by fun_prop)]
  rw [h_sum, Finset.prod_congr rfl h_marg, variance_fun_finsetSum_sub_sum_variance h2]
  refine (hX.norm_integral_cexp_finsetSum_sub_prod_le h2 (fun _ ↦ t)).trans_eq ?_
  have ht2 : |t * t| = t ^ 2 := by rw [abs_mul, ← sq, sq_abs]
  simp_rw [ht2, ← Finset.mul_sum]
  ring

/-- **Newman's sum characteristic function inequality** (finite-index form): for a positively
associated `L^2(P)` family `X : ι → Ω → ℝ` over a finite index type `ι` on a probability space
`(Ω, P)` and `t : ℝ` ,
`‖charFun (P.map (∑_j X_j)) t - ∏_j charFun (P.map X_j) t‖` is bounded by
`(t ^ 2 / 2) * (Var[∑_j X_j; P] - ∑_j Var[X_j; P])` . -/
theorem IsPosAssociated.norm_charFun_map_sum_sub_prod_charFun_le
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsPosAssociated X P) (h2 : ∀ i, MemLp (X i) 2 P) (t : ℝ) :
    ‖charFun (P.map fun ω ↦ ∑ j : ι, X j ω) t -
        ∏ j : ι, charFun (P.map (X j)) t‖ ≤
      t ^ 2 / 2 * (Var[fun ω ↦ ∑ j : ι, X j ω; P] - ∑ j : ι, Var[X j; P]) := by
  exact hX.norm_charFun_map_finsetSum_sub_prod_charFun_le (s := Finset.univ) (fun i _ ↦ h2 i) t

/-- **Newman's uncorrelated-implies-independent theorem**: if `X : ι → Ω → ℝ` is positively
associated on a probability space `(Ω, P)` with `X i ∈ L^2(P)` for all `i` and
`cov[X i, X j; P] = 0` for all `i ≠ j` , then `X` is mutually independent (`iIndepFun X P`). -/
theorem IsPosAssociated.iIndepFun_of_covariance_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : IsPosAssociated X P) (h2 : ∀ i, MemLp (X i) 2 P)
    (hcov : ∀ i j, i ≠ j → cov[X i, X j; P] = 0) :
    iIndepFun X P := by
  classical
  refine iIndepFun_iff_finset.mpr fun s ↦ ?_
  refine (iIndepFun_iff_charFun_pi fun u : ↥s ↦ (h2 u.val).aemeasurable).mpr fun t ↦ ?_
  have hb := (hX.reindex (Subtype.val : ↥s → ι)).norm_charFun_map_toLp_sub_prod_charFun_le
    (fun u ↦ h2 u.val) t
  have h_zero : ∑ u : ↥s, ∑ v ∈ Finset.univ.erase u,
      |t.ofLp u * t.ofLp v| * cov[X u.val, X v.val; P] = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    have hne : u.val ≠ v.val := Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hv).1.symm
    rw [hcov u.val v.val hne, mul_zero]
  rw [h_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb
  exact hb

/-- **Variance-additivity characterization of mutual independence under positive association**:
for a positively associated `L^2(P)` family `X : ι → Ω → ℝ` over a finite index type `ι` on a
probability space `(Ω, P)` , `X` is mutually independent under `P` if and only if
`Var[∑_j X_j; P] = ∑_j Var[X_j; P]` . -/
theorem IsPosAssociated.iIndepFun_iff_variance_sum_eq
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : IsPosAssociated X P) (h2 : ∀ i, MemLp (X i) 2 P) :
    iIndepFun X P ↔ Var[fun ω ↦ ∑ j : ι, X j ω; P] = ∑ j : ι, Var[X j; P] := by
  classical
  refine ⟨fun hind ↦ ?_, fun hvar ↦ ?_⟩
  · rw [← sub_eq_zero, variance_fun_sum_sub_sum_variance h2]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun h hh ↦ ?_
    have hne : j ≠ h := (Finset.mem_erase.mp hh).1.symm
    exact (hind.indepFun hne).covariance_eq_zero (h2 j) (h2 h)
  · refine hX.iIndepFun_of_covariance_eq_zero h2 fun j h hne ↦ ?_
    have h_diff : ∑ i : ι, ∑ k ∈ Finset.univ.erase i, cov[X i, X k; P] = 0 := by
      rw [← variance_fun_sum_sub_sum_variance h2, hvar, sub_self]
    have h_outer := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ hX.covariance_nonneg i k (h2 i) (h2 k)).mp h_diff
    have h_inner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      hX.covariance_nonneg j k (h2 j) (h2 k)).mp (h_outer j (Finset.mem_univ j))
    exact h_inner h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ h⟩)

end SumAndIndependence

/-! ### Non-vacuity, asymptotic sharpness of `1 / 2`, and negative-correlation failure witnesses -/

section SharpnessWitnesses

/-- Exact characteristic function defect of the positively associated comonotonic Rademacher pair
`![id, id]` under `TauCeti.Probability.rademacherMeasure`: at every frequency `t : ℝ` ,
`‖charFun (ρ.map (X₀ + X₁)) t - charFun (ρ.map X₀) t * charFun (ρ.map X₁) t‖ = sin(t)^2` . -/
theorem norm_charFun_sum_replicate_pair_rademacherMeasure (t : ℝ) :
    ‖charFun (TauCeti.Probability.rademacherMeasure.map
          fun x : ℝ ↦ ∑ j : Fin 2, (![id, id] j) x) t -
        ∏ j : Fin 2, charFun (TauCeti.Probability.rademacherMeasure.map ((![id, id]) j)) t‖ =
      Real.sin t ^ 2 := by
  have h_sum_eq : (fun x : ℝ ↦ ∑ j : Fin 2, (![id, id] j) x) = fun x ↦ 2 * x := by
    ext x; simp [Fin.sum_univ_two, two_mul]
  rw [h_sum_eq, charFun_map_mul, TauCeti.Probability.charFun_rademacherMeasure,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Measure.map_id,
    TauCeti.Probability.charFun_rademacherMeasure]
  have htrig : Real.cos (2 * t) - Real.cos t * Real.cos t = -(Real.sin t ^ 2) := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq t]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, htrig, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (sq_nonneg _)]

/-- Exact variance excess of the comonotonic Rademacher pair `![id, id]` under
`TauCeti.Probability.rademacherMeasure`: `Var[X₀ + X₁; ρ] - (Var[X₀; ρ] + Var[X₁; ρ]) = 2` . -/
theorem variance_diff_replicate_pair_rademacherMeasure :
    Var[fun x : ℝ ↦ ∑ j : Fin 2, (![id, id] j) x; TauCeti.Probability.rademacherMeasure] -
        ∑ j : Fin 2, Var[(![id, id]) j; TauCeti.Probability.rademacherMeasure] = 2 := by
  have h_sum_eq : (fun x : ℝ ↦ ∑ j : Fin 2, (![id, id] j) x) = fun x ↦ 2 * x := by
    ext x; simp [Fin.sum_univ_two, two_mul]
  rw [h_sum_eq, variance_const_mul, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    TauCeti.Probability.variance_id_rademacherMeasure]
  change 2 ^ 2 * Var[id; TauCeti.Probability.rademacherMeasure] - (1 + 1) = 2
  rw [TauCeti.Probability.variance_id_rademacherMeasure]
  norm_num

/-- **Asymptotic sharpness of Newman's inequality as `t → 0` **: on the positively associated
comonotonic Rademacher pair `X = ![id, id]` under `TauCeti.Probability.rademacherMeasure`, the
ratio of `‖charFun (ρ.map (X₀ + X₁)) t - ∏ j, charFun (ρ.map X_j) t‖` to Newman's upper bound
`t ^ 2 / 2 * (Var[X₀ + X₁; ρ] - ∑_j Var[X_j; ρ])` converges to `1` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_norm_charFun_sum_div_newman_bound_rademacherMeasure :
    Tendsto
      (fun t : ℝ ↦
        ‖charFun (TauCeti.Probability.rademacherMeasure.map
              fun x : ℝ ↦ ∑ j : Fin 2, (![id, id] j) x) t -
            ∏ j : Fin 2,
              charFun (TauCeti.Probability.rademacherMeasure.map ((![id, id]) j)) t‖ /
          (t ^ 2 / 2 *
            (Var[fun x : ℝ ↦ ∑ j : Fin 2, (![id, id] j) x;
                TauCeti.Probability.rademacherMeasure] -
              ∑ j : Fin 2, Var[(![id, id]) j; TauCeti.Probability.rademacherMeasure])))
      (𝓝[≠] 0) (𝓝 1) := by
  have h_one : (1 : ℝ) = 1 ^ 2 := by norm_num
  rw [h_one]
  refine (Real.tendsto_sin_div_nhdsNE_zero.pow 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ 0)
  rw [norm_charFun_sum_replicate_pair_rademacherMeasure,
    variance_diff_replicate_pair_rademacherMeasure, div_pow]
  ring

/-- **Sharpness of the constant `1 / 2` in Newman's characteristic function inequality**: on
`TauCeti.Probability.rademacherMeasure`, the pair `X = ![id, id]` is positively associated and in
`L^2` , yet for every `c < 1 / 2` there exists `t : ℝ` (`t ≠ 0`) at which replacing `1 / 2` by `c`
in Newman's off-diagonal covariance bound strictly underestimates the characteristic function
defect. -/
theorem exists_gt_of_lt_half_newman_charFun_rademacherMeasure {c : ℝ} (hc : c < 1 / 2) :
    IsPosAssociated (![id, id] : Fin 2 → ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
    (∀ j : Fin 2, MemLp ((![id, id] : Fin 2 → ℝ → ℝ) j) 2
      TauCeti.Probability.rademacherMeasure) ∧
    ∃ t : ℝ, t ≠ 0 ∧
      c * ∑ j : Fin 2, ∑ h ∈ Finset.univ.erase j,
          |t * t| * cov[(![id, id] : Fin 2 → ℝ → ℝ) j, (![id, id] : Fin 2 → ℝ → ℝ) h;
            TauCeti.Probability.rademacherMeasure] <
        ‖charFun (TauCeti.Probability.rademacherMeasure.map
              fun x : ℝ ↦ ∑ j : Fin 2, (![id, id] j) x) t -
            ∏ j : Fin 2,
              charFun (TauCeti.Probability.rademacherMeasure.map ((![id, id]) j)) t‖ := by
  have h_pair_eq : (![id, id] : Fin 2 → ℝ → ℝ) = fun _ : Fin 2 ↦ (id : ℝ → ℝ) := by
    ext j x; fin_cases j <;> rfl
  have hid2 : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hmem : ∀ j : Fin 2, MemLp ((![id, id] : Fin 2 → ℝ → ℝ) j) 2
      TauCeti.Probability.rademacherMeasure := fun j ↦ by rw [h_pair_eq]; exact hid2
  refine ⟨by rw [h_pair_eq]; exact isPosAssociated_replicate (Fin 2) id, hmem, ?_⟩
  have h_lim : Tendsto (fun t : ℝ ↦ (Real.sin t / t) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    simpa using Real.tendsto_sin_div_nhdsNE_zero.pow 2
  have h_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ 2 * c < (Real.sin t / t) ^ 2 :=
    Filter.Eventually.and self_mem_nhdsWithin (h_lim.eventually (Ioi_mem_nhds (by linarith)))
  obtain ⟨t, ht0, htc⟩ := h_ev.exists
  refine ⟨t, ht0, ?_⟩
  rw [norm_charFun_sum_replicate_pair_rademacherMeasure]
  have h_cov_sum : (∑ j : Fin 2, ∑ h ∈ Finset.univ.erase j,
        |t * t| * cov[(![id, id] : Fin 2 → ℝ → ℝ) j, (![id, id] : Fin 2 → ℝ → ℝ) h;
          TauCeti.Probability.rademacherMeasure]) = 2 * t ^ 2 := by
    have ht2 : |t * t| = t ^ 2 := by rw [abs_mul, ← sq, sq_abs]
    simp_rw [ht2, ← Finset.mul_sum]
    rw [← variance_fun_sum_sub_sum_variance hmem, variance_diff_replicate_pair_rademacherMeasure]
    ring
  rw [h_cov_sum]
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
  rw [div_pow, lt_div_iff₀ ht_sq_pos] at htc
  linarith

/-- **Failure of Newman's variance-difference bound without positive association**: on
`TauCeti.Probability.rademacherMeasure`, the antithetic pair `Y = ![id, -id]` lies in `L^2` and
fails positive association, and at every nonzero frequency `t ≠ 0` the variance-difference bound
`t ^ 2 / 2 * (Var[Y₀ + Y₁; ρ] - (Var[Y₀; ρ] + Var[Y₁; ρ])) = -t ^ 2` is strictly smaller than the
characteristic function defect `sin(t)^2` . -/
theorem not_norm_charFun_sum_le_variance_diff_pair_neg_rademacherMeasure {t : ℝ} (ht : t ≠ 0) :
    ¬ IsPosAssociated (![id, -id] : Fin 2 → ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
    t ^ 2 / 2 *
        (Var[fun x : ℝ ↦ ∑ j : Fin 2, (![id, -id] j) x; TauCeti.Probability.rademacherMeasure] -
          ∑ j : Fin 2, Var[(![id, -id]) j; TauCeti.Probability.rademacherMeasure]) <
      ‖charFun (TauCeti.Probability.rademacherMeasure.map
            fun x : ℝ ↦ ∑ j : Fin 2, (![id, -id] j) x) t -
          ∏ j : Fin 2,
            charFun (TauCeti.Probability.rademacherMeasure.map ((![id, -id]) j)) t‖ := by
  have hid2 : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hvar1 : 0 < Var[(id : ℝ → ℝ); TauCeti.Probability.rademacherMeasure] := by
    rw [TauCeti.Probability.variance_id_rademacherMeasure]; norm_num
  refine ⟨not_isPosAssociated_pair_neg hid2 hvar1, ?_⟩
  have h_sum_zero : (fun x : ℝ ↦ ∑ j : Fin 2, (![id, -id] j) x) = (0 : ℝ → ℝ) := by
    ext x; simp [Fin.sum_univ_two]
  have h_var_diff :
      Var[fun x : ℝ ↦ ∑ j : Fin 2, (![id, -id] j) x; TauCeti.Probability.rademacherMeasure] -
        ∑ j : Fin 2, Var[(![id, -id]) j; TauCeti.Probability.rademacherMeasure] = -2 := by
    rw [h_sum_zero, variance_zero, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, variance_neg,
      TauCeti.Probability.variance_id_rademacherMeasure]
    norm_num
  rw [h_var_diff]
  have ht_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have h_lhs_neg : t ^ 2 / 2 * (-2) < 0 := by linarith
  exact h_lhs_neg.trans_le (norm_nonneg _)

end SharpnessWitnesses

end ProbabilityTheory
