module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Whole-Space Gagliardo--Nirenberg--Sobolev and Multiplicative Inequalities

This module extends Mathlib's compact-support Gagliardo--Nirenberg--Sobolev theory
(`Mathlib.Analysis.FunctionalSpaces.SobolevInequality`) and TauCeti's $L^1$ integrable extension
(`TauCeti.Analysis.FunctionalSpaces.SobolevInequality`) to the full subcritical range
$1 \le p < \dim_{\mathbb{R}} E$ on a finite-dimensional real normed space $E$ equipped with its
Borel $\sigma$-algebra and an additive Haar measure $\mu$.

By combining strict positivity of the subcritical Gagliardo--Nirenberg--Sobolev constants with
expanding smooth radial cutoffs
(`TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub`) and
Fatou's lemma along an almost-everywhere convergent subsequence, the compact-support hypothesis is
removed in favor of whole-space $L^p(\mu)$ membership (`MemLp u p μ`), whether the derivative
seminorm `eLpNorm (fderiv ℝ u) p μ` is finite or infinite. Homogeneous dilation scaling under
$x \mapsto u(r \cdot x)$ ($r > 0$) then characterizes the critical Sobolev exponent
$(p^*)^{-1} = p^{-1} - (\dim_{\mathbb{R}} E)^{-1}$ as the unique target exponent supporting a
scale-invariant compact-support inequality, and logarithmic convexity of $L^r(\mu)$ seminorms yields
the whole-space multiplicative Gagliardo--Nirenberg interpolation inequalities. Concrete planar
witnesses on `EuclideanSpace ℝ (Fin 2)` exhibit a smooth non-compactly-supported Gaussian satisfying
the strict whole-space inequality alongside the failure of the inequality on nonzero constant
functions when $u \in L^p(\mu)$ is omitted.

## Main declarations

* **Positivity of subcritical Gagliardo--Nirenberg--Sobolev constants**:
  * `MeasureTheory.eLpNormLESNormFDerivOfEqInnerConst_pos`: strict positivity
    `0 < eLpNormLESNormFDerivOfEqInnerConst μ p` for `1 ≤ p` and `(p : ℝ) < Module.finrank ℝ E`.
  * `MeasureTheory.sNormLESNormFDerivOfEqConst_pos`: strict positivity
    `0 < SNormLESNormFDerivOfEqConst F μ p` for any nontrivial finite-dimensional real normed
    codomain `F` when `1 ≤ p` and `(p : ℝ) < Module.finrank ℝ E`.
* **Whole-space Gagliardo--Nirenberg--Sobolev inequalities without compact support**:
  * `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp`: for any real inner product
    space `F'`, every `C¹` map `u : E → F'` in `L^p(μ)` satisfies
    `eLpNorm u p' μ ≤ eLpNormLESNormFDerivOfEqInnerConst μ p * eLpNorm (fderiv ℝ u) p μ` whenever
    `1 ≤ p`, `(p : ℝ) < Module.finrank ℝ E`, and
    `(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`.
  * `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp`: the corresponding whole-space
    inequality with `SNormLESNormFDerivOfEqConst F μ p` for any (possibly trivial)
    finite-dimensional real normed space `F`.
  * `MeasureTheory.memLp_of_contDiff_of_memLp_fderiv_inner` and
    `MeasureTheory.memLp_of_contDiff_of_memLp_fderiv`: resulting `MemLp u p' μ` membership when both
    `u` and `fderiv ℝ u` belong to `L^p(μ)`.
* **Homogeneous dilation scaling and critical Sobolev exponent characterization**:
  * `MeasureTheory.eLpNorm_comp_smul_haar` and `MeasureTheory.eLpNorm_fderiv_comp_smul_haar`:
    exact Haar dilation laws for `x ↦ u (r • x)` (`0 < r`) and its Fréchet derivative at finite
    nonzero exponents.
  * `MeasureTheory.exists_eLpNorm_le_mul_eLpNorm_fderiv_iff` and
    `MeasureTheory.exists_eLpNorm_le_mul_eLpNorm_fderiv_iff_of_nontrivial`: `iff` characterization
    showing that a uniform inequality `‖u‖_{L^q(μ)} ≤ C ‖Du‖_{L^p(μ)}` holds on compactly supported
    `C¹` maps if and only if `(q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`.
* **Whole-space multiplicative Gagliardo--Nirenberg inequalities**:
  * `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner_interp_of_memLp` and
    `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_interp_of_memLp`: whole-space multiplicative
    interpolation bounds `‖u‖_{L^r(μ)} ≤ C^θ ‖u‖_{L^q(μ)}^{1 - θ} ‖Du‖_{L^p(μ)}^θ` for Hilbert and
    finite-dimensional Banach codomains across `0 < q ≤ r ≤ p'` with
    `r⁻¹ = (1 - θ) q⁻¹ + θ (p')⁻¹`.
* **Planar Gaussian witness and constant-function sharpness**:
  * `MeasureTheory.gaussianPlanarWitness`, `MeasureTheory.contDiff_gaussianPlanarWitness`,
    `MeasureTheory.not_hasCompactSupport_gaussianPlanarWitness`,
    `MeasureTheory.memLp_gaussianPlanarWitness`, and
    `MeasureTheory.gaussianPlanarWitness_gns_bounds`: smooth non-compactly-supported Gaussian
    `x ↦ exp (-‖x‖ ^ 2)` on `EuclideanSpace ℝ (Fin 2)` satisfying the strict whole-space
    Gagliardo--Nirenberg--Sobolev chain at `p = 1`, `p* = 2`.
  * `MeasureTheory.const_one_planar_fderiv_zero_and_eLpNorm_top`: nonzero constant smooth map on
    `EuclideanSpace ℝ (Fin 2)` with vanishing derivative `L^p` seminorm and infinite `L^{p*}`
    seminorm for every `1 ≤ p < 2`, demonstrating necessity of `MemLp u p μ`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Module Set
open scoped ENNReal NNReal Topology

/-! ### Strict positivity of subcritical Gagliardo--Nirenberg--Sobolev constants -/

section ConstPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Given `1 ≤ p` and `(p : ℝ) < Module.finrank ℝ E`, constructs the critical Sobolev conjugate
`p' : ℝ≥0` satisfying `p' ≠ 0` and `(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`, together
with `0 < Module.finrank ℝ E`. -/
private lemma exists_sobolevConjugate_nnreal {n : ℕ} {p : ℝ≥0} (hp : 1 ≤ p) (hnp : (p : ℝ) < n) :
    0 < n ∧ ∃ p' : ℝ≥0, p' ≠ 0 ∧ (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  have h1p : (1 : ℝ) ≤ p := mod_cast hp
  have hn_real : (0 : ℝ) < n := by linarith
  have hn : 0 < n := Nat.cast_pos.mp hn_real
  have hpinv : 0 < (p : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_inv₀ hn_real (by positivity)]
    exact hnp
  let p' : ℝ≥0 := ((p : ℝ)⁻¹ - (n : ℝ)⁻¹).toNNReal⁻¹
  have hp'0 : p' ≠ 0 := by
    simp only [p', ne_eq, inv_eq_zero, Real.toNNReal_eq_zero, not_le]
    exact hpinv
  have hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    simp [p', Real.coe_toNNReal _ hpinv.le]
  exact ⟨hn, p', hp'0, hp'⟩

/-- In the subcritical Sobolev regime `1 ≤ p` and `(p : ℝ) < Module.finrank ℝ E`, the
Hilbert-codomain Gagliardo--Nirenberg--Sobolev constant
`MeasureTheory.eLpNormLESNormFDerivOfEqInnerConst μ p` is strictly positive. At `p = 1` this
recovers `TauCeti.eLpNormLESNormFDerivOneConst_pos` up to the unit-exponent normalization. -/
theorem eLpNormLESNormFDerivOfEqInnerConst_pos {p : ℝ≥0} (hp : 1 ≤ p)
    (hnp : (p : ℝ) < finrank ℝ E) :
    0 < eLpNormLESNormFDerivOfEqInnerConst μ p := by
  rcases hp.eq_or_lt with rfl | hp_gt
  · have hn2 : 2 ≤ finrank ℝ E := by
      have hn_lt : 1 < finrank ℝ E := by exact_mod_cast hnp
      omega
    have hconj : NNReal.HolderConjugate (finrank ℝ E) (NNReal.conjExponent (finrank ℝ E)) :=
      .conjExponent (by exact_mod_cast hn2)
    have hpos1 := TauCeti.eLpNormLESNormFDerivOneConst_pos μ hconj
    have hn_sub : (0 : ℝ) < (finrank ℝ E : ℝ) - 1 := by
      have hn_real : (2 : ℝ) ≤ finrank ℝ E := mod_cast hn2
      linarith
    have hfac : (0 : ℝ≥0) <
        ((1 : ℝ) * ((finrank ℝ E : ℝ) - 1) / ((finrank ℝ E : ℝ) - 1)).toNNReal := by
      rw [one_mul, div_self hn_sub.ne']
      simp
    exact mul_pos hpos1 hfac
  · obtain ⟨hn, p', hp'0, hp'⟩ := exists_sobolevConjugate_nnreal hp hnp
    let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hle := eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ
      (χ.contDiff (n := 1)) χ.hasCompactSupport (le_of_lt hp_gt) hn hp'
    rw [h0, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero,
      eLpNorm_eq_zero_iff (by exact_mod_cast hp'0)] at hle
    refine (Metric.measure_ball_pos μ (0 : E) two_pos).ne' ?_
    rw [← χ.support_eq]
    exact ae_iff.mp hle

/-- In the subcritical Sobolev regime `1 ≤ p` and `(p : ℝ) < Module.finrank ℝ E`, for every
nontrivial finite-dimensional real normed space `F`, Mathlib's Banach-codomain
Gagliardo--Nirenberg--Sobolev constant `MeasureTheory.SNormLESNormFDerivOfEqConst F μ p` is
strictly positive. -/
theorem sNormLESNormFDerivOfEqConst_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {p : ℝ≥0} (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E) :
    0 < SNormLESNormFDerivOfEqConst F μ p := by
  obtain ⟨hn, p', hp'0, hp'⟩ := exists_sobolevConjugate_nnreal hp hnp
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : E → F := fun x ↦ (χ : E → ℝ) x • v₀
  have hu : ContDiff ℝ 1 u := (χ.contDiff (n := 1)).smul contDiff_const
  have huc : HasCompactSupport u := χ.hasCompactSupport.smul_right
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hle := eLpNorm_le_eLpNorm_fderiv_of_eq μ hu huc hp hn hp'
  rw [h0, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (by exact_mod_cast hp'0)] at hle
  have hae : (χ : E → ℝ) =ᵐ[μ] 0 := by
    filter_upwards [hle] with x hx
    exact (smul_eq_zero.mp hx).resolve_right hv₀
  refine (Metric.measure_ball_pos μ (0 : E) two_pos).ne' ?_
  rw [← χ.support_eq]
  exact ae_iff.mp hae

end ConstPos

/-! ### Whole-space Gagliardo--Nirenberg--Sobolev inequality without compact support -/

section WholeSpaceGNS

/-- Transfers any compact-support first-order Sobolev estimate with a positive constant `C > 0` to
all `C¹` maps in `L^p(μ)` via
`TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub` and Fatou's lemma along
an almost-everywhere convergent subsequence. -/
private lemma eLpNorm_le_mul_eLpNorm_fderiv_of_forall_hasCompactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ≥0} (hCpos : 0 < C) {p p' : ℝ≥0} (hp : 1 ≤ p)
    (hcpt : ∀ g : E → F, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g p' μ ≤ C * eLpNorm (fderiv ℝ g) p μ)
    {u : E → F} (hu : ContDiff ℝ 1 u) (hmem : MemLp u p μ) :
    eLpNorm u p' μ ≤ C * eLpNorm (fderiv ℝ u) p μ := by
  rcases eq_or_ne (eLpNorm (fderiv ℝ u) p μ) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by exact_mod_cast hCpos.ne')]
    exact le_top
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hp).ne'
  have hdm : MemLp (fderiv ℝ u) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).mpr (lt_top_iff_ne_top.mpr htop)
  obtain ⟨g, hg, hval, hlim⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub (μ := μ)
      (p := (p : ℝ≥0∞)) ENNReal.coe_ne_top (m := 1) hu le_rfl hmem hdm
  set ε : ℕ → ℝ≥0∞ := fun m ↦ eLpNorm (fderiv ℝ (g m) - fderiv ℝ u) p μ
  have hderiv (m : ℕ) : eLpNorm (fderiv ℝ (g m)) p μ ≤ eLpNorm (fderiv ℝ u) p μ + ε m := by
    rw [add_comm]
    simpa using eLpNorm_add_le (μ := μ)
      (f := fderiv ℝ (g m) - fderiv ℝ u) (g := fderiv ℝ u) (by exact_mod_cast hp)
  have hbound : Tendsto (fun m ↦ (C : ℝ≥0∞) * (eLpNorm (fderiv ℝ u) p μ + ε m)) atTop
      (𝓝 ((C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) p μ)) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hlim)
      (Or.inr ENNReal.coe_ne_top)
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 hval).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (hg (ns k)).1.continuous.aestronglyMeasurable)
    u hu.continuous.aestronglyMeasurable hae).trans ?_
  refine (liminf_le_liminf (.of_forall fun k ↦ ?_)).trans_eq
    (hbound.comp hns.tendsto_atTop).liminf_eq
  exact (hcpt (g (ns k)) (hg (ns k)).1 (hg (ns k)).2).trans (mul_le_mul_right (hderiv (ns k)) _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Whole-space Gagliardo--Nirenberg--Sobolev inequality (Hilbert codomain).** Let `E` be a
finite-dimensional real normed space with additive Haar measure `μ`, let `1 ≤ p` with
`(p : ℝ) < Module.finrank ℝ E`, and let `p'` satisfy
`(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`. For any real inner product space `F'` and
every `C¹` map `u : E → F'` belonging to `L^p(μ)`, whether `eLpNorm (fderiv ℝ u) p μ` is finite or
`∞`,
`eLpNorm u p' μ ≤ eLpNormLESNormFDerivOfEqInnerConst μ p * eLpNorm (fderiv ℝ u) p μ`. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    {u : E → F'} (hu : ContDiff ℝ 1 u) {p p' : ℝ≥0} (hmem : MemLp u p μ)
    (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm u p' μ ≤ eLpNormLESNormFDerivOfEqInnerConst μ p * eLpNorm (fderiv ℝ u) p μ := by
  have h1p : (1 : ℝ) ≤ p := mod_cast hp
  have hn_real : (0 : ℝ) < finrank ℝ E := by linarith
  have hn : 0 < finrank ℝ E := Nat.cast_pos.mp hn_real
  exact eLpNorm_le_mul_eLpNorm_fderiv_of_forall_hasCompactSupport μ
    (eLpNormLESNormFDerivOfEqInnerConst_pos μ hp hnp) hp
    (fun _ hg hgc ↦ eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hg hgc hp hn hp') hu hmem

/-- **Whole-space Gagliardo--Nirenberg--Sobolev inequality (finite-dimensional Banach codomain).**
Let `E` be a finite-dimensional real normed space with additive Haar measure `μ`, let `1 ≤ p` with
`(p : ℝ) < Module.finrank ℝ E`, and let `p'` satisfy
`(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`. For any finite-dimensional real normed space
`F` (without assuming `Nontrivial F`) and every `C¹` map `u : E → F` belonging to `L^p(μ)`, whether
`eLpNorm (fderiv ℝ u) p μ` is finite or `∞`,
`eLpNorm u p' μ ≤ SNormLESNormFDerivOfEqConst F μ p * eLpNorm (fderiv ℝ u) p μ`. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : E → F} (hu : ContDiff ℝ 1 u) {p p' : ℝ≥0} (hmem : MemLp u p μ)
    (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm u p' μ ≤ SNormLESNormFDerivOfEqConst F μ p * eLpNorm (fderiv ℝ u) p μ := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · have hu0 : u = 0 := funext fun x ↦ Subsingleton.elim (u x) 0
    rw [hu0, eLpNorm_zero]
    exact zero_le
  · have h1p : (1 : ℝ) ≤ p := mod_cast hp
    have hn_real : (0 : ℝ) < finrank ℝ E := by linarith
    have hn : 0 < finrank ℝ E := Nat.cast_pos.mp hn_real
    exact eLpNorm_le_mul_eLpNorm_fderiv_of_forall_hasCompactSupport μ
      (sNormLESNormFDerivOfEqConst_pos μ hp hnp) hp
      (fun _ hg hgc ↦ eLpNorm_le_eLpNorm_fderiv_of_eq μ hg hgc hp hn hp') hu hmem

private lemma sobolevConjugate_ne_zero {n : ℕ} {p p' : ℝ≥0} (hp : 1 ≤ p) (hnp : (p : ℝ) < n)
    (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (n : ℝ)⁻¹) : (p' : ℝ≥0∞) ≠ 0 := by
  have h1p : (1 : ℝ) ≤ p := mod_cast hp
  have hn_real : (0 : ℝ) < n := by linarith
  have hpinv : 0 < (p : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_inv₀ hn_real (by positivity)]
    exact hnp
  refine ENNReal.coe_ne_zero.mpr fun h0 ↦ ?_
  rw [h0, NNReal.coe_zero, inv_zero] at hp'
  linarith

/-- If `u : E → F'` is `C¹` into a real inner product space `F'` with both `u` and `fderiv ℝ u` in
`L^p(μ)` for `1 ≤ p < Module.finrank ℝ E`, then `u` belongs to `L^{p'}(μ)` at the critical Sobolev
conjugate exponent `(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`. -/
theorem memLp_of_contDiff_of_memLp_fderiv_inner
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    {u : E → F'} (hu : ContDiff ℝ 1 u) {p p' : ℝ≥0} (hmem : MemLp u p μ)
    (hdmem : MemLp (fderiv ℝ u) p μ) (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    MemLp u p' μ :=
  (memLp_iff_eLpNorm_of_ne_zero (sobolevConjugate_ne_zero hp hnp hp')).mpr
    ((eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp μ hu hmem hp hnp hp').trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hdmem.eLpNorm_lt_top))

/-- If `u : E → F` is `C¹` into a finite-dimensional real normed space `F` with both `u` and
`fderiv ℝ u` in `L^p(μ)` for `1 ≤ p < Module.finrank ℝ E`, then `u` belongs to `L^{p'}(μ)` at the
critical Sobolev conjugate exponent `(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹`. -/
theorem memLp_of_contDiff_of_memLp_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : E → F} (hu : ContDiff ℝ 1 u) {p p' : ℝ≥0} (hmem : MemLp u p μ)
    (hdmem : MemLp (fderiv ℝ u) p μ) (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    MemLp u p' μ :=
  (memLp_iff_eLpNorm_of_ne_zero (sobolevConjugate_ne_zero hp hnp hp')).mpr
    ((eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp μ hu hmem hp hnp hp').trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hdmem.eLpNorm_lt_top))

end WholeSpaceGNS

/-! ### Homogeneous dilation scaling and characterization of the critical Sobolev exponent -/

section ScalingAndCriticalIff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Homogeneous Haar dilation scaling of the `L^q` seminorm.** For any map `u : E → F` into a
topological space with continuous extended norm, any positive dilation factor `0 < r`, and any
nonzero finite exponent `q : ℝ≥0`, rescaling `x ↦ u (r • x)` multiplies the `L^q(μ)` seminorm by
`r ^ (-finrank ℝ E / q)`. No measurability assumption on `u` is required because non-measurable maps
have infinite seminorm on both sides. -/
theorem eLpNorm_comp_smul_haar
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    (u : E → F) {r : ℝ} (hr : 0 < r) {q : ℝ≥0} (hq : q ≠ 0) :
    eLpNorm (fun x ↦ u (r • x)) q μ =
      ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ) / (q : ℝ))) * eLpNorm u q μ := by
  have hr_inv : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  have hq_real : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hq
  have hfun : (fun x ↦ u (r • x)) = fun x ↦ u ((r⁻¹)⁻¹ • x) := by simp
  rw [hfun, Measure.eLpNorm_comp_inv_smul μ u hr_inv q]
  congr 1
  have hexp : (finrank ℝ E : ℝ) / (q : ℝ) = -(-(finrank ℝ E : ℝ) / (q : ℝ)) := by
    field_simp [hq_real]
  rw [abs_inv, abs_of_pos hr, ENNReal.coe_toReal, hexp, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    neg_neg]

/-- **Homogeneous Haar dilation scaling of the derivative `L^p` seminorm.** For any map `u : E → F`
into a real normed space, any positive dilation factor `0 < r`, and any nonzero finite exponent
`p : ℝ≥0`, rescaling `x ↦ u (r • x)` multiplies `eLpNorm (fderiv ℝ ·) p μ` by
`r ^ (1 - finrank ℝ E / p)`. This holds unconditionally (using Mathlib's convention `fderiv = 0` at
points of non-differentiability). -/
theorem eLpNorm_fderiv_comp_smul_haar
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) {r : ℝ} (hr : 0 < r) {p : ℝ≥0} (hp : p ≠ 0) :
    eLpNorm (fderiv ℝ (fun x ↦ u (r • x))) p μ =
      ENNReal.ofReal (r ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ))) * eLpNorm (fderiv ℝ u) p μ := by
  have hr_inv : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  have hp_real : (p : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hp
  have hfun : (fun x ↦ u (r • x)) = fun x ↦ u ((r⁻¹)⁻¹ • x) := by simp
  rw [hfun, Measure.eLpNorm_fderiv_comp_inv_smul μ u hr_inv p]
  congr 1
  have hexp : (finrank ℝ E : ℝ) / (p : ℝ) - 1 = -(1 - (finrank ℝ E : ℝ) / (p : ℝ)) := by
    field_simp [hp_real]
    ring
  rw [abs_inv, abs_of_pos hr, ENNReal.coe_toReal, hexp, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    neg_neg]

/-- **Characterization of the critical Sobolev exponent by dilation scaling.** Let `E` be a
finite-dimensional real normed space of dimension `n = Module.finrank ℝ E` with additive Haar
measure `μ`, and assume `1 ≤ p`, `(p : ℝ) < n`, and `0 < q`. There exists a constant `C : ℝ≥0`
such that `eLpNorm u q μ ≤ C * eLpNorm (fderiv ℝ u) p μ` for all compactly supported `C¹` functions
`u : E → ℝ` if and only if `(q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (n : ℝ)⁻¹`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_fderiv_iff
    {p q : ℝ≥0} (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E) (hq : 0 < q) :
    (∃ C : ℝ≥0, ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u q μ ≤ C * eLpNorm (fderiv ℝ u) p μ) ↔
      (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
  have h1p : (1 : ℝ) ≤ p := mod_cast hp
  have hn_real : (0 : ℝ) < finrank ℝ E := by linarith
  have hn : 0 < finrank ℝ E := Nat.cast_pos.mp hn_real
  constructor
  · rintro ⟨C, hC⟩
    let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
    have hq0 : q ≠ 0 := hq.ne'
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hχq_ne_zero : eLpNorm (χ : E → ℝ) q μ ≠ 0 := by
      intro h0
      have hae : (χ : E → ℝ) =ᵐ[μ] 0 :=
        (eLpNorm_eq_zero_iff (by exact_mod_cast hq0)).mp h0
      refine (Metric.measure_ball_pos μ (0 : E) two_pos).ne' ?_
      rw [← χ.support_eq]
      exact ae_iff.mp hae
    have hχq_lt_top : eLpNorm (χ : E → ℝ) q μ < ∞ :=
      ((χ.contDiff (n := 1)).continuous.memLp_of_hasCompactSupport
        (μ := μ) (p := q) χ.hasCompactSupport).eLpNorm_lt_top
    have hDχ_lt_top : eLpNorm (fderiv ℝ (χ : E → ℝ)) p μ < ∞ :=
      (((χ.contDiff (n := 2)).continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport
        (μ := μ) (p := p) (χ.hasCompactSupport.fderiv (𝕜 := ℝ))).eLpNorm_lt_top
    set A : ℝ := (eLpNorm (χ : E → ℝ) q μ).toReal
    set B : ℝ := (C : ℝ) * (eLpNorm (fderiv ℝ (χ : E → ℝ)) p μ).toReal
    have hApos : 0 < A := ENNReal.toReal_pos hχq_ne_zero hχq_lt_top.ne
    set α : ℝ := 1 - (finrank ℝ E : ℝ) / (p : ℝ) + (finrank ℝ E : ℝ) / (q : ℝ)
    have hscale (r : ℝ) (hr : 0 < r) : A ≤ B * r ^ α := by
      have h1 := hC (fun x ↦ χ (r • x))
        ((χ.contDiff (n := 1)).comp (contDiff_const_smul r))
        (χ.hasCompactSupport.comp_smul hr.ne')
      rw [eLpNorm_comp_smul_haar μ (χ : E → ℝ) hr hq0,
        eLpNorm_fderiv_comp_smul_haar μ (χ : E → ℝ) hr hp0] at h1
      have hfin_rhs : (C : ℝ≥0∞) *
          (ENNReal.ofReal (r ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ))) *
            eLpNorm (fderiv ℝ (χ : E → ℝ)) p μ) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDχ_lt_top.ne)
      have hreal := ENNReal.toReal_mono hfin_rhs h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at hreal
      have hmul := mul_le_mul_of_nonneg_left hreal
        (Real.rpow_nonneg hr.le ((finrank ℝ E : ℝ) / (q : ℝ)))
      have hleft : r ^ ((finrank ℝ E : ℝ) / (q : ℝ)) *
          (r ^ (-(finrank ℝ E : ℝ) / (q : ℝ)) * A) = A := by
        rw [← mul_assoc, ← Real.rpow_add hr, neg_div, add_neg_cancel, Real.rpow_zero, one_mul]
      have hright : r ^ ((finrank ℝ E : ℝ) / (q : ℝ)) *
          ((C : ℝ) * (r ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) *
            (eLpNorm (fderiv ℝ (χ : E → ℝ)) p μ).toReal)) = B * r ^ α := by
        have hrpow : r ^ ((finrank ℝ E : ℝ) / (q : ℝ)) *
            r ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) = r ^ α := by
          rw [← Real.rpow_add hr]
          congr 1
          dsimp [α]
          ring
        calc r ^ ((finrank ℝ E : ℝ) / (q : ℝ)) *
              ((C : ℝ) * (r ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) *
                (eLpNorm (fderiv ℝ (χ : E → ℝ)) p μ).toReal))
            = B * (r ^ ((finrank ℝ E : ℝ) / (q : ℝ)) *
                r ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ))) := by
              dsimp [B]
              ring
          _ = B * r ^ α := by rw [hrpow]
      rwa [hleft, hright] at hmul
    have hα0 : α = 0 := by
      rcases lt_trichotomy α 0 with hneg | hzero | hpos
      · have hlim : Tendsto (fun r : ℝ ↦ B * r ^ α) atTop (𝓝 (B * 0)) :=
          ((tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).const_mul B).congr'
            (Eventually.of_forall fun r ↦ by simp)
        have hle0 : A ≤ B * 0 := ge_of_tendsto hlim
          ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ hscale r hr)
        linarith
      · exact hzero
      · have hlim : Tendsto (fun r : ℝ ↦ B * r ^ α) (𝓝[>] 0) (𝓝 (B * 0)) := by
          have ht : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝 0) (𝓝 0) := by
            simpa [Real.zero_rpow hpos.ne'] using
              (Real.continuousAt_rpow_const 0 α (Or.inr hpos.le)).tendsto
          exact (ht.mono_left nhdsWithin_le_nhds).const_mul B
        have hle0 : A ≤ B * 0 := ge_of_tendsto hlim
          (eventually_nhdsWithin_of_forall fun r hr ↦ hscale r hr)
        linarith
    have hn_ne : (finrank ℝ E : ℝ) ≠ 0 := hn_real.ne'
    have hdiv := congrArg (fun t : ℝ ↦ t / (finrank ℝ E : ℝ)) hα0
    dsimp [α] at hdiv
    rw [zero_div] at hdiv
    have hcalc : (1 - (finrank ℝ E : ℝ) / (p : ℝ) + (finrank ℝ E : ℝ) / (q : ℝ)) /
        (finrank ℝ E : ℝ) = (finrank ℝ E : ℝ)⁻¹ - (p : ℝ)⁻¹ + (q : ℝ)⁻¹ := by
      field_simp [hn_ne]
    rw [hcalc] at hdiv
    linarith
  · intro hqp
    exact ⟨eLpNormLESNormFDerivOfEqInnerConst μ p,
      fun u hu huc ↦ eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hu huc hp hn hqp⟩

/-- Vector-valued counterpart of `exists_eLpNorm_le_mul_eLpNorm_fderiv_iff`: for any nontrivial
finite-dimensional real normed codomain `F`, `1 ≤ p < Module.finrank ℝ E`, and `0 < q`, a uniform
compact-support inequality `eLpNorm u q μ ≤ C * eLpNorm (fderiv ℝ u) p μ` holds for all
`u : E → F` of class `C¹_c` if and only if `(q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_fderiv_iff_of_nontrivial
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {p q : ℝ≥0} (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E) (hq : 0 < q) :
    (∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u q μ ≤ C * eLpNorm (fderiv ℝ u) p μ) ↔
      (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
  have h1p : (1 : ℝ) ≤ p := mod_cast hp
  have hn_real : (0 : ℝ) < finrank ℝ E := by linarith
  have hn : 0 < finrank ℝ E := Nat.cast_pos.mp hn_real
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
    have hv₀_pos : 0 < ‖v₀‖₊ := nnNorm_pos.mpr hv₀
    refine (exists_eLpNorm_le_mul_eLpNorm_fderiv_iff μ hp hnp hq).mp ⟨C, fun u hu huc ↦ ?_⟩
    have hsmul := hC (fun x ↦ u x • v₀) (hu.smul contDiff_const) huc.smul_right
    have hnorm_u : eLpNorm (fun x ↦ u x • v₀) q μ = ‖v₀‖ₑ * eLpNorm u q μ := by
      calc eLpNorm (fun x ↦ u x • v₀) q μ
          = eLpNorm (fun x ↦ ‖v₀‖ • u x) q μ :=
            eLpNorm_congr_norm_ae ((hu.smul contDiff_const).continuous.aestronglyMeasurable)
              (hu.continuous.const_smul ‖v₀‖).aestronglyMeasurable
              (.of_forall fun x ↦ by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm])
        _ = ‖‖v₀‖‖ₑ * eLpNorm u q μ := eLpNorm_const_smul ‖v₀‖ u q μ
        _ = ‖v₀‖ₑ * eLpNorm u q μ := by rw [eNorm_norm]
    have hderiv_pt (x : E) :
        ‖fderiv ℝ (fun y ↦ u y • v₀) x‖ ≤ ‖v₀‖ * ‖fderiv ℝ u x‖ := by
      have hd := ((hu.differentiable one_ne_zero x).hasFDerivAt.smul_const v₀).fderiv
      rw [hd]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun y ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖fderiv ℝ u x y‖ * ‖v₀‖
          ≤ (‖fderiv ℝ u x‖ * ‖y‖) * ‖v₀‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ u x).le_opNorm y) (norm_nonneg _)
        _ = ‖v₀‖ * ‖fderiv ℝ u x‖ * ‖y‖ := by ring
    have hnorm_du :
        eLpNorm (fderiv ℝ (fun y ↦ u y • v₀)) p μ ≤ ‖v₀‖₊ * eLpNorm (fderiv ℝ u) p μ :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        (((hu.smul contDiff_const).continuous_fderiv one_ne_zero).aestronglyMeasurable)
        (Eventually.of_forall hderiv_pt) p
    have hcomb : ‖v₀‖ₑ * eLpNorm u q μ ≤ ‖v₀‖ₑ * (C * eLpNorm (fderiv ℝ u) p μ) := by
      calc ‖v₀‖ₑ * eLpNorm u q μ
          = eLpNorm (fun x ↦ u x • v₀) q μ := hnorm_u.symm
        _ ≤ C * eLpNorm (fderiv ℝ (fun y ↦ u y • v₀)) p μ := hsmul
        _ ≤ C * (‖v₀‖₊ * eLpNorm (fderiv ℝ u) p μ) := mul_le_mul_right hnorm_du _
        _ = ‖v₀‖ₑ * (C * eLpNorm (fderiv ℝ u) p μ) := by
            rw [eNorm_eq_nnNorm]
            ring
    have hv₀_ne0 : ‖v₀‖ₑ ≠ 0 := by
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_ne_zero.mpr hv₀_pos.ne'
    have hv₀_netop : ‖v₀‖ₑ ≠ ∞ := eNorm_ne_top
    exact (ENNReal.mul_le_mul_iff_right hv₀_ne0 hv₀_netop).mp (by simpa [mul_comm] using hcomb)
  · intro hqp
    exact ⟨SNormLESNormFDerivOfEqConst F μ p,
      fun u hu huc ↦ eLpNorm_le_eLpNorm_fderiv_of_eq μ hu huc hp hn hqp⟩

end ScalingAndCriticalIff

/-! ### Whole-space multiplicative Gagliardo--Nirenberg inequalities -/

section MultiplicativeGagliardoNirenberg

/-- Converts the real inverse-exponent convex combination
`(r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹` for positive `q, r, p' : ℝ≥0` and
`θ ∈ Set.Icc (0 : ℝ) 1` into the `ℝ≥0∞` identity consumed by
`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`. -/
private lemma inv_nnreal_interp_ennreal {q r p' : ℝ≥0} {θ : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hp' : 0 < p') (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hrel : (r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹) :
    (r : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - θ) * (q : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (p' : ℝ≥0∞)⁻¹ := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hθ0 : 0 ≤ θ := hθ.1
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hr0 : (0 : ℝ) < r := mod_cast hr
  have hp'0 : (0 : ℝ) < p' := mod_cast hp'
  calc (r : ℝ≥0∞)⁻¹
      = ENNReal.ofReal (r : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hr0, ENNReal.ofReal_coe_nnreal]
    _ = ENNReal.ofReal ((1 - θ) * (q : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹) := by rw [hrel]
    _ = ENNReal.ofReal ((1 - θ) * (q : ℝ)⁻¹) + ENNReal.ofReal (θ * (p' : ℝ)⁻¹) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _ = ENNReal.ofReal (1 - θ) * (q : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (p' : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_mul h1θ, ENNReal.ofReal_mul hθ0,
          ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_inv_of_pos hp'0,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- Abstract interpolation step combining Hölder logarithmic convexity of `L^r(μ)` seminorms with a
critical `L^{p'}(μ)` Sobolev bound. -/
private lemma eLpNorm_le_rpow_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow_aux
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ≥0}
    {p p' q r : ℝ≥0} {θ : ℝ}
    (hq : 0 < q) (hqr : q ≤ r) (hrp' : r ≤ p') (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hrel : (r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹)
    {u : E → F} (hgns : eLpNorm u p' μ ≤ C * eLpNorm (fderiv ℝ u) p μ) :
    eLpNorm u r μ ≤
      (C : ℝ≥0∞) ^ θ * eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) p μ ^ θ := by
  have hr : 0 < r := hq.trans_le hqr
  have hp' : 0 < p' := hr.trans_le hrp'
  have hinterp := inv_nnreal_interp_ennreal hq hr hp' hθ hrel
  calc eLpNorm u r μ
      ≤ eLpNorm u q μ ^ (1 - θ) * eLpNorm u p' μ ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hinterp
    _ ≤ eLpNorm u q μ ^ (1 - θ) * ((C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) p μ) ^ θ := by
        gcongr
        exact hθ.1
    _ = (C : ℝ≥0∞) ^ θ * eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) p μ ^ θ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1]
        ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Whole-space multiplicative Gagliardo--Nirenberg inequality (Hilbert codomain).** Assume
`1 ≤ p`, `(p : ℝ) < Module.finrank ℝ E`, and `(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`.
Let `0 < q`, `q ≤ r`, `r ≤ p'`, and `θ ∈ Set.Icc (0 : ℝ) 1` satisfy
`(r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹`. Then for every real inner product space `F'`
and every `C¹` map `u : E → F'` in `L^p(μ)`,
`eLpNorm u r μ ≤ (eLpNormLESNormFDerivOfEqInnerConst μ p : ℝ≥0∞) ^ θ * eLpNorm u q μ ^ (1 - θ) *
  eLpNorm (fderiv ℝ u) p μ ^ θ`. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_eq_inner_interp_of_memLp
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    {u : E → F'} (hu : ContDiff ℝ 1 u) {p p' q r : ℝ≥0} {θ : ℝ} (hmem : MemLp u p μ)
    (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹)
    (hq : 0 < q) (hqr : q ≤ r) (hrp' : r ≤ p') (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hrel : (r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹) :
    eLpNorm u r μ ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ p : ℝ≥0∞) ^ θ *
        eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) p μ ^ θ :=
  eLpNorm_le_rpow_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow_aux μ hq hqr hrp' hθ hrel
    (eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp μ hu hmem hp hnp hp')

/-- **Whole-space multiplicative Gagliardo--Nirenberg inequality (finite-dimensional Banach
codomain).** Assume `1 ≤ p`, `(p : ℝ) < Module.finrank ℝ E`, and
`(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹`. Let `0 < q`, `q ≤ r`, `r ≤ p'`, and
`θ ∈ Set.Icc (0 : ℝ) 1` satisfy `(r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹`. Then for every
finite-dimensional real normed space `F` and every `C¹` map `u : E → F` in `L^p(μ)`,
`eLpNorm u r μ ≤ (SNormLESNormFDerivOfEqConst F μ p : ℝ≥0∞) ^ θ * eLpNorm u q μ ^ (1 - θ) *
  eLpNorm (fderiv ℝ u) p μ ^ θ`. -/
theorem eLpNorm_le_eLpNorm_fderiv_of_eq_interp_of_memLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : E → F} (hu : ContDiff ℝ 1 u) {p p' q r : ℝ≥0} {θ : ℝ} (hmem : MemLp u p μ)
    (hp : 1 ≤ p) (hnp : (p : ℝ) < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹)
    (hq : 0 < q) (hqr : q ≤ r) (hrp' : r ≤ p') (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hrel : (r : ℝ)⁻¹ = (1 - θ) * (q : ℝ)⁻¹ + θ * (p' : ℝ)⁻¹) :
    eLpNorm u r μ ≤
      (SNormLESNormFDerivOfEqConst F μ p : ℝ≥0∞) ^ θ *
        eLpNorm u q μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) p μ ^ θ :=
  eLpNorm_le_rpow_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow_aux μ hq hqr hrp' hθ hrel
    (eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp μ hu hmem hp hnp hp')

end MultiplicativeGagliardoNirenberg

/-! ### Non-compact-support Gaussian witness and constant-function sharpness on `ℝ²` -/

section PlanarSharpness

/-- The planar Gaussian function `x ↦ Real.exp (-‖x‖ ^ 2)` on `EuclideanSpace ℝ (Fin 2)`, serving as
a concrete smooth, strictly positive, non-compactly-supported witness for the whole-space
Gagliardo--Nirenberg--Sobolev inequality. -/
@[expose] def gaussianPlanarWitness (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-‖x‖ ^ 2)

/-- Unfolded function definition of `gaussianPlanarWitness`. -/
theorem gaussianPlanarWitness_def :
    gaussianPlanarWitness = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2) :=
  rfl

/-- Pointwise evaluation of `gaussianPlanarWitness`. -/
@[simp, grind =]
theorem gaussianPlanarWitness_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianPlanarWitness x = Real.exp (-‖x‖ ^ 2) :=
  rfl

/-- Evaluation of `gaussianPlanarWitness` at the origin equals `1`. -/
@[grind =]
theorem gaussianPlanarWitness_zero :
    gaussianPlanarWitness 0 = 1 := by
  simp [gaussianPlanarWitness]

/-- Real-part Schwartz realization of `gaussianPlanarWitness` obtained from
`SchwartzMap.gaussian`. -/
private def gaussianPlanarSchwartz : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ :=
  (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM)
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := 1) (by simp))

private lemma coe_gaussianPlanarSchwartz :
    (gaussianPlanarSchwartz : EuclideanSpace ℝ (Fin 2) → ℝ) = gaussianPlanarWitness := by
  ext x
  change Complex.reCLM (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := 1) (by simp) x) =
    Real.exp (-‖x‖ ^ 2)
  rw [SchwartzMap.gaussian_apply]
  have harg : (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp]
  rfl

/-- The planar Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` is smooth (`C^∞`). -/
theorem contDiff_gaussianPlanarWitness :
    ContDiff ℝ (⊤ : ℕ∞) gaussianPlanarWitness := by
  rw [← coe_gaussianPlanarSchwartz]
  exact gaussianPlanarSchwartz.smooth ⊤

/-- The planar Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` does not have compact support, since it is
strictly positive everywhere on the noncompact plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_hasCompactSupport_gaussianPlanarWitness :
    ¬ HasCompactSupport gaussianPlanarWitness := by
  intro hcpt
  have hsupp : Function.support gaussianPlanarWitness = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (Real.exp_pos _).ne'
  have htsupp : tsupport gaussianPlanarWitness = Set.univ := by
    rw [tsupport, hsupp, closure_univ]
  have huniv : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := htsupp ▸ hcpt
  exact not_compactSpace_iff.mpr inferInstance ⟨huniv⟩

/-- The planar Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` belongs to `L^p(ℝ²)` for every nonzero
`p : ℝ≥0∞` (in particular for every finite `1 ≤ p < ∞`). -/
theorem memLp_gaussianPlanarWitness (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp gaussianPlanarWitness p volume := by
  rw [← coe_gaussianPlanarSchwartz]
  exact gaussianPlanarSchwartz.memLp p hp volume

/-- **Non-compact-support planar Gaussian witness for whole-space Gagliardo--Nirenberg--Sobolev.**
On `EuclideanSpace ℝ (Fin 2)` with Lebesgue measure `volume`, `u = fun x ↦ Real.exp (-‖x‖ ^ 2)`
satisfies `ContDiff ℝ (⊤ : ℕ∞) u`, `¬ HasCompactSupport u`, `MemLp u 1 volume`, `MemLp u p volume`
for all nonzero `p : ℝ≥0`, and the strict two-sided Sobolev bound at `p = 1`, `p* = 2`:
`0 < eLpNorm u 2 volume`,
`eLpNorm u 2 volume ≤ SNormLESNormFDerivOfEqConst ℝ volume 1 * eLpNorm (fderiv ℝ u) 1 volume`, and
`eLpNorm (fderiv ℝ u) 1 volume < ∞`. -/
theorem gaussianPlanarWitness_gns_bounds :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    ContDiff ℝ (⊤ : ℕ∞) u ∧
      ¬ HasCompactSupport u ∧
      MemLp u 1 volume ∧
      (∀ p : ℝ≥0, p ≠ 0 → MemLp u p volume) ∧
      0 < eLpNorm u 2 volume ∧
      eLpNorm u 2 volume ≤
        SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin 2))) 1 *
          eLpNorm (fderiv ℝ u) 1 volume ∧
      eLpNorm (fderiv ℝ u) 1 volume < ∞ := by
  refine ⟨contDiff_gaussianPlanarWitness, not_hasCompactSupport_gaussianPlanarWitness,
    memLp_gaussianPlanarWitness 1 one_ne_zero,
    fun p hp ↦ memLp_gaussianPlanarWitness p (ENNReal.coe_ne_zero.mpr hp), ?_, ?_, ?_⟩
  · refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hae : gaussianPlanarWitness =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num)).mp h0
    have heq : gaussianPlanarWitness = fun _ ↦ 0 :=
      (Continuous.ae_eq_iff_eq volume contDiff_gaussianPlanarWitness.continuous
        continuous_const).mp hae
    have h0val := congrFun heq 0
    simp at h0val
  · have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    have h12 : ((1 : ℝ≥0) : ℝ) < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [hdim]
      norm_num
    have hexp : ((2 : ℝ≥0) : ℝ)⁻¹ =
        ((1 : ℝ≥0) : ℝ)⁻¹ - (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ := by
      rw [hdim]
      norm_num
    exact eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp (F := ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (contDiff_gaussianPlanarWitness.of_le (by simp))
      (memLp_gaussianPlanarWitness 1 one_ne_zero) le_rfl h12 hexp
  · have hfg : fderiv ℝ gaussianPlanarWitness =
        ((SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℝ gaussianPlanarSchwartz :
          SchwartzMap (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :
          EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) := by
      ext x v
      rw [← coe_gaussianPlanarSchwartz, SchwartzMap.fderivCLM_apply]
    change eLpNorm (fderiv ℝ gaussianPlanarWitness) 1 volume < ∞
    rw [hfg]
    exact ((SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 2)) ℝ gaussianPlanarSchwartz).memLp
      1 one_ne_zero volume).eLpNorm_lt_top

/-- **Necessity of `L^p` decay at infinity (constant-function sharpness on `ℝ²`).** On
`EuclideanSpace ℝ (Fin 2)` with Lebesgue measure `volume`, for every `1 ≤ p` with `(p : ℝ) < 2` and
`(p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2⁻¹`, the smooth constant function `c = fun _ ↦ 1` satisfies
`ContDiff ℝ (⊤ : ℕ∞) c`, `eLpNorm (fderiv ℝ c) p volume = 0`, and `eLpNorm c p' volume = ∞`, so no
finite constant `C : ℝ≥0` can satisfy `eLpNorm c p' volume ≤ C * eLpNorm (fderiv ℝ c) p volume`. -/
theorem const_one_planar_fderiv_zero_and_eLpNorm_top
    {p p' : ℝ≥0} (hp : 1 ≤ p) (hnp : (p : ℝ) < 2)
    (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2⁻¹) :
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    ContDiff ℝ (⊤ : ℕ∞) c ∧
      eLpNorm (fderiv ℝ c) p volume = 0 ∧
      eLpNorm c p' volume = ∞ ∧
      ¬ ∃ C : ℝ≥0, eLpNorm c p' volume ≤ C * eLpNorm (fderiv ℝ c) p volume := by
  have h1p : (1 : ℝ) ≤ p := mod_cast hp
  have hpinv : 0 < (p : ℝ)⁻¹ - (2 : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_inv₀ two_pos (by positivity)]
    exact hnp
  have hp'0 : p' ≠ 0 := by
    intro h0
    rw [h0, NNReal.coe_zero, inv_zero] at hp'
    linarith
  have hp'0_enn : (p' : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hp'0
  have hvol_ne_zero : (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
    intro h0
    have hball := Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 one_pos
    simp [h0] at hball
  have hf0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) = 0 := by
    ext x v
    simp
  have hfd0 : eLpNorm (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))) p volume = 0 := by
    rw [hf0]
    exact eLpNorm_zero (ε := EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hc_top : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) p' volume = ∞ := by
    rw [eLpNorm_const (1 : ℝ) hp'0_enn hvol_ne_zero, measure_univ_of_isAddLeftInvariant]
    have hp'_pos_real : (0 : ℝ) < p' := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp'0)
    rw [ENNReal.coe_toReal, eNorm_one, one_mul,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hp'_pos_real)]
  refine ⟨contDiff_const, hfd0, hc_top, ?_⟩
  rintro ⟨C, hle⟩
  rw [hfd0, mul_zero, hc_top] at hle
  exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.mp hle)

end PlanarSharpness

end MeasureTheory

end
