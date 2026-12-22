module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import PaperLib.Analysis.Sobolev.SharpEuclidean.Inequality
import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# The Riesz Inverse of the Laplacian on `D^{1,2}_0(ℝⁿ)`

In Euclidean dimension `n ≥ 3`, the critical Sobolev embedding
`D^{1,2}_0(ℝⁿ) ↪ L^{2*}(ℝⁿ)` (`2* = 2n / (n - 2)`) dualizes against the Hölder-conjugate
Lebesgue space `L^q(ℝⁿ)` with `q = 2n / (n + 2) ∈ (1, 2)`. Applying Hilbert-space Riesz
representation on `D^{1,2}_0(ℝⁿ)` produces the bounded linear operator
`(-Δ)⁻¹ : L^q(ℝⁿ) →L[ℝ] D^{1,2}_0(ℝⁿ)` satisfying

`⟪(-Δ)⁻¹ f, v⟫_{D^{1,2}_0} = ∫ f(x) v(x) dx` for all `v ∈ D^{1,2}_0(ℝⁿ)`.

This module develops the Riesz inverse Laplacian, its sharp Sobolev operator norm bound, weak
Poisson characterization against smooth compactly supported test functions, orthogonal
precomposition on `D^{1,2}_0(ℝⁿ)` and equivariance of `(-Δ)⁻¹`, the weak maximum principle via
smooth negative-part testing, and strict almost-everywhere positivity of `(-Δ)⁻¹ f` for
nonnegative nonzero `f ∈ L^q(ℝⁿ)` via mollification and the superharmonic mean-value inequality.

## Main declarations

* `Sobolev.sobolevDualExp`, `Sobolev.sobolevDualExp_def`, `Sobolev.one_lt_sobolevDualExp`,
  `Sobolev.one_le_sobolevDualExp`, `Sobolev.sobolevDualExp_ne_top`,
  `Sobolev.holderConjugate_sobolevDualExp`, `Sobolev.sobolevDualExp_three`,
  `Sobolev.inv_sobolevConjugate_two_add_inv_finrank`, `Sobolev.norm_sobolevEmbeddingL_two_le`:
  the conjugate Sobolev exponent `q = 2n / (n + 2)` and `p = 2` Sobolev-embedding plumbing.
* `Sobolev.rieszInverseLaplacian`, `Sobolev.inner_rieszInverseLaplacian`,
  `Sobolev.inner_rieszInverseLaplacian_toLp`,
  `Sobolev.inner_rieszInverseLaplacian_ofTestFunctionₗ`,
  `Sobolev.norm_rieszInverseLaplacian_le`,
  `Sobolev.eq_rieszInverseLaplacian_iff_forall_testFunction`:
  the Riesz inverse `(-Δ)⁻¹`, its sharp norm bound `‖(-Δ)⁻¹ f‖ ≤ S_{n,2} ‖f‖`, and weak Poisson
  characterization.
* `Sobolev.d1p0CompLinearIsometryEquiv`, `Sobolev.d1p0CompLinearIsometryEquiv_refl`,
  `Sobolev.d1p0CompLinearIsometryEquiv_trans`, `Sobolev.d1p0CompLinearIsometryEquiv_symm`,
  `Sobolev.coe_d1p0CompLinearIsometryEquiv_ae`,
  `Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae`,
  `Sobolev.d1p0CompLinearIsometryEquiv_rieszInverseLaplacian`:
  orthogonal precomposition on `D^{1,2}_0(ℝⁿ)` and orthogonal equivariance of `(-Δ)⁻¹`.
* `Sobolev.ae_nonneg_of_eq_rieszInverseLaplacian_of_mul_negPart_nonneg`,
  `Sobolev.ae_nonneg_rieszInverseLaplacian_of_ae_nonneg`:
  weak maximum principle and positivity preservation on `D^{1,2}_0(ℝⁿ)`.
* `Sobolev.ae_pos_rieszInverseLaplacian_of_ae_nonneg_ne_zero`:
  strict almost-everywhere positivity of `(-Δ)⁻¹ f` for nonnegative nonzero `f ∈ L^q(ℝⁿ)`.

## Source correspondence

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer (2011), Sections 4.4 and 9.3; L. C. Evans, *Partial Differential Equations*, 2nd ed.,
  AMS (2010), Sections 2.2 and 5.6; E. H. Lieb and M. Loss, *Analysis*, 2nd ed., AMS (2001),
  Chapter 8; M. Struwe, *Variational Methods*, 4th ed., Springer (2008), Chapter I.

## References

* Antonio J. Fernández, María Medina, Angela Pistoia, *Blowing-up solutions to competitive
  critical systems in dimension 3*, arXiv:2411.07951 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric
  Module Set TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace Sobolev

/-! ### 0. Restriction-to-`⊤` Measure Helpers -/

section RestrictTop

private lemma volume_restrict_top (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) = volume :=
  Measure.restrict_univ

private lemma ae_volume_of_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {P : E → Prop}
    (h : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), P x) : ∀ᵐ x ∂μ, P x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma ae_eq_volume_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → F}
    (h : f =ᵐ[μ.restrict (⊤ : Opens E)] g) : f =ᵐ[μ] g :=
  ae_volume_of_restrict_top h

private lemma ae_eq_restrict_top_of_volume {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → F}
    (h : f =ᵐ[μ] g) : f =ᵐ[μ.restrict (⊤ : Opens E)] g := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma setIntegral_top_eq {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} (f : E → F) :
    ∫ x in (⊤ : Opens E), f x ∂μ = ∫ x, f x ∂μ := by
  rw [Opens.coe_top, setIntegral_univ]

private lemma memLp_volume_of_restrict_top {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [NormedAddCommGroup F] {μ : Measure E} {p : ℝ≥0∞} {f : E → F}
    (h : MemLp f p (μ.restrict (⊤ : Opens E))) : MemLp f p μ := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

end RestrictTop

/-! ### 1. Conjugate Sobolev Exponent and `p = 2` Sobolev Embedding Plumbing -/

section Exponents

/-- The Lebesgue exponent `q = 2n / (n + 2)` dual to the critical Sobolev exponent
`2* = 2n / (n - 2)` in dimension `n`. -/
def sobolevDualExp (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 2))

/-- Unfolding lemma for `Sobolev.sobolevDualExp`. -/
theorem sobolevDualExp_def (n : ℕ) :
    sobolevDualExp n = ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 2)) := by
  rfl

/-- The conjugate Sobolev exponent `sobolevDualExp n` is finite for every `n`. -/
@[simp]
theorem sobolevDualExp_ne_top (n : ℕ) : sobolevDualExp n ≠ ⊤ := by
  rw [sobolevDualExp_def]
  exact ENNReal.ofReal_ne_top

/-- In dimension `n ≥ 3`, `1 < sobolevDualExp n`. -/
theorem one_lt_sobolevDualExp {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ≥0∞) < sobolevDualExp n := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : (1 : ℝ) < 2 * (n : ℝ) / ((n : ℝ) + 2) := by
    rw [one_lt_div (by linarith)]
    linarith
  rw [sobolevDualExp_def, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hlt)).mpr hlt

/-- In dimension `n ≥ 3`, `1 ≤ sobolevDualExp n`. -/
theorem one_le_sobolevDualExp {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ≥0∞) ≤ sobolevDualExp n :=
  (one_lt_sobolevDualExp hn).le

/-- In dimension `n ≥ 3`, `sobolevDualExp n = 2n / (n + 2)` and `2* = 2n / (n - 2)` are Hölder
conjugate exponents. -/
theorem holderConjugate_sobolevDualExp {n : ℕ} (hn : 3 ≤ n) :
    (sobolevDualExp n).HolderConjugate (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hq_pos : 0 < 2 * (n : ℝ) / ((n : ℝ) + 2) := by positivity
  have hpstar_pos : 0 < TauCeti.sobolevConjugate n 2 :=
    TauCeti.sobolevConjugate_pos two_pos (by linarith)
  rw [sobolevDualExp_def, ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq_pos,
    ← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_add (inv_nonneg.mpr hq_pos.le)
      (inv_nonneg.mpr hpstar_pos.le), TauCeti.sobolevConjugate_def]
  have hsum : (2 * (n : ℝ) / ((n : ℝ) + 2))⁻¹ + ((n : ℝ) * 2 / ((n : ℝ) - 2))⁻¹ = 1 := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hsub : (n : ℝ) - 2 ≠ 0 := by linarith
    have hadd : (n : ℝ) + 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- In dimension `n = 3`, the conjugate Sobolev exponent is `6 / 5`. -/
@[simp]
theorem sobolevDualExp_three : sobolevDualExp 3 = ENNReal.ofReal (6 / 5) := by
  rw [sobolevDualExp_def]
  norm_num

/-- The `ℝ≥0∞` critical Sobolev exponent identity for `p = 2` on `EuclideanSpace ℝ (Fin n)`
when `n ≥ 3`. -/
theorem inv_sobolevConjugate_two_add_inv_finrank {n : ℕ} (hn : 3 ≤ n) :
    (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))⁻¹ +
        (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ =
      (2 : ℝ≥0∞)⁻¹ := by
  have hnR : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
  have hn0 : (0 : ℝ) < n := two_pos.trans hnR
  have hpstar_pos : 0 < TauCeti.sobolevConjugate n 2 :=
    TauCeti.sobolevConjugate_pos two_pos hnR
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_inv_of_pos hn0,
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpstar_pos.le) (inv_nonneg.mpr hn0.le)]
  congr 1
  simpa only [one_div] using TauCeti.one_div_sobolevConjugate_add_one_div two_pos hnR

private theorem one_le_ofReal_sobolevConjugate_two {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (TauCeti.one_lt_sobolevConjugate (by norm_num) (by exact_mod_cast (by omega : 2 < n))).le

private lemma norm_sobolevEmbeddingL_two_le_aux {n : ℕ} (hn : 3 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ENNReal.ofReal (2 : ℝ) = p)
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ p)
    (hexp : (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))⁻¹ +
      (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = p⁻¹) :
    ‖TauCeti.D1p0.sobolevEmbeddingL hexp u‖ ≤ TauCeti.sharpSobolevConst n 2 * ‖u‖ := by
  subst hp
  exact TauCeti.sharp_sobolev_d1p0 (by norm_num) (by exact_mod_cast (by omega : 2 < n)) u

/-- Sharp Euclidean Sobolev inequality on `D^{1,2}_0(ℝⁿ)` (`n ≥ 3`):
`‖u‖_{L^{2*}} ≤ S_{n,2} ‖u‖_{D^{1,2}_0}`. -/
theorem norm_sobolevEmbeddingL_two_le {n : ℕ} (hn : 3 ≤ n)
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ‖TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) u‖ ≤
      TauCeti.sharpSobolevConst n 2 * ‖u‖ :=
  norm_sobolevEmbeddingL_two_le_aux hn (ENNReal.ofReal_ofNat (n := 2)) u
    (inv_sobolevConjugate_two_add_inv_finrank hn)

end Exponents

/-! ### 2. The Riesz Inverse Laplacian `(-Δ)⁻¹` on `D^{1,2}_0(ℝⁿ)` -/

section RieszInverse

private def sobolevEmbeddingVolL (n : ℕ) (hn : 3 ≤ n) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
      ⟨one_le_ofReal_sobolevConjugate_two hn⟩
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 →L[ℝ]
      Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top n)).toContinuousLinearEquiv.toContinuousLinearMap
    |>.comp (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn))

private theorem coeFn_sobolevEmbeddingVolL {n : ℕ} (hn : 3 ≤ n)
    (v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    (sobolevEmbeddingVolL n hn v : EuclideanSpace ℝ (Fin n) → ℝ) x =
      (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) v :
        EuclideanSpace ℝ (Fin n) → ℝ) x := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  exact TauCeti.coeFn_castLpₗᵢ (volume_restrict_top n)
    (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) v) x

private theorem norm_sobolevEmbeddingVolL {n : ℕ} (hn : 3 ≤ n)
    (v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ‖sobolevEmbeddingVolL n hn v‖ =
      ‖TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) v‖ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  exact (TauCeti.castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top n)).norm_map
    (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) v)

/-- **The Riesz inverse Laplacian `(-Δ)⁻¹ : L^{2n/(n+2)}(ℝⁿ) →L[ℝ] D^{1,2}_0(ℝⁿ)`** for `n ≥ 3`:
for each `f ∈ L^{2n/(n+2)}(ℝⁿ)`, `rieszInverseLaplacian n hn f` is the unique element of the
Hilbert space `D^{1,2}_0(ℝⁿ)` satisfying
`⟪rieszInverseLaplacian n hn f, v⟫_ℝ = ∫ x, f x * v x` for all `v ∈ D^{1,2}_0(ℝⁿ)`. -/
def rieszInverseLaplacian (n : ℕ) (hn : 3 ≤ n) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ sobolevDualExp n) := ⟨one_le_sobolevDualExp hn⟩
    Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 :=
  let _ : Fact ((1 : ℝ≥0∞) ≤ sobolevDualExp n) := ⟨one_le_sobolevDualExp hn⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  let _ : (sobolevDualExp n).HolderConjugate (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    holderConjugate_sobolevDualExp hn
  let E := EuclideanSpace ℝ (Fin n)
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure E)
    (sobolevDualExp n) (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))
  let pre := (ContinuousLinearMap.compL ℝ (TauCeti.D1p0 (volume : Measure E) ⊤ 2)
    (Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) (volume : Measure E)) ℝ).flip
      (sobolevEmbeddingVolL n hn)
  (InnerProductSpace.toDual ℝ (TauCeti.D1p0 (volume : Measure E) ⊤ 2)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.comp (pre.comp P)

/-- Defining inner-product identity for the Riesz inverse Laplacian:
`⟪(-Δ)⁻¹ f, v⟫_ℝ = ∫ x, f x * v x` for all `f ∈ L^{2n/(n+2)}(ℝⁿ)` and `v ∈ D^{1,2}_0(ℝⁿ)`. -/
theorem inner_rieszInverseLaplacian {n : ℕ} (hn : 3 ≤ n)
    (f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ⟪rieszInverseLaplacian n hn f, v⟫_ℝ =
      ∫ x, (f : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) v :
          EuclideanSpace ℝ (Fin n) → ℝ) x := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ sobolevDualExp n) := ⟨one_le_sobolevDualExp hn⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  let _ : (sobolevDualExp n).HolderConjugate (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    holderConjugate_sobolevDualExp hn
  rw [rieszInverseLaplacian]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [coeFn_sobolevEmbeddingVolL])

/-- Defining inner-product identity for `(-Δ)⁻¹` applied to a `MemLp` function via `MemLp.toLp`. -/
theorem inner_rieszInverseLaplacian_toLp {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f (sobolevDualExp n) volume)
    (v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ⟪rieszInverseLaplacian n hn (hf.toLp f), v⟫_ℝ =
      ∫ x, f x *
        (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) v :
          EuclideanSpace ℝ (Fin n) → ℝ) x := by
  rw [inner_rieszInverseLaplacian]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Testing `(-Δ)⁻¹ f` against a smooth compactly supported test function `φ ∈ C_c^∞(ℝⁿ)` gives
`⟪(-Δ)⁻¹ f, φ⟫_ℝ = ∫ x, f x * φ x`. -/
theorem inner_rieszInverseLaplacian_ofTestFunctionₗ {n : ℕ} (hn : 3 ≤ n)
    (f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ⟪rieszInverseLaplacian n hn f, TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ⟫_ℝ =
      ∫ x, (f : EuclideanSpace ℝ (Fin n) → ℝ) x * φ x := by
  rw [inner_rieszInverseLaplacian,
    TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_volume_of_restrict_top (TauCeti.testFunctionLp_apply_ae (mu := volume)
    (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) φ)] with x hx
  rw [hx]

/-- **Sharp operator-norm bound for `(-Δ)⁻¹`**: for every `f ∈ L^{2n/(n+2)}(ℝⁿ)` (`n ≥ 3`),
`‖(-Δ)⁻¹ f‖_{D^{1,2}_0} ≤ S_{n,2} ‖f‖_{L^{2n/(n+2)}}`, where `S_{n,2}` is the sharp Euclidean
Sobolev constant. -/
theorem norm_rieszInverseLaplacian_le {n : ℕ} (hn : 3 ≤ n)
    (f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖rieszInverseLaplacian n hn f‖ ≤ TauCeti.sharpSobolevConst n 2 * ‖f‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : Fact ((1 : ℝ≥0∞) ≤ sobolevDualExp n) := ⟨one_le_sobolevDualExp hn⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  let _ : (sobolevDualExp n).HolderConjugate (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    holderConjugate_sobolevDualExp hn
  set u := rieszInverseLaplacian n hn f
  rcases eq_or_ne u 0 with hu0 | hu0
  · rw [hu0, norm_zero]
    exact mul_nonneg (TauCeti.sharpSobolevConst_pos (by norm_num)
      (by exact_mod_cast (by omega : 2 < n))).le (norm_nonneg f)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set h1 := ((ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure E) (sobolevDualExp n)
    (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) 1) f (sobolevEmbeddingVolL n hn u)
  have hsq : ‖u‖ ^ 2 = ∫ x, (h1 : E → ℝ) x := by
    rw [← real_inner_self_eq_norm_sq, inner_rieszInverseLaplacian]
    refine integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) f
      (sobolevEmbeddingVolL n hn u)] with x hx
    simpa only [h1, ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.mul_apply',
      coeFn_sobolevEmbeddingVolL] using hx.symm
  have hle : ‖u‖ ^ 2 ≤ TauCeti.sharpSobolevConst n 2 * ‖f‖ * ‖u‖ := by
    calc ‖u‖ ^ 2 ≤ ‖∫ x, (h1 : E → ℝ) x‖ := by rw [← hsq]; exact le_abs_self _
      _ ≤ ∫ x, ‖(h1 : E → ℝ) x‖ := norm_integral_le_integral_norm _
      _ = ‖h1‖ := (L1.norm_eq_integral_norm h1).symm
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖f‖ * ‖sobolevEmbeddingVolL n hn u‖ :=
          ContinuousLinearMap.norm_holder_apply_apply_le _ f _
      _ ≤ 1 * ‖f‖ * ‖sobolevEmbeddingVolL n hn u‖ := by
          gcongr; exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
      _ = ‖f‖ * ‖TauCeti.D1p0.sobolevEmbeddingL
            (inv_sobolevConjugate_two_add_inv_finrank hn) u‖ := by
          rw [one_mul, norm_sobolevEmbeddingVolL]
      _ ≤ ‖f‖ * (TauCeti.sharpSobolevConst n 2 * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_sobolevEmbeddingL_two_le hn u) (norm_nonneg f)
      _ = TauCeti.sharpSobolevConst n 2 * ‖f‖ * ‖u‖ := by ring
  nlinarith only [hu_pos, hle]

/-- **Weak Poisson characterization of `(-Δ)⁻¹ f`**: an element `u ∈ D^{1,2}_0(ℝⁿ)` equals
`rieszInverseLaplacian n hn f` if and only if `⟪u, φ⟫_ℝ = ∫ f φ` for all `φ ∈ C_c^∞(ℝⁿ)`. -/
theorem eq_rieszInverseLaplacian_iff_forall_testFunction {n : ℕ} (hn : 3 ≤ n)
    {f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2} :
    u = rieszInverseLaplacian n hn f ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
        ⟪u, TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ⟫_ℝ =
          ∫ x, (f : EuclideanSpace ℝ (Fin n) → ℝ) x * φ x := by
  constructor
  · rintro rfl φ; exact inner_rieszInverseLaplacian_ofTestFunctionₗ hn f φ
  · intro h
    set w := u - rieszInverseLaplacian n hn f
    have hw_zero : ∀ v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
        ⟪w, v⟫_ℝ = 0 := fun v ↦
      (TauCeti.D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := ⊤)
        (p := 2)).induction_on v
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun φ ↦ by
          rw [inner_sub_left, h φ, inner_rieszInverseLaplacian_ofTestFunctionₗ hn f φ, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hw_zero w))

end RieszInverse

/-! ### 3. Orthogonal Precomposition on `D^{1,2}_0(ℝⁿ)` and Equivariance of `(-Δ)⁻¹` -/

section OrthogonalEquivariance

private theorem measurePreserving_restrict_top {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving T
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using T.measurePreserving

private def lpPostCompLinearIsometryEquiv {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : E ≃ₗᵢ[ℝ] E) : Lp E p μ ≃ₗᵢ[ℝ] Lp E p μ where
  toLinearEquiv :=
    { toFun := T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL p μ
      invFun := T.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL p μ
      left_inv := fun g ↦ by
        apply Lp.ext
        filter_upwards [T.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
          (T.toContinuousLinearEquiv.toContinuousLinearMap.compLp g),
          T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp g] with x h1 h2
        change (T.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp
          (T.toContinuousLinearEquiv.toContinuousLinearMap.compLp g) : α → E) x = g x
        rw [h1, h2]
        exact T.symm_apply_apply (g x)
      right_inv := fun g ↦ by
        apply Lp.ext
        filter_upwards [T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
          (T.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp g),
          T.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp g] with x h1 h2
        change (T.toContinuousLinearEquiv.toContinuousLinearMap.compLp
          (T.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp g) : α → E) x = g x
        rw [h1, h2]
        exact T.apply_symm_apply (g x)
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := fun c f ↦ map_smul _ c f }
  norm_map' := fun g ↦ by
    change ‖T.toContinuousLinearEquiv.toContinuousLinearMap.compLp g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp g] with x hx
    rw [hx]
    exact T.norm_map (g x)

private def lpGradEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) ≃ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :=
  (Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_restrict_top T)
    (measurePreserving_restrict_top T.symm)
    (ae_of_all _ fun x ↦ T.apply_symm_apply x)).trans
      (lpPostCompLinearIsometryEquiv T.symm)

private theorem coeFn_lpGradEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : Lp (EuclideanSpace ℝ (Fin n)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
    (lpGradEquiv T g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ T.symm (g (T x)) := by
  let gT := Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_restrict_top T)
    (measurePreserving_restrict_top T.symm) (ae_of_all _ fun x ↦ T.apply_symm_apply x) g
  have h1 := T.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp gT
  have h2 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_restrict_top T)
    (measurePreserving_restrict_top T.symm) (ae_of_all _ fun x ↦ T.apply_symm_apply x) g
  filter_upwards [h1, h2] with x hx1 hx2
  change (T.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp gT : _ → _) x = _
  rw [hx1]
  exact congrArg T.symm hx2

private theorem lpGradEquiv_symm {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (lpGradEquiv T).symm = lpGradEquiv T.symm := by
  apply LinearIsometryEquiv.ext
  intro g
  apply (lpGradEquiv T).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have h1 := coeFn_lpGradEquiv T (lpGradEquiv T.symm g)
  have h2 := (measurePreserving_restrict_top T).quasiMeasurePreserving.ae_eq_comp
    (coeFn_lpGradEquiv T.symm g)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2]
  simp

private def testFunctionCompLinearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  ⟨fun x ↦ φ (T x),
    φ.contDiff.comp T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
    φ.hasCompactSupport.comp_homeomorph T.toHomeomorph,
    subset_univ _⟩

private theorem gradient_comp_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Differentiable ℝ φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ φ (T y)) x = T.symm (∇ φ (T x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  have hfd : fderiv ℝ (fun y ↦ φ (T y)) x =
      (fderiv ℝ φ (T x)).comp T.toContinuousLinearEquiv.toContinuousLinearMap :=
    ((hφ (T x)).hasFDerivAt.comp x
      T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ← inner_gradient_left,
    ← T.inner_map_map (T.symm (∇ φ (T x))) v, T.apply_symm_apply]

private theorem lpGradEquiv_gradientTestFunctionLp {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    lpGradEquiv T (TauCeti.gradientTestFunctionLp 2 φ) =
      TauCeti.gradientTestFunctionLp 2 (testFunctionCompLinearIsometryEquiv T φ) := by
  apply Lp.ext
  have h1 := coeFn_lpGradEquiv T (TauCeti.gradientTestFunctionLp (mu := volume) 2 φ)
  have h2 := (measurePreserving_restrict_top T).quasiMeasurePreserving.ae_eq_comp
    (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)
  have h3 := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2
    (testFunctionCompLinearIsometryEquiv T φ)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3]
  exact (gradient_comp_linearIsometryEquiv T (φ.contDiff.differentiable (by simp)) x).symm

private theorem mapsTo_lpGradEquiv_d1p0Submodule {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MapsTo (lpGradEquiv T)
      (TauCeti.d1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 : Set _)
      (TauCeti.d1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 : Set _) :=
  TauCeti.mapsTo_d1p0Submodule (lpGradEquiv T).continuous fun φ ↦
    ⟨testFunctionCompLinearIsometryEquiv T φ, lpGradEquiv_gradientTestFunctionLp T φ⟩

/-- **Orthogonal precomposition on `D^{1,2}_0(ℝⁿ)`**: for any linear isometric equivalence
`T : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ`, precomposition `u ↦ u ∘ T` induces a linear isometric equivalence of
`D^{1,2}_0(ℝⁿ)` acting on recorded gradients by `g ↦ T⁻¹ ∘ g ∘ T`. -/
def d1p0CompLinearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 ≃ₗᵢ[ℝ]
      TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 :=
  TauCeti.D1p0.ofLpEquiv (lpGradEquiv T)
    (mapsTo_lpGradEquiv_d1p0Submodule T)
    (by rw [lpGradEquiv_symm]; exact mapsTo_lpGradEquiv_d1p0Submodule T.symm)

/-- Almost-everywhere gradient action of `d1p0CompLinearIsometryEquiv T`:
`∇(u ∘ T)(x) = T⁻¹ (∇u (T x))` for Lebesgue-almost every `x`. -/
theorem coe_d1p0CompLinearIsometryEquiv_ae {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ((d1p0CompLinearIsometryEquiv T u :
        Lp (EuclideanSpace ℝ (Fin n)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun x ↦ T.symm
        ((u : Lp (EuclideanSpace ℝ (Fin n)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) (T x)) := by
  have h := ae_eq_volume_of_restrict_top (coeFn_lpGradEquiv T (u : Lp _ 2 _))
  simpa only [d1p0CompLinearIsometryEquiv, TauCeti.D1p0.coe_ofLpEquiv] using h

/-- Precomposition by the identity linear isometry is the identity on `D^{1,2}_0(ℝⁿ)`. -/
@[simp]
theorem d1p0CompLinearIsometryEquiv_refl {n : ℕ} :
    d1p0CompLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) =
      LinearIsometryEquiv.refl ℝ _ := by
  apply LinearIsometryEquiv.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  exact ae_eq_restrict_top_of_volume
    (coe_d1p0CompLinearIsometryEquiv_ae (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) u)

/-- Orthogonal precomposition on `D^{1,2}_0(ℝⁿ)` is contravariant:
`(u ∘ (T₁.trans T₂)) = (u ∘ T₂) ∘ T₁`. -/
theorem d1p0CompLinearIsometryEquiv_trans {n : ℕ}
    (T₁ T₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    d1p0CompLinearIsometryEquiv (T₁.trans T₂) =
      (d1p0CompLinearIsometryEquiv T₂).trans (d1p0CompLinearIsometryEquiv T₁) := by
  apply LinearIsometryEquiv.ext
  intro u
  apply Subtype.ext
  apply Lp.ext
  refine ae_eq_restrict_top_of_volume ?_
  have h12 := coe_d1p0CompLinearIsometryEquiv_ae (T₁.trans T₂) u
  have h1 := coe_d1p0CompLinearIsometryEquiv_ae T₁ (d1p0CompLinearIsometryEquiv T₂ u)
  have h2 := T₁.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (coe_d1p0CompLinearIsometryEquiv_ae T₂ u)
  filter_upwards [h12, h1, h2] with x hx12 hx1 hx2
  simp only [Function.comp_apply] at hx2
  rw [hx12, LinearIsometryEquiv.trans_apply (e₁ := d1p0CompLinearIsometryEquiv T₂), hx1, hx2]
  simp

/-- The inverse of orthogonal precomposition by `T` is orthogonal precomposition by `T.symm`. -/
@[simp]
theorem d1p0CompLinearIsometryEquiv_symm {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (d1p0CompLinearIsometryEquiv T).symm = d1p0CompLinearIsometryEquiv T.symm := by
  apply LinearIsometryEquiv.ext
  intro u
  apply (d1p0CompLinearIsometryEquiv T).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
    ← d1p0CompLinearIsometryEquiv_trans, LinearIsometryEquiv.self_trans_symm,
    d1p0CompLinearIsometryEquiv_refl]
  rfl

/-- The Sobolev embedding `D^{1,2}_0(ℝⁿ) ↪ L^{2*}(ℝⁿ)` intertwines `d1p0CompLinearIsometryEquiv T`
with precomposition by `T` almost everywhere. -/
theorem sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae {n : ℕ} (hn : 3 ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn)
        (d1p0CompLinearIsometryEquiv T u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) (T x) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  let E := EuclideanSpace ℝ (Fin n)
  let pstar := ENNReal.ofReal (TauCeti.sobolevConjugate n 2)
  let hexp := inv_sobolevConjugate_two_add_inv_finrank hn
  let lpPull : Lp ℝ pstar ((volume : Measure E).restrict (⊤ : Opens E)) ≃ₗᵢ[ℝ]
      Lp ℝ pstar ((volume : Measure E).restrict (⊤ : Opens E)) :=
    Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_restrict_top T)
      (measurePreserving_restrict_top T.symm) (ae_of_all _ fun x ↦ T.apply_symm_apply x)
  have hLp : TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0CompLinearIsometryEquiv T u) =
      lpPull (TauCeti.D1p0.sobolevEmbeddingL hexp u) := by
    refine (TauCeti.D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := ⊤)
      (p := 2)).induction_on u
      (isClosed_eq ((TauCeti.D1p0.sobolevEmbeddingL hexp).continuous.comp
        (d1p0CompLinearIsometryEquiv T).continuous)
        (lpPull.continuous.comp (TauCeti.D1p0.sobolevEmbeddingL hexp).continuous))
      fun φ ↦ ?_
    have hD1 : d1p0CompLinearIsometryEquiv T (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ) =
        TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (testFunctionCompLinearIsometryEquiv T φ) := by
      apply Subtype.ext
      rw [d1p0CompLinearIsometryEquiv, TauCeti.D1p0.coe_ofLpEquiv,
        TauCeti.D1p0.coe_ofTestFunctionₗ, TauCeti.D1p0.coe_ofTestFunctionₗ]
      exact lpGradEquiv_gradientTestFunctionLp T φ
    rw [hD1, TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top,
      TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top]
    apply Lp.ext
    have h1 := TauCeti.testFunctionLp_apply_ae (mu := volume) pstar
      (testFunctionCompLinearIsometryEquiv T φ)
    have h2 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_restrict_top T)
      (measurePreserving_restrict_top T.symm) (ae_of_all _ fun x ↦ T.apply_symm_apply x)
      (TauCeti.testFunctionLp (mu := volume) pstar φ)
    have h3 := (measurePreserving_restrict_top T).quasiMeasurePreserving.ae_eq_comp
      (TauCeti.testFunctionLp_apply_ae (mu := volume) pstar φ)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    rfl
  rw [hLp]
  exact ae_eq_volume_of_restrict_top
    (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_restrict_top T)
      (measurePreserving_restrict_top T.symm) (ae_of_all _ fun x ↦ T.apply_symm_apply x)
      (TauCeti.D1p0.sobolevEmbeddingL hexp u))

/-- **Orthogonal equivariance of `(-Δ)⁻¹`**: if `g = f ∘ T` almost everywhere for a linear
isometric equivalence `T : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ`, then `(-Δ)⁻¹ g = ((-Δ)⁻¹ f) ∘ T`. -/
theorem d1p0CompLinearIsometryEquiv_rieszInverseLaplacian {n : ℕ} (hn : 3 ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {f g : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hfg : (g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) (T x)) :
    rieszInverseLaplacian n hn g =
      d1p0CompLinearIsometryEquiv T (rieszInverseLaplacian n hn f) := by
  let E := EuclideanSpace ℝ (Fin n)
  let hexp := inv_sobolevConjugate_two_add_inv_finrank hn
  apply ext_inner_right ℝ
  intro v
  calc ⟪rieszInverseLaplacian n hn g, v⟫_ℝ
      = ∫ x, (g : E → ℝ) x * (TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) x :=
        inner_rieszInverseLaplacian hn g v
    _ = ∫ x, (f : E → ℝ) (T x) *
          (TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) (T.symm (T x)) := by
        refine integral_congr_ae ?_
        filter_upwards [hfg] with x hx
        simp only [hx, LinearIsometryEquiv.symm_apply_apply]
    _ = ∫ y, (f : E → ℝ) y * (TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) (T.symm y) :=
        T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
          (fun y ↦ (f : E → ℝ) y * (TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) (T.symm y))
    _ = ∫ y, (f : E → ℝ) y * (TauCeti.D1p0.sobolevEmbeddingL hexp
          (d1p0CompLinearIsometryEquiv T.symm v) : E → ℝ) y := by
        refine integral_congr_ae ?_
        filter_upwards [sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae hn T.symm v] with y hy
        rw [hy]
    _ = ⟪rieszInverseLaplacian n hn f, d1p0CompLinearIsometryEquiv T.symm v⟫_ℝ :=
        (inner_rieszInverseLaplacian hn f (d1p0CompLinearIsometryEquiv T.symm v)).symm
    _ = ⟪d1p0CompLinearIsometryEquiv T (rieszInverseLaplacian n hn f), v⟫_ℝ := by
        have hsymm : d1p0CompLinearIsometryEquiv T (d1p0CompLinearIsometryEquiv T.symm v) = v := by
          rw [← d1p0CompLinearIsometryEquiv_symm]
          exact (d1p0CompLinearIsometryEquiv T).apply_symm_apply v
        have h := (d1p0CompLinearIsometryEquiv T).inner_map_map
          (rieszInverseLaplacian n hn f) (d1p0CompLinearIsometryEquiv T.symm v)
        rw [hsymm] at h
        exact h.symm

end OrthogonalEquivariance

/-! ### 4. Weak Maximum Principle on `D^{1,2}_0(ℝⁿ)` via Smooth Negative-Part Testing -/

section WeakMaximumPrinciple

private def smoothPosPart (δ t : ℝ) : ℝ :=
  if 0 < t then Real.sqrt (t ^ 2 + δ ^ 2) - δ else 0

private def smoothPosPartDeriv (δ t : ℝ) : ℝ :=
  max t 0 / Real.sqrt (t ^ 2 + δ ^ 2)

private lemma smoothPosPart_zero (δ : ℝ) : smoothPosPart δ 0 = 0 := by
  simp [smoothPosPart]

private lemma smoothPosPart_abs_sub_max_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |smoothPosPart δ t - max t 0| ≤ δ := by
  by_cases ht : 0 < t
  · simp only [smoothPosPart, ht, ↓reduceIte, max_eq_left ht.le]
    have h1 : t ≤ Real.sqrt (t ^ 2 + δ ^ 2) :=
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
        _ ≤ Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have h2 : Real.sqrt (t ^ 2 + δ ^ 2) ≤ t + δ := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    rw [abs_le]
    constructor <;> linarith
  · push Not at ht
    simp only [smoothPosPart, not_lt.mpr ht, ↓reduceIte, max_eq_right ht, sub_self, abs_zero]
    exact hδ.le

private lemma smoothPosPartDeriv_nonneg {δ : ℝ} (t : ℝ) :
    0 ≤ smoothPosPartDeriv δ t :=
  div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)

private lemma smoothPosPartDeriv_le_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    smoothPosPartDeriv δ t ≤ 1 := by
  have hsq : 0 < Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [smoothPosPartDeriv, div_le_one hsq]
  refine max_le ?_ hsq.le
  calc t ≤ |t| := le_abs_self t
    _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
    _ ≤ Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

private lemma hasDerivAt_smoothPosPart {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothPosPart δ) (smoothPosPartDeriv δ t) t := by
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · have hev : smoothPosPart δ =ᶠ[𝓝 t] fun s ↦ Real.sqrt (s ^ 2 + δ ^ 2) - δ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      simp [smoothPosPart, mem_Ioi.mp hs]
    have hsq_pos : 0 < t ^ 2 + δ ^ 2 := by positivity
    have hinner : HasDerivAt (fun s : ℝ ↦ s ^ 2 + δ ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (δ ^ 2)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + δ ^ 2) - δ)
        ((2 * t) / (2 * Real.sqrt (t ^ 2 + δ ^ 2))) t :=
      (hinner.sqrt hsq_pos.ne').sub_const δ
    have hval : (2 * t) / (2 * Real.sqrt (t ^ 2 + δ ^ 2)) = smoothPosPartDeriv δ t := by
      rw [smoothPosPartDeriv, max_eq_left ht.le, mul_div_mul_left _ _ two_ne_zero]
    rw [hval] at hsqrt
    exact hsqrt.congr_of_eventuallyEq hev
  · rw [smoothPosPartDeriv, max_self, zero_div, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ • (smoothPosPart δ (0 + s) - smoothPosPart δ 0)‖ ≤
        |s| / δ := by
      intro s hs
      rw [zero_add, smoothPosPart_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hs0 : 0 < s
      · simp only [smoothPosPart, hs0, ↓reduceIte]
        have hsqrt_ge : δ ≤ Real.sqrt (s ^ 2 + δ ^ 2) :=
          calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
            _ ≤ Real.sqrt (s ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
        have hdiff : Real.sqrt (s ^ 2 + δ ^ 2) - δ ≤ s ^ 2 / δ := by
          have hmul : (Real.sqrt (s ^ 2 + δ ^ 2) - δ) * (Real.sqrt (s ^ 2 + δ ^ 2) + δ) =
              s ^ 2 := by
            have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s ^ 2 + δ ^ 2)
            nlinarith
          rw [le_div_iff₀ hδ]
          nlinarith
        rw [abs_of_nonneg (sub_nonneg.mpr hsqrt_ge), abs_of_pos hs0]
        calc s⁻¹ * (Real.sqrt (s ^ 2 + δ ^ 2) - δ) ≤ s⁻¹ * (s ^ 2 / δ) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs0.le)
          _ = s / δ := by field_simp [hs0.ne', hδ.ne']
      · push Not at hs0
        simp only [smoothPosPart, not_lt.mpr hs0, ↓reduceIte, abs_zero, mul_zero]
        positivity
    have hlim : Tendsto (fun s : ℝ ↦ |s| / δ) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ |s| / δ) := continuous_abs.div_const δ
      simpa only [abs_zero, zero_div] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hbound s hs
  · have hev : smoothPosPart δ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      simp [smoothPosPart, not_lt.mpr (le_of_lt hs)]
    have hval : smoothPosPartDeriv δ t = 0 := by
      rw [smoothPosPartDeriv, max_eq_right ht.le, zero_div]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_one_smoothPosPart {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothPosPart δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothPosPart hδ t).differentiableAt, ?_⟩
  have hderiv : deriv (smoothPosPart δ) = smoothPosPartDeriv δ :=
    funext fun t ↦ (hasDerivAt_smoothPosPart hδ t).deriv
  rw [hderiv]
  exact (continuous_id.max continuous_const).div
    (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
    fun t ↦ (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hδ))).ne'

private lemma exists_d1p0_two_of_contDiff_hasCompactSupport {n : ℕ} (hn : 3 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c1 : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) :
    ∃ u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
      (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] g ∧
      (u : Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) =ᵐ[volume] ∇ g := by
  let E := EuclideanSpace ℝ (Fin n)
  let psE := ENNReal.ofReal (TauCeti.sobolevConjugate n 2)
  let _ : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  have hgrad_cont : Continuous (∇ g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_c1.continuous_fderiv one_ne_zero)
  have hg_mem : MemLp g psE volume := hg_c1.continuous.memLp_of_hasCompactSupport hg_supp
  have hgrad_mem : MemLp (∇ g) 2 volume :=
    hgrad_cont.memLp_of_hasCompactSupport hg_supp.gradient
  let b : ℕ → ContDiffBump (0 : E) := fun m ↦
    ⟨1 / ((m : ℝ) + 1) / 2, 1 / ((m : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hb_lim : Tendsto (fun m ↦ (b m).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let Phi : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun m ↦
    ⟨(b m).normed volume ⋆[lsmul ℝ ℝ, volume] g,
      (b m).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (b m).contDiff_normed hg_c1.continuous.locallyIntegrable,
      (b m).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hg_supp, subset_univ _⟩
  have hwfd : TauCeti.HasWeakFDerivOn (volume : Measure E) ⊤ g (fderiv ℝ g) := by
    have h := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := (⊤ : Opens E))
      hg_c1.contDiffOn
    rwa [show (fun x ↦ innerSL ℝ (∇ g x)) = fderiv ℝ g from funext fun _ ↦ toDual_gradient] at h
  have hgrad_Phi (m : ℕ) (x : E) :
      ∇ (Phi m : E → ℝ) x = ((b m).normed volume ⋆[lsmul ℝ ℝ, volume] ∇ g) x := by
    have hflip : (Phi m : E → ℝ) = g ⋆[(lsmul ℝ ℝ (E := ℝ)).flip, volume] (b m).normed volume := by
      ext1 z
      rw [convolution_flip]
      rfl
    have hfd := hwfd.fderiv_convolution_right hg_c1.continuous.locallyIntegrable
      (hg_c1.continuous_fderiv one_ne_zero).locallyIntegrable ((b m).normed volume)
      (b m).contDiff_normed (b m).hasCompactSupport_normed x (fun _ _ ↦ trivial)
    rw [← hflip] at hfd
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, hfd, convolution_flip]
    have hInt := ((b m).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      ((b m).continuous_normed (μ := volume)) (hgrad_cont.locallyIntegrable (μ := volume))
        x).integrable
    simp only [convolution_def]
    let toDualCLM := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    have hcomm := toDualCLM.integral_comp_comm hInt
    dsimp only [toDualCLM, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_def] at hcomm
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [toDual_gradient]
  have hval_lim : Tendsto (fun m ↦ eLpNorm ((Phi m : E → ℝ) - g) psE
      ((volume : Measure E).restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hb_lim hg_mem
  have hgrad_lim : Tendsto (fun m ↦ eLpNorm (∇ (Phi m : E → ℝ) - ∇ g) 2
      ((volume : Measure E).restrict (⊤ : Opens E))) atTop (𝓝 0) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    have h := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) (by simp) hb_lim hgrad_mem
    refine h.congr fun m ↦ eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply, hgrad_Phi m x]
  have hg_mem' : MemLp g psE ((volume : Measure E).restrict (⊤ : Opens E)) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  have hgrad_mem' : MemLp (∇ g) 2 ((volume : Measure E).restrict (⊤ : Opens E)) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
    ENNReal.ofReal_ne_top (inv_sobolevConjugate_two_add_inv_finrank hn)
    hg_mem' hgrad_mem' Phi hval_lim hgrad_lim
  exact ⟨u, ae_eq_volume_of_restrict_top hu_val, ae_eq_volume_of_restrict_top hu_grad⟩

private lemma exists_d1p0_smoothNegPart_testFunction {n : ℕ} (hn : 3 ≤ n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
      (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) w :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (fun x ↦ smoothPosPart δ (-(φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) ∧
      ‖w‖ ≤ ‖TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ‖ ∧
      ⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ, w⟫_ℝ ≤ -(‖w‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → ℝ := fun x ↦ smoothPosPart δ (-(φ : E → ℝ) x)
  have hg_c1 : ContDiff ℝ 1 g :=
    (contDiff_one_smoothPosPart hδ).comp ((φ.contDiff.of_le (by simp)).neg)
  have hg_supp : HasCompactSupport g :=
    (φ.hasCompactSupport.neg).comp_left (smoothPosPart_zero δ)
  obtain ⟨w, hw_val, hw_grad⟩ := exists_d1p0_two_of_contDiff_hasCompactSupport hn hg_c1 hg_supp
  have hgrad_g (x : E) :
      ∇ g x = -(smoothPosPartDeriv δ (-(φ : E → ℝ) x)) • ∇ (φ : E → ℝ) x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
    have hfd := (hasDerivAt_smoothPosPart hδ (-(φ : E → ℝ) x)).hasFDerivAt.comp x
      ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.neg)
    change (fderiv ℝ (smoothPosPart δ ∘ (-⇑φ)) x) v = _
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      neg_apply, smul_eq_mul]
    ring
  have hφ_grad_ae : ((TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ :
      Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))) : E → E) =ᵐ[volume]
      fun x ↦ ∇ (φ : E → ℝ) x := by
    have h := ae_eq_volume_of_restrict_top
      (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E)) 2 φ)
    simpa only [TauCeti.D1p0.coe_ofTestFunctionₗ] using h
  have hnorm_w_sq : ‖w‖ ^ 2 =
      ∫ x, (smoothPosPartDeriv δ (-(φ : E → ℝ) x)) ^ 2 * ‖∇ (φ : E → ℝ) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.D1p0.inner_def, setIntegral_top_eq]
    refine integral_congr_ae ?_
    filter_upwards [hw_grad] with x hx
    rw [hx, hgrad_g x, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow,
      sq_abs]
  have hnorm_φ_sq : ‖TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2 =
      ∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.D1p0.inner_ofTestFunctionₗ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq _)
  have hinner_φw : ⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ, w⟫_ℝ =
      -∫ x, smoothPosPartDeriv δ (-(φ : E → ℝ) x) * ‖∇ (φ : E → ℝ) x‖ ^ 2 := by
    rw [TauCeti.D1p0.inner_def, setIntegral_top_eq, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hφ_grad_ae, hw_grad] with x hφx hwx
    rw [hφx, hwx, hgrad_g x, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hgrad_sq_int : Integrable (fun x : E ↦ ‖∇ (φ : E → ℝ) x‖ ^ 2) volume :=
    ((TauCeti.continuous_gradient_testFunction φ).norm.pow 2).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.gradient).norm.comp_left (zero_pow two_ne_zero))
  have hderiv_cont : Continuous (fun x : E ↦ smoothPosPartDeriv δ (-(φ : E → ℝ) x)) :=
    ((continuous_id.max continuous_const).div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
      fun t ↦ (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t)
        (sq_pos_of_pos hδ))).ne').comp φ.continuous.neg
  have hint_sq : Integrable (fun x : E ↦
      (smoothPosPartDeriv δ (-(φ : E → ℝ) x)) ^ 2 * ‖∇ (φ : E → ℝ) x‖ ^ 2) volume :=
    hgrad_sq_int.bdd_mul (c := 1) (hderiv_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      have h0 := smoothPosPartDeriv_nonneg (δ := δ) (-(φ : E → ℝ) x)
      have h1 := smoothPosPartDeriv_le_one hδ (-(φ : E → ℝ) x)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [h0, h1])
  have hint_lin : Integrable (fun x : E ↦
      smoothPosPartDeriv δ (-(φ : E → ℝ) x) * ‖∇ (φ : E → ℝ) x‖ ^ 2) volume :=
    hgrad_sq_int.bdd_mul (c := 1) hderiv_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (smoothPosPartDeriv_nonneg _)]
      exact smoothPosPartDeriv_le_one hδ _)
  have hnorm_le : ‖w‖ ≤ ‖TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ‖ := by
    have hsq_le : ‖w‖ ^ 2 ≤ ‖TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2 := by
      rw [hnorm_w_sq, hnorm_φ_sq]
      refine integral_mono hint_sq hgrad_sq_int fun x ↦ ?_
      have h0 := smoothPosPartDeriv_nonneg (δ := δ) (-(φ : E → ℝ) x)
      have h1 := smoothPosPartDeriv_le_one hδ (-(φ : E → ℝ) x)
      have hsq1 : (smoothPosPartDeriv δ (-(φ : E → ℝ) x)) ^ 2 ≤ 1 := by nlinarith only [h0, h1]
      nlinarith only [hsq1, sq_nonneg ‖∇ (φ : E → ℝ) x‖]
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)
  have hinner_le : ⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ, w⟫_ℝ ≤ -(‖w‖ ^ 2) := by
    rw [hinner_φw, hnorm_w_sq, neg_le_neg_iff]
    refine integral_mono hint_sq hint_lin fun x ↦ ?_
    have h0 := smoothPosPartDeriv_nonneg (δ := δ) (-(φ : E → ℝ) x)
    have h1 := smoothPosPartDeriv_le_one hδ (-(φ : E → ℝ) x)
    have hsq_le : (smoothPosPartDeriv δ (-(φ : E → ℝ) x)) ^ 2 ≤
        smoothPosPartDeriv δ (-(φ : E → ℝ) x) := by nlinarith only [h0, h1]
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact ⟨w, hw_val, hnorm_le, hinner_le⟩

private lemma tendsto_inner_of_tendsto_of_tendsto_toWeakSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℕ → H} {x y : H} {C : ℝ}
    (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto (fun j ↦ toWeakSpace ℝ H (b j)) atTop (𝓝 (toWeakSpace ℝ H y)))
    (hb_bdd : ∀ j, ‖b j‖ ≤ C) :
    Tendsto (fun j ↦ ⟪a j, b j⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) := by
  have hxb : Tendsto (fun j ↦ ⟪x, b j⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) := by
    have hcont : Continuous (fun z : WeakSpace ℝ H ↦
        WeakSpace.pairing ℝ H z (InnerProductSpace.toDual ℝ H x)) :=
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ H) (InnerProductSpace.toDual ℝ H x)
    have hval (z : H) :
        WeakSpace.pairing ℝ H (toWeakSpace ℝ H z) (InnerProductSpace.toDual ℝ H x) =
          ⟪x, z⟫_ℝ :=
      rfl
    simpa only [Function.comp_def, hval] using (hcont.tendsto (toWeakSpace ℝ H y)).comp hb
  have hdiff : Tendsto (fun j ↦ ⟪a j - x, b j⟫_ℝ) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun j ↦ ‖a j - x‖ * max C 0) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp ha).mul_const (max C 0)
    refine squeeze_zero_norm (fun j ↦ ?_) hnorm
    calc ‖⟪a j - x, b j⟫_ℝ‖ ≤ ‖a j - x‖ * ‖b j‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖a j - x‖ * max C 0 :=
          mul_le_mul_of_nonneg_left ((hb_bdd j).trans (le_max_left _ _)) (norm_nonneg _)
  simpa only [inner_sub_left, sub_add_cancel, zero_add] using hdiff.add hxb

/-- **Weak maximum principle on `D^{1,2}_0(ℝⁿ)`**: if `u = (-Δ)⁻¹ f` in `D^{1,2}_0(ℝⁿ)` (`n ≥ 3`)
and `f(x) max(-u(x), 0) ≥ 0` almost everywhere, then `u ≥ 0` almost everywhere. -/
theorem ae_nonneg_of_eq_rieszInverseLaplacian_of_mul_negPart_nonneg {n : ℕ} (hn : 3 ≤ n)
    {f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    (hu : u = rieszInverseLaplacian n hn f)
    (hsign : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (f : EuclideanSpace ℝ (Fin n) → ℝ) x *
        max (-(TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) u :
          EuclideanSpace ℝ (Fin n) → ℝ) x) 0) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) x := by
  let E := EuclideanSpace ℝ (Fin n)
  let H := TauCeti.D1p0 (volume : Measure E) ⊤ 2
  let hexp := inv_sobolevConjugate_two_add_inv_finrank hn
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  have hex_φ (k : ℕ) : ∃ φ : 𝓓((⊤ : Opens E), ℝ),
      ‖TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ - u‖ < 1 / ((k : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨φ, hφ⟩ := (TauCeti.D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := ⊤)
      (p := 2)).exists_mem_open (Metric.isOpen_ball (x := u) (ε := 1 / ((k : ℝ) + 1)))
        ⟨u, Metric.mem_ball_self hpos⟩
    exact ⟨φ, by simpa [Metric.mem_ball, dist_eq_norm] using hφ⟩
  choose φ hφ_dist using hex_φ
  let uSeq : ℕ → H := fun k ↦ TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (φ k)
  have huSeq_tend : Tendsto uSeq atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hφ_dist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := by positivity
  choose w hw_val hw_norm hw_inner using fun k ↦
    exists_d1p0_smoothNegPart_testFunction hn (φ k) (hδ_pos k)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto uSeq huSeq_tend)
  have hw_bound (k : ℕ) : ‖w k‖ ≤ M := (hw_norm k).trans (hM _ (mem_range_self k))
  have hw_bdd : IsBounded (range w) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨k, rfl⟩; exact hw_bound k⟩
  obtain ⟨v, σ, hσ_mono, hσ_weak⟩ := TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace
    (by norm_num : (1 : ℝ≥0∞) < 2) (by simp : (2 : ℝ≥0∞) ≠ ⊤) hw_bdd
  obtain ⟨-, τ, hτ_mono, hτ_ae⟩ := TauCeti.D1p0.exists_subseq_local_lp_and_ae_tendsto
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofReal_ne_top hexp hσ_weak
  have hemb_tend : Tendsto (fun j ↦ TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (σ (τ j))))
      atTop (𝓝 (TauCeti.D1p0.sobolevEmbeddingL hexp u)) :=
    ((TauCeti.D1p0.sobolevEmbeddingL hexp).continuous.tendsto u).comp
      (huSeq_tend.comp (hσ_mono.comp hτ_mono).tendsto_atTop)
  obtain ⟨ρ, hρ_mono, hρ_ae_res⟩ := (tendstoInMeasure_of_tendsto_Lp hemb_tend).exists_seq_tendsto_ae
  have hρ_ae := ae_volume_of_restrict_top hρ_ae_res
  let η : ℕ → ℕ := fun j ↦ σ (τ (ρ j))
  have hη_mono : StrictMono η := (hσ_mono.comp hτ_mono).comp hρ_mono
  have hv_ae : (TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) =ᵐ[volume]
      fun x ↦ max (-(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x) 0 := by
    have hφ_ae_all : ∀ᵐ x ∂(volume : Measure E), ∀ j : ℕ,
        (TauCeti.D1p0.sobolevEmbeddingL hexp (uSeq (η j)) : E → ℝ) x = φ (η j) x := by
      rw [ae_all_iff]
      intro j
      filter_upwards [ae_eq_volume_of_restrict_top (TauCeti.testFunctionLp_apply_ae (mu := volume)
        (Omega := (⊤ : Opens E)) (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) (φ (η j)))]
        with x hx
      simpa only [uSeq, TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top]
        using hx
    have hw_ae_all : ∀ᵐ x ∂(volume : Measure E), ∀ j : ℕ,
        (TauCeti.D1p0.sobolevEmbeddingL hexp (w (η j)) : E → ℝ) x =
          smoothPosPart (δ (η j)) (-(φ (η j) : E → ℝ) x) :=
      ae_all_iff.mpr fun j ↦ hw_val (η j)
    filter_upwards [hτ_ae, hρ_ae, hφ_ae_all, hw_ae_all] with x hx_w hx_u hx_φ hx_sm
    have hw_lim1 : Tendsto (fun j ↦ smoothPosPart (δ (η j)) (-(φ (η j) : E → ℝ) x))
        atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) x)) :=
      (hx_w.comp hρ_mono.tendsto_atTop).congr fun j ↦ hx_sm j
    have hmax_lim : Tendsto (fun j ↦ max (-(φ (η j) : E → ℝ) x) 0)
        atTop (𝓝 (max (-(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x) 0)) :=
      ((continuous_neg.max continuous_const).continuousAt.tendsto).comp
        (hx_u.congr fun j ↦ hx_φ j)
    have hdiff_zero : Tendsto (fun j ↦ smoothPosPart (δ (η j)) (-(φ (η j) : E → ℝ) x) -
        max (-(φ (η j) : E → ℝ) x) 0) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j ↦ smoothPosPart_abs_sub_max_le (hδ_pos (η j)) _)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hη_mono.tendsto_atTop)
    exact tendsto_nhds_unique hw_lim1
      (by simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hmax_lim)
  have hη_weak : Tendsto (fun j ↦ toWeakSpace ℝ H (w (η j))) atTop (𝓝 (toWeakSpace ℝ H v)) :=
    hσ_weak.comp (hτ_mono.comp hρ_mono).tendsto_atTop
  have hinner_tend : Tendsto (fun j ↦ ⟪uSeq (η j), w (η j)⟫_ℝ) atTop (𝓝 ⟪u, v⟫_ℝ) :=
    tendsto_inner_of_tendsto_of_tendsto_toWeakSpace (huSeq_tend.comp hη_mono.tendsto_atTop)
      hη_weak fun j ↦ hw_bound (η j)
  have huv_nonneg : 0 ≤ ⟪u, v⟫_ℝ := by
    rw [hu, inner_rieszInverseLaplacian]
    have hcongr : ∫ x, (f : E → ℝ) x * (TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) x =
        ∫ x, (f : E → ℝ) x * max (-(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x) 0 := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with x hx
      rw [hx]
    rw [hcongr]
    exact integral_nonneg_of_ae hsign
  have huv_zero : ⟪u, v⟫_ℝ = 0 :=
    le_antisymm (le_of_tendsto hinner_tend (Eventually.of_forall fun j ↦
      (hw_inner (η j)).trans (neg_nonpos.mpr (sq_nonneg _)))) huv_nonneg
  have hw_norm_zero : Tendsto (fun j ↦ ‖w (η j)‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun j ↦ ‖w (η j)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (g := fun j ↦ -⟪uSeq (η j), w (η j)⟫_ℝ)
        (fun _ ↦ sq_nonneg _) (fun j ↦ by linarith only [hw_inner (η j)])
        (by simpa only [huv_zero, neg_zero] using hinner_tend.neg)
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hv_zero : v = 0 :=
    norm_eq_zero.mp (le_antisymm
      (TauCeti.norm_le_of_tendsto_toWeakSpace hη_weak hw_norm_zero) (norm_nonneg v))
  have hv_emb_zero : (TauCeti.D1p0.sobolevEmbeddingL hexp v : E → ℝ) =ᵐ[volume] 0 := by
    rw [hv_zero, map_zero]
    exact ae_eq_volume_of_restrict_top (Lp.coeFn_zero ℝ
      (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))
      ((volume : Measure E).restrict (⊤ : Opens E)))
  filter_upwards [hv_ae, hv_emb_zero] with x hx1 hx2
  have hmax : max (-(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x) 0 = 0 :=
    hx1.symm.trans hx2
  linarith [le_max_left (-(TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) x) 0]

/-- **Positivity preservation of `(-Δ)⁻¹`**: if `f ∈ L^{2n/(n+2)}(ℝⁿ)` (`n ≥ 3`) satisfies
`f ≥ 0` almost everywhere, then `(-Δ)⁻¹ f ≥ 0` almost everywhere. -/
theorem ae_nonneg_rieszInverseLaplacian_of_ae_nonneg {n : ℕ} (hn : 3 ≤ n)
    {f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf_nn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (f : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn)
        (rieszInverseLaplacian n hn f) : EuclideanSpace ℝ (Fin n) → ℝ) x :=
  ae_nonneg_of_eq_rieszInverseLaplacian_of_mul_negPart_nonneg hn rfl
    (hf_nn.mono fun _ hx ↦ mul_nonneg hx (le_max_right _ _))

end WeakMaximumPrinciple

/-! ### 5. Strict Positivity via Mollification and Superharmonic Mean-Value Inequality -/

section StrictPositivity

private lemma exists_pos_setIntegral_ball_of_ae_nonneg_ne_zero {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hg_nn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (g : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (hg_ne : g ≠ 0) :
    ∃ m : ℕ, 0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1),
      (g : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  let E := EuclideanSpace ℝ (Fin n)
  by_contra hall
  push Not at hall
  have hloc : LocallyIntegrable (g : E → ℝ) volume := (Lp.memLp g).locallyIntegrable hp
  have hball_zero (m : ℕ) : (g : E → ℝ) =ᵐ[volume.restrict (ball (0 : E) ((m : ℝ) + 1))] 0 := by
    have hint : IntegrableOn (g : E → ℝ) (ball (0 : E) ((m : ℝ) + 1)) volume :=
      (hloc.integrableOn_isCompact (isCompact_closedBall 0 ((m : ℝ) + 1))).mono_set
        ball_subset_closedBall
    have hnn_res : ∀ᵐ x ∂volume.restrict (ball (0 : E) ((m : ℝ) + 1)), 0 ≤ (g : E → ℝ) x :=
      ae_restrict_of_ae hg_nn
    have h0 : ∫ x in ball (0 : E) ((m : ℝ) + 1), (g : E → ℝ) x = 0 :=
      le_antisymm (hall m) (integral_nonneg_of_ae hnn_res)
    exact (integral_eq_zero_iff_of_nonneg_ae hnn_res hint).mp h0
  have hUnion : (⋃ m : ℕ, ball (0 : E) ((m : ℝ) + 1)) = univ := by
    ext x
    simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, by linarith⟩
  have hae_zero : (g : E → ℝ) =ᵐ[volume] 0 := by
    have h := (ae_restrict_iUnion_iff (fun m : ℕ ↦ ball (0 : E) ((m : ℝ) + 1)) _).mpr hball_zero
    rwa [hUnion, Measure.restrict_univ] at h
  exact hg_ne (Lp.ext (hae_zero.trans (Lp.coeFn_zero ℝ p volume).symm))

private lemma convolution_lsmul_comm {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (f ⋆[lsmul ℝ ℝ, volume] g) = (g ⋆[lsmul ℝ ℝ, volume] f) := by
  funext x
  have hflip : (lsmul ℝ ℝ (E := ℝ)).flip = lsmul ℝ ℝ :=
    ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a
  rw [← hflip, ← convolution_flip]
  simp [hflip]

private lemma exists_pos_setIntegral_ball_rieszInverse {n : ℕ} (hn : 3 ≤ n)
    {f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf_nn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (f : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (hf_ne : f ≠ 0) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ 0 < ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R₀,
      (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn)
        (rieszInverseLaplacian n hn f) : EuclideanSpace ℝ (Fin n) → ℝ) y := by
  let E := EuclideanSpace ℝ (Fin n)
  let hexp := inv_sobolevConjugate_two_add_inv_finrank hn
  let _ : Fact ((1 : ℝ≥0∞) ≤ sobolevDualExp n) := ⟨one_le_sobolevDualExp hn⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  set u := rieszInverseLaplacian n hn f
  have hu_ne : u ≠ 0 := by
    intro hu0
    obtain ⟨m, hm_pos⟩ :=
      exists_pos_setIntegral_ball_of_ae_nonneg_ne_zero (one_le_sobolevDualExp hn) hf_nn hf_ne
    let bump : ContDiffBump (0 : E) :=
      ⟨(m : ℝ) + 1, (m : ℝ) + 2, by positivity, by linarith⟩
    let φ : 𝓓((⊤ : Opens E), ℝ) :=
      ⟨bump, bump.contDiff, bump.hasCompactSupport, subset_univ _⟩
    have h0 : ∫ x, (f : E → ℝ) x * φ x = 0 := by
      have h := inner_rieszInverseLaplacian_ofTestFunctionₗ hn f φ
      rw [show rieszInverseLaplacian n hn f = 0 from hu0, inner_zero_left] at h
      exact h.symm
    have hf_loc : LocallyIntegrable (f : E → ℝ) volume :=
      (Lp.memLp f).locallyIntegrable (one_le_sobolevDualExp hn)
    have hball_int : Integrable ((ball (0 : E) ((m : ℝ) + 1)).indicator (f : E → ℝ)) volume :=
      ((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 ((m : ℝ) + 1))).mono_set
        ball_subset_closedBall).integrable_indicator measurableSet_ball
    have hφ_int : Integrable (fun x : E ↦ (f : E → ℝ) x * φ x) volume := by
      simpa only [smul_eq_mul, mul_comm] using
        hf_loc.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    have hle : ∫ x in ball (0 : E) ((m : ℝ) + 1), (f : E → ℝ) x ≤
        ∫ x, (f : E → ℝ) x * φ x := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono_ae hball_int hφ_int ?_
      filter_upwards [hf_nn] with x hx
      by_cases hmem : x ∈ ball (0 : E) ((m : ℝ) + 1)
      · have h1 : (φ : E → ℝ) x = 1 := bump.one_of_mem_closedBall (ball_subset_closedBall hmem)
        simp [indicator_of_mem hmem, h1]
      · simp only [indicator_of_notMem hmem]
        exact mul_nonneg hx bump.nonneg
    linarith
  have huVol_ne : sobolevEmbeddingVolL n hn u ≠ 0 := by
    intro h0
    have h1 : TauCeti.D1p0.sobolevEmbeddingL hexp u = 0 :=
      norm_eq_zero.mp (by rw [← norm_sobolevEmbeddingVolL hn u, h0, norm_zero])
    exact hu_ne (TauCeti.D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hexp
      (h1.trans (map_zero _).symm))
  have huVol_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ (sobolevEmbeddingVolL n hn u : E → ℝ) x := by
    filter_upwards [ae_nonneg_rieszInverseLaplacian_of_ae_nonneg hn hf_nn] with x hx
    rwa [coeFn_sobolevEmbeddingVolL]
  obtain ⟨m₀, hm₀_pos⟩ :=
    exists_pos_setIntegral_ball_of_ae_nonneg_ne_zero Fact.out huVol_nn huVol_ne
  exact ⟨(m₀ : ℝ) + 1, by positivity, by simpa only [coeFn_sobolevEmbeddingVolL] using hm₀_pos⟩

private lemma laplacian_mollified_rieszInverse_nonpos {n : ℕ} (hn : 3 ≤ n)
    {f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf_nn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (f : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Δ ((TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn)
        (rieszInverseLaplacian n hn f) : EuclideanSpace ℝ (Fin n) → ℝ) ⋆[lsmul ℝ ℝ, volume]
        b.normed volume) x ≤ 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let hexp := inv_sobolevConjugate_two_add_inv_finrank hn
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) :=
    ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  set u := rieszInverseLaplacian n hn f
  set uVal : E → ℝ := ⇑(TauCeti.D1p0.sobolevEmbeddingL hexp u)
  have hu_mem : MemLp uVal (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume :=
    memLp_volume_of_restrict_top (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u))
  have hu_loc : LocallyIntegrable uVal volume := hu_mem.locallyIntegrable Fact.out
  have hconv := b.hasCompactSupport_normed.laplacian_convolution_right (lsmul ℝ ℝ) hu_loc
    (b.contDiff_normed (μ := volume) (n := 2))
  have hΔ_at : Δ (uVal ⋆[lsmul ℝ ℝ, volume] b.normed volume) x =
      ∫ t, uVal t * Δ (b.normed volume) (x - t) := by
    simpa only [convolution_def, lsmul_apply, smul_eq_mul] using congrFun hconv x
  let e : E ≃ᵃⁱ[ℝ] E :=
    (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E x)
  have he_apply (t : E) : e t = x - t := by simp [e, sub_eq_add_neg]
  have he_cd : ContDiff ℝ ∞ (e : E → E) := by
    rw [show (e : E → E) = fun t ↦ x - t from funext he_apply]
    exact contDiff_const.sub contDiff_id
  let ψ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun t ↦ b.normed volume (e t), b.contDiff_normed.comp he_cd,
      b.hasCompactSupport_normed.comp_homeomorph e.toHomeomorph, subset_univ _⟩
  have hΔψ (t : E) : Δ (ψ : E → ℝ) t = Δ (b.normed volume) (x - t) := by
    have hψ_eq : (ψ : E → ℝ) = b.normed volume ∘ ⇑e := funext fun _ ↦ rfl
    rw [hψ_eq, congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right e (b.normed volume)) t,
      Function.comp_apply, he_apply]
  have hibp := (TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL ENNReal.ofReal_ne_top hexp
    u).integral_laplacian_smul_eq_neg_integral_inner ψ
  have hgrad_ae : ((TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ :
      Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))) : E → E) =ᵐ[volume]
      fun t ↦ ∇ (ψ : E → ℝ) t := by
    have h := ae_eq_volume_of_restrict_top
      (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E)) 2 ψ)
    simpa only [TauCeti.D1p0.coe_ofTestFunctionₗ] using h
  have hinner_eq : ∫ t, ⟪∇ (ψ : E → ℝ) t,
      ((u : Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))) : E → E) t⟫_ℝ =
      ⟪u, TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ⟫_ℝ := by
    rw [TauCeti.D1p0.inner_def, setIntegral_top_eq]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae] with t ht
    rw [ht, real_inner_comm]
  have hΔ_eq : Δ (uVal ⋆[lsmul ℝ ℝ, volume] b.normed volume) x =
      -∫ t, (f : E → ℝ) t * b.normed volume (x - t) := by
    calc Δ (uVal ⋆[lsmul ℝ ℝ, volume] b.normed volume) x
        = ∫ t, Δ (ψ : E → ℝ) t • uVal t := by
          rw [hΔ_at]
          exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [hΔψ t, smul_eq_mul, mul_comm])
      _ = -∫ t, ⟪∇ (ψ : E → ℝ) t,
            ((u : Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))) : E → E) t⟫_ℝ := hibp
      _ = -⟪u, TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ⟫_ℝ := by rw [hinner_eq]
      _ = -∫ t, (f : E → ℝ) t * b.normed volume (x - t) := by
          rw [inner_rieszInverseLaplacian_ofTestFunctionₗ]
          exact congrArg Neg.neg
            (integral_congr_ae (ae_of_all _ fun t ↦ by simp only [ψ, he_apply]; rfl))
  rw [hΔ_eq, neg_nonpos]
  exact integral_nonneg_of_ae (hf_nn.mono fun t ht ↦ mul_nonneg ht (b.nonneg_normed (x - t)))

/-- **Strict positivity of `(-Δ)⁻¹` on `D^{1,2}_0(ℝⁿ)`**: if `f ∈ L^{2n/(n+2)}(ℝⁿ)` (`n ≥ 3`)
satisfies `f ≥ 0` almost everywhere and `f ≠ 0`, then `(-Δ)⁻¹ f > 0` almost everywhere. -/
theorem ae_pos_rieszInverseLaplacian_of_ae_nonneg_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {f : Lp ℝ (sobolevDualExp n) (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf_nn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 ≤ (f : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (hf_ne : f ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 < (TauCeti.D1p0.sobolevEmbeddingL (inv_sobolevConjugate_two_add_inv_finrank hn)
        (rieszInverseLaplacian n hn f) : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  let E := EuclideanSpace ℝ (Fin n)
  let pstar := ENNReal.ofReal (TauCeti.sobolevConjugate n 2)
  let hexp := inv_sobolevConjugate_two_add_inv_finrank hn
  let _ : Fact ((1 : ℝ≥0∞) ≤ pstar) := ⟨one_le_ofReal_sobolevConjugate_two hn⟩
  set u := rieszInverseLaplacian n hn f
  set uVal : E → ℝ := ⇑(TauCeti.D1p0.sobolevEmbeddingL hexp u)
  have hu_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ uVal x :=
    ae_nonneg_rieszInverseLaplacian_of_ae_nonneg hn hf_nn
  obtain ⟨R₀, -, hR₀_pos⟩ := exists_pos_setIntegral_ball_rieszInverse hn hf_nn hf_ne
  have hu_mem : MemLp uVal pstar volume :=
    memLp_volume_of_restrict_top (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u))
  have hu_loc : LocallyIntegrable uVal volume := hu_mem.locallyIntegrable Fact.out
  let b : ℕ → ContDiffBump (0 : E) := fun m ↦
    ⟨1 / ((m : ℝ) + 1) / 2, 1 / ((m : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hb_lim : Tendsto (fun m ↦ (b m).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let uMoll : ℕ → E → ℝ := fun m ↦ uVal ⋆[lsmul ℝ ℝ, volume] (b m).normed volume
  have huMoll_c2 (m : ℕ) : ContDiff ℝ 2 (uMoll m) :=
    (b m).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu_loc
      ((b m).contDiff_normed (μ := volume) (n := 2))
  have hmv (m : ℕ) (x : E) (R : ℝ) :
      ∫ y in ball x R, uMoll m y ≤ volume.real (ball x R) * uMoll m x := by
    have hneg := TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)
      (f := -uMoll m) (x₀ := x) (R := R)
      (huMoll_c2 m).neg.contDiffOn (huMoll_c2 m).continuous.neg.continuousOn
      fun y _ ↦ by
        rw [laplacian_neg, Pi.neg_apply, neg_nonneg]
        exact laplacian_mollified_rieszInverse_nonpos hn hf_nn (b m) y
    simp only [Pi.neg_apply, integral_neg, mul_neg] at hneg
    linarith
  have huMoll_eq (m : ℕ) : uMoll m = (b m).normed volume ⋆[lsmul ℝ ℝ, volume] uVal :=
    convolution_lsmul_comm uVal ((b m).normed volume)
  have hu_eLp_tend : Tendsto (fun m ↦ eLpNorm (uMoll m - uVal) pstar volume) atTop (𝓝 0) := by
    simpa only [huMoll_eq] using
      TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hb_lim hu_mem
  have hpstar_ne0 : pstar ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (TauCeti.sobolevConjugate_pos two_pos
      (by exact_mod_cast (by omega : 2 < n)))).ne'
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hpstar_ne0 hu_eLp_tend).exists_seq_tendsto_ae
  filter_upwards [hφ_ae] with x hx_tend
  set R : ℝ := ‖x‖ + R₀ + 1
  have hu_int : IntegrableOn uVal (ball x R) volume :=
    (hu_loc.integrableOn_isCompact (isCompact_closedBall x R)).mono_set ball_subset_closedBall
  have hint_tend : Tendsto (fun k ↦ ∫ y in ball x R, uMoll (φ k) y)
      atTop (𝓝 (∫ y in ball x R, uVal y)) := by
    have hl1_ball : Tendsto (fun m ↦ ∫⁻ y in ball x R, ‖uMoll m y - uVal y‖ₑ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hb_lim hu_loc
          (isCompact_closedBall x R))
        (fun _ ↦ zero_le) fun m ↦ by
          rw [huMoll_eq m]
          exact lintegral_mono_set ball_subset_closedBall
    have hm_int (m : ℕ) : IntegrableOn (uMoll m) (ball x R) volume :=
      ((huMoll_c2 m).continuous.locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall x R)).mono_set ball_subset_closedBall
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hen : Tendsto (fun k ↦ ‖(∫ y in ball x R, uMoll (φ k) y) -
        ∫ y in ball x R, uVal y‖ₑ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hl1_ball.comp hφ_mono.tendsto_atTop) (fun _ ↦ zero_le) fun k ↦ by
          rw [← integral_sub (hm_int (φ k)) hu_int]
          exact eNorm_integral_le_lintegral_eNorm _
    simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen
  have hmv_lim : ∫ y in ball x R, uVal y ≤ volume.real (ball x R) * uVal x :=
    le_of_tendsto_of_tendsto hint_tend (hx_tend.const_mul (volume.real (ball x R)))
      (Eventually.of_forall fun k ↦ hmv (φ k) x R)
  have hsub : ball (0 : E) R₀ ⊆ ball x R := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ < R := by linarith [mem_ball_zero_iff.mp hy]
  have hmono : ∫ y in ball (0 : E) R₀, uVal y ≤ ∫ y in ball x R, uVal y :=
    setIntegral_mono_set hu_int (ae_restrict_of_ae hu_nn) hsub.eventuallySubset
  exact pos_of_mul_pos_right (lt_of_lt_of_le hR₀_pos (hmono.trans hmv_lim)) measureReal_nonneg

end StrictPositivity

end Sobolev
