/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrder

import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import Mathlib.Analysis.PSeries

/-!
# Supercritical Spherical Sobolev Embedding and Hang's Point-Vanishing Positivity

Building on the spectral Hilbert Sobolev spaces `SphereSobolevH s n` (`H^s(Sⁿ)`) and GJMS spectral
forms from `PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrder`, we establish:
1. polynomial dimension bounds for `MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d` and the
   continuous and weakly sequentially compact Sobolev embedding `toContinuous : H^m(Sⁿ) →L[ℝ] C(Sⁿ)`
   for `2 ≤ n` and `n < 2 * m`;
2. the exact telescoping identity for `∑_{d ≥ 1} (dim H_d) / gjmsSpectralWeight m n d` when
   `2 * m = n + 1` (`n ≥ 3` odd) and Hang's point-vanishing positivity theorem (Hang (2007),
   *Commun. Contemp. Math.* 9, 279–299, Corollary 3.1; Stein–Weiss (1971); Atkinson–Han (2012)).

All declarations live in `namespace ConformalGeometry` and rely strictly on standard Lean axioms.

## References

* Ali Hyder, Quôc Anh Ngô, *On the Hang-Yang conjecture for GJMS equations on $\mathbb S^n$*,
  arXiv:2307.05401 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace ConformalGeometry

/-! ### Section 1: Supercritical Sobolev embedding `H^m(Sⁿ) ↪ C(Sⁿ)` and compactness -/

private lemma choose_add_le_pow (k d : ℕ) : ((d + k).choose k : ℝ) ≤ ((d : ℝ) + 1) ^ k := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    have hfact : (k + 1) * (d + k + 1).choose (k + 1) = (d + k + 1) * (d + k).choose k := by
      linarith [Nat.add_one_mul_choose_eq (d + k) k]
    have hreal : ((k + 1 : ℕ) : ℝ) * ((d + k + 1).choose (k + 1) : ℝ) =
        ((d + k + 1 : ℕ) : ℝ) * ((d + k).choose k : ℝ) := by exact_mod_cast hfact
    have hratio : ((d + k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) k]
    have hmul : ((k + 1 : ℕ) : ℝ) * ((d + k + 1).choose (k + 1) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) ^ (k + 1)) := by
      rw [hreal, pow_succ']
      exact (mul_le_mul hratio (ih d) (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul (by exact_mod_cast Nat.succ_pos k)

/-- Polynomial growth bound for the spherical harmonic dimension `dim H_d(Sⁿ)` for `2 ≤ n`:
`dim H_d(Sⁿ) ≤ C * (d + 1) ^ (n - 1)`. -/
theorem finrank_harmonicSubmodule_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ d : ℕ,
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) ≤
        C * ((d : ℝ) + 1) ^ (n - 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine ⟨((n : ℝ) + 1) / ((n : ℝ) - 1), div_pos (by positivity) hn1_pos, fun d ↦ ?_⟩
  have hdim_real : ((n - 1 : ℕ) : ℝ) *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) =
      ((2 * d + n - 1 : ℕ) : ℝ) * (((d + n - 2).choose d : ℕ) : ℝ) := by
    exact_mod_cast MvPolynomial.finrank_harmonicSubmodule_fin_succ hn d
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have h2dn_cast : ((2 * d + n - 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * ((d : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * d + n)]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hch_le : (((d + n - 2).choose d : ℕ) : ℝ) ≤ ((d : ℝ) + 1) ^ (n - 2) := by
    rw [show d + n - 2 = d + (n - 2) by omega, Nat.choose_symm_add]
    exact choose_add_le_pow (n - 2) d
  have hexp : ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (n - 2) = ((d : ℝ) + 1) ^ (n - 1) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  rw [hn1_cast] at hdim_real
  have hmul : ((n : ℝ) - 1) *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) ≤
      ((n : ℝ) - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) * ((d : ℝ) + 1) ^ (n - 1)) := by
    have hrhs_eq :
        ((n : ℝ) - 1) * (((n : ℝ) + 1) / ((n : ℝ) - 1) * ((d : ℝ) + 1) ^ (n - 1)) =
        (((n : ℝ) + 1) * ((d : ℝ) + 1)) * ((d : ℝ) + 1) ^ (n - 2) := by
      rw [← hexp]; field_simp [hn1_pos.ne']
    rw [hdim_real, hrhs_eq]
    exact mul_le_mul h2dn_cast hch_le (Nat.cast_nonneg _) (by positivity)
  exact le_of_mul_le_mul_left hmul hn1_pos

/-- Summability of `(dim H_d(Sⁿ)) / sphereSobolevWeight m n d` in the supercritical regime
`2 ≤ n` and `n < 2 * m`. -/
theorem summable_finrank_div_sphereSobolevWeight {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m) :
    Summable (fun d : ℕ ↦
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
        sphereSobolevWeight m n d) := by
  obtain ⟨C, hC, hdim⟩ := finrank_harmonicSubmodule_le hn
  have hbase : Summable (fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr
      fun d ↦ by push_cast; rfl
  refine Summable.of_nonneg_of_le (fun d ↦ div_nonneg (Nat.cast_nonneg _)
    (sphereSobolevWeight_pos m n d).le) (fun d ↦ ?_) (hbase.mul_left (C * (2 : ℝ) ^ m))
  have hw := pow_le_two_pow_mul_sphereSobolevWeight (by omega : 1 ≤ n) m d
  have hdp : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hpow_ge : ((d : ℝ) + 1) ^ (n + 1) ≤ ((d : ℝ) + 1) ^ (2 * m) :=
    pow_le_pow_right₀ hdp (by omega)
  have hden_pos : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
  have hpow_split : ((d : ℝ) + 1) ^ (n - 1) * ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ (n + 1) := by
    rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
  rw [div_le_iff₀ (sphereSobolevWeight_pos m n d)]
  calc (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ)
    _ ≤ C * ((d : ℝ) + 1) ^ (n - 1) := hdim d
    _ = C * (1 / ((d : ℝ) + 1) ^ 2) * ((d : ℝ) + 1) ^ (n + 1) := by
      rw [← hpow_split]; field_simp [hden_pos.ne']
    _ ≤ C * (1 / ((d : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ m * sphereSobolevWeight m n d) :=
      mul_le_mul_of_nonneg_left (hpow_ge.trans hw) (by positivity)
    _ = C * (2 : ℝ) ^ m * (1 / ((d : ℝ) + 1) ^ 2) * sphereSobolevWeight m n d := by ring

private def basisHarmonicCont (n : ℕ) (idx : SphereHarmonicIdx n) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) idx.1 :=
  ⟨(MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx).choose,
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx).choose_spec.1⟩

private lemma toLp_basisHarmonicCont (n : ℕ) (idx : SphereHarmonicIdx n) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (basisHarmonicCont n idx).val =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1)) idx :=
  (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx).choose_spec.2

private def degreeProjHarmonic (n d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d :=
  ∑ j : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
    sphereHarmonicCoeff n f ⟨d, j⟩ • basisHarmonicCont n ⟨d, j⟩

private lemma toLp_degreeProjHarmonic (n d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (degreeProjHarmonic n d f).val =
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        sphereHarmonicCoeff n f ⟨d, j⟩ •
          MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1)) ⟨d, j⟩ := by
  simp only [degreeProjHarmonic, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
    toLp_basisHarmonicCont]

private lemma norm_sum_orthonormal_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (hv : Orthonormal ℝ v) (c : ι → ℝ) :
    ‖∑ j : ι, c j • v j‖ ^ 2 = ∑ j : ι, (c j) ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  have hterm (k : ι) : ⟪c j • v j, c k • v k⟫ = if j = k then (c j) ^ 2 else 0 := by
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    by_cases hjk : j = k
    · subst hjk; rw [real_inner_self_eq_norm_sq, hv.1 j, one_pow, mul_one, ← sq]; simp
    · rw [hv.2 hjk, mul_zero, mul_zero]; simp [hjk]
  simp_rw [hterm]; simp

private lemma norm_toLp_degreeProjHarmonic_sq (n d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (degreeProjHarmonic n d f).val‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        (sphereHarmonicCoeff n f ⟨d, j⟩) ^ 2 := by
  rw [toLp_degreeProjHarmonic]
  exact norm_sum_orthonormal_sq
    (fun j ↦ MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1)) ⟨d, j⟩)
    ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))).orthonormal.comp
      (fun j ↦ ⟨d, j⟩) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    (fun j ↦ sphereHarmonicCoeff n f ⟨d, j⟩)

private lemma norm_toLp_sq_eq_integral {n : ℕ}
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) [IsFiniteMeasure μ]
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ Y‖ ^ 2 = ∫ x, (Y x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Y.coeFn_toLp (p := 2) (𝕜 := ℝ) μ] with x hx
  change RCLike.re ⟪(ContinuousMap.toLp 2 μ ℝ Y) x, (ContinuousMap.toLp 2 μ ℝ Y) x⟫ = (Y x) ^ 2
  rw [hx]; simp [sq]

private lemma norm_toLp_uniform_eq_div_sqrt_vol (n : ℕ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) :
    ‖ContinuousMap.toLp 2
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))) ℝ Y‖ =
      ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ Y‖ /
        Real.sqrt (TauCeti.roundSphereVolume n) := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  let ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))
  have hvol_pos := TauCeti.roundSphereVolume_pos n
  have hsq : ‖ContinuousMap.toLp 2 ν ℝ Y‖ ^ 2 =
      (‖ContinuousMap.toLp 2 σ_n ℝ Y‖ / Real.sqrt (TauCeti.roundSphereVolume n)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hvol_pos.le,
      norm_toLp_sq_eq_integral ν Y, norm_toLp_sq_eq_integral σ_n Y]
    dsimp only [σ_n]
    rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure n, integral_smul_measure,
      ENNReal.toReal_ofReal hvol_pos.le, smul_eq_mul, mul_div_cancel_left₀ _ hvol_pos.ne']
  nlinarith [norm_nonneg (ContinuousMap.toLp 2 ν ℝ Y),
    div_nonneg (norm_nonneg (ContinuousMap.toLp 2 σ_n ℝ Y))
      (Real.sqrt_nonneg (TauCeti.roundSphereVolume n))]

private lemma norm_degreeProjHarmonic_le (n d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ‖(degreeProjHarmonic n d f).val‖ ≤
      Real.sqrt ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
        TauCeti.roundSphereVolume n) *
        Real.sqrt (∑ j : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
          (sphereHarmonicCoeff n f ⟨d, j⟩) ^ 2) := by
  have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp d (degreeProjHarmonic n d f)
  rw [norm_toLp_uniform_eq_div_sqrt_vol,
    ← Real.sqrt_sq (norm_nonneg (ContinuousMap.toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
      (degreeProjHarmonic n d f).val)),
    norm_toLp_degreeProjHarmonic_sq n d f] at hnik
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  exact hnik.trans_eq (by ring)

private lemma summable_degree_energy (s n : ℕ) (u : SphereSobolevH s n) :
    Summable (fun d : ℕ ↦
      sphereSobolevWeight s n d *
        ∑ j : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
          (sphereHarmonicCoeff n u.toLp ⟨d, j⟩) ^ 2) :=
  (u.summable_weight.sigma' fun _ ↦ (hasSum_fintype _).summable).congr fun d ↦ by
    rw [tsum_fintype, Finset.mul_sum]

private lemma tsum_degree_energy_eq_norm_sq (s n : ℕ) (u : SphereSobolevH s n) :
    (∑' d : ℕ, sphereSobolevWeight s n d *
        ∑ j : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
          (sphereHarmonicCoeff n u.toLp ⟨d, j⟩) ^ 2) = ‖u‖ ^ 2 := by
  rw [norm_sq_eq, u.summable_weight.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr fun d ↦ by rw [tsum_fintype, Finset.mul_sum]

private lemma sum_weighted_degreeProj_le {n : ℕ} (k : ℕ) (w : ℕ → ℝ) (F : Finset ℕ)
    (hw : ∀ d ∈ F, 0 < w d) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (h1 : ∑ d ∈ F,
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d + k)) : ℝ) /
          w d ≤ C₁)
    (h2 : ∑ d ∈ F, w d * ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + k))),
        (sphereHarmonicCoeff n f ⟨d + k, j⟩) ^ 2 ≤ C₂) :
    ∑ d ∈ F, ‖(degreeProjHarmonic n (d + k) f).val‖ ≤
      Real.sqrt (C₁ / TauCeti.roundSphereVolume n) * Real.sqrt C₂ := by
  have hvol_pos := TauCeti.roundSphereVolume_pos n
  let α : ℕ → ℝ := fun d ↦
    Real.sqrt ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d + k)) : ℝ) /
      (TauCeti.roundSphereVolume n * w d))
  let β : ℕ → ℝ := fun d ↦
    Real.sqrt (w d * ∑ j : Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + k))),
      (sphereHarmonicCoeff n f ⟨d + k, j⟩) ^ 2)
  have hstep : ∑ d ∈ F, ‖(degreeProjHarmonic n (d + k) f).val‖ ≤ ∑ d ∈ F, α d * β d := by
    refine Finset.sum_le_sum fun d hd ↦ (norm_degreeProjHarmonic_le n (d + k) f).trans_eq ?_
    dsimp [α, β]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hvol_pos.le (hw d hd).le))]
    congr 1; field_simp [hvol_pos.ne', (hw d hd).ne']
  have hα_sq : ∑ d ∈ F, (α d) ^ 2 ≤ C₁ / TauCeti.roundSphereVolume n := by
    have heq : ∑ d ∈ F, (α d) ^ 2 =
        (∑ d ∈ F,
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d + k)) : ℝ) /
            w d) / TauCeti.roundSphereVolume n := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun d hd ↦ ?_; dsimp [α]
      rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hvol_pos.le (hw d hd).le))]
      field_simp [hvol_pos.ne', (hw d hd).ne']
    rw [heq]; exact div_le_div_of_nonneg_right h1 hvol_pos.le
  have hβ_sq : ∑ d ∈ F, (β d) ^ 2 ≤ C₂ :=
    (Finset.sum_congr rfl fun d hd ↦ Real.sq_sqrt (mul_nonneg (hw d hd).le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_le h2
  have hsq : (∑ d ∈ F, ‖(degreeProjHarmonic n (d + k) f).val‖) ^ 2 ≤
      (Real.sqrt (C₁ / TauCeti.roundSphereVolume n) * Real.sqrt C₂) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hC₁ hvol_pos.le), Real.sq_sqrt hC₂]
    exact ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hstep 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq F α β)).trans
      (mul_le_mul hα_sq hβ_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (div_nonneg hC₁ hvol_pos.le))
  nlinarith [Finset.sum_nonneg (s := F) fun d _ ↦ norm_nonneg (degreeProjHarmonic n (d + k) f).val,
    mul_nonneg (Real.sqrt_nonneg (C₁ / TauCeti.roundSphereVolume n)) (Real.sqrt_nonneg C₂)]

private lemma sum_norm_degreeProjHarmonic_le {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    (u : SphereSobolevH m n) (F : Finset ℕ) :
    ∑ d ∈ F, ‖(degreeProjHarmonic n d u.toLp).val‖ ≤
      Real.sqrt ((∑' d : ℕ,
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
          sphereSobolevWeight m n d) / TauCeti.roundSphereVolume n) * ‖u‖ := by
  have h := sum_weighted_degreeProj_le 0 (sphereSobolevWeight m n) F
    (fun d _ ↦ sphereSobolevWeight_pos m n d) _ (‖u‖ ^ 2)
    (tsum_nonneg fun d ↦ div_nonneg (Nat.cast_nonneg _) (sphereSobolevWeight_pos m n d).le)
    (sq_nonneg _) u.toLp
    ((summable_finrank_div_sphereSobolevWeight hn hnm).sum_le_tsum F fun d _ ↦
      div_nonneg (Nat.cast_nonneg _) (sphereSobolevWeight_pos m n d).le)
    (by rw [← tsum_degree_energy_eq_norm_sq m n u]
        exact (summable_degree_energy m n u).sum_le_tsum F fun d _ ↦
          mul_nonneg (sphereSobolevWeight_pos m n d).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  simpa [Real.sqrt_sq (norm_nonneg u)] using h

private lemma summable_norm_degreeProjHarmonic {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    (u : SphereSobolevH m n) :
    Summable (fun d : ℕ ↦ ‖(degreeProjHarmonic n d u.toLp).val‖) :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_norm_degreeProjHarmonic_le hn hnm u)

private lemma norm_tsum_degreeProjHarmonic_le {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    (u : SphereSobolevH m n) :
    ‖∑' d : ℕ, (degreeProjHarmonic n d u.toLp).val‖ ≤
      Real.sqrt ((∑' d : ℕ,
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
          sphereSobolevWeight m n d) / TauCeti.roundSphereVolume n) * ‖u‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_degreeProjHarmonic hn hnm u)).trans
    ((summable_norm_degreeProjHarmonic hn hnm u).tsum_le_of_sum_le
      (sum_norm_degreeProjHarmonic_le hn hnm u))

/-- **Supercritical Sobolev embedding** `H^m(Sⁿ) →L[ℝ] C(Sⁿ, ℝ)` for `2 ≤ n` and `n < 2 * m`,
defined as the uniformly convergent spherical harmonic series `∑' d, degreeProjHarmonic n d u`. -/
def toContinuous {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m) :
    SphereSobolevH m n →L[ℝ] C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑' d : ℕ, (degreeProjHarmonic n d u.toLp).val
      map_add' := fun u v ↦ by
        rw [← ((summable_norm_degreeProjHarmonic hn hnm u).of_norm).tsum_add
          ((summable_norm_degreeProjHarmonic hn hnm v).of_norm)]
        refine tsum_congr fun d ↦ ?_; ext x
        simp only [degreeProjHarmonic, SphereSobolevH.add_toLp, sphereHarmonicCoeff_add,
          Submodule.coe_sum, Submodule.coe_smul_of_tower, add_apply,
          sum_apply, smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply,
          ← ((summable_norm_degreeProjHarmonic hn hnm u).of_norm).tsum_const_smul]
        refine tsum_congr fun d ↦ ?_; ext x
        simp only [degreeProjHarmonic, SphereSobolevH.smul_toLp, sphereHarmonicCoeff_smul,
          Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_apply,
          sum_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
    (Real.sqrt ((∑' d : ℕ,
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
          sphereSobolevWeight m n d) / TauCeti.roundSphereVolume n))
    (fun u ↦ norm_tsum_degreeProjHarmonic_le hn hnm u)

private lemma toLp_toContinuous {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    (u : SphereSobolevH m n) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (toContinuous hn hnm u) = u.toLp := by
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hlp_hasSum : HasSum (fun d : ℕ ↦
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        sphereHarmonicCoeff n u.toLp ⟨d, j⟩ • b ⟨d, j⟩)
      (ContinuousMap.toLp 2 σ_n ℝ (toContinuous hn hnm u)) :=
    (((summable_norm_degreeProjHarmonic hn hnm u).of_norm.hasSum).map
      (ContinuousMap.toLp 2 σ_n ℝ) (ContinuousMap.toLp 2 σ_n ℝ).continuous).congr_fun
      fun d ↦ (toLp_degreeProjHarmonic n d u.toLp).symm
  have hrepr : HasSum (fun d : ℕ ↦
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        sphereHarmonicCoeff n u.toLp ⟨d, j⟩ • b ⟨d, j⟩) u.toLp := by
    simpa only [sphereHarmonicCoeff_def] using (b.hasSum_repr u.toLp).sigma fun _ ↦ hasSum_fintype _
  exact hlp_hasSum.unique hrepr

/-- The continuous representative `toContinuous hn hnm u` agrees almost everywhere with `u.toLp`. -/
theorem toContinuous_ae_eq {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m) (u : SphereSobolevH m n) :
    (toContinuous hn hnm u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere]
      (u.toLp : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) := by
  rw [← toLp_toContinuous hn hnm u]
  exact ((toContinuous hn hnm u).coeFn_toLp (p := 2) (𝕜 := ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere).symm

/-- `toContinuous` recovers any continuous function whose `toLp` image equals `u.toLp`. -/
theorem toContinuous_eq_of_toLp_eq {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    {u : SphereSobolevH m n} {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)}
    (hf : u.toLp =
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ f) :
    toContinuous hn hnm u = f := by
  open MvPolynomial in
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
    ((toLp_toContinuous hn hnm u).trans hf)

/-- `toContinuous` recovers constant functions everywhere on `Sⁿ`. -/
@[simp] theorem toContinuous_ofConst {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m) (c : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    toContinuous hn hnm (ofConst m n c) x = c := by
  have heq : toContinuous hn hnm (ofConst m n c) = ContinuousMap.const _ c :=
    toContinuous_eq_of_toLp_eq hn hnm (toLp_ofConst m n c)
  simp [heq]

/-- `toContinuous` recovers smooth (`C^∞`) functions everywhere on `Sⁿ`. -/
@[simp] theorem toContinuous_ofSmooth {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    toContinuous hn hnm (ofSmooth m n hv) x = v x := by
  have heq : toContinuous hn hnm (ofSmooth m n hv) = ⟨v, hv.continuous⟩ :=
    toContinuous_eq_of_toLp_eq hn hnm (toLp_ofSmooth m n hv)
  simp [heq]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Rellich–Kondrachov compactness** `H^m(Sⁿ) ↪ C(Sⁿ, ℝ)`: any norm-bounded sequence converging
coordinatewise in `SphereSobolevH m n` converges uniformly in `C(Sⁿ, ℝ)`. -/
theorem tendsto_toContinuous_of_weak_tendsto {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m) {M : ℝ}
    {u : ℕ → SphereSobolevH m n} {u_lim : SphereSobolevH m n}
    (hu : ∀ k : ℕ, ‖u k‖ ≤ M)
    (hc_tend : ∀ idx : SphereHarmonicIdx n,
      Tendsto (fun k ↦ sphereHarmonicCoeff n (u k).toLp idx) atTop
        (𝓝 (sphereHarmonicCoeff n u_lim.toLp idx))) :
    Tendsto (fun k ↦ toContinuous hn hnm (u k)) atTop (𝓝 (toContinuous hn hnm u_lim)) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (u 0)) (hu 0)
  have hvol_pos := TauCeti.roundSphereVolume_pos n
  let a : ℕ → ℝ := fun d ↦
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
      sphereSobolevWeight m n d
  have ha_summ := summable_finrank_div_sphereSobolevWeight hn hnm
  let B : ℝ := M + ‖u_lim‖ + 1
  have hB_pos : 0 < B := by positivity
  have hdiff_norm (k : ℕ) : ‖u k - u_lim‖ ≤ B := by
    have hk := hu k; have hsub := norm_sub_le (u k) u_lim; dsimp [B]; linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := (ε / (2 * B)) ^ 2 * TauCeti.roundSphereVolume n
  have hη : 0 < η := by positivity
  have htail_tend : Tendsto (fun D : ℕ ↦ ∑' d : ℕ, a (d + D)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun D : ℕ ↦ ∑ d ∈ Finset.range D, a d) atTop (𝓝 (∑' d : ℕ, a d)) :=
      (hasSum_iff_tendsto_nat_of_nonneg
        (fun d ↦ div_nonneg (Nat.cast_nonneg _) (sphereSobolevWeight_pos m n d).le)
        (∑' d, a d)).mp ha_summ.hasSum
    have heq (D : ℕ) : (∑' d : ℕ, a (d + D)) = (∑' d : ℕ, a d) - ∑ d ∈ Finset.range D, a d :=
      eq_sub_of_add_eq (ha_summ.sum_add_tsum_nat_add D |>.symm.trans (add_comm _ _) |>.symm)
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := ∑' d : ℕ, a d)).sub hnat
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp htail_tend) η hη
  have htail_lt : ∑' d : ℕ, a (d + D) < η := by
    have h0 := hD D le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun d ↦
      div_nonneg (Nat.cast_nonneg _) (sphereSobolevWeight_pos m n (d + D)).le)] at h0
    exact h0
  have hhead_tend : Tendsto (fun k ↦ ∑ d ∈ Finset.range D,
      ‖(degreeProjHarmonic n d (u k - u_lim).toLp).val‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.range D, (0 : ℝ) by simp]
    refine tendsto_finset_sum_real (Finset.range D) _ _ fun d _ ↦ ?_
    have hsq_tend : Tendsto (fun k ↦ ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        (sphereHarmonicCoeff n (u k - u_lim).toLp ⟨d, j⟩) ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)), (0 : ℝ) by simp]
      refine tendsto_finset_sum_real Finset.univ _ _ fun j _ ↦ ?_
      have hc : Tendsto (fun k ↦ sphereHarmonicCoeff n (u k - u_lim).toLp ⟨d, j⟩) atTop (𝓝 0) := by
        simpa [SphereSobolevH.sub_toLp, sphereHarmonicCoeff_sub] using
          (hc_tend ⟨d, j⟩).sub_const (sphereHarmonicCoeff n u_lim.toLp ⟨d, j⟩)
      simpa using hc.pow 2
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_degreeProjHarmonic_le n d (u k - u_lim).toLp)
      (by simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend).const_mul _)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  let w : SphereSobolevH m n := u k - u_lim
  have hsplit : ∑' d : ℕ, ‖(degreeProjHarmonic n d w.toLp).val‖ =
      (∑ d ∈ Finset.range D, ‖(degreeProjHarmonic n d w.toLp).val‖) +
      ∑' d : ℕ, ‖(degreeProjHarmonic n (d + D) w.toLp).val‖ :=
    ((summable_norm_degreeProjHarmonic hn hnm w).sum_add_tsum_nat_add D).symm
  have hhead_lt : ∑ d ∈ Finset.range D, ‖(degreeProjHarmonic n d w.toLp).val‖ < ε / 2 := by
    have h0 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h0
    exact h0
  have htail_bound : ∑' d : ℕ, ‖(degreeProjHarmonic n (d + D) w.toLp).val‖ ≤
      Real.sqrt ((∑' d : ℕ, a (d + D)) / TauCeti.roundSphereVolume n) * ‖w‖ := by
    refine ((summable_nat_add_iff D).mpr
      (summable_norm_degreeProjHarmonic hn hnm w)).tsum_le_of_sum_le fun F ↦ ?_
    have hshift_le : (∑' d : ℕ, sphereSobolevWeight m n (d + D) *
          ∑ j : Fin (Module.finrank ℝ
              (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + D))),
            (sphereHarmonicCoeff n w.toLp ⟨d + D, j⟩) ^ 2) ≤ ‖w‖ ^ 2 := by
      rw [← tsum_degree_energy_eq_norm_sq m n w]
      have heq := (summable_degree_energy m n w).sum_add_tsum_nat_add D
      have hhead0 : 0 ≤ ∑ d ∈ Finset.range D, sphereSobolevWeight m n d *
          ∑ j : Fin (Module.finrank ℝ
              (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
            (sphereHarmonicCoeff n w.toLp ⟨d, j⟩) ^ 2 :=
        Finset.sum_nonneg fun d _ ↦ mul_nonneg (sphereSobolevWeight_pos m n d).le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have h := sum_weighted_degreeProj_le D (fun d ↦ sphereSobolevWeight m n (d + D)) F
      (fun d _ ↦ sphereSobolevWeight_pos m n (d + D)) (∑' d : ℕ, a (d + D)) (‖w‖ ^ 2)
      (tsum_nonneg fun d ↦
        div_nonneg (Nat.cast_nonneg _) (sphereSobolevWeight_pos m n (d + D)).le)
      (sq_nonneg _) w.toLp
      (((summable_nat_add_iff D).mpr ha_summ).sum_le_tsum F fun d _ ↦
        div_nonneg (Nat.cast_nonneg _) (sphereSobolevWeight_pos m n (d + D)).le)
      ((((summable_nat_add_iff D).mpr (summable_degree_energy m n w)).sum_le_tsum F fun d _ ↦
        mul_nonneg (sphereSobolevWeight_pos m n (d + D)).le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hshift_le)
    rwa [Real.sqrt_sq (norm_nonneg w)] at h
  have htail_lt2 :
      Real.sqrt ((∑' d : ℕ, a (d + D)) / TauCeti.roundSphereVolume n) * ‖w‖ < ε / 2 := by
    have hsqrt_lt : Real.sqrt ((∑' d : ℕ, a (d + D)) / TauCeti.roundSphereVolume n) <
        ε / (2 * B) := by
      calc Real.sqrt ((∑' d : ℕ, a (d + D)) / TauCeti.roundSphereVolume n)
        _ < Real.sqrt ((ε / (2 * B)) ^ 2) := Real.sqrt_lt_sqrt (div_nonneg (tsum_nonneg fun d ↦
            div_nonneg (Nat.cast_nonneg _) (sphereSobolevWeight_pos m n (d + D)).le) hvol_pos.le)
            ((div_lt_iff₀ hvol_pos).mpr htail_lt)
        _ = ε / (2 * B) := Real.sqrt_sq (by positivity)
    calc Real.sqrt ((∑' d : ℕ, a (d + D)) / TauCeti.roundSphereVolume n) * ‖w‖
      _ ≤ Real.sqrt ((∑' d : ℕ, a (d + D)) / TauCeti.roundSphereVolume n) * B :=
        mul_le_mul_of_nonneg_left (hdiff_norm k) (Real.sqrt_nonneg _)
      _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_right hsqrt_lt hB_pos
      _ = ε / 2 := by field_simp [hB_pos.ne']
  exact (norm_tsum_le_tsum_norm (summable_norm_degreeProjHarmonic hn hnm w)).trans_lt (by linarith)

/-! ### Section 2: Exact telescoping identity and Hang (2007) Corollary 3.1 -/

/-- Exact telescoping term
`T_n(d) = 2 * ((d + n - 2)! / ((n - 1)! * (d - 1)!)) * (Γ(d - 1/2) / Γ(d + n - 1/2))`
whose first difference equals `(dim H_d(Sⁿ)) / gjmsSpectralWeight m n d` when `2 * m = n + 1`. -/
def hangTelescope (n d : ℕ) : ℝ :=
  2 * ((Nat.factorial (d + n - 2) : ℝ) /
      ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - 1) : ℝ))) *
    (Real.Gamma ((d : ℝ) - 1 / 2) / Real.Gamma ((d : ℝ) + (n : ℝ) - 1 / 2))

theorem hangTelescope_def (n d : ℕ) :
    hangTelescope n d =
      2 * ((Nat.factorial (d + n - 2) : ℝ) /
          ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - 1) : ℝ))) *
        (Real.Gamma ((d : ℝ) - 1 / 2) / Real.Gamma ((d : ℝ) + (n : ℝ) - 1 / 2)) := by rfl

private lemma finrank_harmonicSubmodule_eq_factorial {n d : ℕ} (hn : 2 ≤ n) :
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) =
      (2 * (d : ℝ) + (n : ℝ) - 1) * (Nat.factorial (d + n - 2) : ℝ) /
        ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial d : ℝ)) := by
  have hdim_nat := MvPolynomial.finrank_harmonicSubmodule_fin_succ hn d
  have hch_mul := Nat.choose_mul_factorial_mul_factorial (show d ≤ d + n - 2 by omega)
  rw [show d + n - 2 - d = n - 2 by omega] at hch_mul
  have hn1_fact : (n - 1) * Nat.factorial (n - 2) = Nat.factorial (n - 1) := by
    simpa [show n - 1 - 1 = n - 2 by omega] using Nat.mul_factorial_pred (show n - 1 ≠ 0 by omega)
  have hnat_id : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) *
      (Nat.factorial (n - 1) * Nat.factorial d) = (2 * d + n - 1) * Nat.factorial (d + n - 2) := by
    calc Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) *
          (Nat.factorial (n - 1) * Nat.factorial d)
      _ = ((n - 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d)) *
            (Nat.factorial d * Nat.factorial (n - 2)) := by rw [← hn1_fact]; ring
      _ = (2 * d + n - 1) * ((d + n - 2).choose d * Nat.factorial d * Nat.factorial (n - 2)) := by
          rw [hdim_nat]; ring
      _ = (2 * d + n - 1) * Nat.factorial (d + n - 2) := by rw [hch_mul]
  have hreal_id : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) *
      ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial d : ℝ)) =
      ((2 * d + n - 1 : ℕ) : ℝ) * (Nat.factorial (d + n - 2) : ℝ) := by exact_mod_cast hnat_id
  have hcast : ((2 * d + n - 1 : ℕ) : ℝ) = 2 * (d : ℝ) + (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * d + n)]; push_cast; ring
  rw [eq_div_iff (by positivity), ← hcast]; exact hreal_id

/-- Exact positivity of `gjmsSpectralWeight m n d` for `d ≥ 1` in the critical odd-dimensional
case `2 * m = n + 1`. -/
theorem gjmsSpectralWeight_pos_of_two_mul_eq_succ {m n d : ℕ} (hodd : Odd n)
    (hm : 2 * m = n + 1) (hd : 1 ≤ d) : 0 < gjmsSpectralWeight m n d := by
  rw [gjmsSpectralWeight_eq_gjmsEigenvalue m hodd d, TauCeti.Sobolev.gjmsEigenvalue_def]
  have hm2 : (2 : ℝ) * (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hm
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Exact negativity of `gjmsSpectralWeight m n 0` in the critical odd-dimensional case
`2 * m = n + 1`. -/
theorem gjmsSpectralWeight_zero_neg_of_two_mul_eq_succ {m n : ℕ} (hodd : Odd n)
    (hm : 2 * m = n + 1) : gjmsSpectralWeight m n 0 < 0 := by
  rw [gjmsSpectralWeight_eq_gjmsEigenvalue m hodd 0, TauCeti.Sobolev.gjmsEigenvalue_def]
  have hm2 : (2 : ℝ) * (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hm
  simp only [Nat.cast_zero, zero_add]
  rw [show (n : ℝ) / 2 - (m : ℝ) = -(1 / 2 : ℝ) by linarith]
  have h1 := Real.Gamma_add_one (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h1
  have hpos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  exact div_neg_of_pos_of_neg
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by nlinarith)

/-- Telescoping difference identity for `hangTelescope`:
`hangTelescope n d - hangTelescope n (d + 1) = (dim H_d(Sⁿ)) / gjmsSpectralWeight m n d`
for every `d ≥ 1` when `n ≥ 3` is odd and `2 * m = n + 1`. -/
theorem hangTelescope_sub_succ {m n d : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    (hd : 1 ≤ d) :
    hangTelescope n d - hangTelescope n (d + 1) =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
        gjmsSpectralWeight m n d := by
  rw [hangTelescope_def, hangTelescope_def,
    finrank_harmonicSubmodule_eq_factorial (by omega : 2 ≤ n),
    gjmsSpectralWeight_eq_gjmsEigenvalue m hodd d, TauCeti.Sobolev.gjmsEigenvalue_def]
  have hm2 : (2 : ℝ) * (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hm
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdn_fact : (Nat.factorial (d + 1 + n - 2) : ℝ) =
      ((d : ℝ) + (n : ℝ) - 1) * (Nat.factorial (d + n - 2) : ℝ) := by
    rw [show d + 1 + n - 2 = (d + n - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show ((d + n - 2) + 1 : ℕ) = d + n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ d + n)]
    push_cast; ring
  have hd_fact : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    have hreal : ((d * Nat.factorial (d - 1) : ℕ) : ℝ) = (Nat.factorial d : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : d ≠ 0)
    simpa [Nat.cast_mul] using hreal.symm
  have hg_num : Real.Gamma (((d + 1 : ℕ) : ℝ) - 1 / 2) =
      ((d : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) - 1 / 2) := by
    rw [show ((d + 1 : ℕ) : ℝ) - 1 / 2 = ((d : ℝ) - 1 / 2) + 1 by push_cast; ring]
    exact Real.Gamma_add_one (by linarith)
  have hg_den : Real.Gamma (((d + 1 : ℕ) : ℝ) + (n : ℝ) - 1 / 2) =
      ((d : ℝ) + (n : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) + (n : ℝ) - 1 / 2) := by
    rw [show ((d + 1 : ℕ) : ℝ) + (n : ℝ) - 1 / 2 = ((d : ℝ) + (n : ℝ) - 1 / 2) + 1 by
      push_cast; ring]
    exact Real.Gamma_add_one (by linarith)
  have hg_gjms_top : Real.Gamma ((d : ℝ) + (n : ℝ) / 2 + (m : ℝ)) =
      ((d : ℝ) + (n : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) + (n : ℝ) - 1 / 2) := by
    rw [show (d : ℝ) + (n : ℝ) / 2 + (m : ℝ) = ((d : ℝ) + (n : ℝ) - 1 / 2) + 1 by linarith]
    exact Real.Gamma_add_one (by linarith)
  rw [show d + 1 - 1 = d by omega, hdn_fact, hd_fact, hg_num, hg_den, hg_gjms_top,
    show (d : ℝ) + (n : ℝ) / 2 - (m : ℝ) = (d : ℝ) - 1 / 2 by linarith]
  set C : ℝ := ((Nat.factorial (d + n - 2) : ℝ) /
      ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - 1) : ℝ))) *
    (Real.Gamma ((d : ℝ) - 1 / 2) / Real.Gamma ((d : ℝ) + (n : ℝ) - 1 / 2))
  have hterm1 : 2 * ((Nat.factorial (d + n - 2) : ℝ) /
        ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - 1) : ℝ))) *
      (Real.Gamma ((d : ℝ) - 1 / 2) / Real.Gamma ((d : ℝ) + (n : ℝ) - 1 / 2)) = 2 * C := by
    dsimp [C]; ring
  have hterm2 : 2 * (((d : ℝ) + (n : ℝ) - 1) * (Nat.factorial (d + n - 2) : ℝ) /
        ((Nat.factorial (n - 1) : ℝ) * ((d : ℝ) * (Nat.factorial (d - 1) : ℝ)))) *
      (((d : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) - 1 / 2) /
        (((d : ℝ) + (n : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) + (n : ℝ) - 1 / 2))) =
      (2 * ((d : ℝ) + (n : ℝ) - 1) * ((d : ℝ) - 1 / 2) /
        ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 1 / 2))) * C := by
    dsimp [C]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hrhs : (2 * (d : ℝ) + (n : ℝ) - 1) * (Nat.factorial (d + n - 2) : ℝ) /
        ((Nat.factorial (n - 1) : ℝ) * ((d : ℝ) * (Nat.factorial (d - 1) : ℝ))) /
      (((d : ℝ) + (n : ℝ) - 1 / 2) * Real.Gamma ((d : ℝ) + (n : ℝ) - 1 / 2) /
        Real.Gamma ((d : ℝ) - 1 / 2)) =
      ((2 * (d : ℝ) + (n : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) + (n : ℝ) - 1 / 2))) * C := by
    dsimp [C]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  rw [hterm1, hterm2, hrhs, ← sub_mul]; congr 1
  have hden : (d : ℝ) * ((d : ℝ) + (n : ℝ) - 1 / 2) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  apply mul_right_cancel₀ hden
  rw [sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]; ring

/-- Initial value of `hangTelescope`: `hangTelescope n 1 = -(gjmsSpectralWeight m n 0)⁻¹`
when `n ≥ 3` is odd and `2 * m = n + 1`. -/
theorem hangTelescope_one {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1) :
    hangTelescope n 1 = -(gjmsSpectralWeight m n 0)⁻¹ := by
  rw [hangTelescope_def, gjmsSpectralWeight_eq_gjmsEigenvalue m hodd 0,
    TauCeti.Sobolev.gjmsEigenvalue_def]
  have hm2 : (2 : ℝ) * (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hm
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hg_neg_half := Real.Gamma_add_one (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
  rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by ring] at hg_neg_half
  have hg2_pos : 0 < Real.Gamma (1 + (n : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  simp only [Nat.cast_zero, Nat.cast_one, zero_add]
  rw [show 1 + n - 2 = n - 1 by omega, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_self (by positivity : (Nat.factorial (n - 1) : ℝ) ≠ 0), mul_one,
    show (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) by ring, hg_neg_half,
    show (n : ℝ) / 2 + (m : ℝ) = 1 + (n : ℝ) - 1 / 2 by linarith,
    show (n : ℝ) / 2 - (m : ℝ) = -(1 / 2 : ℝ) by linarith]
  field_simp [hg2_pos.ne']

/-- Convergence `hangTelescope n d → 0` as `d → ∞` for `n ≥ 2`. -/
theorem tendsto_hangTelescope_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (hangTelescope n) atTop (𝓝 0) := by
  have hbound (d : ℕ) (hd : 1 ≤ d) :
      0 ≤ hangTelescope n d ∧ hangTelescope n d ≤ 2 / ((d : ℝ) - 1 / 2) := by
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hgamma_ratio : ∀ k : ℕ, Real.Gamma ((d : ℝ) + (k : ℝ) - 1 / 2) =
        (∏ j ∈ Finset.range k, ((d : ℝ) + (j : ℝ) - 1 / 2)) * Real.Gamma ((d : ℝ) - 1 / 2) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, mul_right_comm, ← ih,
          show (d : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 / 2 = ((d : ℝ) + (k : ℝ) - 1 / 2) + 1 by
            push_cast; ring,
          Real.Gamma_add_one
            (by linarith [Nat.cast_nonneg (α := ℝ) k] : (d : ℝ) + (k : ℝ) - 1 / 2 ≠ 0),
          mul_comm]
    have hfact_ratio : ∀ k : ℕ, (Nat.factorial (d - 1 + k) : ℝ) =
        (∏ j ∈ Finset.range k, ((d : ℝ) + (j : ℝ))) * (Nat.factorial (d - 1) : ℝ) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ,
          show d - 1 + k + 1 = d + k by omega]; push_cast; ring
    have hg_ne := (Real.Gamma_pos_of_pos (by linarith : 0 < (d : ℝ) - 1 / 2)).ne'
    have hFd_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 := by positivity
    have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.range n, ((d : ℝ) + (j : ℝ) - 1 / 2) :=
      Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hsimp : hangTelescope n d = (2 / (Nat.factorial (n - 1) : ℝ)) *
        ((∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ))) /
          (∏ j ∈ Finset.range n, ((d : ℝ) + (j : ℝ) - 1 / 2))) := by
      rw [hangTelescope_def, show d + n - 2 = d - 1 + (n - 1) by omega,
        hfact_ratio (n - 1), hgamma_ratio n]
      have h1 : ((∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ))) *
            (Nat.factorial (d - 1) : ℝ)) /
            ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - 1) : ℝ)) =
          (∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ))) / (Nat.factorial (n - 1) : ℝ) :=
        mul_div_mul_right _ _ hFd_ne
      have h2 : Real.Gamma ((d : ℝ) - 1 / 2) /
            ((∏ j ∈ Finset.range n, ((d : ℝ) + (j : ℝ) - 1 / 2)) *
              Real.Gamma ((d : ℝ) - 1 / 2)) =
          1 / (∏ j ∈ Finset.range n, ((d : ℝ) + (j : ℝ) - 1 / 2)) := by
        simpa [one_mul] using
          mul_div_mul_right (1 : ℝ) (∏ j ∈ Finset.range n, ((d : ℝ) + (j : ℝ) - 1 / 2)) hg_ne
      rw [h1, h2]; ring
    have hnum_nn : 0 ≤ ∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ by have := Nat.cast_nonneg (α := ℝ) j; linarith
    refine ⟨by rw [hsimp]; exact mul_nonneg (by positivity) (div_nonneg hnum_nn hprod_pos.le), ?_⟩
    have hprod_split : ∏ j ∈ Finset.range n, ((d : ℝ) + (j : ℝ) - 1 / 2) =
        ((d : ℝ) - 1 / 2) * ∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ) + 1 / 2) := by
      rw [show n = (n - 1) + 1 by omega, Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring
    have hprod_le : ∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ)) ≤
        ∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ) + 1 / 2) :=
      Finset.prod_le_prod₀ (fun j _ ↦ by have := Nat.cast_nonneg (α := ℝ) j; linarith)
        (fun _ _ ↦ by linarith)
    have hprod_pos' : 0 < ∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ) + 1 / 2) :=
      Finset.prod_pos fun j _ ↦ by have := Nat.cast_nonneg (α := ℝ) j; linarith
    rw [hsimp, hprod_split]
    have hdiv_le : (∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ))) /
        (((d : ℝ) - 1 / 2) * ∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ) + 1 / 2)) ≤
        1 / ((d : ℝ) - 1 / 2) := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) hprod_pos') (by linarith)]; nlinarith
    have htwo_le : 2 / (Nat.factorial (n - 1) : ℝ) ≤ 2 :=
      div_le_self (by norm_num) (by exact_mod_cast Nat.factorial_pos (n - 1))
    calc (2 / (Nat.factorial (n - 1) : ℝ)) *
          ((∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ))) /
            (((d : ℝ) - 1 / 2) * ∏ j ∈ Finset.range (n - 1), ((d : ℝ) + (j : ℝ) + 1 / 2)))
      _ ≤ 2 * (1 / ((d : ℝ) - 1 / 2)) := mul_le_mul htwo_le hdiv_le
          (div_nonneg hnum_nn (mul_pos (by linarith) hprod_pos').le) (by norm_num)
      _ = 2 / ((d : ℝ) - 1 / 2) := by ring
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ (hbound d hd).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ (hbound d hd).2⟩) ?_
  simpa [sub_eq_add_neg] using tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) (a := (2 : ℝ))

private lemma hasSum_tailTrace {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1) :
    HasSum (fun d : ℕ ↦ if d = 0 then (0 : ℝ) else
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
        gjmsSpectralWeight m n d) (-(gjmsSpectralWeight m n 0)⁻¹) := by
  let f : ℕ → ℝ := fun d ↦ if d = 0 then 0 else
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
      gjmsSpectralWeight m n d
  have hf_nonneg (d : ℕ) : 0 ≤ f d := by
    dsimp [f]; split_ifs with hd
    · exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _)
        (gjmsSpectralWeight_pos_of_two_mul_eq_succ hodd hm (Nat.pos_of_ne_zero hd)).le
  have hpartial (N : ℕ) : ∑ d ∈ Finset.range (N + 1), f d =
      hangTelescope n 1 - hangTelescope n (N + 1) := by
    induction N with
    | zero => simp [f]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hfN : f (N + 1) = hangTelescope n (N + 1) - hangTelescope n (N + 2) :=
        (hangTelescope_sub_succ hodd hn hm (Nat.succ_pos N)).symm
      rw [hfN]; ring
  have htend_shift : Tendsto (fun N : ℕ ↦ ∑ d ∈ Finset.range (N + 1), f d) atTop
      (𝓝 (hangTelescope n 1)) := by
    simp_rw [hpartial]
    simpa using tendsto_const_nhds.sub
      ((tendsto_hangTelescope_zero (by omega : 2 ≤ n)).comp (tendsto_add_atTop_nat 1))
  rw [hangTelescope_one hodd hn hm] at htend_shift
  exact (hasSum_iff_tendsto_nat_of_nonneg hf_nonneg _).mpr
    ((tendsto_add_atTop_iff_nat 1).mp htend_shift)

/-- Exact telescoping evaluation of the spectral trace sum for `2 * m = n + 1` (`n ≥ 3` odd):
`∑' d, (if d = 0 then 0 else dim H_d(Sⁿ) / gjmsSpectralWeight m n d) =
-(gjmsSpectralWeight m n 0)⁻¹`. -/
theorem tsum_finrank_div_gjmsSpectralWeight {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hm : 2 * m = n + 1) :
    (∑' d : ℕ, if d = 0 then (0 : ℝ) else
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
        gjmsSpectralWeight m n d) = -(gjmsSpectralWeight m n 0)⁻¹ :=
  (hasSum_tailTrace hodd hn hm).tsum_eq

private lemma summable_gjms_deg_energy (m n : ℕ) (u : SphereSobolevH m n) :
    Summable (fun d : ℕ ↦ gjmsSpectralWeight m n d *
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        (sphereHarmonicCoeff n u.toLp ⟨d, j⟩) ^ 2) :=
  ((summable_gjmsSpectralEnergy m n u).sigma' fun _ ↦ (hasSum_fintype _).summable).congr
    fun d ↦ by rw [tsum_fintype, Finset.mul_sum]

private lemma tsum_gjms_deg_energy (m n : ℕ) (u : SphereSobolevH m n) :
    gjmsSpectralEnergy m n u = ∑' d : ℕ, gjmsSpectralWeight m n d *
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        (sphereHarmonicCoeff n u.toLp ⟨d, j⟩) ^ 2 := by
  rw [gjmsSpectralEnergy_eq_tsum,
    (summable_gjmsSpectralEnergy m n u).tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr fun d ↦ by rw [tsum_fintype, Finset.mul_sum]

private lemma hasSum_tailTrace_shift {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1) :
    HasSum (fun d : ℕ ↦
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d + 1)) : ℝ) /
        gjmsSpectralWeight m n (d + 1)) (-(gjmsSpectralWeight m n 0)⁻¹) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_tailTrace hodd hn hm)
  simp only [Finset.sum_range_one, ite_true, sub_zero] at h
  exact h.congr_fun fun d ↦ by simp

private lemma hasSum_toContinuous_apply {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m)
    (u : SphereSobolevH m n) (p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    HasSum (fun d : ℕ ↦ (degreeProjHarmonic n d u.toLp).val p₀) (toContinuous hn hnm u p₀) := by
  have h1 : HasSum (fun d : ℕ ↦ (degreeProjHarmonic n d u.toLp).val) (toContinuous hn hnm u) :=
    (summable_norm_degreeProjHarmonic hn hnm u).of_norm.hasSum
  exact h1.map (ContinuousMap.evalCLM ℝ p₀) (ContinuousMap.evalCLM ℝ p₀).continuous

private lemma sq_le_of_tsum_eq_zero {a : ℕ → ℝ} {B : ℝ}
    (hsum : HasSum a 0) (habs : Summable fun d ↦ |a (d + 1)|)
    (hF : ∀ F : Finset ℕ, ∑ d ∈ F, |a (d + 1)| ≤ B) :
    (a 0) ^ 2 ≤ B ^ 2 := by
  have ha0 : -a 0 = ∑' d : ℕ, a (d + 1) := by
    have h0 := hsum.summable.tsum_eq_zero_add; linarith [hsum.tsum_eq]
  have hle1 : |a 0| ≤ ∑' d : ℕ, |a (d + 1)| := by
    rw [← abs_neg, ha0]
    exact (norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using habs)).trans_eq
      (tsum_congr fun _ ↦ Real.norm_eq_abs _)
  have hle2 : |a 0| ≤ B := hle1.trans (habs.tsum_le_of_sum_le hF)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle2 2

private lemma hang_finset_sum_abs_le {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    (u : SphereSobolevH m n) (p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (F : Finset ℕ) :
    ∑ d ∈ F, |(degreeProjHarmonic n (d + 1) u.toLp).val p₀| ≤
      Real.sqrt ((-(gjmsSpectralWeight m n 0)⁻¹) / TauCeti.roundSphereVolume n) *
        Real.sqrt (∑' d : ℕ, gjmsSpectralWeight m n (d + 1) *
          ∑ j : Fin (Module.finrank ℝ
              (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + 1))),
            (sphereHarmonicCoeff n u.toLp ⟨d + 1, j⟩) ^ 2) := by
  have hlam0_neg := gjmsSpectralWeight_zero_neg_of_two_mul_eq_succ hodd hm
  have hlam_pos : ∀ d : ℕ, 0 < gjmsSpectralWeight m n (d + 1) :=
    fun d ↦ gjmsSpectralWeight_pos_of_two_mul_eq_succ hodd hm (Nat.succ_pos d)
  have htrace := hasSum_tailTrace_shift hodd hn hm
  have h1 : ∑ d ∈ F,
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d + 1)) : ℝ) /
        gjmsSpectralWeight m n (d + 1) ≤ -(gjmsSpectralWeight m n 0)⁻¹ :=
    (htrace.summable.sum_le_tsum F fun d _ ↦
      div_nonneg (Nat.cast_nonneg _) (hlam_pos d).le).trans_eq htrace.tsum_eq
  have h2 : ∑ d ∈ F, gjmsSpectralWeight m n (d + 1) *
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + 1))),
        (sphereHarmonicCoeff n u.toLp ⟨d + 1, j⟩) ^ 2 ≤
      ∑' d : ℕ, gjmsSpectralWeight m n (d + 1) *
        ∑ j : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + 1))),
          (sphereHarmonicCoeff n u.toLp ⟨d + 1, j⟩) ^ 2 :=
    ((summable_nat_add_iff 1).mpr (summable_gjms_deg_energy m n u)).sum_le_tsum F fun d _ ↦
      mul_nonneg (hlam_pos d).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hF1 : ∑ d ∈ F, |(degreeProjHarmonic n (d + 1) u.toLp).val p₀| ≤
      ∑ d ∈ F, ‖(degreeProjHarmonic n (d + 1) u.toLp).val‖ :=
    Finset.sum_le_sum fun d _ ↦
      ContinuousMap.norm_coe_le_norm (degreeProjHarmonic n (d + 1) u.toLp).val p₀
  exact hF1.trans (sum_weighted_degreeProj_le 1 (fun d ↦ gjmsSpectralWeight m n (d + 1)) F
    (fun d _ ↦ hlam_pos d) (-(gjmsSpectralWeight m n 0)⁻¹) _
    (neg_nonneg.mpr (inv_nonpos.mpr hlam0_neg.le))
    (tsum_nonneg fun d ↦ mul_nonneg (hlam_pos d).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    u.toLp h1 h2)

private lemma hang_zero_mode_sq_bound {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    (hn2 : 2 ≤ n) (hnm : n < 2 * m)
    (u : SphereSobolevH m n) (p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hp₀ : toContinuous hn2 hnm u p₀ = 0) :
    ((degreeProjHarmonic n 0 u.toLp).val p₀) ^ 2 ≤
      ((-(gjmsSpectralWeight m n 0)⁻¹) / TauCeti.roundSphereVolume n) *
        ∑' d : ℕ, gjmsSpectralWeight m n (d + 1) *
          ∑ j : Fin (Module.finrank ℝ
              (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + 1))),
            (sphereHarmonicCoeff n u.toLp ⟨d + 1, j⟩) ^ 2 := by
  have htr_nn : 0 ≤ (-(gjmsSpectralWeight m n 0)⁻¹) / TauCeti.roundSphereVolume n :=
    div_nonneg (neg_nonneg.mpr (inv_nonpos.mpr
      (gjmsSpectralWeight_zero_neg_of_two_mul_eq_succ hodd hm).le))
      (TauCeti.roundSphereVolume_pos n).le
  have hdeg_nn : 0 ≤ ∑' d : ℕ, gjmsSpectralWeight m n (d + 1) *
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + 1))),
        (sphereHarmonicCoeff n u.toLp ⟨d + 1, j⟩) ^ 2 :=
    tsum_nonneg fun d ↦ mul_nonneg
      (gjmsSpectralWeight_pos_of_two_mul_eq_succ hodd hm (Nat.succ_pos d)).le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hhas0 : HasSum (fun d : ℕ ↦ (degreeProjHarmonic n d u.toLp).val p₀) 0 := by
    have h := hasSum_toContinuous_apply hn2 hnm u p₀; rwa [hp₀] at h
  have habs0 : Summable (fun d : ℕ ↦ |(degreeProjHarmonic n d u.toLp).val p₀|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun d ↦ ContinuousMap.norm_coe_le_norm (degreeProjHarmonic n d u.toLp).val p₀)
      (summable_norm_degreeProjHarmonic hn2 hnm u)
  have habs : Summable (fun d : ℕ ↦ |(degreeProjHarmonic n (d + 1) u.toLp).val p₀|) :=
    (summable_nat_add_iff (f := fun d : ℕ ↦ |(degreeProjHarmonic n d u.toLp).val p₀|) 1).mpr habs0
  have hsq : ((degreeProjHarmonic n 0 u.toLp).val p₀) ^ 2 ≤
      (Real.sqrt ((-(gjmsSpectralWeight m n 0)⁻¹) / TauCeti.roundSphereVolume n) *
        Real.sqrt (∑' d : ℕ, gjmsSpectralWeight m n (d + 1) *
          ∑ j : Fin (Module.finrank ℝ
              (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + 1))),
            (sphereHarmonicCoeff n u.toLp ⟨d + 1, j⟩) ^ 2)) ^ 2 :=
    sq_le_of_tsum_eq_zero hhas0 habs (hang_finset_sum_abs_le hodd hn hm u p₀)
  refine hsq.trans_eq ?_
  rw [mul_pow, Real.sq_sqrt htr_nn, Real.sq_sqrt hdeg_nn]

/-- **Hang (2007), Corollary 3.1**: in critical odd dimensions `2 * m = n + 1` (`n ≥ 3` odd),
every `u ∈ H^m(Sⁿ)` whose continuous representative `toContinuous u` vanishes at some point
`p₀ ∈ Sⁿ` satisfies `0 ≤ gjmsSpectralEnergy m n u`. -/
theorem hang_gjmsSpectralEnergy_nonneg_of_exists_eq_zero {m n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    (u : SphereSobolevH m n)
    (hzero : ∃ p₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) u p₀ = 0) :
    0 ≤ gjmsSpectralEnergy m n u := by
  rcases hzero with ⟨p₀, hp₀⟩
  have hvol_pos := TauCeti.roundSphereVolume_pos n
  have hlam0_neg := gjmsSpectralWeight_zero_neg_of_two_mul_eq_succ hodd hm
  have hY0_norm_sq : ((degreeProjHarmonic n 0 u.toLp).val p₀) ^ 2 * TauCeti.roundSphereVolume n =
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) 0)),
        (sphereHarmonicCoeff n u.toLp ⟨0, j⟩) ^ 2 := by
    have hY0_const : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (degreeProjHarmonic n 0 u.toLp).val x = (degreeProjHarmonic n 0 u.toLp).val p₀ := by
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
          (degreeProjHarmonic n 0 u.toLp).property with ⟨p, hp, hpeq⟩
      have hp0 : p.IsHomogeneous 0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
      intro x
      rw [← hpeq, MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply, hp0,
        MvPolynomial.eval_C, MvPolynomial.eval_C]
    rw [← norm_toLp_degreeProjHarmonic_sq n 0 u.toLp, norm_toLp_sq_eq_integral]
    simp_rw [hY0_const]
    simp only [integral_const, smul_eq_mul, MvPolynomial.toSphere_volume_fin_succ_real_univ]
    ring
  set S : ℝ := ∑' d : ℕ, gjmsSpectralWeight m n (d + 1) *
    ∑ j : Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) (d + 1))),
      (sphereHarmonicCoeff n u.toLp ⟨d + 1, j⟩) ^ 2
  have hE_split : gjmsSpectralEnergy m n u =
      gjmsSpectralWeight m n 0 *
        (∑ j : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) 0)),
          (sphereHarmonicCoeff n u.toLp ⟨0, j⟩) ^ 2) + S :=
    (tsum_gjms_deg_energy m n u).trans (summable_gjms_deg_energy m n u).tsum_eq_zero_add
  have hsq_bound : ((degreeProjHarmonic n 0 u.toLp).val p₀) ^ 2 ≤
      ((-(gjmsSpectralWeight m n 0)⁻¹) / TauCeti.roundSphereVolume n) * S :=
    hang_zero_mode_sq_bound hodd hn hm (by omega) (by omega) u p₀ hp₀
  have hmul_bound : (-gjmsSpectralWeight m n 0) *
      (((degreeProjHarmonic n 0 u.toLp).val p₀) ^ 2 * TauCeti.roundSphereVolume n) ≤ S := by
    have h1 := mul_le_mul_of_nonneg_left hsq_bound
      (mul_nonneg (neg_pos.mpr hlam0_neg).le hvol_pos.le)
    have hrhs_eq : (-gjmsSpectralWeight m n 0 * TauCeti.roundSphereVolume n) *
        ((-(gjmsSpectralWeight m n 0)⁻¹) / TauCeti.roundSphereVolume n * S) = S := by
      field_simp [hlam0_neg.ne, hvol_pos.ne']
    linarith
  rw [hE_split, ← hY0_norm_sq]; linarith

end ConformalGeometry
