module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.ArakInequality.Progressions
public import PaperLib.Probability.Concentration.CovarianceEllipsoid
public import TauCeti.Algebra.Module.ZLattice.Dual

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Rational Hyperplane Descent, Sublattice Refinement, and CGAP Embedding

Isolates the linear-algebraic, lattice-theoretic, and convex-progression building blocks used in
the deterministic Bohr-set covering theorem, proved unconditionally under standard Lean axioms.

## Main definitions

None (all definitions are imported from `CovarianceEllipsoid`, `Progressions`, and
`LeastCommonDenom`).

## Main results

* `PaperLib.ProbabilityTheory.leb_le_of_roundingVec_zero`:
  Zero-rank rounding CGAP covering upper bound on Lebesgue measure.
* `PaperLib.ProbabilityTheory.exists_rat_dotProduct_eq_roundingVec`:
  Rational hyperplane extraction from robust full rank.
* `PaperLib.ProbabilityTheory.exists_coordSub_isom_of_subspace_span_int`:
  Exact rational coordinate-projection representation of a real subspace spanned by integer vectors.
* `PaperLib.ProbabilityTheory.exists_robustFullRank_descent`:
  Monotone coordinate-projection descent to a robustly full-rank sub-configuration.
* `PaperLib.ProbabilityTheory.exists_min_pos_nat_smul_mem_dual`:
  Minimal dual-lattice denominator and index-$M$ sublattice covolume growth.
* `PaperLib.ProbabilityTheory.isCGAP_of_dualLattice_convex`:
  CGAP embedding of symmetric convex dual-lattice slices.

## References

* T. V. Arak, *On the convergence rate in Kolmogorov's uniform limit theorem. I*,
  Theory Probab. Appl. 26 (1981), 219–239.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Submodule
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Zero-Rank Rounding Covering Bound -/

section ZeroRankCovering

private lemma abs_le_of_roundingVec_zero {A : Set ℝ} (_hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hA_pos : 0 < volume.real A) {η : ℝ} (hη : 0 < η)
    (y : ℝ) (hy_avg : (volume.real A)⁻¹ *
      ∫ u in A, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 ≤ η / 8)
    (hy_zero : ∃ B₀ ⊆ A, MeasurableSet B₀ ∧ (1 / 2 : ℝ) * volume.real A ≤ volume.real B₀ ∧
      ∀ u ∈ B₀, roundingVec (fun _ : Fin 1 ↦ y) u 0 = 0) :
    |y| ≤ 6 * Real.sqrt η / volume.real A := by
  obtain ⟨B₀, hB₀_sub, hB₀_meas, hB₀_vol, hB₀_zero⟩ := hy_zero
  set μ : ℝ := volume.real A
  set L : ℝ := volume.real B₀
  have hL_pos : 0 < L := by linarith
  have hA_fin : volume A ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hA_sub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hB₀_fin : volume B₀ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hB₀_sub) (lt_top_iff_ne_top.mpr hA_fin)).ne
  have hcont_td : Continuous (fun u : ℝ ↦ _root_.ProbabilityTheory.torusDist (u * y) ^ 2) :=
    (_root_.ProbabilityTheory.continuous_torusDist.comp (continuous_id.mul continuous_const)).pow 2
  have hint_A : IntegrableOn (fun u : ℝ ↦ _root_.ProbabilityTheory.torusDist (u * y) ^ 2) A
      volume := by
    have : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hA_fin⟩
    refine (integrable_const (1 / 4 : ℝ)).mono' hcont_td.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := _root_.ProbabilityTheory.torusDist_le_half (u * y)
    nlinarith [_root_.ProbabilityTheory.torusDist_nonneg (u * y)]
  have hint_mono : ∫ u in B₀, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 ≤
      ∫ u in A, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 :=
    setIntegral_mono_set hint_A (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hu ↦ hB₀_sub hu)
  have hint_B₀_eq : ∫ u in B₀, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 =
      y ^ 2 * ∫ u in B₀, u ^ 2 := by
    have hcongr : ∫ u in B₀, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 =
        ∫ u in B₀, y ^ 2 * u ^ 2 := by
      refine setIntegral_congr_fun hB₀_meas fun u hu ↦ ?_
      have h0 : round (u * y) = 0 := by
        simpa only [roundingVec_apply] using hB₀_zero u hu
      rw [_root_.ProbabilityTheory.torusDist_def, h0, Int.cast_zero, sub_zero, sq_abs]
      ring
    rw [hcongr, integral_const_mul]
  have hy_int_le : y ^ 2 * ∫ u in B₀, u ^ 2 ≤ μ * (η / 8) := by
    have hμ_int : ∫ u in A, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 ≤ μ * (η / 8) := by
      have h := mul_le_mul_of_nonneg_left hy_avg hA_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at h
    exact hint_B₀_eq ▸ hint_mono.trans hμ_int
  let I : Set ℝ := Set.Icc (-L / 4) (L / 4)
  let B₁ : Set ℝ := B₀ \ I
  have hB₁_meas : MeasurableSet B₁ := hB₀_meas.diff measurableSet_Icc
  have hI_vol : volume.real I = L / 2 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hB₁_vol : L / 2 ≤ volume.real B₁ := by
    have hcov : B₀ ⊆ (B₀ ∩ I) ∪ B₁ := fun u hu ↦ by
      by_cases hI : u ∈ I <;> [exact Or.inl ⟨hu, hI⟩; exact Or.inr ⟨hu, hI⟩]
    have hBI_fin : volume (B₀ ∩ I) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (lt_top_iff_ne_top.mpr hB₀_fin)).ne
    have hB₁_fin : volume B₁ ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hB₀_fin)).ne
    have hle1 : L ≤ volume.real (B₀ ∩ I) + volume.real B₁ :=
      (measureReal_mono hcov (measure_union_lt_top (lt_top_iff_ne_top.mpr hBI_fin)
        (lt_top_iff_ne_top.mpr hB₁_fin)).ne).trans (measureReal_union_le _ _)
    have hle2 : volume.real (B₀ ∩ I) ≤ volume.real I :=
      measureReal_mono Set.inter_subset_right
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    linarith
  have hint_u2 : IntegrableOn (fun u : ℝ ↦ u ^ 2) B₀ volume := by
    have : IsFiniteMeasure (volume.restrict B₀) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hB₀_fin⟩
    refine (integrable_const (1 : ℝ)).mono' (continuous_pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB₀_meas] with u hu
    have h1 := abs_le.mpr (hA_sub (hB₀_sub hu))
    calc ‖u ^ 2‖ = |u| ^ 2 := by rw [Real.norm_of_nonneg (sq_nonneg _), sq_abs]
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg u) h1 2
      _ = 1 := one_pow 2
  have hB₁_fin : volume B₁ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hB₀_fin)).ne
  have hint_B₁_lower : L ^ 3 / 32 ≤ ∫ u in B₀, u ^ 2 := by
    have h1 : (L / 4) ^ 2 * volume.real B₁ ≤ ∫ u in B₁, u ^ 2 := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const hB₁_fin)
        (hint_u2.mono_set Set.sdiff_subset) hB₁_meas fun u hu ↦ ?_
      have hnot : ¬ (-L / 4 ≤ u ∧ u ≤ L / 4) := fun h ↦ hu.2 h
      rcases lt_or_ge u (-L / 4) with hlt | hge
      · nlinarith
      · have hgt : L / 4 < u := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
        nlinarith
    have h2 : ∫ u in B₁, u ^ 2 ≤ ∫ u in B₀, u ^ 2 :=
      setIntegral_mono_set hint_u2 (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hu ↦ hu.1)
    have h3 : L ^ 3 / 32 ≤ (L / 4) ^ 2 * volume.real B₁ := by nlinarith [sq_nonneg (L / 4)]
    exact h3.trans (h1.trans h2)
  have hcube : (μ / 2) ^ 3 ≤ L ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hμ3_lower : μ ^ 3 / 256 ≤ ∫ u in B₀, u ^ 2 :=
    (by linarith : μ ^ 3 / 256 ≤ L ^ 3 / 32).trans hint_B₁_lower
  have hsq_le : (|y| * μ) ^ 2 ≤ (6 * Real.sqrt η) ^ 2 := by
    have h1 : y ^ 2 * (μ ^ 3 / 256) ≤ μ * (η / 8) :=
      (mul_le_mul_of_nonneg_left hμ3_lower (sq_nonneg y)).trans hy_int_le
    have h2 : y ^ 2 * μ ^ 2 ≤ 32 * η := by
      have _hμ3 : 0 < μ ^ 3 := pow_pos hA_pos 3
      have _hdiv : y ^ 2 * μ ^ 3 ≤ 32 * η * μ := by linarith
      nlinarith
    calc (|y| * μ) ^ 2 = y ^ 2 * μ ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ 32 * η := h2
      _ ≤ 36 * η := by linarith
      _ = (6 * Real.sqrt η) ^ 2 := by rw [mul_pow, Real.sq_sqrt hη.le]; ring
  have hmul_le : |y| * μ ≤ 6 * Real.sqrt η :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq_le
  exact (le_div_iff₀ hA_pos).mpr hmul_le

private lemma isCGAP_half_int_interval (r m N : ℕ) (hr : 1 ≤ r) (hNm : 2 * N + 1 ≤ m) :
    _root_.ProbabilityTheory.IsCGAP r m
      {x : ℝ | ∃ k : ℤ, |k| ≤ (N : ℤ) ∧ x = (k : ℝ) / 2} := by
  let i₀ : Fin r := ⟨0, hr⟩
  let h : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Pi.single i₀ (1 / 2 : ℝ))
  let V : Set (EuclideanSpace ℝ (Fin r)) :=
    {v | |v i₀| ≤ (N : ℝ) ∧ ∀ j : Fin r, j ≠ i₀ → v j = 0}
  have hV_cl : IsClosed V := by
    have h1 : IsClosed {v : EuclideanSpace ℝ (Fin r) | |v i₀| ≤ (N : ℝ)} :=
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj i₀).continuous) continuous_const
    have h2 : IsClosed {v : EuclideanSpace ℝ (Fin r) | ∀ j : Fin r, j ≠ i₀ → v j = 0} := by
      rw [show {v : EuclideanSpace ℝ (Fin r) | ∀ j : Fin r, j ≠ i₀ → v j = 0} =
          ⋂ j : Fin r, ⋂ (_ : j ≠ i₀), {v | v j = 0} by ext v; simp]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (EuclideanSpace.proj j).continuous continuous_const
    exact h1.inter h2
  have hV_conv : Convex ℝ V := by
    rintro x ⟨hx0, hx⟩ y ⟨hy0, hy⟩ a b ha hb hab
    refine ⟨?_, fun j hj ↦ by simp [hx j hj, hy j hj]⟩
    calc |(a • x + b • y) i₀| = |a * x i₀ + b * y i₀| := rfl
      _ ≤ |a * x i₀| + |b * y i₀| := abs_add_le _ _
      _ = a * |x i₀| + b * |y i₀| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (N : ℝ) + b * (N : ℝ) := by gcongr
      _ = (N : ℝ) := by rw [← add_mul, hab, one_mul]
  have hV_symm : ∀ x ∈ V, -x ∈ V := fun x ⟨hx0, hx⟩ ↦
    ⟨by simpa using hx0, fun j hj ↦ by simp [hx j hj]⟩
  have hV_0 : (0 : EuclideanSpace ℝ (Fin r)) ∈ V := ⟨by simp, fun _ _ ↦ rfl⟩
  let S_int : Set (Fin r → ℤ) :=
    {ν | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V}
  let f : ℤ → (Fin r → ℤ) := fun k ↦ Pi.single i₀ k
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
    have := congrFun heq i₀
    simpa [f] using this
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hS_eq : S_int = f '' (I : Set ℤ) := by
    ext ν
    simp only [S_int, Set.mem_ofPred_eq, V, Set.mem_image, Finset.mem_coe, I, Finset.mem_Icc]
    constructor
    · rintro ⟨h0, hrest⟩
      refine ⟨ν i₀, ?_, ?_⟩
      · have h0' : |(ν i₀ : ℝ)| ≤ (N : ℝ) := by simpa using h0
        have h0'' : |ν i₀| ≤ (N : ℤ) := by exact_mod_cast h0'
        exact abs_le.mp h0''
      · ext j
        by_cases hj : j = i₀
        · subst hj; simp [f]
        · have : (ν j : ℝ) = 0 := by simpa using hrest j hj
          simp [f, hj, Int.cast_eq_zero.mp this]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, fun j hj ↦ by simp [f, hj]⟩
      have hk' : |k| ≤ (N : ℤ) := abs_le.mpr hk
      have hk'' : |(k : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hk'
      simpa [f] using hk''
  have hS_fin : S_int.Finite := hS_eq ▸ I.finite_toSet.image f
  have hS_card : S_int.ncard ≤ m := by
    rw [hS_eq, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, Int.card_Icc]
    omega
  refine ⟨h, V, hV_cl, hV_conv, hV_symm, hV_0, hS_fin, hS_card, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨f k, ?_, ?_⟩
    · change f k ∈ S_int
      rw [hS_eq]
      exact ⟨k, Finset.mem_Icc.mpr (abs_le.mp hk), rfl⟩
    · rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [f, hj])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp [f, h]; ring
  · rintro ⟨ν, hν, rfl⟩
    change ν ∈ S_int at hν
    rw [hS_eq] at hν
    obtain ⟨k, hk, rfl⟩ := hν
    refine ⟨k, abs_le.mpr (Finset.mem_Icc.mp hk), ?_⟩
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [f, hj])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp [f, h]; ring

theorem leb_le_of_roundingVec_zero {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1)
    (hA_pos : 0 < volume.real A) {η : ℝ} (hη : 0 < η)
    {Y : Finset ℝ} (_hY_ne : Y.Nonempty)
    (hY_avg : ∀ y ∈ Y, (volume.real A)⁻¹ *
      ∫ u in A, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 ≤ η / 8)
    (hY_ncov : ∀ K : Set ℝ, _root_.ProbabilityTheory.IsCGAP r m K →
      ¬ ((Y : Set ℝ) ⊆ _root_.ProbabilityTheory.closedNhbd K (1 / 2)))
    (hY_zero : ∀ y ∈ Y, ∃ B₀ ⊆ A, MeasurableSet B₀ ∧
      (1 / 2 : ℝ) * volume.real A ≤ volume.real B₀ ∧
      ∀ u ∈ B₀, roundingVec (fun _ : Fin 1 ↦ y) u 0 = 0) :
    volume.real A ≤ 96 * Real.sqrt η / m := by
  set μ : ℝ := volume.real A
  have hy_bound : ∀ y ∈ Y, |y| ≤ 6 * Real.sqrt η / μ := fun y hy ↦
    abs_le_of_roundingVec_zero hA_meas hA_sub hA_pos hη y (hY_avg y hy) (hY_zero y hy)
  have hnot_quarter : ¬ (6 * Real.sqrt η / μ ≤ 1 / 4) := by
    intro hle
    apply hY_ncov {0} (_root_.ProbabilityTheory.isCGAP_singleton_zero r (by omega))
    intro y hy
    rw [_root_.ProbabilityTheory.closedNhbd_zero_singleton]
    have h1 := hy_bound y hy
    exact abs_le.mp (h1.trans (hle.trans (by norm_num)))
  have hgt_quarter : 1 / 4 < 6 * Real.sqrt η / μ := lt_of_not_ge hnot_quarter
  have hμ_lt : μ < 24 * Real.sqrt η := by
    have := (lt_div_iff₀ hA_pos).mp hgt_quarter
    linarith
  have h24_gt : 1 < 24 * Real.sqrt η / μ := (one_lt_div hA_pos).mpr hμ_lt
  let N : ℕ := ⌊12 * Real.sqrt η / μ⌋₊ + 1
  by_cases hNm : 2 * N + 1 ≤ m
  · exfalso
    let K : Set ℝ := {x : ℝ | ∃ k : ℤ, |k| ≤ (N : ℤ) ∧ x = (k : ℝ) / 2}
    apply hY_ncov K (isCGAP_half_int_interval r m N hr hNm)
    intro y hy
    rw [_root_.ProbabilityTheory.mem_closedNhbd_iff]
    have h2y_le : |2 * y| ≤ (N : ℝ) := by
      have h1 : |2 * y| = 2 * |y| := by rw [abs_mul, abs_of_pos two_pos]
      have h2 : 2 * |y| ≤ 12 * Real.sqrt η / μ := by
        calc 2 * |y| ≤ 2 * (6 * Real.sqrt η / μ) := by gcongr; exact hy_bound y hy
          _ = 12 * Real.sqrt η / μ := by ring
      have h3 : 12 * Real.sqrt η / μ < (N : ℝ) := by
        simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (12 * Real.sqrt η / μ)
      linarith
    let k : ℤ := round (2 * y)
    have hk_le : |k| ≤ (N : ℤ) := by
      have h1 : |(k : ℝ)| ≤ (N : ℝ) + 1 / 2 := by
        calc |(k : ℝ)| = |(2 * y) + ((k : ℝ) - 2 * y)| := by ring_nf
          _ ≤ |2 * y| + |(k : ℝ) - 2 * y| := abs_add_le _ _
          _ ≤ (N : ℝ) + 1 / 2 := by
              have hr := abs_sub_round (2 * y)
              rw [abs_sub_comm] at hr
              exact add_le_add h2y_le hr
      have hk_int : |k| < (N : ℤ) + 1 := by
        rw [← @Int.cast_lt ℝ]
        push_cast
        linarith
      omega
    refine ⟨(k : ℝ) / 2, ⟨k, hk_le, rfl⟩, ?_⟩
    have hdiff : |y - (k : ℝ) / 2| = |2 * y - (k : ℝ)| / 2 := by
      rw [show y - (k : ℝ) / 2 = (2 * y - k) / 2 by ring, abs_div, abs_two]
    rw [hdiff]
    linarith [abs_sub_round (2 * y)]
  · push Not at hNm
    have hN_le : (N : ℝ) ≤ 12 * Real.sqrt η / μ + 1 := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (by positivity : 0 ≤ 12 * Real.sqrt η / μ)]
    have hm_lt : (m : ℝ) < 96 * Real.sqrt η / μ := by
      have hm1 : (m : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (by omega : m < 2 * N + 1)
      have hm2 : 2 * (N : ℝ) ≤ 24 * Real.sqrt η / μ + 2 := by
        calc 2 * (N : ℝ) ≤ 2 * (12 * Real.sqrt η / μ + 1) := by gcongr
          _ = 24 * Real.sqrt η / μ + 2 := by ring
      have _hpos_rhs : 0 < 24 * Real.sqrt η / μ := by linarith
      calc (m : ℝ) ≤ 2 * (N : ℝ) := hm1
        _ ≤ 24 * Real.sqrt η / μ + 2 := hm2
        _ < 24 * Real.sqrt η / μ + 2 * (24 * Real.sqrt η / μ) := by linarith
        _ < 96 * Real.sqrt η / μ := by
            rw [show 96 * Real.sqrt η / μ = 4 * (24 * Real.sqrt η / μ) by ring]
            linarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact (le_div_iff₀ hm_pos).mpr (by
      have := (lt_div_iff₀ hA_pos).mp hm_lt
      linarith)

end ZeroRankCovering

/-! ### 2. Rational Hyperplane Extraction and Coordinate-Projection Descent -/

section HyperplaneAndDescent

private lemma volume_lt_top_of_isRobustFullRank {d : ℕ} (hd : 1 ≤ d) {B : Set ℝ}
    (_hB_meas : MeasurableSet B) (z : Fin d → ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hfull : IsRobustFullRank B z ϑ) : volume B < ⊤ := by
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hbot := hfull ⊥ (by
      intro h
      have : (WithLp.toLp 2 (Pi.single ⟨0,
        hd⟩ (1 : ℝ)) : EuclideanSpace ℝ (Fin d)) ∈ (⊥ : Submodule ℝ _) :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at this
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) this
      simp at h0)
    have hemp : {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _
      rw [Submodule.mem_bot]
      ext j
      simp [roundingVec_apply, hz0]
    rw [hemp, measureReal_empty] at hbot
    linarith
  have hj₀ : ∃ j₀ : Fin d, z j₀ ≠ 0 := Function.ne_iff.mp hz_ne
  obtain ⟨j₀, hj₀⟩ := hj₀
  let R : ℝ := (2 * |z j₀|)⁻¹
  let B₀ : Set ℝ := {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∈
    (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))}
  let B₁ : Set ℝ := {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉
    (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))}
  have hB₀_sub : B₀ ⊆ Set.Icc (-R) R := by
    intro u ⟨_, hu0⟩
    rw [Submodule.mem_bot] at hu0
    have hj : (roundingVec z u j₀ : ℝ) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j₀) hu0
    have hr : round (u * z j₀) = 0 := Int.cast_eq_zero.mp hj
    have habs : |u * z j₀| ≤ 1 / 2 := by
      simpa [hr] using abs_sub_round (u * z j₀)
    rw [abs_mul] at habs
    have hle : |u| ≤ R := by
      rw [show R = 1 / (2 * |z j₀|) from inv_eq_one_div _, le_div_iff₀ (by positivity)]
      linarith
    exact abs_le.mp hle
  have hB₀_lt : volume B₀ < ⊤ :=
    lt_of_le_of_lt (measure_mono hB₀_sub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hB₁_pos : 0 < volume.real B₁ :=
    lt_trans hϑ (hfull ⊥ (by
      intro h
      have : (WithLp.toLp 2 (Pi.single ⟨0,
        hd⟩ (1 : ℝ)) : EuclideanSpace ℝ (Fin d)) ∈ (⊥ : Submodule ℝ _) :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at this
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) this
      simp at h0))
  have hB₁_lt : volume B₁ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [Measure.real, htop, ENNReal.toReal_top] at hB₁_pos
    exact lt_irrefl 0 hB₁_pos
  have hcov : B ⊆ B₀ ∪ B₁ := fun u hu ↦ by
    by_cases h : WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∈
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  exact lt_of_le_of_lt (measure_mono hcov) (measure_union_lt_top hB₀_lt hB₁_lt)

private lemma matrix_det_ne_zero_of_linearIndependent_cols {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : LinearIndependent ℝ A.col) : A.det ≠ 0 := by
  let b : Basis (Fin d) ℝ (Fin d → ℝ) := basisOfLinearIndependentOfCardEqFinrank' A.col hA (by simp)
  let e : Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  have heq : e.toMatrix b = A := by
    ext i j
    rw [Basis.toMatrix_apply]
    simp [e, b]
  have hmul : (b.toMatrix e) * A = 1 := by
    rw [← heq]
    exact Basis.toMatrix_mul_toMatrix_flip b e
  exact Matrix.det_ne_zero_of_left_inverse hmul

theorem exists_rat_dotProduct_eq_roundingVec {d : ℕ} {B E : Set ℝ}
    (hB_meas : MeasurableSet B) (_hE_meas : MeasurableSet E) (hE_sub : E ⊆ B)
    (z : Fin d → ℝ) {ϑ₁ ϑ₂ : ℝ} (hϑ₂ : 0 ≤ ϑ₂) (hϑ : ϑ₂ < ϑ₁)
    (hfull : IsRobustFullRank B z ϑ₁) (hE_vol : volume.real E ≤ ϑ₂)
    (y : ℝ) (H : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (hH : H ≠ ⊤)
    (hmem : ∀ u ∈ B \ E,
      WithLp.toLp 2 (Fin.snoc (fun j ↦ (roundingVec z u j : ℝ)) (round (u * y) : ℝ)) ∈ H) :
    ∃ q : Fin d → ℚ, ∀ u ∈ B \ E,
      (round (u * y) : ℝ) = ∑ j : Fin d, (q j : ℝ) * (roundingVec z u j : ℝ) := by
  have hH_orth : Hᗮ ≠ ⊥ := by
    intro hbot
    exact hH ((Submodule.orthogonal_eq_bot_iff (K := H)).mp hbot)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_orth
  let v : Fin d → ℝ := fun j ↦ w (Fin.castSucc j)
  let c : ℝ := w (Fin.last d)
  have hw_orth : ∀ u ∈ B \ E,
      (∑ j : Fin d, v j * (roundingVec z u j : ℝ)) + c * (round (u * y) : ℝ) = 0 := by
    intro u hu
    have h0 : inner ℝ (WithLp.toLp 2 (Fin.snoc (fun j ↦ (roundingVec z u j : ℝ))
        (round (u * y) : ℝ))) w = 0 := by
      exact (Submodule.mem_orthogonal H w).mp hw_mem _ (hmem u hu)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc] at h0
    simpa [v, c, Fin.snoc_castSucc, Fin.snoc_last, mul_comm] using h0
  have hc_ne : c ≠ 0 := by
    intro hc0
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · apply hw_ne
      ext i
      have hi : i = Fin.last 0 := Fin.eq_last_of_not_lt (by omega)
      subst hi
      exact hc0
    · have hB_lt : volume B < ⊤ :=
      volume_lt_top_of_isRobustFullRank hd hB_meas z (hϑ₂.trans_lt hϑ) hfull
      have hE_lt : volume E < ⊤ := lt_of_le_of_lt (measure_mono hE_sub) hB_lt
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hw_ne
        ext i
        refine Fin.lastCases hc0 (fun j ↦ congrFun hv0 j) i
      let vE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      have hvE_ne : vE ≠ 0 := fun h0 ↦ hv_ne (funext fun j ↦
        congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) h0)
      let H₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ vE)ᗮ
      have hH₀_ne : H₀ ≠ ⊤ := by
        intro htop
        have hmem_vE : vE ∈ H₀ := htop ▸ Submodule.mem_top
        have h0 : inner ℝ vE vE = 0 :=
          (Submodule.mem_orthogonal _ _).mp hmem_vE vE (Submodule.mem_span_singleton_self vE)
        rw [real_inner_self_eq_norm_sq] at h0
        exact hvE_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      have hsub_E : {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H₀} ⊆ E := by
        intro u ⟨huB, huH₀⟩
        by_contra huE
        apply huH₀
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hsum0 := hw_orth u ⟨huB, huE⟩
        rw [hc0, zero_mul, add_zero] at hsum0
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        simpa [vE, mul_comm] using hsum0
      have hvol_le : volume.real {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H₀} ≤
          volume.real E := measureReal_mono hsub_E hE_lt.ne
      linarith [hfull H₀ hH₀_ne]
  let q_real : Fin d → ℝ := fun j ↦ -(v j) / c
  have hq_real_eq : ∀ u ∈ B \ E,
      (round (u * y) : ℝ) = ∑ j : Fin d, q_real j * (roundingVec z u j : ℝ) := by
    intro u hu
    have h0 := hw_orth u hu
    have hsum : ∑ j : Fin d, q_real j * (roundingVec z u j : ℝ) =
        -(∑ j : Fin d, v j * (roundingVec z u j : ℝ)) / c := by
      calc ∑ j : Fin d, q_real j * (roundingVec z u j : ℝ)
          = ∑ j : Fin d, -(v j * (roundingVec z u j : ℝ)) / c :=
              Finset.sum_congr rfl fun j _ ↦ by dsimp [q_real]; ring
        _ = -(∑ j : Fin d, v j * (roundingVec z u j : ℝ)) / c := by
              rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum, eq_div_iff hc_ne]
    linarith
  let S_R : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun u : ↑(B \ E) ↦ WithLp.toLp 2 (fun j ↦ (roundingVec z u.val j : ℝ))) '' Set.univ
  have hspan_top : Submodule.span ℝ S_R = ⊤ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _
    · by_contra hne
      have hB_lt : volume B < ⊤ :=
        volume_lt_top_of_isRobustFullRank hd hB_meas z (hϑ₂.trans_lt hϑ) hfull
      have hE_lt : volume E < ⊤ := lt_of_le_of_lt (measure_mono hE_sub) hB_lt
      have hsub_E : {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉
          Submodule.span ℝ S_R} ⊆ E := by
        intro u ⟨huB, huH⟩
        by_contra huE
        exact huH (Submodule.subset_span ⟨⟨u, huB, huE⟩, Set.mem_univ _, rfl⟩)
      have hvol_le := measureReal_mono hsub_E hE_lt.ne
      linarith [hfull (Submodule.span ℝ S_R) hne]
  obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ S_R
  let b_basis : Basis b_set ℝ (EuclideanSpace ℝ (Fin d)) :=
    Basis.mk hb_li (by rw [Subtype.range_coe, hb_span, hspan_top])
  let instFin : Fintype b_set := FiniteDimensional.fintypeBasisIndex b_basis
  have hb_card : @Fintype.card b_set instFin = d := by
    simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis b_basis).symm
  let e_idx : Fin d ≃ b_set := (@Fintype.equivFinOfCardEq b_set instFin d hb_card).symm
  have hu_ex : ∀ i : Fin d, ∃ u ∈ B \ E,
      WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) = (e_idx i : EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ by
      obtain ⟨⟨u, hu⟩, _, hu_eq⟩ := hb_sub (e_idx i).property
      exact ⟨u, hu, hu_eq⟩
  choose u_fam hu_mem hu_eq using hu_ex
  let M : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j ↦ (roundingVec z (u_fam i) j : ℚ)
  let M_R : Matrix (Fin d) (Fin d) ℝ := M.map (Rat.cast : ℚ → ℝ)
  have hM_R_det : M_R.det ≠ 0 := by
    have hli_euc : LinearIndependent ℝ (fun i : Fin d ↦ (e_idx i : EuclideanSpace ℝ (Fin d))) :=
      hb_li.comp e_idx e_idx.injective
    have hli_fun : LinearIndependent ℝ (fun i : Fin d ↦
        fun j : Fin d ↦ (roundingVec z (u_fam i) j : ℝ)) := by
      have heq : (fun i : Fin d ↦ fun j : Fin d ↦ (roundingVec z (u_fam i) j : ℝ)) =
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ∘
            (fun i : Fin d ↦ (e_idx i : EuclideanSpace ℝ (Fin d))) := by
        ext i j; simp [← hu_eq i]
      rw [heq]
      exact hli_euc.map' _ (LinearEquiv.ker _)
    have hcol : M_Rᵀ.col = fun i j ↦ (roundingVec z (u_fam i) j : ℝ) := by
      ext i j; simp [M_R, M]
    rw [← Matrix.det_transpose]
    exact matrix_det_ne_zero_of_linearIndependent_cols (hcol ▸ hli_fun)
  have hM_det : M.det ≠ 0 := by
    intro h0
    apply hM_R_det
    have hmap : M_R.det = ((M.det : ℚ) : ℝ) := ((Rat.castHom ℝ).map_det M).symm
    rw [hmap, h0, Rat.cast_zero]
  let rhs : Fin d → ℚ := fun i ↦ (round (u_fam i * y) : ℚ)
  let q : Fin d → ℚ := Matrix.mulVec M⁻¹ rhs
  have hMq : Matrix.mulVec M q = rhs := by
    dsimp [q]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det.isUnit, Matrix.one_mulVec]
  have hq_eq_real : (fun j : Fin d ↦ (q j : ℝ)) = q_real := by
    have h1 : Matrix.mulVec M_R (fun j : Fin d ↦ (q j : ℝ)) = Matrix.mulVec M_R q_real := by
      ext i
      have hi1 : (Matrix.mulVec M_R (fun j : Fin d ↦ (q j : ℝ))) i =
          ((Matrix.mulVec M q) i : ℝ) := by
        simp [M_R, Matrix.mulVec, dotProduct]
      rw [hi1, hMq]
      simp only [rhs, Rat.cast_intCast]
      rw [hq_real_eq (u_fam i) (hu_mem i)]
      simp [M_R, M, Matrix.mulVec, dotProduct, mul_comm]
    have h2 : Matrix.mulVec M_R⁻¹ (Matrix.mulVec M_R (fun j : Fin d ↦ (q j : ℝ))) =
        Matrix.mulVec M_R⁻¹ (Matrix.mulVec M_R q_real) :=
      congrArg (Matrix.mulVec M_R⁻¹) h1
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_R hM_R_det.isUnit, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_R hM_R_det.isUnit, Matrix.one_mulVec] at h2
  refine ⟨q, fun u hu ↦ ?_⟩
  rw [hq_real_eq u hu, ← hq_eq_real]

theorem exists_coordSub_isom_of_subspace_span_int {d : ℕ} (S : Set (Fin d → ℤ)) :
    let W := Submodule.span ℝ ((fun s : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (s j : ℝ))) '' S)
    let d' := Module.finrank ℝ W
    ∃ (ι : Fin d' ↪ Fin d) (C : Fin d → Fin d' → ℚ),
      ∀ s ∈ S, ∀ j : Fin d, (s j : ℝ) = ∑ i : Fin d', (C j i : ℝ) * (s (ι i) : ℝ) := by
  intro W d'
  let S_R : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun s : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (s j : ℝ))) '' S
  obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ S_R
  let bW_fn : b_set → W := fun x ↦ ⟨x.val, Submodule.subset_span (hb_sub x.property)⟩
  have hbW_li : LinearIndependent ℝ bW_fn :=
    LinearIndependent.of_comp W.subtype hb_li
  have hbW_span : ⊤ ≤ Submodule.span ℝ (Set.range bW_fn) := by
    intro x _
    have himg : W.subtype '' Set.range bW_fn = b_set := by
      ext y
      exact ⟨by rintro ⟨z, ⟨w, rfl⟩, rfl⟩; exact w.property,
        fun hy ↦ ⟨⟨y, Submodule.subset_span (hb_sub hy)⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩⟩
    have hx_map : W.subtype x ∈ (Submodule.span ℝ (Set.range bW_fn)).map W.subtype := by
      rw [Submodule.map_span, himg, hb_span]
      exact x.property
    obtain ⟨y, hy, hyx⟩ := hx_map
    exact (W.subtype_injective hyx) ▸ hy
  let bW : Basis b_set ℝ W := Basis.mk hbW_li hbW_span
  let instFin : Fintype b_set := FiniteDimensional.fintypeBasisIndex bW
  have hb_card : @Fintype.card b_set instFin = d' := (Module.finrank_eq_card_basis bW).symm
  let e_idx : Fin d' ≃ b_set := (@Fintype.equivFinOfCardEq b_set instFin d' hb_card).symm
  have hv_ex : ∀ k : Fin d', ∃ s ∈ S,
      WithLp.toLp 2 (fun j ↦ (s j : ℝ)) = (e_idx k : EuclideanSpace ℝ (Fin d)) := fun k ↦
    hb_sub (e_idx k).property
  choose v _hv_mem hv_eq using hv_ex
  let A : Matrix (Fin d) (Fin d') ℚ := Matrix.of fun j k ↦ (v k j : ℚ)
  let A_R : Matrix (Fin d) (Fin d') ℝ := A.map (Rat.cast : ℚ → ℝ)
  let rowVec : Fin d → EuclideanSpace ℝ (Fin d') := fun j ↦ WithLp.toLp 2 (fun k ↦ A_R j k)
  have hrow_span : Submodule.span ℝ (Set.range rowVec) = ⊤ := by
    by_contra hne
    have hbot : (Submodule.span ℝ (Set.range rowVec))ᗮ ≠ ⊥ := by
      intro hb
      exact hne ((Submodule.orthogonal_eq_bot_iff (K := Submodule.span ℝ (Set.range rowVec))).mp hb)
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hc_orth : ∀ j : Fin d, ∑ k : Fin d', c k * (v k j : ℝ) = 0 := fun j ↦ by
      have h0 : inner ℝ (rowVec j) c = 0 :=
        (Submodule.mem_orthogonal _ _).mp hc_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h0
      simpa [rowVec, A_R, A, mul_comm] using h0
    have hsum_zero : ∑ k : Fin d', c k • (e_idx k : EuclideanSpace ℝ (Fin d)) = 0 := by
      ext j
      rw [PiLp.zero_apply]
      have hcoord : (∑ k : Fin d', c k • (e_idx k : EuclideanSpace ℝ (Fin d))) j =
          ∑ k : Fin d', c k * (v k j : ℝ) := by
        change EuclideanSpace.proj j (∑ k, c k • (e_idx k : EuclideanSpace ℝ (Fin d))) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← hv_eq k]
        rfl
      rw [hcoord, hc_orth j]
    have hli_euc : LinearIndependent ℝ (fun k : Fin d' ↦ (e_idx k : EuclideanSpace ℝ (Fin d))) :=
      hb_li.comp e_idx e_idx.injective
    have hc0 : ∀ k : Fin d', c k = 0 := (Fintype.linearIndependent_iff.mp hli_euc) c hsum_zero
    exact hc_ne (by ext k; exact hc0 k)
  obtain ⟨r_set, hr_sub, hr_span, hr_li⟩ := exists_linearIndependent ℝ (Set.range rowVec)
  let r_basis : Basis r_set ℝ (EuclideanSpace ℝ (Fin d')) :=
    Basis.mk hr_li (by rw [Subtype.range_coe, hr_span, hrow_span])
  let instFinR : Fintype r_set := FiniteDimensional.fintypeBasisIndex r_basis
  have hr_card : @Fintype.card r_set instFinR = d' := by
    simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis r_basis).symm
  let e_row : Fin d' ≃ r_set := (@Fintype.equivFinOfCardEq r_set instFinR d' hr_card).symm
  have hι_ex : ∀ i : Fin d', ∃ j : Fin d, rowVec j = (e_row i : EuclideanSpace ℝ (Fin d')) :=
    fun i ↦ hr_sub (e_row i).property
  choose ι_fn hι_eq using hι_ex
  have hrow_li : LinearIndependent ℝ (fun i : Fin d' ↦ rowVec (ι_fn i)) := by
    have heq : (fun i : Fin d' ↦ rowVec (ι_fn i)) =
        fun i ↦ (e_row i : EuclideanSpace ℝ (Fin d')) := funext hι_eq
    rw [heq]
    exact hr_li.comp e_row e_row.injective
  let ι : Fin d' ↪ Fin d :=
    ⟨ι_fn, fun i₁ i₂ heq ↦ hrow_li.injective (congrArg rowVec heq)⟩
  let A_sub : Matrix (Fin d') (Fin d') ℚ := A.submatrix ι id
  let A_sub_R : Matrix (Fin d') (Fin d') ℝ := A_sub.map (Rat.cast : ℚ → ℝ)
  have hA_sub_R_det : A_sub_R.det ≠ 0 := by
    have hli_fun : LinearIndependent ℝ (fun i : Fin d' ↦ fun k : Fin d' ↦ A_sub_R i k) := by
      have heq : (fun i : Fin d' ↦ fun k : Fin d' ↦ A_sub_R i k) =
          (WithLp.linearEquiv 2 ℝ (Fin d' → ℝ)) ∘ (fun i : Fin d' ↦ rowVec (ι_fn i)) := by
        ext i k; rfl
      rw [heq]
      exact hrow_li.map' _ (LinearEquiv.ker _)
    have hcol : A_sub_Rᵀ.col = fun i k ↦ A_sub_R i k := by ext i k; simp
    rw [← Matrix.det_transpose]
    exact matrix_det_ne_zero_of_linearIndependent_cols (hcol ▸ hli_fun)
  have hA_sub_det : A_sub.det ≠ 0 := by
    intro h0
    apply hA_sub_R_det
    have hmap : A_sub_R.det = ((A_sub.det : ℚ) : ℝ) := ((Rat.castHom ℝ).map_det A_sub).symm
    rw [hmap, h0, Rat.cast_zero]
  let C : Matrix (Fin d) (Fin d') ℚ := A * A_sub⁻¹
  have hC_mul : C * A_sub = A := by
    dsimp [C]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A_sub hA_sub_det.isUnit, Matrix.mul_one]
  refine ⟨ι, C, fun s hs j ↦ ?_⟩
  have hsW : WithLp.toLp 2 (fun j ↦ (s j : ℝ)) ∈ W :=
    Submodule.subset_span ⟨s, hs, rfl⟩
  have hs_span : (⟨WithLp.toLp 2 (fun j ↦ (s j : ℝ)), hsW⟩ : W) ∈
      Submodule.span ℝ (Set.range fun k : Fin d' ↦ bW (e_idx k)) := by
    rw [show (Set.range fun k : Fin d' ↦ bW (e_idx k)) = Set.range (bW ∘ e_idx) from rfl,
      Set.range_comp, Equiv.range_eq_univ, Set.image_univ, bW.span_eq]
    exact Submodule.mem_top
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hs_span
  have hα_coord : ∀ l : Fin d,
      (s l : ℝ) = ∑ k : Fin d', α k * (v k l : ℝ) := fun l ↦ by
    have h1 := congrArg (fun x : W ↦ (x : EuclideanSpace ℝ (Fin d)) l) hα
    have h2 : (∑ k : Fin d', α k • (e_idx k : EuclideanSpace ℝ (Fin d))) l =
        ∑ k : Fin d', α k * (v k l : ℝ) := by
      change EuclideanSpace.proj l (∑ k, α k • (e_idx k : EuclideanSpace ℝ (Fin d))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← hv_eq k]
      rfl
    have h3 : ((∑ k : Fin d', α k • bW (e_idx k) : W) : EuclideanSpace ℝ (Fin d)) l =
        (∑ k : Fin d', α k • (e_idx k : EuclideanSpace ℝ (Fin d))) l := by
      change (W.subtype (∑ k : Fin d', α k • bW (e_idx k))) l = _
      rw [map_sum]
      simp [bW, bW_fn]
    change (∑ k : Fin d', α k • bW (e_idx k) : W).val l = (s l : ℝ) at h1
    rw [← h1, h3, h2]
  calc (s j : ℝ)
      = ∑ k : Fin d', α k * (v k j : ℝ) := hα_coord j
    _ = ∑ k : Fin d', α k * ((C * A_sub) j k : ℝ) := by rw [hC_mul]; simp [A]
    _ = ∑ k : Fin d', α k * ∑ i : Fin d', (C j i : ℝ) * (v k (ι i) : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, A_sub, Matrix.submatrix_apply, id,
          A, Matrix.of_apply, Rat.cast_intCast]
    _ = ∑ i : Fin d', (C j i : ℝ) * ∑ k : Fin d', α k * (v k (ι i) : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : Fin d', (C j i : ℝ) * (s (ι i) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hα_coord (ι i)]

private lemma exists_robustFullRank_descent_aux :
    ∀ d : ℕ, ∀ {B : Set ℝ}, MeasurableSet B → volume B ≠ ⊤ →
      ∀ (z : Fin d → ℝ) (θ : ℕ → ℝ), (∀ k, 0 ≤ θ k) →
      ∃ (d' : ℕ) (_hd' : d' ≤ d) (ι : Fin d' ↪ Fin d) (B' : Set ℝ)
        (C : Fin d → Fin d' → ℚ),
        MeasurableSet B' ∧ B' ⊆ B ∧
        IsRobustFullRank B' (z ∘ ι) (θ d') ∧
        volume.real (B \ B') ≤ ∑ k ∈ Finset.Ioc d' d, θ k ∧
        (∀ u ∈ B', ∀ j : Fin d,
          (roundingVec z u j : ℝ) = ∑ i : Fin d', (C j i : ℝ) * (roundingVec (z ∘ ι) u i : ℝ)) ∧
        (¬ IsRobustFullRank B z (θ d) → d' < d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro B hB_meas hB_fin z θ hθ
    by_cases hfull : IsRobustFullRank B z (θ d)
    · refine ⟨d, le_rfl, Function.Embedding.refl (Fin d), B,
        (fun j i ↦ if j =
          i then 1 else 0), hB_meas, Subset.rfl, hfull, ?_, ?_, fun h ↦ absurd hfull h⟩
      · simp
      · intro u _ j
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp [roundingVec_apply]
    · obtain ⟨H, hH_ne, hH_vol⟩ : ∃ H : Submodule ℝ (EuclideanSpace ℝ (Fin d)), H ≠ ⊤ ∧
          volume.real {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H} ≤ θ d := by
        by_contra! h
        exact hfull fun H hH ↦ h H hH
      let B₁ : Set ℝ :=
        {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∈ H}
      have hH_cl : IsClosed (H : Set (EuclideanSpace ℝ (Fin d))) :=
        H.isClosed_of_finiteDimensional
      have hmap_meas : Measurable (fun u : ℝ ↦
          WithLp.toLp 2 (fun j : Fin d ↦ (roundingVec z u j : ℝ))) := by
        have hcont : Continuous (fun s : Fin d → ℤ ↦
            WithLp.toLp 2 (fun j : Fin d ↦ (s j : ℝ))) :=
          (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
            (continuous_pi fun j ↦ continuous_of_discreteTopology)
        exact hcont.measurable.comp (measurable_roundingVec z)
      have hB₁_meas : MeasurableSet B₁ := hB_meas.inter (hH_cl.measurableSet.preimage hmap_meas)
      have hB₁_sub : B₁ ⊆ B := fun _ h ↦ h.1
      have hB₁_fin : volume B₁ ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hB₁_sub) (lt_top_iff_ne_top.mpr hB_fin)).ne
      have hB₁_diff : B \ B₁ = {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H} := by
        ext u; simp [B₁]
      let S : Set (Fin d → ℤ) := (roundingVec z) '' B₁
      let W := Submodule.span ℝ ((fun s : Fin d → ℤ ↦ WithLp.toLp 2 (fun j ↦ (s j : ℝ))) '' S)
      let d₁ := Module.finrank ℝ W
      have hW_le : W ≤ H := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨s, ⟨u, hu, rfl⟩, rfl⟩
        exact hu.2
      have hW_lt : W < ⊤ := lt_of_le_of_lt hW_le (lt_top_iff_ne_top.mpr hH_ne)
      have hd₁_lt : d₁ < d := by
        have hlt := Submodule.finrank_lt_finrank_of_lt hW_lt
        simpa [finrank_euclideanSpace_fin] using hlt
      obtain ⟨ι₁, C₁, hC₁⟩ := exists_coordSub_isom_of_subspace_span_int S
      obtain ⟨d', hd', ι₂, B', C₂, hB'_meas, hB'_sub, hB'_full, hB'_vol, hB'_rep, _⟩ :=
        ih d₁ hd₁_lt hB₁_meas hB₁_fin (z ∘ ι₁) θ hθ
      let ι : Fin d' ↪ Fin d := ι₂.trans ι₁
      let C : Fin d → Fin d' → ℚ := fun j l ↦ ∑ i : Fin d₁, C₁ j i * C₂ i l
      refine ⟨d', hd'.trans hd₁_lt.le, ι, B', C, hB'_meas, hB'_sub.trans hB₁_sub, ?_, ?_, ?_,
        fun _ ↦ hd'.trans_lt hd₁_lt⟩
      · simpa [ι, Function.comp_assoc] using hB'_full
      · have hdiff_sub : B \ B' ⊆ (B \ B₁) ∪ (B₁ \ B') := fun u ⟨huB, huB'⟩ ↦ by
          by_cases hu1 : u ∈ B₁
          · exact Or.inr ⟨hu1, huB'⟩
          · exact Or.inl ⟨huB, hu1⟩
        have hvol_union : volume.real (B \ B') ≤ volume.real (B \ B₁) + volume.real (B₁ \ B') := by
          have h1 : volume (B \ B₁) < ⊤ :=
            lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hB_fin)
          have h2 : volume (B₁ \ B') < ⊤ :=
            lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hB₁_fin)
          exact (measureReal_mono hdiff_sub (measure_union_lt_top h1 h2).ne).trans
            (measureReal_union_le _ _)
        have hIoc_split : θ d + ∑ k ∈ Finset.Ioc d' d₁, θ k ≤ ∑ k ∈ Finset.Ioc d' d, θ k := by
          have hsub : Finset.Ioc d' d₁ ⊆ Finset.Ioc d' (d - 1) :=
            Finset.Ioc_subset_Ioc_right (by omega)
          have hle1 : ∑ k ∈ Finset.Ioc d' d₁, θ k ≤ ∑ k ∈ Finset.Ioc d' (d - 1), θ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hθ k
          have hd'_lt_d : d' < d := hd'.trans_lt hd₁_lt
          have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le d') hd'_lt_d
          have hIoc_d : Finset.Ioc d' d = insert d (Finset.Ioc d' (d - 1)) := by
            ext k
            simp only [Finset.mem_Ioc, Finset.mem_insert]
            constructor <;> intro hk <;> omega
          have hd_nmem : d ∉ Finset.Ioc d' (d - 1) := by simp only [Finset.mem_Ioc]; omega
          rw [hIoc_d, Finset.sum_insert hd_nmem]
          linarith
        rw [hB₁_diff] at hvol_union
        linarith
      · intro u huB' j
        have huB₁ : u ∈ B₁ := hB'_sub huB'
        have h1 := hC₁ (roundingVec z u) ⟨u, huB₁, rfl⟩ j
        have h2 : ∀ i : Fin d₁, (roundingVec z u (ι₁ i) : ℝ) =
            ∑ l : Fin d', (C₂ i l : ℝ) * (roundingVec (z ∘ ι) u l : ℝ) := fun i ↦ by
          simpa only [roundingVec_apply, ι, Function.comp_apply,
            Function.Embedding.trans_apply] using hB'_rep u huB' i
        rw [h1]
        simp_rw [h2, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [C, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem exists_robustFullRank_descent {d : ℕ} {B : Set ℝ} (hB_meas : MeasurableSet B)
    (hB_fin : volume B ≠ ⊤) (z : Fin d → ℝ) (θ : ℕ → ℝ) (hθ : ∀ k, 0 ≤ θ k) :
    ∃ (d' : ℕ) (_hd' : d' ≤ d) (ι : Fin d' ↪ Fin d) (B' : Set ℝ)
      (C : Fin d → Fin d' → ℚ),
      MeasurableSet B' ∧ B' ⊆ B ∧
      IsRobustFullRank B' (z ∘ ι) (θ d') ∧
      volume.real (B \ B') ≤ ∑ k ∈ Finset.Ioc d' d, θ k ∧
      (∀ u ∈ B', ∀ j : Fin d,
        (roundingVec z u j : ℝ) = ∑ i : Fin d', (C j i : ℝ) * (roundingVec (z ∘ ι) u i : ℝ)) ∧
      (¬ IsRobustFullRank B z (θ d) → d' < d) :=
  exists_robustFullRank_descent_aux d hB_meas hB_fin z θ hθ

end HyperplaneAndDescent

/-! ### 3. Dual Lattice Denominators and CGAP Embedding -/

section DualSublatticeAndCGAP

private lemma exists_pos_nat_smul_mem_dual {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (hL_sub : L ≤ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice)
    (q : Fin d → ℚ) :
    ∃ k : ℕ, 1 ≤ k ∧ WithLp.toLp 2 (fun j ↦ ((k : ℝ) * (q j : ℝ))) ∈ ZLattice.dual L := by
  let D : ℕ := ∏ j : Fin d, (q j).den
  have hD_pos : 1 ≤ D := Finset.prod_pos fun j _ ↦ (q j).pos
  refine ⟨D, hD_pos, ?_⟩
  rw [ZLattice.mem_dual]
  intro u hu
  obtain ⟨n, hn⟩ := (Matrix.mem_euclideanColLattice_iff _ _).mp (hL_sub hu)
  have hcoord : ∀ j : Fin d, u j = (n j : ℝ) := fun j ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hn
    simpa using this.symm
  have hdiv : ∀ j : Fin d, ∃ m : ℤ, ((D : ℝ) * (q j : ℝ)) = (m : ℝ) := fun j ↦ by
    have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(t : ℤ) * (q j).num, ?_⟩
    have hD_eq : (D : ℝ) = (q j).den * t := by exact_mod_cast ht
    have hq_eq : (q j : ℝ) = ((q j).num : ℝ) / ((q j).den : ℝ) := Rat.cast_def (q j)
    have hden_ne : ((q j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).pos.ne'
    rw [hD_eq, hq_eq]
    push_cast
    field_simp [hden_ne]
  choose m hm using hdiv
  refine ⟨∑ j : Fin d, m j * n j, ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, hm j, hcoord j]
  ring

private lemma exists_min_pos_nat_smul_mem_dual_aux {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (q : Fin d → ℚ) {M : ℕ} (hM_pos : 0 < (M : ℝ))
    (hM_mem : WithLp.toLp 2 (fun j ↦ ((M : ℝ) * (q j : ℝ))) ∈ ZLattice.dual L)
    (hM_min : ∀ k : ℕ, 1 ≤ k →
      WithLp.toLp 2 (fun j ↦ ((k : ℝ) * (q j : ℝ))) ∈ ZLattice.dual L → M ≤ k)
    (L' : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (hL'_le : L' ≤ L)
    (hL'_iff : ∀ u : EuclideanSpace ℝ (Fin d), u ∈ L' ↔
      u ∈ L ∧ ∃ k : ℤ, (∑ j : Fin d, (q j : ℝ) * u j) = k) :
    ZLattice.covolume L' volume = (M : ℝ) * ZLattice.covolume L volume := by
  have hinner_eq : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin d)),
      inner ℝ (WithLp.toLp 2 (fun j ↦ c * (q j : ℝ))) u = c * ∑ j : Fin d, (q j : ℝ) * u j := by
    intro c u
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; ring
  have hround_int : ∀ u : L,
      (round ((M : ℝ) * ∑ j : Fin d, (q j : ℝ) * (u : EuclideanSpace ℝ (Fin d)) j) : ℝ) =
        (M : ℝ) * ∑ j : Fin d, (q j : ℝ) * (u : EuclideanSpace ℝ (Fin d)) j := fun u ↦ by
    obtain ⟨m, hm⟩ := (ZLattice.mem_dual).mp hM_mem (u : EuclideanSpace ℝ (Fin d)) u.property
    rw [hinner_eq] at hm
    rw [hm, round_intCast]
  let fZ : L →+ ℤ :=
    { toFun := fun u ↦ round ((M : ℝ) * ∑ j : Fin d, (q j : ℝ) * (u : EuclideanSpace ℝ (Fin d)) j)
      map_zero' := by simp
      map_add' := fun u v ↦ by
        have hadd : (M : ℝ) * ∑ j : Fin d, (q j : ℝ) *
            ((u + v : L) : EuclideanSpace ℝ (Fin d)) j =
            (((round ((M : ℝ) * ∑ j : Fin d, (q j : ℝ) * (u : EuclideanSpace ℝ (Fin d)) j) +
              round ((M : ℝ) * ∑ j : Fin d, (q j : ℝ) * (v : EuclideanSpace ℝ (Fin d)) j) : ℤ)) :
              ℝ) := by
          push_cast
          rw [hround_int u, hround_int v]
          simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hadd, round_intCast] }
  let φ : L →+ ZMod M := (Int.castAddHom (ZMod M)).comp fZ
  have hφ_ker : φ.ker = (L'.submoduleOf L).toAddSubgroup := by
    ext u
    change ((fZ u : ℤ) : ZMod M) = 0 ↔ (u : EuclideanSpace ℝ (Fin d)) ∈ L'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hL'_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨u.property, k, ?_⟩
      have h1 := hround_int u
      have h2 : (fZ u : ℝ) = (M : ℝ) * (k : ℝ) := by exact_mod_cast hk
      change (fZ u : ℝ) = (M : ℝ) * ∑ j : Fin d, (q j : ℝ) * (u : EuclideanSpace ℝ (Fin d)) j at h1
      exact mul_left_cancel₀ hM_pos.ne' (h1.symm.trans h2)
    · rintro ⟨_, k, hk⟩
      refine ⟨k, ?_⟩
      rw [← @Int.cast_inj ℝ]
      dsimp only [fZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hround_int u, hk]
      push_cast; rfl
  have hφ_surj : Function.Surjective φ := by
    let S_Z : Set ℤ := insert (M : ℤ) (Set.range fZ)
    let I_Z : Submodule ℤ ℤ := Submodule.span ℤ S_Z
    let gZ : ℤ := Submodule.IsPrincipal.generator I_Z
    let g : ℕ := gZ.natAbs
    have hg_mem : (g : ℤ) ∈ I_Z := by
      have hg0 := Submodule.IsPrincipal.generator_mem I_Z
      rcases Int.natAbs_eq gZ with hpos | hneg
      · exact hpos ▸ hg0
      · have : (g : ℤ) = (-1 : ℤ) • gZ := by
          rw [smul_eq_mul, neg_one_mul, hneg, neg_neg]
        rw [this]; exact Submodule.smul_mem _ _ hg0
    have hM_dvd : g ∣ M := by
      have hM_mem : (M : ℤ) ∈ I_Z := Submodule.subset_span (Or.inl rfl)
      obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I_Z).mp hM_mem
      have hdvd : gZ ∣ (M : ℤ) := ⟨k, by rw [hk, smul_eq_mul, mul_comm]⟩
      exact Int.natAbs_dvd_natAbs.mpr hdvd
    have hM_nat_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      simp [hM0] at hM_pos
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hM_dvd hM_nat_pos
    have hfZ_dvd : ∀ u : L, (g : ℤ) ∣ fZ u := fun u ↦ by
      have hu_mem : fZ u ∈ I_Z := Submodule.subset_span (Or.inr ⟨u, rfl⟩)
      obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I_Z).mp hu_mem
      have hdvd : gZ ∣ fZ u := ⟨k, by rw [hk, smul_eq_mul, mul_comm]⟩
      exact Int.natAbs_dvd.mpr hdvd
    let M' : ℕ := M / g
    have hM'_pos : 1 ≤ M' := Nat.div_pos (Nat.le_of_dvd hM_nat_pos hM_dvd) hg_pos
    have hM'_mem : WithLp.toLp 2 (fun j ↦ ((M' : ℝ) * (q j : ℝ))) ∈ ZLattice.dual L := by
      rw [ZLattice.mem_dual]
      intro u huL
      obtain ⟨k, hk⟩ := hfZ_dvd ⟨u, huL⟩
      refine ⟨k, ?_⟩
      rw [hinner_eq]
      have h1 := hround_int ⟨u, huL⟩
      have h2 : (fZ ⟨u, huL⟩ : ℝ) = (g : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have hM_eq : (M : ℝ) = (g : ℝ) * (M' : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hM_dvd).symm
      have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
      change (fZ ⟨u, huL⟩ : ℝ) = (M : ℝ) * ∑ j : Fin d, (q j : ℝ) * u j at h1
      rw [h2, hM_eq, mul_assoc] at h1
      exact (mul_left_cancel₀ hg_posR.ne' h1).symm
    have hM_le_M' : M ≤ M' := hM_min M' hM'_pos hM'_mem
    have hg_eq1 : g = 1 := by
      have hdiv : M / g = M := le_antisymm (Nat.div_le_self M g) hM_le_M'
      by_contra hne
      have hg2 : 2 ≤ g := by omega
      have hlt : M / g < M := Nat.div_lt_self hM_nat_pos hg2
      omega
    have h1_mem : (1 : ℤ) ∈ I_Z := by
      have hg1 : (g : ℤ) = 1 := by exact_mod_cast hg_eq1
      exact hg1 ▸ hg_mem
    have hrange_eq : ∀ y : ℤ, y ∈ I_Z → ∃ (c₀ : ℤ) (u : L), y = c₀ * M + fZ u := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | ⟨u, rfl⟩
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, u, by simp⟩
      | zero => exact ⟨0, 0, by simp⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        obtain ⟨c₁, u₁, rfl⟩ := ih₁
        obtain ⟨c₂, u₂, rfl⟩ := ih₂
        refine ⟨c₁ + c₂, u₁ + u₂, ?_⟩
        rw [map_add]; ring
      | smul a x _ ih =>
        obtain ⟨c, u, rfl⟩ := ih
        refine ⟨a * c, a • u, ?_⟩
        simp only [smul_eq_mul, map_zsmul]; ring
    obtain ⟨c₀, u₀, h1_eq⟩ := hrange_eq 1 h1_mem
    intro zmod_y
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective zmod_y
    refine ⟨k • u₀, ?_⟩
    change ((fZ (k • u₀) : ℤ) : ZMod M) = (k : ZMod M)
    have hfu₀ : ((fZ u₀ : ℤ) : ZMod M) = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod M) h1_eq
      push_cast at h
      simpa using h.symm
    simp only [map_zsmul, zsmul_eq_mul, Int.cast_id, Int.cast_mul, hfu₀, mul_one]
  have hL'_disc : DiscreteTopology L' := by
    let f : L' → L := Set.inclusion hL'_le
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    rw [← show f ⁻¹' {f x} = {x} from by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
      exact ⟨fun h ↦ Subtype.ext (congrArg (fun w : L ↦ (w : EuclideanSpace ℝ (Fin d))) h),
        fun h ↦ by rw [h]⟩]
    exact (isOpen_discrete {f x}).preimage (continuous_subtypeVal.subtype_mk _)
  have hL'_lat : IsZLattice ℝ L' := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← (inferInstance : IsZLattice ℝ L).span_top, Submodule.span_le]
    intro u huL
    have hMuL' : (M : ℤ) • u ∈ L' := by
      rw [hL'_iff]
      refine ⟨L.smul_mem (M : ℤ) huL, ?_⟩
      obtain ⟨m, hm⟩ := (ZLattice.mem_dual).mp hM_mem u huL
      rw [hinner_eq] at hm
      refine ⟨m, ?_⟩
      have hsmul : ∀ j : Fin d, ((M : ℤ) • u) j = (M : ℝ) * u j := fun j ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ (M : ℤ) u]; rfl
      simp_rw [hsmul, show ∀ j : Fin d, (q j : ℝ) * ((M : ℝ) * u j) =
          (M : ℝ) * ((q j : ℝ) * u j) from fun _ ↦ by ring, ← Finset.mul_sum, hm]
    have hsp : ((M : ℤ) • u) ∈ Submodule.span ℝ (L' : Set (EuclideanSpace ℝ (Fin d))) :=
      Submodule.subset_span hMuL'
    have heq : u = (M : ℝ)⁻¹ • ((M : ℤ) • u) := by
      rw [← Int.cast_smul_eq_zsmul ℝ (M : ℤ) u, Int.cast_natCast, smul_smul,
        inv_mul_cancel₀ hM_pos.ne', one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ hsp
  have hrel : L'.toAddSubgroup.relIndex L.toAddSubgroup = M := by
    have hcard_eq : Nat.card (L ⧸ L'.submoduleOf L) = L'.toAddSubgroup.relIndex L.toAddSubgroup :=
      rfl
    have hequiv : (L ⧸ φ.ker) ≃+ ZMod M := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
    have hker_eq : (L ⧸ L'.submoduleOf L) ≃+ (L ⧸ φ.ker) :=
      QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm
    rw [← hcard_eq, Nat.card_congr (hker_eq.trans hequiv).toEquiv, Nat.card_zmod]
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' L' L hL'_le
  rw [hrel] at hdiv
  have hL_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  rw [← (div_eq_iff hL_pos.ne').mp hdiv]

theorem exists_min_pos_nat_smul_mem_dual {d : ℕ} (_hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL_sub : L ≤ (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice)
    (q : Fin d → ℚ)
    (hq_nmem : WithLp.toLp 2 (fun j ↦ (q j : ℝ)) ∉ (ZLattice.dual L : Set _)) :
    ∃ (M : ℕ) (L' : Submodule ℤ (EuclideanSpace ℝ (Fin d))),
      2 ≤ M ∧
      (WithLp.toLp 2 (fun j ↦ ((M : ℝ) * (q j : ℝ))) ∈ ZLattice.dual L) ∧
      (∀ k : ℕ, 1 ≤ k →
        WithLp.toLp 2 (fun j ↦ ((k : ℝ) * (q j : ℝ))) ∈ ZLattice.dual L → M ≤ k) ∧
      (∀ u : EuclideanSpace ℝ (Fin d), u ∈ L →
        (¬ ∃ k : ℤ, (∑ j : Fin d, (q j : ℝ) * u j) = k) →
        (1 : ℝ) / M ≤ _root_.ProbabilityTheory.torusDist (∑ j : Fin d, (q j : ℝ) * u j)) ∧
      L' ≤ L ∧
      (∀ u ∈ L', ∃ k : ℤ, (∑ j : Fin d, (q j : ℝ) * u j) = k) ∧
      (∀ u ∈ L, (∃ k : ℤ, (∑ j : Fin d, (q j : ℝ) * u j) = k) → u ∈ L') ∧
      ∃ (_ : DiscreteTopology L'), IsZLattice ℝ L' ∧
      ZLattice.covolume L' volume = (M : ℝ) * ZLattice.covolume L volume := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ WithLp.toLp 2 (fun j ↦ ((k : ℝ) * (q j : ℝ))) ∈ ZLattice.dual L :=
    exists_pos_nat_smul_mem_dual L hL_sub q
  let M : ℕ := Nat.find hex
  have hM_spec : 1 ≤ M ∧ WithLp.toLp 2 (fun j ↦ ((M : ℝ) * (q j : ℝ))) ∈ ZLattice.dual L :=
    Nat.find_spec hex
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    have hM1 : M = 1 := by omega
    apply hq_nmem
    have hmem := hM_spec.2
    rw [hM1, Nat.cast_one] at hmem
    have hmem' : WithLp.toLp 2 (fun j ↦ (q j : ℝ)) ∈ ZLattice.dual L := by
      simpa only [one_mul] using hmem
    exact SetLike.mem_coe.mpr hmem'
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hinner_eq : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin d)),
      inner ℝ (WithLp.toLp 2 (fun j ↦ c * (q j : ℝ))) u = c * ∑ j : Fin d, (q j : ℝ) * u j := by
    intro c u
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; ring
  have htorus : ∀ u : EuclideanSpace ℝ (Fin d), u ∈ L →
      (¬ ∃ k : ℤ, (∑ j : Fin d, (q j : ℝ) * u j) = k) →
      (1 : ℝ) / M ≤ _root_.ProbabilityTheory.torusDist (∑ j : Fin d, (q j : ℝ) * u j) := by
    intro u huL hnot
    obtain ⟨m, hm⟩ := (ZLattice.mem_dual).mp hM_spec.2 u huL
    rw [hinner_eq] at hm
    set x : ℝ := ∑ j : Fin d, (q j : ℝ) * u j
    have hne : m - (M : ℤ) * round x ≠ 0 := by
      intro h0
      apply hnot
      refine ⟨round x, ?_⟩
      have hm_eq : (m : ℝ) = (M : ℝ) * (round x : ℝ) := by exact_mod_cast sub_eq_zero.mp h0
      have hMx : (M : ℝ) * x = (M : ℝ) * (round x : ℝ) := hm.trans hm_eq
      exact mul_left_cancel₀ hM_pos.ne' hMx
    have h1 : (1 : ℝ) ≤ |((m - (M : ℤ) * round x : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    have hdiff : x - (round x : ℝ) = ((m - (M : ℤ) * round x : ℤ) : ℝ) / (M : ℝ) := by
      push_cast
      rw [← hm]
      field_simp [hM_pos.ne']
    rw [_root_.ProbabilityTheory.torusDist_def, hdiff, abs_div, abs_of_pos hM_pos]
    exact div_le_div_of_nonneg_right h1 hM_pos.le
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {u | u ∈ L ∧ ∃ k : ℤ, (∑ j : Fin d, (q j : ℝ) * u j) = k}
      zero_mem' := ⟨L.zero_mem, 0, by simp⟩
      add_mem' := by
        rintro u v ⟨huL, ku, hku⟩ ⟨hvL, kv, hkv⟩
        refine ⟨L.add_mem huL hvL, ku + kv, ?_⟩
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, hku, hkv, Int.cast_add]
      smul_mem' := by
        rintro a u ⟨huL, k, hk⟩
        refine ⟨L.smul_mem a huL, a * k, ?_⟩
        have hsmul : ∀ j : Fin d, (a • u) j = (a : ℝ) * u j := fun j ↦ by
          rw [← Int.cast_smul_eq_zsmul ℝ a u]
          rfl
        simp_rw [hsmul, show ∀ j : Fin d, (q j : ℝ) * ((a : ℝ) * u j) =
            (a : ℝ) * ((q j : ℝ) * u j) from fun _ ↦ by ring,
          ← Finset.mul_sum, hk, Int.cast_mul] }
  have hL'_le : L' ≤ L := fun _ hu ↦ hu.1
  have hL'_iff : ∀ u : EuclideanSpace ℝ (Fin d), u ∈ L' ↔
      u ∈ L ∧ ∃ k : ℤ, (∑ j : Fin d, (q j : ℝ) * u j) = k := fun _ ↦ Iff.rfl
  have hL'_disc : DiscreteTopology L' := by
    let f : L' → L := Set.inclusion hL'_le
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    rw [← show f ⁻¹' {f x} = {x} from by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
      exact ⟨fun h ↦ Subtype.ext (congrArg (fun w : L ↦ (w : EuclideanSpace ℝ (Fin d))) h),
        fun h ↦ by rw [h]⟩]
    exact (isOpen_discrete {f x}).preimage (continuous_subtypeVal.subtype_mk _)
  have hL'_lat : IsZLattice ℝ L' := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← (inferInstance : IsZLattice ℝ L).span_top, Submodule.span_le]
    intro u huL
    have hMuL' : (M : ℤ) • u ∈ L' := by
      refine ⟨L.smul_mem (M : ℤ) huL, ?_⟩
      obtain ⟨m, hm⟩ := (ZLattice.mem_dual).mp hM_spec.2 u huL
      rw [hinner_eq] at hm
      refine ⟨m, ?_⟩
      have hsmul : ∀ j : Fin d, ((M : ℤ) • u) j = (M : ℝ) * u j := fun j ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ (M : ℤ) u]; rfl
      simp_rw [hsmul, show ∀ j : Fin d, (q j : ℝ) * ((M : ℝ) * u j) =
          (M : ℝ) * ((q j : ℝ) * u j) from fun _ ↦ by ring, ← Finset.mul_sum, hm]
    have hsp : ((M : ℤ) • u) ∈ Submodule.span ℝ (L' : Set (EuclideanSpace ℝ (Fin d))) :=
      Submodule.subset_span hMuL'
    have heq : u = (M : ℝ)⁻¹ • ((M : ℤ) • u) := by
      rw [← Int.cast_smul_eq_zsmul ℝ (M : ℤ) u, Int.cast_natCast, smul_smul,
        inv_mul_cancel₀ hM_pos.ne', one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ hsp
  have hcov := exists_min_pos_nat_smul_mem_dual_aux L q hM_pos hM_spec.2
    (fun k hk1 hkmem ↦ Nat.find_min' hex ⟨hk1, hkmem⟩) L' hL'_le hL'_iff
  exact ⟨M, L', hM_ge2, hM_spec.2, fun k hk1 hkmem ↦ Nat.find_min' hex ⟨hk1, hkmem⟩, htorus,
    hL'_le, fun _ hu ↦ hu.2, fun u huL hk ↦ ⟨huL, hk⟩, hL'_disc, hL'_lat, hcov⟩

private lemma exists_zBasis_fin {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L] :
    Nonempty (Basis (Fin d) ℤ L) := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b0 := Module.Free.chooseBasis ℤ L
  let b0R : Basis (Module.Free.ChooseBasisIndex ℤ L) ℝ (EuclideanSpace ℝ (Fin d)) :=
    b0.ofZLatticeBasis ℝ L
  let instFin : Fintype (Module.Free.ChooseBasisIndex ℤ L) :=
    FiniteDimensional.fintypeBasisIndex b0R
  have hcard : @Fintype.card (Module.Free.ChooseBasisIndex ℤ L) instFin = d := by
    simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis b0R).symm
  let e_idx : Fin d ≃ Module.Free.ChooseBasisIndex ℤ L :=
    (@Fintype.equivFinOfCardEq _ instFin d hcard).symm
  exact ⟨b0.reindex e_idx.symm⟩

private def basisLinEquiv {d : ℕ} (bR : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equiv bR (Equiv.refl (Fin d))

private lemma basisLinEquiv_toLp_int {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin d) ℤ L) (ν : Fin d → ℤ) :
    basisLinEquiv (b.ofZLatticeBasis ℝ L) (WithLp.toLp 2 (fun j ↦ (ν j : ℝ))) =
      ((∑ j : Fin d, ν j • b j : L) : EuclideanSpace ℝ (Fin d)) := by
  let e : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let bR := b.ofZLatticeBasis ℝ L
  have hφ : WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) = ∑ j : Fin d, (ν j : ℝ) • e j := by
    ext i
    change (ν i : ℝ) = EuclideanSpace.proj i (∑ j : Fin d, (ν j : ℝ) • e j)
    rw [map_sum]
    simp [e]
  have hT_e : ∀ j : Fin d, basisLinEquiv bR (e j) = bR j := fun j ↦
    e.equiv_apply j bR (Equiv.refl (Fin d))
  have hsumL : ((∑ j : Fin d, ν j • b j : L) : EuclideanSpace ℝ (Fin d)) =
      ∑ j : Fin d, (ν j : ℝ) • bR j := by
    change L.subtype (∑ j : Fin d, ν j • b j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul L.subtype, ← Int.cast_smul_eq_zsmul ℝ]
    exact congrArg ((ν j : ℝ) • ·) (b.ofZLatticeBasis_apply ℝ L j).symm
  rw [hφ, map_sum, hsumL]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, hT_e j]

private lemma isCGAP_of_dualLattice_convex_with_basis {d m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin d) ℤ L)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (hV_symm : ∀ x ∈ V, -x ∈ V) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ V)
    (hVL_fin : (V ∩ (L : Set (EuclideanSpace ℝ (Fin d)))).Finite)
    (hVL_card : (V ∩ (L : Set (EuclideanSpace ℝ (Fin d)))).ncard ≤ m)
    (z : Fin d → ℝ) :
    _root_.ProbabilityTheory.IsCGAP d m
      {x : ℝ | ∃ q ∈ V ∩ (L : Set (EuclideanSpace ℝ (Fin d))), x = ∑ j : Fin d, q j * z j} := by
  let bR : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := b.ofZLatticeBasis ℝ L
  let T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := basisLinEquiv bR
  let h_vec : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ ∑ i : Fin d, bR j i * z i)
  let V' : Set (EuclideanSpace ℝ (Fin d)) := T ⁻¹' V
  have hT_cont : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hV'_cl : IsClosed V' := hV_closed.preimage hT_cont
  have hV'_conv : Convex ℝ V' := hV_conv.linear_preimage T.toLinearMap
  have hV'_symm : ∀ x ∈ V', -x ∈ V' := fun x hx ↦ by
    change T (-x) ∈ V
    rw [map_neg]
    exact hV_symm _ hx
  have hV'_0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ V' := by
    change T 0 ∈ V
    simpa [map_zero] using h0
  let φZ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun ν ↦ WithLp.toLp 2 (fun j ↦ (ν j : ℝ))
  have hT_φZ : ∀ ν : Fin d → ℤ,
      T (φZ ν) = ((∑ j : Fin d, ν j • b j : L) : EuclideanSpace ℝ (Fin d)) :=
    basisLinEquiv_toLp_int L b
  have hmap_inj : Function.Injective (T ∘ φZ) := by
    intro ν₁ ν₂ heq
    dsimp only [Function.comp_apply] at heq
    rw [hT_φZ, hT_φZ] at heq
    have heqL : ∑ j : Fin d, ν₁ j • b j = ∑ j : Fin d, ν₂ j • b j := Subtype.ext heq
    ext j
    have hrep := congrArg (fun x : L ↦ b.repr x j) heqL
    simpa [map_sum, map_zsmul, Finsupp.single_apply] using hrep
  let S_int : Set (Fin d → ℤ) := {ν : Fin d → ℤ | φZ ν ∈ V'}
  have himg_eq : (T ∘ φZ) '' S_int = V ∩ (L : Set (EuclideanSpace ℝ (Fin d))) := by
    ext q
    constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨hν, ?_⟩
      dsimp only [Function.comp_apply]
      rw [hT_φZ]
      exact (∑ j : Fin d, ν j • b j).property
    · rintro ⟨hqV, hqL⟩
      let qL : L := ⟨q, hqL⟩
      let ν : Fin d → ℤ := fun j ↦ b.repr qL j
      refine ⟨ν, ?_, ?_⟩
      · change T (φZ ν) ∈ V
        rw [hT_φZ]
        have hsum : ∑ j : Fin d, ν j • b j = qL := b.sum_repr qL
        simpa [hsum] using hqV
      · dsimp only [Function.comp_apply]
        rw [hT_φZ]
        have hsum : ∑ j : Fin d, ν j • b j = qL := b.sum_repr qL
        exact congrArg Subtype.val hsum
  have hS_fin : S_int.Finite := hVL_fin.preimage hmap_inj.injOn |>.subset fun ν hν ↦ by
    rw [Set.mem_preimage, ← himg_eq]
    exact ⟨ν, hν, rfl⟩
  have hS_card : S_int.ncard ≤ m := by
    rw [← Set.ncard_image_of_injective S_int hmap_inj, himg_eq]
    exact hVL_card
  refine ⟨h_vec, V', hV'_cl, hV'_conv, hV'_symm, hV'_0, hS_fin, hS_card, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  have hdot : ∀ ν : Fin d → ℤ,
      ∑ j : Fin d, (ν j : ℝ) * h_vec j = ∑ i : Fin d, (T (φZ ν)) i * z i := fun ν ↦ by
    have hcoord : ∀ i : Fin d, (T (φZ ν)) i = ∑ j : Fin d, (ν j : ℝ) * bR j i := fun i ↦ by
      rw [hT_φZ]
      have hsumL : ((∑ j : Fin d, ν j • b j : L) : EuclideanSpace ℝ (Fin d)) =
          ∑ j : Fin d, (ν j : ℝ) • bR j := by
        change L.subtype (∑ j : Fin d, ν j • b j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul L.subtype, ← Int.cast_smul_eq_zsmul ℝ]
        exact congrArg ((ν j : ℝ) • ·) (b.ofZLatticeBasis_apply ℝ L j).symm
      rw [hsumL]
      change EuclideanSpace.proj i (∑ j : Fin d, (ν j : ℝ) • bR j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    simp_rw [hcoord, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [h_vec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : q ∈ (T ∘ φZ) '' S_int := himg_eq.symm ▸ hq
    obtain ⟨ν, hν, rfl⟩ := hq'
    exact ⟨ν, hν, (hdot ν).symm⟩
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨T (φZ ν), ?_, hdot ν⟩
    rw [← himg_eq]
    exact ⟨ν, hν, rfl⟩

theorem isCGAP_of_dualLattice_convex {d r m : ℕ} (_hd : 1 ≤ d) (hdr : d ≤ r)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (hV_symm : ∀ x ∈ V, -x ∈ V) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ V)
    (hVL_fin : (V ∩ (L : Set (EuclideanSpace ℝ (Fin d)))).Finite)
    (hVL_card : (V ∩ (L : Set (EuclideanSpace ℝ (Fin d)))).ncard ≤ m)
    (z : Fin d → ℝ) :
    _root_.ProbabilityTheory.IsCGAP r m
      {x : ℝ | ∃ q ∈ V ∩ (L : Set (EuclideanSpace ℝ (Fin d))), x = ∑ j : Fin d, q j * z j} := by
  obtain ⟨b⟩ := exists_zBasis_fin L
  exact (isCGAP_of_dualLattice_convex_with_basis L b hV_closed hV_conv hV_symm h0 hVL_fin hVL_card
    z).mono_r hdr

end DualSublatticeAndCGAP

end PaperLib.ProbabilityTheory
