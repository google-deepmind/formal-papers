module

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.Analysis.Toeplitz.Distribution
public import PaperLib.Analysis.Toeplitz.Matrix
public import PaperLib.Analysis.Toeplitz.TorusFourier

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Riemann Grid Approximation and Multilevel Circulant Matrices

This module develops uniform Riemann grid averages on `MeasureTheory.posPiBox k` and the theory of
multilevel circulant matrices over `ℂ`, including their unitary diagonalization by the multilevel
discrete Fourier transform `Matrix.kronUnitaryDFT` and their low-rank difference bound relative to
`Matrix.multilevelToeplitz`.

## Main declarations

* **Riemann grid convergence (`MeasureTheory`)**: `MeasureTheory.torusGridPt`,
  `MeasureTheory.torusGridPt_def`, `MeasureTheory.torusGridPt_apply`, and
  `MeasureTheory.tendsto_avg_torusGridPt_posPiBox`.
* **Multilevel circulant matrices and DFT diagonalization (`Matrix`)**:
  `Matrix.cyclicShift1D`, `Matrix.cyclicShift1D_def`, `Matrix.cyclicShift1D_apply`,
  `Matrix.kronUnitaryDFT`, `Matrix.kronUnitaryDFT_def`,
  `Matrix.kronUnitaryDFT_mem_unitaryGroup`, `Matrix.multilevelCirculant`,
  `Matrix.multilevelCirculant_def`,
  `Matrix.conjTranspose_kronUnitaryDFT_mul_multilevelCirculant_mul_kronUnitaryDFT`,
  `Matrix.isHermitian_multilevelCirculant_of_real`, and
  `Matrix.rank_multilevelToeplitz_sub_multilevelCirculant_le`.

## References

* Paola Ferrari, Isabella Furci, Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz
  structures and spectral distribution results for the related matrix-sequences*,
  arXiv:2011.10835 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Kronecker Matrix

/-! ### 1. Riemann Grid Approximation on `MeasureTheory.posPiBox` -/

namespace MeasureTheory

section RiemannGrid

/-- Regular grid point `i ↦ 2\pi * (a i) / (n i)` on `[0, 2\pi)^k`. -/
def torusGridPt {k : ℕ} (n : Fin k → ℕ) (a : ∀ i : Fin k, Fin (n i)) : Fin k → ℝ :=
  fun i ↦ 2 * Real.pi * ((a i).val : ℝ) / (n i : ℝ)

theorem torusGridPt_def {k : ℕ} (n : Fin k → ℕ) (a : ∀ i : Fin k, Fin (n i)) :
    torusGridPt n a = fun i ↦ 2 * Real.pi * ((a i).val : ℝ) / (n i : ℝ) := rfl

@[simp, grind =]
theorem torusGridPt_apply {k : ℕ} (n : Fin k → ℕ) (a : ∀ i : Fin k, Fin (n i)) (i : Fin k) :
    torusGridPt n a i = 2 * Real.pi * ((a i).val : ℝ) / (n i : ℝ) := rfl

private def posIcoBox (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) (2 * Real.pi)

private lemma posPiBox_ae_eq_posIcoBox (k : ℕ) :
    (posPiBox k : Set (Fin k → ℝ)) =ᵐ[volume] posIcoBox k := by
  rw [posPiBox_def, posIcoBox, volume_pi]
  exact Measure.pi_Ico_ae_eq_pi_Icc.symm

private def gridCell {k : ℕ} (n : Fin k → ℕ) (a : ∀ i : Fin k, Fin (n i)) : Set (Fin k → ℝ) :=
  Set.univ.pi fun i ↦
    Set.Ico (2 * Real.pi * ((a i).val : ℝ) / (n i : ℝ))
      (2 * Real.pi * (((a i).val + 1 : ℕ) : ℝ) / (n i : ℝ))

private lemma measurableSet_gridCell {k : ℕ} (n : Fin k → ℕ) (a : ∀ i : Fin k, Fin (n i)) :
    MeasurableSet (gridCell n a) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma torusGridPt_mem_posPiBox {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (a : ∀ i : Fin k, Fin (n i)) : torusGridPt n a ∈ posPiBox k := by
  rw [mem_posPiBox_iff]; intro i
  have hni : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
    (Nat.cast_nonneg _)) hni.le, ?_⟩
  rw [torusGridPt_apply, div_le_iff₀ hni]
  have hle : ((a i).val : ℝ) ≤ (n i : ℝ) := Nat.cast_le.mpr (a i).isLt.le
  nlinarith [Real.two_pi_pos]

private lemma gridCell_subset_posPiBox {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (a : ∀ i : Fin k, Fin (n i)) : gridCell n a ⊆ posPiBox k := by
  intro θ hθ
  rw [mem_posPiBox_iff]; intro i
  have hmem := hθ i (Set.mem_univ i)
  have hni : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
  have hle : (((a i).val + 1 : ℕ) : ℝ) ≤ (n i : ℝ) := Nat.cast_le.mpr (a i).isLt
  have h0 : 0 ≤ 2 * Real.pi * ((a i).val : ℝ) / (n i : ℝ) := by positivity
  have h2 : 2 * Real.pi * (((a i).val + 1 : ℕ) : ℝ) / (n i : ℝ) ≤ 2 * Real.pi := by
    rw [div_le_iff₀ hni]; nlinarith [Real.two_pi_pos]
  exact ⟨h0.trans hmem.1, hmem.2.le.trans h2⟩

private lemma iUnion_gridCell_eq_posIcoBox {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) :
    (⋃ a : ∀ i : Fin k, Fin (n i), gridCell n a) = posIcoBox k := by
  ext θ; constructor
  · rintro ⟨_, ⟨a, rfl⟩, hθ⟩ i hi
    have hmem := hθ i hi
    have hni : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
    have hle : (((a i).val + 1 : ℕ) : ℝ) ≤ (n i : ℝ) := Nat.cast_le.mpr (a i).isLt
    have h0 : 0 ≤ 2 * Real.pi * ((a i).val : ℝ) / (n i : ℝ) := by positivity
    have h2 : 2 * Real.pi * (((a i).val + 1 : ℕ) : ℝ) / (n i : ℝ) ≤ 2 * Real.pi := by
      rw [div_le_iff₀ hni]; nlinarith [Real.two_pi_pos]
    exact ⟨h0.trans hmem.1, hmem.2.trans_le h2⟩
  · intro hθ
    have hcoord (i : Fin k) : ∃ m : Fin (n i),
        2 * Real.pi * (m.val : ℝ) / (n i : ℝ) ≤ θ i ∧
          θ i < 2 * Real.pi * ((m.val + 1 : ℕ) : ℝ) / (n i : ℝ) := by
      have hmem := hθ i (Set.mem_univ i)
      have hni : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
      let t : ℝ := (n i : ℝ) * θ i / (2 * Real.pi)
      have ht_nn : 0 ≤ t := by positivity [hmem.1]
      have ht_lt : t < (n i : ℝ) := by
        dsimp only [t]
        rw [div_lt_iff₀ Real.two_pi_pos]
        exact mul_lt_mul_of_pos_left hmem.2 hni
      have hfl_lt : Nat.floor t < n i := (Nat.floor_lt ht_nn).mpr (by exact_mod_cast ht_lt)
      refine ⟨⟨Nat.floor t, hfl_lt⟩, ?_, ?_⟩
      · have hfl : ((Nat.floor t : ℕ) : ℝ) ≤ t := Nat.floor_le ht_nn
        rw [div_le_iff₀ hni]
        calc 2 * Real.pi * ((Nat.floor t : ℕ) : ℝ)
            ≤ 2 * Real.pi * t := mul_le_mul_of_nonneg_left hfl Real.two_pi_pos.le
          _ = θ i * (n i : ℝ) := by dsimp only [t]; field_simp [Real.two_pi_pos.ne']
      · have hfl : t < ((Nat.floor t + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one t
        rw [lt_div_iff₀ hni]
        calc θ i * (n i : ℝ) = 2 * Real.pi * t := by
              dsimp only [t]; field_simp [Real.two_pi_pos.ne']
          _ < 2 * Real.pi * ((Nat.floor t + 1 : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_left hfl Real.two_pi_pos
    choose a ha using hcoord
    exact Set.mem_iUnion.mpr ⟨a, fun i _ ↦ ha i⟩

private lemma pairwiseDisjoint_gridCell {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) :
    Pairwise fun a b ↦ Disjoint (gridCell n a) (gridCell n b) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro θ hθa hθb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  have ha := hθa i (Set.mem_univ i)
  have hb := hθb i (Set.mem_univ i)
  have hni : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hle : 2 * Real.pi * (((a i).val + 1 : ℕ) : ℝ) / (n i : ℝ) ≤
        2 * Real.pi * ((b i).val : ℝ) / (n i : ℝ) := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [ha.2, hb.1]
  · have hle : 2 * Real.pi * (((b i).val + 1 : ℕ) : ℝ) / (n i : ℝ) ≤
        2 * Real.pi * ((a i).val : ℝ) / (n i : ℝ) := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hb.2, ha.1]

private lemma volume_real_gridCell {k : ℕ} (n : Fin k → ℕ)
    (a : ∀ i : Fin k, Fin (n i)) :
    volume.real (gridCell n a) = (2 * Real.pi) ^ k / (∏ i, n i : ℝ) := by
  have hvol : volume (gridCell n a) =
      ENNReal.ofReal ((2 * Real.pi) ^ k / (∏ i, n i : ℝ)) := by
    rw [gridCell, volume_pi_pi]
    have hfac (i : Fin k) :
        volume (Set.Ico (2 * Real.pi * ((a i).val : ℝ) / (n i : ℝ))
          (2 * Real.pi * (((a i).val + 1 : ℕ) : ℝ) / (n i : ℝ))) =
          ENNReal.ofReal (2 * Real.pi / (n i : ℝ)) := by
      rw [Real.volume_Ico]
      congr 1; push_cast; ring
    simp_rw [hfac]
    have hnn (i : Fin k) : 0 ≤ 2 * Real.pi / (n i : ℝ) := by positivity
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn i]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]

/-- Riemann-sum convergence of uniform grid averages over `MeasureTheory.posPiBox k` for any
continuous function `G : (Fin k → ℝ) → ℂ`. -/
theorem tendsto_avg_torusGridPt_posPiBox {k : ℕ} {G : (Fin k → ℝ) → ℂ} (hG : Continuous G) :
    Tendsto
      (fun n : Fin k → ℕ ↦
        (∏ i, n i : ℂ)⁻¹ * ∑ a : ∀ i : Fin k, Fin (n i), G (torusGridPt n a))
      (Filter.multiIndexAtTop k)
      (𝓝 (((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in posPiBox k, G θ)) := by
  have huc : UniformContinuousOn G (posPiBox k) :=
    (isCompact_posPiBox k).uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hev_pos : ∀ᶠ n in Filter.multiIndexAtTop k, ∀ i : Fin k, 0 < n i :=
    Filter.eventually_multiIndexAtTop_iff.mpr
      ⟨1, fun n hn i ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have hev_step : ∀ᶠ n in Filter.multiIndexAtTop k, ∀ i : Fin k, 2 * Real.pi / (n i : ℝ) < δ := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / δ)
    refine Filter.eventually_multiIndexAtTop_iff.mpr ⟨max M 1, fun n hn i ↦ ?_⟩
    have hni_pos : (0 : ℝ) < (n i : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans (hn i)))
    have hM_lt : 2 * Real.pi / δ < (n i : ℝ) :=
      hM.trans_le (Nat.cast_le.mpr ((le_max_left M 1).trans (hn i)))
    rw [div_lt_iff₀ hni_pos]
    calc 2 * Real.pi = (2 * Real.pi / δ) * δ := by field_simp [hδ_pos.ne']
      _ < (n i : ℝ) * δ := mul_lt_mul_of_pos_right hM_lt hδ_pos
      _ = δ * (n i : ℝ) := mul_comm _ _
  filter_upwards [hev_pos, hev_step] with n hn hstep
  have hN_pos : 0 < ∏ i : Fin k, n i := Finset.prod_pos fun i _ ↦ hn i
  have hG_int_pi : IntegrableOn G (posPiBox k) volume :=
    hG.continuousOn.integrableOn_compact (isCompact_posPiBox k)
  have hG_int_cell (a : ∀ i : Fin k, Fin (n i)) : IntegrableOn G (gridCell n a) volume :=
    hG_int_pi.mono_set (gridCell_subset_posPiBox hn a)
  have hint_split : ∫ θ in posPiBox k, G θ = ∑ a, ∫ θ in gridCell n a, G θ := by
    rw [setIntegral_congr_set (posPiBox_ae_eq_posIcoBox k), ← iUnion_gridCell_eq_posIcoBox hn]
    exact integral_iUnion_fintype (measurableSet_gridCell n) (pairwiseDisjoint_gridCell hn)
      hG_int_cell
  have hsum_diff :
      (∏ i, n i : ℂ)⁻¹ * ∑ a : ∀ i : Fin k, Fin (n i), G (torusGridPt n a) -
        ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in posPiBox k, G θ =
      ((2 * Real.pi) ^ k : ℂ)⁻¹ *
        ∑ a : ∀ i : Fin k, Fin (n i), ∫ θ in gridCell n a, (G (torusGridPt n a) - G θ) := by
    have hterm (a : ∀ i : Fin k, Fin (n i)) :
        ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in gridCell n a, (G (torusGridPt n a) - G θ) =
          (∏ i, n i : ℂ)⁻¹ * G (torusGridPt n a) -
            ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in gridCell n a, G θ := by
      have hfin : volume (gridCell n a) < ⊤ :=
        lt_of_le_of_lt (measure_mono (gridCell_subset_posPiBox hn a))
          (by rw [volume_posPiBox]; exact ENNReal.ofReal_lt_top)
      have hconst_int : IntegrableOn (fun _ ↦ G (torusGridPt n a)) (gridCell n a) volume :=
        integrableOn_const (hs := hfin.ne)
      rw [integral_sub hconst_int (hG_int_cell a), setIntegral_const,
        volume_real_gridCell n a, Complex.real_smul, mul_sub]
      congr 1
      have h2pi : (2 * (Real.pi : ℂ)) ^ k ≠ 0 :=
        pow_ne_zero k (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hN_ne : (∏ i : Fin k, (n i : ℂ)) ≠ 0 := by exact_mod_cast hN_pos.ne'
      push_cast; field_simp [h2pi, hN_ne]
    have hrhs : ((2 * Real.pi) ^ k : ℂ)⁻¹ *
        ∑ a : ∀ i : Fin k, Fin (n i), ∫ θ in gridCell n a, (G (torusGridPt n a) - G θ) =
        (∏ i, n i : ℂ)⁻¹ * ∑ a : ∀ i : Fin k, Fin (n i), G (torusGridPt n a) -
          ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in posPiBox k, G θ := by
      rw [Finset.mul_sum]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hint_split]
    exact hrhs.symm
  rw [dist_eq_norm, hsum_diff, norm_mul, norm_inv, norm_pow,
    show ‖2 * (Real.pi : ℂ)‖ = 2 * Real.pi by simp]
  have hcell_bound (a : ∀ i : Fin k, Fin (n i)) :
      ‖∫ θ in gridCell n a, (G (torusGridPt n a) - G θ)‖ ≤
        (ε / 2) * ((2 * Real.pi) ^ k / (∏ i : Fin k, n i : ℝ)) := by
    have hsub_pt : ∀ θ ∈ gridCell n a, ‖G (torusGridPt n a) - G θ‖ ≤ ε / 2 := by
      intro θ hθ
      have hdist : dist (torusGridPt n a) θ < δ := by
        rcases k with _ | k'
        · have heq : torusGridPt n a = θ := Subsingleton.elim _ _
          simpa [heq] using hδ_pos
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
            (fun i ↦ dist (torusGridPt n a i) (θ i)) Finset.univ_nonempty
          have hcoord_lt : dist (torusGridPt n a i₀) (θ i₀) < δ := by
            have hmem := hθ i₀ (Set.mem_univ i₀)
            have hni : (0 : ℝ) < (n i₀ : ℝ) := Nat.cast_pos.mpr (hn i₀)
            rw [torusGridPt_apply, Real.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hmem.1)]
            have hup : θ i₀ - 2 * Real.pi * ((a i₀).val : ℝ) / (n i₀ : ℝ) <
                2 * Real.pi / (n i₀ : ℝ) := by
              have hlt := hmem.2
              have hdiff : 2 * Real.pi * (((a i₀).val + 1 : ℕ) : ℝ) / (n i₀ : ℝ) -
                  2 * Real.pi * ((a i₀).val : ℝ) / (n i₀ : ℝ) = 2 * Real.pi / (n i₀ : ℝ) := by
                push_cast; ring
              linarith
            exact hup.trans (hstep i₀)
          exact (dist_pi_lt_iff hδ_pos).mpr fun i ↦
            (hi₀ i (Finset.mem_univ i)).trans_lt hcoord_lt
      rw [← dist_eq_norm]
      exact (hδ _ (torusGridPt_mem_posPiBox hn a) _ (gridCell_subset_posPiBox hn a hθ) hdist).le
    have hfin : volume (gridCell n a) < ⊤ :=
      lt_of_le_of_lt (measure_mono (gridCell_subset_posPiBox hn a))
        (by rw [volume_posPiBox]; exact ENNReal.ofReal_lt_top)
    calc ‖∫ θ in gridCell n a, (G (torusGridPt n a) - G θ)‖
        ≤ (ε / 2) * volume.real (gridCell n a) := norm_setIntegral_le_of_norm_le_const hfin hsub_pt
      _ = (ε / 2) * ((2 * Real.pi) ^ k / (∏ i : Fin k, n i : ℝ)) := by
          rw [volume_real_gridCell n a]
  calc ((2 * Real.pi) ^ k)⁻¹ * ‖∑ a : ∀ i : Fin k, Fin (n i),
          ∫ θ in gridCell n a, (G (torusGridPt n a) - G θ)‖
      ≤ ((2 * Real.pi) ^ k)⁻¹ * ∑ a : ∀ i : Fin k, Fin (n i),
          ‖∫ θ in gridCell n a, (G (torusGridPt n a) - G θ)‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ ((2 * Real.pi) ^ k)⁻¹ * ∑ _a : ∀ i : Fin k, Fin (n i),
          ((ε / 2) * ((2 * Real.pi) ^ k / (∏ i : Fin k, n i : ℝ))) := by
        gcongr with a; exact hcell_bound a
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        have h2pi : (2 * Real.pi) ^ k ≠ 0 := by positivity
        have hN_ne : (∏ i : Fin k, (n i : ℝ)) ≠ 0 := by exact_mod_cast hN_pos.ne'
        field_simp [h2pi, hN_ne]
    _ < ε := half_lt_self hε

end RiemannGrid

end MeasureTheory

/-! ### 2. Multilevel Circulant Matrices and DFT Diagonalization -/

namespace Matrix

section Circulant

/-- The `m × m` cyclic shift matrix at integer lag `j`: entry `(l, h)` is `1` iff
`l - h ≡ j (mod m)` and `0` otherwise. -/
def cyclicShift1D (m : ℕ) (j : ℤ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun l h ↦ if ((l.val : ℤ) - (h.val : ℤ)) % (m : ℤ) = j % (m : ℤ) then 1 else 0

theorem cyclicShift1D_def (m : ℕ) (j : ℤ) :
    cyclicShift1D m j = Matrix.of fun l h ↦
      if ((l.val : ℤ) - (h.val : ℤ)) % (m : ℤ) = j % (m : ℤ) then 1 else 0 := rfl

@[simp, grind =]
theorem cyclicShift1D_apply (m : ℕ) (j : ℤ) (l h : Fin m) :
    cyclicShift1D m j l h =
      if ((l.val : ℤ) - (h.val : ℤ)) % (m : ℤ) = j % (m : ℤ) then 1 else 0 := rfl

private lemma cyclicShift1D_eq_shiftMatrix_of_bounds {m r : ℕ} {j : ℤ} {l h : Fin m}
    (hj : |j| ≤ (r : ℤ)) (hl1 : r ≤ l.val) (hl2 : l.val + r < m) :
    cyclicShift1D m j l h = shiftMatrix m j l h := by
  simp only [cyclicShift1D_apply, shiftMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    have hm : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (by omega)
    have hdvd : (m : ℤ) ∣ (((l.val : ℤ) - (h.val : ℤ)) - j) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
    rcases hdvd with ⟨q, hq⟩
    have hj_b := abs_le.mp hj
    have hh := h.isLt
    have hl1_z : (r : ℤ) ≤ (l.val : ℤ) := by exact_mod_cast hl1
    have hl2_z : (l.val : ℤ) + (r : ℤ) < (m : ℤ) := by exact_mod_cast hl2
    have hlt1 : -(m : ℤ) < (l.val : ℤ) - (h.val : ℤ) - j := by omega
    have hlt2 : (l.val : ℤ) - (h.val : ℤ) - j < (m : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · exfalso; exact h1 (h2 ▸ rfl)
  · rfl

private lemma sum_cexp_dft_diff (m : ℕ) [NeZero m] (u v : Fin m) :
    ∑ h : Fin m, Complex.exp
      (2 * Real.pi * Complex.I * ((((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℂ)) *
        (h.val : ℂ) / (m : ℂ)) = if u = v then (m : ℂ) else 0 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    set d : ℤ := (u.val : ℤ) - (v.val : ℤ)
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ))
    have hm_pos : 0 < m := NeZero.pos m
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hterm (h : Fin m) :
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (h.val : ℂ) / (m : ℂ)) = w ^ h.val := by
      rw [← exp_natCast_mul]; congr 1; ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range]
    have hwm : w ^ m = 1 := by
      rw [← exp_natCast_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hw_ne : w ≠ 1 := by
      intro hw1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hw1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd_eq : (d : ℂ) = (q : ℂ) * (m : ℂ) := by
        have hmul := congrArg (· * (m : ℂ)) hq
        have h2 : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
            ((q : ℂ) * (m : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
          calc 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ)
              = (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (m : ℂ)) * (m : ℂ) := by
                field_simp [hm_ne]
            _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := hmul
            _ = ((q : ℂ) * (m : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
        rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I) (d : ℂ)] at h2
        exact mul_right_cancel₀ hpi h2
      have hd_int : d = q * (m : ℤ) := by exact_mod_cast hd_eq
      have hu := u.isLt; have hv := v.isLt
      have hd_ne : d ≠ 0 := fun h0 ↦ huv (Fin.ext (by omega))
      have hd_abs : |d| < (m : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      have habs_eq : |d| = |q| * (m : ℤ) := by
        rw [hd_int, abs_mul, abs_of_pos (Int.natCast_pos.mpr hm_pos)]
      have hq_ne : q ≠ 0 := fun hq0 ↦ hd_ne (by simp [hd_int, hq0])
      have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
      nlinarith
    rw [geom_sum_eq hw_ne, hwm, sub_self, zero_div]

private lemma conjTranspose_unitaryDFT1D_mul_cyclicShift1D_mul_unitaryDFT1D
    (m : ℕ) [NeZero m] (j : ℤ) :
    (unitaryDFT1D m)ᴴ * cyclicShift1D m j * unitaryDFT1D m =
      Matrix.diagonal fun u : Fin m ↦
        Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (j : ℂ) / (m : ℂ)) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hsqrt_sq : ((Real.sqrt m : ℂ)⁻¹) * ((Real.sqrt m : ℂ)⁻¹) = (m : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m),
      Complex.ofReal_natCast]
  ext u v
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  let idxShift (h : Fin m) : Fin m := ⟨Int.toNat (((h.val : ℤ) + j) % (m : ℤ)), by
    have hmz : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
    have hnn := Int.emod_nonneg ((h.val : ℤ) + j) hmz.ne'
    have hlt := Int.emod_lt_of_pos ((h.val : ℤ) + j) hmz
    omega⟩
  have hrow (h : Fin m) :
      ((unitaryDFT1D m)ᴴ * cyclicShift1D m j) u h = (unitaryDFT1D m)ᴴ u (idxShift h) := by
    have hl₀_val : ((idxShift h).val : ℤ) = ((h.val : ℤ) + j) % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg ((h.val : ℤ) + j) (Int.natCast_pos.mpr hm_pos).ne')
    rw [Matrix.mul_apply, Finset.sum_eq_single (idxShift h)]
    · have hmod : (((idxShift h).val : ℤ) - (h.val : ℤ)) % (m : ℤ) = j % (m : ℤ) := by
        rw [hl₀_val, Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have h1 : (((h.val : ℤ) + j) % (m : ℤ) - (h.val : ℤ) - j) =
            ((h.val : ℤ) + j) % (m : ℤ) - ((h.val : ℤ) + j) := by ring
        rw [h1]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _)
      dsimp only [cyclicShift1D_apply]
      rw [ite_eq_left_iff.mpr (fun hneg ↦ absurd hmod hneg), mul_one]
    · intro l _ hl_ne
      have hnot : ((l.val : ℤ) - (h.val : ℤ)) % (m : ℤ) ≠ j % (m : ℤ) := by
        intro heq
        apply hl_ne; ext
        have hdvd : (m : ℤ) ∣ ((l.val : ℤ) - ((h.val : ℤ) + j)) := by
          rw [show (l.val : ℤ) - ((h.val : ℤ) + j) = (l.val : ℤ) - (h.val : ℤ) - j by ring]
          exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
        have hmeq : (l.val : ℤ) % (m : ℤ) = ((h.val : ℤ) + j) % (m : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr l.isLt)] at hmeq
        exact_mod_cast hmeq.trans hl₀_val.symm
      dsimp only [cyclicShift1D_apply]
      rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hnot), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ (idxShift h)) hmem
  have hterm (h : Fin m) :
      ((unitaryDFT1D m)ᴴ * cyclicShift1D m j) u h * unitaryDFT1D m h v =
        (m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (j : ℂ) / (m : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℂ) *
            (h.val : ℂ) / (m : ℂ)) := by
    rw [hrow h]
    have hl₀_val : ((idxShift h).val : ℤ) = ((h.val : ℤ) + j) % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg ((h.val : ℤ) + j) (by exact_mod_cast hm_pos.ne'))
    have hdvd : (m : ℤ) ∣ (((idxShift h).val : ℤ) - ((h.val : ℤ) + j)) := by
      rw [hl₀_val]
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _))
    obtain ⟨q, hq⟩ := hdvd
    have hl₀_eq : ((idxShift h).val : ℤ) = (h.val : ℤ) + j + (m : ℤ) * q := by linarith
    rw [conjTranspose_apply, unitaryDFT1D_apply, unitaryDFT1D_apply]
    rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    have hstar_exp : star (Complex.exp (-(2 * ↑Real.pi * Complex.I * ((idxShift h).val : ℂ) *
        (u.val : ℂ) / (m : ℂ)))) = Complex.exp
          (2 * ↑Real.pi * Complex.I * ((idxShift h).val : ℂ) * (u.val : ℂ) / (m : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast]; ring
    rw [hstar_exp]
    have hprod_exp :
        Complex.exp (2 * Real.pi * Complex.I * ((idxShift h).val : ℂ) * (u.val : ℂ) / (m : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (h.val : ℂ) * (v.val : ℂ) / (m : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (j : ℂ) / (m : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℂ) *
              (h.val : ℂ) / (m : ℂ)) := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((idxShift h).val : ℂ) * (u.val : ℂ) / (m : ℂ) +
          -(2 * (Real.pi : ℂ) * Complex.I * (h.val : ℂ) * (v.val : ℂ) / (m : ℂ)) =
          (2 * Real.pi * Complex.I * (u.val : ℂ) * (j : ℂ) / (m : ℂ) +
            2 * Real.pi * Complex.I * (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℂ) *
              (h.val : ℂ) / (m : ℂ)) +
            ((q * (u.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hl₀_c : ((idxShift h).val : ℂ) = (h.val : ℂ) + (j : ℂ) + (m : ℂ) * (q : ℂ) := by
          exact_mod_cast hl₀_eq
        rw [hl₀_c]; push_cast; field_simp [hm_ne]; ring
      rw [← Complex.exp_add, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_add]
    calc ((Real.sqrt m : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((idxShift h).val : ℂ) * (u.val : ℂ) / (m : ℂ))) *
          ((Real.sqrt m : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * (h.val : ℂ) * (v.val : ℂ) / (m : ℂ))))
        = ((Real.sqrt m : ℂ)⁻¹ * (Real.sqrt m : ℂ)⁻¹) *
            (Complex.exp (2 * Real.pi * Complex.I * ((idxShift h).val : ℂ) *
              (u.val : ℂ) / (m : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (h.val : ℂ) * (v.val : ℂ) / (m : ℂ)))) := by
          ring
      _ = (m : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (j : ℂ) / (m : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℂ) *
              (h.val : ℂ) / (m : ℂ)) := by
          rw [hsqrt_sq, hprod_exp, ← mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum, sum_cexp_dft_diff]
  split_ifs with huv
  · subst huv; field_simp [hm_ne]
  · simp

/-- The multilevel unitary discrete Fourier transform `kronProd (fun i ↦ unitaryDFT1D (n i))`. -/
def kronUnitaryDFT {k : ℕ} (n : Fin k → ℕ) :
    Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ :=
  kronProd (fun i ↦ unitaryDFT1D (n i))

theorem kronUnitaryDFT_def {k : ℕ} (n : Fin k → ℕ) :
    kronUnitaryDFT n = kronProd (fun i ↦ unitaryDFT1D (n i)) := rfl

/-- When all dimensions `n i` are positive, `Matrix.kronUnitaryDFT n` is unitary. -/
theorem kronUnitaryDFT_mem_unitaryGroup {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) :
    kronUnitaryDFT n ∈ Matrix.unitaryGroup (Fin (∏ i, n i)) ℂ := by
  have hnz : ∀ i : Fin k, NeZero (n i) := fun i ↦ ⟨(hn i).ne'⟩
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kronUnitaryDFT_def,
    kronProd_conjTranspose, ← kronProd_mul]
  have h1 : (fun i : Fin k ↦ unitaryDFT1D (n i) * (unitaryDFT1D (n i))ᴴ) = fun i ↦ 1 :=
    funext fun i ↦ unitaryDFT1D_mul_conjTranspose (n i)
  rw [h1, kronProd_one]

/-- The multilevel circulant matrix of degree `r` associated with symbol `f`. -/
def multilevelCirculant {k : ℕ} (n r : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ :=
  ∑ j ∈ MeasureTheory.boxFreqSet r,
    MeasureTheory.torusFourierCoeff f j • kronProd (fun i ↦ cyclicShift1D (n i) (j i))

theorem multilevelCirculant_def {k : ℕ} (n r : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    multilevelCirculant n r f = ∑ j ∈ MeasureTheory.boxFreqSet r,
      MeasureTheory.torusFourierCoeff f j • kronProd (fun i ↦ cyclicShift1D (n i) (j i)) := rfl

private lemma kronProd_diagonal {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R]
    (d : ∀ i : Fin k, Fin (n i) → R) :
    kronProd (fun i ↦ Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x : Fin (∏ i, n i) ↦
        ∏ i : Fin k, d i ((multiIdxEquivFin n).symm x i)) := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [kronProd_apply_multiIdxEquivFin, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : multiIdxEquivFin n a ≠ multiIdxEquivFin n b := (multiIdxEquivFin n).injective.ne hab
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Unitary Fourier diagonalization of `Matrix.multilevelCirculant n r f` for a trigonometric
polynomial `f` of degree `r`. -/
theorem conjTranspose_kronUnitaryDFT_mul_multilevelCirculant_mul_kronUnitaryDFT {k : ℕ}
    {n r : Fin k → ℕ} (hn : ∀ i, 0 < n i) {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) :
    (kronUnitaryDFT n)ᴴ * multilevelCirculant n r f * kronUnitaryDFT n =
      Matrix.diagonal (fun x : Fin (∏ i, n i) ↦
        f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x))) := by
  have hnz : ∀ i : Fin k, NeZero (n i) := fun i ↦ ⟨(hn i).ne'⟩
  rw [multilevelCirculant_def, Finset.mul_sum, Finset.sum_mul]
  have hterm (j : Fin k → ℤ) :
      (kronUnitaryDFT n)ᴴ *
          (MeasureTheory.torusFourierCoeff f j • kronProd (fun i ↦ cyclicShift1D (n i) (j i))) *
          kronUnitaryDFT n =
        Matrix.diagonal (fun x : Fin (∏ i, n i) ↦
          MeasureTheory.torusFourierCoeff f j *
            Complex.exp (Complex.I * ∑ i : Fin k,
              (j i : ℂ) * (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x) i))) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, kronUnitaryDFT_def, kronProd_conjTranspose,
      ← kronProd_mul, ← kronProd_mul]
    have hdiag_i (i : Fin k) :
        (unitaryDFT1D (n i))ᴴ * cyclicShift1D (n i) (j i) * unitaryDFT1D (n i) =
          Matrix.diagonal (fun u : Fin (n i) ↦
            Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) * (j i : ℂ) / (n i : ℂ))) :=
      conjTranspose_unitaryDFT1D_mul_cyclicShift1D_mul_unitaryDFT1D (n i) (j i)
    simp_rw [hdiag_i, kronProd_diagonal]
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with hxy
    · congr 1
      rw [← Complex.exp_sum, Finset.mul_sum]
      refine congrArg Complex.exp (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [MeasureTheory.torusGridPt_apply]
      push_cast; ring
    · simp
  simp_rw [hterm]
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    exact (hf.eq_sum_torusFourierCoeff _).symm
  · simp only [hxy, ↓reduceIte, Finset.sum_const_zero]

/-- A real-valued trigonometric polynomial of degree `r` generates a Hermitian
`Matrix.multilevelCirculant`. -/
theorem isHermitian_multilevelCirculant_of_real {k : ℕ} {n r : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f)
    (hf_real : ∀ θ ∈ symmPiBox k, (f θ).im = 0) :
    (multilevelCirculant n r f).IsHermitian := by
  have hf_all : ∀ θ : Fin k → ℝ, (f θ).im = 0 := by
    have hper := hf.isPeriodPi2
    intro θ
    let m : Fin k → ℤ := fun i ↦ -⌊(θ i + Real.pi) / (2 * Real.pi)⌋
    have hmem : (fun i ↦ θ i + 2 * Real.pi * m i) ∈ symmPiBox k := by
      rw [mem_symmPiBox_iff]; intro i
      have hfl := Int.floor_le ((θ i + Real.pi) / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one ((θ i + Real.pi) / (2 * Real.pi))
      have h2pi := Real.two_pi_pos
      have ha : (⌊(θ i + Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ i + Real.pi :=
        (le_div_iff₀ h2pi).mp hfl
      have hb : θ i + Real.pi < ((⌊(θ i + Real.pi) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).mp hlt
      dsimp only [m]; push_cast
      constructor <;> linarith
    rw [← hper θ m]
    exact hf_real _ hmem
  let U := kronUnitaryDFT n
  have hU := kronUnitaryDFT_mem_unitaryGroup hn
  let D : Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ :=
    Matrix.diagonal (fun x ↦ f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x)))
  have hD : D.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro x; exact Complex.conj_eq_iff_im.mpr (hf_all _)
  have hC : multilevelCirculant n r f = U * D * Uᴴ := by
    have hconj := conjTranspose_kronUnitaryDFT_mul_multilevelCirculant_mul_kronUnitaryDFT hn hf
    have h1 : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
    calc multilevelCirculant n r f
        = (U * Uᴴ) * multilevelCirculant n r f * (U * Uᴴ) := by
          rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * multilevelCirculant n r f * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hconj]
  rw [hC, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD.eq,
    Matrix.mul_assoc]

private lemma card_filter_bad_coord {m r : ℕ} :
    (Finset.univ.filter fun u : Fin m ↦ u.val < r ∨ m ≤ u.val + r).card ≤ 2 * r := by
  have hunion : (Finset.univ.filter fun u : Fin m ↦ u.val < r ∨ m ≤ u.val + r) ⊆
      (Finset.univ.filter fun u : Fin m ↦ u.val < r) ∪
        (Finset.univ.filter fun u : Fin m ↦ m ≤ u.val + r) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hcard1 : (Finset.univ.filter fun u : Fin m ↦ u.val < r).card ≤ r := by
    have hinj : ∀ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val < r), u.val ∈ Finset.range r :=
      fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    calc (Finset.univ.filter fun u : Fin m ↦ u.val < r).card
        ≤ (Finset.range r).card := Finset.card_le_card_of_injOn Fin.val hinj
          (fun _ _ _ _ h ↦ Fin.ext h)
      _ = r := Finset.card_range r
  have hcard2 : (Finset.univ.filter fun u : Fin m ↦ m ≤ u.val + r).card ≤ r := by
    have hinj : ∀ u ∈ Finset.univ.filter (fun u : Fin m ↦ m ≤ u.val + r),
        m - 1 - u.val ∈ Finset.range r := by
      intro u hu
      have hmem := (Finset.mem_filter.mp hu).2
      have hu_lt := u.isLt
      exact Finset.mem_range.mpr (by omega)
    calc (Finset.univ.filter fun u : Fin m ↦ m ≤ u.val + r).card
        ≤ (Finset.range r).card := Finset.card_le_card_of_injOn (fun u ↦ m - 1 - u.val) hinj
          (fun u₁ _ u₂ _ h ↦ by
            dsimp only at h
            have h1 := u₁.isLt; have h2 := u₂.isLt
            exact Fin.ext (by omega))
      _ = r := Finset.card_range r
  exact (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Rank bound on the difference `multilevelToeplitz n f - multilevelCirculant n r f` for a
trigonometric polynomial `f` of degree `r`. -/
theorem rank_multilevelToeplitz_sub_multilevelCirculant_le {k : ℕ} {n r : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) :
    ((multilevelToeplitz n f - multilevelCirculant n r f).rank : ℝ) ≤
      (∑ i : Fin k, 2 * (r i : ℝ) / (n i : ℝ)) * (∏ i, n i : ℝ) := by
  have htoe_eq : multilevelToeplitz n f = ∑ j ∈ MeasureTheory.boxFreqSet r,
      MeasureTheory.torusFourierCoeff f j • kronProd (fun i ↦ shiftMatrix (n i) (j i)) := by
    ext x y
    obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
    obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
    simp only [multilevelToeplitz_apply_multiIdxEquivFin, Matrix.sum_apply, Matrix.smul_apply,
      kronProd_apply_multiIdxEquivFin, shiftMatrix_apply, smul_eq_mul]
    let j₀ : Fin k → ℤ := fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ)
    by_cases hj₀ : j₀ ∈ MeasureTheory.boxFreqSet r
    · rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hj)
        have hprod : ∏ l : Fin k,
            (if ((a l).val : ℤ) - ((b l).val : ℤ) = j l then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [j₀, hi])
        rw [hprod, mul_zero]
      · intro hmem; exact absurd hj₀ hmem
    · have hnot : ∃ i : Fin k, (r i : ℤ) < |j₀ i| := by
        by_contra hforall
        push Not at hforall
        exact hj₀ (mem_boxFreqSet_iff.mpr fun i ↦ abs_le.mp (hforall i))
      rw [hf.torusFourierCoeff_eq_zero hnot]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := fun heq ↦ hj₀ (heq ▸ hj)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hj_ne)
      have hprod : ∏ l : Fin k,
          (if ((a l).val : ℤ) - ((b l).val : ℤ) = j l then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [j₀, hi])
      rw [hprod, mul_zero]
  let badRows : Finset (Fin (∏ i, n i)) := Finset.univ.filter fun x ↦
    ∃ i : Fin k, ((multiIdxEquivFin n).symm x i).val < r i ∨
      n i ≤ ((multiIdxEquivFin n).symm x i).val + r i
  have hsupp : Function.support (multilevelToeplitz n f - multilevelCirculant n r f).row ⊆
      badRows := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    by_contra hgood
    push Not at hgood
    apply hx
    ext y
    obtain ⟨a, ha_eq⟩ := (multiIdxEquivFin n).surjective x
    obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
    subst ha_eq
    have hgood' : ∀ i : Fin k, r i ≤ (a i).val ∧ (a i).val + r i < n i := by
      simpa using hgood
    rw [Matrix.row_apply, Matrix.sub_apply, htoe_eq, multilevelCirculant_def, Matrix.sum_apply,
      Matrix.sum_apply, Pi.zero_apply, sub_eq_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Matrix.smul_apply, kronProd_apply_multiIdxEquivFin, smul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hij := abs_le.mpr ((mem_boxFreqSet_iff.mp hj) i)
    exact (cyclicShift1D_eq_shiftMatrix_of_bounds hij (hgood' i).1 (hgood' i).2).symm
  have hrank_le : (multilevelToeplitz n f - multilevelCirculant n r f).rank ≤ badRows.card :=
    Matrix.rank_le_card_of_support_subset _ badRows hsupp
  have hcard_le : (badRows.card : ℝ) ≤
      (∑ i : Fin k, 2 * (r i : ℝ) / (n i : ℝ)) * (∏ i, n i : ℝ) := by
    rcases k with _ | k'
    · have hempty : badRows = ∅ := by
        ext x; simp [badRows]
      simp [hempty]
    · let slice (i : Fin (k' + 1)) : Finset (Fin (∏ l, n l)) :=
        Finset.univ.filter fun x ↦
          ((multiIdxEquivFin n).symm x i).val < r i ∨
            n i ≤ ((multiIdxEquivFin n).symm x i).val + r i
      have hbad_sub : badRows ⊆ Finset.univ.biUnion slice := by
        intro x hx
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, hi⟩⟩
      have hslice_card (i : Fin (k' + 1)) :
          ((slice i).card : ℝ) ≤ (2 * (r i : ℝ) / (n i : ℝ)) * (∏ l, n l : ℝ) := by
        let e1 : (∀ l : Fin (k' + 1), Fin (n l)) ≃
            Fin (n i) × (∀ j : Fin k', Fin (n (i.succAbove j))) :=
          { toFun := fun g ↦ (g i, i.removeNth g)
            invFun := fun p ↦ i.insertNth (α := fun l ↦ Fin (n l)) p.1 p.2
            left_inv := fun g ↦ Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
            right_inv := fun _ ↦ Prod.ext (by simp) (by simp) }
        let e : Fin (∏ l, n l) ≃ Fin (n i) × (∀ j : Fin k', Fin (n (i.succAbove j))) :=
          (multiIdxEquivFin n).symm.trans e1
        let U : Finset (Fin (n i)) :=
          Finset.univ.filter fun u : Fin (n i) ↦ u.val < r i ∨ n i ≤ u.val + r i
        let V : Finset (∀ j : Fin k', Fin (n (i.succAbove j))) := Finset.univ
        have he_map : slice i = (U ×ˢ V).map e.symm.toEmbedding := by
          ext x; constructor
          · intro hx
            have hmem := (Finset.mem_filter.mp hx).2
            refine Finset.mem_map.mpr ⟨e x, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, by
              simp⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e, e1] using hmem⟩
          · intro hx
            obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_map.mp hx
            have hu := (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e, e1] using hu⟩
        have hV_card : V.card * n i = ∏ l, n l := by
          have := Fintype.card_congr e
          rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, mul_comm] at this
          simpa [V] using this.symm
        have hU_card : U.card ≤ 2 * r i := card_filter_bad_coord
        have hprod_nat : (slice i).card ≤ 2 * r i * V.card := by
          rw [he_map, Finset.card_map, Finset.card_product]
          exact Nat.mul_le_mul_right V.card hU_card
        have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
        have hV_real : (V.card : ℝ) * (n i : ℝ) = (∏ l, n l : ℝ) := by exact_mod_cast hV_card
        calc ((slice i).card : ℝ)
            ≤ (2 * (r i : ℝ)) * (V.card : ℝ) := by exact_mod_cast hprod_nat
          _ = (2 * (r i : ℝ) / (n i : ℝ)) * ((V.card : ℝ) * (n i : ℝ)) := by
              field_simp [hni_pos.ne']
          _ = (2 * (r i : ℝ) / (n i : ℝ)) * (∏ l, n l : ℝ) := by rw [hV_real]
      calc (badRows.card : ℝ)
          ≤ ((Finset.univ.biUnion slice).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hbad_sub)
        _ ≤ ∑ i : Fin (k' + 1), ((slice i).card : ℝ) := by
            exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := slice))
        _ ≤ ∑ i : Fin (k' + 1), (2 * (r i : ℝ) / (n i : ℝ)) * (∏ l, n l : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hslice_card i
        _ = (∑ i : Fin (k' + 1), 2 * (r i : ℝ) / (n i : ℝ)) * (∏ l, n l : ℝ) := by
            rw [← Finset.sum_mul]
  exact (Nat.cast_le.mpr hrank_le).trans hcard_le

end Circulant

end Matrix
