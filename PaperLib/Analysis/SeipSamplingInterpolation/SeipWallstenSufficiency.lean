module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import PaperLib.Analysis.SeipSamplingInterpolation.SquareLatticeSigma
public import Mathlib.Algebra.Module.ZLattice.Covolume

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.PerturbedLatticeSigma
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Seip–Wallstén Sampling Sufficiency in the Bargmann–Fock Space

This module proves the sharp sufficiency direction of the Seip–Wallstén sampling theorem in
`Complex.BargmannFockSpace α` (`α > 0`): every finite union `Λ ⊆ ℂ` of uniformly discrete sets
containing a uniformly discrete subset `Λ' ⊆ Λ` with `α / π < Complex.lowerBeurlingDensity Λ'` is
an `(A, B)`-sampling set for `BargmannFockSpace α`, together with sharp supercritical lattice
corollaries.

The square-lattice injection and sigma function are provided by
`PaperLib.Analysis.SeipSamplingInterpolation.SquareLatticeSigma`, and the truncated perturbed
generating function `Complex.perturbedSigmaN` and its master two-sided Gaussian-log bounds are
provided by `PaperLib.Analysis.SeipSamplingInterpolation.PerturbedLatticeSigma`.

## Main declarations

- `Complex.exists_const_norm_apply_zero_le_tsum_perturbed_squareLattice`: uniform Seip–Wallstén
  pointwise Lagrange interpolation bound in `BargmannFockSpace 1`.
- `Complex.exists_isSamplingSet_bargmannFock_of_hasBoundedDiskCounts_and_subset`,
  `Complex.exists_isSamplingSet_bargmannFock_of_finite_union_uniformlyDiscrete`,
  `Complex.exists_isSamplingSet_bargmannFock_of_isUniformlyDiscrete`: sharp Seip–Wallstén
  sampling sufficiency in `BargmannFockSpace α`.
- `Complex.exists_isSamplingSet_bargmannFock_span_int_pair`,
  `Complex.exists_isSamplingSet_bargmannFock_zLattice`,
  `Complex.exists_isSamplingSet_bargmannFock_periodPair_lattice`,
  `Complex.exists_isSamplingSet_bargmannFock_span_int_I_mul`,
  `Complex.exists_isSamplingSet_bargmannFock_rectLattice`: supercritical lattice sampling
  corollaries.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

/-! ### 1. Trailing-Coefficient Bounds and Perturbed Lagrange Interpolation -/

section PerturbedInterpolation

private lemma exists_gap_in_unit_interval (R₀ : ℝ) (S : Finset ℝ) (m : ℕ) (hS : S.card ≤ m) :
    ∃ r ∈ Set.Icc R₀ (R₀ + 1), ∀ s ∈ S, (2 * ((m : ℝ) + 1))⁻¹ ≤ |r - s| := by
  let w : ℝ := (2 * ((m : ℝ) + 1))⁻¹
  let x : Fin (m + 1) → ℝ := fun k ↦ R₀ + (2 * (k.val : ℝ) + 1) / (2 * ((m : ℝ) + 1))
  have hx_mem : ∀ k : Fin (m + 1), x k ∈ Set.Icc R₀ (R₀ + 1) := fun k ↦ by
    have hk : (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hd : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    refine ⟨by
        dsimp only [x]
        linarith [div_nonneg (show 0 ≤ 2 * (k.val : ℝ) + 1 by positivity) hd.le],
      by dsimp only [x]; linarith [(div_le_one hd).mpr (by linarith : 2 * (k.val : ℝ) + 1 ≤
        2 * ((m : ℝ) + 1))]⟩
  by_contra hall; push Not at hall
  choose φ hφ_mem hφ_lt using fun k ↦ hall (x k) (hx_mem k)
  have hφ_inj : Function.Injective (fun k : Fin (m + 1) ↦ (⟨φ k, hφ_mem k⟩ : S)) := by
    intro k j hkj; have heq : φ k = φ j := congrArg Subtype.val hkj; by_contra hne
    have hsep : 2 * w ≤ |x k - x j| := by
      have hd : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      rw [show x k - x j =
          (2 * ((k.val : ℝ) - (j.val : ℝ))) / (2 * ((m : ℝ) + 1)) by dsimp [x]; ring,
        abs_div, abs_of_pos hd, abs_mul, abs_two, div_eq_mul_inv]
      have h1 : (1 : ℝ) ≤ |(k.val : ℝ) - (j.val : ℝ)| := by
        have hne_z : (k.val : ℤ) - (j.val : ℤ) ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hne (Fin.ext (Int.ofNat.inj h))
        have h1z : (1 : ℤ) ≤ |(k.val : ℤ) - (j.val : ℤ)| := Int.one_le_abs hne_z
        exact_mod_cast h1z
      have hw_pos : 0 < w := inv_pos.mpr hd
      dsimp only [w]; nlinarith
    have htri : |x k - x j| ≤ |x k - φ k| + |x j - φ j| := by
      rw [heq, show x k - x j = (x k - φ j) - (x j - φ j) by ring]; exact abs_sub _ _
    linarith [hφ_lt k, hφ_lt j]
  have hcard := Fintype.card_le_of_injective _ hφ_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega

private lemma continuous_gauss_log (c₁ c₂ c₃ s : ℝ) :
    Continuous (fun ζ : ℂ ↦
      c₁ * Real.exp (c₂ * ‖ζ‖ ^ 2 + s * (c₃ * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)))) :=
  continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_norm.pow 2)).add (continuous_const.mul
      ((continuous_const.mul (continuous_const.add continuous_norm)).mul
        ((continuous_const.add continuous_norm).log fun ζ ↦ by
          have hpos : 0 < (2 : ℝ) + ‖ζ‖ := by linarith [norm_nonneg ζ]
          exact hpos.ne')))))

private lemma prod_subset_perturbedNearFinset_le {a M δ : ℝ} (ha : 0 < a) {lam : ℤ × ℤ → ℂ}
    (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) {ζ : ℂ} {s : Finset (ℤ × ℤ)}
    (hs : s ⊆ perturbedNearFinset a M δ ζ) :
    ∏ p ∈ s, ‖ζ - lam p‖ ≤
      max 1 (perturbedNearRadius a M δ + M) ^
        (2 * (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2 := by
  have hterm : ∀ p ∈ s, ‖ζ - lam p‖ ≤ max 1 (perturbedNearRadius a M δ + M) := fun p hp ↦ by
    have hp_n := (mem_perturbedNearFinset_iff ha).mp (hs hp)
    have h1 : ‖ζ - lam p‖ ≤ ‖ζ - squareLatticePoint a p‖ + ‖lam p - squareLatticePoint a p‖ := by
      rw [show ζ - lam p = (ζ - squareLatticePoint a p) - (lam p - squareLatticePoint a p) by ring]
      exact norm_sub_le _ _
    exact (h1.trans (by linarith [hdisp p])).trans (le_max_right 1 _)
  calc ∏ p ∈ s, ‖ζ - lam p‖
      ≤ ∏ _p ∈ s, max 1 (perturbedNearRadius a M δ + M) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm
    _ = max 1 (perturbedNearRadius a M δ + M) ^ s.card := Finset.prod_const _
    _ ≤ max 1 (perturbedNearRadius a M δ + M) ^
          (2 * (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2 :=
        pow_le_pow_right₀ (le_max_left 1 _)
          ((Finset.card_le_card hs).trans (card_perturbedNearFinset_le a M δ ζ))

private lemma norm_trailingCoeff_bounds_perturbedSigmaN {a M δ : ℝ} (ha : 0 < a) (ha_pi : a ^ 2 < π)
    (hM : 0 ≤ M) (hδ : 0 < δ) :
    let ε := (π / (2 * a ^ 2) - 1 / 2) / 4
    ∃ C_0 > 0, ∃ C_res > 0,
      ∀ {lam : ℤ × ℤ → ℂ}, Function.Injective lam →
        Metric.IsUniformlyDiscreteWith δ (Set.range lam) →
        (∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) → (0 : ℂ) ∉ Set.range lam →
        ∀ {N : ℕ},
          (max (perturbedCutoff a M)
            (Nat.ceil (4 * (1 + perturbedNearRadius a M δ) / a) + 2) ≤ N →
            ‖meromorphicTrailingCoeffAt (perturbedSigmaN a M lam N) 0‖ ≤ C_0) ∧
          (∀ q : ℤ × ℤ,
            max (perturbedCutoff a M)
              (Nat.ceil (4 * (‖lam q‖ + 1 + perturbedNearRadius a M δ) / a) + 2) ≤ N →
            ‖meromorphicTrailingCoeffAt (perturbedSigmaN a M lam N) 0‖ /
                (‖lam q‖ * ‖meromorphicTrailingCoeffAt (perturbedSigmaN a M lam N) (lam q)‖) ≤
              C_res * Real.exp (-(1 / 2 + ε) * ‖lam q‖ ^ 2)) := by
  classical
  intro ε
  have hε : 0 < ε := by
    dsimp only [ε]; have := (one_lt_div (by positivity : (0 : ℝ) < a ^ 2)).mpr ha_pi
    linarith [show π / (2 * a ^ 2) = (π / a ^ 2) / 2 by ring]
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, C_star, hC_star, hmaster⟩ :=
    exists_master_bounds_perturbedSigmaN ha hM hδ
  obtain ⟨D, _, hD⟩ := absorb_linear_log_into_sq hC_star.le (show 0 < 3 * ε by positivity)
  let K_near : ℕ := (2 * (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2
  let B_near : ℝ := max 1 (perturbedNearRadius a M δ + M)
  let C_0 : ℝ := c_hi * Real.exp (C_star * Real.log 2) * B_near ^ K_near
  let C_num : ℝ := C_0 * max 1 (2 / δ)
  let C_den : ℝ := c_lo * min 1 (δ / 2) ^ K_near * Real.exp (-D)
  have hC_0 : 0 < C_0 := by positivity
  have hC_num : 0 < C_num := by positivity
  have hC_den : 0 < C_den := by positivity
  refine ⟨C_0, hC_0, C_num / C_den, by positivity, ?_⟩
  intro lam hlam_inj hsep hdisp h0_not N
  let F := perturbedSigmaN a M lam N
  have hcont_g : Continuous (fun ζ : ℂ ↦ c_hi * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 +
      C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * B_near ^ K_near) := by
    simpa only [one_mul] using
      (continuous_gauss_log c_hi (π / (2 * a ^ 2)) C_star 1).fun_mul continuous_const
  have hmono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ →
      max (perturbedCutoff a M) (Nat.ceil (4 * (r₁ + perturbedNearRadius a M δ) / a) + 2) ≤
      max (perturbedCutoff a M) (Nat.ceil (4 * (r₂ + perturbedNearRadius a M δ) / a) + 2) :=
    fun h12 ↦ max_le_max_left _ (Nat.add_le_add_right (Nat.ceil_mono (by gcongr)) 2)
  have htend0_of : max (perturbedCutoff a M)
      (Nat.ceil (4 * (1 + perturbedNearRadius a M δ) / a) + 2) ≤ N →
      Tendsto (fun ζ ↦ ‖F ζ‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖meromorphicTrailingCoeffAt F 0‖) := fun hN1 ↦ by
    have h0N : ‖(0 : ℂ)‖ + M ≤ a * (N : ℝ) := by
      have hge := mul_ge_of_perturbedCutoff_le ha hN1
      rw [perturbedNearRadius_def] at hge; simp; linarith
    have hF0_mo := meromorphicAt_and_order_perturbedSigmaN ha hM hlam_inj hdisp
      ((le_max_left _ _).trans hN1) h0N
    have ht := hF0_mo.1.tendsto_nhds_meromorphicTrailingCoeffAt.norm
    rw [hF0_mo.2.2 h0_not] at ht
    simpa only [WithTop.untop₀_zero, neg_zero, zpow_zero, one_smul] using ht
  have hbound0 :
      max (perturbedCutoff a M) (Nat.ceil (4 * (1 + perturbedNearRadius a M δ) / a) + 2) ≤ N →
      ‖meromorphicTrailingCoeffAt F 0‖ ≤ C_0 := fun hN1 ↦ by
    have hev : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖F ζ‖ ≤ c_hi * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 +
        C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * B_near ^ K_near := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)),
        eventually_ne_squareLatticePoint ha 0] with ζ hζb hζ_ne
      exact (hmaster lam hdisp N ζ ((hmono (mem_ball_zero_iff.mp hζb).le).trans hN1) hζ_ne).2.trans
        (mul_le_mul_of_nonneg_left (prod_subset_perturbedNearFinset_le ha hdisp Subset.rfl)
          (by positivity))
    have htend_g : Tendsto (fun ζ : ℂ ↦ c_hi * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 +
        C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * B_near ^ K_near) (𝓝[≠] (0 : ℂ)) (𝓝 C_0) := by
      simpa [C_0] using (hcont_g.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto (htend0_of hN1) htend_g hev
  refine ⟨hbound0, fun q hNq ↦ ?_⟩
  have hN1 := (hmono (by linarith [norm_nonneg (lam q)] : 1 ≤ ‖lam q‖ + 1)).trans hNq
  have hqN : ‖lam q‖ + M ≤ a * (N : ℝ) := by
    have hge := mul_ge_of_perturbedCutoff_le ha hNq
    rw [perturbedNearRadius_def] at hge
    linarith [norm_nonneg (lam q)]
  have hFq_mo := meromorphicAt_and_order_perturbedSigmaN ha hM hlam_inj hdisp
    ((le_max_left _ _).trans hNq) hqN
  have hFq_ord : meromorphicOrderAt F (lam q) = 1 := hFq_mo.2.1 ⟨q, rfl⟩
  have hlamq_ne : lam q ≠ 0 := fun h ↦ h0_not ⟨q, h⟩
  have hnum_le : ‖meromorphicTrailingCoeffAt F 0‖ / ‖lam q‖ ≤ C_num := by
    by_cases hq_sm : ‖lam q‖ < δ / 2
    · have hev : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖F ζ‖ ≤
          c_hi * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 +
            C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * B_near ^ K_near * ‖ζ - lam q‖ := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds
          (mem_ball_self (by positivity : 0 < min 1 (min (a / 2) (δ / 2))))),
          eventually_ne_squareLatticePoint ha 0] with ζ hζb hζ_ne
        have hζ_lt := mem_ball_zero_iff.mp hζb
        have hq_near : q ∈ perturbedNearFinset a M δ ζ := (mem_perturbedNearFinset_iff ha).mpr (by
          have h1 : ‖ζ - squareLatticePoint a q‖ ≤
              (‖ζ‖ + ‖lam q‖) + ‖lam q - squareLatticePoint a q‖ := by
            rw [show ζ - squareLatticePoint a q = (ζ - lam q) + (lam q - squareLatticePoint a q) by
              ring]
            exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
          have hζ_ad := hζ_lt.trans_le (min_le_right _ _)
          rw [perturbedNearRadius_def]
          linarith [hdisp q, min_le_left (a / 2) (δ / 2), min_le_right (a / 2) (δ / 2)])
        have hprod_le : ∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖ ≤
            B_near ^ K_near * ‖ζ - lam q‖ := by
          rw [← Finset.mul_prod_erase _ _ hq_near, mul_comm ‖ζ - lam q‖]
          exact mul_le_mul_of_nonneg_right
            (prod_subset_perturbedNearFinset_le ha hdisp (Finset.erase_subset q _)) (norm_nonneg _)
        exact ((hmaster lam hdisp N ζ ((hmono (hζ_lt.le.trans (min_le_left _ _))).trans hN1)
          hζ_ne).2.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))).trans_eq (by ring)
      have htend_rhs : Tendsto (fun ζ : ℂ ↦ c_hi * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 +
          C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * B_near ^ K_near * ‖ζ - lam q‖)
          (𝓝[≠] (0 : ℂ)) (𝓝 (C_0 * ‖lam q‖)) := by
        simpa [C_0, norm_neg] using
          ((hcont_g.fun_mul (continuous_id.sub (continuous_const (y := lam q))).norm).continuousAt
            (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      rw [div_le_iff₀ (norm_pos_iff.mpr hlamq_ne)]
      exact (le_of_tendsto_of_tendsto (htend0_of hN1) htend_rhs hev).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_0.le (le_max_left _ _))
          (norm_nonneg _))
    · push Not at hq_sm
      exact (div_le_div₀ hC_0.le (hbound0 hN1) (by positivity) hq_sm).trans
        ((by ring : C_0 / (δ / 2) = C_0 * (2 / δ)).le.trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_0.le))
  have hden_ge : C_den * Real.exp ((1 / 2 + ε) * ‖lam q‖ ^ 2) ≤
      ‖meromorphicTrailingCoeffAt F (lam q)‖ := by
    have htendq : Tendsto (fun ζ ↦ ‖(ζ - lam q)⁻¹ * F ζ‖) (𝓝[≠] (lam q))
        (𝓝 ‖meromorphicTrailingCoeffAt F (lam q)‖) := by
      have ht := hFq_mo.1.tendsto_nhds_meromorphicTrailingCoeffAt.norm
      rw [hFq_ord, show ((1 : WithTop ℤ).untop₀ : ℤ) = 1 from rfl] at ht
      simpa only [Pi.smul_apply', Pi.inv_apply, smul_eq_mul, zpow_neg_one] using ht
    have hcont_l : Continuous (fun ζ : ℂ ↦ c_lo * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 -
        C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * min 1 (δ / 2) ^ K_near) := by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using
        (continuous_gauss_log c_lo (π / (2 * a ^ 2)) C_star (-1)).fun_mul continuous_const
    have hev : ∀ᶠ ζ in 𝓝[≠] (lam q),
        c_lo * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 -
          C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) * min 1 (δ / 2) ^ K_near ≤
        ‖(ζ - lam q)⁻¹ * F ζ‖ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds
        (mem_ball_self (by positivity : 0 < min 1 (δ / 2)))),
        self_mem_nhdsWithin, eventually_ne_squareLatticePoint ha (lam q)] with ζ hζb hζne hζ_lat
      have hζ_lt : ‖ζ - lam q‖ < min 1 (δ / 2) := by simpa [mem_ball, dist_eq_norm] using hζb
      have hζ_pos : 0 < ‖ζ - lam q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζne)
      have hζ_norm_le : ‖ζ‖ ≤ ‖lam q‖ + 1 := by
        have := norm_sub_norm_le ζ (lam q)
        linarith [hζ_lt.trans_le (min_le_left _ _)]
      have hNζ := (hmono hζ_norm_le).trans hNq
      have hq_near : q ∈ perturbedNearFinset a M δ ζ := (mem_perturbedNearFinset_iff ha).mpr (by
        have h1 : ‖ζ - squareLatticePoint a q‖ ≤
            ‖ζ - lam q‖ + ‖lam q - squareLatticePoint a q‖ := by
          rw [show ζ - squareLatticePoint a q = (ζ - lam q) + (lam q - squareLatticePoint a q) by
            ring]
          exact norm_add_le _ _
        rw [perturbedNearRadius_def]; linarith [hdisp q, hζ_lt.trans_le (min_le_right _ _)])
      have hprod_ge : min 1 (δ / 2) ^ K_near ≤
          ∏ p ∈ (perturbedNearFinset a M δ ζ).erase q, ‖ζ - lam p‖ :=
        (pow_le_pow_of_le_one (le_min zero_le_one (by positivity)) (min_le_left _ _)
          (Finset.card_erase_le.trans (card_perturbedNearFinset_le a M δ ζ))).trans (by
            rw [← Finset.prod_const (s := (perturbedNearFinset a M δ ζ).erase q)]
            refine Finset.prod_le_prod₀ (fun _ _ ↦ le_min zero_le_one (by positivity)) fun p hp ↦ ?_
            have hpne : lam p ≠ lam q := fun h ↦ Finset.ne_of_mem_erase hp (hlam_inj h)
            have hdist : δ ≤ ‖lam p - lam q‖ := by
              simpa [dist_eq_norm] using (Metric.isUniformlyDiscreteWith_iff.mp hsep).2
                (lam p) (Set.mem_range_self p) (lam q) (Set.mem_range_self q) hpne
            have htri : ‖lam p - lam q‖ ≤ ‖ζ - lam q‖ + ‖ζ - lam p‖ := by
              rw [show lam p - lam q = (ζ - lam q) - (ζ - lam p) by ring]; exact norm_sub_le _ _
            exact (min_le_right _ _).trans (by linarith [hζ_lt.trans_le (min_le_right _ _)]))
      have hlo := (hmaster lam hdisp N ζ hNζ hζ_lat).1
      rw [← Finset.mul_prod_erase _ _ hq_near] at hlo; rw [norm_mul, norm_inv]
      exact (mul_le_mul_of_nonneg_left hprod_ge (by positivity)).trans
        ((by field_simp [hζ_pos.ne'] : _ = ‖ζ - lam q‖⁻¹ * (_ * (‖ζ - lam q‖ * _))).le.trans
          (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hζ_pos.le)))
    have hexp_ge : Real.exp (-D) * Real.exp ((1 / 2 + ε) * ‖lam q‖ ^ 2) ≤
        Real.exp ((π / (2 * a ^ 2)) * ‖lam q‖ ^ 2 -
          C_star * (1 + ‖lam q‖) * Real.log (2 + ‖lam q‖)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have := hD ‖lam q‖ (norm_nonneg (lam q))
      rw [show π / (2 * a ^ 2) = 1 / 2 + 4 * ε by dsimp only [ε]; ring]; linarith
    exact ((by dsimp only [C_den]; ring : C_den * Real.exp ((1 / 2 + ε) * ‖lam q‖ ^ 2) =
      c_lo * (Real.exp (-D) * Real.exp ((1 / 2 + ε) * ‖lam q‖ ^ 2)) *
        min 1 (δ / 2) ^ K_near).le.trans (by gcongr)).trans
      (le_of_tendsto_of_tendsto
        ((hcont_l.continuousAt (x := lam q)).tendsto.mono_left nhdsWithin_le_nhds) htendq hev)
  rw [div_mul_eq_div_div]
  exact (div_le_div₀ hC_num.le hnum_le (by positivity) hden_ge).trans_eq
    (by rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring)

private lemma residue_div_of_analyticAt_order_one {g H : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hH : MeromorphicAt H z) (hord : meromorphicOrderAt H z = 1) :
    TauCeti.Contour.residue (g / H) z = g z / meromorphicTrailingCoeffAt H z := by
  by_cases hgz : g z = 0
  · rw [hgz, zero_div]
    refine TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hg.meromorphicAt.div hH) ?_
    rw [meromorphicOrderAt_div hg.meromorphicAt hH, hord, hg.meromorphicOrderAt_eq]
    have hne0 := hg.analyticOrderAt_ne_zero.mpr hgz
    cases h : analyticOrderAt g z with
    | top => simp
    | coe n =>
      rw [h] at hne0
      have hn : 1 ≤ n := Nat.pos_of_ne_zero (by exact_mod_cast hne0)
      change (0 : WithTop ℤ) ≤ ((n : ℤ) - 1 : ℤ)
      exact WithTop.coe_le_coe.mpr (by omega)
  · have hord_g : meromorphicOrderAt g z = 0 := by
      rw [hg.meromorphicOrderAt_eq, hg.analyticOrderAt_eq_zero.mpr hgz]; rfl
    have hord_div : meromorphicOrderAt (g / H) z = -1 := by
      rw [meromorphicOrderAt_div hg.meromorphicAt hH, hord_g, hord]; rfl
    rw [TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord_div,
      div_eq_mul_inv, hg.meromorphicAt.meromorphicTrailingCoeffAt_mul hH.inv,
      meromorphicTrailingCoeffAt_inv, hg.meromorphicTrailingCoeffAt_of_ne_zero hgz, div_eq_mul_inv]

private lemma residue_fock_div_id_mul_perturbedSigmaN {a M R : ℝ} {N : ℕ} (ha : 0 < a) (hM : 0 ≤ M)
    (hR : 0 < R) {lam : ℤ × ℤ → ℂ} (hlam_inj : Function.Injective lam)
    (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) (h0_not : (0 : ℂ) ∉ Set.range lam)
    (hN0 : perturbedCutoff a M ≤ N) (hRN : R + M ≤ a * (N : ℝ))
    (f : BargmannFockSpace 1) :
    let F := perturbedSigmaN a M lam N
    let hfun : ℂ → ℂ := (f : ℂ → ℂ) / (id * F)
    (∀ z ∈ closedBall (0 : ℂ) R, MeromorphicAt hfun z) ∧
    meromorphicTrailingCoeffAt F 0 ≠ 0 ∧
    TauCeti.Contour.residue hfun 0 = f 0 / meromorphicTrailingCoeffAt F 0 ∧
    (∀ q : ℤ × ℤ, ‖lam q‖ ≤ R → TauCeti.Contour.residue hfun (lam q) =
      f (lam q) / (lam q * meromorphicTrailingCoeffAt F (lam q))) ∧
    (∀ z ∈ closedBall (0 : ℂ) R, meromorphicOrderAt hfun z < 0 → z = 0 ∨ z ∈ Set.range lam) := by
  classical
  intro F hfun
  have hF_mo : ∀ z ∈ closedBall (0 : ℂ) R, MeromorphicAt F z ∧
      (z ∈ Set.range lam → meromorphicOrderAt F z = 1) ∧
      (z ∉ Set.range lam → meromorphicOrderAt F z = 0) := fun z hz ↦
    meromorphicAt_and_order_perturbedSigmaN ha hM hlam_inj hdisp hN0
      (by linarith [mem_closedBall_zero_iff.mp hz])
  have hf_an : ∀ z : ℂ, AnalyticAt ℂ (f : ℂ → ℂ) z := fun z ↦
    f.differentiable.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)
  have hh_m : ∀ z ∈ closedBall (0 : ℂ) R, MeromorphicAt hfun z := fun z hz ↦
    (hf_an z).meromorphicAt.div (analyticAt_id.meromorphicAt.mul (hF_mo z hz).1)
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hF0_ord : meromorphicOrderAt F 0 = 0 := (hF_mo 0 h0_mem).2.2 h0_not
  have hF0_tc_ne : meromorphicTrailingCoeffAt F 0 ≠ 0 :=
    (hF_mo 0 h0_mem).1.meromorphicTrailingCoeffAt_ne_zero
      (by rw [hF0_ord]; exact WithTop.coe_ne_top)
  have hres0 : TauCeti.Contour.residue hfun 0 = f 0 / meromorphicTrailingCoeffAt F 0 := by
    rw [residue_div_of_analyticAt_order_one (hf_an 0)
      (analyticAt_id.meromorphicAt.mul (hF_mo 0 h0_mem).1)
      (by rw [meromorphicOrderAt_mul analyticAt_id.meromorphicAt (hF_mo 0 h0_mem).1,
            show meromorphicOrderAt (id : ℂ → ℂ) 0 = 1 by simp, hF0_ord, add_zero]),
      analyticAt_id.meromorphicAt.meromorphicTrailingCoeffAt_mul (hF_mo 0 h0_mem).1,
      show meromorphicTrailingCoeffAt (id : ℂ → ℂ) 0 = 1 by
        rw [show (id : ℂ → ℂ) = (· - (0 : ℂ)) by ext; simp, meromorphicTrailingCoeffAt_id_sub_const]
        simp,
      one_mul]
  have hres_lam : ∀ q : ℤ × ℤ, ‖lam q‖ ≤ R → TauCeti.Contour.residue hfun (lam q) =
      f (lam q) / (lam q * meromorphicTrailingCoeffAt F (lam q)) := fun q hqR ↦ by
    have hq_mem : lam q ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hqR
    have hlamq_ne : lam q ≠ 0 := fun h ↦ h0_not ⟨q, h⟩
    have hord_id : meromorphicOrderAt (id : ℂ → ℂ) (lam q) = 0 := by
      rw [analyticAt_id.meromorphicOrderAt_eq, analyticAt_id.analyticOrderAt_eq_zero.mpr hlamq_ne]
      rfl
    have hFq_ord : meromorphicOrderAt F (lam q) = 1 := (hF_mo (lam q) hq_mem).2.1 ⟨q, rfl⟩
    rw [residue_div_of_analyticAt_order_one (hf_an (lam q))
      (analyticAt_id.meromorphicAt.mul (hF_mo (lam q) hq_mem).1)
      (by rw [meromorphicOrderAt_mul analyticAt_id.meromorphicAt (hF_mo (lam q) hq_mem).1,
            hord_id, hFq_ord, zero_add]),
      analyticAt_id.meromorphicAt.meromorphicTrailingCoeffAt_mul (hF_mo (lam q) hq_mem).1,
      analyticAt_id.meromorphicTrailingCoeffAt_of_ne_zero hlamq_ne, id_eq]
  refine ⟨hh_m, hF0_tc_ne, hres0, hres_lam, fun z hz hlt ↦ ?_⟩
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · right; by_contra hnot
    have hord_id : meromorphicOrderAt (id : ℂ → ℂ) z = 0 := by
      rw [analyticAt_id.meromorphicOrderAt_eq, analyticAt_id.analyticOrderAt_eq_zero.mpr hz0]; rfl
    have hF_0 : meromorphicOrderAt F z = 0 := (hF_mo z hz).2.2 hnot
    have hnonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt hfun z := by
      dsimp only [hfun]
      rw [meromorphicOrderAt_div (hf_an z).meromorphicAt
            (analyticAt_id.meromorphicAt.mul (hF_mo z hz).1),
        meromorphicOrderAt_mul analyticAt_id.meromorphicAt (hF_mo z hz).1, hord_id, hF_0,
        add_zero, sub_zero, (hf_an z).meromorphicOrderAt_eq]
      cases analyticOrderAt (f : ℂ → ℂ) z with
      | top => exact le_top
      | coe n => exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg n)
    exact not_lt_of_ge hnonneg hlt

private lemma exists_circle_bound_fock_div_id_mul_perturbedSigmaN
    {a M δ c_lo C_star D_circ C_0 η : ℝ} (ha : 0 < a) (ha_pi : a ^ 2 < π) (hM : 0 ≤ M)
    (hc_lo : 0 < c_lo) (hC_0 : 0 < C_0) (hη : 0 < η) {lam : ℤ × ℤ → ℂ}
    (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M)
    (hmaster_lo : ∀ (N : ℕ) (ζ : ℂ),
      max (perturbedCutoff a M)
        (Nat.ceil (4 * (‖ζ‖ + perturbedNearRadius a M δ) / a) + 2) ≤ N →
      (∀ p, ζ ≠ squareLatticePoint a p) →
      c_lo * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 -
          C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
        (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) ≤ ‖perturbedSigmaN a M lam N ζ‖)
    (hD_circ : ∀ r : ℝ, 0 ≤ r →
      (C_star + 2 *
        (((2 * (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2 : ℕ) : ℝ)) *
        (1 + r) * Real.log (2 + r) ≤
      2 * ((π / (2 * a ^ 2) - 1 / 2) / 4) * r ^ 2 + D_circ)
    (f : BargmannFockSpace 1) :
    ∃ (R : ℝ) (N_R N : ℕ), 0 < R ∧
      N = max (perturbedCutoff a M)
        (Nat.ceil (4 * (R + 1 + perturbedNearRadius a M δ) / a) + 2) ∧
      (∀ p ∉ latticeBox N_R, R < ‖lam p‖) ∧ (∀ p ∈ latticeBox N_R, ‖lam p‖ ≠ R) ∧
      ‖(2 * (π : ℂ) * Complex.I)⁻¹ •
        circleIntegral ((f : ℂ → ℂ) / (id * perturbedSigmaN a M lam N)) 0 R‖ ≤ η / C_0 := by
  let ε : ℝ := (π / (2 * a ^ 2) - 1 / 2) / 4
  have hε : 0 < ε := by
    dsimp only [ε]; have := (one_lt_div (by positivity : (0 : ℝ) < a ^ 2)).mpr ha_pi
    linarith [show π / (2 * a ^ 2) = (π / a ^ 2) / 2 by ring]
  let K_near : ℕ := (2 * (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2
  let C_poly : ℝ := 4 * (2 / a + (2 * M + 8) / a + 8) ^ 2 + 2
  have hC_poly : 1 ≤ C_poly := by dsimp only [C_poly]; nlinarith
  let C_circ : ℝ := C_0 * ‖f‖ / c_lo * C_poly ^ K_near * Real.exp D_circ
  have hC_circ_nn : 0 ≤ C_circ := by positivity
  obtain ⟨R₀, hR₀_ge1, hR₀_sm⟩ : ∃ R₀ ≥ (1 : ℝ), C_circ * Real.exp (-2 * ε * R₀ ^ 2) ≤ η := by
    refine ⟨max 1 (Real.sqrt ((Real.log ((C_circ + 1) / η) + 1) / (2 * ε))), le_max_left _ _, ?_⟩
    set R₀ := max 1 (Real.sqrt ((Real.log ((C_circ + 1) / η) + 1) / (2 * ε)))
    have hsq : (Real.log ((C_circ + 1) / η) + 1) / (2 * ε) ≤ R₀ ^ 2 := by
      by_cases hneg : (Real.log ((C_circ + 1) / η) + 1) / (2 * ε) ≤ 0
      · exact hneg.trans (sq_nonneg R₀)
      · push Not at hneg
        exact (Real.sq_sqrt hneg.le).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
    have hexp_le : Real.exp (-2 * ε * R₀ ^ 2) ≤ η / (C_circ + 1) := by
      rw [show η / (C_circ + 1) = Real.exp (-Real.log ((C_circ + 1) / η)) by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]]
      exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ (show 0 < 2 * ε by positivity)).mp hsq])
    exact (mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
      (mul_div_cancel₀ η (by positivity))
  let N_R : ℕ := Nat.ceil ((R₀ + 2 + M) / a) + 1
  let S_rad : Finset ℝ :=
    (latticeBox N_R).image (fun p ↦ ‖lam p‖) ∪
      (latticeBox N_R).image (fun p ↦ ‖squareLatticePoint a p‖)
  let m_R : ℕ := 2 * (2 * N_R + 1) ^ 2
  have hS_card : S_rad.card ≤ m_R :=
    (Finset.card_union_le _ _).trans
      ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
        (by rw [card_latticeBox]; dsimp only [m_R]; ring))
  obtain ⟨R, hR_mem, hR_gap⟩ := exists_gap_in_unit_interval R₀ S_rad m_R hS_card
  have hR_pos : 0 < R := by linarith [hR_mem.1]
  let N : ℕ := max (perturbedCutoff a M)
    (Nat.ceil (4 * (R + 1 + perturbedNearRadius a M δ) / a) + 2)
  let F := perturbedSigmaN a M lam N; let hfun : ℂ → ℂ := (f : ℂ → ℂ) / (id * F)
  have hout_gt : ∀ p ∉ latticeBox N_R,
      R₀ + 2 < ‖lam p‖ ∧ R₀ + 2 < ‖squareLatticePoint a p‖ := fun p hp ↦ by
    have h1 : (N_R : ℝ) < (latticeLInf p : ℝ) := by
      exact_mod_cast Nat.lt_of_not_le (mt mem_latticeBox_iff.mpr hp)
    have h2 : (R₀ + 2 + M) / a < (N_R : ℝ) := by
      dsimp only [N_R]; push_cast; linarith [Nat.le_ceil ((R₀ + 2 + M) / a)]
    have h3 : R₀ + 2 + M < ‖squareLatticePoint a p‖ := by
      have := (div_lt_iff₀' ha).mp (h2.trans h1)
      linarith [mul_latticeLInf_le_norm_squareLatticePoint ha p]
    have h4 := norm_sub_norm_le (squareLatticePoint a p) (lam p); rw [norm_sub_rev] at h4
    exact ⟨by linarith [hdisp p], by linarith⟩
  have hcircle_avoid : ∀ ζ : ℂ, ‖ζ‖ = R → (∀ p, ζ ≠ squareLatticePoint a p) ∧
      (∀ p, (2 * ((m_R : ℝ) + 1))⁻¹ ≤ ‖ζ - lam p‖) := fun ζ hζR ↦ by
    have hw_le1 : (2 * ((m_R : ℝ) + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m_R])
    refine ⟨fun p heq ↦ ?_, fun p ↦ ?_⟩
    · by_cases hp : p ∈ latticeBox N_R
      · have hg := hR_gap ‖squareLatticePoint a p‖
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
        rw [← heq, hζR, sub_self, abs_zero] at hg
        linarith [show (0 : ℝ) < (2 * ((m_R : ℝ) + 1))⁻¹ by positivity]
      · linarith [(hout_gt p hp).2, hR_mem.2, congrArg norm heq]
    · by_cases hp : p ∈ latticeBox N_R
      · have hg := hR_gap ‖lam p‖ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
        exact hg.trans ((by rw [hζR] : |R - ‖lam p‖| = |‖ζ‖ - ‖lam p‖|).le.trans
          (abs_norm_sub_norm_le ζ (lam p)))
      · have := norm_sub_norm_le (lam p) ζ; rw [norm_sub_rev] at this
        linarith [(hout_gt p hp).1, hR_mem.2]
  refine ⟨R, N_R, N, hR_pos, rfl, fun p hp ↦ by linarith [(hout_gt p hp).1, hR_mem.2],
    fun p hp heq ↦ ?_, ?_⟩
  · have hg := hR_gap ‖lam p‖ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    rw [heq, sub_self, abs_zero] at hg
    linarith [show (0 : ℝ) < (2 * ((m_R : ℝ) + 1))⁻¹ by positivity]
  have hbound : ∀ ζ ∈ sphere (0 : ℂ) R, ‖hfun ζ‖ ≤ (η / C_0) / R := fun ζ hζ ↦ by
    have hζR : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm] using hζ
    obtain ⟨hζ_lat, hζ_sep⟩ := hcircle_avoid ζ hζR
    have hNζ : max (perturbedCutoff a M)
        (Nat.ceil (4 * (‖ζ‖ + perturbedNearRadius a M δ) / a) + 2) ≤ N :=
      max_le_max_left _ (Nat.add_le_add_right (Nat.ceil_mono (by rw [hζR]; gcongr; linarith)) 2)
    have hm_le : 2 * ((m_R : ℝ) + 1) ≤ C_poly * (2 + R) ^ 2 := by
      have hNR_le : (N_R : ℝ) ≤ (R₀ + 2 + M) / a + 2 := by
        dsimp only [N_R]; push_cast
        linarith [Nat.ceil_lt_add_one (show 0 ≤ (R₀ + 2 + M) / a by positivity)]
      have h2N : 2 * (N_R : ℝ) + 1 ≤ (2 / a + (2 * M + 8) / a + 8) * (2 + R) := by
        have := div_le_div_of_nonneg_right (by linarith [hR_mem.1] : R₀ + 2 + M ≤ R + 2 + M) ha.le
        have : 2 * ((R + 2 + M) / a) = (2 / a) * R + (2 * M + 4) / a := by ring
        have : (2 / a + (2 * M + 8) / a + 8) * (2 + R) = ((2 / a) * R + (2 * M + 4) / a + 5) +
            (4 / a + (2 * M + 12) / a + ((2 * M + 8) / a) * R + 8 * R + 11) := by ring
        linarith [show 0 ≤ 4 / a + (2 * M + 12) / a + ((2 * M + 8) / a) * R + 8 * R + 11 by
          positivity]
      dsimp only [m_R, C_poly]; push_cast
      have hsq := pow_le_pow_left₀ (by positivity) h2N 2
      have h2R1 : (1 : ℝ) ≤ (2 + R) ^ 2 := by nlinarith
      nlinarith [mul_pow (2 / a + (2 * M + 8) / a + 8) (2 + R) 2]
    have hF_lo : c_lo * Real.exp ((π / (2 * a ^ 2)) * R ^ 2 -
          C_star * (1 + R) * Real.log (2 + R)) *
          (C_poly * (2 + R) ^ 2)⁻¹ ^ K_near ≤ ‖F ζ‖ := by
      have hprod_ge : (C_poly * (2 + R) ^ 2)⁻¹ ^ K_near ≤
          ∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖ :=
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))
          (card_perturbedNearFinset_le a M δ ζ)).trans (by
            rw [← Finset.prod_const (s := perturbedNearFinset a M δ ζ)]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦
              (inv_anti₀ (by positivity) hm_le).trans (hζ_sep p))
      have h1 := hmaster_lo N ζ hNζ hζ_lat; rw [hζR] at h1
      exact (mul_le_mul_of_nonneg_left hprod_ge (by positivity)).trans h1
    have hpow_eq : ((2 + R) ^ 2) ^ K_near = Real.exp ((2 * (K_near : ℝ)) * Real.log (2 + R)) := by
      rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      congr 1; push_cast; ring
    have hexp_comb : C_star * (1 + R) * Real.log (2 + R) +
        (2 * (K_near : ℝ)) * Real.log (2 + R) ≤ 2 * ε * R ^ 2 + D_circ := by
      have hlog_nn : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
      have h1 := mul_le_mul_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg (α := ℝ) K_near] :
          (2 * (K_near : ℝ)) ≤ (2 * (K_near : ℝ)) * (1 + R)) hlog_nn
      have h2 := hD_circ R hR_pos.le
      have h3 : (C_star + 2 * (K_near : ℝ)) * (1 + R) * Real.log (2 + R) =
          C_star * (1 + R) * Real.log (2 + R) +
            (2 * (K_near : ℝ)) * (1 + R) * Real.log (2 + R) := by ring
      dsimp only [K_near, ε] at h1 h3 ⊢; linarith
    have hpi : π / (2 * a ^ 2) = 1 / 2 + 4 * ε := by dsimp only [ε]; ring
    dsimp only [hfun]; simp only [Pi.div_apply, Pi.mul_apply, id_eq, norm_div, norm_mul, hζR]
    calc ‖f ζ‖ / (R * ‖F ζ‖)
        ≤ (Real.exp ((1 / 2 : ℝ) * R ^ 2) * ‖f‖) /
            (R * (c_lo * Real.exp ((π / (2 * a ^ 2)) * R ^ 2 -
              C_star * (1 + R) * Real.log (2 + R)) *
              (C_poly * (2 + R) ^ 2)⁻¹ ^ K_near)) :=
          div_le_div₀ (by positivity) (by simpa only [hζR] using f.norm_apply_le ζ)
            (by positivity) (mul_le_mul_of_nonneg_left hF_lo hR_pos.le)
      _ = (‖f‖ / c_lo * C_poly ^ K_near * Real.exp ((1 / 2 : ℝ) * R ^ 2 -
            ((π / (2 * a ^ 2)) * R ^ 2 - C_star * (1 + R) * Real.log (2 + R)) +
            (2 * (K_near : ℝ)) * Real.log (2 + R))) / R := by
          rw [mul_inv, mul_pow, inv_pow, inv_pow, hpow_eq, Real.exp_add, Real.exp_sub]
          field_simp [hR_pos.ne', hc_lo.ne', (Real.exp_pos _).ne']
          rw [mul_right_comm _ ‖f‖, ← Real.exp_add, mul_assoc ‖f‖, ← Real.exp_add, mul_comm ‖f‖]
          congr 2; field_simp [ha.ne']; ring
      _ ≤ (‖f‖ / c_lo * C_poly ^ K_near * Real.exp (D_circ - 2 * ε * R ^ 2)) / R := by
          gcongr; rw [hpi]; linarith
      _ ≤ (‖f‖ / c_lo * C_poly ^ K_near * Real.exp D_circ * Real.exp (-2 * ε * R₀ ^ 2)) / R := by
          rw [show D_circ - 2 * ε * R ^ 2 = D_circ + (-2 * ε * R ^ 2) by ring, Real.exp_add,
            ← mul_assoc]
          have hsq := pow_le_pow_left₀ (by linarith) hR_mem.1 2
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
            hR_pos.le
      _ = (C_circ * Real.exp (-2 * ε * R₀ ^ 2) / C_0) / R := by
          dsimp only [C_circ]; field_simp [hR_pos.ne', hC_0.ne']
      _ ≤ (η / C_0) / R := by gcongr
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le hbound
  rw [smul_eq_mul] at hci ⊢
  exact (by simpa only [abs_of_pos hR_pos, mul_comm (2 : ℂ), mul_assoc] using hci :
    ‖(2 * (π : ℂ) * Complex.I)⁻¹ * circleIntegral hfun 0 R‖ ≤ R * ((η / C_0) / R)).trans_eq
    (mul_div_cancel₀ _ hR_pos.ne')

/-- **Seip–Wallstén perturbed Lagrange interpolation bound**: for any supercritical square lattice
step `a > 0` (`a ^ 2 < π`), displacement bound `M ≥ 0`, and separation `δ > 0`, there exists a
uniform constant `C > 0` (independent of `lam` and `f`) such that every `f : BargmannFockSpace 1`
and every `δ`-separated `M`-perturbation `lam : ℤ × ℤ → ℂ` of `squareLatticePoint a` avoiding `0`
satisfies `‖f 0‖ ≤ C * ∑' p, ‖f (lam p)‖ * exp (-(1/2) ‖lam p‖^2) * exp (-ε ‖lam p‖^2)`. -/
theorem exists_const_norm_apply_zero_le_tsum_perturbed_squareLattice {a M δ : ℝ} (ha : 0 < a)
    (ha_pi : a ^ 2 < π) (hM : 0 ≤ M) (hδ : 0 < δ) :
    let ε := (π / (2 * a ^ 2) - 1 / 2) / 4
    ∃ C > 0, ∀ {lam : ℤ × ℤ → ℂ}, Function.Injective lam →
      Metric.IsUniformlyDiscreteWith δ (Set.range lam) →
      (∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) → (0 : ℂ) ∉ Set.range lam →
      ∀ f : BargmannFockSpace 1,
        ‖f 0‖ ≤ C * ∑' p : ℤ × ℤ, ‖f (lam p)‖ * Real.exp (-(1 / 2 : ℝ) * ‖lam p‖ ^ 2) *
          Real.exp (-ε * ‖lam p‖ ^ 2) := by
  classical
  intro ε
  have hε : 0 < ε := by
    dsimp only [ε]; have := (one_lt_div (by positivity : (0 : ℝ) < a ^ 2)).mpr ha_pi
    linarith [show π / (2 * a ^ 2) = (π / a ^ 2) / 2 by ring]
  obtain ⟨c_lo, hc_lo, _, _, C_star, hC_star, hmaster⟩ :=
    exists_master_bounds_perturbedSigmaN ha hM hδ
  obtain ⟨C_0, hC_0, C_res, hC_res, hres_bounds⟩ :=
    norm_trailingCoeff_bounds_perturbedSigmaN ha ha_pi hM hδ
  let K_near : ℕ := (2 * (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2
  obtain ⟨D_circ, _, hD_circ⟩ := absorb_linear_log_into_sq
    (show 0 ≤ C_star + 2 * (K_near : ℝ) by positivity) (show 0 < 2 * ε by positivity)
  refine ⟨C_res, hC_res, fun {lam} hlam_inj hsep hdisp h0_not f ↦ ?_⟩
  have : Fact (0 < ε) := ⟨hε⟩
  have hsum_exp : Summable (fun p : ℤ × ℤ ↦ Real.exp (-ε * ‖lam p‖ ^ 2)) := by
    obtain ⟨_, _, hker⟩ :=
      ((isBesselFamily_fockNormKernel_tfae (α := ε) (Set.range lam)).out 3 2).mp
        hsep.isUniformlyDiscrete.hasBoundedDiskCounts
    have hcomp := (Equiv.summable_iff (Equiv.ofInjective lam hlam_inj)).mpr (hker 0).1
    simpa only [Function.comp_def, Equiv.ofInjective_apply, sub_zero] using hcomp
  have hsum_rhs : Summable (fun p : ℤ × ℤ ↦ ‖f (lam p)‖ *
      Real.exp (-(1 / 2 : ℝ) * ‖lam p‖ ^ 2) * Real.exp (-ε * ‖lam p‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ by
      have hf_le : ‖f (lam p)‖ * Real.exp (-(1 / 2 : ℝ) * ‖lam p‖ ^ 2) ≤ ‖f‖ :=
        (mul_le_mul_of_nonneg_right (f.norm_apply_le (lam p)) (Real.exp_pos _).le).trans_eq (by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf; simp)
      exact mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le) (hsum_exp.mul_left ‖f‖)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨R, N_R, N, hR_pos, hN_eq, hout_gt, hin_ne, hcirc_norm⟩ :=
    exists_circle_bound_fock_div_id_mul_perturbedSigmaN ha ha_pi hM hc_lo hC_0 hη hdisp
      (fun N ζ hN hζ ↦ (hmaster lam hdisp N ζ hN hζ).1) hD_circ f
  let F := perturbedSigmaN a M lam N; let hfun : ℂ → ℂ := (f : ℂ → ℂ) / (id * F)
  have hN0 : perturbedCutoff a M ≤ N := by rw [hN_eq]; exact le_max_left _ _
  have hRN : R + M ≤ a * (N : ℝ) := by
    have hge := mul_ge_of_perturbedCutoff_le ha hN_eq.ge
    rw [perturbedNearRadius_def] at hge; linarith
  have hN1 : max (perturbedCutoff a M)
      (Nat.ceil (4 * (1 + perturbedNearRadius a M δ) / a) + 2) ≤ N := by
    rw [hN_eq]
    exact max_le_max_left _ (Nat.add_le_add_right (Nat.ceil_mono (by gcongr; linarith)) 2)
  obtain ⟨hh_m, hF0_tc_ne, hres0, hres_lam, hpoles⟩ :=
    residue_fock_div_id_mul_perturbedSigmaN ha hM hR_pos hlam_inj hdisp h0_not hN0 hRN f
  obtain ⟨hC0_le, hres_bound⟩ := hres_bounds hlam_inj hsep hdisp h0_not (N := N)
  let S_lam : Finset (ℤ × ℤ) := (latticeBox N_R).filter (fun p ↦ ‖lam p‖ < R)
  let S_poles : Finset ℂ := insert 0 (S_lam.image lam)
  have hS_sub : (S_poles : Set ℂ) ⊆ ball (0 : ℂ) R := fun z hz ↦ by
    simp only [Finset.mem_coe, S_poles, S_lam, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter] at hz
    rcases hz with rfl | ⟨p, ⟨_, hlt⟩, rfl⟩
    · exact mem_ball_self hR_pos
    · exact mem_ball_zero_iff.mpr hlt
  have hsupp : ∀ z ∈ closedBall (0 : ℂ) R, meromorphicOrderAt hfun z < 0 → z ∈ S_poles :=
    fun z hz hlt ↦ by
      rcases hpoles z hz hlt with rfl | ⟨p, rfl⟩
      · exact Finset.mem_insert_self 0 _
      · have hp_box : p ∈ latticeBox N_R := by
          by_contra hp; linarith [hout_gt p hp, mem_closedBall_zero_iff.mp hz]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem lam (Finset.mem_filter.mpr
          ⟨hp_box, lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) (hin_ne p hp_box)⟩))
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hR_pos S_poles hh_m hS_sub hsupp
  have hsum_poles : ∑ s ∈ S_poles, TauCeti.Contour.residue hfun s =
      f 0 / meromorphicTrailingCoeffAt F 0 +
      ∑ p ∈ S_lam, f (lam p) / (lam p * meromorphicTrailingCoeffAt F (lam p)) := by
    have h0_not_in : (0 : ℂ) ∉ S_lam.image lam := by
      simp only [Finset.mem_image]; rintro ⟨p, _, hp⟩; exact h0_not ⟨p, hp⟩
    rw [Finset.sum_insert h0_not_in, hres0, Finset.sum_image (fun _ _ _ _ h ↦ hlam_inj h)]
    congr 1; exact Finset.sum_congr rfl fun p hp ↦ hres_lam p (Finset.mem_filter.mp hp).2.le
  have h2pi_ne : (2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hf0_eq : f 0 = meromorphicTrailingCoeffAt F 0 *
      ((2 * (π : ℂ) * Complex.I)⁻¹ • circleIntegral hfun 0 R) -
      ∑ p ∈ S_lam, (meromorphicTrailingCoeffAt F 0 /
        (lam p * meromorphicTrailingCoeffAt F (lam p))) * f (lam p) := by
    have h1 : (2 * (π : ℂ) * Complex.I)⁻¹ • circleIntegral hfun 0 R =
        f 0 / meromorphicTrailingCoeffAt F 0 +
        ∑ p ∈ S_lam, f (lam p) / (lam p * meromorphicTrailingCoeffAt F (lam p)) := by
      rw [hres_thm, smul_eq_mul, inv_mul_cancel_left₀ h2pi_ne, hsum_poles]
    have h2 := congrArg (meromorphicTrailingCoeffAt F 0 * ·) (eq_sub_of_add_eq h1.symm)
    rw [mul_div_cancel₀ _ hF0_tc_ne, mul_sub, Finset.mul_sum] at h2
    rw [h2]; congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
  calc ‖f 0‖
      ≤ ‖meromorphicTrailingCoeffAt F 0 *
            ((2 * (π : ℂ) * Complex.I)⁻¹ • circleIntegral hfun 0 R)‖ +
          ‖∑ p ∈ S_lam, (meromorphicTrailingCoeffAt F 0 /
            (lam p * meromorphicTrailingCoeffAt F (lam p))) * f (lam p)‖ :=
        hf0_eq ▸ norm_sub_le _ _
    _ ≤ η + ∑ p ∈ S_lam, C_res * (‖f (lam p)‖ * Real.exp (-(1 / 2 : ℝ) * ‖lam p‖ ^ 2) *
          Real.exp (-ε * ‖lam p‖ ^ 2)) := by
        refine add_le_add
          (by rw [norm_mul]
              exact (mul_le_mul (hC0_le hN1) hcirc_norm (norm_nonneg _) hC_0.le).trans_eq
                (mul_div_cancel₀ η hC_0.ne'))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_))
        have hp_lt : ‖lam p‖ < R := (Finset.mem_filter.mp hp).2
        have hNp : max (perturbedCutoff a M)
            (Nat.ceil (4 * (‖lam p‖ + 1 + perturbedNearRadius a M δ) / a) + 2) ≤ N := by
          rw [hN_eq]; exact max_le_max_left _ (Nat.add_le_add_right (Nat.ceil_mono (by gcongr)) 2)
        rw [norm_mul, norm_div, norm_mul]
        exact (mul_le_mul_of_nonneg_right (hres_bound p hNp) (norm_nonneg _)).trans_eq (by
          rw [show -(1 / 2 + ε) * ‖lam p‖ ^ 2 =
            -(1 / 2 : ℝ) * ‖lam p‖ ^ 2 + (-ε * ‖lam p‖ ^ 2) by ring, Real.exp_add]; ring)
    _ ≤ C_res * (∑' p : ℤ × ℤ, ‖f (lam p)‖ * Real.exp (-(1 / 2 : ℝ) * ‖lam p‖ ^ 2) *
          Real.exp (-ε * ‖lam p‖ ^ 2)) + η := by
        rw [← Finset.mul_sum, add_comm]
        gcongr; exact hsum_rhs.sum_le_tsum S_lam fun _ _ ↦ by positivity

end PerturbedInterpolation

/-! ### 2. Sharp Seip–Wallstén Sampling Sufficiency in `BargmannFockSpace α` -/

section SeipWallstenSampling

private lemma lintegral_exp_neg_mul_norm_sub_sq {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-ε * ‖z - w‖ ^ 2)) = ENNReal.ofReal (π / ε) := by
  have htrans : (∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-ε * ‖z - w‖ ^ 2))) =
      ∫⁻ u : ℂ, ENNReal.ofReal (Real.exp (-ε * ‖u‖ ^ 2)) :=
    lintegral_sub_left_eq_self (μ := (volume : Measure ℂ))
      (fun u : ℂ ↦ ENNReal.ofReal (Real.exp (-ε * ‖u‖ ^ 2))) z
  rw [htrans]
  have hmass := gaussianPlanarMeasure_univ hε
  rw [gaussianPlanarMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmass
  have heq : (fun u : ℂ ↦ ENNReal.ofReal (Real.exp (-ε * ‖u‖ ^ 2))) =
      fun u : ℂ ↦ ENNReal.ofReal (π / ε) * gaussianPlanarDensity ε u := by
    ext u; rw [gaussianPlanarDensity_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hε.ne', Real.pi_pos.ne']
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]

private lemma pointwise_fockNormKernel_sq_le {a M δ C_pt C_ker : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hC_ker : 0 ≤ C_ker)
    {ψ : ℤ × ℤ → ℂ} (hψ_inj : Function.Injective ψ)
    (hψ_sep : Metric.IsUniformlyDiscreteWith δ (Set.range ψ))
    (hψ_disp : ∀ p, ‖ψ p - squareLatticePoint a p‖ ≤ M)
    (hpt : ∀ {lam : ℤ × ℤ → ℂ}, Function.Injective lam →
      Metric.IsUniformlyDiscreteWith δ (Set.range lam) →
      (∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M + a) → (0 : ℂ) ∉ Set.range lam →
      ∀ f : BargmannFockSpace 1,
        ‖f 0‖ ≤ C_pt * ∑' p : ℤ × ℤ, ‖f (lam p)‖ * Real.exp (-(1 / 2 : ℝ) * ‖lam p‖ ^ 2) *
          Real.exp (-((π / (2 * a ^ 2) - 1 / 2) / 4) * ‖lam p‖ ^ 2))
    (f : BargmannFockSpace 1) {w : ℂ} (hw : w ∉ Set.range ψ)
    (hker_w : Summable
        (fun p : ℤ × ℤ ↦ Real.exp (-((π / (2 * a ^ 2) - 1 / 2) / 4) * ‖ψ p - w‖ ^ 2)) ∧
      (∑' p : ℤ × ℤ, Real.exp (-((π / (2 * a ^ 2) - 1 / 2) / 4) * ‖ψ p - w‖ ^ 2)) ≤ C_ker) :
    let ε := (π / (2 * a ^ 2) - 1 / 2) / 4
    ‖⟪fockNormKernel 1 w, f⟫_ℂ‖ ^ 2 ≤
      C_pt ^ 2 * (C_ker + 1) *
        ∑' p : ℤ × ℤ, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 * Real.exp (-ε * ‖ψ p - w‖ ^ 2) := by
  intro ε
  let q_w : ℤ × ℤ := nearestSquareLattice a w
  let lam_w : ℤ × ℤ → ℂ := fun p ↦ ψ (p + q_w) - w
  have hlam_inj : Function.Injective lam_w := fun p₁ p₂ h ↦
    add_right_cancel (hψ_inj (sub_left_inj.mp h))
  have hlam_sep : Metric.IsUniformlyDiscreteWith δ (Set.range lam_w) := by
    rw [Metric.isUniformlyDiscreteWith_iff]; refine ⟨hδ, ?_⟩
    rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
    have hψne : ψ (p₁ + q_w) ≠ ψ (p₂ + q_w) := fun h ↦ hne (by dsimp only [lam_w]; rw [h])
    simpa only [lam_w, dist_sub_right] using (Metric.isUniformlyDiscreteWith_iff.mp hψ_sep).2
      (ψ (p₁ + q_w)) (Set.mem_range_self _) (ψ (p₂ + q_w)) (Set.mem_range_self _) hψne
  have hlam_disp : ∀ p, ‖lam_w p - squareLatticePoint a p‖ ≤ M + a := fun p ↦ by
    have hlat : squareLatticePoint a (p + q_w) =
        squareLatticePoint a p + squareLatticePoint a q_w := by
      simp only [squareLatticePoint_apply, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
    have heq : lam_w p - squareLatticePoint a p =
        (ψ (p + q_w) - squareLatticePoint a (p + q_w)) - (w - squareLatticePoint a q_w) := by
      dsimp only [lam_w]; rw [hlat]; ring
    have hw_le : ‖w - squareLatticePoint a q_w‖ ≤ a := by
      have hr := norm_sub_nearestSquareLattice_re_im ha w
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hr.1, hr.2])
    rw [heq]; exact (norm_sub_le _ _).trans (add_le_add (hψ_disp (p + q_w)) hw_le)
  have h0_not : (0 : ℂ) ∉ Set.range lam_w := fun ⟨p, hp⟩ ↦ hw ⟨p + q_w, sub_eq_zero.mp hp⟩
  have hbase := hpt hlam_inj hlam_sep hlam_disp h0_not (weylTranslation 1 (-w) f)
  have hlhs : ‖weylTranslation 1 (-w) f 0‖ = ‖⟪fockNormKernel 1 w, f⟫_ℂ‖ := by
    have h1 := norm_weylTranslation_apply_mul_exp (α := 1) (-w) f 0
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one,
      zero_sub, neg_neg] at h1
    rw [h1, inner_fockNormKernel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hterm : ∀ p : ℤ × ℤ, ‖weylTranslation 1 (-w) f (lam_w p)‖ *
      Real.exp (-(1 / 2 : ℝ) * ‖lam_w p‖ ^ 2) * Real.exp (-ε * ‖lam_w p‖ ^ 2) =
      ‖⟪fockNormKernel 1 (ψ (p + q_w)), f⟫_ℂ‖ * Real.exp (-ε * ‖ψ (p + q_w) - w‖ ^ 2) := fun p ↦ by
    have h1 := norm_weylTranslation_apply_mul_exp (α := 1) (-w) f (lam_w p)
    rw [show lam_w p - (-w) = ψ (p + q_w) by dsimp only [lam_w]; ring] at h1
    rw [h1, inner_fockNormKernel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hlhs] at hbase
  have htsum_eq : (∑' p : ℤ × ℤ, ‖weylTranslation 1 (-w) f (lam_w p)‖ *
        Real.exp (-(1 / 2 : ℝ) * ‖lam_w p‖ ^ 2) * Real.exp (-ε * ‖lam_w p‖ ^ 2)) =
      ∑' p : ℤ × ℤ, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ * Real.exp (-ε * ‖ψ p - w‖ ^ 2) := by
    simp_rw [hterm]
    exact Equiv.tsum_eq (Equiv.addRight q_w)
      (fun p ↦ ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ * Real.exp (-ε * ‖ψ p - w‖ ^ 2))
  change ‖⟪fockNormKernel 1 w, f⟫_ℂ‖ ≤ C_pt * _ at hbase
  rw [htsum_eq] at hbase
  let u : ℤ × ℤ → ℝ := fun p ↦
    ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ * Real.exp (-(ε / 2) * ‖ψ p - w‖ ^ 2)
  let v : ℤ × ℤ → ℝ := fun p ↦ Real.exp (-(ε / 2) * ‖ψ p - w‖ ^ 2)
  have huv : ∀ p, u p * v p =
      ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ * Real.exp (-ε * ‖ψ p - w‖ ^ 2) := fun p ↦ by
    dsimp only [u, v]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hv_sq : ∀ p, v p ^ 2 = Real.exp (-ε * ‖ψ p - w‖ ^ 2) := fun p ↦ by
    dsimp only [v]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hu_sq : ∀ p, u p ^ 2 =
      ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 * Real.exp (-ε * ‖ψ p - w‖ ^ 2) := fun p ↦ by
    dsimp only [u]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  have hinner_le : ∀ p, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ≤ ‖f‖ := fun p ↦ by
    calc _ ≤ ‖fockNormKernel 1 (ψ p)‖ * ‖f‖ := norm_inner_le_norm _ _
      _ = ‖f‖ := by rw [norm_fockNormKernel, one_mul]
  have hsum_u2 : Summable (fun p ↦ u p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ by
      rw [hu_sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hinner_le p) 2)
        (Real.exp_pos _).le) (hker_w.1.mul_left (‖f‖ ^ 2))
  have hsum_uv : Summable (fun p ↦ u p * v p) :=
    Summable.of_nonneg_of_le (fun p ↦ by rw [huv]; positivity) (fun p ↦ by
      rw [huv]; exact mul_le_mul_of_nonneg_right (hinner_le p) (Real.exp_pos _).le)
      (hker_w.1.mul_left ‖f‖)
  have hcs : (∑' p : ℤ × ℤ, u p * v p) ≤ Real.sqrt ((∑' p : ℤ × ℤ, u p ^ 2) * (C_ker + 1)) := by
    refine hsum_uv.tsum_le_of_sum_le fun s ↦ ?_
    have h1 : ∑ p ∈ s, u p ^ 2 ≤ ∑' p : ℤ × ℤ, u p ^ 2 :=
      hsum_u2.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have h2 : ∑ p ∈ s, v p ^ 2 ≤ C_ker + 1 := by
      simp_rw [hv_sq]
      exact (hker_w.1.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le).trans (by linarith [hker_w.2])
    exact Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
      (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun _ ↦ sq_nonneg _)))
  have hcs_sq : (∑' p : ℤ × ℤ, u p * v p) ^ 2 ≤ (C_ker + 1) * ∑' p : ℤ × ℤ, u p ^ 2 := by
    calc _ ≤ Real.sqrt ((∑' p : ℤ × ℤ, u p ^ 2) * (C_ker + 1)) ^ 2 :=
          pow_le_pow_left₀ (tsum_nonneg fun p ↦ by rw [huv]; positivity) hcs 2
      _ = (C_ker + 1) * ∑' p : ℤ × ℤ, u p ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)), mul_comm]
  simp_rw [← huv] at hbase
  calc ‖⟪fockNormKernel 1 w, f⟫_ℂ‖ ^ 2
      ≤ (C_pt * ∑' p : ℤ × ℤ, u p * v p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbase 2
    _ = C_pt ^ 2 * (∑' p : ℤ × ℤ, u p * v p) ^ 2 := mul_pow _ _ 2
    _ ≤ C_pt ^ 2 * ((C_ker + 1) * ∑' p : ℤ × ℤ, u p ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg C_pt)
    _ = C_pt ^ 2 * (C_ker + 1) *
          ∑' p : ℤ × ℤ, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 * Real.exp (-ε * ‖ψ p - w‖ ^ 2) := by
        simp_rw [hu_sq]; ring

private lemma exists_isSamplingSet_bargmannFock_one {Λ Λ' : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) (hsub : Λ' ⊆ Λ)
    (hΛ'_ud : Metric.IsUniformlyDiscrete Λ') (hdens : (1 : ℝ) / π < lowerBeurlingDensity Λ') :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace 1) Λ A B := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨δ, hsep_Λ'⟩ := hΛ'_ud
  have hδ : 0 < δ := hsep_Λ'.pos
  let d : ℝ := (1 / π + lowerBeurlingDensity Λ') / 2
  have hd_gt : 1 / π < d := by dsimp only [d]; linarith
  have hd_lt : d < lowerBeurlingDensity Λ' := by dsimp only [d]; linarith
  have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
  let a : ℝ := (Real.sqrt d)⁻¹
  have ha : 0 < a := by positivity
  have ha_sq : a ^ 2 = d⁻¹ := by dsimp only [a]; rw [inv_pow, Real.sq_sqrt hd_pos.le]
  have ha_inv_sq : (a ^ 2)⁻¹ = d := by rw [ha_sq, inv_inv]
  have ha_pi : a ^ 2 < π := by
    rw [ha_sq, inv_lt_comm₀ hd_pos Real.pi_pos]; simpa [one_div] using hd_gt
  obtain ⟨M, hM, ψ, hψ_inj, hψ_mem, hψ_disp⟩ :=
    exists_bounded_displacement_injection_squareLattice
      hsep_Λ'.isUniformlyDiscrete.hasBoundedDiskCounts ha (by rwa [ha_inv_sq])
  have hψ_sep : Metric.IsUniformlyDiscreteWith δ (Set.range ψ) :=
    hsep_Λ'.subset (Set.range_subset_iff.mpr hψ_mem)
  let ε : ℝ := (π / (2 * a ^ 2) - 1 / 2) / 4
  have hε : 0 < ε := by
    dsimp only [ε]; have := (one_lt_div (by positivity : (0 : ℝ) < a ^ 2)).mpr ha_pi
    have : (1 / 2 : ℝ) < π / (2 * a ^ 2) := by
      rw [show π / (2 * a ^ 2) = (π / a ^ 2) / 2 by ring]; linarith
    linarith
  have : Fact (0 < ε) := ⟨hε⟩
  obtain ⟨C_pt, hC_pt, hpt⟩ :=
    exists_const_norm_apply_zero_le_tsum_perturbed_squareLattice ha ha_pi
      (show 0 ≤ M + a by positivity) hδ
  obtain ⟨C_ker, hC_ker, hker_sum⟩ :=
    ((isBesselFamily_fockNormKernel_tfae (α := ε) (Set.range ψ)).out 3 2).mp
      hψ_sep.isUniformlyDiscrete.hasBoundedDiskCounts
  obtain ⟨B₀, hB₀⟩ := ((isBesselFamily_fockNormKernel_tfae (α := 1) Λ).out 3 1).mp hΛ
  let A : ℝ := ε / (C_pt ^ 2 * (C_ker + 1))
  have hA_pos : 0 < A := by positivity
  let B : ℝ := max B₀ A
  have hB : InnerProductSpace.IsBesselFamily ℂ (fun x : Λ ↦ fockNormKernel 1 x) B :=
    hB₀.mono (le_max_left _ _)
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace 1) (x : ℂ)) =
      fun x : Λ ↦ fockNormKernel 1 x := funext fun x ↦ normKerFun_bargmannFockSpace 1 x
  refine ⟨A, B, ?_⟩
  rw [RKHS.isSamplingSet_iff_isHilbertFrame (fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero 1 z),
    hfun, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨hA_pos, le_max_right _ _, fun f ↦ ⟨hB.summable f, ?_, hB.tsum_le f⟩⟩
  have hker_p : ∀ w : ℂ, Summable (fun p : ℤ × ℤ ↦ Real.exp (-ε * ‖ψ p - w‖ ^ 2)) ∧
      (∑' p : ℤ × ℤ, Real.exp (-ε * ‖ψ p - w‖ ^ 2)) ≤ C_ker := fun w ↦ by
    have h := hker_sum w
    have heq : (fun p : ℤ × ℤ ↦ Real.exp (-ε * ‖ψ p - w‖ ^ 2)) =
        (fun x : Set.range ψ ↦ Real.exp (-ε * ‖(x : ℂ) - w‖ ^ 2)) ∘
          (Equiv.ofInjective ψ hψ_inj) := by ext p; rfl
    rw [heq]
    exact ⟨(Equiv.summable_iff _).mpr h.1, (Equiv.tsum_eq _ _).le.trans h.2⟩
  have hpt_ae : ∀ᵐ w : ℂ ∂volume,
      ‖⟪fockNormKernel 1 w, f⟫_ℂ‖ ^ 2 ≤
        C_pt ^ 2 * (C_ker + 1) *
          ∑' p : ℤ × ℤ, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 * Real.exp (-ε * ‖ψ p - w‖ ^ 2) := by
    have hae : ∀ᵐ w : ℂ ∂volume, w ∉ Set.range ψ := by
      rw [ae_iff]; simp only [Classical.not_not, Set.ofPred_mem_eq]
      exact (Set.countable_range ψ).measure_zero volume
    exact hae.mono fun w hw ↦
      pointwise_fockNormKernel_sq_le ha hδ hC_ker hψ_inj hψ_sep hψ_disp hpt f hw (hker_p w)
  have hsum_ψ : Summable (fun p : ℤ × ℤ ↦ ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2) :=
    (hB.summable f).comp_injective (i := fun p : ℤ × ℤ ↦ (⟨ψ p, hsub (hψ_mem p)⟩ : Λ))
      fun _ _ h ↦ hψ_inj (congrArg Subtype.val h)
  have htsum_sub : (∑' p : ℤ × ℤ, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2) ≤
      ∑' x : Λ, ‖⟪fockNormKernel 1 (x : ℂ), f⟫_ℂ‖ ^ 2 := by
    let ι : (ℤ × ℤ) → Λ := fun p ↦ ⟨ψ p, hsub (hψ_mem p)⟩
    have hι_inj : Function.Injective ι := fun _ _ h ↦ hψ_inj (congrArg Subtype.val h)
    exact hsum_ψ.tsum_le_of_sum_le fun s ↦ by
      rw [← Finset.sum_image (f := fun x : Λ ↦ ‖⟪fockNormKernel 1 (x : ℂ), f⟫_ℂ‖ ^ 2)
        (g := ι) (fun _ _ _ _ h ↦ hι_inj h)]
      exact (hB.summable f).sum_le_tsum (s.image ι) fun _ _ ↦ sq_nonneg _
  have hmain_ennr : ENNReal.ofReal (π * ‖f‖ ^ 2) ≤
      ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1) * (π / ε) *
        ∑' x : Λ, ‖⟪fockNormKernel 1 (x : ℂ), f⟫_ℂ‖ ^ 2) := by
    have hlhs_int : ENNReal.ofReal (π * ‖f‖ ^ 2) =
        ∫⁻ w : ℂ, ENNReal.ofReal (‖⟪fockNormKernel 1 w, f⟫_ℂ‖ ^ 2) := by
      have hres := BargmannFockSpace.mul_integral_norm_inner_fockNormKernel_sq f
      have hint : ∫ w : ℂ, ‖⟪fockNormKernel 1 w, f⟫_ℂ‖ ^ 2 = π * ‖f‖ ^ 2 := by
        rw [← hres]; field_simp [Real.pi_pos.ne']
      rw [← hint, ofReal_integral_eq_lintegral_ofReal f.integrable_norm_inner_fockNormKernel_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    calc ENNReal.ofReal (π * ‖f‖ ^ 2)
        = ∫⁻ w : ℂ, ENNReal.ofReal (‖⟪fockNormKernel 1 w, f⟫_ℂ‖ ^ 2) := hlhs_int
      _ ≤ ∫⁻ w : ℂ, ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1) *
            ∑' p : ℤ × ℤ, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 *
              Real.exp (-ε * ‖ψ p - w‖ ^ 2)) :=
          lintegral_mono_ae (hpt_ae.mono fun _ hw ↦ ENNReal.ofReal_le_ofReal hw)
      _ = ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1)) *
            ∫⁻ w : ℂ, ∑' p : ℤ × ℤ,
              ENNReal.ofReal (‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 *
                Real.exp (-ε * ‖ψ p - w‖ ^ 2)) := by
          have hrew : ∀ w : ℂ, ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1) *
              ∑' p : ℤ × ℤ, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 *
                Real.exp (-ε * ‖ψ p - w‖ ^ 2)) =
              ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1)) *
                ∑' p : ℤ × ℤ, ENNReal.ofReal (‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 *
                  Real.exp (-ε * ‖ψ p - w‖ ^ 2)) := fun w ↦ by
            have hsum_w : Summable (fun p : ℤ × ℤ ↦ ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2 *
                Real.exp (-ε * ‖ψ p - w‖ ^ 2)) :=
              Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ by
                have hle : ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ≤ ‖f‖ := by
                  calc _ ≤ ‖fockNormKernel 1 (ψ p)‖ * ‖f‖ := norm_inner_le_norm _ _
                    _ = ‖f‖ := by rw [norm_fockNormKernel, one_mul]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2)
                  (Real.exp_pos _).le) ((hker_p w).1.mul_left (‖f‖ ^ 2))
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_w]
          simp_rw [hrew]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1)) *
            ∑' p : ℤ × ℤ, ENNReal.ofReal (‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2) *
              ENNReal.ofReal (π / ε) := by
          congr 1
          rw [lintegral_tsum fun p ↦ (by fun_prop : Measurable _).aemeasurable]
          refine tsum_congr fun p ↦ ?_
          simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_exp_neg_mul_norm_sub_sq hε (ψ p)]
      _ = ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1) * (π / ε) *
            ∑' p : ℤ × ℤ, ‖⟪fockNormKernel 1 (ψ p), f⟫_ℂ‖ ^ 2) := by
          rw [ENNReal.tsum_mul_right, ← mul_assoc,
            mul_comm (ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1))),
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_ψ,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C_pt ^ 2 * (C_ker + 1) * (π / ε) *
            ∑' x : Λ, ‖⟪fockNormKernel 1 (x : ℂ), f⟫_ℂ‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htsum_sub (by positivity))
  have hmain := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain_ennr
  dsimp only [A]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hmul : π * (ε * ‖f‖ ^ 2) ≤
      π * ((∑' x : Λ, ‖⟪fockNormKernel 1 (x : ℂ), f⟫_ℂ‖ ^ 2) * (C_pt ^ 2 * (C_ker + 1))) := by
    have : C_pt ^ 2 * (C_ker + 1) * (π / ε) = π * (C_pt ^ 2 * (C_ker + 1)) / ε := by ring
    rw [this] at hmain
    have h1 := mul_le_mul_of_nonneg_left hmain hε.le
    have h2 : ε * (π * (C_pt ^ 2 * (C_ker + 1)) / ε *
        ∑' x : Λ, ‖⟪fockNormKernel 1 (x : ℂ), f⟫_ℂ‖ ^ 2) =
        π * ((∑' x : Λ, ‖⟪fockNormKernel 1 (x : ℂ), f⟫_ℂ‖ ^ 2) * (C_pt ^ 2 * (C_ker + 1))) := by
      field_simp [hε.ne']
    linarith
  exact le_of_mul_le_mul_left hmul Real.pi_pos

/-- **Seip–Wallstén sampling sufficiency theorem (bounded-disk-counts form)**: if `Λ ⊆ ℂ` has
bounded closed-disk counts and contains a uniformly discrete subset `Λ' ⊆ Λ` with strict
supercritical lower Beurling density `α / π < Complex.lowerBeurlingDensity Λ'`, then `Λ` is a
sampling set for `BargmannFockSpace α`. -/
theorem exists_isSamplingSet_bargmannFock_of_hasBoundedDiskCounts_and_subset {α : ℝ}
    [hα : Fact (0 < α)] {Λ Λ' : Set ℂ} (hΛ : HasBoundedDiskCounts Λ) (hsub : Λ' ⊆ Λ)
    (hΛ'_ud : Metric.IsUniformlyDiscrete Λ') (hdens : α / π < lowerBeurlingDensity Λ') :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B := by
  have hα_pos : 0 < α := hα.out
  let c : ℂ := (Real.sqrt α : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα_pos).ne'
  have : NeZero c := ⟨hc_ne⟩
  have hc_norm : ‖c‖ = Real.sqrt α := by
    dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
  have hc_sq : ‖c‖ ^ 2 = α := by rw [hc_norm, Real.sq_sqrt hα_pos.le]
  have hα_div : α / ‖c‖ ^ 2 = 1 := by rw [hc_sq, div_self hα_pos.ne']
  have hΓ_cnt : HasBoundedDiskCounts ((c * ·) '' Λ) := by
    rw [hasBoundedDiskCounts_iff] at hΛ ⊢
    obtain ⟨r, hr, K, hK⟩ := hΛ
    refine ⟨‖c‖ * r, mul_pos (norm_pos_iff.mpr hc_ne) hr, K, fun z ↦ ?_⟩
    have hpre : ((c * ·) '' Λ) ∩ closedBall z (‖c‖ * r) =
        (c * ·) '' (Λ ∩ closedBall (c⁻¹ * z) r) := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_image, mem_closedBall, dist_eq_norm]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hle⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        have h1 : c * (x - c⁻¹ * z) = c * x - z := by field_simp [hc_ne]
        rw [← h1, norm_mul] at hle
        exact le_of_mul_le_mul_left hle (norm_pos_iff.mpr hc_ne)
      · rintro ⟨x, ⟨hx, hle⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        have h1 : c * x - z = c * (x - c⁻¹ * z) := by field_simp [hc_ne]
        rw [h1, norm_mul]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg c)
    rw [hpre]
    exact ⟨(hK (c⁻¹ * z)).1.image _,
      (Set.ncard_image_le (hK (c⁻¹ * z)).1).trans (hK (c⁻¹ * z)).2⟩
  have hΓ'_ud : Metric.IsUniformlyDiscrete ((c * ·) '' Λ') := by
    obtain ⟨δ, hδ⟩ := hΛ'_ud
    refine ⟨‖c‖ * δ, ?_⟩
    rw [Metric.isUniformlyDiscreteWith_iff] at hδ ⊢
    refine ⟨mul_pos (norm_pos_iff.mpr hc_ne) hδ.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg (c * ·) h)
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hδ.2 x hx y hy hxy) (norm_nonneg c)
  have hΓ'_dens : (1 : ℝ) / π < lowerBeurlingDensity ((c * ·) '' Λ') := by
    rw [lowerBeurlingDensity_image_mul_left hΛ'_ud.hasBoundedDiskCounts hc_ne, inv_pow, hc_sq]
    have h1 := mul_lt_mul_of_pos_left hdens (inv_pos.mpr hα_pos)
    rwa [show α⁻¹ * (α / π) = 1 / π by field_simp [hα_pos.ne']] at h1
  obtain ⟨A, B, hs⟩ :=
    exists_isSamplingSet_bargmannFock_one hΓ_cnt (Set.image_mono hsub) hΓ'_ud hΓ'_dens
  have htrans : ∀ {β₁ β₂ : ℝ} [Fact (0 < β₁)] [Fact (0 < β₂)], β₁ = β₂ →
      RKHS.IsSamplingSet (BargmannFockSpace β₁) ((c * ·) '' Λ) A B →
      RKHS.IsSamplingSet (BargmannFockSpace β₂) ((c * ·) '' Λ) A B := by
    rintro β _ _ _ rfl h; exact h
  exact ⟨A, B, (isSamplingSet_bargmannFock_image_mul_left_iff Λ c A B).mp (htrans hα_div.symm hs)⟩

/-- **Seip–Wallstén sampling sufficiency theorem (finite-union form)**: if `Λ = ⋃ j, S j` is a
finite union of uniformly discrete subsets of `ℂ` and contains a uniformly discrete subset
`Λ' ⊆ Λ` with `α / π < Complex.lowerBeurlingDensity Λ'`, then `Λ` is a sampling set for
`BargmannFockSpace α`. -/
theorem exists_isSamplingSet_bargmannFock_of_finite_union_uniformlyDiscrete {α : ℝ}
    [Fact (0 < α)] {m : ℕ} {S : Fin m → Set ℂ} {Λ Λ' : Set ℂ}
    (hS : ∀ j, Metric.IsUniformlyDiscrete (S j)) (hΛ : Λ = ⋃ j, S j) (hsub : Λ' ⊆ Λ)
    (hΛ'_ud : Metric.IsUniformlyDiscrete Λ') (hdens : α / π < lowerBeurlingDensity Λ') :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B :=
  exists_isSamplingSet_bargmannFock_of_hasBoundedDiskCounts_and_subset
    (((isBesselFamily_fockNormKernel_tfae (α := α) Λ).out 4 3).mp
      (show ∃ (m : ℕ) (S : Fin m → Set ℂ),
        (∀ j, Metric.IsUniformlyDiscrete (S j)) ∧ Λ = ⋃ j, S j from ⟨m, S, hS, hΛ⟩))
    hsub hΛ'_ud hdens

/-- **Seip–Wallstén sampling sufficiency theorem (uniformly discrete form)**: every uniformly
discrete set `Λ ⊆ ℂ` with strict supercritical lower Beurling density
`α / π < Complex.lowerBeurlingDensity Λ` is a sampling set for `BargmannFockSpace α`. -/
theorem exists_isSamplingSet_bargmannFock_of_isUniformlyDiscrete {α : ℝ} [Fact (0 < α)]
    {Λ : Set ℂ} (hΛ : Metric.IsUniformlyDiscrete Λ) (hdens : α / π < lowerBeurlingDensity Λ) :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B :=
  exists_isSamplingSet_bargmannFock_of_hasBoundedDiskCounts_and_subset
    hΛ.hasBoundedDiskCounts subset_rfl hΛ hdens

end SeipWallstenSampling

/-! ### 3. Sharp Supercritical Lattice Sampling Corollaries -/

section LatticeCorollaries

/-- Sharp sampling sufficiency for a general non-degenerate planar lattice `ℤ ω₁ + ℤ ω₂`:
if `|(starRingEnd ℂ ω₁ * ω₂).im| < π / α`, then `Submodule.span ℤ {ω₁, ω₂}` is a sampling set
for `BargmannFockSpace α`. -/
theorem exists_isSamplingSet_bargmannFock_span_int_pair {α : ℝ} [hα : Fact (0 < α)]
    {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (harea : |(starRingEnd ℂ ω₁ * ω₂).im| < π / α) :
    ∃ A B : ℝ,
      RKHS.IsSamplingSet (BargmannFockSpace α)
        (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) A B := by
  refine exists_isSamplingSet_bargmannFock_of_isUniformlyDiscrete
    (isUniformlyDiscrete_span_int_pair hω) ?_
  rw [lowerBeurlingDensity_span_int_pair hω]
  have hα_pos : 0 < α := hα.out
  have hpos : 0 < |(starRingEnd ℂ ω₁ * ω₂).im| := abs_pos.mpr hω
  rw [lt_inv_comm₀ (by positivity) hpos]
  simpa [inv_div] using harea

/-- Sharp sampling sufficiency for a full `ℤ`-lattice `L : Submodule ℤ ℂ`:
if `ZLattice.covolume L < π / α`, then `L` is a sampling set for `BargmannFockSpace α`. -/
theorem exists_isSamplingSet_bargmannFock_zLattice {α : ℝ} [hα : Fact (0 < α)]
    (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : ZLattice.covolume L < π / α) :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) (L : Set ℂ) A B := by
  refine exists_isSamplingSet_bargmannFock_of_isUniformlyDiscrete
    (isUniformlyDiscrete_zLattice L) ?_
  rw [lowerBeurlingDensity_zLattice L]
  have hα_pos : 0 < α := hα.out
  have hpos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  rw [lt_inv_comm₀ (by positivity) hpos]
  simpa [inv_div] using hcov

/-- Sharp sampling sufficiency for an elliptic period lattice `L.lattice` (`L : PeriodPair`):
if `|(starRingEnd ℂ L.ω₁ * L.ω₂).im| < π / α`, then `L.lattice` is a sampling set for
`BargmannFockSpace α`. -/
theorem exists_isSamplingSet_bargmannFock_periodPair_lattice {α : ℝ} [hα : Fact (0 < α)]
    (L : PeriodPair) (harea : |(starRingEnd ℂ L.ω₁ * L.ω₂).im| < π / α) :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) (L.lattice : Set ℂ) A B :=
  exists_isSamplingSet_bargmannFock_zLattice L.lattice (by rwa [covolume_periodPair_lattice])

/-- Sharp sampling sufficiency for a scaled Gaussian lattice `Submodule.span ℤ {a, I * a}`
(`a ≠ 0`): if `‖a‖ ^ 2 < π / α`, then it is a sampling set for `BargmannFockSpace α`. -/
theorem exists_isSamplingSet_bargmannFock_span_int_I_mul {α : ℝ} [hα : Fact (0 < α)]
    {a : ℂ} (ha : a ≠ 0) (ha_sq : ‖a‖ ^ 2 < π / α) :
    ∃ A B : ℝ,
      RKHS.IsSamplingSet (BargmannFockSpace α)
        (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) A B := by
  refine exists_isSamplingSet_bargmannFock_of_isUniformlyDiscrete
    (isUniformlyDiscreteWith_span_int_I_mul ha).isUniformlyDiscrete ?_
  rw [lowerBeurlingDensity_span_int_I_mul ha, inv_pow]
  have hα_pos : 0 < α := hα.out
  have hpos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  rw [lt_inv_comm₀ (by positivity) hpos]
  simpa [inv_div] using ha_sq

/-- Sharp sampling sufficiency for a rectangular lattice `a ℤ + i b ℤ` (`a > 0`, `b > 0`):
if `a * b < π / α`, then `Submodule.span ℤ {(a : ℂ), (b : ℂ) * I}` is a sampling set for
`BargmannFockSpace α`. -/
theorem exists_isSamplingSet_bargmannFock_rectLattice {α a b : ℝ} [Fact (0 < α)]
    (ha : 0 < a) (hb : 0 < b) (hab : a * b < π / α) :
    ∃ A B : ℝ,
      RKHS.IsSamplingSet (BargmannFockSpace α)
        (Submodule.span ℤ ({(a : ℂ), (b : ℂ) * Complex.I} : Set ℂ) : Set ℂ) A B := by
  have him : (starRingEnd ℂ (a : ℂ) * ((b : ℂ) * Complex.I)).im = a * b := by
    simp [Complex.conj_ofReal]
  refine exists_isSamplingSet_bargmannFock_span_int_pair ?_ ?_
  · rw [him]; exact (mul_pos ha hb).ne'
  · rwa [him, abs_of_pos (mul_pos ha hb)]

end LatticeCorollaries

end Complex
