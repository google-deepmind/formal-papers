module

public import PaperLib.Analysis.Gabor.GeneralFrame.Basic
public import PaperLib.Analysis.Gabor.ShiftInvariant.Basic

import PaperLib.Analysis.Fourier.WienerMatrixAlgebra.MatrixAlgebra
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Gabor Analysis: Fibered Parseval Identity, $\ell^2$ Sampling, and $V^\infty$ Uniqueness Sets

Shifted fundamental-domain fibered Parseval duality at unit modulation step $\Gamma = \mathbb{Z}$,
the $\ell^2(\mathbb{Z})$ sampling inequality on $-\Lambda + x_0$, Baskakov--Sjöstrand Wiener Gram
matrix inversion, and $V^\infty(g)$ uniqueness sets on $-\Lambda + x_0$ for general Gabor frames
$\mathcal{G}(g, \Lambda \times \mathbb{Z})$ with $g \in W_0$, together with applications to the
shifted tent window.

## Main declarations

- Fibered Parseval & $\ell^2$ sampling (`Gabor`): `hasSum_norm_inner_timeFreqShiftLp_int`,
  `generalGabor_l2_sampling_of_frame`.
- Wiener Gram matrix inversion & $V^\infty(g)$ uniqueness (`Gabor`):
  `eq_zero_of_isGeneralGaborFrame_int_shiftSeries_eq_zero`,
  `isUniquenessSetInfty_neg_add_of_isGeneralGaborFrame_int`.
- Tent-window applications (`Gabor`): `isUniquenessSetInfty_shiftedTentWindow_quarter_neg_add`,
  `isUniquenessSetInfty_shiftedTentWindow_quarter`.

## References

* Alexander Ulanovskii, Ilya Zlotnikov, *Periodic Non-uniqueness Sets for Shift-invariant Spaces
  and Parity-Based Obstructions to the Frame Property for Gabor Systems*, arXiv:2606.31450
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Partition, exponential, and Cauchy–Schwarz helpers -/

private lemma iUnion_Ico_add_int (a : ℝ) :
    (⋃ n : ℤ, Set.Ico (a + (n : ℝ)) (a + (n : ℝ) + 1)) = Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊x - a⌋, ?_, ?_⟩⟩
  · linarith [Int.floor_le (x - a)]
  · linarith [Int.lt_floor_add_one (x - a)]

private lemma pairwiseDisjoint_Ico_add_int (a : ℝ) :
    Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Set.Ico (a + (n : ℝ)) (a + (n : ℝ) + 1)) := by
  intro j k _; rw [Function.onFun, Set.disjoint_left]; intro x ⟨_, _⟩ ⟨_, _⟩
  have h1 : j < k + 1 := by exact_mod_cast (show (j : ℝ) < (k : ℝ) + 1 by linarith)
  have h2 : k < j + 1 := by exact_mod_cast (show (k : ℝ) < (j : ℝ) + 1 by linarith)
  omega

private lemma lintegral_eq_tsum_Ico_add_int (a : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume =
      ∑' n : ℤ, ∫⁻ x in Set.Ico (a + (n : ℝ)) (a + (n : ℝ) + 1), f x ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_add_int a,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_add_int a)]

private lemma preimage_Ico_add_int_shift (a : ℝ) (n : ℤ) :
    (fun ξ : ℝ ↦ ξ + (n : ℝ)) ⁻¹' Set.Ico (a + (n : ℝ)) (a + (n : ℝ) + 1) =
      Set.Ico a (a + 1) := by
  ext ξ; simp only [mem_preimage, mem_Ico]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma setLIntegral_Ico_add_int_shift (a : ℝ) (f : ℝ → ℝ≥0∞) (n : ℤ) :
    ∫⁻ x in Set.Ico (a + (n : ℝ)) (a + (n : ℝ) + 1), f x ∂volume =
      ∫⁻ ξ in Set.Ico a (a + 1), f (ξ + n) ∂volume := by
  rw [← preimage_Ico_add_int_shift a n,
    ← (measurePreserving_add_right volume (n : ℝ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (n : ℝ)) f]

private lemma setIntegral_Ico_add_int_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℝ → E) (n : ℤ) :
    ∫ x in Set.Ico (a + (n : ℝ)) (a + (n : ℝ) + 1), f x ∂volume =
      ∫ ξ in Set.Ico a (a + 1), f (ξ + n) ∂volume := by
  rw [← (measurePreserving_add_right volume (n : ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (n : ℝ)), preimage_Ico_add_int_shift a n]

private lemma qmp_add_restrict_Ico (a c : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ ↦ x + c) (volume.restrict (Set.Ico a (a + 1))) volume :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.comp
    ⟨aemeasurable_id, by
      rw [Measure.map_id']; exact Measure.restrict_le_self.absolutelyContinuous⟩

private lemma tendsto_sum_Icc_of_hasSum_gf {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (nhds a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦
    have : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma norm_exp_neg_two_pi_I_mul (a b : ℝ) :
    ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ)) =
    ((-2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma exp_two_pi_I_int_mul (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma norm_sq_tsum_le_weighted_gf {ι : Type*} (a c : ι → ℂ)
    (hsa : Summable (fun i ↦ ‖a i‖)) (hsc : Summable (fun i ↦ ‖a i‖ * ‖c i‖ ^ 2)) :
    Summable (fun i ↦ a i * c i) ∧
      ‖∑' i, a i * c i‖ ^ 2 ≤ (∑' i, ‖a i‖) * (∑' i, ‖a i‖ * ‖c i‖ ^ 2) := by
  have hsum_norm : Summable (fun i ↦ ‖a i‖ * ‖c i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i ↦ by nlinarith [sq_nonneg (1 - ‖c i‖), norm_nonneg (a i)])
      ((hsa.add hsc).mul_left (1 / 2))
  have hsum_ac : Summable (fun i ↦ ‖a i * c i‖) := by simpa only [norm_mul] using hsum_norm
  refine ⟨hsum_ac.of_norm, (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hsum_ac) 2).trans
    (le_of_tendsto (hsum_norm.hasSum.pow 2) (.of_forall fun s ↦ ?_))⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt ‖a i‖)
    (fun i ↦ Real.sqrt ‖a i‖ * ‖c i‖)
  have h1 : ∑ i ∈ s, Real.sqrt ‖a i‖ * (Real.sqrt ‖a i‖ * ‖c i‖) = ∑ i ∈ s, ‖a i‖ * ‖c i‖ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have h2 : ∑ i ∈ s, Real.sqrt ‖a i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (norm_nonneg _)
  have h3 : ∑ i ∈ s, (Real.sqrt ‖a i‖ * ‖c i‖) ^ 2 = ∑ i ∈ s, ‖a i‖ * ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  rw [h1, h2, h3] at hcs
  exact hcs.trans (mul_le_mul (hsa.sum_le_tsum s fun _ _ ↦ norm_nonneg _)
    (hsc.sum_le_tsum s fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (tsum_nonneg fun _ ↦ norm_nonneg _))

private lemma summable_sq_of_nonneg_summable {W : ℤ → ℝ} (hW0 : ∀ k, 0 ≤ W k)
    (hWsum : Summable W) : Summable (fun k : ℤ ↦ W k ^ 2) :=
  Summable.of_nonneg_of_le (fun k ↦ sq_nonneg (W k))
    (fun k ↦ by
      rw [sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hWsum.le_tsum k fun j _ ↦ hW0 j) (hW0 k))
    (hWsum.mul_left _)

private def intCastEquiv : ℤ ≃ ↥(Set.range ((↑) : ℤ → ℝ)) where
  toFun m := ⟨m, m, rfl⟩
  invFun y := Classical.choose y.property
  left_inv m := Int.cast_injective
    (Classical.choose_spec (⟨m, rfl⟩ : (m : ℝ) ∈ Set.range ((↑) : ℤ → ℝ)))
  right_inv y := Subtype.ext (Classical.choose_spec y.property)

/-! ### 1. Shifted fundamental-domain fibered Parseval identity -/

private lemma fiber_l2_decomp_Ico (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ᵐ ξ ∂(volume.restrict (Set.Ico a (a + 1))),
      Summable (fun n : ℤ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)) ∧
    Integrable (fun ξ : ℝ ↦ ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)
      (volume.restrict (Set.Ico a (a + 1))) := by
  have hf_norm_sq : ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂volume = ‖f‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
    simpa only [inner_self_eq_norm_sq] using h.symm
  have hf_lint : ∫⁻ x : ℝ, ‖(f : ℝ → ℂ) x‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_norm_sq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmeas_n : ∀ n : ℤ, AEStronglyMeasurable (fun ξ : ℝ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)
      (volume.restrict (Set.Ico a (a + 1))) := fun n ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (qmp_add_restrict_Ico a (n : ℝ))).norm.pow 2
  have hmeas_en : ∀ n : ℤ, AEMeasurable (fun ξ : ℝ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2)
      (volume.restrict (Set.Ico a (a + 1))) := fun n ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (qmp_add_restrict_Ico a (n : ℝ))).eNorm.pow_const 2
  have hf_lintegral : ∫⁻ ξ in Set.Ico a (a + 1),
      ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [lintegral_tsum (f := fun (n : ℤ) (ξ : ℝ) ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2) hmeas_en,
      ← hf_lint, lintegral_eq_tsum_Ico_add_int a]
    exact tsum_congr fun n ↦
      (setLIntegral_Ico_add_int_shift a (fun x ↦ ‖(f : ℝ → ℂ) x‖ₑ ^ 2) n).symm
  have hfib_summable : ∀ᵐ ξ ∂(volume.restrict (Set.Ico a (a + 1))),
      Summable (fun n : ℤ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_en)
      (hf_lintegral.trans_lt ENNReal.ofReal_lt_top).ne] with ξ hξ
    simp_rw [show ∀ n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2 =
        ENNReal.ofReal (‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) from fun n ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]] at hξ
    exact (ENNReal.summable_toReal hξ.ne).congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hlint_eq : ∫⁻ ξ in Set.Ico a (a + 1),
      ‖∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2‖ₑ ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_lintegral]; refine lintegral_congr_ae (hfib_summable.mono fun ξ hξ ↦ ?_)
    dsimp only; rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hξ]
    exact tsum_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨hfib_summable, ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hmeas_n n)
    (hfib_summable.mono fun _ hξ ↦ tendsto_sum_Icc_of_hasSum_gf hξ.hasSum),
    hlint_eq.trans_lt ENNReal.ofReal_lt_top⟩⟩

/-- **Shifted fundamental-domain fibered Parseval identity**: for any `g ∈ W(L∞, ℓ¹)`, any
`x₀ lam : ℝ`, and any `f ∈ L²(ℝ, ℂ)`, the squared Gabor coefficients over `m ∈ ℤ` sum to the
`L²([x₀ - 1 / 2, x₀ + 1 / 2))` norm of the periodized inner sum. -/
theorem hasSum_norm_inner_timeFreqShiftLp_int {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (x₀ lam : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun m : ℤ ↦ ‖⟪timeFreqShiftLp lam (m : ℝ) (hg.memLp_two.toLp g), f⟫_ℂ‖ ^ 2)
      (∫ ξ in Set.Ico (x₀ - 1 / 2) (x₀ + 1 / 2),
        ‖∑' n : ℤ, star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n)‖ ^ 2 ∂volume) := by
  let a : ℝ := x₀ - 1 / 2
  have ha_eq : a + 1 = x₀ + 1 / 2 := by dsimp [a]; ring
  have hab : a < x₀ + 1 / 2 := by linarith
  obtain ⟨C₁, hC₁0, hC₁⟩ := hg.summable_shift_scaled zero_lt_one
  have hC₁_all : ∀ t : ℝ,
      Summable (fun n : ℤ ↦ ‖g (t + n)‖) ∧ (∑' n : ℤ, ‖g (t + n)‖) ≤ C₁ := fun t ↦ by
    simpa only [one_mul] using hC₁ t
  have hg_bdd : ∀ t : ℝ, ‖g t‖ ≤ C₁ := fun t ↦ by
    simpa only [Int.cast_zero, add_zero] using
      ((hC₁_all t).1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans (hC₁_all t).2
  obtain ⟨hfib_summable, hfib_int⟩ := fiber_l2_decomp_Ico a f
  let P : ℝ → ℂ := fun ξ ↦ ∑' n : ℤ, star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n)
  have hP_ae : ∀ᵐ ξ ∂(volume.restrict (Set.Ico a (a + 1))),
      Summable (fun n : ℤ ↦ star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n)) ∧
      ‖P ξ‖ ^ 2 ≤ C₁ ^ 2 * ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2 := by
    filter_upwards [hfib_summable] with ξ hξ
    have hsum_star : Summable (fun n : ℤ ↦ ‖star (g (ξ + n - lam))‖) := by
      simpa only [norm_star, add_sub_right_comm] using (hC₁_all (ξ - lam)).1
    have hsum_w : Summable (fun n : ℤ ↦ ‖star (g (ξ + n - lam))‖ * ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_right (by rw [norm_star]; exact hg_bdd _) (sq_nonneg _))
        (hξ.mul_left C₁)
    obtain ⟨hs, hcs⟩ := norm_sq_tsum_le_weighted_gf
      (fun n : ℤ ↦ star (g (ξ + n - lam))) (fun n : ℤ ↦ (f : ℝ → ℂ) (ξ + n)) hsum_star hsum_w
    refine ⟨hs, hcs.trans ?_⟩
    have h1 : (∑' n : ℤ, ‖star (g (ξ + n - lam))‖) ≤ C₁ := by
      simpa only [norm_star, add_sub_right_comm] using (hC₁_all (ξ - lam)).2
    have h2 : (∑' n : ℤ, ‖star (g (ξ + n - lam))‖ * ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) ≤
        C₁ * ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2 := by
      rw [← tsum_mul_left]; exact hsum_w.tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_right (by rw [norm_star]; exact hg_bdd _) (sq_nonneg _))
        (hξ.mul_left C₁)
    calc (∑' n : ℤ, ‖star (g (ξ + n - lam))‖) *
          (∑' n : ℤ, ‖star (g (ξ + n - lam))‖ * ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)
        ≤ C₁ * (C₁ * ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) :=
          mul_le_mul h1 h2 (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) hC₁0
      _ = C₁ ^ 2 * ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2 := by ring
  have hterm_meas : ∀ n : ℤ, AEStronglyMeasurable
      (fun ξ : ℝ ↦ star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n))
      (volume.restrict (Set.Ico a (a + 1))) := fun n ↦
    (continuous_star.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (by
        simpa only [show (fun ξ : ℝ ↦ ξ + (n : ℝ) - lam) =
          (fun ξ : ℝ ↦ ξ + ((n : ℝ) - lam)) from funext fun _ ↦ by ring] using
          qmp_add_restrict_Ico a ((n : ℝ) - lam)))).mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_add_restrict_Ico a (n : ℝ)))
  have hP_meas : AEStronglyMeasurable P (volume.restrict (Set.Ico a (a + 1))) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hterm_meas n)
      (hP_ae.mono fun _ hξ ↦ tendsto_sum_Icc_of_hasSum_gf hξ.1.hasSum)
  have hP_memLp : MemLp P 2 (volume.restrict (Set.Ico a (a + 1))) :=
    (memLp_two_iff_integrable_sq_norm hP_meas).mpr
      ((hfib_int.const_mul (C₁ ^ 2)).mono' (hP_meas.norm.pow 2) (hP_ae.mono fun _ hξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hξ.2))
  have hcoeff : ∀ m : ℤ, AddCircle.fourierCoeffOn hab P m =
      ⟪timeFreqShiftLp lam (m : ℝ) (hg.memLp_two.toLp g), f⟫_ℂ := fun m ↦ by
    rw [AddCircle.fourierCoeffOn_eq_integral, show x₀ + 1 / 2 - a = 1 by dsimp [a]; ring,
      one_div_one, one_smul, intervalIntegral.integral_of_le hab.le,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc, ← ha_eq, L2.inner_def]
    have hint_gf : Integrable (fun x : ℝ ↦ star (g (x - lam)) * (f : ℝ → ℂ) x) volume :=
      ((hg.memLp_two.comp_measurePreserving (measurePreserving_sub_right volume lam)).norm.mono'
        (continuous_star.comp_aestronglyMeasurable
          (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume lam).quasiMeasurePreserving))
        (.of_forall fun _ ↦ by simp)).integrable_mul (Lp.memLp f)
    simp_rw [show ∀ ξ : ℝ, AddCircle.fourier (T := (1 : ℝ)) (-m) (ξ : AddCircle (1 : ℝ)) • P ξ =
        ∑' n : ℤ, Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n)) from fun ξ ↦ by
      simp only [AddCircle.fourier_coe_apply, smul_eq_mul, P, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_; congr 1
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((ξ + (n : ℝ) : ℝ) : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ξ : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I * ((-(m * n) : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, exp_two_pi_I_int_mul, mul_one]; congr 1; push_cast; ring]
    have htot : ∑' n : ℤ, ∫⁻ ξ in Set.Ico a (a + 1),
        ‖Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n))‖ₑ ∂volume ≠ ⊤ := by
      rw [show ∑' n : ℤ, ∫⁻ ξ in Set.Ico a (a + 1),
            ‖Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
              (star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n))‖ₑ ∂volume =
            ∫⁻ x : ℝ, ‖star (g (x - lam)) * (f : ℝ → ℂ) x‖ₑ ∂volume by
        rw [lintegral_eq_tsum_Ico_add_int a]; refine tsum_congr fun n ↦ ?_
        rw [setLIntegral_Ico_add_int_shift a]
        exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
          rw [← ofReal_norm, norm_mul, ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul,
            one_mul, ofReal_norm]]
      exact hint_gf.2.ne
    rw [integral_tsum (f := fun (n : ℤ) (ξ : ℝ) ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n)))
      (fun n ↦ ((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          ((ξ + n : ℝ) : ℂ)))).aestronglyMeasurable).mul (hterm_meas n)) htot]
    simp_rw [show ∀ n : ℤ, ∫ ξ in Set.Ico a (a + 1),
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (g (ξ + n - lam)) * (f : ℝ → ℂ) (ξ + n)) ∂volume =
        ∫ x in Set.Ico (a + (n : ℝ)) (a + (n : ℝ) + 1),
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
            (star (g (x - lam)) * (f : ℝ → ℂ) x) ∂volume from fun n ↦
      (setIntegral_Ico_add_int_shift a (fun x ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
          (star (g (x - lam)) * (f : ℝ → ℂ) x)) n).symm]
    have hint_all : Integrable (fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
          (star (g (x - lam)) * (f : ℝ → ℂ) x)) volume :=
      hint_gf.norm.mono' ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))).aestronglyMeasurable.mul
        hint_gf.aestronglyMeasurable) (.of_forall fun _ ↦ by
          rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_neg_two_pi_I_mul, one_mul])
    have hsum_int := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico)
      (pairwiseDisjoint_Ico_add_int a) hint_all.integrableOn
    rw [iUnion_Ico_add_int a, Measure.restrict_univ] at hsum_int
    rw [hsum_int.tsum_eq]; refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp lam (m : ℝ) hg.memLp_two] with x hx
    rw [RCLike.inner_apply, hx, timeFreqShiftFun_apply, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_intCast,
      ← Complex.star_def, star_intCast]
    rw [show Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * (m : ℂ) * (x : ℂ)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))) by congr 1; ring]; ring
  have hP' := AddCircle.hasSum_sq_fourierCoeffOn hab
    (by rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc, ← ha_eq]; exact hP_memLp :
      MemLp P 2 (volume.restrict (Set.Ioc a (x₀ + 1 / 2))))
  simp only [show x₀ + 1 / 2 - a = 1 by dsimp [a]; ring, inv_one, one_smul, hcoeff] at hP'
  rwa [intervalIntegral.integral_of_le hab.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP'

/-! ### 2. `ℓ²` sampling inequality on `-Λ + x₀` -/

private def samplingBasisVec (x₀ δ : ℝ) (k : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico (x₀ - δ - k) (x₀ + δ - k)) measurableSet_Ico
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

private def samplingTestVec (x₀ δ : ℝ) (S : Finset ℤ) (d : ℤ →₀ ℂ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  ((Real.sqrt (2 * δ))⁻¹ : ℂ) • ∑ k ∈ S, star (d k) • samplingBasisVec x₀ δ k

private lemma coeFn_finset_sum_lp {ι : Type*} (S : Finset ι)
    (f : ι → Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(∑ k ∈ S, f k) : ℝ → ℂ) =ᵐ[volume] fun t ↦ ∑ k ∈ S, (⇑(f k) : ℝ → ℂ) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht
      simp only [Finset.sum_empty] at *; exact ht
  | @insert a s has ih =>
      filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with t hadd hih
      rw [Finset.sum_insert has, hadd, Pi.add_apply, hih, Finset.sum_insert has]

private lemma norm_sq_samplingTestVec {x₀ δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ < 1 / 4)
    (S : Finset ℤ) (d : ℤ →₀ ℂ) :
    ‖samplingTestVec x₀ δ S d‖ ^ 2 = ∑ k ∈ S, ‖d k‖ ^ 2 := by
  have hχ_norm : ∀ k : ℤ, ‖samplingBasisVec x₀ δ k‖ ^ 2 = 2 * δ := fun k ↦ by
    rw [samplingBasisVec, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      Measure.real, Real.volume_Ico, show (x₀ + δ - (k : ℝ)) - (x₀ - δ - (k : ℝ)) = 2 * δ by
        ring, ENNReal.toReal_ofReal (by positivity)]
    norm_num; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  have hχ_orth : ∀ k₁ k₂ : ℤ, k₁ ≠ k₂ →
      ⟪samplingBasisVec x₀ δ k₁, samplingBasisVec x₀ δ k₂⟫_ℂ = 0 := fun k₁ k₂ h12 ↦ by
    rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_Ico (a := x₀ - δ - k₁) (b := x₀ + δ - k₁))
        (hμs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_Ico (a := x₀ - δ - k₂) (b := x₀ + δ - k₂))
        (hμs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (c := (1 : ℂ))] with t ht1 ht2
    rw [RCLike.inner_apply]; dsimp [samplingBasisVec] at *; rw [ht1, ht2]
    by_cases hmem1 : t ∈ Set.Ico (x₀ - δ - (k₁ : ℝ)) (x₀ + δ - (k₁ : ℝ))
    · have hnot2 : t ∉ Set.Ico (x₀ - δ - (k₂ : ℝ)) (x₀ + δ - (k₂ : ℝ)) := fun hmem2 ↦ by
        have hk_lt : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 := by
          rw [abs_lt]; constructor <;> linarith [hmem1.1, hmem1.2, hmem2.1, hmem2.2]
        exact h12 (by
          have h1 : (k₁ : ℤ) - k₂ < 1 := by exact_mod_cast (abs_lt.mp hk_lt).2
          have h2 : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast (abs_lt.mp hk_lt).1
          omega)
      rw [Set.indicator_of_notMem hnot2, zero_mul]
    · rw [Set.indicator_of_notMem hmem1, map_zero, mul_zero]
  let v : Lp ℂ 2 (volume : Measure ℝ) := ∑ k ∈ S, star (d k) • samplingBasisVec x₀ δ k
  have hv_sq : ‖v‖ ^ 2 = (2 * δ) * ∑ k ∈ S, ‖d k‖ ^ 2 := by
    have hvv : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    have hsum_inn : ⟪v, v⟫_ℂ = ∑ k ∈ S, ((‖d k‖ ^ 2 * (2 * δ) : ℝ) : ℂ) := by
      dsimp [v]; rw [sum_inner]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [inner_sum, Finset.sum_eq_single k (fun l _ hlk ↦ by
        rw [inner_smul_left, inner_smul_right, hχ_orth k l hlk.symm, mul_zero, mul_zero])
        (fun h ↦ absurd hk h),
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hsq_c : (RCLike.ofReal ‖samplingBasisVec x₀ δ k‖ : ℂ) ^ 2 = ((2 * δ : ℝ) : ℂ) := by
        change ((‖samplingBasisVec x₀ δ k‖ : ℂ) ^ 2) = ((2 * δ : ℝ) : ℂ)
        rw [← Complex.ofReal_pow, hχ_norm k]
      rw [hsq_c]
      change (starRingEnd ℂ) ((starRingEnd ℂ) (d k)) * ((starRingEnd ℂ) (d k) * ((2 * δ : ℝ) : ℂ)) =
        ((‖d k‖ ^ 2 * (2 * δ) : ℝ) : ℂ)
      rw [starRingEnd_self_apply, ← mul_assoc, mul_comm (d k), ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]; push_cast; ring
    have hv_eq := congrArg Complex.re hvv
    rw [Complex.ofReal_re, hsum_inn, Complex.re_sum] at hv_eq
    simp only [Complex.ofReal_re] at hv_eq
    rw [hv_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ‖((Real.sqrt (2 * δ))⁻¹ : ℂ) • v‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity), hv_sq]
  field_simp [hδ0.ne']

private lemma ae_shift_samplingTestVec (x₀ δ : ℝ) (S : Finset ℤ) (d : ℤ →₀ ℂ) :
    ∀ᵐ ξ ∂(volume.restrict (Set.Ico (x₀ - 1 / 2) (x₀ + 1 / 2))), ∀ n : ℤ,
      (⇑(samplingTestVec x₀ δ S d) : ℝ → ℂ) (ξ + n) = ((Real.sqrt (2 * δ))⁻¹ : ℂ) *
        ∑ k ∈ S, star (d k) * (Set.Ico (x₀ - δ - k) (x₀ + δ - k)).indicator
          (fun _ ↦ (1 : ℂ)) (ξ + n) := by
  let v : Lp ℂ 2 (volume : Measure ℝ) := ∑ k ∈ S, star (d k) • samplingBasisVec x₀ δ k
  have hψ_ae : (⇑(samplingTestVec x₀ δ S d) : ℝ → ℂ) =ᵐ[volume] fun t ↦
      ((Real.sqrt (2 * δ))⁻¹ : ℂ) * ∑ k ∈ S, star (d k) *
        (Set.Ico (x₀ - δ - k) (x₀ + δ - k)).indicator (fun _ ↦ (1 : ℂ)) t := by
    let f_chi : ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦ star (d k) • samplingBasisVec x₀ δ k
    have hchi_ae : ∀ k ∈ S, (⇑(f_chi k) : ℝ → ℂ) =ᵐ[volume] fun t ↦
        star (d k) * (Set.Ico (x₀ - δ - k) (x₀ + δ - k)).indicator (fun _ ↦ (1 : ℂ)) t :=
      fun k _ ↦ by
        filter_upwards [Lp.coeFn_smul (star (d k)) (samplingBasisVec x₀ δ k),
          indicatorConstLp_coeFn (p := 2)
            (hs := measurableSet_Ico (a := x₀ - δ - k) (b := x₀ + δ - k))
            (hμs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
            (c := (1 : ℂ))] with t ht1 ht2
        simp only [f_chi, Pi.smul_apply, smul_eq_mul] at ht1 ⊢; rw [ht1]; exact congrArg _ ht2
    filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * δ))⁻¹ : ℂ) v, coeFn_finset_sum_lp S f_chi,
      (ae_ball_iff S.countable_toSet).mpr hchi_ae] with t hsmul hv_t h_each
    simp only [samplingTestVec, Pi.smul_apply, smul_eq_mul] at hsmul ⊢
    rw [hsmul, hv_t]; exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ h_each k hk)
  rw [ae_all_iff]; intro n
  rw [show x₀ + 1 / 2 = (x₀ - 1 / 2) + 1 by ring]
  exact ((qmp_add_restrict_Ico (x₀ - 1 / 2) (n : ℝ)).ae_eq_comp hψ_ae).mono fun ξ hξ ↦ hξ

private lemma parseval_samplingTestVec {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {x₀ δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ < 1 / 4) (d : ℤ →₀ ℂ) (lam : ℝ) :
    ∑' m : ℤ, ‖⟪timeFreqShiftLp lam (m : ℝ) (hg.memLp_two.toLp g),
        samplingTestVec x₀ δ d.support d⟫_ℂ‖ ^ 2 =
      (2 * δ)⁻¹ * ∫ ξ in Set.Ico (x₀ - δ) (x₀ + δ),
        ‖∑ k ∈ d.support, g (ξ - k - lam) * d k‖ ^ 2 ∂volume := by
  let S := d.support; let ψ := samplingTestVec x₀ δ S d
  rw [(hasSum_norm_inner_timeFreqShiftLp_int hg x₀ lam ψ).tsum_eq]
  have hsub_Ico : Set.Ico (x₀ - δ) (x₀ + δ) ⊆ Set.Ico (x₀ - 1 / 2) (x₀ + 1 / 2) :=
    Set.Ico_subset_Ico (by linarith) (by linarith)
  have hae_eq : ∀ᵐ ξ ∂(volume.restrict (Set.Ico (x₀ - 1 / 2) (x₀ + 1 / 2))),
      ‖∑' n : ℤ, star (g (ξ + n - lam)) * (⇑ψ : ℝ → ℂ) (ξ + n)‖ ^ 2 =
        (Set.Ico (x₀ - δ) (x₀ + δ)).indicator
          (fun ξ ↦ (2 * δ)⁻¹ * ‖∑ k ∈ S, g (ξ - k - lam) * d k‖ ^ 2) ξ := by
    filter_upwards [ae_shift_samplingTestVec x₀ δ S d, ae_restrict_mem measurableSet_Ico] with
      ξ hξ_n hξ_mem
    have hind_n : ∀ (k n : ℤ),
        (Set.Ico (x₀ - δ - k) (x₀ + δ - k)).indicator (fun _ ↦ (1 : ℂ)) (ξ + n) =
          if n = -k ∧ ξ ∈ Set.Ico (x₀ - δ) (x₀ + δ) then 1 else 0 := fun k n ↦ by
      by_cases hn : n = -k
      · subst hn; by_cases hξd : ξ ∈ Set.Ico (x₀ - δ) (x₀ + δ)
        · have hmem : ξ + ((-k : ℤ) : ℝ) ∈ Set.Ico (x₀ - δ - k) (x₀ + δ - k) := by
            push_cast; exact ⟨by linarith [hξd.1], by linarith [hξd.2]⟩
          rw [Set.indicator_of_mem hmem, ite_eq_left ⟨rfl, hξd⟩]
        · have hnot : ξ + ((-k : ℤ) : ℝ) ∉ Set.Ico (x₀ - δ - k) (x₀ + δ - k) := fun h ↦ by
            push_cast at h; exact hξd ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hnot, ite_eq_right (fun ⟨_, h⟩ ↦ hξd h)]
      · have hnot : ξ + (n : ℝ) ∉ Set.Ico (x₀ - δ - k) (x₀ + δ - k) := fun ⟨h1, h2⟩ ↦ by
          have hnk : (n : ℝ) + k ≠ 0 := by exact_mod_cast (by omega : n + k ≠ 0)
          rcases lt_or_gt_of_ne hnk with hlt | hgt
          · have hle_r : ((n + k : ℤ) : ℝ) ≤ -1 := by
              exact_mod_cast (by
                have : (n + k : ℤ) < 0 := by exact_mod_cast hlt
                omega : n + k ≤ -1)
            push_cast at hle_r; linarith [hξ_mem.2]
          · have hge_r : (1 : ℝ) ≤ ((n + k : ℤ) : ℝ) := by
              exact_mod_cast (by
                have : (0 : ℤ) < n + k := by exact_mod_cast hgt
                omega : 1 ≤ n + k)
            push_cast at hge_r; linarith [hξ_mem.1]
        rw [Set.indicator_of_notMem hnot, ite_eq_right (fun ⟨h, _⟩ ↦ hn h)]
    by_cases hξd : ξ ∈ Set.Ico (x₀ - δ) (x₀ + δ)
    · rw [Set.indicator_of_mem hξd]
      have htsum_fin : (∑' n : ℤ, star (g (ξ + n - lam)) * (⇑ψ : ℝ → ℂ) (ξ + n)) =
          ((Real.sqrt (2 * δ))⁻¹ : ℂ) * star (∑ k ∈ S, g (ξ - k - lam) * d k) := by
        have hterm_eq : ∀ n : ℤ, star (g (ξ + n - lam)) * (⇑ψ : ℝ → ℂ) (ξ + n) =
            if -n ∈ S then ((Real.sqrt (2 * δ))⁻¹ : ℂ) *
              (star (g (ξ - (-n : ℤ) - lam)) * star (d (-n))) else 0 := fun n ↦ by
          rw [hξ_n n]; simp_rw [hind_n, hξd, and_true]
          by_cases hnS : -n ∈ S
          · rw [ite_eq_left hnS, Finset.sum_eq_single (-n)
              (fun k _ hkn ↦ by rw [ite_eq_right (fun h ↦ hkn (by omega)), mul_zero])
              (fun h ↦ absurd hnS h), ite_eq_left (neg_neg n).symm, mul_one]
            simp only [Int.cast_neg, sub_neg_eq_add]; ring
          · rw [ite_eq_right hnS, Finset.sum_eq_zero fun k hk ↦ by
              rw [ite_eq_right (fun h ↦ hnS (by rw [h, neg_neg]; exact hk)), mul_zero],
              mul_zero, mul_zero]
        simp_rw [hterm_eq]
        rw [tsum_eq_sum (s := S.image Neg.neg) fun n hn ↦ by
          rw [ite_eq_right (fun h ↦ hn (Finset.mem_image.mpr ⟨-n, h, neg_neg n⟩))]]
        have hsum_img : ∑ n ∈ S.image Neg.neg,
            (if -n ∈ S then ((Real.sqrt (2 * δ))⁻¹ : ℂ) *
              (star (g (ξ - (-n : ℤ) - lam)) * star (d (-n))) else 0) =
            ∑ n ∈ S.image Neg.neg, ((Real.sqrt (2 * δ))⁻¹ : ℂ) *
              (star (g (ξ - (-n : ℤ) - lam)) * star (d (-n))) :=
          Finset.sum_congr rfl fun n hn ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
            have hk' : -(-k) ∈ S := by rwa [neg_neg]
            exact ite_eq_left hk'
        rw [hsum_img, Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
        simp_rw [neg_neg]
        rw [← Finset.mul_sum, star_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, mul_comm]
      rw [htsum_fin, norm_mul, mul_pow, norm_star, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]
    · rw [Set.indicator_of_notMem hξd]
      have hzero : ∀ n : ℤ, star (g (ξ + n - lam)) * (⇑ψ : ℝ → ℂ) (ξ + n) = 0 := fun n ↦ by
        rw [hξ_n n]
        have hsum0 : ∑ k ∈ S, star (d k) *
            (Set.Ico (x₀ - δ - k) (x₀ + δ - k)).indicator (fun _ ↦ (1 : ℂ)) (ξ + n) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [hind_n, ite_eq_right (fun h ↦ hξd h.2), mul_zero]
        rw [hsum0, mul_zero, mul_zero]
      simp_rw [hzero]
      simp
  rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, Set.inter_eq_left.mpr hsub_Ico,
    integral_const_mul]

/-- **`ℓ²(ℤ)` sampling inequality on `-Λ + x₀`**: if `g ∈ W₀` generates a Gabor frame
`G(g, Λ × ℤ)` with lower frame bound `A`, then for every `x₀ : ℝ` and every finitely supported
sequence `d : ℤ →₀ ℂ`, the sampling sum `∑' lam ∈ Λ, |∑ k, g (-lam + x₀ - k) d_k|²` converges and
controls `A * ∑ k, |d_k|²`. -/
theorem generalGabor_l2_sampling_of_frame {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) {Λ : Set ℝ} {A B : ℝ}
    (hframe : InnerProductSpace.IsHilbertFrame ℂ
      (generalGaborSystemLp (hg.memLp_two.toLp g) Λ (Set.range ((↑) : ℤ → ℝ))) A B)
    (x₀ : ℝ) (d : ℤ →₀ ℂ) :
    Summable (fun lam : ↥Λ ↦ ‖∑ k ∈ d.support, g (-lam.val + x₀ - k) * d k‖ ^ 2) ∧
      A * (∑ k ∈ d.support, ‖d k‖ ^ 2) ≤
        ∑' lam : ↥Λ, ‖∑ k ∈ d.support, g (-lam.val + x₀ - k) * d k‖ ^ 2 := by
  classical
  have hg_ne : g ≠ 0 := by
    rintro rfl
    exact (isGeneralGaborFrameLp_iff.mpr ⟨A, B, hframe⟩).ne_zero (MemLp.toLp_zero _)
  have hΛ : IsUniformlyLocallyFinite Λ :=
    isUniformlyLocallyFinite_of_isBesselFamily hcont hg_ne hg.memLp_two Λ hframe.isBesselFamily
  obtain ⟨N, ι, hι⟩ := hΛ.exists_embedding_int_prod_fin
  have : Countable ↥Λ := ι.countable
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let S : Finset ℤ := d.support; let q₀ : ℤ := ⌊x₀⌋
  let W : ℤ → ℝ := fun r ↦ w (r - 2) + w (r - 1) + w r + w (r + 1) + w (r + 2)
  have hW0 : ∀ r : ℤ, 0 ≤ W r := fun r ↦ by
    dsimp [W]; linarith [hw0 (r - 2), hw0 (r - 1), hw0 r, hw0 (r + 1), hw0 (r + 2)]
  have hWsum : Summable W := by
    have hs := fun c : ℤ ↦ (Equiv.addRight c).summable_iff.mpr hwsum
    have hs' := fun c : ℤ ↦ (Equiv.subRight c).summable_iff.mpr hwsum
    exact (((((hs' 2).add (hs' 1)).add hwsum).add (hs 1)).add (hs 2))
  let u_int : ℤ → ℝ := fun m ↦ (∑ k ∈ S, ‖d k‖ ^ 2) * ∑ k ∈ S, W (q₀ - k - m) ^ 2
  have hu_int_sum : Summable u_int := Summable.mul_left _ (summable_sum fun k _ ↦
    (Equiv.subLeft (q₀ - k)).summable_iff.mpr (summable_sq_of_nonneg_summable hW0 hWsum))
  let u : ↥Λ → ℝ := fun lam ↦ u_int (ι lam).1
  have hu_sum : Summable u := by
    have hprod : Summable (fun p : ℤ × Fin N ↦ u_int p.1) := by
      rw [summable_prod_of_nonneg (fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact ⟨fun _ ↦ Summable.of_finite, by
        simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] using hu_int_sum.mul_left (N : ℝ)⟩
    exact hprod.comp_injective ι.injective
  let F : ↥Λ → ℝ → ℝ := fun lam ξ ↦ ‖∑ k ∈ S, g (ξ - k - lam.val) * d k‖ ^ 2
  let U : Set ℝ := Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2)
  have hF_bound : ∀ (lam : ↥Λ) (ξ : ℝ), ξ ∈ U → ‖F lam ξ‖ ≤ u lam := fun lam ξ hξ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let m : ℤ := (ι lam).1
    have hm1 : (m : ℝ) ≤ lam.val := by dsimp [m]; rw [hι lam]; exact Int.floor_le lam.val
    have hm2 : lam.val < (m : ℝ) + 1 := by
      dsimp [m]; rw [hι lam]; exact Int.lt_floor_add_one lam.val
    have hW_pt : ∀ k : ℤ, ‖g (ξ - (k : ℝ) - lam.val)‖ ≤ W (q₀ - k - m) := fun k ↦ by
      let n : ℤ := ⌊ξ - (k : ℝ) - lam.val⌋
      have hgn : ‖g (ξ - (k : ℝ) - lam.val)‖ ≤ w n := by
        simpa only [show (ξ - (k : ℝ) - lam.val - (n : ℝ)) + (n : ℝ) =
            ξ - (k : ℝ) - lam.val by ring]
          using hbound n (ξ - (k : ℝ) - lam.val - n)
            ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      have hlo : q₀ - k - m - 3 < n := by
        exact_mod_cast (show ((q₀ - k - m - 3 : ℤ) : ℝ) < (n : ℝ) by
          push_cast; linarith [Int.floor_le x₀, hξ.1, hm2,
            Int.lt_floor_add_one (ξ - (k : ℝ) - lam.val)])
      have hhi : n < q₀ - k - m + 2 := by
        exact_mod_cast (show (n : ℝ) < ((q₀ - k - m + 2 : ℤ) : ℝ) by
          push_cast; linarith [Int.lt_floor_add_one x₀, hξ.2, hm1,
            Int.floor_le (ξ - (k : ℝ) - lam.val)])
      rcases (show n = q₀ - k - m - 2 ∨ n = q₀ - k - m - 1 ∨ n = q₀ - k - m ∨
          n = q₀ - k - m + 1 ∨ n = q₀ - k - m + 2 by omega) with h | h | h | h | h <;>
        rw [h] at hgn <;> exact hgn.trans (by
          dsimp [W]
          linarith [hw0 (q₀ - k - m - 2), hw0 (q₀ - k - m - 1), hw0 (q₀ - k - m),
            hw0 (q₀ - k - m + 1), hw0 (q₀ - k - m + 2)])
    calc F lam ξ ≤ (∑ k ∈ S, ‖g (ξ - (k : ℝ) - lam.val)‖ * ‖d k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le)) 2
      _ ≤ (∑ k ∈ S, W (q₀ - k - m) * ‖d k‖) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hW_pt k) (norm_nonneg _)) 2
      _ ≤ (∑ k ∈ S, W (q₀ - k - m) ^ 2) * (∑ k ∈ S, ‖d k‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq S (fun k ↦ W (q₀ - k - m)) (fun k ↦ ‖d k‖)
      _ = u lam := by dsimp [u, u_int, m]; ring
  have hx₀U : x₀ ∈ U := ⟨by linarith, by linarith⟩
  have hF_x₀ : ∀ lam : ↥Λ, F lam x₀ = ‖∑ k ∈ S, g (-lam.val + x₀ - k) * d k‖ ^ 2 := fun lam ↦ by
    change ‖∑ k ∈ S, g (x₀ - k - lam.val) * d k‖ ^ 2 = _
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
  have hsum_x₀ : Summable (fun lam : ↥Λ ↦ ‖∑ k ∈ S, g (-lam.val + x₀ - k) * d k‖ ^ 2) :=
    (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun lam ↦ by
      have hb := hF_bound lam x₀ hx₀U
      rw [Real.norm_of_nonneg (sq_nonneg _)] at hb; exact hb) hu_sum).congr hF_x₀
  refine ⟨hsum_x₀, ?_⟩
  let Φ : ℝ → ℝ := fun ξ ↦ ∑' lam : ↥Λ, F lam ξ
  have hF_cont : ∀ lam : ↥Λ, ContinuousOn (F lam) U := fun lam ↦
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      ∑ k ∈ S, g (ξ - (k : ℝ) - lam.val) * d k).norm.pow 2).continuousOn
  have hΦ_contOn : ContinuousOn Φ U := continuousOn_tsum hF_cont hu_sum hF_bound
  have hΦ_cont : ContinuousAt Φ x₀ := hΦ_contOn.continuousAt (isOpen_Ioo.mem_nhds hx₀U)
  have hΦ_eq : Φ x₀ = ∑' lam : ↥Λ, ‖∑ k ∈ S, g (-lam.val + x₀ - k) * d k‖ ^ 2 :=
    tsum_congr hF_x₀
  rw [← hΦ_eq]
  have havg_ge : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      A * (∑ k ∈ S, ‖d k‖ ^ 2) ≤
        (2 * δ)⁻¹ * ∫ ξ in Set.Ico (x₀ - δ) (x₀ + δ), Φ ξ ∂volume := fun δ hδ0 hδ14 ↦ by
    let ψ := samplingTestVec x₀ δ S d
    have hframe_ψ := (InnerProductSpace.isHilbertFrame_iff.mp hframe).2.2 ψ
    rw [norm_sq_samplingTestVec hδ0 hδ14 S d] at hframe_ψ
    let σ : ↥Λ × ℤ ≃ ↥Λ × ↥(Set.range ((↑) : ℤ → ℝ)) :=
      Equiv.prodCongr (Equiv.refl ↥Λ) intCastEquiv
    have hsum_σ : Summable (fun p : ↥Λ × ℤ ↦
        ‖⟪timeFreqShiftLp p.1.val (p.2 : ℝ) (hg.memLp_two.toLp g), ψ⟫_ℂ‖ ^ 2) :=
      (σ.summable_iff.mpr hframe_ψ.1).congr fun ⟨lam, m⟩ ↦ by
        simp [σ, intCastEquiv, generalGaborSystemLp_apply]
    have htsum_swap : (∑' p : ↥Λ × ↥(Set.range ((↑) : ℤ → ℝ)),
        ‖⟪generalGaborSystemLp (hg.memLp_two.toLp g) Λ
          (Set.range ((↑) : ℤ → ℝ)) p, ψ⟫_ℂ‖ ^ 2) =
        (2 * δ)⁻¹ * ∑' lam : ↥Λ, ∫ ξ in Set.Ico (x₀ - δ) (x₀ + δ), F lam ξ ∂volume := by
      rw [← σ.tsum_eq]
      have heq : (∑' p : ↥Λ × ℤ, ‖⟪generalGaborSystemLp (hg.memLp_two.toLp g) Λ
            (Set.range ((↑) : ℤ → ℝ)) (σ p), ψ⟫_ℂ‖ ^ 2) =
          ∑' p : ↥Λ × ℤ, ‖⟪timeFreqShiftLp p.1.val (p.2 : ℝ) (hg.memLp_two.toLp g), ψ⟫_ℂ‖ ^ 2 :=
        tsum_congr fun ⟨lam, m⟩ ↦ by simp [σ, intCastEquiv, generalGaborSystemLp_apply]
      rw [heq, hsum_σ.tsum_prod]
      have hlam_eq : ∀ lam : ↥Λ,
          (∑' m : ℤ, ‖⟪timeFreqShiftLp lam.val (m : ℝ) (hg.memLp_two.toLp g), ψ⟫_ℂ‖ ^ 2) =
            (2 * δ)⁻¹ * ∫ ξ in Set.Ico (x₀ - δ) (x₀ + δ), F lam ξ ∂volume :=
        fun lam ↦ parseval_samplingTestVec hg hδ0 hδ14 d lam.val
      rw [tsum_congr hlam_eq, ← tsum_mul_left]
    have htot_δ : ∑' lam : ↥Λ, ∫⁻ ξ in Set.Ico (x₀ - δ) (x₀ + δ), ‖F lam ξ‖ₑ ∂volume ≠ ⊤ := by
      have hsub_U : Set.Ico (x₀ - δ) (x₀ + δ) ⊆ U := fun ξ hξ ↦
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hle_u : ∀ lam : ↥Λ, ∫⁻ ξ in Set.Ico (x₀ - δ) (x₀ + δ), ‖F lam ξ‖ₑ ∂volume ≤
          ENNReal.ofReal (2 * δ) * ENNReal.ofReal (u lam) := fun lam ↦ by
        calc ∫⁻ ξ in Set.Ico (x₀ - δ) (x₀ + δ), ‖F lam ξ‖ₑ ∂volume
            ≤ ∫⁻ _ in Set.Ico (x₀ - δ) (x₀ + δ), ENNReal.ofReal (u lam) ∂volume :=
              setLIntegral_mono' measurableSet_Ico fun ξ hξ ↦ by
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hF_bound lam ξ (hsub_U hξ))
          _ = ENNReal.ofReal (2 * δ) * ENNReal.ofReal (u lam) := by
              rw [setLIntegral_const, Real.volume_Ico, show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring,
                mul_comm]
      have hsum_en : (∑' lam : ↥Λ, ENNReal.ofReal (2 * δ) * ENNReal.ofReal (u lam)) < ⊤ := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun lam ↦ by
          dsimp [u, u_int]; positivity) hu_sum]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact ne_of_lt ((tsum_le_tsum hle_u).trans_lt hsum_en)
    have hF_meas : ∀ lam : ↥Λ,
        AEStronglyMeasurable (F lam) (volume.restrict (Set.Ico (x₀ - δ) (x₀ + δ))) := fun lam ↦
      (by fun_prop : Continuous fun ξ : ℝ ↦
        ‖∑ k ∈ S, g (ξ - (k : ℝ) - lam.val) * d k‖ ^ 2).aestronglyMeasurable
    rw [← integral_tsum hF_meas htot_δ] at htsum_swap
    exact hframe_ψ.2.1.trans_eq htsum_swap
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousAt_iff.mp hΦ_cont (ε / 2) (half_pos hε)
  let δ : ℝ := min (r / 2) (1 / 8)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ14 : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hΦ_int : IntegrableOn Φ (Set.Ico (x₀ - δ) (x₀ + δ)) volume :=
    ((hΦ_contOn.mono (Set.Icc_subset_Ioo (by linarith) (by linarith))).integrableOn_Icc).mono_set
      Set.Ico_subset_Icc_self
  have hΦ_pt : ∀ ξ ∈ Set.Ico (x₀ - δ) (x₀ + δ), Φ ξ ≤ Φ x₀ + ε / 2 := fun ξ hξ ↦ by
    have hlt := hr_ball (x := ξ) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ.1, hξ.2])
    rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).2]
  have hint_le : (2 * δ)⁻¹ * ∫ ξ in Set.Ico (x₀ - δ) (x₀ + δ), Φ ξ ∂volume ≤ Φ x₀ + ε / 2 := by
    have hmono := setIntegral_mono_on hΦ_int
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ico hΦ_pt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
      show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring, ENNReal.toReal_ofReal (by positivity)] at hmono
    calc (2 * δ)⁻¹ * ∫ ξ in Set.Ico (x₀ - δ) (x₀ + δ), Φ ξ ∂volume
        ≤ (2 * δ)⁻¹ * ((2 * δ) * (Φ x₀ + ε / 2)) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Φ x₀ + ε / 2 := by field_simp [hδ0.ne']
  linarith [havg_ge δ hδ0 hδ14]

/-! ### 3. Wiener Gram matrix inversion and uniqueness sets for `V^∞(g)` -/

private def gaborGramMatrix (g : ℝ → ℂ) (Λ : Set ℝ) (x₀ : ℝ) : ℤ → ℤ → ℂ :=
  fun j k ↦ ∑' lam : ↥Λ, star (g (-lam.val + x₀ - j)) * g (-lam.val + x₀ - k)

private lemma wiener_gram_pointwise_bound {g : ℝ → ℂ} {w : ℤ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k)
    {Λ : Set ℝ} {N : ℕ} {ι : ↥Λ ↪ ℤ × Fin N} (hι : ∀ lam : ↥Λ, (ι lam).1 = ⌊lam.val⌋)
    (x₀ : ℝ) (lam : ↥Λ) (j : ℤ) :
    ‖g (-lam.val + x₀ - j)‖ ≤ w (⌊x₀⌋ - (ι lam).1 - j - 1) + w (⌊x₀⌋ - (ι lam).1 - j) := by
  let m : ℤ := (ι lam).1
  have hm1 : (m : ℝ) ≤ lam.val := by dsimp [m]; rw [hι lam]; exact Int.floor_le lam.val
  have hm2 : lam.val < (m : ℝ) + 1 := by dsimp [m]; rw [hι lam]; exact Int.lt_floor_add_one lam.val
  let n : ℤ := ⌊-lam.val + x₀ - j⌋
  have hgn : ‖g (-lam.val + x₀ - j)‖ ≤ w n := by
    simpa only [show (-lam.val + x₀ - (j : ℝ) - (n : ℝ)) + (n : ℝ) =
        -lam.val + x₀ - (j : ℝ) by ring]
      using hbound n (-lam.val + x₀ - j - n)
        ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hlo : ⌊x₀⌋ - m - j - 2 < n := by
    exact_mod_cast (show ((⌊x₀⌋ - m - j - 2 : ℤ) : ℝ) < (n : ℝ) by
      push_cast; linarith [Int.floor_le x₀, hm2, Int.lt_floor_add_one (-lam.val + x₀ - j)])
  have hhi : n < ⌊x₀⌋ - m - j + 1 := by
    exact_mod_cast (show (n : ℝ) < ((⌊x₀⌋ - m - j + 1 : ℤ) : ℝ) by
      push_cast; linarith [Int.lt_floor_add_one x₀, hm1, Int.floor_le (-lam.val + x₀ - j)])
  rcases (show n = ⌊x₀⌋ - m - j - 1 ∨ n = ⌊x₀⌋ - m - j by omega) with h | h <;> rw [h] at hgn
  · exact hgn.trans (le_add_of_nonneg_right (hw0 _))
  · exact hgn.trans (le_add_of_nonneg_left (hw0 _))

private lemma summable_comp_injective_of_nonneg {α β : Type*} {g : β → ℝ}
    (hg0 : ∀ b, 0 ≤ g b) (hg : Summable g) {e : α → β} (he : Function.Injective e) :
    Summable (fun a ↦ g (e a)) := by
  classical
  refine summable_of_sum_le (c := ∑' b, g b) (fun a ↦ hg0 (e a)) fun s ↦ ?_
  rw [← Finset.sum_image (f := g) fun _ _ _ _ h ↦ he h]
  exact hg.sum_le_tsum (s.image e) fun b _ ↦ hg0 b

private lemma tsum_le_tsum_of_injective_nonneg {α β : Type*} {g : β → ℝ}
    (hg0 : ∀ b, 0 ≤ g b) (hg : Summable g) {e : α → β} (he : Function.Injective e) :
    (∑' a, g (e a)) ≤ ∑' b, g b := by
  classical
  refine (summable_comp_injective_of_nonneg hg0 hg he).tsum_le_of_sum_le fun s ↦ ?_
  rw [← Finset.sum_image (f := g) fun _ _ _ _ h ↦ he h]
  exact hg.sum_le_tsum (s.image e) fun b _ ↦ hg0 b

private lemma summable_prod_shift_W {W : ℤ → ℝ} (hW0 : ∀ r : ℤ, 0 ≤ W r) (hWsum : Summable W)
    (N : ℕ) (q₀ j : ℤ) :
    Summable (fun q : (ℤ × Fin N) × ℤ ↦ W (q₀ - q.1.1 - j) * W (q₀ - q.1.1 - q.2)) := by
  let e1 : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (q₀ - p.1 - j, q₀ - p.1 - p.2), fun q ↦ (q₀ - j - q.1, q.1 + j - q.2),
      fun _ ↦ by ext <;> dsimp <;> ring, fun _ ↦ by ext <;> dsimp <;> ring⟩
  have hW_prod : Summable (fun p : ℤ × ℤ ↦ W p.1 * W p.2) :=
    Summable.mul_of_nonneg hWsum hWsum hW0 hW0
  have hs1 : Summable (fun p : ℤ × ℤ ↦ W (q₀ - p.1 - j) * W (q₀ - p.1 - p.2)) :=
    e1.summable_iff.mpr hW_prod
  let e2 : (ℤ × Fin N) × ℤ ≃ Fin N × (ℤ × ℤ) :=
    ⟨fun q ↦ (q.1.2, (q.1.1, q.2)), fun p ↦ ((p.2.1, p.1), p.2.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hs2 : Summable (fun p : Fin N × (ℤ × ℤ) ↦ W (q₀ - p.2.1 - j) * W (q₀ - p.2.1 - p.2.2)) := by
    rw [summable_prod_of_nonneg (fun _ ↦ mul_nonneg (hW0 _) (hW0 _))]
    exact ⟨fun _ ↦ hs1, Summable.of_finite⟩
  exact e2.summable_iff.mpr hs2

private lemma isWienerMatrix_gaborGramMatrix {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {Λ : Set ℝ} {N : ℕ} (ι : ↥Λ ↪ ℤ × Fin N) (hι : ∀ lam : ↥Λ, (ι lam).1 = ⌊lam.val⌋)
    (x₀ : ℝ) :
    WienerMatrix.IsWienerMatrix (gaborGramMatrix g Λ x₀) ∧
      ∀ j k : ℤ,
        Summable (fun lam : ↥Λ ↦ star (g (-lam.val + x₀ - j)) * g (-lam.val + x₀ - k)) := by
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let W : ℤ → ℝ := fun r ↦ w (r - 1) + w r
  have hW0 : ∀ r : ℤ, 0 ≤ W r := fun r ↦ add_nonneg (hw0 _) (hw0 _)
  have hWsum : Summable W := ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hwsum).add hwsum
  have hW_pt : ∀ (lam : ↥Λ) (j : ℤ), ‖g (-lam.val + x₀ - j)‖ ≤ W (⌊x₀⌋ - (ι lam).1 - j) :=
    fun lam j ↦ wiener_gram_pointwise_bound hw0 hbound hι x₀ lam j
  have hW_int_prod : ∀ j k : ℤ,
      Summable (fun p : ℤ × Fin N ↦ W (⌊x₀⌋ - p.1 - j) * W (⌊x₀⌋ - p.1 - k)) := fun j k ↦
    summable_comp_injective_of_nonneg
      (g := fun q : (ℤ × Fin N) × ℤ ↦ W (⌊x₀⌋ - q.1.1 - j) * W (⌊x₀⌋ - q.1.1 - q.2))
      (fun _ ↦ mul_nonneg (hW0 _) (hW0 _)) (summable_prod_shift_W hW0 hWsum N ⌊x₀⌋ j)
      (e := fun p : ℤ × Fin N ↦ (p, k)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hW_Λ_prod : ∀ j k : ℤ,
      Summable (fun lam : ↥Λ ↦ W (⌊x₀⌋ - (ι lam).1 - j) * W (⌊x₀⌋ - (ι lam).1 - k)) :=
    fun j k ↦ summable_comp_injective_of_nonneg
      (g := fun p : ℤ × Fin N ↦ W (⌊x₀⌋ - p.1 - j) * W (⌊x₀⌋ - p.1 - k))
      (fun _ ↦ mul_nonneg (hW0 _) (hW0 _)) (hW_int_prod j k) ι.injective
  have hM_sum : ∀ j k : ℤ,
      Summable (fun lam : ↥Λ ↦ star (g (-lam.val + x₀ - j)) * g (-lam.val + x₀ - k)) := fun j k ↦
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun lam ↦ by
      rw [norm_mul, norm_star]
      exact mul_le_mul (hW_pt lam j) (hW_pt lam k) (norm_nonneg _) (hW0 _)) (hW_Λ_prod j k)
  let d_M : ℤ → ℝ := fun t ↦ (N : ℝ) * ∑' r : ℤ, W r * W (r + t)
  have hd_M_sum : Summable d_M := by
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      ⟨fun p ↦ (p.1, p.1 + p.2), fun q ↦ (q.1, q.2 - q.1),
        fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩
    have hW_prod : Summable (fun q : ℤ × ℤ ↦ W q.1 * W q.2) :=
      Summable.mul_of_nonneg hWsum hWsum hW0 hW0
    have hprod_W : Summable (fun p : ℤ × ℤ ↦ W p.1 * W (p.1 + p.2)) :=
      e.summable_iff.mpr hW_prod
    have hcomm : Summable (fun q : ℤ × ℤ ↦ W q.2 * W (q.2 + q.1)) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hprod_W
    exact (((summable_prod_of_nonneg (fun _ ↦ mul_nonneg (hW0 _) (hW0 _))).mp hcomm).2).mul_left
      (N : ℝ)
  refine ⟨WienerMatrix.isWienerMatrix_iff.mpr ⟨d_M, fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (tsum_nonneg fun _ ↦ mul_nonneg (hW0 _) (hW0 _)), hd_M_sum, fun j k ↦ ?_⟩, hM_sum⟩
  have hnorm_sum := (hM_sum j k).norm
  have : Countable ↥Λ := ι.countable
  calc ‖gaborGramMatrix g Λ x₀ j k‖
      ≤ ∑' lam : ↥Λ, ‖star (g (-lam.val + x₀ - j)) * g (-lam.val + x₀ - k)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' lam : ↥Λ, W (⌊x₀⌋ - (ι lam).1 - j) * W (⌊x₀⌋ - (ι lam).1 - k) :=
        hnorm_sum.tsum_le_tsum (fun lam ↦ by
          rw [norm_mul, norm_star]
          exact mul_le_mul (hW_pt lam j) (hW_pt lam k) (norm_nonneg _) (hW0 _)) (hW_Λ_prod j k)
    _ ≤ ∑' p : ℤ × Fin N, W (⌊x₀⌋ - p.1 - j) * W (⌊x₀⌋ - p.1 - k) :=
        tsum_le_tsum_of_injective_nonneg
          (g := fun p : ℤ × Fin N ↦ W (⌊x₀⌋ - p.1 - j) * W (⌊x₀⌋ - p.1 - k))
          (fun _ ↦ mul_nonneg (hW0 _) (hW0 _)) (hW_int_prod j k) ι.injective
    _ = d_M (j - k) := by
        rw [(hW_int_prod j k).tsum_prod]
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [tsum_mul_left]; congr 1
        rw [← (Equiv.subLeft (⌊x₀⌋ - j)).tsum_eq (fun r : ℤ ↦ W r * W (r + (j - k)))]
        exact tsum_congr fun m ↦ by
          change W (⌊x₀⌋ - m - j) * W (⌊x₀⌋ - m - k) =
            W (⌊x₀⌋ - j - m) * W (⌊x₀⌋ - j - m + (j - k))
          congr 2 <;> ring

private lemma finset_coercive_gaborGramMatrix {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) {Λ : Set ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ
      (generalGaborSystemLp (hg.memLp_two.toLp g) Λ (Set.range ((↑) : ℤ → ℝ))) A B)
    (x₀ : ℝ) (hM : WienerMatrix.IsWienerMatrix (gaborGramMatrix g Λ x₀))
    (hM_sum :
      ∀ j k : ℤ, Summable (fun lam : ↥Λ ↦ star (g (-lam.val + x₀ - j)) * g (-lam.val + x₀ - k)))
    (S : Finset ℤ) (v : ℤ → ℂ) :
    A * (∑ k ∈ S, ‖v k‖ ^ 2) ≤
      (⟪∑ k ∈ S, v k • lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ),
        hM.toL2CLM (∑ k ∈ S, v k • lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ))⟫_ℂ).re := by
  classical
  let d : ℤ →₀ ℂ := Finsupp.onFinset S (fun k ↦ if k ∈ S then v k else 0)
    fun k hk ↦ by by_contra hmem; simp [hmem] at hk
  have hd_sub : d.support ⊆ S := Finsupp.support_onFinset_subset
  have hd_eq : ∀ k ∈ S, d k = v k := fun k hk ↦ by simp [d, hk]
  have hd_zero : ∀ k ∈ S, k ∉ d.support → v k = 0 := fun k hk hnot ↦ by
    have h0 := Finsupp.notMem_support_iff.mp hnot; rwa [hd_eq k hk] at h0
  let ud : WienerMatrix.Ell2 := ∑ k ∈ S, v k • lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ)
  have hud_apply : ∀ j : ℤ, ud j = if j ∈ S then v j else 0 := fun j ↦ by
    dsimp [ud]; rw [FunLike.coe_sum, Finset.sum_apply]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [lp.single_apply, hkj.symm])
        (fun h ↦ absurd hj h)]; simp [hj, lp.single_apply]
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [lp.single_apply, show j ≠ k from fun h ↦ hj (h ▸ hk)]
  have hud_M : ∀ j : ℤ, (hM.toL2CLM ud) j = ∑ k ∈ S, gaborGramMatrix g Λ x₀ j k * v k := fun j ↦ by
    rw [hM.toL2CLM_apply, tsum_eq_sum (s := S) fun k hk ↦ by
      rw [hud_apply k, ite_eq_right hk, mul_zero]]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hud_apply k, ite_eq_left hk]
  have hsum_inn : ⟪ud, hM.toL2CLM ud⟫_ℂ =
      ∑ j ∈ S, ∑ k ∈ S, star (v j) * gaborGramMatrix g Λ x₀ j k * v k := by
    rw [← (lp.hasSum_inner ud (hM.toL2CLM ud)).tsum_eq,
      tsum_eq_sum (s := S) fun j hj ↦ by
        rw [RCLike.inner_apply, hud_apply j, ite_eq_right hj, map_zero, mul_zero]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [RCLike.inner_apply, hud_apply j, ite_eq_left hj, hud_M j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.star_def]
    ring
  have hsum_term : ∀ j ∈ S, ∀ k ∈ S,
      Summable (fun lam : ↥Λ ↦ (star (v j) * star (g (-lam.val + x₀ - j))) *
        (g (-lam.val + x₀ - k) * v k)) := fun j _ k _ ↦ by
    simpa only [mul_assoc, mul_left_comm] using
      ((hM_sum j k).mul_left (star (v j))).mul_right (v k)
  have hswap : (∑ j ∈ S, ∑ k ∈ S, star (v j) * gaborGramMatrix g Λ x₀ j k * v k) =
      ∑' lam : ↥Λ, (∑ j ∈ S, star (v j) * star (g (-lam.val + x₀ - j))) *
        (∑ k ∈ S, g (-lam.val + x₀ - k) * v k) := by
    have hstep : ∀ j ∈ S, (∑ k ∈ S, star (v j) * gaborGramMatrix g Λ x₀ j k * v k) =
        ∑' lam : ↥Λ, ∑ k ∈ S,
          (star (v j) * star (g (-lam.val + x₀ - j))) * (g (-lam.val + x₀ - k) * v k) :=
      fun j hj ↦ by
        rw [Summable.tsum_finsetSum fun k hk ↦ hsum_term j hj k hk]
        exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp [gaborGramMatrix]; rw [← tsum_mul_left, ← tsum_mul_right]
          exact tsum_congr fun lam ↦ by ring
    rw [Finset.sum_congr rfl hstep, ← Summable.tsum_finsetSum fun j hj ↦
      summable_sum fun k hk ↦ hsum_term j hj k hk]
    refine tsum_congr fun lam ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hinner_eq : ⟪ud, hM.toL2CLM ud⟫_ℂ =
      ∑' lam : ↥Λ, ((‖∑ k ∈ d.support, g (-lam.val + x₀ - k) * d k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsum_inn, hswap]; refine tsum_congr fun lam ↦ ?_
    have hS_eq : ∑ k ∈ S, g (-lam.val + x₀ - k) * v k =
        ∑ k ∈ d.support, g (-lam.val + x₀ - k) * d k :=
      (Finset.sum_subset hd_sub fun k hk hnot ↦ by simp [hd_zero k hk hnot]).symm.trans
        (Finset.sum_congr rfl fun k hk ↦ by rw [hd_eq k (hd_sub hk)])
    rw [hS_eq, show ∑ j ∈ S, star (v j) * star (g (-lam.val + x₀ - j)) =
        star (∑ k ∈ d.support, g (-lam.val + x₀ - k) * d k) by
      rw [← hS_eq, star_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, mul_comm]]
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hre : (⟪ud, hM.toL2CLM ud⟫_ℂ).re =
      ∑' lam : ↥Λ, ‖∑ k ∈ d.support, g (-lam.val + x₀ - k) * d k‖ ^ 2 := by
    rw [hinner_eq, ← Complex.ofReal_tsum]; exact Complex.ofReal_re _
  have hnorm_d : ∑ k ∈ d.support, ‖d k‖ ^ 2 = ∑ k ∈ S, ‖v k‖ ^ 2 :=
    (Finset.sum_congr rfl fun k hk ↦ by rw [hd_eq k (hd_sub hk)]).trans
      (Finset.sum_subset hd_sub fun k hk hnot ↦ by simp [hd_zero k hk hnot])
  rw [hre, ← hnorm_d]; exact (generalGabor_l2_sampling_of_frame hcont hg hf x₀ d).2

private lemma coercive_gaborGramMatrix {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) {Λ : Set ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ
      (generalGaborSystemLp (hg.memLp_two.toLp g) Λ (Set.range ((↑) : ℤ → ℝ))) A B)
    (x₀ : ℝ) (hM : WienerMatrix.IsWienerMatrix (gaborGramMatrix g Λ x₀))
    (hM_sum :
      ∀ j k : ℤ, Summable (fun lam : ↥Λ ↦ star (g (-lam.val + x₀ - j)) * g (-lam.val + x₀ - k)))
    (u : WienerMatrix.Ell2) :
    A * ‖u‖ ^ 2 ≤ (⟪u, hM.toL2CLM u⟫_ℂ).re := by
  let uN : ℕ → WienerMatrix.Ell2 := fun R ↦
    ∑ k ∈ Finset.Icc (-(R : ℤ)) R, u k • lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ)
  have huN_tend : Tendsto uN atTop (nhds u) :=
    tendsto_sum_Icc_of_hasSum_gf ((lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top u).congr_fun
      fun k ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one])
  have huN_le : ∀ R : ℕ, A * ‖uN R‖ ^ 2 ≤ (⟪uN R, hM.toL2CLM (uN R)⟫_ℂ).re := fun R ↦ by
    have hnorm : ‖uN R‖ ^ 2 = ∑ k ∈ Finset.Icc (-(R : ℤ)) R, ‖u k‖ ^ 2 := by
      have hsum_nn := lp.hasSum_norm (by norm_num : (0 : ℝ) < ((2 : ℕ) : ENNReal).toReal) (uN R)
      have h2 : ((2 : ℕ) : ENNReal).toReal = 2 := by norm_num
      simp only [h2, Real.rpow_two] at hsum_nn; rw [← hsum_nn.tsum_eq]
      have huN_apply : ∀ j : ℤ, (uN R) j = if j ∈ Finset.Icc (-(R : ℤ)) R then u j else 0 :=
        fun j ↦ by
          dsimp [uN]; rw [FunLike.coe_sum, Finset.sum_apply]
          by_cases hj : j ∈ Finset.Icc (-(R : ℤ)) R
          · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [lp.single_apply, hkj.symm])
              (fun h ↦ absurd hj h)]; simp [hj, lp.single_apply]
          · simp only [hj, ↓reduceIte]
            exact Finset.sum_eq_zero fun k hk ↦ by
              simp [lp.single_apply, show j ≠ k from fun h ↦ hj (h ▸ hk)]
      rw [tsum_eq_sum (s := Finset.Icc (-(R : ℤ)) R) fun j hj ↦ by
        rw [huN_apply j, ite_eq_right hj, norm_zero, sq, mul_zero]]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [huN_apply j, ite_eq_left hj]
    rw [hnorm]; exact finset_coercive_gaborGramMatrix hcont hg hf x₀ hM hM_sum _ u
  exact le_of_tendsto_of_tendsto
    (((continuous_const.mul (continuous_norm.pow 2)).continuousAt.tendsto).comp huN_tend)
    (((Complex.continuous_re.comp (continuous_id.inner
      hM.toL2CLM.continuous)).continuousAt.tendsto).comp huN_tend) (.of_forall huN_le)

private lemma mul_ellInfty_gaborGramMatrix_eq_zero {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {Λ : Set ℝ} {N : ℕ} (ι : ↥Λ ↪ ℤ × Fin N) (hι : ∀ lam : ↥Λ, (ι lam).1 = ⌊lam.val⌋) (x₀ : ℝ)
    (hM_sum :
      ∀ j k : ℤ, Summable (fun lam : ↥Λ ↦ star (g (-lam.val + x₀ - j)) * g (-lam.val + x₀ - k)))
    {c : ℤ → ℂ} (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖))
    (hvan : ∀ lam ∈ Λ, shiftSeries g c (-lam + x₀) = 0) {M_c : ℝ} (hM_c0 : 0 ≤ M_c)
    (hM_c : ∀ k : ℤ, ‖c k‖ ≤ M_c) (j : ℤ) :
    (∑' k : ℤ, gaborGramMatrix g Λ x₀ j k * c k) = 0 := by
  have : Countable ↥Λ := ι.countable
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let W : ℤ → ℝ := fun r ↦ w (r - 1) + w r
  have hW0 : ∀ r : ℤ, 0 ≤ W r := fun r ↦ add_nonneg (hw0 _) (hw0 _)
  have hWsum : Summable W := ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hwsum).add hwsum
  let F : ↥Λ × ℤ → ℂ := fun p ↦ (star (g (-p.1.val + x₀ - j)) * g (-p.1.val + x₀ - p.2)) * c p.2
  have hW_dom0 : Summable (fun q : (ℤ × Fin N) × ℤ ↦
      W (⌊x₀⌋ - q.1.1 - j) * W (⌊x₀⌋ - q.1.1 - q.2)) :=
    summable_prod_shift_W hW0 hWsum N ⌊x₀⌋ j
  have hW_dom : Summable (fun p : ↥Λ × ℤ ↦
      W (⌊x₀⌋ - (ι p.1).1 - j) * W (⌊x₀⌋ - (ι p.1).1 - p.2)) :=
    summable_comp_injective_of_nonneg
      (g := fun q : (ℤ × Fin N) × ℤ ↦ W (⌊x₀⌋ - q.1.1 - j) * W (⌊x₀⌋ - q.1.1 - q.2))
      (fun _ ↦ mul_nonneg (hW0 _) (hW0 _)) hW_dom0
      (e := fun p : ↥Λ × ℤ ↦ (ι p.1, p.2))
      fun _ _ h ↦ Prod.ext (ι.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hF_dom : Summable (fun p : ↥Λ × ℤ ↦
      M_c * (W (⌊x₀⌋ - (ι p.1).1 - j) * W (⌊x₀⌋ - (ι p.1).1 - p.2))) :=
    hW_dom.mul_left M_c
  have hF_sum : Summable F := Summable.of_norm <| Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun ⟨lam, k⟩ ↦ by
      dsimp [F]; rw [norm_mul, norm_mul, RCLike.norm_conj, mul_comm _ ‖c k‖]
      have h1 : ‖g (-lam.val + x₀ - j)‖ ≤ W (⌊x₀⌋ - (ι lam).1 - j) :=
        wiener_gram_pointwise_bound hw0 hbound hι x₀ lam j
      have h2 : ‖g (-lam.val + x₀ - k)‖ ≤ W (⌊x₀⌋ - (ι lam).1 - k) :=
        wiener_gram_pointwise_bound hw0 hbound hι x₀ lam k
      exact mul_le_mul (hM_c k) (mul_le_mul h1 h2 (norm_nonneg _) (hW0 _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM_c0) hF_dom
  have hF_comm : Summable (fun p : ℤ × ↥Λ ↦ F ((Equiv.prodComm ℤ ↥Λ) p)) :=
    (Equiv.prodComm ℤ ↥Λ).summable_iff.mpr hF_sum
  calc ∑' k : ℤ, gaborGramMatrix g Λ x₀ j k * c k
      = ∑' k : ℤ, ∑' lam : ↥Λ, F (lam, k) := tsum_congr fun k ↦ by
        dsimp [gaborGramMatrix, F]; exact ((hM_sum j k).tsum_mul_right (c k)).symm
    _ = ∑' p : ℤ × ↥Λ, F ((Equiv.prodComm ℤ ↥Λ) p) :=
        (hF_comm.tsum_prod' fun k ↦ (hM_sum j k).mul_right (c k)).symm
    _ = ∑' p : ↥Λ × ℤ, F p := (Equiv.prodComm ℤ ↥Λ).tsum_eq F
    _ = ∑' lam : ↥Λ, ∑' k : ℤ, F (lam, k) :=
        hF_sum.tsum_prod' fun lam ↦
          ((summable_shiftSeries_of_bdd hg hc (-lam.val + x₀)).mul_left
            (star (g (-lam.val + x₀ - j)))).congr fun k ↦ by dsimp [F]; ring
    _ = ∑' lam : ↥Λ, star (g (-lam.val + x₀ - j)) * shiftSeries g c (-lam.val + x₀) :=
        tsum_congr fun lam ↦ by
          have hc_sum := summable_shiftSeries_of_bdd hg hc (-lam.val + x₀)
          rw [shiftSeries_apply, ← hc_sum.tsum_mul_left]
          exact tsum_congr fun k ↦ by dsimp [F]; ring
    _ = 0 := (tsum_congr fun lam ↦ by rw [hvan lam.val lam.property, mul_zero]).trans tsum_zero

/-- **Shift-invariant uniqueness from Gabor frames**: if `g ∈ W₀` generates a Gabor frame
`G(g, Λ × ℤ)` and a bounded sequence `c ∈ ℓ^∞(ℤ)` satisfies `shiftSeries g c (-lam + x₀) = 0` for
all `lam ∈ Λ`, then `c = 0`. -/
theorem eq_zero_of_isGeneralGaborFrame_int_shiftSeries_eq_zero {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) {Λ : Set ℝ}
    (hframe : IsGeneralGaborFrame g Λ (Set.range ((↑) : ℤ → ℝ))) (x₀ : ℝ) {c : ℤ → ℂ}
    (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖))
    (hvan : ∀ lam ∈ Λ, shiftSeries g c (-lam + x₀) = 0) : ∀ k : ℤ, c k = 0 := by
  classical
  have hg_ne : g ≠ 0 := hframe.ne_zero
  obtain ⟨hg2, hframeLp⟩ := isGeneralGaborFrame_iff.mp hframe
  obtain ⟨A, B, hf⟩ := isGeneralGaborFrameLp_iff.mp hframeLp
  have htoLp : hg2.toLp g = hg.memLp_two.toLp g := MemLp.toLp_congr hg2 hg.memLp_two .rfl
  rw [htoLp] at hf
  have hA : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hf).1
  have hΛ : IsUniformlyLocallyFinite Λ :=
    isUniformlyLocallyFinite_of_isBesselFamily hcont hg_ne hg.memLp_two Λ hf.isBesselFamily
  obtain ⟨N, ι, hι⟩ := hΛ.exists_embedding_int_prod_fin
  obtain ⟨hM, hM_sum⟩ := isWienerMatrix_gaborGramMatrix hg ι hι x₀
  have hu : IsUnit hM.toL2CLM :=
    hM.isUnit_toL2CLM_of_coercive hA (coercive_gaborGramMatrix hcont hg hf x₀ hM hM_sum)
  obtain ⟨M_c, hM_c0, hM_c⟩ : ∃ M_c : ℝ, 0 ≤ M_c ∧ ∀ k : ℤ, ‖c k‖ ≤ M_c := by
    obtain ⟨C, hC⟩ := hc
    exact ⟨max 0 C, le_max_left 0 C, fun k ↦ (hC ⟨k, rfl⟩).trans (le_max_right 0 C)⟩
  exact hM.eq_zero_of_mul_ellInfty_eq_zero hu c ⟨M_c, hM_c⟩
    (mul_ellInfty_gaborGramMatrix_eq_zero hg ι hι x₀ hM_sum hc hvan hM_c0 hM_c)

/-- **Uniqueness sets for `V^∞(g)` from Gabor frames**: if `g ∈ W₀` generates a Gabor frame
`G(g, Λ × ℤ)`, then for every `x₀ : ℝ` the reflected translate `-Λ + x₀` is a uniqueness set
for `V^∞(g)`. -/
theorem isUniquenessSetInfty_neg_add_of_isGeneralGaborFrame_int {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) {Λ : Set ℝ}
    (hframe : IsGeneralGaborFrame g Λ (Set.range ((↑) : ℤ → ℝ))) (x₀ : ℝ) :
    IsUniquenessSetInfty g ((fun lam : ℝ ↦ -lam + x₀) '' Λ) := by
  rw [isUniquenessSetInfty_iff]; intro f hf hvan
  obtain ⟨c, hc_bdd, hf_eq⟩ := memShiftInvariantInfty_iff.mp hf
  have hc_zero : ∀ k : ℤ, c k = 0 :=
    eq_zero_of_isGeneralGaborFrame_int_shiftSeries_eq_zero hcont hg hframe x₀ hc_bdd
      fun lam hlam ↦ by rw [← hf_eq (-lam + x₀)]; exact hvan (-lam + x₀) ⟨lam, hlam, rfl⟩
  funext x; simp [hf_eq x, shiftSeries_apply, hc_zero]

/-! ### 4. Active continuous witnesses -/

/-- Uniqueness set witness: every translate `-(1 / 4)ℤ + x₀` is a uniqueness set for
`V^∞(shiftedTentWindow)`. -/
theorem isUniquenessSetInfty_shiftedTentWindow_quarter_neg_add (x₀ : ℝ) :
    IsUniquenessSetInfty shiftedTentWindow
      ((fun lam : ℝ ↦ -lam + x₀) '' Set.range fun k : ℤ ↦ (1 / 4 : ℝ) * (k : ℝ)) :=
  isUniquenessSetInfty_neg_add_of_isGeneralGaborFrame_int continuous_shiftedTentWindow
    memWienerShiftSpace_shiftedTentWindow isGeneralGaborFrame_shiftedTentWindow_quarter_int x₀

/-- Uniqueness set witness: `(1 / 4)ℤ` is a uniqueness set for `V^∞(shiftedTentWindow)`. -/
theorem isUniquenessSetInfty_shiftedTentWindow_quarter :
    IsUniquenessSetInfty shiftedTentWindow (Set.range fun k : ℤ ↦ (1 / 4 : ℝ) * (k : ℝ)) := by
  have himg : (fun lam : ℝ ↦ -lam + (0 : ℝ)) '' Set.range (fun k : ℤ ↦ (1 / 4 : ℝ) * (k : ℝ)) =
      Set.range fun k : ℤ ↦ (1 / 4 : ℝ) * (k : ℝ) := by
    ext x; constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨-k, by push_cast; ring⟩
    · rintro ⟨k, rfl⟩; exact ⟨(1 / 4 : ℝ) * ((-k : ℤ) : ℝ), ⟨-k, rfl⟩, by push_cast; ring⟩
  simpa only [himg] using isUniquenessSetInfty_shiftedTentWindow_quarter_neg_add 0

end Gabor
