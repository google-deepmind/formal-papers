module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.RealSubalgebra

import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Consequences of Treil's, Suárez's, and Wick's Stable-Rank Theorems on $H^\infty_b(B(0, 1))$

This module derives the unconditional and conditional consequences of Treil's, Suárez's, and
Wick's stable-rank theorems on $H^\infty_b(B(0, 1))$ and $H^\infty_{\mathbb{R}}(B(0, 1))$:
quantitative corona lower bounds for Bézout identities, rescaling equivalences between exact
infimum and pointwise lower-bound formulations of Treil's and Wick's theorems, Bass stable rank $1$
of $H^\infty_b(B(0, 1))$ under Treil's theorem, unconditional Rouché unit separation
$\|z_{B(0, 1)} - u\| \ge 1$ giving $\mathrm{tsr}(H^\infty_b(B(0, 1))) \ge 2$, norm
$\varepsilon$-approximation of pairs under Suárez's theorem, the real-axis identity
characterization of $H^\infty_{\mathbb{R}}(B(0, 1))$, symmetrization equivalence for invertible
pairs, unconditional constant-sign necessity for reducible pairs in
$H^\infty_{\mathbb{R}}(B(0, 1))$, the explicit unimodular non-reducible counterexample
$(z, 4z^2 - 1)$ showing $2 \le \mathrm{bsr}(H^\infty_{\mathbb{R}}(B(0, 1))) \le
\mathrm{tsr}(H^\infty_{\mathbb{R}}(B(0, 1)))$, and Wick's complete reducibility characterization.

## Main declarations

- `Complex.coronaPairInf_ge_of_bezout_eq_one`, `Complex.coronaPairInf_pos_of_isInvertiblePair`,
  `Complex.treilStableRankTheorem_iff_forall_le`,
  `Complex.wickRealStabilizationTheorem_iff_forall_le`,
  `Complex.isReduciblePair_of_coronaPairInf_ge_of_treilStableRankTheorem`,
  `Complex.hasBassStableRankOne_hInftyBanachAlg_of_treilStableRankTheorem`: corona lower bounds,
  rescaling equivalences, and $\mathrm{bsr}(H^\infty_b(B(0, 1))) = 1$ under Treil's theorem.
- `Complex.one_le_norm_hInftyCoord_sub_of_isUnit`, `Complex.hInftyCoord_notMem_closure_isUnit`,
  `Complex.not_dense_isUnit_hInftyBanachAlg_ball`,
  `Complex.not_hasTopStableRankOne_hInftyBanachAlg_ball`,
  `Complex.exists_isInvertiblePair_dist_lt_of_suarezTopStableRankTheorem`: unconditional unit
  separation via Rouché's theorem, $\mathrm{tsr}(H^\infty_b(B(0, 1))) \ge 2$, and
  $\varepsilon$-approximation of pairs under Suárez's theorem.
- `Complex.isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero`,
  `Complex.isInvertiblePair_hInftyRealSubalg_iff`,
  `Ring.IsReduciblePair.exists_hasConstantSignOnApproxRealZeros`,
  `Ring.IsReduciblePair.hasConstantSignOnRealZeros`, `Complex.hInftyRealCoord`,
  `Complex.hInftyRealFourSqSubOne`, `Complex.isInvertiblePair_hInftyRealCoord_fourSqSubOne`,
  `Complex.not_hasConstantSignOnRealZeros_hInftyRealCoord_fourSqSubOne`,
  `Complex.not_isReduciblePair_hInftyRealCoord_fourSqSubOne`,
  `Complex.not_hasBassStableRankOne_hInftyRealSubalg`,
  `Complex.not_hasTopStableRankOne_hInftyRealSubalg`,
  `Complex.isReduciblePair_hInftyRealSubalg_iff_of_wickRealStabilizationTheorem`: real-interval
  identity characterization, symmetrization equivalence, intermediate-value approximate-zero
  constant-sign necessity, the $(z, 4z^2 - 1)$ separation witness, and Wick's complete
  reducibility criterion.
-/

@[expose] public section

open Set Metric Filter BoundedContinuousFunction
open scoped ComplexConjugate Topology

namespace Complex

open Ring

section TreilSuarezWickConsequences

private lemma isReduciblePair_of_real_smul {R : Type*} [CommRing R] [Algebra ℝ R]
    {c : ℝ} (hc : c ≠ 0) {f₁ f₂ : R}
    (hred : IsReduciblePair (algebraMap ℝ R c * f₁) (algebraMap ℝ R c * f₂)) :
    IsReduciblePair f₁ f₂ := by
  rw [isReduciblePair_iff] at hred ⊢
  rcases hred with ⟨h, hu⟩
  refine ⟨h, ?_⟩
  have hc_unit : IsUnit (algebraMap ℝ R c⁻¹) :=
    ⟨{ val := algebraMap ℝ R c⁻¹
       inv := algebraMap ℝ R c
       val_inv := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
       inv_val := by rw [← map_mul, mul_inv_cancel₀ hc, map_one] }, rfl⟩
  have hprod := hc_unit.mul hu
  have hrew : algebraMap ℝ R c⁻¹ * (algebraMap ℝ R c * f₁ + h * (algebraMap ℝ R c * f₂)) =
      f₁ + h * f₂ := by
    calc algebraMap ℝ R c⁻¹ * (algebraMap ℝ R c * f₁ + h * (algebraMap ℝ R c * f₂))
        = (algebraMap ℝ R c⁻¹ * algebraMap ℝ R c) * (f₁ + h * f₂) := by ring
      _ = f₁ + h * f₂ := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rwa [hrew] at hprod

/-- Quantitative corona lower bound for Bézout identities in $H^\infty_b(B(0, 1))$: whenever
$f_1 g_1 + f_2 g_2 = 1$, one has
$\inf_{z \in B(0, 1)} (\|f_1(z)\| + \|f_2(z)\|) \ge (\max(\|g_1\|, \|g_2\|) + 1)^{-1} > 0$. -/
theorem coronaPairInf_ge_of_bezout_eq_one {f₁ f₂ g₁ g₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hbez : f₁ * g₁ + f₂ * g₂ = 1) :
    (max ‖g₁‖ ‖g₂‖ + 1)⁻¹ ≤ coronaPairInf f₁ f₂ ∧ 0 < (max ‖g₁‖ ‖g₂‖ + 1)⁻¹ := by
  have hM_nonneg : 0 ≤ max ‖g₁‖ ‖g₂‖ := (norm_nonneg g₁).trans (le_max_left ‖g₁‖ ‖g₂‖)
  have hM1_pos : 0 < max ‖g₁‖ ‖g₂‖ + 1 := by linarith
  refine ⟨le_coronaPairInf_iff.mpr fun z ↦ ?_, inv_pos.mpr hM1_pos⟩
  have h1 : (1 : ℝ) = ‖(f₁ * g₁ + f₂ * g₂).val z‖ := by rw [hbez]; simp
  have hle1 : ‖g₁.val z‖ ≤ max ‖g₁‖ ‖g₂‖ + 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm g₁.val z).trans
      ((le_max_left ‖g₁‖ ‖g₂‖).trans (by linarith))
  have hle2 : ‖g₂.val z‖ ≤ max ‖g₁‖ ‖g₂‖ + 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm g₂.val z).trans
      ((le_max_right ‖g₁‖ ‖g₂‖).trans (by linarith))
  have htri : (1 : ℝ) ≤ (‖f₁.val z‖ + ‖f₂.val z‖) * (max ‖g₁‖ ‖g₂‖ + 1) := by
    calc (1 : ℝ) = ‖f₁.val z * g₁.val z + f₂.val z * g₂.val z‖ := h1
      _ ≤ ‖f₁.val z * g₁.val z‖ + ‖f₂.val z * g₂.val z‖ := norm_add_le _ _
      _ = ‖f₁.val z‖ * ‖g₁.val z‖ + ‖f₂.val z‖ * ‖g₂.val z‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖f₁.val z‖ * (max ‖g₁‖ ‖g₂‖ + 1) + ‖f₂.val z‖ * (max ‖g₁‖ ‖g₂‖ + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hle1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hle2 (norm_nonneg _))
      _ = (‖f₁.val z‖ + ‖f₂.val z‖) * (max ‖g₁‖ ‖g₂‖ + 1) := by ring
  exact (inv_eq_one_div _).trans_le ((div_le_iff₀ hM1_pos).mpr htri)

/-- Every invertible pair $(f_1, f_2)$ in $H^\infty_b(B(0, 1))$ satisfies
$\mathrm{coronaPairInf}(f_1, f_2) > 0$. -/
theorem coronaPairInf_pos_of_isInvertiblePair {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hinv : IsInvertiblePair f₁ f₂) : 0 < coronaPairInf f₁ f₂ := by
  rw [isInvertiblePair_iff] at hinv
  rcases hinv with ⟨g₁, g₂, hbez⟩
  have h := coronaPairInf_ge_of_bezout_eq_one hbez
  exact h.2.trans_le h.1

private lemma hasBoundedUnitBezoutSolution_of_smul_pos
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {C t δ : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ 1) (ht_inv : t⁻¹ ≤ 2 / δ) (hδ : 0 < δ) {f₁ f₂ : A}
    (hsol : HasBoundedUnitBezoutSolution C (t • f₁) (t • f₂)) :
    HasBoundedUnitBezoutSolution (max C (2 * C / δ)) f₁ f₂ := by
  obtain ⟨g₁, g₂, hg₁, hg₁_inv, hg₂, hbez⟩ := hasBoundedUnitBezoutSolution_iff.mp hsol
  let tUnit : Aˣ :=
    { val := algebraMap ℝ A t
      inv := algebraMap ℝ A t⁻¹
      val_inv := by rw [← map_mul, mul_inv_cancel₀ ht_pos.ne', map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel₀ ht_pos.ne', map_one] }
  have hval : ((tUnit * g₁ : Aˣ) : A) = t • (g₁ : A) := by
    change algebraMap ℝ A t * (g₁ : A) = t • ↑g₁
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hasBoundedUnitBezoutSolution_iff]
  refine ⟨tUnit * g₁, t • g₂, ?_, ?_, ?_, ?_⟩
  · rw [hval, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht_le).trans (hg₁.trans (le_max_left _ _))
  · have hinv_val : (((tUnit * g₁)⁻¹ : Aˣ) : A) = t⁻¹ • ((g₁⁻¹ : Aˣ) : A) := by
      rw [mul_inv_rev]
      change (↑g₁⁻¹ : A) * algebraMap ℝ A t⁻¹ = t⁻¹ • ↑g₁⁻¹
      rw [mul_comm, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hinv_val, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht_pos).le]
    calc t⁻¹ * ‖((g₁⁻¹ : Aˣ) : A)‖
        ≤ (2 / δ) * C := mul_le_mul ht_inv hg₁_inv (norm_nonneg _) (by positivity)
      _ = 2 * C / δ := by ring
      _ ≤ max C (2 * C / δ) := le_max_right _ _
  · rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht_le).trans (hg₂.trans (le_max_left _ _))
  · rw [hval]; simpa only [smul_mul_assoc, mul_smul_comm] using hbez

/-- Equivalence in Treil's stable-rank property between the exact infimum condition
$\inf_{z \in B(0, 1)} (\|f_1(z)\| + \|f_2(z)\|) = \delta$ and the pointwise lower bound
$\forall z \in B(0, 1),\, \delta \le \|f_1(z)\| + \|f_2(z)\|$. -/
theorem treilStableRankTheorem_iff_forall_le :
    TreilStableRankTheorem ↔
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
          ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 →
          (∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.val z‖ + ‖f₂.val z‖) →
          HasBoundedUnitBezoutSolution C f₁ f₂ := by
  rw [treilStableRankTheorem_iff]
  refine ⟨fun htreil δ hδ ↦ ?_, fun hle δ hδ ↦ ?_⟩
  · obtain ⟨C, hC0, hC⟩ := htreil δ hδ
    refine ⟨max C (2 * C / δ), le_max_of_le_left hC0, fun f₁ f₂ hf₁ hf₂ hlow ↦ ?_⟩
    let η : ℝ := coronaPairInf f₁ f₂
    have hδη : δ ≤ η := le_coronaPairInf_iff.mpr hlow
    have hη_pos : 0 < η := hδ.trans_le hδη
    have hη_le_two : η ≤ 2 := (coronaPairInf_le_add_norm f₁ f₂).trans (by linarith)
    let t : ℝ := δ / η
    have ht_pos : 0 < t := div_pos hδ hη_pos
    have ht_le_one : t ≤ 1 := (div_le_one hη_pos).mpr hδη
    have hnorm1 : ‖t • f₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le_one).trans hf₁
    have hnorm2 : ‖t • f₂‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le_one).trans hf₂
    have hinf_eq : coronaPairInf (t • f₁) (t • f₂) = δ := by
      rw [coronaPairInf_smul_of_nonneg ht_pos.le]; exact div_mul_cancel₀ δ hη_pos.ne'
    have ht_inv_le : t⁻¹ ≤ 2 / δ := by
      dsimp [t]; rw [inv_div]; exact div_le_div_of_nonneg_right hη_le_two hδ.le
    exact hasBoundedUnitBezoutSolution_of_smul_pos ht_pos ht_le_one ht_inv_le hδ
      (hC (t • f₁) (t • f₂) hnorm1 hnorm2 hinf_eq)
  · obtain ⟨C, hC0, hC⟩ := hle δ hδ
    exact ⟨C, hC0, fun f₁ f₂ hf₁ hf₂ heq ↦
      hC f₁ f₂ hf₁ hf₂ (le_coronaPairInf_iff.mp heq.ge)⟩

/-- Equivalence in Wick's real stabilization property between the exact infimum condition
$\inf_{z \in B(0, 1)} (\|f_1(z)\| + \|f_2(z)\|) = \delta$ and the pointwise lower bound
$\forall z \in B(0, 1),\, \delta \le \|f_1(z)\| + \|f_2(z)\|$. -/
theorem wickRealStabilizationTheorem_iff_forall_le :
    WickRealStabilizationTheorem ↔
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f₁ f₂ : HInftyRealSubalg,
          ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 →
          (∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.val.val z‖ + ‖f₂.val.val z‖) →
          HasConstantSignOnApproxRealZeros ε f₁.val f₂.val →
          HasBoundedUnitBezoutSolution C f₁ f₂ := by
  rw [wickRealStabilizationTheorem_iff]
  refine ⟨fun hwick δ hδ ε hε ↦ ?_, fun hle δ hδ ε hε ↦ ?_⟩
  · obtain ⟨C, hC0, hC⟩ := hwick δ hδ ((δ / 2) * ε) (by positivity)
    refine ⟨max C (2 * C / δ), le_max_of_le_left hC0, fun f₁ f₂ hf₁ hf₂ hlow hsign ↦ ?_⟩
    let η : ℝ := coronaPairInf f₁.val f₂.val
    have hδη : δ ≤ η := le_coronaPairInf_iff.mpr hlow
    have hη_pos : 0 < η := hδ.trans_le hδη
    have hf₁_val : ‖f₁.val‖ ≤ 1 := hf₁
    have hf₂_val : ‖f₂.val‖ ≤ 1 := hf₂
    have hη_le_two : η ≤ 2 := (coronaPairInf_le_add_norm f₁.val f₂.val).trans (by linarith)
    let t : ℝ := δ / η
    have ht_pos : 0 < t := div_pos hδ hη_pos
    have ht_le_one : t ≤ 1 := (div_le_one hη_pos).mpr hδη
    have hδ2_le_t : δ / 2 ≤ t := div_le_div_of_nonneg_left hδ.le hη_pos hη_le_two
    have hnorm1 : ‖t • f₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le_one).trans hf₁
    have hnorm2 : ‖t • f₂‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le_one).trans hf₂
    have hinf_eq : coronaPairInf (t • f₁).val (t • f₂).val = δ := by
      change coronaPairInf (t • f₁.val) (t • f₂.val) = δ
      rw [coronaPairInf_smul_of_nonneg ht_pos.le]; exact div_mul_cancel₀ δ hη_pos.ne'
    have ht_inv_le : t⁻¹ ≤ 2 / δ := by
      dsimp [t]; rw [inv_div]; exact div_le_div_of_nonneg_right hη_le_two hδ.le
    have hsign_scaled : HasConstantSignOnApproxRealZeros ((δ / 2) * ε) (t • f₁).val (t • f₂).val :=
      (hasConstantSignOnApproxRealZeros_smul_pos ht_pos hsign).mono
        (mul_le_mul_of_nonneg_right hδ2_le_t hε.le)
    exact hasBoundedUnitBezoutSolution_of_smul_pos ht_pos ht_le_one ht_inv_le hδ
      (hC (t • f₁) (t • f₂) hnorm1 hnorm2 hinf_eq hsign_scaled)
  · obtain ⟨C, hC0, hC⟩ := hle δ hδ ε hε
    exact ⟨C, hC0, fun f₁ f₂ hf₁ hf₂ heq hsign ↦
      hC f₁ f₂ hf₁ hf₂ (le_coronaPairInf_iff.mp heq.ge) hsign⟩

/-- Under `TreilStableRankTheorem`, every pair $f_1, f_2 \in H^\infty_b(B(0, 1))$ satisfying
$\|f_1(z)\| + \|f_2(z)\| \ge \delta > 0$ on $B(0, 1)$ is reducible in $H^\infty_b(B(0, 1))$. -/
theorem isReduciblePair_of_coronaPairInf_ge_of_treilStableRankTheorem
    (htreil : TreilStableRankTheorem) {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} {δ : ℝ}
    (hδ : 0 < δ) (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.val z‖ + ‖f₂.val z‖) :
    IsReduciblePair f₁ f₂ := by
  let B : ℝ := max 1 (max ‖f₁‖ ‖f₂‖)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf₁_le : ‖B⁻¹ • f₁‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB_pos).le, inv_mul_le_iff₀ hB_pos, mul_one]
    exact (le_max_left ‖f₁‖ ‖f₂‖).trans (le_max_right 1 _)
  have hf₂_le : ‖B⁻¹ • f₂‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB_pos).le, inv_mul_le_iff₀ hB_pos, mul_one]
    exact (le_max_right ‖f₁‖ ‖f₂‖).trans (le_max_right 1 _)
  have hlow_scaled : ∀ z : ball (0 : ℂ) 1, δ / B ≤ ‖(B⁻¹ • f₁).val z‖ + ‖(B⁻¹ • f₂).val z‖ := by
    intro z
    change δ / B ≤ ‖B⁻¹ • f₁.val z‖ + ‖B⁻¹ • f₂.val z‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB_pos).le, ← mul_add,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hlow z) (inv_pos.mpr hB_pos).le
  obtain ⟨C, _, hC⟩ := treilStableRankTheorem_iff_forall_le.mp htreil (δ / B) (div_pos hδ hB_pos)
  have hred := (hC (B⁻¹ • f₁) (B⁻¹ • f₂) hf₁_le hf₂_le hlow_scaled).isReduciblePair
  refine isReduciblePair_of_real_smul (inv_ne_zero hB_pos.ne') ?_
  simpa only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using hred

/-- Under `TreilStableRankTheorem`, $H^\infty_b(B(0, 1))$ has Bass stable rank one. -/
theorem hasBassStableRankOne_hInftyBanachAlg_of_treilStableRankTheorem
    (htreil : TreilStableRankTheorem) :
    HasBassStableRankOne (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  hasBassStableRankOne_iff.mpr fun f₁ f₂ hinv ↦
    isReduciblePair_of_coronaPairInf_ge_of_treilStableRankTheorem htreil
      (coronaPairInf_pos_of_isInvertiblePair hinv) (coronaPairInf_le_apply f₁ f₂)

/-- **Unconditional unit separation in $H^\infty_b(B(0, 1))$**: every unit
$u \in (H^\infty_b(B(0, 1)))^\times$ satisfies $\|z_{B(0, 1)} - u\| \ge 1$. Proved unconditionally
via Rouché's theorem (`TauCeti.rouche_exists_eq_zero_iff`) on the circle
$|z| = (1 + \|z_{B(0, 1)} - u\|)/2$. -/
theorem one_le_norm_hInftyCoord_sub_of_isUnit {u : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hu : IsUnit u) : 1 ≤ ‖hInftyCoord - u‖ := by
  by_contra! hlt
  rcases hu with ⟨u₀, rfl⟩
  let c : ℝ := ‖hInftyCoord - u₀.val‖
  have hc_lt : c < 1 := hlt
  have hc_nonneg : 0 ≤ c := norm_nonneg _
  let r : ℝ := (1 + c) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hcr : c < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hf_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z) (closedBall (0 : ℂ) r) := fun _ _ ↦ analyticAt_id
  have hg_an : AnalyticOnNhd ℂ (bcfZeroExtend u₀.val.val) (closedBall (0 : ℂ) r) :=
    ((mem_HInftyBanachAlg_iff.mp u₀.val.property).analyticOnNhd isOpen_ball).mono hsub
  have hsphere : ∀ z ∈ sphere (0 : ℂ) r, ‖z - bcfZeroExtend u₀.val.val z‖ < ‖z‖ := by
    intro z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hz)
    have hnorm_z : ‖z‖ = r := by simpa only [mem_sphere_zero_iff_norm] using hz
    have hdiff_le : ‖z - bcfZeroExtend u₀.val.val z‖ ≤ c := by
      have heq : z - bcfZeroExtend u₀.val.val z = (hInftyCoord - u₀.val).val ⟨z, hzb⟩ := by
        rw [bcfZeroExtend_of_mem u₀.val.val hzb]; simp
      rw [heq]
      exact BoundedContinuousFunction.norm_coe_le_norm (hInftyCoord - u₀.val).val ⟨z, hzb⟩
    linarith
  obtain ⟨z, hzr, hz0⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff hf_an hg_an hsphere).mp ⟨0, mem_ball_self hr_pos, rfl⟩
  have hzb : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hzr
  rw [bcfZeroExtend_of_mem u₀.val.val hzb] at hz0
  have hmul : (u₀.val * ↑u₀⁻¹).val ⟨z, hzb⟩ = 1 := by rw [Units.mul_inv]; rfl
  have hmul0 : (u₀.val * ↑u₀⁻¹).val ⟨z, hzb⟩ = 0 := by
    change u₀.val.val ⟨z, hzb⟩ * (↑u₀⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)).val ⟨z, hzb⟩ = 0
    rw [hz0, zero_mul]
  exact one_ne_zero (hmul.symm.trans hmul0)

/-- The coordinate element $z_{B(0, 1)}$ does not belong to the norm closure of
$(H^\infty_b(B(0, 1)))^\times$. -/
theorem hInftyCoord_notMem_closure_isUnit :
    hInftyCoord ∉ closure {u : HInftyBanachAlg (ball (0 : ℂ) 1) | IsUnit u} := by
  rw [Metric.mem_closure_iff]; push Not
  refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
  rw [dist_eq_norm]
  exact one_le_norm_hInftyCoord_sub_of_isUnit hu

/-- The group of units $(H^\infty_b(B(0, 1)))^\times$ is not norm-dense in
$H^\infty_b(B(0, 1))$. -/
theorem not_dense_isUnit_hInftyBanachAlg_ball :
    ¬ Dense {u : HInftyBanachAlg (ball (0 : ℂ) 1) | IsUnit u} := fun hd ↦
  hInftyCoord_notMem_closure_isUnit (hd hInftyCoord)

/-- Unconditional lower bound $\mathrm{tsr}(H^\infty_b(B(0, 1))) \ge 2$: $H^\infty_b(B(0, 1))$
does not have topological stable rank one. -/
theorem not_hasTopStableRankOne_hInftyBanachAlg_ball :
    ¬ HasTopStableRankOne (HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  rw [hasTopStableRankOne_iff]
  exact not_dense_isUnit_hInftyBanachAlg_ball

/-- Under `SuarezTopStableRankTheorem`, every pair $(f, g) \in H^\infty_b(B(0, 1))^2$ is
$\varepsilon$-approximable in norm by invertible pairs for every $\varepsilon > 0$. -/
theorem exists_isInvertiblePair_dist_lt_of_suarezTopStableRankTheorem
    (hsuarez : SuarezTopStableRankTheorem) (f g : HInftyBanachAlg (ball (0 : ℂ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f' g' : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInvertiblePair f' g' ∧ ‖f' - f‖ < ε ∧ ‖g' - g‖ < ε := by
  have hd := (hasTopStableRankTwo_iff.mp (suarezTopStableRankTheorem_iff.mp hsuarez)).2
  obtain ⟨⟨f', g'⟩, hdist, hinv⟩ := Metric.dense_iff.mp hd (f, g) ε hε
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
  exact ⟨f', g', hinv, by simpa only [dist_eq_norm] using hdist.1,
    by simpa only [dist_eq_norm] using hdist.2⟩

private lemma eq_zero_of_forall_Ioo_apply_eq_zero {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hg : ∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
      g.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0) :
    g = 0 := by
  have han : AnalyticOnNhd ℂ (bcfZeroExtend g.val) (ball (0 : ℂ) 1) :=
    (mem_HInftyBanachAlg_iff.mp g.property).analyticOnNhd isOpen_ball
  have han0 : AnalyticOnNhd ℂ (0 : ℂ → ℂ) (ball (0 : ℂ) 1) := fun _ _ ↦ analyticAt_const
  have htend_real : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp [Function.comp_def]; push_cast; ring
  have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop
      (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp htend_real,
       Eventually.of_forall fun n ↦ by
        simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]; positivity⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), bcfZeroExtend g.val z = 0 :=
    htend.frequently <| Frequently.of_forall fun n ↦ by
      have hx : (1 : ℝ) / ((n : ℝ) + 2) ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity],
         by rw [div_lt_one (by positivity)]; linarith⟩
      rw [bcfZeroExtend_of_mem g.val (ofReal_mem_ball_of_mem_Ioo hx)]
      exact hg _ hx
  have heq := han.eqOn_of_preconnected_of_frequently_eq han0 (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one) hfreq
  apply Subtype.ext; ext z
  have hz := heq z.property
  rwa [bcfZeroExtend_of_mem g.val z.property] at hz

/-- **Real-axis identity characterization of $H^\infty_{\mathbb{R}}(B(0, 1))$**: an element
$f \in H^\infty_b(B(0, 1))$ is Schwarz-symmetric ($f \in H^\infty_{\mathbb{R}}(B(0, 1))$) if and
only if $\mathrm{Im}\, f(x) = 0$ for all $x \in (-1, 1)$. -/
theorem isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsSchwarzSymmetric f ↔
      ∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        (f.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).im = 0 := by
  refine ⟨fun hf x hx ↦ ?_, fun him ↦ ?_⟩
  · rw [isSchwarzSymmetric_iff] at hf
    have hz := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      g.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩) hf
    rw [coe_schwarzSymmHInfty_apply] at hz
    have hpt : (⟨conj (x : ℂ), conj_mem_ball_zero_one (ofReal_mem_ball_of_mem_Ioo hx)⟩ :
        ball (0 : ℂ) 1) = ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ := by ext; simp
    rw [hpt] at hz
    exact Complex.conj_eq_iff_im.mp hz
  · rw [isSchwarzSymmetric_iff, ← sub_eq_zero]
    refine eq_zero_of_forall_Ioo_apply_eq_zero fun x hx ↦ ?_
    change (schwarzSymmHInfty f).val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ -
      f.val ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ = 0
    rw [coe_schwarzSymmHInfty_apply]
    have hpt : (⟨conj (x : ℂ), conj_mem_ball_zero_one (ofReal_mem_ball_of_mem_Ioo hx)⟩ :
        ball (0 : ℂ) 1) = ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩ := by ext; simp
    rw [hpt, sub_eq_zero, Complex.conj_eq_iff_im]
    exact him x hx

/-- Symmetrization equivalence for invertible pairs: a pair
$(f_1, f_2) \in H^\infty_{\mathbb{R}}(B(0, 1))^2$ is invertible in
$H^\infty_{\mathbb{R}}(B(0, 1))$ if and only if $(f_1, f_2)$ is invertible in
$H^\infty_b(B(0, 1))$. -/
theorem isInvertiblePair_hInftyRealSubalg_iff {f₁ f₂ : HInftyRealSubalg} :
    IsInvertiblePair f₁ f₂ ↔ IsInvertiblePair f₁.val f₂.val := by
  rw [isInvertiblePair_iff, isInvertiblePair_iff]
  refine ⟨fun ⟨g₁, g₂, hbez⟩ ↦ ⟨g₁.val, g₂.val, congrArg Subtype.val hbez⟩,
    fun ⟨g₁, g₂, hbez⟩ ↦ ?_⟩
  let sym : HInftyBanachAlg (ball (0 : ℂ) 1) → HInftyRealSubalg := fun g ↦
    ⟨(1 / 2 : ℝ) • (g + schwarzSymmHInfty g), by
      rw [mem_HInftyRealSubalg_iff, isSchwarzSymmetric_iff, map_smul, map_add,
        schwarzSymmHInfty_schwarzSymmHInfty, add_comm]⟩
  refine ⟨sym g₁, sym g₂, Subtype.ext ?_⟩
  change f₁.val * ((1 / 2 : ℝ) • (g₁ + schwarzSymmHInfty g₁)) +
    f₂.val * ((1 / 2 : ℝ) • (g₂ + schwarzSymmHInfty g₂)) = 1
  have hf₁ : schwarzSymmHInfty f₁.val = f₁.val :=
    isSchwarzSymmetric_iff.mp (mem_HInftyRealSubalg_iff.mp f₁.property)
  have hf₂ : schwarzSymmHInfty f₂.val = f₂.val :=
    isSchwarzSymmetric_iff.mp (mem_HInftyRealSubalg_iff.mp f₂.property)
  have hconj : f₁.val * schwarzSymmHInfty g₁ + f₂.val * schwarzSymmHInfty g₂ = 1 := by
    have h1 := congrArg schwarzSymmHInfty hbez
    rwa [map_add, map_mul, map_mul, map_one, hf₁, hf₂] at h1
  calc f₁.val * ((1 / 2 : ℝ) • (g₁ + schwarzSymmHInfty g₁)) +
        f₂.val * ((1 / 2 : ℝ) • (g₂ + schwarzSymmHInfty g₂))
      = (1 / 2 : ℝ) • ((f₁.val * g₁ + f₂.val * g₂) +
          (f₁.val * schwarzSymmHInfty g₁ + f₂.val * schwarzSymmHInfty g₂)) := by
        rw [mul_smul_comm, mul_smul_comm, ← smul_add]; congr 1; ring
    _ = (1 / 2 : ℝ) • ((1 : HInftyBanachAlg (ball (0 : ℂ) 1)) + 1) := by rw [hbez, hconj]
    _ = 1 := by apply Subtype.ext; ext z; change (1 / 2 : ℝ) • ((1 : ℂ) + 1) = 1; norm_num

/-- **Unconditional approximate-real-zero constant-sign necessity**: every reducible pair
$(f_1, f_2)$ in $H^\infty_{\mathbb{R}}(B(0, 1))$ admits $\varepsilon > 0$ such that
`HasConstantSignOnApproxRealZeros ε f₁.1 f₂.1`. -/
theorem _root_.Ring.IsReduciblePair.exists_hasConstantSignOnApproxRealZeros
    {f₁ f₂ : HInftyRealSubalg} (hred : IsReduciblePair f₁ f₂) :
    ∃ ε : ℝ, 0 < ε ∧ HasConstantSignOnApproxRealZeros ε f₁.val f₂.val := by
  rw [isReduciblePair_iff] at hred
  rcases hred with ⟨h, u₀, hu⟩
  let pt : ∀ x : ℝ, x ∈ Ioo (-1 : ℝ) 1 → ball (0 : ℂ) 1 := fun x hx ↦
    ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩
  let ψ : ℝ → ℝ := fun x ↦ (bcfZeroExtend u₀.val.val.val (x : ℂ)).re
  have hψ_eq : ∀ x (hx : x ∈ Ioo (-1 : ℝ) 1), ψ x = (u₀.val.val.val (pt x hx)).re := fun x hx ↦ by
    simp [ψ, pt, bcfZeroExtend_of_mem _ (ofReal_mem_ball_of_mem_Ioo hx)]
  have hcont : ContinuousOn ψ (Ioo (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn <|
      (mem_HInftyBanachAlg_iff.mp u₀.val.val.property).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun _ hx ↦ ofReal_mem_ball_of_mem_Ioo hx
  let M : ℝ := ‖(↑u₀⁻¹ : HInftyRealSubalg).val.val‖ + 1
  have hM_pos : 0 < M := by positivity
  have habs : ∀ x ∈ Ioo (-1 : ℝ) 1, M⁻¹ ≤ |ψ x| := by
    intro x hx
    have hpt : u₀.val.val.val (pt x hx) * (↑u₀⁻¹ : HInftyRealSubalg).val.val (pt x hx) = 1 :=
      congrArg (fun g : HInftyRealSubalg ↦ g.val.val (pt x hx)) (Units.mul_inv u₀)
    have h1 : (1 : ℝ) ≤ ‖u₀.val.val.val (pt x hx)‖ * M := by
      calc (1 : ℝ) =
          ‖u₀.val.val.val (pt x hx)‖ * ‖(↑u₀⁻¹ : HInftyRealSubalg).val.val (pt x hx)‖ := by
            rw [← norm_mul, hpt, norm_one]
        _ ≤ ‖u₀.val.val.val (pt x hx)‖ * M := by
            gcongr; exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (by linarith)
    have him : (u₀.val.val.val (pt x hx)).im = 0 :=
      isSchwarzSymmetric_iff_forall_Ioo_im_eq_zero.mp
        (mem_HInftyRealSubalg_iff.mp u₀.val.property) x hx
    have hnorm_eq : ‖u₀.val.val.val (pt x hx)‖ = |ψ x| := by
      rw [show u₀.val.val.val (pt x hx) = (ψ x : ℂ) by apply Complex.ext <;> simp [hψ_eq x hx, him],
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq] at h1; exact (inv_le_iff_one_le_mul₀' hM_pos).mpr (by linarith)
  have hne : ∀ x ∈ Ioo (-1 : ℝ) 1, ψ x ≠ 0 := fun x hx h0 ↦ by
    have := habs x hx; rw [h0, abs_zero] at this; linarith [inv_pos.mpr hM_pos]
  have hpre : IsPreconnected (ψ '' Ioo (-1 : ℝ) 1) := isPreconnected_Ioo.image ψ hcont
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let ε : ℝ := M⁻¹ / (2 * (‖h.val.val‖ + 1))
  have hdiff : ∀ x (hx : x ∈ Ioo (-1 : ℝ) 1), ‖f₂.val.val (pt x hx)‖ < ε →
      |(f₁.val.val (pt x hx)).re - ψ x| < M⁻¹ / 2 := by
    intro x hx hf₂
    have hpt : f₁.val.val (pt x hx) - u₀.val.val.val (pt x hx) =
        -(h.val.val (pt x hx) * f₂.val.val (pt x hx)) := by
      have hhu : u₀.val.val.val (pt x hx) =
          f₁.val.val (pt x hx) + h.val.val (pt x hx) * f₂.val.val (pt x hx) :=
        congrArg (fun g : HInftyRealSubalg ↦ g.val.val (pt x hx)) hu
      rw [hhu]; ring
    calc |(f₁.val.val (pt x hx)).re - ψ x|
        = |(f₁.val.val (pt x hx) - u₀.val.val.val (pt x hx)).re| := by
            rw [Complex.sub_re, hψ_eq x hx]
      _ ≤ ‖f₁.val.val (pt x hx) - u₀.val.val.val (pt x hx)‖ := Complex.abs_re_le_norm _
      _ = ‖h.val.val (pt x hx)‖ * ‖f₂.val.val (pt x hx)‖ := by rw [hpt, norm_neg, norm_mul]
      _ ≤ (‖h.val.val‖ + 1) * ‖f₂.val.val (pt x hx)‖ := mul_le_mul_of_nonneg_right
          ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (by linarith)) (norm_nonneg _)
      _ < (‖h.val.val‖ + 1) * ε := mul_lt_mul_of_pos_left hf₂ (by positivity)
      _ = M⁻¹ / 2 := by dsimp [ε]; field_simp
  refine ⟨ε, by positivity, ?_⟩
  rw [hasConstantSignOnApproxRealZeros_iff]
  rcases lt_or_gt_of_ne (hne 0 h0) with hneg | hpos
  · right; intro x hx hf₂
    have hψ_neg : ψ x < 0 := (lt_or_gt_of_ne (hne x hx)).resolve_right fun hgt ↦
      let ⟨y, hy, hy0⟩ := hpre.Icc_subset ⟨0, h0, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hgt.le⟩
      hne y hy hy0
    linarith [habs x hx, abs_of_neg hψ_neg, (abs_lt.mp (hdiff x hx hf₂)).2]
  · left; intro x hx hf₂
    have hψ_pos : 0 < ψ x := (lt_or_gt_of_ne (hne x hx)).resolve_left fun hlt ↦
      let ⟨y, hy, hy0⟩ := hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨0, h0, rfl⟩ ⟨hlt.le, hpos.le⟩
      hne y hy hy0
    linarith [habs x hx, abs_of_pos hψ_pos, (abs_lt.mp (hdiff x hx hf₂)).1]

/-- **Unconditional constant-sign necessity**: every reducible pair $(f_1, f_2)$ in
$H^\infty_{\mathbb{R}}(B(0, 1))$ satisfies `HasConstantSignOnRealZeros` on $(-1, 1)$. -/
theorem _root_.Ring.IsReduciblePair.hasConstantSignOnRealZeros {f₁ f₂ : HInftyRealSubalg}
    (hred : IsReduciblePair f₁ f₂) : HasConstantSignOnRealZeros f₁.val f₂.val := by
  obtain ⟨ε, hε, happrox⟩ := hred.exists_hasConstantSignOnApproxRealZeros
  exact happrox.hasConstantSignOnRealZeros hε

/-- The coordinate element $z \in H^\infty_{\mathbb{R}}(B(0, 1))$. -/
noncomputable def hInftyRealCoord : HInftyRealSubalg :=
  ⟨hInftyCoord, isSchwarzSymmetric_hInftyCoord⟩

/-- Definitional unfolding of `Complex.hInftyRealCoord`. -/
lemma hInftyRealCoord_def :
    hInftyRealCoord = ⟨hInftyCoord, isSchwarzSymmetric_hInftyCoord⟩ := rfl

/-- Pointwise evaluation of `Complex.hInftyRealCoord` on $B(0, 1)$. -/
@[simp, grind =]
lemma coe_hInftyRealCoord_apply (z : ball (0 : ℂ) 1) :
    hInftyRealCoord.val.val z = z.val := rfl

/-- The quadratic polynomial element $4z^2 - 1 \in H^\infty_{\mathbb{R}}(B(0, 1))$. -/
noncomputable def hInftyRealFourSqSubOne : HInftyRealSubalg :=
  (4 : ℝ) • (hInftyRealCoord ^ 2) - 1

/-- Definitional unfolding of `Complex.hInftyRealFourSqSubOne`. -/
lemma hInftyRealFourSqSubOne_def :
    hInftyRealFourSqSubOne = (4 : ℝ) • (hInftyRealCoord ^ 2) - 1 := rfl

/-- Pointwise evaluation of `Complex.hInftyRealFourSqSubOne` on $B(0, 1)$. -/
@[simp, grind =]
lemma coe_hInftyRealFourSqSubOne_apply (z : ball (0 : ℂ) 1) :
    hInftyRealFourSqSubOne.val.val z = 4 * z.val ^ 2 - 1 := by
  change (4 : ℝ) • (z.val ^ 2) - 1 = 4 * z.val ^ 2 - 1
  simp [Complex.real_smul]

/-- The pair $(z, 4z^2 - 1)$ is invertible in $H^\infty_{\mathbb{R}}(B(0, 1))$, since
$z \cdot (4z) + (4z^2 - 1) \cdot (-1) = 1$. -/
theorem isInvertiblePair_hInftyRealCoord_fourSqSubOne :
    IsInvertiblePair hInftyRealCoord hInftyRealFourSqSubOne := by
  rw [isInvertiblePair_iff]
  refine ⟨(4 : ℝ) • hInftyRealCoord, -1, ?_⟩
  apply Subtype.ext; apply Subtype.ext; ext z
  change z.val * ((4 : ℝ) • z.val) + (hInftyRealFourSqSubOne.val.val z) * (-1) = 1
  rw [coe_hInftyRealFourSqSubOne_apply]
  simp only [Complex.real_smul, Complex.ofReal_ofNat]; ring

/-- The pair $(z, 4z^2 - 1)$ fails `HasConstantSignOnRealZeros` at $x = \pm 1/2 \in (-1, 1)$. -/
theorem not_hasConstantSignOnRealZeros_hInftyRealCoord_fourSqSubOne :
    ¬ HasConstantSignOnRealZeros hInftyRealCoord.val hInftyRealFourSqSubOne.val := by
  rw [hasConstantSignOnRealZeros_iff]
  have hm : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hzm :
      hInftyRealFourSqSubOne.val.val ⟨((-1 / 2 : ℝ) : ℂ), ofReal_mem_ball_of_mem_Ioo hm⟩ = 0 := by
    rw [coe_hInftyRealFourSqSubOne_apply]; push_cast; ring
  have hzp :
      hInftyRealFourSqSubOne.val.val ⟨((1 / 2 : ℝ) : ℂ), ofReal_mem_ball_of_mem_Ioo hp⟩ = 0 := by
    rw [coe_hInftyRealFourSqSubOne_apply]; push_cast; ring
  rintro (hpos | hneg)
  · have h := hpos (-1 / 2) hm hzm
    simp only [coe_hInftyRealCoord_apply, Complex.ofReal_re] at h; linarith
  · have h := hneg (1 / 2) hp hzp
    simp only [coe_hInftyRealCoord_apply, Complex.ofReal_re] at h; linarith

/-- The invertible pair $(z, 4z^2 - 1)$ is not reducible in $H^\infty_{\mathbb{R}}(B(0, 1))$. -/
theorem not_isReduciblePair_hInftyRealCoord_fourSqSubOne :
    ¬ IsReduciblePair hInftyRealCoord hInftyRealFourSqSubOne := fun hred ↦
  not_hasConstantSignOnRealZeros_hInftyRealCoord_fourSqSubOne hred.hasConstantSignOnRealZeros

/-- Unconditional Bass stable rank obstruction $2 \le \mathrm{bsr}(H^\infty_{\mathbb{R}}(B(0, 1)))$:
$H^\infty_{\mathbb{R}}(B(0, 1))$ does not have Bass stable rank one. -/
theorem not_hasBassStableRankOne_hInftyRealSubalg :
    ¬ HasBassStableRankOne HInftyRealSubalg := fun hbsr ↦
  not_isReduciblePair_hInftyRealCoord_fourSqSubOne
    (hasBassStableRankOne_iff.mp hbsr hInftyRealCoord hInftyRealFourSqSubOne
      isInvertiblePair_hInftyRealCoord_fourSqSubOne)

/-- Unconditional topological stable rank obstruction
$2 \le \mathrm{tsr}(H^\infty_{\mathbb{R}}(B(0, 1)))$: $H^\infty_{\mathbb{R}}(B(0, 1))$ does not
have topological stable rank one (since $\mathrm{bsr} \le \mathrm{tsr}$ on Banach algebras). -/
theorem not_hasTopStableRankOne_hInftyRealSubalg :
    ¬ HasTopStableRankOne HInftyRealSubalg := fun htsr ↦
  not_hasBassStableRankOne_hInftyRealSubalg htsr.hasBassStableRankOne

/-- **Wick's complete reducibility characterization in $H^\infty_{\mathbb{R}}(B(0, 1))$**: under
`WickRealStabilizationTheorem`, a pair $(f_1, f_2) \in H^\infty_{\mathbb{R}}(B(0, 1))^2$ is
reducible if and only if it is invertible and admits $\varepsilon > 0$ such that $f_1$ has constant
strict sign on $\{x \in (-1, 1) : \|f_2(x)\| < \varepsilon\}$. -/
theorem isReduciblePair_hInftyRealSubalg_iff_of_wickRealStabilizationTheorem
    (hwick : WickRealStabilizationTheorem) (f₁ f₂ : HInftyRealSubalg) :
    IsReduciblePair f₁ f₂ ↔
      IsInvertiblePair f₁ f₂ ∧
        ∃ ε : ℝ, 0 < ε ∧ HasConstantSignOnApproxRealZeros ε f₁.val f₂.val := by
  refine ⟨fun hred ↦ ⟨hred.isInvertiblePair, hred.exists_hasConstantSignOnApproxRealZeros⟩,
    fun ⟨hinv, ε, hε, hsign⟩ ↦ ?_⟩
  have hinv_b : IsInvertiblePair f₁.val f₂.val := isInvertiblePair_hInftyRealSubalg_iff.mp hinv
  let δ : ℝ := coronaPairInf f₁.val f₂.val
  have hδ : 0 < δ := coronaPairInf_pos_of_isInvertiblePair hinv_b
  let B : ℝ := max 1 (max ‖f₁‖ ‖f₂‖)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf₁_le : ‖B⁻¹ • f₁‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB_pos).le, inv_mul_le_iff₀ hB_pos, mul_one]
    exact (le_max_left ‖f₁‖ ‖f₂‖).trans (le_max_right 1 _)
  have hf₂_le : ‖B⁻¹ • f₂‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB_pos).le, inv_mul_le_iff₀ hB_pos, mul_one]
    exact (le_max_right ‖f₁‖ ‖f₂‖).trans (le_max_right 1 _)
  have hlow_scaled : ∀ z : ball (0 : ℂ) 1,
      δ / B ≤ ‖(B⁻¹ • f₁).val.val z‖ + ‖(B⁻¹ • f₂).val.val z‖ := by
    intro z
    change δ / B ≤ ‖B⁻¹ • f₁.val.val z‖ + ‖B⁻¹ • f₂.val.val z‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hB_pos).le, ← mul_add,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (coronaPairInf_le_apply f₁.val f₂.val z) (inv_pos.mpr hB_pos).le
  obtain ⟨C, _, hC⟩ :=
    wickRealStabilizationTheorem_iff_forall_le.mp hwick (δ / B) (div_pos hδ hB_pos)
      (B⁻¹ * ε) (mul_pos (inv_pos.mpr hB_pos) hε)
  have hred :=
    (hC (B⁻¹ • f₁) (B⁻¹ • f₂) hf₁_le hf₂_le hlow_scaled
      (hasConstantSignOnApproxRealZeros_smul_pos (inv_pos.mpr hB_pos) hsign)).isReduciblePair
  refine isReduciblePair_of_real_smul (inv_ne_zero hB_pos.ne') ?_
  simpa only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using hred

end TreilSuarezWickConsequences

end Complex
