module

public import PaperLib.Probability.HermiteProjectionGames.HermiteChaosProj

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Hermite Projection Games on Standard Gaussian Space

This file defines bounded-coefficient Hermite projection games `ProbabilityTheory.hermiteGame`
(`A = ∑' k, c k • Π_k`) on `Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`, induces the
corresponding operators `ProbabilityTheory.hermiteGameOp: Lp ℝ ⊤ γ →L[ℝ] Lp ℝ 1 γ`, and proves:

* `ProbabilityTheory.hermiteGameVal_comp_orthogonal`:
  orthogonal invariance `val_A(f ∘ T, g ∘ T) = val_A(f, g)` for all `T ∈ O(n)`.
* `ProbabilityTheory.abs_hermiteGameVal_sub_le`:
  `L²` value stability `|val_A(f, g) - val_A(ftilde, g)| ≤ ‖A‖ * ‖f - ftilde‖`.
* `ProbabilityTheory.abs_inner_hermiteProj_sub_le`: inner-product stability for degree-`k`
  Hermite projectors `Π_k`.

## References

* Chris Jones, Giulio Malavolta, *The Grothendieck Constant is Strictly Larger than Davie-Reeds'
  Bound*, arXiv:2603.30039 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set Polynomial TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section HermiteGameConstruction

private theorem norm_sq_sum_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} (s : Finset ι) (v : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm)
    (fun hni ↦ absurd hi hni), real_inner_self_eq_norm_sq]

/-- Two elements of `Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))` with equal degree-`k`
Hermite projections for all `k : ℕ` are equal. -/
theorem eq_of_forall_hermiteProj_eq {n : ℕ}
    {f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))}
    (h : ∀ k : ℕ, hermiteProj n k f = hermiteProj n k g) :
    f = g :=
  (hasSum_hermiteProj n f).unique ((hasSum_hermiteProj n g).congr_fun h)

private noncomputable def hermiteGameSeq (n : ℕ) (c : ℕ → ℝ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) (N : ℕ) :
    Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  ∑ k ∈ Finset.range N, c k • hermiteProj n k f

private theorem hermiteGameSeq_add (n : ℕ) (c : ℕ → ℝ)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) (N : ℕ) :
    hermiteGameSeq n c (f + g) N = hermiteGameSeq n c f N + hermiteGameSeq n c g N := by
  simp only [hermiteGameSeq, map_add, smul_add, Finset.sum_add_distrib]

private theorem hermiteGameSeq_smul (n : ℕ) (c : ℕ → ℝ) (a : ℝ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) (N : ℕ) :
    hermiteGameSeq n c (a • f) N = a • hermiteGameSeq n c f N := by
  simp only [hermiteGameSeq, map_smul, smul_comm a, Finset.smul_sum]

private theorem norm_hermiteGameSeq_sq_le (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) (N : ℕ) :
    ‖hermiteGameSeq n c f N‖ ^ 2 ≤ (sSup (Set.range fun k ↦ |c k|)) ^ 2 * ‖f‖ ^ 2 := by
  let M := sSup (Set.range fun k ↦ |c k|)
  have horth : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
      ⟪c i • hermiteProj n i f, c j • hermiteProj n j f⟫ = 0 := fun i _ j _ hij ↦ by
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_hermiteProj_eq_zero_of_ne n hij f f, mul_zero, mul_zero]
  rw [hermiteGameSeq, norm_sq_sum_orthogonal (Finset.range N) _ horth]
  calc ∑ k ∈ Finset.range N, ‖c k • hermiteProj n k f‖ ^ 2
      = ∑ k ∈ Finset.range N, |c k| ^ 2 * ‖hermiteProj n k f‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, mul_pow]
    _ ≤ ∑ k ∈ Finset.range N, M ^ 2 * ‖hermiteProj n k f‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk : |c k| ≤ M := le_csSup hcb ⟨k, rfl⟩
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk 2) (sq_nonneg _)
    _ = M ^ 2 * ∑ k ∈ Finset.range N, ‖hermiteProj n k f‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ M ^ 2 * ‖f‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact sum_le_hasSum (Finset.range N) (fun k _ ↦ sq_nonneg _)
            (hasSum_norm_sq_hermiteProj n f)

private theorem cauchySeq_hermiteGameSeq (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    CauchySeq (hermiteGameSeq n c f) := by
  let M := sSup (Set.range fun k ↦ |c k|)
  have hM0 : 0 ≤ M := (abs_nonneg (c 0)).trans (le_csSup hcb ⟨0, rfl⟩)
  have hcauchy_norm : CauchySeq (fun N ↦ ∑ k ∈ Finset.range N, ‖hermiteProj n k f‖ ^ 2) :=
    (hasSum_norm_sq_hermiteProj n f).tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ := (ε / (M + 1)) ^ 2
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcauchy_norm δ hδ
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  wlog hmk : m ≤ k generalizing m k
  · rw [dist_comm]
    exact this k hk m hm (le_of_not_ge hmk)
  rw [dist_comm, dist_eq_norm]
  have hsub : hermiteGameSeq n c f k - hermiteGameSeq n c f m =
      ∑ j ∈ Finset.Ico m k, c j • hermiteProj n j f := by
    rw [hermiteGameSeq, hermiteGameSeq, ← Finset.sum_range_add_sum_Ico _ hmk, add_sub_cancel_left]
  have horth : ∀ i ∈ Finset.Ico m k, ∀ j ∈ Finset.Ico m k, i ≠ j →
      ⟪c i • hermiteProj n i f, c j • hermiteProj n j f⟫ = 0 := fun i _ j _ hij ↦ by
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_hermiteProj_eq_zero_of_ne n hij f f, mul_zero, mul_zero]
  have hdist_norm : dist (∑ j ∈ Finset.range k, ‖hermiteProj n j f‖ ^ 2)
      (∑ j ∈ Finset.range m, ‖hermiteProj n j f‖ ^ 2) =
      ∑ j ∈ Finset.Ico m k, ‖hermiteProj n j f‖ ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ hmk, Real.dist_eq, add_sub_cancel_left]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hIco_lt : ∑ j ∈ Finset.Ico m k, ‖hermiteProj n j f‖ ^ 2 < δ := by
    rw [← hdist_norm]
    exact hN k hk m hm
  have hsq : ‖hermiteGameSeq n c f k - hermiteGameSeq n c f m‖ ^ 2 < ε ^ 2 := by
    rw [hsub, norm_sq_sum_orthogonal (Finset.Ico m k) _ horth]
    calc ∑ j ∈ Finset.Ico m k, ‖c j • hermiteProj n j f‖ ^ 2
        = ∑ j ∈ Finset.Ico m k, |c j| ^ 2 * ‖hermiteProj n j f‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, mul_pow]
      _ ≤ ∑ j ∈ Finset.Ico m k, M ^ 2 * ‖hermiteProj n j f‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (le_csSup hcb ⟨j, rfl⟩) 2) (sq_nonneg _)
      _ = M ^ 2 * ∑ j ∈ Finset.Ico m k, ‖hermiteProj n j f‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ 2 * δ := mul_le_mul_of_nonneg_left hIco_lt.le (sq_nonneg _)
      _ < (M + 1) ^ 2 * δ := by
            have hM1 : M ^ 2 < (M + 1) ^ 2 := by nlinarith
            exact mul_lt_mul_of_pos_right hM1 hδ
      _ = ε ^ 2 := by
            dsimp only [δ]
            have hne : M + 1 ≠ 0 := by linarith
            field_simp
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

private theorem tendsto_hermiteGameSeq (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Tendsto (hermiteGameSeq n c f) atTop (𝓝 (limUnder atTop (hermiteGameSeq n c f))) :=
  (cauchySeq_hermiteGameSeq n c hcb f).tendsto_limUnder

/-- Bounded-coefficient Hermite projection game `f ↦ ∑' k, c k • Π_k f` on
`Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def hermiteGame (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|)) :
    Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ limUnder atTop (fun N ↦ ∑ k ∈ Finset.range N, c k • hermiteProj n k f)
      map_add' := fun f g ↦ by
        have hfg : Tendsto (fun N ↦ hermiteGameSeq n c f N + hermiteGameSeq n c g N) atTop
            (𝓝 (limUnder atTop (hermiteGameSeq n c f) +
              limUnder atTop (hermiteGameSeq n c g))) :=
          (tendsto_hermiteGameSeq n c hcb f).add (tendsto_hermiteGameSeq n c hcb g)
        have hfg' : Tendsto (hermiteGameSeq n c (f + g)) atTop
            (𝓝 (limUnder atTop (hermiteGameSeq n c f) +
              limUnder atTop (hermiteGameSeq n c g))) :=
          hfg.congr fun N ↦ (hermiteGameSeq_add n c f g N).symm
        exact tendsto_nhds_unique (tendsto_hermiteGameSeq n c hcb (f + g)) hfg'
      map_smul' := fun a f ↦ by
        have haf : Tendsto (fun N ↦ a • hermiteGameSeq n c f N) atTop
            (𝓝 (a • limUnder atTop (hermiteGameSeq n c f))) :=
          tendsto_const_nhds.smul (tendsto_hermiteGameSeq n c hcb f)
        have haf' : Tendsto (hermiteGameSeq n c (a • f)) atTop
            (𝓝 (a • limUnder atTop (hermiteGameSeq n c f))) :=
          haf.congr fun N ↦ (hermiteGameSeq_smul n c a f N).symm
        exact tendsto_nhds_unique (tendsto_hermiteGameSeq n c hcb (a • f)) haf' }
    (sSup (Set.range fun k ↦ |c k|))
    (fun f ↦ by
      let M := sSup (Set.range fun k ↦ |c k|)
      have hM0 : 0 ≤ M := (abs_nonneg (c 0)).trans (le_csSup hcb ⟨0, rfl⟩)
      have hlim : Tendsto (fun N ↦ ‖hermiteGameSeq n c f N‖) atTop
          (𝓝 ‖limUnder atTop (hermiteGameSeq n c f)‖) :=
        (continuous_norm.continuousAt.tendsto).comp (tendsto_hermiteGameSeq n c hcb f)
      refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
      have hsq := norm_hermiteGameSeq_sq_le n c hcb f N
      have hsq' : ‖hermiteGameSeq n c f N‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
        simpa [mul_pow] using hsq
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM0 (norm_nonneg f)) hsq')

private theorem tendsto_hermiteGameSeq_apply (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Tendsto (hermiteGameSeq n c f) atTop (𝓝 (hermiteGame n c hcb f)) :=
  tendsto_hermiteGameSeq n c hcb f

/-- The operator norm of `hermiteGame n c hcb` is at most `sSup (Set.range |c|)`. -/
theorem opNorm_hermiteGame_le (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|)) :
    ‖hermiteGame n c hcb‖ ≤ sSup (Set.range fun k ↦ |c k|) :=
  LinearMap.mkContinuous_norm_le _
    ((abs_nonneg (c 0)).trans (le_csSup hcb ⟨0, rfl⟩)) _

private theorem hermiteProj_hermiteProj_of_ne (n : ℕ) {j k : ℕ} (hjk : j ≠ k)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteProj n k (hermiteProj n j f) = 0 := by
  have hsq : ‖hermiteProj n k (hermiteProj n j f)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_hermiteProj_eq_inner_self,
      inner_hermiteProj_eq_zero_of_ne n hjk.symm (hermiteProj n j f) f]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- Applying `hermiteProj n k` to `hermiteGame n c hcb f` extracts `c k • hermiteProj n k f`. -/
@[simp]
theorem hermiteProj_hermiteGame (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|)) (k : ℕ)
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteProj n k (hermiteGame n c hcb f) = c k • hermiteProj n k f := by
  have hlim : Tendsto (fun N ↦ hermiteProj n k (hermiteGameSeq n c f N)) atTop
      (𝓝 (hermiteProj n k (hermiteGame n c hcb f))) :=
    ((hermiteProj n k).continuous.tendsto _).comp (tendsto_hermiteGameSeq_apply n c hcb f)
  have hev : ∀ᶠ N in atTop, hermiteProj n k (hermiteGameSeq n c f N) = c k • hermiteProj n k f := by
    refine eventually_atTop.2 ⟨k + 1, fun N hN ↦ ?_⟩
    rw [hermiteGameSeq, map_sum, Finset.sum_eq_single k]
    · rw [map_smul, hermiteProj_hermiteProj]
    · intro j _ hjk
      rw [map_smul, hermiteProj_hermiteProj_of_ne n hjk, smul_zero]
    · intro hnk
      exact absurd (Finset.mem_range.2 hN) hnk
  exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds

/-- Polarized `HasSum` expansion for `⟪hermiteGame n c hcb f, g⟫`. -/
theorem hasSum_inner_hermiteGame (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    HasSum (fun k : ℕ ↦ c k * ⟪hermiteProj n k f, hermiteProj n k g⟫)
      ⟪hermiteGame n c hcb f, g⟫ := by
  let M := sSup (Set.range fun k ↦ |c k|)
  have hM0 : 0 ≤ M := (abs_nonneg (c 0)).trans (le_csSup hcb ⟨0, rfl⟩)
  have hsumm_norm : Summable (fun k : ℕ ↦
      (M / 2) * (‖hermiteProj n k f‖ ^ 2 + ‖hermiteProj n k g‖ ^ 2)) :=
    ((hasSum_norm_sq_hermiteProj n f).summable.add
      (hasSum_norm_sq_hermiteProj n g).summable).mul_left (M / 2)
  have hsumm : Summable (fun k : ℕ ↦ c k * ⟪hermiteProj n k f, hermiteProj n k g⟫) := by
    refine Summable.of_norm_bounded hsumm_norm fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hc : |c k| ≤ M := le_csSup hcb ⟨k, rfl⟩
    have hin : |⟪hermiteProj n k f, hermiteProj n k g⟫| ≤
        (‖hermiteProj n k f‖ ^ 2 + ‖hermiteProj n k g‖ ^ 2) / 2 := by
      have hcs := abs_real_inner_le_norm (hermiteProj n k f) (hermiteProj n k g)
      nlinarith [sq_nonneg (‖hermiteProj n k f‖ - ‖hermiteProj n k g‖)]
    calc |c k| * |⟪hermiteProj n k f, hermiteProj n k g⟫|
        ≤ M * ((‖hermiteProj n k f‖ ^ 2 + ‖hermiteProj n k g‖ ^ 2) / 2) :=
          mul_le_mul hc hin (abs_nonneg _) hM0
      _ = (M / 2) * (‖hermiteProj n k f‖ ^ 2 + ‖hermiteProj n k g‖ ^ 2) := by ring
  have ht1 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k * ⟪hermiteProj n k f, hermiteProj n k g⟫)
      atTop (𝓝 (∑' k : ℕ, c k * ⟪hermiteProj n k f, hermiteProj n k g⟫)) :=
    hsumm.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N ↦ ⟪hermiteGameSeq n c f N, g⟫) atTop
      (𝓝 ⟪hermiteGame n c hcb f, g⟫) :=
    ((continuous_id.inner continuous_const).continuousAt.tendsto).comp
      (tendsto_hermiteGameSeq_apply n c hcb f)
  have heq : (fun N ↦ ⟪hermiteGameSeq n c f N, g⟫) =
      fun N ↦ ∑ k ∈ Finset.range N, c k * ⟪hermiteProj n k f, hermiteProj n k g⟫ := by
    ext N
    rw [hermiteGameSeq, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, inner_hermiteProj_eq_inner_self]
  rw [heq] at ht2
  rw [tendsto_nhds_unique ht2 ht1]
  exact hsumm.hasSum

/-- Orthogonal precomposition `rotateLp E` commutes with `hermiteGame n c hcb`. -/
theorem hermiteGame_rotateLp (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteGame n c hcb (rotateLp E f) = rotateLp E (hermiteGame n c hcb f) := by
  refine eq_of_forall_hermiteProj_eq fun k ↦ ?_
  rw [hermiteProj_hermiteGame, hermiteProj_rotateLp, hermiteProj_rotateLp,
    hermiteProj_hermiteGame, map_smul]

/-- Indicator coefficient sequence `k ↦ if k = k0 then 1 else 0` recovers `hermiteProj n k0`. -/
theorem hermiteGame_single (n k0 : ℕ)
    (hcb : BddAbove (Set.range fun k : ℕ ↦ |(if k = k0 then (1 : ℝ) else 0)|))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteGame n (fun k : ℕ ↦ if k = k0 then (1 : ℝ) else 0) hcb f = hermiteProj n k0 f := by
  refine eq_of_forall_hermiteProj_eq fun k ↦ ?_
  rw [hermiteProj_hermiteGame]
  by_cases hk : k = k0
  · subst hk
    simp
  · simp [hk, hermiteProj_hermiteProj_of_ne n (Ne.symm hk)]

/-- Constant coefficient sequence `1` recovers the identity operator. -/
theorem hermiteGame_one (n : ℕ)
    (hcb : BddAbove (Set.range fun _ : ℕ ↦ |(1 : ℝ)|))
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteGame n (fun _ : ℕ ↦ (1 : ℝ)) hcb f = f := by
  refine eq_of_forall_hermiteProj_eq fun k ↦ ?_
  rw [hermiteProj_hermiteGame, one_smul]

end HermiteGameConstruction

section InducedOperatorAndStability

private theorem bddAbove_abs_const_add (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|)) (a : ℝ) :
    BddAbove (Set.range fun k ↦ |a + c k|) := by
  rcases hcb with ⟨M, hM⟩
  refine ⟨|a| + M, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (abs_add_le a (c k)).trans (add_le_add_right (hM ⟨k, rfl⟩) _)

/-- Continuous inclusion `Lp ℝ ⊤ (stdGaussian _) →L[ℝ] Lp ℝ 2 (stdGaussian _)` on the
probability measure `stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def lpTopToTwo (n : ℕ) :
    Lp ℝ ⊤ (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent le_top).toLp f
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent le_top),
          Lp.coeFn_add (((Lp.memLp f).mono_exponent le_top).toLp f)
            (((Lp.memLp g).mono_exponent le_top).toLp g),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent le_top),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        change (MemLp.toLp (⇑(f + g)) _ : Lp ℝ 2 _) x =
          ((MemLp.toLp (⇑f) _ + MemLp.toLp (⇑g) _ : Lp ℝ 2 _) x)
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply])
      map_smul' := fun a f ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (a • f)).mono_exponent le_top),
          Lp.coeFn_smul a (((Lp.memLp f).mono_exponent le_top).toLp f),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top),
          Lp.coeFn_smul a f] with x h1 h2 h3 h4
        change (MemLp.toLp (⇑(a • f)) _ : Lp ℝ 2 _) x =
          ((a • MemLp.toLp (⇑f) _ : Lp ℝ 2 _) x)
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]) }
    1
    (fun f ↦ by
      change ‖((Lp.memLp f).mono_exponent le_top).toLp f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le le_top))

@[simp]
theorem coeFn_lpTopToTwo (n : ℕ) (f : Lp ℝ ⊤ (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⇑(lpTopToTwo n f) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top)

/-- Continuous inclusion `Lp ℝ 2 (stdGaussian _) →L[ℝ] Lp ℝ 1 (stdGaussian _)` on the
probability measure `stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def lpTwoToOne (n : ℕ) :
    Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 1 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp
            ((Lp.memLp (f + g)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)),
          Lp.coeFn_add
            (((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f)
            (((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp g),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        change (MemLp.toLp (⇑(f + g)) _ : Lp ℝ 1 _) x =
          ((MemLp.toLp (⇑f) _ + MemLp.toLp (⇑g) _ : Lp ℝ 1 _) x)
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply])
      map_smul' := fun a f ↦ Lp.ext (by
        filter_upwards [MemLp.coeFn_toLp
            ((Lp.memLp (a • f)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)),
          Lp.coeFn_smul a
            (((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)),
          Lp.coeFn_smul a f] with x h1 h2 h3 h4
        change (MemLp.toLp (⇑(a • f)) _ : Lp ℝ 1 _) x =
          ((a • MemLp.toLp (⇑f) _ : Lp ℝ 1 _) x)
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]) }
    1
    (fun f ↦ by
      change ‖((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)))

@[simp]
theorem coeFn_lpTwoToOne (n : ℕ) (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ⇑(lpTwoToOne n f) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- The bounded operator `Lp ℝ ⊤ (stdGaussian _) →L[ℝ] Lp ℝ 1 (stdGaussian _)` induced by a
Hermite projection game `hermiteGame n c hcb`. -/
noncomputable def hermiteGameOp (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|)) :
    Lp ℝ ⊤ (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 1 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (lpTwoToOne n).comp ((hermiteGame n c hcb).comp (lpTopToTwo n))

/-- The `L²` bilinear pairing `val_A(f, g) = ⟪hermiteGame n c hcb f, g⟫` of a Hermite projection
game on `Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def hermiteGameVal (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) : ℝ :=
  ⟪hermiteGame n c hcb f, g⟫

theorem hermiteGameVal_def (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteGameVal n c hcb f g = ⟪hermiteGame n c hcb f, g⟫ :=
  rfl

/-- On bounded measurable functions, `operatorBilin (hermiteGameOp n c hcb) f g` equals
`hermiteGameVal n c hcb` on their `L²` embeddings. -/
theorem operatorBilin_hermiteGameOp_eq_hermiteGameVal (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) {Cf : ℝ} (hfC : ∀ x, |f x| ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hgC : ∀ x, |g x| ≤ Cg) :
    operatorBilin (hermiteGameOp n c hcb) f g hf hfC =
      hermiteGameVal n c hcb (boundedMeasurableToLpTwo n f hf hfC)
        (boundedMeasurableToLpTwo n g hg hgC) := by
  have htop : lpTopToTwo n (boundedMeasurableToLpTop
      (stdGaussian (EuclideanSpace ℝ (Fin n))) f hf hfC) =
      boundedMeasurableToLpTwo n f hf hfC := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpTopToTwo n (boundedMeasurableToLpTop
        (stdGaussian (EuclideanSpace ℝ (Fin n))) f hf hfC),
      coeFn_boundedMeasurableToLpTop f hf hfC,
      coeFn_boundedMeasurableToLpTwo n f hf hfC] with x h1 h2 h3
    rw [h1, h2, h3]
  rw [operatorBilin_def, hermiteGameOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, htop, hermiteGameVal_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpTwoToOne n
      (hermiteGame n c hcb (boundedMeasurableToLpTwo n f hf hfC)),
    coeFn_boundedMeasurableToLpTwo n g hg hgC] with x h1 h2
  have h1' : (lpTwoToOne n (hermiteGame n c hcb (boundedMeasurableToLpTwo n f hf hfC))) x =
      (hermiteGame n c hcb (boundedMeasurableToLpTwo n f hf hfC)) x := h1
  have h2' : (boundedMeasurableToLpTwo n g hg hgC) x = g x := h2
  rw [h1', h2']
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

/-- `rotateLp E` acts on `boundedMeasurableToLpTwo` by precomposition. -/
theorem rotateLp_boundedMeasurableToLpTwo (n : ℕ)
    (E : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    rotateLp E (boundedMeasurableToLpTwo n f hf hC) =
      boundedMeasurableToLpTwo n (f ∘ E) (hf.comp E.continuous.measurable)
        (fun x ↦ hC (E x)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_rotateLp E (boundedMeasurableToLpTwo n f hf hC),
    (measurePreserving_stdGaussian_equiv E).quasiMeasurePreserving.ae_eq_comp
      (coeFn_boundedMeasurableToLpTwo n f hf hC),
    coeFn_boundedMeasurableToLpTwo n (f ∘ E) (hf.comp E.continuous.measurable)
      (fun x ↦ hC (E x))] with x h1 h2 h3
  have h1' : (rotateLp E (boundedMeasurableToLpTwo n f hf hC)) x =
      (boundedMeasurableToLpTwo n f hf hC) (E x) := h1
  have h2' : (boundedMeasurableToLpTwo n f hf hC) (E x) = f (E x) := h2
  have h3' : (boundedMeasurableToLpTwo n (f ∘ E) (hf.comp E.continuous.measurable)
      (fun x ↦ hC (E x))) x = f (E x) := h3
  exact (h1'.trans h2').trans h3'.symm

/-- **Lemma**: For any Hermite projection game `A` and any
orthogonal matrix `T: Matrix.orthogonalGroup (Fin n) ℝ`, `val_A(f ∘ T, g ∘ T) = val_A(f, g)`. -/
theorem hermiteGameVal_comp_orthogonal (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (T : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteGameVal n c hcb (rotateLp (orthogonalToLinearIsometryEquiv T) f)
        (rotateLp (orthogonalToLinearIsometryEquiv T) g) =
      hermiteGameVal n c hcb f g := by
  rw [hermiteGameVal, hermiteGame_rotateLp,
    (rotateLp (orthogonalToLinearIsometryEquiv T)).inner_map_map, hermiteGameVal]

/-- Function-level rotation invariance of `hermiteGameVal` for bounded measurable functions. -/
theorem hermiteGameVal_comp_orthogonal_fn (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    (T : Matrix.orthogonalGroup (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) {Cf : ℝ} (hfC : ∀ x, |f x| ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hgC : ∀ x, |g x| ≤ Cg) :
    hermiteGameVal n c hcb
        (boundedMeasurableToLpTwo n (f ∘ orthogonalToLinearIsometryEquiv T)
          (hf.comp (orthogonalToLinearIsometryEquiv T).continuous.measurable)
          (fun x ↦ hfC (orthogonalToLinearIsometryEquiv T x)))
        (boundedMeasurableToLpTwo n (g ∘ orthogonalToLinearIsometryEquiv T)
          (hg.comp (orthogonalToLinearIsometryEquiv T).continuous.measurable)
          (fun x ↦ hgC (orthogonalToLinearIsometryEquiv T x))) =
      hermiteGameVal n c hcb (boundedMeasurableToLpTwo n f hf hfC)
        (boundedMeasurableToLpTwo n g hg hgC) := by
  rw [← rotateLp_boundedMeasurableToLpTwo, ← rotateLp_boundedMeasurableToLpTwo]
  exact hermiteGameVal_comp_orthogonal n c hcb T _ _

/-- **Lemma**: For any Hermite projection game `A` and
`f, ftilde, g ∈ L²(stdGaussian)` with `‖g‖ ≤ 1`,
`|val_A(f, g) - val_A(ftilde, g)| ≤ ‖A‖ * ‖f - ftilde‖`. -/
theorem abs_hermiteGameVal_sub_le (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|))
    {f ftilde g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))} (hg : ‖g‖ ≤ 1) :
    |hermiteGameVal n c hcb f g - hermiteGameVal n c hcb ftilde g| ≤
      ‖hermiteGame n c hcb‖ * ‖f - ftilde‖ := by
  rw [hermiteGameVal, hermiteGameVal, ← inner_sub_left, ← map_sub, real_inner_comm]
  refine (abs_real_inner_le_norm g (hermiteGame n c hcb (f - ftilde))).trans ?_
  calc ‖g‖ * ‖hermiteGame n c hcb (f - ftilde)‖
      ≤ 1 * ‖hermiteGame n c hcb (f - ftilde)‖ :=
        mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ ≤ ‖hermiteGame n c hcb‖ * ‖f - ftilde‖ := by
        rw [one_mul]
        exact (hermiteGame n c hcb).le_opNorm _

/-- Any function bounded in absolute value by `1` has `L²(stdGaussian)` norm at most `1`. -/
theorem norm_boundedMeasurableToLpTwo_le_one (n : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    ‖boundedMeasurableToLpTwo n g hg hg1‖ ≤ 1 := by
  rw [boundedMeasurableToLpTwo_def, Lp.norm_toLp]
  have hle : eLpNorm g 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n)) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal 1 :=
    eLpNorm_le_of_ae_bound hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg1 x)
  have huniv : ((stdGaussian (EuclideanSpace ℝ (Fin n))) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ =
      (1 : ℝ≥0∞) := by
    simp [measure_univ]
  rw [huniv, one_mul] at hle
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one hle

/-- Inner product stability for degree-`k` Hermite projectors `Π_k`. -/
theorem abs_inner_hermiteProj_sub_le (n k : ℕ)
    {f ftilde g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))} (hg : ‖g‖ ≤ 1) :
    |⟪hermiteProj n k f, g⟫ - ⟪hermiteProj n k ftilde, g⟫| ≤ ‖f - ftilde‖ := by
  rw [← inner_sub_left, ← map_sub, real_inner_comm]
  refine (abs_real_inner_le_norm g (hermiteProj n k (f - ftilde))).trans ?_
  calc ‖g‖ * ‖hermiteProj n k (f - ftilde)‖
      ≤ 1 * ‖hermiteProj n k (f - ftilde)‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ ≤ ‖f - ftilde‖ := by
        rw [one_mul]
        exact norm_hermiteProj_le n k _

end InducedOperatorAndStability

end ProbabilityTheory
