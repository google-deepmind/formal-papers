module

public import PaperLib.Analysis.BanachLocalTheory.Injective.HyperplaneProjection

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Closed Hyperplanes in $\ell_\infty(\mathbb{N}, \mathbb{K})$ with Unattained Projection Constants

This module constructs explicit closed hyperplanes $Y_0 = \ker f \subseteq \ell_\infty(\mathbb{N},
\mathbb{K})$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) whose relative projection constant
equals any prescribed value $\alpha \in (1, 2]$ yet is never attained by any bounded linear
retraction onto $Y_0$, established under standard Lean axioms:
- **Isbell–Semadeni ($\alpha = 2$):** $\varphi = \frac{1}{2}(L - \delta_U)$ from a Cesàro
  ultrafilter mean $L$ and an ultrafilter $U$ extending the $L$-density-$1$ filter gives a singular
  unit-norm functional not attaining its norm on the unit ball, so $\ker \varphi$ has unattained
  relative projection constant $2$.
- **Kania–Lewicki ($\alpha \in (1, 2)$):** combining an explicit positive $\ell_1$-sequence $g$
  with a balanced ultrafilter difference $\varphi$ yields $f = \iota g + \varphi$ of norm $1$ whose
  kernel $\ker f$ has unattained relative projection constant $\alpha$, giving
  $(\alpha^+)$-injective non-$\alpha$-injective hyperplanes in $\ell_\infty(\mathbb{N}, \mathbb{K})$
  for all $\alpha \in (1, 2]$.

## Main declarations

- `lp.indicatorLp`, `lp.ultrafilterEvalDual`, `lp.cesaroUltrafilterDual`, `lp.densityOneFilter`,
  `lp.isbellSemadeniFunctional`, `NormedSpace.exists_closed_hyperplane_lp_infty_two_not_attained`.
- `NormedSpace.exists_closed_hyperplane_lp_infty_relativeProjectionConstant_not_attained`,
  `NormedSpace.exists_closed_hyperplane_lp_infty_isBanachPlusInjective_not_isBanachInjective`.

## References

* Tomasz Kania, Grzegorz Lewicki, *$(λ^+)$-injective Banach spaces*, arXiv:2603.09710 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal

universe u

namespace lp

/-- Indicator sequence `1_A ∈ ℓ_∞(ℕ, 𝕜)` for a subset `A : Set ℕ`. -/
noncomputable def indicatorLp (𝕜 : Type u) [RCLike 𝕜] (A : Set ℕ) : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  ⟨fun n ↦ by classical exact if n ∈ A then 1 else 0,
    lp.memℓp_infty_of_forall_le 1 fun n ↦ by
      classical
      split_ifs <;> simp⟩

/-- Defining formula for `lp.indicatorLp`. -/
theorem indicatorLp_def (𝕜 : Type u) [RCLike 𝕜] (A : Set ℕ) :
    indicatorLp 𝕜 A = ⟨fun n ↦ by classical exact if n ∈ A then 1 else 0,
      lp.memℓp_infty_of_forall_le 1 fun n ↦ by
        classical
        split_ifs <;> simp⟩ := (rfl)

/-- Coordinate evaluation of `lp.indicatorLp`. -/
@[simp, grind =]
theorem indicatorLp_apply {𝕜 : Type u} [RCLike 𝕜] (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    indicatorLp 𝕜 A n = if n ∈ A then 1 else 0 := by
  rw [indicatorLp_def]
  split_ifs with h <;> simp [h]

/-- Norm bound `‖indicatorLp 𝕜 A‖ ≤ 1`. -/
theorem norm_indicatorLp_le {𝕜 : Type u} [RCLike 𝕜] (A : Set ℕ) : ‖indicatorLp 𝕜 A‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
  classical
  rw [indicatorLp_apply]
  split_ifs <;> simp

/-- Ultrafilter limit of a bounded sequence `b : ℕ → 𝕜` bounded by `R ≥ 0` along `F`. -/
private theorem tendsto_ultrafilter_of_bounded {𝕜 : Type u} [RCLike 𝕜] {b : ℕ → 𝕜} {R : ℝ}
    (hb : ∀ n : ℕ, ‖b n‖ ≤ R) (F : Ultrafilter ℕ) :
    Tendsto b (F : Filter ℕ) (𝓝 ((F.map b).lim)) := by
  have hmem : Metric.closedBall (0 : 𝕜) R ∈ (F.map b) :=
    Ultrafilter.mem_map.2 (Filter.Eventually.of_forall fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hb n)
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨L, _, hL⟩ := (isCompact_closedBall (0 : 𝕜) R).ultrafilter_le_nhds' (F.map b) hmem
  exact le_nhds_lim ⟨L, hL⟩

private theorem ultrafilter_lim_eq_of_bounded {𝕜 : Type u} [RCLike 𝕜] {b : ℕ → 𝕜} {R : ℝ}
    (hb : ∀ n : ℕ, ‖b n‖ ≤ R) {F : Ultrafilter ℕ} {L : 𝕜}
    (hL : Tendsto b (F : Filter ℕ) (𝓝 L)) : (F.map b).lim = L :=
  tendsto_nhds_unique (tendsto_ultrafilter_of_bounded hb F) hL

/-- Continuous linear functional `x ↦ (F.map fun n ↦ x n).lim` on `ℓ_∞(ℕ, 𝕜)` attached to an
ultrafilter `F : Ultrafilter ℕ`. -/
noncomputable def ultrafilterEvalDual (𝕜 : Type u) [RCLike 𝕜] (F : Ultrafilter ℕ) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (F.map (fun n ↦ x n)).lim
      map_add' := fun x y ↦ by
        have hx := tendsto_ultrafilter_of_bounded
          (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x n) F
        have hy := tendsto_ultrafilter_of_bounded
          (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero y n) F
        have hxy : Tendsto (fun n ↦ (x + y) n) (F : Filter ℕ)
            (𝓝 ((F.map fun n ↦ x n).lim + (F.map fun n ↦ y n).lim)) := by
          simpa [FunLike.coe_add, Pi.add_apply] using hx.add hy
        exact ultrafilter_lim_eq_of_bounded
          (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (x + y) n) hxy
      map_smul' := fun c x ↦ by
        have hx := tendsto_ultrafilter_of_bounded
          (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x n) F
        have hcx : Tendsto (fun n ↦ (c • x) n) (F : Filter ℕ)
            (𝓝 (c * (F.map fun n ↦ x n).lim)) := by
          simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using tendsto_const_nhds.mul hx
        rw [RingHom.id_apply, smul_eq_mul]
        exact ultrafilter_lim_eq_of_bounded
          (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (c • x) n) hcx }
    1
    (fun x ↦ by
      rw [one_mul]
      have hx := tendsto_ultrafilter_of_bounded
        (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x n) F
      exact le_of_tendsto hx.norm
        (Filter.Eventually.of_forall fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x n))

private noncomputable def cesaroSeq {𝕜 : Type u} [RCLike 𝕜]
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) : 𝕜 :=
  (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) * ∑ j ∈ Finset.range (n + 1), x j

private theorem norm_cesaroSeq_le {𝕜 : Type u} [RCLike 𝕜]
    (x : lp (fun _ : ℕ ↦ 𝕜) ∞) (n : ℕ) : ‖cesaroSeq x n‖ ≤ ‖x‖ := by
  unfold cesaroSeq
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
  have hsum : ‖∑ j ∈ Finset.range (n + 1), x j‖ ≤ (n + 1 : ℝ) * ‖x‖ := by
    calc ‖∑ j ∈ Finset.range (n + 1), x j‖
        ≤ ∑ j ∈ Finset.range (n + 1), ‖x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), ‖x‖ :=
          Finset.sum_le_sum fun j _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x j
      _ = (n + 1 : ℝ) * ‖x‖ := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (n + 1 : ℝ)⁻¹ * ‖∑ j ∈ Finset.range (n + 1), x j‖
      ≤ (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
    _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Cesàro ultrafilter mean `x ↦ W-lim (1/(n+1)) ∑_{j ≤ n} x_j` on `ℓ_∞(ℕ, 𝕜)`. -/
noncomputable def cesaroUltrafilterDual (𝕜 : Type u) [RCLike 𝕜] (W : Ultrafilter ℕ) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (W.map (cesaroSeq x)).lim
      map_add' := fun x y ↦ by
        have hx := tendsto_ultrafilter_of_bounded (norm_cesaroSeq_le x) W
        have hy := tendsto_ultrafilter_of_bounded (norm_cesaroSeq_le y) W
        have hseq : cesaroSeq (x + y) = fun n ↦ cesaroSeq x n + cesaroSeq y n := by
          ext n
          simp only [cesaroSeq, FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]
        have hxy : Tendsto (cesaroSeq (x + y)) (W : Filter ℕ)
            (𝓝 ((W.map (cesaroSeq x)).lim + (W.map (cesaroSeq y)).lim)) := by
          rw [hseq]; exact hx.add hy
        exact ultrafilter_lim_eq_of_bounded (norm_cesaroSeq_le (x + y)) hxy
      map_smul' := fun c x ↦ by
        have hx := tendsto_ultrafilter_of_bounded (norm_cesaroSeq_le x) W
        have hseq : cesaroSeq (c • x) = fun n ↦ c * cesaroSeq x n := by
          ext n
          simp only [cesaroSeq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          ring
        have hcx : Tendsto (cesaroSeq (c • x)) (W : Filter ℕ)
            (𝓝 (c * (W.map (cesaroSeq x)).lim)) := by
          rw [hseq]; exact tendsto_const_nhds.mul hx
        rw [RingHom.id_apply, smul_eq_mul]
        exact ultrafilter_lim_eq_of_bounded (norm_cesaroSeq_le (c • x)) hcx }
    1
    (fun x ↦ by
      rw [one_mul]
      have hx := tendsto_ultrafilter_of_bounded (norm_cesaroSeq_le x) W
      exact le_of_tendsto hx.norm (Filter.Eventually.of_forall (norm_cesaroSeq_le x)))

section UltrafilterDualProps

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Defining formula for `lp.ultrafilterEvalDual`. -/
theorem ultrafilterEvalDual_def (F : Ultrafilter ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    ultrafilterEvalDual 𝕜 F x = (F.map (fun n ↦ x n)).lim :=
  (rfl)

private theorem ultrafilterEvalDual_tendsto (F : Ultrafilter ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    Tendsto (fun n ↦ x n) (F : Filter ℕ) (𝓝 (ultrafilterEvalDual 𝕜 F x)) :=
  tendsto_ultrafilter_of_bounded (fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x n) F

/-- If `F` is a nonprincipal ultrafilter (`↑F ≤ cofinite`), then `lp.ultrafilterEvalDual 𝕜 F` is
singular. -/
theorem isSingularFunctional_ultrafilterEvalDual {F : Ultrafilter ℕ}
    (hF : (F : Filter ℕ) ≤ Filter.cofinite) :
    IsSingularFunctional (ultrafilterEvalDual 𝕜 F) := by
  rw [isSingularFunctional_iff]
  intro k
  have hev : ∀ᶠ n in (F : Filter ℕ), stdUnitVec 𝕜 k n = 0 :=
    Filter.mem_of_superset (hF (Set.finite_singleton k).compl_mem_cofinite) fun n hn ↦
      stdUnitVec_apply_ne (by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hn)
  exact tendsto_nhds_unique (ultrafilterEvalDual_tendsto F (stdUnitVec 𝕜 k))
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Evaluation of `lp.ultrafilterEvalDual 𝕜 F` on the constant sequence `1`. -/
theorem ultrafilterEvalDual_one (F : Ultrafilter ℕ) :
    ultrafilterEvalDual 𝕜 F (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) = 1 :=
  tendsto_nhds_unique (ultrafilterEvalDual_tendsto F 1) tendsto_const_nhds

/-- Exact operator norm `‖ultrafilterEvalDual 𝕜 F‖ = 1`. -/
@[simp, grind =]
theorem norm_ultrafilterEvalDual (F : Ultrafilter ℕ) : ‖ultrafilterEvalDual 𝕜 F‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 : ‖(1 : lp (fun _ : ℕ ↦ 𝕜) ∞)‖ ≤ 1 :=
    lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp
  have hle := (ultrafilterEvalDual 𝕜 F).le_opNorm 1
  rw [ultrafilterEvalDual_one, norm_one] at hle
  linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (ultrafilterEvalDual 𝕜 F))]

/-- If `A ∈ F`, then `ultrafilterEvalDual 𝕜 F (indicatorLp 𝕜 A) = 1`. -/
theorem ultrafilterEvalDual_indicator_of_mem {F : Ultrafilter ℕ} {A : Set ℕ} (hA : A ∈ F) :
    ultrafilterEvalDual 𝕜 F (indicatorLp 𝕜 A) = 1 := by
  classical
  have hev : ∀ᶠ n in (F : Filter ℕ), indicatorLp 𝕜 A n = 1 :=
    Filter.mem_of_superset hA fun n hn ↦ by simp [indicatorLp_apply, hn]
  exact tendsto_nhds_unique (ultrafilterEvalDual_tendsto F (indicatorLp 𝕜 A))
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- If `A ∉ F`, then `ultrafilterEvalDual 𝕜 F (indicatorLp 𝕜 A) = 0`. -/
theorem ultrafilterEvalDual_indicator_of_notMem {F : Ultrafilter ℕ} {A : Set ℕ} (hA : A ∉ F) :
    ultrafilterEvalDual 𝕜 F (indicatorLp 𝕜 A) = 0 := by
  classical
  have hev : ∀ᶠ n in (F : Filter ℕ), indicatorLp 𝕜 A n = 0 :=
    Filter.mem_of_superset (F.compl_mem_iff_notMem.2 hA) fun n hn ↦ by
      have hnA : n ∉ A := by simpa using hn
      simp [indicatorLp_apply, hnA]
  exact tendsto_nhds_unique (ultrafilterEvalDual_tendsto F (indicatorLp 𝕜 A))
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Real part compatibility of `ultrafilterEvalDual`: `re (δ_F x) = (F.map (re ∘ x)).lim`. -/
theorem re_ultrafilterEvalDual (F : Ultrafilter ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    RCLike.re (ultrafilterEvalDual 𝕜 F x) = (F.map fun n ↦ RCLike.re (x n)).lim :=
  tendsto_nhds_unique ((RCLike.continuous_re.tendsto _).comp (ultrafilterEvalDual_tendsto F x))
    (tendsto_ultrafilter_of_bounded (fun n ↦
      (RCLike.abs_re_le_norm (x n)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x n)) F)

/-- Defining formula for `lp.cesaroUltrafilterDual`. -/
theorem cesaroUltrafilterDual_def (W : Ultrafilter ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    cesaroUltrafilterDual 𝕜 W x =
      (W.map fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : 𝕜) * ∑ j ∈ Finset.range (n + 1), x j).lim := (rfl)

private theorem cesaroUltrafilterDual_tendsto (W : Ultrafilter ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    Tendsto (cesaroSeq x) (W : Filter ℕ) (𝓝 (cesaroUltrafilterDual 𝕜 W x)) :=
  tendsto_ultrafilter_of_bounded (norm_cesaroSeq_le x) W

/-- If `W` is a nonprincipal ultrafilter (`↑W ≤ cofinite`), then `cesaroUltrafilterDual 𝕜 W` is
singular. -/
theorem isSingularFunctional_cesaroUltrafilterDual {W : Ultrafilter ℕ}
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    IsSingularFunctional (cesaroUltrafilterDual 𝕜 W) := by
  rw [isSingularFunctional_iff]
  intro k
  have htend_atTop : Tendsto (cesaroSeq (stdUnitVec 𝕜 k)) atTop (𝓝 (0 : 𝕜)) := by
    have hbd : ∀ᶠ n in atTop, ‖cesaroSeq (stdUnitVec 𝕜 k) n‖ ≤ (n + 1 : ℝ)⁻¹ := by
      refine eventually_atTop.2 ⟨k, fun n hn ↦ ?_⟩
      have hsum : ∑ j ∈ Finset.range (n + 1), stdUnitVec 𝕜 k j = 1 :=
        (Finset.sum_eq_single (f := fun j ↦ (stdUnitVec 𝕜 k j : 𝕜)) k
          (fun _ _ hjk ↦ stdUnitVec_apply_ne hjk)
          (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) h)).trans
          (stdUnitVec_apply_self (𝕜 := 𝕜) k)
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      unfold cesaroSeq
      rw [hsum, mul_one, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      have hseq : (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
        ext n; rw [one_div]
      rw [hseq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbd)
  have hle_atTop : (W : Filter ℕ) ≤ atTop := hW.trans (Nat.cofinite_eq_atTop ▸ le_rfl)
  exact tendsto_nhds_unique (cesaroUltrafilterDual_tendsto W (stdUnitVec 𝕜 k))
    (htend_atTop.mono_left hle_atTop)

/-- Evaluation of `lp.cesaroUltrafilterDual 𝕜 W` on the constant sequence `1`. -/
theorem cesaroUltrafilterDual_one (W : Ultrafilter ℕ) :
    cesaroUltrafilterDual 𝕜 W (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) = 1 := by
  have hseq : cesaroSeq (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) = fun _ ↦ (1 : 𝕜) := by
    ext n
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hsum : ∑ _j ∈ Finset.range (n + 1), (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) _j =
        (((n + 1 : ℝ) : 𝕜)) := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [cesaroSeq, hsum]
    rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hn_pos.ne', RCLike.ofReal_one]
  exact tendsto_nhds_unique (cesaroUltrafilterDual_tendsto W 1) (hseq ▸ tendsto_const_nhds)

/-- Exact operator norm `‖cesaroUltrafilterDual 𝕜 W‖ = 1`. -/
@[simp, grind =]
theorem norm_cesaroUltrafilterDual (W : Ultrafilter ℕ) : ‖cesaroUltrafilterDual 𝕜 W‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 : ‖(1 : lp (fun _ : ℕ ↦ 𝕜) ∞)‖ ≤ 1 :=
    lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp
  have hle := (cesaroUltrafilterDual 𝕜 W).le_opNorm 1
  rw [cesaroUltrafilterDual_one, norm_one] at hle
  linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (cesaroUltrafilterDual 𝕜 W))]

/-- Upper real-part bound for `cesaroUltrafilterDual 𝕜 W` when `∀ n, re (x n) ≤ b`. -/
theorem re_cesaroUltrafilterDual_le {W : Ultrafilter ℕ} {x : lp (fun _ : ℕ ↦ 𝕜) ∞} {b : ℝ}
    (hb : ∀ n : ℕ, RCLike.re (x n) ≤ b) :
    RCLike.re (cesaroUltrafilterDual 𝕜 W x) ≤ b := by
  have hre : Tendsto (fun n ↦ RCLike.re (cesaroSeq x n)) (W : Filter ℕ)
      (𝓝 (RCLike.re (cesaroUltrafilterDual 𝕜 W x))) :=
    (RCLike.continuous_re.tendsto _).comp (cesaroUltrafilterDual_tendsto W x)
  refine le_of_tendsto hre (Filter.Eventually.of_forall fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hsum : ∑ j ∈ Finset.range (n + 1), RCLike.re (x j) ≤ (n + 1 : ℝ) * b :=
    (Finset.sum_le_sum fun j _ ↦ hb j).trans_eq
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hces_re : RCLike.re (cesaroSeq x n) =
      (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), RCLike.re (x j) := by
    simp only [cesaroSeq, RCLike.re_ofReal_mul, map_sum]
  rw [hces_re]
  calc (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), RCLike.re (x j)
      ≤ (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * b) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
    _ = b := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Lower real-part bound for `cesaroUltrafilterDual 𝕜 W` when `∀ n, a ≤ re (x n)`. -/
theorem le_re_cesaroUltrafilterDual {W : Ultrafilter ℕ} {x : lp (fun _ : ℕ ↦ 𝕜) ∞} {a : ℝ}
    (ha : ∀ n : ℕ, a ≤ RCLike.re (x n)) :
    a ≤ RCLike.re (cesaroUltrafilterDual 𝕜 W x) := by
  have hle := re_cesaroUltrafilterDual_le (W := W) (x := -x) (b := -a) fun n ↦ by
    simpa [FunLike.coe_neg, Pi.neg_apply, map_neg] using neg_le_neg (ha n)
  simpa [map_neg, neg_le_neg_iff] using hle

/-- Monotonicity of `re (cesaroUltrafilterDual 𝕜 W ·)` under pointwise real-part order. -/
theorem re_cesaroUltrafilterDual_mono {W : Ultrafilter ℕ} {x y : lp (fun _ : ℕ ↦ 𝕜) ∞}
    (hxy : ∀ n : ℕ, RCLike.re (x n) ≤ RCLike.re (y n)) :
    RCLike.re (cesaroUltrafilterDual 𝕜 W x) ≤ RCLike.re (cesaroUltrafilterDual 𝕜 W y) := by
  have h := le_re_cesaroUltrafilterDual (W := W) (x := y - x) (a := 0) fun n ↦ by
    simpa [FunLike.coe_sub, Pi.sub_apply, map_sub] using sub_nonneg.2 (hxy n)
  simpa [map_sub, sub_nonneg] using h

/-- Value of `cesaroUltrafilterDual 𝕜 W` on `indicatorLp` of a cofinite set is `1`. -/
theorem cesaroUltrafilterDual_indicator_of_cofinite {W : Ultrafilter ℕ}
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) {A : Set ℕ} (hA : A ∈ Filter.cofinite) :
    cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) = 1 := by
  have hc : Aᶜ.Finite := Filter.mem_cofinite.1 hA
  have h1 : cesaroUltrafilterDual 𝕜 W (1 - indicatorLp 𝕜 A) = 0 := by
    refine (isSingularFunctional_cesaroUltrafilterDual hW).eq_zero_of_finite_support
      (s := hc.toFinset) fun k hk ↦ ?_
    have hkA : k ∈ A := by by_contra hnot; exact hk (hc.mem_toFinset.2 hnot)
    classical
    change (1 : 𝕜) - indicatorLp 𝕜 A k = 0; simp [indicatorLp_apply, hkA]
  rw [map_sub, cesaroUltrafilterDual_one, sub_eq_zero] at h1; exact h1.symm

/-- Value of `cesaroUltrafilterDual 𝕜 W` on `indicatorLp` of a finite set is `0`. -/
theorem cesaroUltrafilterDual_indicator_of_finite {W : Ultrafilter ℕ}
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) {A : Set ℕ} (hA : A.Finite) :
    cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) = 0 := by
  refine (isSingularFunctional_cesaroUltrafilterDual hW).eq_zero_of_finite_support
    (s := hA.toFinset) fun k hk ↦ ?_
  have hkA : k ∉ A := fun hmem ↦ hk (hA.mem_toFinset.2 hmem)
  classical
  simp [indicatorLp_apply, hkA]

/-- Value of `cesaroUltrafilterDual 𝕜 W` on `indicatorLp` of a complement `Aᶜ`. -/
theorem cesaroUltrafilterDual_indicator_compl (W : Ultrafilter ℕ) (A : Set ℕ) :
    cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 Aᶜ) =
      1 - cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) := by
  have hadd : indicatorLp 𝕜 A + indicatorLp 𝕜 Aᶜ = (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) := by
    ext n
    classical
    by_cases hn : n ∈ A <;> simp [indicatorLp_apply, hn]
  have hmap := congrArg (cesaroUltrafilterDual 𝕜 W) hadd
  rw [map_add, cesaroUltrafilterDual_one] at hmap; exact eq_sub_of_add_eq' hmap

/-- Real-valuedness of `cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)` in `[0, 1]`. -/
theorem cesaroUltrafilterDual_indicator_eq_ofReal (W : Ultrafilter ℕ) (A : Set ℕ) :
    cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) =
      ((RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)) : ℝ) : 𝕜) ∧
    0 ≤ RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)) ∧
    RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)) ≤ 1 := by
  have hreal : ∀ n : ℕ, RCLike.im (cesaroSeq (indicatorLp 𝕜 A) n) = 0 := fun n ↦ by
    classical
    simp [cesaroSeq]
  have him_tend : Tendsto (fun n ↦ RCLike.im (cesaroSeq (indicatorLp 𝕜 A) n)) (W : Filter ℕ)
      (𝓝 (RCLike.im (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)))) :=
    (RCLike.continuous_im.tendsto _).comp (cesaroUltrafilterDual_tendsto W (indicatorLp 𝕜 A))
  have him0 : RCLike.im (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)) = 0 :=
    tendsto_nhds_unique him_tend
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ (hreal n).symm))
  refine ⟨?_, ?_, ?_⟩
  · have hre_im := RCLike.re_add_im (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A))
    rw [him0, RCLike.ofReal_zero, zero_mul, add_zero] at hre_im; exact hre_im.symm
  · refine le_re_cesaroUltrafilterDual fun n ↦ ?_
    classical
    rw [indicatorLp_apply]; split_ifs <;> simp
  · refine re_cesaroUltrafilterDual_le fun n ↦ ?_
    classical
    rw [indicatorLp_apply]; split_ifs <;> simp

end UltrafilterDualProps

/-- Filter of subsets `A ⊆ ℕ` of `L`-density `1`, where `L = cesaroUltrafilterDual 𝕜 W`. -/
def densityOneFilter (𝕜 : Type u) [RCLike 𝕜] (W : Ultrafilter ℕ) : Filter ℕ where
  sets := {A : Set ℕ | cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) = 1}
  univ_sets := by
    change cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 Set.univ) = 1
    have huniv : indicatorLp 𝕜 (Set.univ : Set ℕ) = (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) := by
      ext n
      classical
      simp [indicatorLp_apply]
    rw [huniv, cesaroUltrafilterDual_one]
  sets_of_superset {A B} hA hAB := by
    change cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 B) = 1
    have h1 := (cesaroUltrafilterDual_indicator_eq_ofReal (𝕜 := 𝕜) W B).1
    have hle1 := (cesaroUltrafilterDual_indicator_eq_ofReal (𝕜 := 𝕜) W B).2.2
    have hmono : RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)) ≤
        RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 B)) := by
      refine re_cesaroUltrafilterDual_mono fun n ↦ ?_
      classical
      by_cases ha : n ∈ A
      · simp [indicatorLp_apply, ha, hAB ha]
      · by_cases hb : n ∈ B <;> simp [indicatorLp_apply, ha, hb]
    have hA_re : RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)) = 1 := by
      change cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) = 1 at hA; rw [hA, RCLike.one_re]
    rw [h1, le_antisymm hle1 (hA_re ▸ hmono), RCLike.ofReal_one]
  inter_sets {A B} hA hB := by
    change cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 (A ∩ B)) = 1
    change cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) = 1 at hA
    change cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 B) = 1 at hB
    have hid : indicatorLp 𝕜 A + indicatorLp 𝕜 B =
        indicatorLp 𝕜 (A ∪ B) + indicatorLp 𝕜 (A ∩ B) := by
      ext n; classical
      by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> simp [indicatorLp_apply, ha, hb]
    have hmap := congrArg (cesaroUltrafilterDual 𝕜 W) hid
    rw [map_add, map_add, hA, hB] at hmap
    have hU_re : RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 (A ∪ B))) ≤ 1 :=
      (cesaroUltrafilterDual_indicator_eq_ofReal (𝕜 := 𝕜) W (A ∪ B)).2.2
    have hU_eq : cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 (A ∪ B)) = 1 := by
      have hU_mono : RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A)) ≤
          RCLike.re (cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 (A ∪ B))) := by
        refine re_cesaroUltrafilterDual_mono fun n ↦ ?_
        classical
        by_cases ha : n ∈ A
        · simp [indicatorLp_apply, ha]
        · by_cases hb : n ∈ B <;> simp [indicatorLp_apply, ha, hb]
      rw [hA, RCLike.one_re] at hU_mono
      rw [(cesaroUltrafilterDual_indicator_eq_ofReal (𝕜 := 𝕜) W (A ∪ B)).1,
        le_antisymm hU_re hU_mono, RCLike.ofReal_one]
    rw [hU_eq] at hmap; exact eq_of_sub_eq_zero (by linear_combination -hmap)

/-- Defining formula for `lp.densityOneFilter` sets. -/
theorem densityOneFilter_def (𝕜 : Type u) [RCLike 𝕜] (W : Ultrafilter ℕ) :
    (densityOneFilter 𝕜 W).sets =
      {A : Set ℕ | cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) = 1} := (rfl)

section DensityOneAndIsbell

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Defining formula for membership in `lp.densityOneFilter`. -/
theorem mem_densityOneFilter_iff (W : Ultrafilter ℕ) (A : Set ℕ) :
    A ∈ densityOneFilter 𝕜 W ↔ cesaroUltrafilterDual 𝕜 W (indicatorLp 𝕜 A) = 1 := Iff.rfl

/-- `densityOneFilter 𝕜 W` is proper (`NeBot`) whenever `↑W ≤ cofinite`. -/
theorem densityOneFilter_neBot {W : Ultrafilter ℕ} (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    (densityOneFilter 𝕜 W).NeBot := by
  refine Filter.neBot_iff.2 fun hbot ↦ ?_
  have hemp : (∅ : Set ℕ) ∈ densityOneFilter 𝕜 W := Filter.empty_mem_iff_bot.2 hbot
  rw [mem_densityOneFilter_iff, cesaroUltrafilterDual_indicator_of_finite hW Set.finite_empty]
    at hemp
  exact zero_ne_one hemp

/-- Every cofinite subset of `ℕ` belongs to `densityOneFilter 𝕜 W`, so
`densityOneFilter 𝕜 W ≤ Filter.cofinite`. -/
theorem densityOneFilter_le_cofinite {W : Ultrafilter ℕ}
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) : densityOneFilter 𝕜 W ≤ Filter.cofinite :=
  fun _ hA ↦ cesaroUltrafilterDual_indicator_of_cofinite hW hA

end DensityOneAndIsbell

/-- The **Isbell–Semadeni functional** `φ = (1/2) • L - (1/2) • δ_U`, where
`L = cesaroUltrafilterDual 𝕜 W` and `U = Ultrafilter.of (densityOneFilter 𝕜 W)`. -/
noncomputable def isbellSemadeniFunctional (𝕜 : Type u) [RCLike 𝕜] (W : Ultrafilter ℕ)
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  let _ : (densityOneFilter 𝕜 W).NeBot := densityOneFilter_neBot hW
  let U : Ultrafilter ℕ := Ultrafilter.of (densityOneFilter 𝕜 W)
  (((2 : ℝ)⁻¹ : ℝ) : 𝕜) • cesaroUltrafilterDual 𝕜 W -
    (((2 : ℝ)⁻¹ : ℝ) : 𝕜) • ultrafilterEvalDual 𝕜 U

section IsbellProperties

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Defining formula for `lp.isbellSemadeniFunctional`. -/
theorem isbellSemadeniFunctional_def (W : Ultrafilter ℕ)
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    let _ : (densityOneFilter 𝕜 W).NeBot := densityOneFilter_neBot hW
    isbellSemadeniFunctional 𝕜 W hW =
      (((2 : ℝ)⁻¹ : ℝ) : 𝕜) • cesaroUltrafilterDual 𝕜 W -
        (((2 : ℝ)⁻¹ : ℝ) : 𝕜) •
          ultrafilterEvalDual 𝕜 (Ultrafilter.of (densityOneFilter 𝕜 W)) := (rfl)

/-- The Isbell–Semadeni functional is singular. -/
theorem isSingularFunctional_isbellSemadeniFunctional (W : Ultrafilter ℕ)
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    IsSingularFunctional (isbellSemadeniFunctional 𝕜 W hW) := by
  have hne : (densityOneFilter 𝕜 W).NeBot := densityOneFilter_neBot hW
  let U : Ultrafilter ℕ := @Ultrafilter.of ℕ (densityOneFilter 𝕜 W) hne
  have hU : (U : Filter ℕ) ≤ Filter.cofinite :=
    (Ultrafilter.of_le (densityOneFilter 𝕜 W)).trans (densityOneFilter_le_cofinite hW)
  exact ((isSingularFunctional_cesaroUltrafilterDual hW).smul _).sub
    ((isSingularFunctional_ultrafilterEvalDual hU).smul _)

/-- Exact operator norm `‖isbellSemadeniFunctional 𝕜 W hW‖ = 1`, verified by testing on
periodic `M`-residue classes. -/
@[simp, grind =]
theorem norm_isbellSemadeniFunctional (W : Ultrafilter ℕ)
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    ‖isbellSemadeniFunctional 𝕜 W hW‖ = 1 := by
  have hne : (densityOneFilter 𝕜 W).NeBot := densityOneFilter_neBot hW
  let U : Ultrafilter ℕ := @Ultrafilter.of ℕ (densityOneFilter 𝕜 W) hne
  let L := cesaroUltrafilterDual 𝕜 W
  let δU := ultrafilterEvalDual 𝕜 U
  have hle1 : ‖isbellSemadeniFunctional 𝕜 W hW‖ ≤ 1 := by
    rw [isbellSemadeniFunctional_def]
    calc ‖(((2 : ℝ)⁻¹ : ℝ) : 𝕜) • L - (((2 : ℝ)⁻¹ : ℝ) : 𝕜) • δU‖
        ≤ ‖(((2 : ℝ)⁻¹ : ℝ) : 𝕜) • L‖ + ‖(((2 : ℝ)⁻¹ : ℝ) : 𝕜) • δU‖ := norm_sub_le _ _
      _ = ‖(((2 : ℝ)⁻¹ : ℝ) : 𝕜)‖ * ‖L‖ + ‖(((2 : ℝ)⁻¹ : ℝ) : 𝕜)‖ * ‖δU‖ := by
          rw [norm_smul, norm_smul]
      _ = (2 : ℝ)⁻¹ * 1 + (2 : ℝ)⁻¹ * 1 := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (by norm_num),
            norm_cesaroUltrafilterDual, norm_ultrafilterEvalDual]
      _ = 1 := by norm_num
  refine le_antisymm hle1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨M, hM_pos, hM_lt⟩ : ∃ M : ℕ, 0 < M ∧ (1 : ℝ) / M < ε := by
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    exact ⟨M + 1, Nat.succ_pos M, by exact_mod_cast hM⟩
  have hU_union : (⋃ r ∈ Finset.range M, {n : ℕ | n % M = r}) ∈ (U : Filter ℕ) :=
    Filter.univ_mem' fun n ↦
      Set.mem_iUnion₂.2 ⟨n % M, Finset.mem_range.2 (Nat.mod_lt n hM_pos), rfl⟩
  obtain ⟨r, _, hr_mem⟩ := (Ultrafilter.finite_biUnion_mem_iff
    (Finset.finite_toSet (Finset.range M))).1 hU_union
  let A : Set ℕ := {n : ℕ | n % M = r}
  have hδA : δU (indicatorLp 𝕜 A) = 1 := ultrafilterEvalDual_indicator_of_mem hr_mem
  have hLA : RCLike.re (L (indicatorLp 𝕜 A)) ≤ (1 : ℝ) / M := by
    have hre_tend : Tendsto (fun n ↦ RCLike.re (cesaroSeq (indicatorLp 𝕜 A) n)) (W : Filter ℕ)
        (𝓝 (RCLike.re (L (indicatorLp 𝕜 A)))) :=
      (RCLike.continuous_re.tendsto _).comp (cesaroUltrafilterDual_tendsto W (indicatorLp 𝕜 A))
    have hlim_bd : Tendsto (fun n : ℕ ↦ (1 : ℝ) / M + (1 : ℝ) / (n + 1)) atTop
        (𝓝 ((1 : ℝ) / M + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    have hW_atTop : (W : Filter ℕ) ≤ atTop := hW.trans (Nat.cofinite_eq_atTop ▸ le_rfl)
    have hlim_W : Tendsto (fun n : ℕ ↦ (1 : ℝ) / M + (1 : ℝ) / (n + 1)) (W : Filter ℕ)
        (𝓝 ((1 : ℝ) / M)) := by simpa using hlim_bd.mono_left hW_atTop
    refine le_of_tendsto_of_tendsto hre_tend hlim_W (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hcard : ({j ∈ Finset.range (n + 1) | j ∈ A} : Finset ℕ).card ≤ (n + 1) / M + 1 := by
      let f : ℕ → ℕ := fun q ↦ q * M + r
      have hsub : {j ∈ Finset.range (n + 1) | j ∈ A} ⊆
          (Finset.range ((n + 1) / M + 1)).image f := by
        intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
        have hjm : j % M = r := hj.2
        refine Finset.mem_image.2 ⟨j / M,
          Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hj.1.le)), ?_⟩
        dsimp [f]; have := Nat.div_add_mod j M; linarith
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hsum_A : RCLike.re (∑ j ∈ Finset.range (n + 1), indicatorLp 𝕜 A j) ≤
        ((n + 1 : ℝ) / M + 1) := by
      classical
      have h1 : RCLike.re (∑ j ∈ Finset.range (n + 1), indicatorLp 𝕜 A j) =
          (({j ∈ Finset.range (n + 1) | j ∈ A} : Finset ℕ).card : ℝ) := by
        rw [map_sum]
        have hpt : ∀ j : ℕ, RCLike.re (indicatorLp 𝕜 A j) = if j ∈ A then (1 : ℝ) else 0 :=
          fun j ↦ by rw [indicatorLp_apply]; split_ifs <;> simp
        simp_rw [hpt, Finset.sum_boole]
      rw [h1]
      have hcard_real : (({j ∈ Finset.range (n + 1) | j ∈ A} : Finset ℕ).card : ℝ) ≤
          ((n + 1) / M : ℕ) + 1 := by exact_mod_cast hcard
      have hdiv_real : (((n + 1) / M : ℕ) : ℝ) ≤ (n + 1 : ℝ) / M := by
        rw [le_div_iff₀ (by exact_mod_cast hM_pos)]; exact_mod_cast Nat.div_mul_le_self (n + 1) M
      linarith
    have hces_re : RCLike.re (cesaroSeq (indicatorLp 𝕜 A) n) =
        (n + 1 : ℝ)⁻¹ * RCLike.re (∑ j ∈ Finset.range (n + 1), indicatorLp 𝕜 A j) := by
      simp only [cesaroSeq, RCLike.re_ofReal_mul]
    change RCLike.re (cesaroSeq (indicatorLp 𝕜 A) n) ≤ (1 : ℝ) / M + (1 : ℝ) / (n + 1)
    rw [hces_re]
    calc (n + 1 : ℝ)⁻¹ * RCLike.re (∑ j ∈ Finset.range (n + 1), indicatorLp 𝕜 A j)
        ≤ (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) / M + 1) :=
          mul_le_mul_of_nonneg_left hsum_A (inv_nonneg.2 hn_pos.le)
      _ = (n + 1 : ℝ)⁻¹ * (n + 1 : ℝ) * ((1 : ℝ) / M) + (1 : ℝ) / (n + 1) := by ring
      _ = (1 : ℝ) / M + (1 : ℝ) / (n + 1) := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul]
  let y : lp (fun _ : ℕ ↦ 𝕜) ∞ := 1 - ((2 : ℝ) : 𝕜) • indicatorLp 𝕜 A
  have hy_norm : ‖y‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    classical
    change ‖(1 : 𝕜) - ((2 : ℝ) : 𝕜) * indicatorLp 𝕜 A n‖ ≤ 1
    rw [indicatorLp_apply]; split_ifs
    · have hval : (1 : 𝕜) - ((2 : ℝ) : 𝕜) * 1 = (-1 : 𝕜) := by push_cast; ring
      rw [hval]; simp
    · simp
  have hval : isbellSemadeniFunctional 𝕜 W hW y = 1 - L (indicatorLp 𝕜 A) := by
    have hy_map : isbellSemadeniFunctional 𝕜 W hW y =
        isbellSemadeniFunctional 𝕜 W hW 1 -
          ((2 : ℝ) : 𝕜) * isbellSemadeniFunctional 𝕜 W hW (indicatorLp 𝕜 A) := by
      simp only [y, map_sub, map_smul, smul_eq_mul]
    have hdef : isbellSemadeniFunctional 𝕜 W hW =
        (((2 : ℝ)⁻¹ : ℝ) : 𝕜) • L - (((2 : ℝ)⁻¹ : ℝ) : 𝕜) • δU := rfl
    rw [hy_map, hdef]
    simp only [L, δU, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      cesaroUltrafilterDual_one, ultrafilterEvalDual_one, hδA, smul_eq_mul]
    have h2 : (((2 : ℝ)⁻¹ : ℝ) : 𝕜) * ((2 : ℝ) : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ two_ne_zero, RCLike.ofReal_one]
    calc (((2 : ℝ)⁻¹ : ℝ) : 𝕜) * 1 - (((2 : ℝ)⁻¹ : ℝ) : 𝕜) * 1 -
          ((2 : ℝ) : 𝕜) *
            ((((2 : ℝ)⁻¹ : ℝ) : 𝕜) * L (indicatorLp 𝕜 A) - (((2 : ℝ)⁻¹ : ℝ) : 𝕜) * 1)
        = (((2 : ℝ)⁻¹ : ℝ) : 𝕜) * ((2 : ℝ) : 𝕜) * (1 - L (indicatorLp 𝕜 A)) := by ring
      _ = 1 - L (indicatorLp 𝕜 A) := by rw [h2, one_mul]
  have hval_real : isbellSemadeniFunctional 𝕜 W hW y =
      (((1 - RCLike.re (L (indicatorLp 𝕜 A)) : ℝ) : 𝕜)) := by
    conv_lhs => rw [hval, (cesaroUltrafilterDual_indicator_eq_ofReal W A).1]
    push_cast; rfl
  have hre_le1 : RCLike.re (L (indicatorLp 𝕜 A)) ≤ 1 :=
    (cesaroUltrafilterDual_indicator_eq_ofReal W A).2.2
  have hval_norm : ‖isbellSemadeniFunctional 𝕜 W hW y‖ = 1 - RCLike.re (L (indicatorLp 𝕜 A)) := by
    rw [hval_real, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
  have hnorm_ge : 1 - (1 : ℝ) / M ≤ ‖isbellSemadeniFunctional 𝕜 W hW‖ := by
    have h1 := (isbellSemadeniFunctional 𝕜 W hW).le_opNorm y
    have h2 : ‖isbellSemadeniFunctional 𝕜 W hW‖ * ‖y‖ ≤ ‖isbellSemadeniFunctional 𝕜 W hW‖ :=
      (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)).trans_eq (mul_one _)
    linarith [hval_norm, hLA]
  linarith

/-- Strict non-attainment of `isbellSemadeniFunctional 𝕜 W hW` on the closed unit ball of
`ℓ_∞(ℕ, 𝕜)`. -/
theorem norm_isbellSemadeniFunctional_apply_lt_one (W : Ultrafilter ℕ)
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) {x : lp (fun _ : ℕ ↦ 𝕜) ∞} (hx : ‖x‖ ≤ 1) :
    ‖isbellSemadeniFunctional 𝕜 W hW x‖ < 1 := by
  have hne : (densityOneFilter 𝕜 W).NeBot := densityOneFilter_neBot hW
  let U : Ultrafilter ℕ := @Ultrafilter.of ℕ (densityOneFilter 𝕜 W) hne
  let L := cesaroUltrafilterDual 𝕜 W
  let δU := ultrafilterEvalDual 𝕜 U
  have hle : ‖isbellSemadeniFunctional 𝕜 W hW x‖ ≤ 1 := by
    calc ‖isbellSemadeniFunctional 𝕜 W hW x‖
        ≤ ‖isbellSemadeniFunctional 𝕜 W hW‖ * ‖x‖ := (isbellSemadeniFunctional 𝕜 W hW).le_opNorm x
      _ = 1 * ‖x‖ := by rw [norm_isbellSemadeniFunctional]
      _ ≤ 1 := by linarith
  by_contra hnot
  have heq : ‖isbellSemadeniFunctional 𝕜 W hW x‖ = 1 := le_antisymm hle (not_lt.1 hnot)
  set c : 𝕜 := isbellSemadeniFunctional 𝕜 W hW x
  have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at heq
  let ω : 𝕜 := ((1 : ℝ) : 𝕜) / c
  have hω_norm : ‖ω‖ = 1 := by rw [norm_div, RCLike.norm_ofReal, abs_one, heq, div_one]
  let y : lp (fun _ : ℕ ↦ 𝕜) ∞ := ω • x
  have hy_norm : ‖y‖ ≤ 1 := by rw [norm_smul, hω_norm, one_mul]; exact hx
  have hφy : isbellSemadeniFunctional 𝕜 W hW y = 1 := by
    change isbellSemadeniFunctional 𝕜 W hW (ω • x) = 1
    rw [map_smul, smul_eq_mul]; dsimp [ω, c]; rw [div_mul_cancel₀ _ hc_ne, RCLike.ofReal_one]
  have hLy_norm : ‖L y‖ ≤ 1 :=
    (L.le_opNorm y).trans (by rw [norm_cesaroUltrafilterDual, one_mul]; exact hy_norm)
  have hδy_norm : ‖δU y‖ ≤ 1 :=
    (δU.le_opNorm y).trans (by rw [norm_ultrafilterEvalDual, one_mul]; exact hy_norm)
  have hLy_re_le : RCLike.re (L y) ≤ 1 :=
    (le_trans (le_abs_self _) (RCLike.abs_re_le_norm (L y))).trans hLy_norm
  have hδy_re_ge : -1 ≤ RCLike.re (δU y) :=
    (abs_le.1 ((RCLike.abs_re_le_norm (δU y)).trans hδy_norm)).1
  have hre_id : (RCLike.re (L y) - RCLike.re (δU y)) / 2 = 1 := by
    have h := congrArg RCLike.re hφy
    rw [isbellSemadeniFunctional_def, RCLike.one_re] at h
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, map_sub,
      smul_eq_mul, RCLike.re_ofReal_mul] at h
    linarith
  have hLy_re : RCLike.re (L y) = 1 := by linarith
  have hδy_re : RCLike.re (δU y) = -1 := by linarith
  let A : Set ℕ := {n : ℕ | 0 < RCLike.re (y n)}
  have hAc_mem : Aᶜ ∈ (U : Filter ℕ) := by
    by_contra hA_not
    have hA_mem : A ∈ (U : Filter ℕ) := (U.mem_or_compl_mem A).resolve_right hA_not
    have hre_tend : Tendsto (fun n ↦ RCLike.re (y n)) (U : Filter ℕ) (𝓝 (RCLike.re (δU y))) :=
      (RCLike.continuous_re.tendsto _).comp (ultrafilterEvalDual_tendsto U y)
    have hge0 : 0 ≤ RCLike.re (δU y) :=
      ge_of_tendsto hre_tend (Filter.mem_of_superset hA_mem fun n hn ↦ le_of_lt hn)
    linarith
  have hre_y_bd : ∀ n : ℕ, RCLike.re (y n) ≤ 1 := fun n ↦
    (le_trans (le_abs_self _) (RCLike.abs_re_le_norm (y n))).trans
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero y n).trans hy_norm)
  have hL_A_eq1 : L (indicatorLp 𝕜 A) = 1 := by
    have h_upper : ∀ n : ℕ, RCLike.re (y n) ≤ RCLike.re (indicatorLp 𝕜 A n) := fun n ↦ by
      classical
      rw [indicatorLp_apply]; split_ifs with hn
      · simpa using hre_y_bd n
      · have hle0 : RCLike.re (y n) ≤ 0 := by simpa [A] using hn
        simpa using hle0
    have hmono : RCLike.re (L y) ≤ RCLike.re (L (indicatorLp 𝕜 A)) :=
      re_cesaroUltrafilterDual_mono h_upper
    have hre1 : RCLike.re (L (indicatorLp 𝕜 A)) = 1 :=
      le_antisymm (cesaroUltrafilterDual_indicator_eq_ofReal W A).2.2 (hLy_re ▸ hmono)
    rw [(cesaroUltrafilterDual_indicator_eq_ofReal W A).1, hre1, RCLike.ofReal_one]
  exact (U.compl_notMem_iff.2 (Ultrafilter.of_le (densityOneFilter 𝕜 W) hL_A_eq1)) hAc_mem

end IsbellProperties

end lp

namespace NormedSpace

open lp

section IsbellSemadeni

/-- **Isbell–Semadeni (`α = 2`):** Over `𝕜 ∈ {ℝ, ℂ}`, there exists a closed hyperplane
`Y₀ ⊆ ℓ_∞(ℕ, 𝕜)` whose relative projection constant equals `2` and is not attained by any
continuous linear retraction onto `Y₀`. -/
theorem exists_closed_hyperplane_lp_infty_two_not_attained (𝕜 : Type u) [RCLike 𝕜] :
    ∃ Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      IsClosed (Y₀ : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) ∧
      Y₀.relativeProjectionConstant = 2 ∧
      ¬ Y₀.IsRelativeProjConstAttained := by
  let W : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hW : (W : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le Filter.cofinite
  let φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := lp.isbellSemadeniFunctional 𝕜 W hW
  have hφ_sing : lp.IsSingularFunctional φ := lp.isSingularFunctional_isbellSemadeniFunctional W hW
  have hφ_norm : ‖φ‖ = 1 := lp.norm_isbellSemadeniFunctional W hW
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hφ_norm
  let Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := LinearMap.ker φ.toLinearMap
  have hY₀_closed : IsClosed (Y₀ : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) :=
    isClosed_eq φ.continuous continuous_const
  have hgt_two : ∀ P : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y₀, (∀ y : Y₀, P y = y) → 2 < ‖P‖ := by
    intro P hP
    obtain ⟨z, ⟨hz1, hPz⟩, _⟩ := Submodule.exists_unique_hyperplaneRetraction_eq hφ_ne P hP
    have hP_eq : P = Submodule.hyperplaneRetraction φ hz1 := by
      ext x k
      exact congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ u k)
        ((hPz x).trans (Submodule.hyperplaneRetraction_coe φ hz1 x).symm)
    have hnormP : ‖P‖ = 1 + ‖z‖ := by
      rw [hP_eq]; exact lp.norm_hyperplaneRetraction_lp_infty_of_singular hφ_sing hφ_norm hz1
    have hz_gt1 : 1 < ‖z‖ := by
      by_contra hle
      have hlt : ‖φ z‖ < 1 := lp.norm_isbellSemadeniFunctional_apply_lt_one W hW (not_lt.1 hle)
      rw [hz1, norm_one] at hlt; exact lt_irrefl 1 hlt
    linarith
  have hconst_le2 : Y₀.relativeProjectionConstant ≤ 2 :=
    Submodule.relativeProjectionConstant_ker_le_two hφ_ne
  have hconst_ge2 : 2 ≤ Y₀.relativeProjectionConstant := by
    rw [Submodule.le_relativeProjectionConstant_iff]
    intro P hP
    have h2lt : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ‖P‖ :=
      (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ ENNReal.ofReal_le_ofReal (hgt_two P hP).le
    simpa [← ofReal_norm] using h2lt
  have hnot_att : ¬ Y₀.IsRelativeProjConstAttained := by
    rw [Submodule.isRelativeProjConstAttained_iff]
    rintro ⟨P, hP, hPnorm⟩
    have hP2 : ‖P‖ = 2 := by
      have hof := congrArg ENNReal.toReal hPnorm
      rw [le_antisymm hconst_le2 hconst_ge2, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg P)] at hof
      simpa using hof
    exact not_lt_of_ge hP2.le (hgt_two P hP)
  exact ⟨Y₀, hY₀_closed, le_antisymm hconst_le2 hconst_ge2, hnot_att⟩

end IsbellSemadeni

section KaniaLewicki

private noncomputable def klDelta (D η : ℝ) : ℕ → ℝ
  | 0 => D - η
  | k + 1 => 3 * η / 4 ^ (k + 1)

private noncomputable def klCoord (D η : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt ((klDelta D η k) ^ 2 + 2 * klDelta D η k) - klDelta D η k) / 2

private theorem klDelta_pos {D η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ D / 2) (k : ℕ) :
    0 < klDelta D η k := by
  cases k with
  | zero => simp [klDelta]; linarith
  | succ m => simp only [klDelta]; positivity

private theorem klDelta_summable (D η : ℝ) : Summable (klDelta D η) := by
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable fun m : ℕ ↦ (3 * η / 4) * ((1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact hgeom.congr fun m ↦ by simp only [klDelta, one_div, inv_pow, pow_succ]; ring

private theorem klDelta_tsum {D η : ℝ} : ∑' k : ℕ, klDelta D η k = D := by
  rw [← (klDelta_summable D η).sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have htail : (∑' m : ℕ, klDelta D η (m + 1)) = η := by
    have hgeom : HasSum (fun m : ℕ ↦ (3 * η / 4) * ((1 / 4 : ℝ) ^ m))
        ((3 * η / 4) * (1 - (1 / 4 : ℝ))⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hseq : (fun m : ℕ ↦ klDelta D η (m + 1)) =
        fun m : ℕ ↦ (3 * η / 4) * ((1 / 4 : ℝ) ^ m) := by
      ext m; simp only [klDelta, one_div, inv_pow, pow_succ]; ring
    rw [hseq, hgeom.tsum_eq]; ring
  rw [htail]; simp [klDelta]

private theorem klCoord_pos {D η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ D / 2) (k : ℕ) :
    0 < klCoord D η k := by
  have hδ : 0 < klDelta D η k := klDelta_pos hη_pos hη_le k
  have hsq : klDelta D η k < Real.sqrt ((klDelta D η k) ^ 2 + 2 * klDelta D η k) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  unfold klCoord; linarith

private theorem klCoord_lt_half {D η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ D / 2) (k : ℕ) :
    klCoord D η k < 1 / 2 := by
  have hδ : 0 < klDelta D η k := klDelta_pos hη_pos hη_le k
  have hsq : Real.sqrt ((klDelta D η k) ^ 2 + 2 * klDelta D η k) < klDelta D η k + 1 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  unfold klCoord; linarith

private theorem klCoord_quad {D η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ D / 2) (k : ℕ) :
    klCoord D η k / (1 - 2 * klCoord D η k) = klDelta D η k + klCoord D η k := by
  set δ := klDelta D η k
  set t := klCoord D η k
  have hδ : 0 < δ := klDelta_pos hη_pos hη_le k
  have h12t : 0 < 1 - 2 * t := by linarith [klCoord_lt_half hη_pos hη_le k]
  have hquad : (2 * t + δ) ^ 2 = δ ^ 2 + 2 * δ := by
    have h2t : 2 * t + δ = Real.sqrt (δ ^ 2 + 2 * δ) := by dsimp [t, klCoord, δ]; ring
    rw [h2t, Real.sq_sqrt (by positivity)]
  exact (div_eq_iff h12t.ne').2 (by nlinarith)

private theorem klCoord_succ_le_half_pow {D η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ D / 2) (hη_small : η ≤ 1 / 16) (m : ℕ) :
    klCoord D η (m + 1) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
  set t := klCoord D η (m + 1)
  set δ := klDelta D η (m + 1)
  have ht_pos : 0 < t := klCoord_pos hη_pos hη_le (m + 1)
  have hδ_pos : 0 < δ := klDelta_pos hη_pos hη_le (m + 1)
  have h12t : 0 < 1 - 2 * t := by linarith [klCoord_lt_half hη_pos hη_le (m + 1)]
  have hmul : t = (δ + t) * (1 - 2 * t) := (div_eq_iff h12t.ne').1 (klCoord_quad hη_pos hη_le _)
  have hδ_eq : δ = 2 * t * (δ + t) := by linear_combination -hmul
  have ht_sq : t ^ 2 ≤ δ := by nlinarith
  have hδ_le : δ ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) ^ 2 := by
    have h2 : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpow : ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) ^ 2 = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ m := by
      calc ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) ^ 2 = (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 2 := by ring
        _ = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ m := by rw [h2]
    have hδ_rw : δ = (3 * η / 4) * (1 / 4 : ℝ) ^ m := by
      simp only [δ, klDelta, one_div, inv_pow, pow_succ]; ring
    rw [hpow, hδ_rw]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpos_r : 0 < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
  nlinarith

private theorem klCoord_summable {D η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ D / 2) (hη_small : η ≤ 1 / 16) : Summable (klCoord D η) := by
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_nonneg_of_le (fun m ↦ (klCoord_pos hη_pos hη_le (m + 1)).le)
    (klCoord_succ_le_half_pow hη_pos hη_le hη_small) hgeom

private theorem klCoord_ratio_summable {D η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ D / 2) (hη_small : η ≤ 1 / 16) :
    Summable (fun k : ℕ ↦ klCoord D η k / (1 - 2 * klCoord D η k)) := by
  have hsum : (fun k : ℕ ↦ klCoord D η k / (1 - 2 * klCoord D η k)) =
      fun k : ℕ ↦ klDelta D η k + klCoord D η k := by ext k; exact klCoord_quad hη_pos hη_le k
  rw [hsum]; exact (klDelta_summable D η).add (klCoord_summable hη_pos hη_le hη_small)

private theorem klCoord_tsum_lt_one {D η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ D / 2) (hη_small : η ≤ 1 / 16) : ∑' k : ℕ, klCoord D η k < 1 := by
  have hsum := klCoord_summable hη_pos hη_le hη_small
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h0 : klCoord D η 0 < 1 / 2 := klCoord_lt_half hη_pos hη_le 0
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m)
      ((1 / 4 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∑' m : ℕ, klCoord D η (m + 1) ≤ ∑' m : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m :=
    ((summable_nat_add_iff 1).2 hsum).tsum_le_tsum
      (klCoord_succ_le_half_pow hη_pos hη_le hη_small) hgeom.summable
  rw [hgeom.tsum_eq] at hle; linarith

private theorem klCoord_strict_ratio_lt {α D η : ℝ} (hα1 : 1 < α)
    (hD_def : D = 1 / (α - 1) - 1) (hη_pos : 0 < η) (hη_le : η ≤ D / 2) (k : ℕ) :
    klCoord D η k * (α - 1) / (1 - 2 * klCoord D η k) < 1 := by
  set t := klCoord D η k
  set δ := klDelta D η k
  have h12t : 0 < 1 - 2 * t := by linarith [klCoord_lt_half hη_pos hη_le k]
  have hα_pos : 0 < α - 1 := sub_pos.2 hα1
  have hδ_lt_D : δ < D := by
    cases k with
    | zero => simp only [δ, klDelta]; linarith
    | succ m =>
        have h4 : (4 : ℝ) ≤ 4 ^ (m + 1) := by
          simpa using (pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m) : (4 : ℝ) ^ 1 ≤ 4 ^ (m + 1))
        have h3η : 3 * η / 4 ^ (m + 1) ≤ 3 * η / 4 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h4
        have h34 : 3 * η / 4 < D := by linarith
        simpa [δ, klDelta] using lt_of_le_of_lt h3η h34
  have hq : t / (1 - 2 * t) = δ + t := klCoord_quad hη_pos hη_le k
  have h1_lt : δ + t < D + 1 := by linarith
  have hD1 : (D + 1) * (α - 1) = 1 := by
    have : D + 1 = 1 / (α - 1) := by linarith
    rw [this, one_div_mul_cancel hα_pos.ne']
  have hlt2 : (δ + t) * (α - 1) < 1 := (mul_lt_mul_of_pos_right h1_lt hα_pos).trans_eq hD1
  have h_div : t / (1 - 2 * t) * (α - 1) < 1 := by rwa [hq]
  simpa [div_mul_eq_mul_div] using h_div

private noncomputable def shiftParityLp (𝕜 : Type u) [RCLike 𝕜] (parity : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun m ↦ x (2 * m + parity),
        lp.memℓp_infty_of_forall_le ‖x‖ fun m ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x _⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) fun m ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero x _)

private noncomputable def klSingular (𝕜 : Type u) [RCLike 𝕜] (s : ℝ) :
    StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  let V : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  ((s / 2 : ℝ) : 𝕜) •
    ((lp.ultrafilterEvalDual 𝕜 V).comp (shiftParityLp 𝕜 0) -
      (lp.ultrafilterEvalDual 𝕜 V).comp (shiftParityLp 𝕜 1))

private theorem klSingular_singular {𝕜 : Type u} [RCLike 𝕜] (s : ℝ) :
    lp.IsSingularFunctional (klSingular 𝕜 s) := by
  let V : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hV_atTop : (V : Filter ℕ) ≤ atTop :=
    (Ultrafilter.of_le Filter.cofinite).trans (Nat.cofinite_eq_atTop ▸ le_rfl)
  rw [lp.isSingularFunctional_iff]; intro k
  have hev0 : ∀ᶠ m in (V : Filter ℕ), shiftParityLp 𝕜 0 (lp.stdUnitVec 𝕜 k) m = 0 :=
    ((eventually_atTop.2 ⟨k + 1, fun m hm ↦ by omega⟩).filter_mono hV_atTop).mono
      fun m hm ↦ lp.stdUnitVec_apply_ne hm
  have hev1 : ∀ᶠ m in (V : Filter ℕ), shiftParityLp 𝕜 1 (lp.stdUnitVec 𝕜 k) m = 0 :=
    ((eventually_atTop.2 ⟨k + 1, fun m hm ↦ by omega⟩).filter_mono hV_atTop).mono
      fun m hm ↦ lp.stdUnitVec_apply_ne hm
  have h1 : lp.ultrafilterEvalDual 𝕜 V (shiftParityLp 𝕜 0 (lp.stdUnitVec 𝕜 k)) = 0 :=
    lp.ultrafilter_lim_eq_of_bounded (fun m ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero _ m)
      (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  have h2 : lp.ultrafilterEvalDual 𝕜 V (shiftParityLp 𝕜 1 (lp.stdUnitVec 𝕜 k)) = 0 :=
    lp.ultrafilter_lim_eq_of_bounded (fun m ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero _ m)
      (tendsto_const_nhds.congr' (hev1.mono fun _ h ↦ h.symm))
  simp [klSingular, V, h1, h2]

private theorem norm_klSingular {𝕜 : Type u} [RCLike 𝕜] {s : ℝ} (hs : 0 ≤ s) :
    ‖klSingular 𝕜 s‖ = s := by
  let V : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hle : ‖klSingular 𝕜 s‖ ≤ s := by
    have h0 : ‖(lp.ultrafilterEvalDual 𝕜 V).comp (shiftParityLp 𝕜 0)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [lp.norm_ultrafilterEvalDual, one_mul]
        exact LinearMap.mkContinuous_norm_le _ zero_le_one _)
    have h1 : ‖(lp.ultrafilterEvalDual 𝕜 V).comp (shiftParityLp 𝕜 1)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [lp.norm_ultrafilterEvalDual, one_mul]
        exact LinearMap.mkContinuous_norm_le _ zero_le_one _)
    calc ‖klSingular 𝕜 s‖ = ‖((s / 2 : ℝ) : 𝕜)‖ *
            ‖(lp.ultrafilterEvalDual 𝕜 V).comp (shiftParityLp 𝕜 0) -
              (lp.ultrafilterEvalDual 𝕜 V).comp (shiftParityLp 𝕜 1)‖ := norm_smul _ _
      _ ≤ (s / 2) * (1 + 1) := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add h0 h1)) (by positivity)
      _ = s := by ring
  let alt : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ⟨fun n ↦ if Even n then (1 : 𝕜) else (-1 : 𝕜),
      lp.memℓp_infty_of_forall_le 1 fun n ↦ by split_ifs <;> simp⟩
  have halt_norm : ‖alt‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun n ↦ by
    change ‖if Even n then (1 : 𝕜) else (-1 : 𝕜)‖ ≤ 1; split_ifs <;> simp
  have he0 : shiftParityLp 𝕜 0 alt = (1 : lp (fun _ : ℕ ↦ 𝕜) ∞) := by
    ext m; change (if Even (2 * m + 0) then (1 : 𝕜) else (-1 : 𝕜)) = 1; simp
  have he1 : shiftParityLp 𝕜 1 alt = (-1 : lp (fun _ : ℕ ↦ 𝕜) ∞) := by
    ext m; change (if Even (2 * m + 1) then (1 : 𝕜) else (-1 : 𝕜)) = -1
    simp [Nat.not_even_bit1 m]
  have hφ_alt : klSingular 𝕜 s alt = ((s : ℝ) : 𝕜) := by
    simp only [klSingular, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.comp_apply, he0, he1, map_neg, lp.ultrafilterEvalDual_one,
      sub_neg_eq_add, smul_eq_mul]
    push_cast; ring
  have hge : s ≤ ‖klSingular 𝕜 s‖ := by
    have h1 := (klSingular 𝕜 s).le_opNorm alt
    have h2 : ‖klSingular 𝕜 s‖ * ‖alt‖ ≤ ‖klSingular 𝕜 s‖ :=
      (mul_le_mul_of_nonneg_left halt_norm (norm_nonneg _)).trans_eq (mul_one _)
    rw [hφ_alt, RCLike.norm_ofReal, abs_of_nonneg hs] at h1; linarith
  exact le_antisymm hle hge

private theorem kl_retraction_norm_gt {𝕜 : Type u} [RCLike 𝕜] {α D η s : ℝ}
    (hα1 : 1 < α) (hη_pos : 0 < η) (hη_le : η ≤ D / 2) (hη_small : η ≤ 1 / 16) (hs_pos : 0 < s)
    (hcal : ∑' k : ℕ, klCoord D η k / (1 - 2 * klCoord D η k) + s = 1 / (α - 1))
    (g : lp (fun _ : ℕ ↦ 𝕜) 1) (hg_eq : ∀ k : ℕ, g k = ((klCoord D η k : ℝ) : 𝕜))
    (hf_norm : ‖lp.l1ToDualInfty g + klSingular 𝕜 s‖ = 1)
    (P : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] LinearMap.ker (lp.l1ToDualInfty g + klSingular 𝕜 s).toLinearMap)
    (hP : ∀ y : LinearMap.ker (lp.l1ToDualInfty g + klSingular 𝕜 s).toLinearMap, P y = y) :
    α < ‖P‖ := by
  let f := lp.l1ToDualInfty g + klSingular 𝕜 s
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [f, h0] at hf_norm
  obtain ⟨z, ⟨hz1, hPz⟩, _⟩ := Submodule.exists_unique_hyperplaneRetraction_eq hf_ne P hP
  have hP_eq : P = Submodule.hyperplaneRetraction f hz1 := by
    ext x k
    exact congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ u k)
      ((hPz x).trans (Submodule.hyperplaneRetraction_coe f hz1 x).symm)
  have hnormP : ‖P‖ = ⨆ k : ℕ, (‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (1 - ‖g k‖)) := by
    rw [hP_eq]; exact lp.norm_hyperplaneRetraction_lp_infty (klSingular_singular s) rfl hf_norm hz1
  have hbdd := lp.bddAbove_range_hyperplaneRetraction_lp_infty
    (klSingular_singular s) (f := f) rfl hf_norm z
  by_contra hle_alpha
  have hP_le : ‖P‖ ≤ α := not_lt.1 hle_alpha
  have hα_pos : 0 < α - 1 := sub_pos.2 hα1
  set gFun : ℕ → ℝ := klCoord D η
  have hg_pos : ∀ k : ℕ, 0 < gFun k := klCoord_pos hη_pos hη_le
  have hg_lt_half : ∀ k : ℕ, gFun k < 1 / 2 := klCoord_lt_half hη_pos hη_le
  have hg_summable : Summable gFun := klCoord_summable hη_pos hη_le hη_small
  have hcoord_le : ∀ k : ℕ, ‖z k‖ ≤ (α - 1) / (1 - 2 * gFun k) := by
    intro k
    have hk_le : ‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (1 - ‖g k‖) ≤ α :=
      (hnormP ▸ le_ciSup hbdd k).trans hP_le
    have hgk_val : ‖g k‖ = gFun k := by
      rw [hg_eq k, RCLike.norm_ofReal, abs_of_nonneg (hg_pos k).le]
    have h12 : 0 < 1 - 2 * gFun k := by linarith [hg_lt_half k]
    have htri : 1 - gFun k * ‖z k‖ ≤ ‖(1 : 𝕜) - g k * z k‖ := by
      have h := norm_sub_norm_le (1 : 𝕜) (g k * z k)
      rw [norm_one, norm_mul, hgk_val] at h; exact h
    rw [le_div_iff₀ h12]
    have h1_le : 1 + ‖z k‖ * (1 - 2 * gFun k) ≤ α := by
      calc 1 + ‖z k‖ * (1 - 2 * gFun k)
          = (1 - gFun k * ‖z k‖) + ‖z k‖ * (1 - gFun k) := by ring
        _ ≤ ‖(1 : 𝕜) - g k * z k‖ + ‖z k‖ * (1 - ‖g k‖) := by
            rw [hgk_val]; exact add_le_add_left htri _
        _ ≤ α := hk_le
    linarith
  have hre_zk_le : ∀ k : ℕ, RCLike.re (z k) ≤ (α - 1) / (1 - 2 * gFun k) := fun k ↦
    ((le_abs_self _).trans (RCLike.abs_re_le_norm (z k))).trans (hcoord_le k)
  have hsum_k : Summable fun k : ℕ ↦ ((gFun k : ℝ) : 𝕜) * z k :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hg_pos k).le]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero z k)
        (hg_pos k).le) (hg_summable.mul_right ‖z‖))
  have hre_fz : (∑' k : ℕ, gFun k * RCLike.re (z k)) + RCLike.re (klSingular 𝕜 s z) = 1 := by
    have h1 := congrArg RCLike.re hz1; rw [RCLike.one_re] at h1
    have hf_apply : f z = lp.l1ToDualInfty g z + klSingular 𝕜 s z := rfl
    rw [hf_apply, lp.l1ToDualInfty_apply, map_add] at h1
    have hre_tsum : RCLike.re (∑' k : ℕ, ((gFun k : ℝ) : 𝕜) * z k) =
        ∑' k : ℕ, gFun k * RCLike.re (z k) := by
      change RCLike.reCLM (∑' k : ℕ, ((gFun k : ℝ) : 𝕜) * z k) = _
      rw [RCLike.reCLM.map_tsum hsum_k]; congr 1; ext k; simp
    have hg_expand : (∑' k : ℕ, g k * z k) = ∑' k : ℕ, ((gFun k : ℝ) : 𝕜) * z k := by
      congr 1; ext k; rw [hg_eq k]
    rw [hg_expand, hre_tsum] at h1; exact h1
  have hsum_re_gz : Summable fun k : ℕ ↦ gFun k * RCLike.re (z k) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_pos k).le]
      exact mul_le_mul_of_nonneg_left
        ((RCLike.abs_re_le_norm (z k)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero z k))
        (hg_pos k).le) (hg_summable.mul_right ‖z‖))
  have hsum_rhs : Summable fun k : ℕ ↦ gFun k * ((α - 1) / (1 - 2 * gFun k)) :=
    ((klCoord_ratio_summable hη_pos hη_le hη_small).mul_left (α - 1)).congr fun k ↦ by ring
  have htsum_gz_le : ∑' k : ℕ, gFun k * RCLike.re (z k) ≤
      (α - 1) * ∑' k : ℕ, gFun k / (1 - 2 * gFun k) := by
    have hts := hsum_re_gz.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (hre_zk_le k) (hg_pos k).le) hsum_rhs
    have hrhs_eq : (∑' k : ℕ, gFun k * ((α - 1) / (1 - 2 * gFun k))) =
        (α - 1) * ∑' k : ℕ, gFun k / (1 - 2 * gFun k) := by
      rw [← tsum_mul_left]; congr 1; ext k; ring
    linarith
  let V : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hV_atTop : (V : Filter ℕ) ≤ atTop :=
    (Ultrafilter.of_le Filter.cofinite).trans (Nat.cofinite_eq_atTop ▸ le_rfl)
  have hg_zero : Tendsto gFun atTop (𝓝 0) := hg_summable.tendsto_atTop_zero
  have hbound_even : Tendsto (fun m : ℕ ↦ (α - 1) / (1 - 2 * gFun (2 * m))) atTop (𝓝 (α - 1)) := by
    have hg_e : Tendsto (fun m : ℕ ↦ gFun (2 * m)) atTop (𝓝 0) :=
      hg_zero.comp (tendsto_atTop_atTop_of_monotone (fun a b h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
    have hden : Tendsto (fun m : ℕ ↦ 1 - 2 * gFun (2 * m)) atTop (𝓝 1) := by
      have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul hg_e
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    have hdiv := (tendsto_const_nhds (x := α - 1)).div hden one_ne_zero
    rwa [div_one] at hdiv
  have hbound_odd :
      Tendsto (fun m : ℕ ↦ (α - 1) / (1 - 2 * gFun (2 * m + 1))) atTop (𝓝 (α - 1)) := by
    have hg_o : Tendsto (fun m : ℕ ↦ gFun (2 * m + 1)) atTop (𝓝 0) :=
      hg_zero.comp (tendsto_atTop_atTop_of_monotone (fun a b h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
    have hden : Tendsto (fun m : ℕ ↦ 1 - 2 * gFun (2 * m + 1)) atTop (𝓝 1) := by
      have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul hg_o
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    have hdiv := (tendsto_const_nhds (x := α - 1)).div hden one_ne_zero
    rwa [div_one] at hdiv
  let Le := RCLike.re (lp.ultrafilterEvalDual 𝕜 V (shiftParityLp 𝕜 0 z))
  let Lo := RCLike.re (lp.ultrafilterEvalDual 𝕜 V (shiftParityLp 𝕜 1 z))
  have hLe_tend : Tendsto (fun m : ℕ ↦ RCLike.re (z (2 * m))) (V : Filter ℕ) (𝓝 Le) :=
    (RCLike.continuous_re.tendsto _).comp (lp.ultrafilterEvalDual_tendsto V (shiftParityLp 𝕜 0 z))
  have hLo_tend : Tendsto (fun m : ℕ ↦ RCLike.re (z (2 * m + 1))) (V : Filter ℕ) (𝓝 Lo) :=
    (RCLike.continuous_re.tendsto _).comp (lp.ultrafilterEvalDual_tendsto V (shiftParityLp 𝕜 1 z))
  have hLe_le : Le ≤ α - 1 := le_of_tendsto_of_tendsto hLe_tend (hbound_even.mono_left hV_atTop)
    (Filter.Eventually.of_forall fun m ↦ hre_zk_le (2 * m))
  have hLo_ge : -(α - 1) ≤ Lo := by
    have hle_neg : -Lo ≤ α - 1 :=
      le_of_tendsto_of_tendsto hLo_tend.neg (hbound_odd.mono_left hV_atTop)
        (Filter.Eventually.of_forall fun m ↦
          ((neg_le_abs _).trans (RCLike.abs_re_le_norm (z (2 * m + 1)))).trans
            (hcoord_le (2 * m + 1)))
    linarith
  have hφ_re : RCLike.re (klSingular 𝕜 s z) = (s / 2) * (Le - Lo) := by
    simp only [klSingular, V, Le, Lo, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, RCLike.re_ofReal_mul, map_sub]
  have hφ_le : RCLike.re (klSingular 𝕜 s z) ≤ s * (α - 1) := by
    rw [hφ_re]; have hdiff : Le - Lo ≤ 2 * (α - 1) := by linarith
    nlinarith
  have htotal_eq : (∑' k : ℕ, gFun k * RCLike.re (z k)) + RCLike.re (klSingular 𝕜 s z) =
      (α - 1) * (∑' k : ℕ, gFun k / (1 - 2 * gFun k)) + s * (α - 1) := by
    have hcal_mul : (α - 1) * (∑' k : ℕ, gFun k / (1 - 2 * gFun k) + s) = 1 := by
      rw [hcal, mul_one_div_cancel hα_pos.ne']
    calc (∑' k : ℕ, gFun k * RCLike.re (z k)) + RCLike.re (klSingular 𝕜 s z) = 1 := hre_fz
      _ = (α - 1) * (∑' k : ℕ, gFun k / (1 - 2 * gFun k) + s) := hcal_mul.symm
      _ = (α - 1) * (∑' k : ℕ, gFun k / (1 - 2 * gFun k)) + s * (α - 1) := by ring
  have hφ_eq : RCLike.re (klSingular 𝕜 s z) = s * (α - 1) := by
    linarith [htsum_gz_le, hφ_le, htotal_eq]
  have htsum_eq : ∑' k : ℕ, gFun k * RCLike.re (z k) =
      (α - 1) * ∑' k : ℕ, gFun k / (1 - 2 * gFun k) := by linarith [htsum_gz_le, hφ_le, htotal_eq]
  have hdiff_zero : ∑' k : ℕ, (gFun k * ((α - 1) / (1 - 2 * gFun k)) -
      gFun k * RCLike.re (z k)) = 0 := by
    rw [hsum_rhs.tsum_sub hsum_re_gz]
    have hrhs_eq : (∑' k : ℕ, gFun k * ((α - 1) / (1 - 2 * gFun k))) =
        (α - 1) * ∑' k : ℕ, gFun k / (1 - 2 * gFun k) := by
      rw [← tsum_mul_left]; congr 1; ext k; ring
    linarith
  have hdiff_nonneg : ∀ k : ℕ,
      0 ≤ gFun k * ((α - 1) / (1 - 2 * gFun k)) - gFun k * RCLike.re (z k) :=
    fun k ↦ sub_nonneg.2 (mul_le_mul_of_nonneg_left (hre_zk_le k) (hg_pos k).le)
  have hz_exact : ∀ k : ℕ, RCLike.re (z k) = (α - 1) / (1 - 2 * gFun k) := fun k ↦ by
    have hk : gFun k * ((α - 1) / (1 - 2 * gFun k)) - gFun k * RCLike.re (z k) = 0 :=
      le_antisymm (((hsum_rhs.sub hsum_re_gz).le_tsum k (fun i _ ↦ hdiff_nonneg i)).trans_eq
        hdiff_zero) (hdiff_nonneg k)
    have hmul : gFun k * ((α - 1) / (1 - 2 * gFun k) - RCLike.re (z k)) = 0 := by linarith
    rcases mul_eq_zero.1 hmul with hg0 | hsub0
    · exact absurd hg0 (hg_pos k).ne'
    · exact (sub_eq_zero.1 hsub0).symm
  have hLo_eq : Lo = -(α - 1) := by
    have h1 : (s / 2) * (Le - Lo) = s * (α - 1) := by rwa [← hφ_re]
    have h2 : Le - Lo = 2 * (α - 1) := by
      have hmul : s * ((Le - Lo) - 2 * (α - 1)) = 0 := by linarith
      rcases mul_eq_zero.1 hmul with hs0 | hd0
      · exact absurd hs0 hs_pos.ne'
      · linarith
    linarith
  have hLo_nonneg : 0 ≤ Lo := ge_of_tendsto hLo_tend (Filter.Eventually.of_forall fun m ↦ by
    rw [hz_exact (2 * m + 1)]; exact div_nonneg hα_pos.le (by linarith [hg_lt_half (2 * m + 1)]))
  linarith

private theorem kl_retraction_norm_le {𝕜 : Type u} [RCLike 𝕜] {α D η s : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hD_def : D = 1 / (α - 1) - 1)
    (hη_pos : 0 < η) (hη_le : η ≤ D / 2) (hη_small : η ≤ 1 / 16)
    (hcal : ∑' k : ℕ, klCoord D η k / (1 - 2 * klCoord D η k) + s = 1 / (α - 1))
    (g : lp (fun _ : ℕ ↦ 𝕜) 1) (hg_eq : ∀ k : ℕ, g k = ((klCoord D η k : ℝ) : 𝕜))
    (hf_norm : ‖lp.l1ToDualInfty g + klSingular 𝕜 s‖ = 1) :
    (LinearMap.ker (lp.l1ToDualInfty g + klSingular 𝕜 s).toLinearMap).relativeProjectionConstant ≤
      ENNReal.ofReal α := by
  let f := lp.l1ToDualInfty g + klSingular 𝕜 s
  let Y₀ := LinearMap.ker f.toLinearMap
  have hα_pos : 0 < α - 1 := sub_pos.2 hα1
  set gFun : ℕ → ℝ := klCoord D η
  have hg_pos : ∀ k : ℕ, 0 < gFun k := klCoord_pos hη_pos hη_le
  have hg_lt_half : ∀ k : ℕ, gFun k < 1 / 2 := klCoord_lt_half hη_pos hη_le
  have hg_summable : Summable gFun := klCoord_summable hη_pos hη_le hη_small
  have h12_sum : Summable fun k : ℕ ↦ gFun k / (1 - 2 * gFun k) :=
    klCoord_ratio_summable hη_pos hη_le hη_small
  let V : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hV_atTop : (V : Filter ℕ) ≤ atTop :=
    (Ultrafilter.of_le Filter.cofinite).trans (Nat.cofinite_eq_atTop ▸ le_rfl)
  have h_toReal_le : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      Y₀.relativeProjectionConstant ≤ ENNReal.ofReal (α + δ) := by
    intro δ hδ hδ_half
    have htend_tail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, gFun (k + N) / (1 - 2 * gFun (k + N)))
        atTop (𝓝 0) := tendsto_sum_nat_add (fun k ↦ gFun k / (1 - 2 * gFun k))
    obtain ⟨N, hN⟩ : ∃ N : ℕ,
        (∑' k : ℕ, gFun (k + N) / (1 - 2 * gFun (k + N))) < δ / (4 * (α + 1)) := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_tail (δ / (4 * (α + 1))) (by positivity)
      refine ⟨N, ?_⟩; have hd := hN N le_rfl; rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    let wFun : ℕ → ℝ := fun k ↦
      if k < N then (α - 1) / (1 - 2 * gFun k) else if Even k then α - 1 else -(α - 1)
    have hw_bd : ∀ k : ℕ, |wFun k| ≤ 1 / (α - 1) + 2 := by
      intro k; dsimp only [wFun]
      split_ifs with hk hev
      · have h12 : 0 < 1 - 2 * gFun k := by linarith [hg_lt_half k]
        rw [abs_of_nonneg (div_nonneg hα_pos.le h12.le)]
        have hstrict := klCoord_strict_ratio_lt hα1 hD_def hη_pos hη_le k
        have hstep : (α - 1) / (1 - 2 * gFun k) =
            (α - 1) + 2 * (gFun k * (α - 1) / (1 - 2 * gFun k)) := by field_simp [h12.ne']; ring
        linarith
      · rw [abs_of_nonneg hα_pos.le]; linarith
      · rw [abs_neg, abs_of_nonneg hα_pos.le]; linarith
    let w : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun k ↦ ((wFun k : ℝ) : 𝕜),
      lp.memℓp_infty_of_forall_le (1 / (α - 1) + 2) fun k ↦ by
        rw [RCLike.norm_ofReal]; exact hw_bd k⟩
    have heven_tail : ∀ᶠ m in (V : Filter ℕ), shiftParityLp 𝕜 0 w m = ((α - 1 : ℝ) : 𝕜) := by
      refine ((eventually_atTop.2 ⟨N, fun m hm ↦ by omega⟩).filter_mono hV_atTop).mono fun m hm ↦ ?_
      change ((wFun (2 * m + 0) : ℝ) : 𝕜) = ((α - 1 : ℝ) : 𝕜)
      have hm' : ¬ 2 * m < N := by omega
      simp [wFun, hm']
    have hodd_tail : ∀ᶠ m in (V : Filter ℕ), shiftParityLp 𝕜 1 w m = ((-(α - 1) : ℝ) : 𝕜) := by
      refine ((eventually_atTop.2 ⟨N, fun m hm ↦ by omega⟩).filter_mono hV_atTop).mono fun m hm ↦ ?_
      change ((wFun (2 * m + 1) : ℝ) : 𝕜) = ((-(α - 1) : ℝ) : 𝕜)
      have hm' : ¬ 2 * m + 1 < N := by omega
      simp only [wFun, hm', ↓reduceIte, Nat.not_even_bit1 m, RCLike.ofReal_neg]
    have hφw : klSingular 𝕜 s w = ((s * (α - 1) : ℝ) : 𝕜) := by
      have h1 : lp.ultrafilterEvalDual 𝕜 V (shiftParityLp 𝕜 0 w) = ((α - 1 : ℝ) : 𝕜) :=
        lp.ultrafilter_lim_eq_of_bounded (fun m ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero _ m)
          (tendsto_const_nhds.congr' (heven_tail.mono fun _ h ↦ h.symm))
      have h2 : lp.ultrafilterEvalDual 𝕜 V (shiftParityLp 𝕜 1 w) = ((-(α - 1) : ℝ) : 𝕜) :=
        lp.ultrafilter_lim_eq_of_bounded (fun m ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero _ m)
          (tendsto_const_nhds.congr' (hodd_tail.mono fun _ h ↦ h.symm))
      simp only [klSingular, V, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
        ContinuousLinearMap.comp_apply, h1, h2, RCLike.ofReal_neg, sub_neg_eq_add]
      push_cast; ring
    let c : ℝ := (∑' k : ℕ, gFun k * wFun k) + s * (α - 1)
    have hsum_gw : Summable fun k : ℕ ↦ gFun k * wFun k :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_pos k).le]
        exact mul_le_mul_of_nonneg_left (hw_bd k) (hg_pos k).le)
        (hg_summable.mul_right (1 / (α - 1) + 2)))
    have hfw : f w = ((c : ℝ) : 𝕜) := by
      have hts_k : (∑' k : ℕ, g k * w k) = ((∑' k : ℕ, gFun k * wFun k : ℝ) : 𝕜) := by
        have hterm : (fun k : ℕ ↦ g k * w k) = fun k : ℕ ↦ ((gFun k * wFun k : ℝ) : 𝕜) := by
          ext k; rw [hg_eq k]; exact (RCLike.ofReal_mul (gFun k) (wFun k)).symm
        rw [hterm]; exact (RCLike.ofRealCLM.map_tsum hsum_gw).symm
      have hf_apply : f w = (∑' k : ℕ, g k * w k) + klSingular 𝕜 s w := by
        simp only [f, add_apply, lp.l1ToDualInfty_apply]
      rw [hf_apply, hts_k, hφw]; simp only [c, RCLike.ofReal_add]
    have h1_eq : (1 : ℝ) = (∑' k : ℕ, gFun k * ((α - 1) / (1 - 2 * gFun k))) + s * (α - 1) := by
      have hcal_mul : (α - 1) * (∑' k : ℕ, gFun k / (1 - 2 * gFun k) + s) = 1 := by
        rw [hcal, mul_one_div_cancel hα_pos.ne']
      have hrhs_eq : (∑' k : ℕ, gFun k * ((α - 1) / (1 - 2 * gFun k))) =
          (α - 1) * ∑' k : ℕ, gFun k / (1 - 2 * gFun k) := by
        rw [← tsum_mul_left]; congr 1; ext k; ring
      linarith
    have hc_diff : |1 - c| < δ / (2 * (α + 1)) := by
      have hsum_ref : Summable fun k : ℕ ↦ gFun k * ((α - 1) / (1 - 2 * gFun k)) :=
        (h12_sum.mul_left (α - 1)).congr fun k ↦ by ring
      have hhead_eq : ∑ k ∈ Finset.range N, gFun k * ((α - 1) / (1 - 2 * gFun k)) =
          ∑ k ∈ Finset.range N, gFun k * wFun k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [wFun, Finset.mem_range.1 hk]
      have hdiff_tail : 1 - c =
          (∑' k : ℕ, gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N)))) -
            (∑' k : ℕ, gFun (k + N) * wFun (k + N)) := by
        linarith [h1_eq, hsum_ref.sum_add_tsum_nat_add N, hsum_gw.sum_add_tsum_nat_add N, hhead_eq]
      have hterm_bd : ∀ k : ℕ,
          |gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) -
            gFun (k + N) * wFun (k + N)| ≤
            2 * (α - 1) * (gFun (k + N) / (1 - 2 * gFun (k + N))) := by
        intro k
        have hnot : ¬ (k + N < N) := by omega
        have hg_p := hg_pos (k + N)
        have h12 : 0 < 1 - 2 * gFun (k + N) := by linarith [hg_lt_half (k + N)]
        have hw_abs : |wFun (k + N)| = α - 1 := by
          simp only [wFun, hnot, ↓reduceIte]
          split_ifs
          · exact abs_of_nonneg hα_pos.le
          · rw [abs_neg]; exact abs_of_nonneg hα_pos.le
        have hrat_ge : α - 1 ≤ (α - 1) / (1 - 2 * gFun (k + N)) := by
          rw [le_div_iff₀ h12]; nlinarith
        have h1 : |gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) -
            gFun (k + N) * wFun (k + N)| ≤
            gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) + gFun (k + N) * (α - 1) := by
          calc |gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) - gFun (k + N) * wFun (k + N)|
              ≤ |gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N)))| +
                  |gFun (k + N) * wFun (k + N)| := abs_sub _ _
            _ = gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) + gFun (k + N) * (α - 1) := by
                rw [abs_mul, abs_mul, abs_of_nonneg hg_p.le,
                  abs_of_nonneg (div_nonneg hα_pos.le h12.le), hw_abs]
        have hle_t : gFun (k + N) * (α - 1) ≤ gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) :=
          mul_le_mul_of_nonneg_left hrat_ge hg_p.le
        linarith [show gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) =
            (α - 1) * (gFun (k + N) / (1 - 2 * gFun (k + N))) by ring]
      have hsum_t1 := (summable_nat_add_iff N).2 hsum_ref
      have hsum_t2 := (summable_nat_add_iff N).2 hsum_gw
      have hsum_bd : Summable fun k : ℕ ↦ 2 * (α - 1) * (gFun (k + N) / (1 - 2 * gFun (k + N))) :=
        ((summable_nat_add_iff N).2 h12_sum).mul_left (2 * (α - 1))
      rw [hdiff_tail, ← hsum_t1.tsum_sub hsum_t2]
      have hpos_t : 0 ≤ ∑' k : ℕ, gFun (k + N) / (1 - 2 * gFun (k + N)) :=
        tsum_nonneg fun k ↦ div_nonneg (hg_pos (k + N)).le (by linarith [hg_lt_half (k + N)])
      calc |∑' k : ℕ, (gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) -
              gFun (k + N) * wFun (k + N))|
          ≤ ∑' k : ℕ, |gFun (k + N) * ((α - 1) / (1 - 2 * gFun (k + N))) -
              gFun (k + N) * wFun (k + N)| := norm_tsum_le_tsum_norm (hsum_t1.sub hsum_t2).norm
        _ ≤ ∑' k : ℕ, 2 * (α - 1) * (gFun (k + N) / (1 - 2 * gFun (k + N))) :=
            ((hsum_t1.sub hsum_t2).norm).tsum_le_tsum hterm_bd hsum_bd
        _ = 2 * (α - 1) * ∑' k : ℕ, gFun (k + N) / (1 - 2 * gFun (k + N)) := tsum_mul_left
        _ ≤ 2 * 1 * ∑' k : ℕ, gFun (k + N) / (1 - 2 * gFun (k + N)) := by gcongr; linarith
        _ < 2 * 1 * (δ / (4 * (α + 1))) := by gcongr
        _ = δ / (2 * (α + 1)) := by field_simp [show α + 1 ≠ 0 by linarith]; ring
    have hc_gt_half : 1 / 2 < c := by
      have h1 : δ / (2 * (α + 1)) ≤ (1 / 2) / (2 * 2) :=
        div_le_div₀ (by norm_num) hδ_half (by positivity) (by linarith)
      have hlt := abs_lt.1 (lt_trans hc_diff (by linarith : δ / (2 * (α + 1)) < 1 / 2))
      linarith [hlt.1, hlt.2]
    have hc_pos : 0 < c := by linarith
    let zN : lp (fun _ : ℕ ↦ 𝕜) ∞ := ((c⁻¹ : ℝ) : 𝕜) • w
    have hzN1 : f zN = 1 := by
      rw [map_smul, hfw, smul_eq_mul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
        RCLike.ofReal_one]
    let PN := Submodule.hyperplaneRetraction f hzN1
    have hPN_norm : ‖PN‖ = ⨆ k : ℕ, (‖(1 : 𝕜) - g k * zN k‖ + ‖zN k‖ * (1 - ‖g k‖)) :=
      lp.norm_hyperplaneRetraction_lp_infty (klSingular_singular s) rfl hf_norm hzN1
    have hcinv_diff : |c⁻¹ - 1| < δ / (α + 1) := by
      have hsub : c⁻¹ - 1 = (1 - c) / c := by field_simp [hc_pos.ne']
      rw [hsub, abs_div, abs_of_pos hc_pos]
      have h1 : |1 - c| / c < (δ / (2 * (α + 1))) / (1 / 2) :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hc_gt_half.le).trans_lt
          (div_lt_div_of_pos_right hc_diff (by norm_num))
      rwa [show (δ / (2 * (α + 1))) / (1 / 2) = δ / (α + 1) by
        field_simp [show α + 1 ≠ 0 by linarith]] at h1
    have hPN_le : ‖PN‖ ≤ α + δ := by
      rw [hPN_norm]; refine ciSup_le fun k ↦ ?_
      have hgk_val : ‖g k‖ = gFun k := by
        rw [hg_eq k, RCLike.norm_ofReal, abs_of_nonneg (hg_pos k).le]
      have h12 : 0 < 1 - 2 * gFun k := by linarith [hg_lt_half k]
      have hzk_eq : zN k = ((c⁻¹ * wFun k : ℝ) : 𝕜) := by
        change ((c⁻¹ : ℝ) : 𝕜) * ((wFun k : ℝ) : 𝕜) = _; rw [← RCLike.ofReal_mul]
      have hprod_eq : g k * zN k = ((c⁻¹ * (gFun k * wFun k) : ℝ) : 𝕜) := by
        rw [hg_eq k, hzk_eq, ← RCLike.ofReal_mul]; congr 1; ring
      by_cases hkN : k < N
      · have hw_k : wFun k = (α - 1) / (1 - 2 * gFun k) := by simp [wFun, hkN]
        have hw_nonneg : 0 ≤ wFun k := hw_k ▸ div_nonneg hα_pos.le h12.le
        have hzk_norm : ‖zN k‖ = c⁻¹ * wFun k := by
          rw [hzk_eq, RCLike.norm_ofReal,
            abs_of_nonneg (mul_nonneg (inv_nonneg.2 hc_pos.le) hw_nonneg)]
        have h1_sub : ‖(1 : 𝕜) - g k * zN k‖ = |1 - c⁻¹ * (gFun k * wFun k)| := by
          rw [hprod_eq, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
        have hrat_eq : 1 - gFun k * wFun k + wFun k * (1 - gFun k) = α := by
          rw [hw_k]
          calc 1 - gFun k * ((α - 1) / (1 - 2 * gFun k)) +
                  ((α - 1) / (1 - 2 * gFun k)) * (1 - gFun k)
              = 1 + (α - 1) * ((1 - 2 * gFun k) / (1 - 2 * gFun k)) := by ring
            _ = α := by rw [div_self h12.ne']; ring
        have hgw_lt1 : gFun k * wFun k < 1 := by
          rw [hw_k]; simpa [mul_div_assoc] using klCoord_strict_ratio_lt hα1 hD_def hη_pos hη_le k
        have hdiff_le : |1 - c⁻¹ * (gFun k * wFun k)| ≤
            (1 - gFun k * wFun k) + |c⁻¹ - 1| * (gFun k * wFun k) := by
          have hid : 1 - c⁻¹ * (gFun k * wFun k) =
              (1 - gFun k * wFun k) - (c⁻¹ - 1) * (gFun k * wFun k) := by ring
          have h1 : |1 - c⁻¹ * (gFun k * wFun k)| ≤
              |1 - gFun k * wFun k| + |(c⁻¹ - 1) * (gFun k * wFun k)| :=
            hid ▸ abs_sub _ _
          rw [abs_of_nonneg (sub_nonneg.2 hgw_lt1.le), abs_mul,
            abs_of_nonneg (mul_nonneg (hg_pos k).le hw_nonneg)] at h1
          exact h1
        have hw_le_alpha : wFun k ≤ α + 1 := by
          rw [hw_k]
          have hstep : (α - 1) / (1 - 2 * gFun k) =
              (α - 1) + 2 * (gFun k * (α - 1) / (1 - 2 * gFun k)) := by field_simp [h12.ne']; ring
          have hstrict := klCoord_strict_ratio_lt hα1 hD_def hη_pos hη_le k
          linarith
        have hmul_le : |c⁻¹ - 1| * wFun k ≤ δ := by
          have h1 : |c⁻¹ - 1| * wFun k ≤ (δ / (α + 1)) * (α + 1) :=
            mul_le_mul hcinv_diff.le hw_le_alpha hw_nonneg (by positivity)
          rwa [div_mul_cancel₀ _ (by linarith : α + 1 ≠ 0)] at h1
        have hsplit_z : c⁻¹ * wFun k * (1 - gFun k) =
            wFun k * (1 - gFun k) + (c⁻¹ - 1) * (wFun k * (1 - gFun k)) := by ring
        have hle_c : (c⁻¹ - 1) * (wFun k * (1 - gFun k)) ≤ |c⁻¹ - 1| * (wFun k * (1 - gFun k)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hw_nonneg (by linarith))
        rw [h1_sub, hzk_norm, hgk_val]
        linarith [show gFun k * wFun k + wFun k * (1 - gFun k) = wFun k by ring]
      · have hw_abs : |wFun k| = α - 1 := by
          simp only [wFun, hkN, ↓reduceIte]
          split_ifs
          · exact abs_of_nonneg hα_pos.le
          · rw [abs_neg]; exact abs_of_nonneg hα_pos.le
        have hzk_norm : ‖zN k‖ = c⁻¹ * (α - 1) := by
          rw [hzk_eq, RCLike.norm_ofReal, abs_mul, abs_of_pos (inv_pos.2 hc_pos), hw_abs]
        have h1_bd : ‖(1 : 𝕜) - g k * zN k‖ ≤ 1 + c⁻¹ * gFun k * (α - 1) :=
          (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_mul, hgk_val, hzk_norm]; ring)
        have hcinv_bd : c⁻¹ * (α - 1) ≤ (α - 1) + δ := by
          have h1 : (c⁻¹ - 1) * (α - 1) ≤ |c⁻¹ - 1| * (α - 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hα_pos.le
          have h2 : |c⁻¹ - 1| * (α - 1) ≤ (δ / (α + 1)) * (α + 1) :=
            mul_le_mul hcinv_diff.le (by linarith) hα_pos.le (by positivity)
          have h3 : (δ / (α + 1)) * (α + 1) = δ := by field_simp [show α + 1 ≠ 0 by linarith]
          linarith [show c⁻¹ * (α - 1) = (α - 1) + (c⁻¹ - 1) * (α - 1) by ring]
        rw [hgk_val]
        have h2 : c⁻¹ * gFun k * (α - 1) + ‖zN k‖ * (1 - gFun k) = c⁻¹ * (α - 1) := by
          rw [hzk_norm]; ring
        linarith
    refine (Y₀.relativeProjectionConstant_le_of_retraction PN
      (Submodule.hyperplaneRetraction_fix f hzN1)).trans ?_
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hPN_le
  by_contra hgt; push Not at hgt
  have hfin : Y₀.relativeProjectionConstant < ⊤ :=
    (h_toReal_le (1 / 2) (by norm_num) le_rfl).trans_lt ENNReal.ofReal_lt_top
  set r : ℝ := Y₀.relativeProjectionConstant.toReal
  have hr_gt : α < r := by
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin.ne).2 hgt
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  set δ : ℝ := min ((r - α) / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have htoReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_toReal_le δ hδ_pos (min_le_right _ _))
  rw [ENNReal.toReal_ofReal (by linarith)] at htoReal
  have hδ_le : δ ≤ (r - α) / 2 := min_le_left _ _
  linarith [show r ≤ α + δ from htoReal]

/-- **Main combined theorem (`α ∈ (1, 2]`):** Over `𝕜 ∈ {ℝ, ℂ}` and for every real `α ∈ (1, 2]`,
there exists a closed hyperplane `Y₀ ⊆ ℓ_∞(ℕ, 𝕜)` whose relative projection constant equals
`ENNReal.ofReal α` and is not attained by any continuous linear retraction onto `Y₀`. -/
theorem exists_closed_hyperplane_lp_infty_relativeProjectionConstant_not_attained
    (𝕜 : Type u) [RCLike 𝕜] {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      IsClosed (Y₀ : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) ∧
      Y₀.relativeProjectionConstant = ENNReal.ofReal α ∧
      ¬ Y₀.IsRelativeProjConstAttained := by
  rcases eq_or_lt_of_le hα2 with rfl | hα_lt2
  · simpa using exists_closed_hyperplane_lp_infty_two_not_attained 𝕜
  have hα_pos : 0 < α - 1 := sub_pos.2 hα1
  set D : ℝ := 1 / (α - 1) - 1
  have hD_pos : 0 < D := by
    have h1 : 1 < 1 / (α - 1) := (lt_div_iff₀ hα_pos).2 (by linarith); linarith
  set η : ℝ := min (D / 2) (1 / 16)
  have hη_pos : 0 < η := lt_min (half_pos hD_pos) (by norm_num)
  have hη_le : η ≤ D / 2 := min_le_left _ _
  have hη_small : η ≤ 1 / 16 := min_le_right _ _
  set gFun : ℕ → ℝ := klCoord D η
  have hg_pos : ∀ k : ℕ, 0 < gFun k := klCoord_pos hη_pos hη_le
  have hg_summable : Summable gFun := klCoord_summable hη_pos hη_le hη_small
  have hg_tsum_lt : ∑' k : ℕ, gFun k < 1 := klCoord_tsum_lt_one hη_pos hη_le hη_small
  set s : ℝ := 1 - ∑' k : ℕ, gFun k
  have hs_pos : 0 < s := sub_pos.2 hg_tsum_lt
  have hcal : ∑' k : ℕ, gFun k / (1 - 2 * gFun k) + s = 1 / (α - 1) := by
    have hsplit : (fun k : ℕ ↦ gFun k / (1 - 2 * gFun k)) =
        fun k : ℕ ↦ klDelta D η k + gFun k := by ext k; exact klCoord_quad hη_pos hη_le k
    rw [hsplit, (klDelta_summable D η).tsum_add hg_summable, klDelta_tsum]; simp only [s, D]; ring
  let g : lp (fun _ : ℕ ↦ 𝕜) 1 := ⟨fun k ↦ ((gFun k : ℝ) : 𝕜), by
    change Memℓp (fun k ↦ ((gFun k : ℝ) : 𝕜)) 1
    rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
    simpa [RCLike.norm_ofReal, abs_of_nonneg (hg_pos _).le] using hg_summable⟩
  have hg_norm : ‖g‖ = ∑' k : ℕ, gFun k := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
    simp [g, abs_of_nonneg (hg_pos _).le]
  let f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := lp.l1ToDualInfty g + klSingular 𝕜 s
  have hf_norm : ‖f‖ = 1 := by
    rw [lp.norm_l1ToDualInfty_add_singular g (klSingular_singular s), hg_norm,
      norm_klSingular hs_pos.le]; simp [s]
  let Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := LinearMap.ker f.toLinearMap
  have hgt_alpha : ∀ P : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y₀, (∀ y : Y₀, P y = y) → α < ‖P‖ :=
    kl_retraction_norm_gt hα1 hη_pos hη_le hη_small hs_pos hcal g (fun _ ↦ rfl) hf_norm
  have hconst_ge : ENNReal.ofReal α ≤ Y₀.relativeProjectionConstant :=
    Submodule.le_relativeProjectionConstant_iff.2 fun P hP ↦
      (ofReal_norm P).symm ▸ ENNReal.ofReal_le_ofReal (hgt_alpha P hP).le
  have hconst_le : Y₀.relativeProjectionConstant ≤ ENNReal.ofReal α :=
    kl_retraction_norm_le hα1 hα_lt2 rfl hη_pos hη_le hη_small hcal g (fun _ ↦ rfl) hf_norm
  refine ⟨Y₀, isClosed_eq f.continuous continuous_const, le_antisymm hconst_le hconst_ge, ?_⟩
  rw [Submodule.isRelativeProjConstAttained_iff]
  rintro ⟨P, hP, hPnorm⟩
  have hPα : ‖P‖ = α := by
    have hof := congrArg ENNReal.toReal hPnorm
    rwa [le_antisymm hconst_le hconst_ge, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg P), ENNReal.toReal_ofReal (by linarith)] at hof
  exact not_lt_of_ge hPα.le (hgt_alpha P hP)

/-- **Injectivity separation (`α ∈ (1, 2]`):** Over `𝕜 ∈ {ℝ, ℂ}` and for every real `α ∈ (1, 2]`,
there exists a closed hyperplane `Y₀ ⊆ ℓ_∞(ℕ, 𝕜)` that is `(α⁺)`-injective and not `α`-injective. -/
theorem exists_closed_hyperplane_lp_infty_isBanachPlusInjective_not_isBanachInjective
    (𝕜 : Type u) [RCLike 𝕜] {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ Y₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      IsClosed (Y₀ : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) ∧
      IsBanachPlusInjective 𝕜 α Y₀ ∧ ¬ IsBanachInjective 𝕜 α Y₀ := by
  obtain ⟨Y₀, hclosed, hconst, hnot⟩ :=
    exists_closed_hyperplane_lp_infty_relativeProjectionConstant_not_attained 𝕜 hα1 hα2
  exact ⟨Y₀, hclosed, Submodule.isBanachPlusInjective_and_not_isBanachInjective_of_eq_ofReal
    (isBanachInjective_lp_infty ℕ) (by linarith) hconst hnot⟩

end KaniaLewicki

end NormedSpace
