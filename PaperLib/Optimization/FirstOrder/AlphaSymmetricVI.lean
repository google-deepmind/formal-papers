module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Optimization.GameTheory.VariationalInequality

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $\alpha$-Symmetric Smoothness, $p$-Quasi-Sharpness, and Variational Inequality Geometry

Domain-agnostic infrastructure on real inner product spaces and metric spaces for variational
inequalities with $\alpha$-symmetric generalized-smooth operators and $p$-quasi-sharp solution
sets:

1. **$\alpha$-symmetric generalized smoothness** (`Optimization.IsAlphaSymmetricSmoothOn`):
   operators satisfying
   $\|F(u) - F(v)\| \le (L_0 + L_1 \sup_{\theta \in [0, 1]} \|F(\theta u + (1 - \theta) v)\|^\alpha)
   \|u - v\|$ on convex sets, together with segment-supremum attainment for continuous operators,
   the Chen–Zhang–Jadbabaie–Sra two-point polynomial bound for $\alpha \in (0, 1)$
   (`Optimization.IsAlphaSymmetricSmoothOn.norm_sub_le_of_lt_one`), the exponential $(L_0, L_1)$
   characterization for $\alpha = 1$ (`Optimization.isAlphaSymmetricSmoothOn_one_iff`), and the
   inflated-constant converse for $\alpha \in (0, 1)$
   (`Optimization.IsAlphaSymmetricSmoothOn.of_rpow_bound`).
2. **$p$-quasi-sharpness and solution-set geometry** (`Optimization.IsQuasiSharpOn`): error-bound
   operators satisfying $\mu\,\mathrm{dist}^p(u, U^*) \le \langle F(u), u - u^*\rangle$ for all
   $u \in U$ and $u^* \in U^*$, closedness of the variational inequality solution set $U^*$ for
   continuous operators on closed sets (`Optimization.isClosed_setOf_isVariationalInequalitySol`),
   and nearest-point existence in closed nonempty sets of proper spaces
   (`Optimization.exists_norm_sub_eq_infDist_of_isClosed`).
3. **Hilbert projection descent, variable-coefficient Polyak recurrences, and Fejér cluster
   convergence**: the Pythagorean-type projection contraction
   $\|u - P_K(v)\|^2 \le \|u - v\|^2 - \|v - P_K(v)\|^2$
   (`GameTheory.norm_sub_hilbertProjection_sq_le`), Polyak's variable-coefficient power-law descent
   bound for $v_{k+1} \le v_k - a_k v_k^{1+q}$ (`Optimization.power_seq_descent_le`), and full
   convergence of Fejér monotone sequences in proper metric spaces whose accumulation points lie in
   the target set (`Metric.IsFejerMonotone.tendsto_of_clusterPoint`).
4. **Nontrivial positive and sharpness witnesses**: the non-Lipschitz cubic operator $x \mapsto x^3$
   on $\mathbb{R}$ (`Optimization.exists_isAlphaSymmetricSmoothOn_not_lipschitz_witness`) and a
   sharpness counterexample showing that the $\alpha \in (0, 1)$ polynomial growth inequality
   does not imply $\alpha$-symmetric smoothness with the uninflated constants $(L_0, L_1)$
   (`Optimization.exists_not_isAlphaSymmetricSmoothOn_of_rpow_bound`).

## Main declarations

- `Optimization.IsAlphaSymmetricSmoothOn`, `Optimization.isAlphaSymmetricSmoothOn_def`,
  `Optimization.isAlphaSymmetricSmoothOn_iff`,
  `Optimization.IsAlphaSymmetricSmoothOn.norm_sub_le`,
  `Optimization.IsAlphaSymmetricSmoothOn.norm_sub_le_max`.
- `Optimization.alphaSmoothK0`, `Optimization.alphaSmoothK1`, `Optimization.alphaSmoothK2`,
  `Optimization.IsAlphaSymmetricSmoothOn.norm_sub_le_of_lt_one`,
  `Optimization.IsAlphaSymmetricSmoothOn.norm_sub_le_of_eq_one`,
  `Optimization.isAlphaSymmetricSmoothOn_one_iff`,
  `Optimization.IsAlphaSymmetricSmoothOn.of_rpow_bound`.
- `Optimization.IsQuasiSharpOn`, `Optimization.isQuasiSharpOn_def`,
  `Optimization.isQuasiSharpOn_iff`, `Optimization.IsQuasiSharpOn.mul_infDist_rpow_le_inner`,
  `Optimization.isClosed_setOf_isVariationalInequalitySol`,
  `Optimization.exists_norm_sub_eq_infDist_of_isClosed`.
- `GameTheory.norm_sub_hilbertProjection_sq_le`, `Optimization.power_seq_descent_le`,
  `Metric.IsFejerMonotone.tendsto_of_clusterPoint`.
- `Optimization.exists_isAlphaSymmetricSmoothOn_not_lipschitz_witness`,
  `Optimization.exists_not_isAlphaSymmetricSmoothOn_of_rpow_bound`.

## References

* Zhaoyang Chu, Hongwei Liu, Yakui Huang, *Parameter-Free Adaptive Extragradient Methods for
  Generalized-Smooth Variational Inequalities*, arXiv:2610.14839 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped InnerProductSpace Topology

namespace Optimization

private lemma nonempty_segment_image {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H → H) (u v : H) (α : ℝ) :
    ((fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖ ^ α) '' Icc (0 : ℝ) 1).Nonempty :=
  ⟨‖F ((0 : ℝ) • u + (1 - (0 : ℝ)) • v)‖ ^ α, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩

private lemma continuousOn_segment_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hconv : Convex ℝ U) {F : H → H} (hcont : ContinuousOn F U)
    {u v : H} (hu : u ∈ U) (hv : v ∈ U) :
    ContinuousOn (fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖) (Icc (0 : ℝ) 1) := by
  refine ContinuousOn.norm (hcont.comp ?_ fun θ hθ ↦ hconv hu hv hθ.1 (sub_nonneg.mpr hθ.2)
    (add_sub_cancel θ 1))
  exact ((continuous_id.smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn

section AlphaSmoothDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `F : H → H` on a real inner product space is `(L₀, L₁, α)`-symmetric generalized
smooth on `U : Set H` if for all `u, v ∈ U`,
`‖F u - F v‖ ≤ (L₀ + L₁ * sSup ((fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖ ^ α) '' Icc 0 1)) *
  ‖u - v‖`. -/
def IsAlphaSymmetricSmoothOn (U : Set H) (L₀ L₁ α : ℝ) (F : H → H) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U,
    ‖F u - F v‖ ≤
      (L₀ + L₁ * sSup ((fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖ ^ α) '' Icc (0 : ℝ) 1)) *
        ‖u - v‖

/-- Definitional unfolding of `Optimization.IsAlphaSymmetricSmoothOn`. -/
lemma isAlphaSymmetricSmoothOn_def (U : Set H) (L₀ L₁ α : ℝ) (F : H → H) :
    IsAlphaSymmetricSmoothOn U L₀ L₁ α F =
      (∀ u ∈ U, ∀ v ∈ U,
        ‖F u - F v‖ ≤
          (L₀ + L₁ * sSup ((fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖ ^ α) '' Icc (0 : ℝ) 1)) *
            ‖u - v‖) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsAlphaSymmetricSmoothOn`. -/
@[simp, grind =]
lemma isAlphaSymmetricSmoothOn_iff {U : Set H} {L₀ L₁ α : ℝ} {F : H → H} :
    IsAlphaSymmetricSmoothOn U L₀ L₁ α F ↔
      ∀ u ∈ U, ∀ v ∈ U,
        ‖F u - F v‖ ≤
          (L₀ + L₁ * sSup ((fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖ ^ α) '' Icc (0 : ℝ) 1)) *
            ‖u - v‖ :=
  Iff.rfl

/-- If `‖F (θ • u + (1 - θ) • v)‖ ^ α ≤ M` for all `θ ∈ [0, 1]` and `0 ≤ L₁`, then an
`IsAlphaSymmetricSmoothOn` operator satisfies `‖F u - F v‖ ≤ (L₀ + L₁ * M) * ‖u - v‖`. -/
theorem IsAlphaSymmetricSmoothOn.norm_sub_le {U : Set H} {L₀ L₁ α : ℝ} {F : H → H}
    (hF : IsAlphaSymmetricSmoothOn U L₀ L₁ α F) (hL₁ : 0 ≤ L₁) {u v : H} (hu : u ∈ U)
    (hv : v ∈ U) {M : ℝ} (hM : ∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • u + (1 - θ) • v)‖ ^ α ≤ M) :
    ‖F u - F v‖ ≤ (L₀ + L₁ * M) * ‖u - v‖ := by
  have hsup : sSup ((fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖ ^ α) '' Icc (0 : ℝ) 1) ≤ M :=
    csSup_le (nonempty_segment_image F u v α) (by rintro _ ⟨θ, hθ, rfl⟩; exact hM θ hθ)
  refine (hF u hu v hv).trans ?_
  gcongr

/-- For a continuous operator `F` on a convex set `U` satisfying `IsAlphaSymmetricSmoothOn`, the
segment supremum is attained at some `θ₀ ∈ [0, 1]` maximizing `θ ↦ ‖F (θ • u + (1 - θ) • v)‖`. -/
theorem IsAlphaSymmetricSmoothOn.norm_sub_le_max {U : Set H} {L₀ L₁ α : ℝ} {F : H → H}
    (hconv : Convex ℝ U) (hcont : ContinuousOn F U) (hF : IsAlphaSymmetricSmoothOn U L₀ L₁ α F)
    (hL₁ : 0 ≤ L₁) (hα : 0 ≤ α) {u v : H} (hu : u ∈ U) (hv : v ∈ U) :
    ∃ θ₀ ∈ Icc (0 : ℝ) 1,
      (∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • u + (1 - θ) • v)‖ ≤ ‖F (θ₀ • u + (1 - θ₀) • v)‖) ∧
        ‖F u - F v‖ ≤ (L₀ + L₁ * ‖F (θ₀ • u + (1 - θ₀) • v)‖ ^ α) * ‖u - v‖ := by
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
    (continuousOn_segment_norm hconv hcont hu hv)
  refine ⟨θ₀, hθ₀, fun θ hθ ↦ hmax hθ, hF.norm_sub_le hL₁ hu hv fun θ hθ ↦ ?_⟩
  exact Real.rpow_le_rpow (norm_nonneg _) (hmax hθ) hα

end AlphaSmoothDef

section TwoPointBounds

/-- First polynomial growth constant `K₀ = L₀ * (2 ^ (α ^ 2 / (1 - α)) + 1)` in the two-point
characterization of `α`-symmetric smoothness for `α ∈ (0, 1)`. -/
noncomputable def alphaSmoothK0 (L₀ α : ℝ) : ℝ :=
  L₀ * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) + 1)

/-- Second polynomial growth constant `K₁ = L₁ * 2 ^ (α ^ 2 / (1 - α))` in the two-point
characterization of `α`-symmetric smoothness for `α ∈ (0, 1)`. -/
noncomputable def alphaSmoothK1 (L₁ α : ℝ) : ℝ :=
  L₁ * (2 : ℝ) ^ (α ^ 2 / (1 - α))

/-- Third polynomial growth constant
`K₂ = L₁ ^ (1 / (1 - α)) * 2 ^ (α ^ 2 / (1 - α)) * 3 ^ α * (1 - α) ^ (α / (1 - α))`
in the two-point characterization of `α`-symmetric smoothness for `α ∈ (0, 1)`. -/
noncomputable def alphaSmoothK2 (L₁ α : ℝ) : ℝ :=
  L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α *
    (1 - α) ^ (α / (1 - α))

/-- Definitional unfolding of `Optimization.alphaSmoothK0`. -/
lemma alphaSmoothK0_def (L₀ α : ℝ) :
    alphaSmoothK0 L₀ α = L₀ * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) + 1) := rfl

/-- Definitional unfolding of `Optimization.alphaSmoothK1`. -/
lemma alphaSmoothK1_def (L₁ α : ℝ) :
    alphaSmoothK1 L₁ α = L₁ * (2 : ℝ) ^ (α ^ 2 / (1 - α)) := rfl

/-- Definitional unfolding of `Optimization.alphaSmoothK2`. -/
lemma alphaSmoothK2_def (L₁ α : ℝ) :
    alphaSmoothK2 L₁ α = L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α *
      (1 - α) ^ (α / (1 - α)) := rfl

private lemma antideriv_sub_le_of_nonneg_antitone {Φ f : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt Φ (f x) x) (hf_pos : ∀ x, 0 < f x)
    (hf_anti : AntitoneOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Φ b - Φ a ≤ max (b - a) 0 * f a := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [max_eq_left (sub_nonneg.mpr hab.le)]
    have hcd : ContinuousOn Φ (Icc a b) := fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
    have hdb : ∀ x ∈ Ioo a b, HasDerivAt Φ (f x) x := fun x _ ↦ hderiv x
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ f hab hcd hdb
    have hfa : f c ≤ f a := hf_anti ha (ha.trans hc.1.le) hc.1.le
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
    rw [← hslope]
    exact (mul_le_mul_of_nonneg_right hfa (sub_nonneg.mpr hab.le)).trans_eq (mul_comm _ _)
  · simp
  · rw [max_eq_right (sub_nonpos.mpr hba.le), zero_mul]
    have hcd : ContinuousOn Φ (Icc b a) := fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
    have hdb : ∀ x ∈ Ioo b a, HasDerivAt Φ (f x) x := fun x _ ↦ hderiv x
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Φ f hba hcd hdb
    rw [eq_div_iff (sub_pos.mpr hba).ne'] at hslope
    linarith [mul_pos (hf_pos c) (sub_pos.mpr hba)]

private lemma integral_segment_inv_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : Set H} (hconv : Convex ℝ U) {F : H → H} (hcont : ContinuousOn F U)
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL_pos : 0 < L₀ + L₁) (hα0 : 0 < α)
    (hF : IsAlphaSymmetricSmoothOn U L₀ L₁ α F) {y y' : H} (hy : y ∈ U) (hy' : y' ∈ U)
    (θ₀ : ℝ) (hθ₀ : θ₀ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ s in ‖F y'‖..‖F (θ₀ • y + (1 - θ₀) • y')‖, (L₀ + L₁ * (max s 0 + ε) ^ α)⁻¹ ≤
      ‖y - y'‖ := by
  set z : H := θ₀ • y + (1 - θ₀) • y'
  have hz_mem : z ∈ U := hconv hy hy' hθ₀.1 (sub_nonneg.mpr hθ₀.2) (add_sub_cancel θ₀ 1)
  rcases eq_or_lt_of_le (norm_nonneg (y - y')) with hd0 | hd_pos
  · have hy_eq : y = y' := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
    have hz_eq : z = y' := by simp only [z, hy_eq, ← add_smul, add_sub_cancel, one_smul]
    simp [hy_eq, hz_eq]
  rcases eq_or_lt_of_le hθ₀.1 with rfl | hθ₀_pos
  · have hz_eq : z = y' := by simp [z]
    simp [hz_eq]
  · let g : ℝ → ℝ := fun θ ↦ ‖F (θ • y + (1 - θ) • y')‖
    have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := continuousOn_segment_norm hconv hcont hy hy'
    have hg_uc : UniformContinuousOn g (Icc (0 : ℝ) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hg_uc ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
    set N : ℕ := N₀ + 1
    have hN : (1 : ℝ) / N < δ := by
      push_cast [N]
      exact hN₀
    have hN_pos : 0 < N := Nat.succ_pos N₀
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    let f : ℝ → ℝ := fun s ↦ (L₀ + L₁ * (max s 0 + ε) ^ α)⁻¹
    have hf_base_pos : ∀ s, 0 < L₀ + L₁ * (max s 0 + ε) ^ α := by
      intro s
      have hsε : 0 < max s 0 + ε := lt_of_lt_of_le hε (by linarith [le_max_right s 0])
      have hpow : 0 < (max s 0 + ε) ^ α := Real.rpow_pos_of_pos hsε α
      rcases lt_or_eq_of_le hL₀ with h0 | rfl
      · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg hL₁ hpow.le)
      · rw [zero_add] at hL_pos ⊢
        exact mul_pos hL_pos hpow
    have hf_pos : ∀ s, 0 < f s := fun s ↦ inv_pos.mpr (hf_base_pos s)
    have hf_cont : Continuous f := by
      refine Continuous.inv₀ (continuous_const.add (continuous_const.mul ?_))
        fun s ↦ (hf_base_pos s).ne'
      refine ((continuous_id.max continuous_const).add continuous_const).rpow_const fun s ↦ ?_
      have hpos : 0 < max s 0 + ε := add_pos_of_nonneg_of_pos (le_max_right s 0) hε
      exact Or.inl hpos.ne'
    have hf_anti : AntitoneOn f (Ici 0) := by
      intro a ha b hb hab
      rw [Set.mem_Ici] at ha hb
      refine inv_anti₀ (hf_base_pos a) ?_
      rw [max_eq_left ha, max_eq_left hb]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) hα0.le) hL₁) L₀
    let Φ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f s
    have hderiv : ∀ x, HasDerivAt Φ (f x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
    let s : ℕ → ℝ := fun k ↦ (k : ℝ) / N * θ₀
    have hs_mem : ∀ k ≤ N, s k ∈ Icc (0 : ℝ) 1 := by
      intro k hk
      refine ⟨by positivity, ?_⟩
      calc s k = ((k : ℝ) / N) * θ₀ := rfl
        _ ≤ 1 * 1 := mul_le_mul ((div_le_one hN_real).mpr (Nat.cast_le.mpr hk))
            hθ₀.2 hθ₀.1 zero_le_one
        _ = 1 := one_mul 1
    let w : ℕ → H := fun k ↦ s k • y + (1 - s k) • y'
    have hw_mem : ∀ k ≤ N, w k ∈ U := fun k hk ↦
      hconv hy hy' (hs_mem k hk).1 (sub_nonneg.mpr (hs_mem k hk).2) (add_sub_cancel (s k) 1)
    have hstep : ∀ k < N, Φ (g (s (k + 1))) - Φ (g (s k)) ≤ (s (k + 1) - s k) * ‖y - y'‖ := by
      intro k hk
      have hk_le : k ≤ N := hk.le
      have hk1_le : k + 1 ≤ N := hk
      have hs_diff : s (k + 1) - s k = θ₀ / N := by
        simp only [s, Nat.cast_add, Nat.cast_one]
        ring
      have hs_lt : |s (k + 1) - s k| < δ := by
        rw [hs_diff, abs_of_pos (div_pos hθ₀_pos hN_real)]
        calc θ₀ / N ≤ 1 / N := div_le_div_of_nonneg_right hθ₀.2 hN_real.le
          _ < δ := hN
      have hsub_le : g (s (k + 1)) - g (s k) ≤
          (L₀ + L₁ * (g (s k) + ε) ^ α) * ((s (k + 1) - s k) * ‖y - y'‖) := by
        have htri : g (s (k + 1)) - g (s k) ≤ ‖F (w (k + 1)) - F (w k)‖ :=
          norm_sub_norm_le (F (w (k + 1))) (F (w k))
        have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, ‖F (θ • w (k + 1) + (1 - θ) • w k)‖ ^ α ≤
            (g (s k) + ε) ^ α := by
          intro θ hθ
          set τ : ℝ := θ * s (k + 1) + (1 - θ) * s k
          have hvec : θ • w (k + 1) + (1 - θ) • w k = τ • y + (1 - τ) • y' := by
            simp only [w, τ, smul_add, smul_smul]
            rw [add_add_add_comm]
            congr 1
            · rw [← add_smul]
            · rw [← add_smul]
              congr 1
              ring
          have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := by
            have h1 : s k ≤ s (k + 1) := by linarith [div_pos hθ₀_pos hN_real]
            refine ⟨by nlinarith [hθ.1, hθ.2, (hs_mem k hk_le).1, (hs_mem (k + 1) hk1_le).1], ?_⟩
            nlinarith [hθ.1, hθ.2, (hs_mem k hk_le).2, (hs_mem (k + 1) hk1_le).2]
          have hτ_dist : dist τ (s k) < δ := by
            rw [Real.dist_eq, show τ - s k = θ * (s (k + 1) - s k) by simp only [τ]; ring,
              abs_mul, abs_of_nonneg hθ.1]
            calc θ * |s (k + 1) - s k| ≤ 1 * |s (k + 1) - s k| :=
                mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)
              _ = |s (k + 1) - s k| := one_mul _
              _ < δ := hs_lt
          have hg_close : g τ < g (s k) + ε := by
            have hd := hδ τ hτ_mem (s k) (hs_mem k hk_le) hτ_dist
            rw [Real.dist_eq] at hd
            linarith [(le_abs_self (g τ - g (s k))).trans_lt hd]
          rw [hvec]
          exact Real.rpow_le_rpow (norm_nonneg _) hg_close.le hα0.le
        have hF_step := hF.norm_sub_le hL₁ (hw_mem (k + 1) hk1_le) (hw_mem k hk_le) hseg
        have hw_diff : w (k + 1) - w k = (s (k + 1) - s k) • (y - y') := by
          simp only [w, sub_smul, smul_sub]
          abel
        have hnorm_w : ‖w (k + 1) - w k‖ = (s (k + 1) - s k) * ‖y - y'‖ := by
          rw [hw_diff, norm_smul, Real.norm_of_nonneg (by linarith [div_pos hθ₀_pos hN_real])]
        exact htri.trans (hF_step.trans_eq (by rw [hnorm_w]))
      have hant : Φ (g (s (k + 1))) - Φ (g (s k)) ≤
          max (g (s (k + 1)) - g (s k)) 0 * f (g (s k)) :=
        antideriv_sub_le_of_nonneg_antitone hderiv hf_pos hf_anti (norm_nonneg _) (norm_nonneg _)
      have hbase_k : 0 < L₀ + L₁ * (g (s k) + ε) ^ α := by
        simpa [g, max_eq_left (norm_nonneg (F (s k • y + (1 - s k) • y')))] using
          hf_base_pos (g (s k))
      have hfk : f (g (s k)) = (L₀ + L₁ * (g (s k) + ε) ^ α)⁻¹ := by
        simp only [f]
        rw [max_eq_left (norm_nonneg _)]
      have hmax_le : max (g (s (k + 1)) - g (s k)) 0 ≤
          (L₀ + L₁ * (g (s k) + ε) ^ α) * ((s (k + 1) - s k) * ‖y - y'‖) :=
        max_le hsub_le (mul_nonneg hbase_k.le
          (mul_nonneg (by linarith [div_pos hθ₀_pos hN_real]) hd_pos.le))
      calc Φ (g (s (k + 1))) - Φ (g (s k))
          ≤ max (g (s (k + 1)) - g (s k)) 0 * f (g (s k)) := hant
        _ ≤ ((L₀ + L₁ * (g (s k) + ε) ^ α) * ((s (k + 1) - s k) * ‖y - y'‖)) *
              (L₀ + L₁ * (g (s k) + ε) ^ α)⁻¹ := by
            rw [hfk]
            exact mul_le_mul_of_nonneg_right hmax_le (inv_nonneg.mpr hbase_k.le)
        _ = (s (k + 1) - s k) * ‖y - y'‖ := by
            rw [mul_assoc, mul_comm ((s (k + 1) - s k) * ‖y - y'‖), ← mul_assoc,
              mul_inv_cancel₀ hbase_k.ne', one_mul]
    have hsum_le : Φ (g (s N)) - Φ (g (s 0)) ≤ (s N - s 0) * ‖y - y'‖ := by
      have htel1 : ∑ k ∈ range N, (Φ (g (s (k + 1))) - Φ (g (s k))) =
          Φ (g (s N)) - Φ (g (s 0)) :=
        sum_range_sub (fun k ↦ Φ (g (s k))) N
      have htel2 : ∑ k ∈ range N, (s (k + 1) - s k) * ‖y - y'‖ = (s N - s 0) * ‖y - y'‖ := by
        rw [← sum_mul, sum_range_sub s N]
      rw [← htel1, ← htel2]
      exact sum_le_sum fun k hk ↦ hstep k (mem_range.mp hk)
    have hs0 : s 0 = 0 := by simp [s]
    have hsN : s N = θ₀ := by simp [s, hN_real.ne']
    have hg0 : g 0 = ‖F y'‖ := by simp [g]
    have hgN : g θ₀ = ‖F z‖ := rfl
    have hint_eq : ∫ u in g 0..g θ₀, f u = Φ (g θ₀) - Φ (g 0) :=
      (intervalIntegral.integral_interval_sub_left
        (hf_cont.intervalIntegrable 0 (g θ₀)) (hf_cont.intervalIntegrable 0 (g 0))).symm
    rw [hg0, hgN] at hint_eq
    rw [hs0, hsN, hg0, hgN] at hsum_le
    rw [hint_eq]
    exact hsum_le.trans (by nlinarith [hθ₀.2, norm_nonneg (y - y')])

private lemma rpow_add_le_of_pos_lt_one {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [hα0.ne']
  · have h1 : a ≤ a + b := le_add_of_nonneg_right hb
    have h2 : b ≤ a + b := le_add_of_nonneg_left ha
    have ha_le : (a / (a + b)) ≤ (a / (a + b)) ^ α := by
      have h01 : 0 ≤ a / (a + b) := div_nonneg ha hab_pos.le
      have h1' : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr h1
      exact Real.self_le_rpow_of_le_one h01 h1' hα1.le
    have hb_le : (b / (a + b)) ≤ (b / (a + b)) ^ α := by
      have h01 : 0 ≤ b / (a + b) := div_nonneg hb hab_pos.le
      have h1' : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr h2
      exact Real.self_le_rpow_of_le_one h01 h1' hα1.le
    have hsum : 1 ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
      have hdiv : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
      linarith
    rw [Real.div_rpow ha hab_pos.le α, Real.div_rpow hb hab_pos.le α,
      ← add_div, one_le_div (Real.rpow_pos_of_pos hab_pos α)] at hsum
    exact hsum

private lemma inv_rpow_add_le_inv_alpha {x u α : ℝ} (hx : 0 ≤ x) (hu : 0 < u)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (2 : ℝ) ^ (α - 1) * (x + u) ^ (-α) ≤ (x ^ α + u ^ α) ^ (-1 : ℝ) := by
  have hxu_pos : 0 < x + u := by linarith
  have hp1 : 1 ≤ 1 / α := one_le_one_div hα0 hα1.le
  let x_nn : NNReal := ⟨x, hx⟩
  let u_nn : NNReal := ⟨u, hu.le⟩
  have hnn := NNReal.rpow_arith_mean_le_arith_mean2_rpow (1 / 2) (1 / 2)
    (x_nn ^ α) (u_nn ^ α) (add_halves 1) hp1
  have h1 : (x_nn ^ α) ^ (1 / α) = x_nn := by
    rw [← NNReal.rpow_mul, mul_one_div_cancel hα0.ne', NNReal.rpow_one]
  have h2 : (u_nn ^ α) ^ (1 / α) = u_nn := by
    rw [← NNReal.rpow_mul, mul_one_div_cancel hα0.ne', NNReal.rpow_one]
  rw [h1, h2] at hnn
  have hnn2 := NNReal.rpow_le_rpow hnn hα0.le
  rw [← NNReal.rpow_mul, one_div_mul_cancel hα0.ne', NNReal.rpow_one] at hnn2
  have hnn2' := NNReal.coe_le_coe.mpr hnn2
  have hx_val : (x_nn : ℝ) = x := rfl
  have hu_val : (u_nn : ℝ) = u := rfl
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
    NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, hx_val, hu_val] at hnn2'
  rw [← mul_add (1 / 2 : ℝ), ← mul_add (1 / 2 : ℝ),
    Real.mul_rpow (by norm_num) hxu_pos.le] at hnn2'
  have hpow_le : x ^ α + u ^ α ≤ (2 : ℝ) ^ (1 - α) * (x + u) ^ α := by
    have h2_eq : (2 : ℝ) ^ (1 - α) = 2 * (1 / 2 : ℝ) ^ α := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one, one_div, Real.inv_rpow zero_le_two,
        div_eq_mul_inv]
    rw [h2_eq]
    linarith
  have hlhs_pos : 0 < x ^ α + u ^ α := by positivity
  rw [Real.rpow_neg_one, le_inv_comm₀ (by positivity) hlhs_pos]
  calc x ^ α + u ^ α ≤ (2 : ℝ) ^ (1 - α) * (x + u) ^ α := hpow_le
    _ = ((2 : ℝ) ^ (α - 1) * (x + u) ^ (-α))⁻¹ := by
      rw [mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hxu_pos.le, neg_sub, neg_neg]

private lemma two_pow_alpha_le_k2_factor {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have h2_le_3 : (2 : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
    Real.rpow_le_rpow zero_le_two (by norm_num) hα0.le
  have hpow_ge : 1 ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) :=
    Real.one_le_rpow one_le_two (div_nonneg (sq_nonneg α) h1mα.le)
  calc (2 : ℝ) ^ α = 1 * (2 : ℝ) ^ α := (one_mul _).symm
    _ ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α :=
      mul_le_mul hpow_ge h2_le_3 (Real.rpow_nonneg zero_le_two α)
        (Real.rpow_nonneg zero_le_two _)

private lemma two_pow_two_sub_alpha_le {α : ℝ} (hα1 : α < 1) :
    (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [div_le_div_iff_of_pos_right h1mα]
  nlinarith

private lemma two_pow_mid_le_k2_factor {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * (2 : ℝ) ^ α ≤
      (2 : ℝ) ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α := by
  have h2_le_3 : (2 : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
    Real.rpow_le_rpow zero_le_two (by norm_num) hα0.le
  exact mul_le_mul (two_pow_two_sub_alpha_le hα1) h2_le_3
    (Real.rpow_nonneg zero_le_two α) (Real.rpow_nonneg zero_le_two _)

/-- **Chen–Zhang–Jadbabaie–Sra two-point polynomial bound** for `α`-symmetric smooth operators
with `α ∈ (0, 1)`: if `F` is continuous and `IsAlphaSymmetricSmoothOn U L₀ L₁ α F` on a convex
set `U` with `L₀, L₁ ≥ 0` and `α ∈ (0, 1)`, then for all `y, y' ∈ U`,
`‖F y - F y'‖ ≤ ‖y - y'‖ * (alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α +
  alphaSmoothK2 L₁ α * ‖y - y'‖ ^ (α / (1 - α)))`. -/
theorem IsAlphaSymmetricSmoothOn.norm_sub_le_of_lt_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Set H} (hconv : Convex ℝ U) {F : H → H} (hcont : ContinuousOn F U)
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α < 1)
    (hF : IsAlphaSymmetricSmoothOn U L₀ L₁ α F) {y y' : H} (hy : y ∈ U) (hy' : y' ∈ U) :
    ‖F y - F y'‖ ≤
      ‖y - y'‖ * (alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α +
        alphaSmoothK2 L₁ α * ‖y - y'‖ ^ (α / (1 - α))) := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hK0_nonneg : 0 ≤ alphaSmoothK0 L₀ α :=
    mul_nonneg hL₀ (add_nonneg (Real.rpow_nonneg zero_le_two _) zero_le_one)
  have hK1_nonneg : 0 ≤ alphaSmoothK1 L₁ α := mul_nonneg hL₁ (Real.rpow_nonneg zero_le_two _)
  have hK2_nonneg : 0 ≤ alphaSmoothK2 L₁ α := by
    dsimp [alphaSmoothK2]; positivity
  have hK0_ge : L₀ ≤ alphaSmoothK0 L₀ α := by
    dsimp [alphaSmoothK0]
    nlinarith [Real.one_le_rpow one_le_two (div_nonneg (sq_nonneg α) h1mα.le)]
  have hK1_ge : L₁ ≤ alphaSmoothK1 L₁ α := by
    dsimp [alphaSmoothK1]
    nlinarith [Real.one_le_rpow one_le_two (div_nonneg (sq_nonneg α) h1mα.le)]
  obtain ⟨θ₀, hθ₀, _, hmax_norm⟩ := hF.norm_sub_le_max hconv hcont hL₁ hα0.le hy hy'
  set z : H := θ₀ • y + (1 - θ₀) • y'
  set M : ℝ := ‖F z‖
  set d : ℝ := ‖y - y'‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  rcases eq_or_lt_of_le hL₁ with rfl | hL₁_pos
  · simp only [zero_mul, add_zero] at hmax_norm
    have hterm1 : 0 ≤ alphaSmoothK1 0 α * ‖F y'‖ ^ α := by positivity
    have hterm2 : 0 ≤ alphaSmoothK2 0 α * d ^ (α / (1 - α)) := by positivity
    calc ‖F y - F y'‖ ≤ L₀ * d := hmax_norm
      _ ≤ d * (alphaSmoothK0 L₀ α + alphaSmoothK1 0 α * ‖F y'‖ ^ α +
            alphaSmoothK2 0 α * d ^ (α / (1 - α))) := by
        rw [mul_comm L₀ d]
        exact mul_le_mul_of_nonneg_left (by linarith) hd_nonneg
  · have hL_pos : 0 < L₀ + L₁ := by linarith
    rcases le_total M ‖F y'‖ with hMy' | hy'M
    · have hpow_le : M ^ α ≤ ‖F y'‖ ^ α := Real.rpow_le_rpow hM_nonneg hMy' hα0.le
      calc ‖F y - F y'‖ ≤ (L₀ + L₁ * M ^ α) * d := hmax_norm
        _ ≤ (alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α +
              alphaSmoothK2 L₁ α * d ^ (α / (1 - α))) * d := by
          refine mul_le_mul_of_nonneg_right ?_ hd_nonneg
          have hmul1 : L₁ * M ^ α ≤ alphaSmoothK1 L₁ α * ‖F y'‖ ^ α :=
            mul_le_mul hK1_ge hpow_le (Real.rpow_nonneg hM_nonneg α) hK1_nonneg
          linarith [mul_nonneg hK2_nonneg (Real.rpow_nonneg hd_nonneg (α / (1 - α)))]
        _ = d * (alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α +
              alphaSmoothK2 L₁ α * d ^ (α / (1 - α))) := mul_comm _ _
    · set x : ℝ := (L₀ / L₁) ^ (1 / α)
      have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (div_nonneg hL₀ hL₁_pos.le) _
      have hx_pow : x ^ α = L₀ / L₁ := by
        rw [← Real.rpow_mul (div_nonneg hL₀ hL₁_pos.le), one_div_mul_cancel hα0.ne',
          Real.rpow_one]
      have hL₀_eq : L₀ = L₁ * x ^ α := by rw [hx_pow, mul_div_cancel₀ L₀ hL₁_pos.ne']
      have h_eps : ∀ ε : ℝ, 0 < ε →
          (x + M + ε) ^ (1 - α) ≤
            (x + ‖F y'‖ + ε) ^ (1 - α) + (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * d := by
        intro ε hε
        have hint := integral_segment_inv_le hconv hcont hL₀ hL₁_pos.le hL_pos hα0 hF hy hy'
          θ₀ hθ₀ hε
        let ψ : ℝ → ℝ := fun s ↦ (L₁ * (2 : ℝ) ^ (1 - α))⁻¹ * (1 - α)⁻¹ * (x + s + ε) ^ (1 - α)
        let ψ' : ℝ → ℝ := fun s ↦ (L₁ * (2 : ℝ) ^ (1 - α))⁻¹ * (x + s + ε) ^ (-α)
        have hψ_deriv : ∀ s ∈ uIcc ‖F y'‖ M, HasDerivAt ψ (ψ' s) s := by
          intro s hs
          rw [uIcc_of_le hy'M, Set.mem_Icc] at hs
          have hbase_pos : 0 < x + s + ε := by linarith [norm_nonneg (F y')]
          have hd1 : HasDerivAt (fun t ↦ x + t + ε) 1 s :=
            ((hasDerivAt_id s).const_add x).add_const ε
          have hd2 : HasDerivAt (fun t ↦ (x + t + ε) ^ (1 - α))
              (1 * (1 - α) * (x + s + ε) ^ ((1 - α) - 1)) s :=
            hd1.rpow_const (Or.inl hbase_pos.ne')
          have hd3 := hd2.const_mul ((L₁ * (2 : ℝ) ^ (1 - α))⁻¹ * (1 - α)⁻¹)
          refine hd3.congr_deriv ?_
          dsimp [ψ']
          rw [show (1 - α) - 1 = -α by ring]
          field_simp [h1mα.ne', hL₁_pos.ne']
        have hψ'_cont : IntervalIntegrable ψ' volume ‖F y'‖ M := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hy'M]
          refine ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const ?_ fun s hs ↦ ?_)
          · exact (continuous_const.add continuous_id).add continuous_const |>.continuousOn
          · rw [Set.mem_Icc] at hs
            exact Or.inl (by linarith [hs.1, norm_nonneg (F y')])
        have hf_cont_on : IntervalIntegrable
            (fun s ↦ (L₀ + L₁ * (max s 0 + ε) ^ α)⁻¹) volume ‖F y'‖ M := by
          refine ContinuousOn.intervalIntegrable (Continuous.continuousOn ?_)
          refine Continuous.inv₀ (continuous_const.add (continuous_const.mul ?_)) fun s ↦ ?_
          · refine ((continuous_id.max continuous_const).add continuous_const).rpow_const fun s ↦ ?_
            have hpos : 0 < max s 0 + ε := add_pos_of_nonneg_of_pos (le_max_right s 0) hε
            exact Or.inl hpos.ne'
          · have hpos : 0 < max s 0 + ε := add_pos_of_nonneg_of_pos (le_max_right s 0) hε
            exact (add_pos_of_nonneg_of_pos hL₀ (mul_pos hL₁_pos (Real.rpow_pos_of_pos hpos α))).ne'
        have hmono_int : ∫ s in ‖F y'‖..M, ψ' s ≤
            ∫ s in ‖F y'‖..M, (L₀ + L₁ * (max s 0 + ε) ^ α)⁻¹ := by
          refine intervalIntegral.integral_mono_on hy'M hψ'_cont hf_cont_on fun s hs ↦ ?_
          have hs0 : 0 ≤ s := (norm_nonneg (F y')).trans hs.1
          rw [max_eq_left hs0]
          have hinv := inv_rpow_add_le_inv_alpha hx_nonneg (by linarith : 0 < s + ε) hα0 hα1
          have hmul_inv : L₀ + L₁ * (s + ε) ^ α = L₁ * (x ^ α + (s + ε) ^ α) := by
            rw [hL₀_eq, mul_add]
          rw [hmul_inv, mul_inv]
          dsimp [ψ']
          rw [show (L₁ * (2 : ℝ) ^ (1 - α))⁻¹ * (x + s + ε) ^ (-α) =
              L₁⁻¹ * ((2 : ℝ) ^ (α - 1) * (x + s + ε) ^ (-α)) by
            rw [mul_inv, ← Real.rpow_neg (by norm_num), neg_sub]; ring]
          have hpos_L1 : 0 ≤ L₁⁻¹ := inv_nonneg.mpr hL₁_pos.le
          have h1 : (2 : ℝ) ^ (α - 1) * (x + s + ε) ^ (-α) ≤ (x ^ α + (s + ε) ^ α)⁻¹ := by
            rw [add_assoc x s ε]
            simpa only [Real.rpow_neg_one] using hinv
          exact mul_le_mul_of_nonneg_left h1 hpos_L1
        have hftc : ∫ s in ‖F y'‖..M, ψ' s = ψ M - ψ ‖F y'‖ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ'_cont
        have hψ_le : ψ M - ψ ‖F y'‖ ≤ d := hftc.symm.trans_le (hmono_int.trans hint)
        have hc_pos : 0 < L₁ * (2 : ℝ) ^ (1 - α) * (1 - α) := by positivity
        have hdiff_eq : ψ M - ψ ‖F y'‖ = (L₁ * (2 : ℝ) ^ (1 - α) * (1 - α))⁻¹ *
            ((x + M + ε) ^ (1 - α) - (x + ‖F y'‖ + ε) ^ (1 - α)) := by
          dsimp only [ψ]
          rw [mul_inv, mul_inv]
          ring
        rw [hdiff_eq, inv_mul_le_iff₀ hc_pos] at hψ_le
        linarith
      have h_lim : (x + M) ^ (1 - α) ≤
          (x + ‖F y'‖) ^ (1 - α) + (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * d := by
        have ht1 : Tendsto (fun ε : ℝ ↦ (x + M + ε) ^ (1 - α)) (𝓝[>] 0)
            (𝓝 ((x + M + 0) ^ (1 - α))) := by
          have hc : Continuous (fun ε : ℝ ↦ (x + M + ε) ^ (1 - α)) :=
            (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr h1mα.le
          exact (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
        have ht2 : Tendsto (fun ε : ℝ ↦
            (x + ‖F y'‖ + ε) ^ (1 - α) + (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * d)
            (𝓝[>] 0)
            (𝓝 ((x + ‖F y'‖ + 0) ^ (1 - α) + (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * d)) := by
          have hc : Continuous (fun ε : ℝ ↦
              (x + ‖F y'‖ + ε) ^ (1 - α) + (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * d) :=
            ((continuous_const.add continuous_id).rpow_const
              fun _ ↦ Or.inr h1mα.le).add continuous_const
          exact (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
        have hle := le_of_tendsto_of_tendsto ht1 ht2 (eventually_nhdsWithin_of_forall h_eps)
        simpa only [add_zero] using hle
      set A : ℝ := (x + ‖F y'‖) ^ (1 - α)
      set B : ℝ := (1 - α) * (2 : ℝ) ^ (1 - α) * L₁ * d
      have hA_nonneg : 0 ≤ A := Real.rpow_nonneg (by positivity) _
      have hB_nonneg : 0 ≤ B := by positivity
      have hM_alpha_le : M ^ α ≤ (A + B) ^ (α / (1 - α)) := by
        have hxM : M ≤ x + M := le_add_of_nonneg_left hx_nonneg
        have h1 : M ^ α ≤ (x + M) ^ α := Real.rpow_le_rpow hM_nonneg hxM hα0.le
        have h2 : (x + M) ^ α = ((x + M) ^ (1 - α)) ^ (α / (1 - α)) := by
          rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ α h1mα.ne']
        have h3 : ((x + M) ^ (1 - α)) ^ (α / (1 - α)) ≤ (A + B) ^ (α / (1 - α)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h_lim (div_nonneg hα0.le h1mα.le)
        exact h1.trans (h2.trans_le h3)
      have hAB_pow : L₀ + L₁ * (A + B) ^ (α / (1 - α)) ≤
          alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α +
            alphaSmoothK2 L₁ α * d ^ (α / (1 - α)) := by
        have hAx : A ^ (α / (1 - α)) ≤ x ^ α + ‖F y'‖ ^ α := by
          have hA_eq : A ^ (α / (1 - α)) = (x + ‖F y'‖) ^ α := by
            dsimp [A]
            rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ α h1mα.ne']
          rw [hA_eq]
          exact rpow_add_le_of_pos_lt_one hx_nonneg (norm_nonneg (F y')) hα0 hα1
        have hL1B : L₁ * B ^ (α / (1 - α)) =
            L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ α * (1 - α) ^ (α / (1 - α)) * d ^ (α / (1 - α)) := by
          dsimp [B]
          rw [mul_assoc ((1 - α) * (2 : ℝ) ^ (1 - α)),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow h1mα.le (Real.rpow_nonneg zero_le_two _),
            Real.mul_rpow hL₁_pos.le hd_nonneg,
            ← Real.rpow_mul zero_le_two, mul_div_cancel₀ α h1mα.ne']
          have hL1_comb : L₁ * L₁ ^ (α / (1 - α)) = L₁ ^ (1 / (1 - α)) := by
            calc L₁ * L₁ ^ (α / (1 - α))
                = L₁ ^ (1 : ℝ) * L₁ ^ (α / (1 - α)) := by rw [Real.rpow_one]
              _ = L₁ ^ ((1 : ℝ) + α / (1 - α)) :=
                Eq.symm (Real.rpow_add hL₁_pos 1 (α / (1 - α)))
              _ = L₁ ^ (1 / (1 - α)) := by congr 1; field_simp [h1mα.ne']; ring
          calc L₁ * ((1 - α) ^ (α / (1 - α)) * (2 : ℝ) ^ α *
                (L₁ ^ (α / (1 - α)) * d ^ (α / (1 - α))))
              = (L₁ * L₁ ^ (α / (1 - α))) * (2 : ℝ) ^ α *
                  (1 - α) ^ (α / (1 - α)) * d ^ (α / (1 - α)) := by ring
            _ = L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ α *
                  (1 - α) ^ (α / (1 - α)) * d ^ (α / (1 - α)) := by rw [hL1_comb]
        rcases le_or_gt α (1 / 2) with hα_half | hα_half
        · have hq1 : α / (1 - α) ≤ 1 := by
            rw [div_le_one h1mα]
            linarith
          have hsplit : (A + B) ^ (α / (1 - α)) ≤ A ^ (α / (1 - α)) + B ^ (α / (1 - α)) := by
            rcases eq_or_lt_of_le hq1 with hq_eq | hq_lt
            · rw [hq_eq, Real.rpow_one, Real.rpow_one, Real.rpow_one]
            · exact rpow_add_le_of_pos_lt_one hA_nonneg hB_nonneg (div_pos hα0 h1mα) hq_lt
          have hK0K1 : L₀ + L₁ * A ^ (α / (1 - α)) ≤
              alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α := by
            calc L₀ + L₁ * A ^ (α / (1 - α))
                ≤ L₀ + L₁ * (x ^ α + ‖F y'‖ ^ α) := by gcongr
              _ = L₀ + L₀ + L₁ * ‖F y'‖ ^ α := by rw [mul_add, ← hL₀_eq]; ring
              _ ≤ alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α := by
                have hK0_2 : 2 * L₀ ≤ alphaSmoothK0 L₀ α := by
                  dsimp [alphaSmoothK0]
                  nlinarith [Real.one_le_rpow one_le_two (div_nonneg (sq_nonneg α) h1mα.le)]
                linarith [mul_le_mul_of_nonneg_right hK1_ge
                  (Real.rpow_nonneg (norm_nonneg (F y')) α)]
          have hK2 : L₁ * B ^ (α / (1 - α)) ≤ alphaSmoothK2 L₁ α * d ^ (α / (1 - α)) := by
            rw [hL1B]
            dsimp [alphaSmoothK2]
            have hf := two_pow_alpha_le_k2_factor hα0 hα1
            have h1 : L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ α ≤
                L₁ ^ (1 / (1 - α)) * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hL₁_pos.le _)
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1mα.le (α / (1 - α)))
            exact (mul_le_mul_of_nonneg_right h2
              (Real.rpow_nonneg hd_nonneg (α / (1 - α)))).trans_eq (by ring)
          calc L₀ + L₁ * (A + B) ^ (α / (1 - α))
              ≤ L₀ + L₁ * (A ^ (α / (1 - α)) + B ^ (α / (1 - α))) := by
                gcongr
            _ = (L₀ + L₁ * A ^ (α / (1 - α))) + L₁ * B ^ (α / (1 - α)) := by ring
            _ ≤ (alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α) +
                  alphaSmoothK2 L₁ α * d ^ (α / (1 - α)) := by linarith
        · have hq_gt : 1 < α / (1 - α) := by
            rw [one_lt_div h1mα]
            linarith
          have hsplit : (A + B) ^ (α / (1 - α)) ≤
              (2 : ℝ) ^ (α / (1 - α) - 1) * (A ^ (α / (1 - α)) + B ^ (α / (1 - α))) := by
            have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨A, hA_nonneg⟩ ⟨B, hB_nonneg⟩ hq_gt.le
            rw [← NNReal.coe_le_coe] at hnn
            push_cast at hnn
            exact hnn
          have hexp_eq : α / (1 - α) - 1 = (2 * α - 1) / (1 - α) := by
            field_simp [h1mα.ne']; ring
          rw [hexp_eq] at hsplit
          have h2_le_K1 : (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) :=
            two_pow_two_sub_alpha_le hα1
          have hterm1 : L₀ + L₁ * (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * A ^ (α / (1 - α)) ≤
              alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α := by
            calc L₀ + L₁ * (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * A ^ (α / (1 - α))
                ≤ L₀ + L₁ * (2 : ℝ) ^ (α ^ 2 / (1 - α)) * (x ^ α + ‖F y'‖ ^ α) := by
                  gcongr
              _ = L₀ + (2 : ℝ) ^ (α ^ 2 / (1 - α)) * (L₁ * x ^ α) +
                    (L₁ * (2 : ℝ) ^ (α ^ 2 / (1 - α))) * ‖F y'‖ ^ α := by ring
              _ = alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α := by
                  rw [← hL₀_eq]
                  dsimp [alphaSmoothK0, alphaSmoothK1]
                  ring
          have hterm2 : L₁ * (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * B ^ (α / (1 - α)) ≤
              alphaSmoothK2 L₁ α * d ^ (α / (1 - α)) := by
            have heq2 : L₁ * (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * B ^ (α / (1 - α)) =
                L₁ ^ (1 / (1 - α)) *
                  ((2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * (2 : ℝ) ^ α) *
                  (1 - α) ^ (α / (1 - α)) * d ^ (α / (1 - α)) := by
              calc L₁ * (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * B ^ (α / (1 - α))
                  = (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * (L₁ * B ^ (α / (1 - α))) := by ring
                _ = (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * (L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ α *
                      (1 - α) ^ (α / (1 - α)) * d ^ (α / (1 - α))) := by rw [hL1B]
                _ = L₁ ^ (1 / (1 - α)) *
                      ((2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * (2 : ℝ) ^ α) *
                      (1 - α) ^ (α / (1 - α)) * d ^ (α / (1 - α)) := by ring
            rw [heq2]
            dsimp [alphaSmoothK2]
            have hf := two_pow_mid_le_k2_factor hα0 hα1
            have h1 : L₁ ^ (1 / (1 - α)) * ((2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * (2 : ℝ) ^ α) ≤
                L₁ ^ (1 / (1 - α)) * ((2 : ℝ) ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hL₁_pos.le _)
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1mα.le (α / (1 - α)))
            exact (mul_le_mul_of_nonneg_right h2
              (Real.rpow_nonneg hd_nonneg (α / (1 - α)))).trans_eq (by ring)
          calc L₀ + L₁ * (A + B) ^ (α / (1 - α))
              ≤ L₀ + L₁ * ((2 : ℝ) ^ ((2 * α - 1) / (1 - α)) *
                  (A ^ (α / (1 - α)) + B ^ (α / (1 - α)))) := by
                gcongr
            _ = (L₀ + L₁ * (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * A ^ (α / (1 - α))) +
                  (L₁ * (2 : ℝ) ^ ((2 * α - 1) / (1 - α)) * B ^ (α / (1 - α))) := by ring
            _ ≤ (alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α) +
                  alphaSmoothK2 L₁ α * d ^ (α / (1 - α)) := by linarith
      calc ‖F y - F y'‖
          ≤ (L₀ + L₁ * M ^ α) * d := hmax_norm
        _ ≤ (L₀ + L₁ * (A + B) ^ (α / (1 - α))) * d := by gcongr
        _ = d * (L₀ + L₁ * (A + B) ^ (α / (1 - α))) := mul_comm _ _
        _ ≤ d * (alphaSmoothK0 L₀ α + alphaSmoothK1 L₁ α * ‖F y'‖ ^ α +
              alphaSmoothK2 L₁ α * d ^ (α / (1 - α))) :=
            mul_le_mul_of_nonneg_left hAB_pow hd_nonneg

/-- **Exponential growth bound for `α = 1` generalized-smooth operators**: if `F` is continuous and
`IsAlphaSymmetricSmoothOn U L₀ L₁ 1 F` on a convex set `U` with `L₀, L₁ ≥ 0`, then for all
`y, y' ∈ U`, `‖F y - F y'‖ ≤ ‖y - y'‖ * (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * ‖y - y'‖)`. -/
theorem IsAlphaSymmetricSmoothOn.norm_sub_le_of_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Set H} (hconv : Convex ℝ U) {F : H → H} (hcont : ContinuousOn F U)
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hF : IsAlphaSymmetricSmoothOn U L₀ L₁ 1 F)
    {y y' : H} (hy : y ∈ U) (hy' : y' ∈ U) :
    ‖F y - F y'‖ ≤ ‖y - y'‖ * (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * ‖y - y'‖) := by
  obtain ⟨θ₀, hθ₀, _, hmax_norm⟩ := hF.norm_sub_le_max hconv hcont hL₁ zero_le_one hy hy'
  simp only [Real.rpow_one] at hmax_norm
  set z : H := θ₀ • y + (1 - θ₀) • y'
  set M : ℝ := ‖F z‖
  set d : ℝ := ‖y - y'‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  rcases eq_or_lt_of_le hL₁ with rfl | hL₁_pos
  · simp only [zero_mul, add_zero, Real.exp_zero, mul_one] at hmax_norm ⊢
    exact hmax_norm.trans_eq (mul_comm _ _)
  · have hL_pos : 0 < L₀ + L₁ := by linarith
    rcases le_total M ‖F y'‖ with hMy' | hy'M
    · have hexp_ge : 1 ≤ Real.exp (L₁ * d) := Real.one_le_exp (mul_nonneg hL₁_pos.le hd_nonneg)
      calc ‖F y - F y'‖
          ≤ (L₀ + L₁ * M) * d := hmax_norm
        _ ≤ d * (L₀ + L₁ * ‖F y'‖) := by rw [mul_comm _ d]; gcongr
        _ ≤ d * (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * d) :=
            le_mul_of_one_le_right (mul_nonneg hd_nonneg (by positivity)) hexp_ge
    · have h_eps : ∀ ε : ℝ, 0 < ε →
          Real.log ((L₀ + L₁ * (M + ε)) / (L₀ + L₁ * (‖F y'‖ + ε))) ≤ L₁ * d := by
        intro ε hε
        have hint := integral_segment_inv_le hconv hcont hL₀ hL₁_pos.le hL_pos zero_lt_one hF hy hy'
          θ₀ hθ₀ hε
        simp only [Real.rpow_one] at hint
        have hden_pos : 0 < L₀ + L₁ * (‖F y'‖ + ε) :=
          add_pos_of_nonneg_of_pos hL₀ (mul_pos hL₁_pos (by linarith [norm_nonneg (F y')]))
        have hnum_pos : 0 < L₀ + L₁ * (M + ε) :=
          add_pos_of_nonneg_of_pos hL₀ (mul_pos hL₁_pos (by linarith))
        let ψ : ℝ → ℝ := fun s ↦ L₁⁻¹ * Real.log (L₀ + L₁ * (s + ε))
        let ψ' : ℝ → ℝ := fun s ↦ (L₀ + L₁ * (max s 0 + ε))⁻¹
        have hψ_deriv : ∀ s ∈ uIcc ‖F y'‖ M, HasDerivAt ψ (ψ' s) s := by
          intro s hs
          rw [uIcc_of_le hy'M, Set.mem_Icc] at hs
          have hs0 : 0 ≤ s := (norm_nonneg (F y')).trans hs.1
          have hbase_pos : 0 < L₀ + L₁ * (s + ε) :=
            add_pos_of_nonneg_of_pos hL₀ (mul_pos hL₁_pos (by linarith))
          have hd1 : HasDerivAt (fun t ↦ L₀ + L₁ * (t + ε)) L₁ s := by
            have h1 : HasDerivAt (fun t ↦ t + ε) 1 s := (hasDerivAt_id s).add_const ε
            have h2 := h1.const_mul L₁
            simpa using h2.const_add L₀
          have hd2 := (hd1.log hbase_pos.ne').const_mul L₁⁻¹
          refine hd2.congr_deriv ?_
          dsimp [ψ']
          rw [max_eq_left hs0]
          field_simp [hL₁_pos.ne']
        have hψ'_cont : IntervalIntegrable ψ' volume ‖F y'‖ M := by
          refine ContinuousOn.intervalIntegrable (Continuous.continuousOn ?_)
          exact Continuous.inv₀ (continuous_const.add (continuous_const.mul
            ((continuous_id.max continuous_const).add continuous_const))) fun s ↦
              (add_pos_of_nonneg_of_pos hL₀ (mul_pos hL₁_pos (by linarith [le_max_right s 0]))).ne'
        have hftc : ∫ s in ‖F y'‖..M, ψ' s = ψ M - ψ ‖F y'‖ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ'_cont
        have hdiff_eq : ψ M - ψ ‖F y'‖ =
            L₁⁻¹ * Real.log ((L₀ + L₁ * (M + ε)) / (L₀ + L₁ * (‖F y'‖ + ε))) := by
          dsimp [ψ]
          rw [← mul_sub, Real.log_div hnum_pos.ne' hden_pos.ne']
        have hle1 : L₁⁻¹ * Real.log ((L₀ + L₁ * (M + ε)) / (L₀ + L₁ * (‖F y'‖ + ε))) ≤ d := by
          rw [← hdiff_eq, ← hftc]
          exact hint
        rw [inv_mul_le_iff₀ hL₁_pos] at hle1
        exact hle1
      have h_mul_eps : ∀ ε : ℝ, 0 < ε →
          L₀ + L₁ * (M + ε) ≤ (L₀ + L₁ * (‖F y'‖ + ε)) * Real.exp (L₁ * d) := by
        intro ε hε
        have hden_pos : 0 < L₀ + L₁ * (‖F y'‖ + ε) :=
          add_pos_of_nonneg_of_pos hL₀ (mul_pos hL₁_pos (by linarith [norm_nonneg (F y')]))
        have hnum_pos : 0 < L₀ + L₁ * (M + ε) :=
          add_pos_of_nonneg_of_pos hL₀ (mul_pos hL₁_pos (by linarith))
        have hexp := Real.exp_le_exp.mpr (h_eps ε hε)
        rw [Real.exp_log (div_pos hnum_pos hden_pos), div_le_iff₀ hden_pos, mul_comm (Real.exp _)]
          at hexp
        exact hexp
      have ht1 : Tendsto (fun ε : ℝ ↦ L₀ + L₁ * (M + ε)) (𝓝[>] 0) (𝓝 (L₀ + L₁ * M)) := by
        have hc : Continuous (fun ε : ℝ ↦ L₀ + L₁ * (M + ε)) := by fun_prop
        simpa only [add_zero] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      have ht2 : Tendsto (fun ε : ℝ ↦ (L₀ + L₁ * (‖F y'‖ + ε)) * Real.exp (L₁ * d))
          (𝓝[>] 0) (𝓝 ((L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * d))) := by
        have hc : Continuous (fun ε : ℝ ↦ (L₀ + L₁ * (‖F y'‖ + ε)) * Real.exp (L₁ * d)) := by
          fun_prop
        simpa only [add_zero] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      have h_bound : L₀ + L₁ * M ≤ (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * d) :=
        le_of_tendsto_of_tendsto ht1 ht2 (eventually_nhdsWithin_of_forall h_mul_eps)
      calc ‖F y - F y'‖
          ≤ (L₀ + L₁ * M) * d := hmax_norm
        _ = d * (L₀ + L₁ * M) := mul_comm _ _
        _ ≤ d * ((L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * d)) :=
            mul_le_mul_of_nonneg_left h_bound hd_nonneg
        _ = d * (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * d) := by ring

/-- **Exact-constant characterization of `1`-symmetric generalized smoothness** on convex sets:
for a continuous operator `F` on a convex set `U` and `L₀, L₁ ≥ 0`,
`IsAlphaSymmetricSmoothOn U L₀ L₁ 1 F` holds if and only if
`‖F y - F y'‖ ≤ ‖y - y'‖ * (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * ‖y - y'‖)` for all `y, y' ∈ U`. -/
theorem isAlphaSymmetricSmoothOn_one_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Set H} (hconv : Convex ℝ U) {F : H → H} (hcont : ContinuousOn F U)
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    IsAlphaSymmetricSmoothOn U L₀ L₁ 1 F ↔
      ∀ y ∈ U, ∀ y' ∈ U,
        ‖F y - F y'‖ ≤ ‖y - y'‖ * (L₀ + L₁ * ‖F y'‖) * Real.exp (L₁ * ‖y - y'‖) := by
  refine ⟨fun hF y hy y' hy' ↦ hF.norm_sub_le_of_eq_one hconv hcont hL₀ hL₁ hy hy', fun hbound ↦ ?_⟩
  intro u hu v hv
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
    (continuousOn_segment_norm hconv hcont hu hv)
  set M : ℝ := ‖F (θ₀ • u + (1 - θ₀) • v)‖
  have hsup_eq : sSup ((fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖ ^ (1 : ℝ)) '' Icc (0 : ℝ) 1) = M := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (nonempty_segment_image F u v 1) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only
      rw [Real.rpow_one]
      exact hmax hθ
    · exact le_csSup (isCompact_Icc.bddAbove_image
        ((continuousOn_segment_norm hconv hcont hu hv).rpow_const fun _ _ ↦ Or.inr zero_le_one))
        ⟨θ₀, hθ₀, Real.rpow_one _⟩
  rw [hsup_eq]
  rcases eq_or_lt_of_le (norm_nonneg (u - v)) with hd0 | _
  · have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
    subst huv
    simp
  · have h_eps : ∀ N : ℕ, 0 < N →
        ‖F u - F v‖ ≤ (L₀ + L₁ * M) * Real.exp (L₁ * ‖u - v‖ / N) * ‖u - v‖ := by
      intro N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let z : ℕ → H := fun k ↦ ((k : ℝ) / N) • u + (1 - (k : ℝ) / N) • v
      have hz_mem : ∀ k ≤ N, z k ∈ U := by
        intro k hk
        refine hconv hu hv (div_nonneg (Nat.cast_nonneg k) hN_pos.le) (sub_nonneg.mpr ?_)
          (add_sub_cancel ((k : ℝ) / N) 1)
        exact (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
      have hstep : ∀ k < N, ‖F (z (k + 1)) - F (z k)‖ ≤
          (‖u - v‖ / N) * (L₀ + L₁ * M) * Real.exp (L₁ * ‖u - v‖ / N) := by
        intro k hk
        have hz_diff : z (k + 1) - z k = ((1 : ℝ) / N) • (u - v) := by
          simp only [z, Nat.cast_add, Nat.cast_one, add_div, sub_smul, add_smul, smul_sub, one_smul]
          abel
        have hnorm_step : ‖z (k + 1) - z k‖ = ‖u - v‖ / N := by
          rw [hz_diff, norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_comm,
            div_eq_mul_inv]
        have hFz_le : ‖F (z k)‖ ≤ M := hmax ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
          (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk.le)⟩
        have hb := hbound (z (k + 1)) (hz_mem (k + 1) hk) (z k) (hz_mem k hk.le)
        rw [hnorm_step] at hb
        refine hb.trans ?_
        rw [mul_div_assoc L₁ ‖u - v‖ N]
        have hexp_pos : 0 ≤ Real.exp (L₁ * (‖u - v‖ / N)) := Real.exp_nonneg _
        have hlin : L₀ + L₁ * ‖F (z k)‖ ≤ L₀ + L₁ * M := by gcongr
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlin (by positivity)) hexp_pos
      have htel : F u - F v = ∑ k ∈ range N, (F (z (k + 1)) - F (z k)) := by
        have hN_eq : z N = u := by simp [z, hN_pos.ne']
        have h0_eq : z 0 = v := by simp [z]
        rw [← hN_eq, ← h0_eq, sum_range_sub (fun k ↦ F (z k)) N]
      calc ‖F u - F v‖
          = ‖∑ k ∈ range N, (F (z (k + 1)) - F (z k))‖ := by rw [htel]
        _ ≤ ∑ k ∈ range N, ‖F (z (k + 1)) - F (z k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ range N, ((‖u - v‖ / N) * (L₀ + L₁ * M) * Real.exp (L₁ * ‖u - v‖ / N)) :=
            sum_le_sum fun k hk ↦ hstep k (mem_range.mp hk)
        _ = N * ((‖u - v‖ / N) * (L₀ + L₁ * M) * Real.exp (L₁ * ‖u - v‖ / N)) := by
            simp [sum_const, nsmul_eq_mul]
        _ = (L₀ + L₁ * M) * Real.exp (L₁ * ‖u - v‖ / N) * ‖u - v‖ := by
            field_simp [hN_pos.ne']
    have ht_lim : Tendsto (fun N : ℕ ↦
        (L₀ + L₁ * M) * Real.exp (L₁ * ‖u - v‖ / (N : ℝ)) * ‖u - v‖)
        atTop (𝓝 ((L₀ + L₁ * M) * ‖u - v‖)) := by
      have hdiv_zero : Tendsto (fun N : ℕ ↦ L₁ * ‖u - v‖ / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hexp_one : Tendsto (fun N : ℕ ↦ Real.exp (L₁ * ‖u - v‖ / (N : ℝ))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp hdiv_zero
      have hmul_lim := ((tendsto_const_nhds (x := L₀ + L₁ * M)).mul hexp_one).mul_const ‖u - v‖
      simpa only [mul_one] using hmul_lim
    exact ge_of_tendsto ht_lim (eventually_atTop.mpr ⟨1, fun N hN ↦ h_eps N hN⟩)

/-- **Inflated-constant converse for `α ∈ (0, 1)`**: if `F` is continuous on a convex set `U` and
satisfies `‖F y - F y'‖ ≤ ‖y - y'‖ * (K₀ + K₁ * ‖F y'‖ ^ α + K₂ * ‖y - y'‖ ^ (α / (1 - α)))`
with `K₀, K₁, K₂ ≥ 0` and `α ∈ (0, 1)`, then `F` is `α`-symmetric smooth on `U` with constants
`(K₀, K₁)` (in particular, with `K₀ = alphaSmoothK0 L₀ α` and `K₁ = alphaSmoothK1 L₁ α`). -/
theorem IsAlphaSymmetricSmoothOn.of_rpow_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Set H} (hconv : Convex ℝ U) {F : H → H} (hcont : ContinuousOn F U)
    {K₀ K₁ K₂ α : ℝ} (hK₁ : 0 ≤ K₁) (hα0 : 0 < α) (hα1 : α < 1)
    (hbound : ∀ y ∈ U, ∀ y' ∈ U,
      ‖F y - F y'‖ ≤ ‖y - y'‖ * (K₀ + K₁ * ‖F y'‖ ^ α + K₂ * ‖y - y'‖ ^ (α / (1 - α)))) :
    IsAlphaSymmetricSmoothOn U K₀ K₁ α F := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hq_pos : 0 < α / (1 - α) := div_pos hα0 h1mα
  intro u hu v hv
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
    (continuousOn_segment_norm hconv hcont hu hv)
  set M : ℝ := ‖F (θ₀ • u + (1 - θ₀) • v)‖ ^ α
  have hsup_eq : sSup ((fun θ : ℝ ↦ ‖F (θ • u + (1 - θ) • v)‖ ^ α) '' Icc (0 : ℝ) 1) = M := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (nonempty_segment_image F u v α) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact Real.rpow_le_rpow (norm_nonneg _) (hmax hθ) hα0.le
    · exact le_csSup (isCompact_Icc.bddAbove_image
        ((continuousOn_segment_norm hconv hcont hu hv).rpow_const fun _ _ ↦ Or.inr hα0.le))
        ⟨θ₀, hθ₀, rfl⟩
  rw [hsup_eq]
  have h_eps : ∀ N : ℕ, 0 < N →
      ‖F u - F v‖ ≤ (K₀ + K₁ * M + K₂ * (‖u - v‖ / N) ^ (α / (1 - α))) * ‖u - v‖ := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let z : ℕ → H := fun k ↦ ((k : ℝ) / N) • u + (1 - (k : ℝ) / N) • v
    have hz_mem : ∀ k ≤ N, z k ∈ U := by
      intro k hk
      refine hconv hu hv (div_nonneg (Nat.cast_nonneg k) hN_pos.le) (sub_nonneg.mpr ?_)
        (add_sub_cancel ((k : ℝ) / N) 1)
      exact (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
    have hstep : ∀ k < N, ‖F (z (k + 1)) - F (z k)‖ ≤
        (‖u - v‖ / N) * (K₀ + K₁ * M + K₂ * (‖u - v‖ / N) ^ (α / (1 - α))) := by
      intro k hk
      have hz_diff : z (k + 1) - z k = ((1 : ℝ) / N) • (u - v) := by
        simp only [z, Nat.cast_add, Nat.cast_one, add_div, sub_smul, add_smul, smul_sub, one_smul]
        abel
      have hnorm_step : ‖z (k + 1) - z k‖ = ‖u - v‖ / N := by
        rw [hz_diff, norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_comm,
          div_eq_mul_inv]
      have hFz_le : ‖F (z k)‖ ^ α ≤ M :=
        Real.rpow_le_rpow (norm_nonneg _)
          (hmax ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
            (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk.le)⟩) hα0.le
      have hb := hbound (z (k + 1)) (hz_mem (k + 1) hk) (z k) (hz_mem k hk.le)
      rw [hnorm_step] at hb
      refine hb.trans ?_
      exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    have htel : F u - F v = ∑ k ∈ range N, (F (z (k + 1)) - F (z k)) := by
      have hN_eq : z N = u := by simp [z, hN_pos.ne']
      have h0_eq : z 0 = v := by simp [z]
      rw [← hN_eq, ← h0_eq, sum_range_sub (fun k ↦ F (z k)) N]
    calc ‖F u - F v‖
        = ‖∑ k ∈ range N, (F (z (k + 1)) - F (z k))‖ := by rw [htel]
      _ ≤ ∑ k ∈ range N, ‖F (z (k + 1)) - F (z k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range N,
            ((‖u - v‖ / N) * (K₀ + K₁ * M + K₂ * (‖u - v‖ / N) ^ (α / (1 - α)))) :=
          sum_le_sum fun k hk ↦ hstep k (mem_range.mp hk)
      _ = N * ((‖u - v‖ / N) * (K₀ + K₁ * M + K₂ * (‖u - v‖ / N) ^ (α / (1 - α)))) := by
          simp [sum_const, nsmul_eq_mul]
      _ = (K₀ + K₁ * M + K₂ * (‖u - v‖ / N) ^ (α / (1 - α))) * ‖u - v‖ := by
          field_simp [hN_pos.ne']
  have ht_lim : Tendsto (fun N : ℕ ↦
      (K₀ + K₁ * M + K₂ * (‖u - v‖ / (N : ℝ)) ^ (α / (1 - α))) * ‖u - v‖)
      atTop (𝓝 ((K₀ + K₁ * M) * ‖u - v‖)) := by
    have hdiv_zero : Tendsto (fun N : ℕ ↦ ‖u - v‖ / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow_zero : Tendsto (fun N : ℕ ↦ (‖u - v‖ / (N : ℝ)) ^ (α / (1 - α)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Real.zero_rpow hq_pos.ne'] using
        (continuous_id.rpow_const (fun _ ↦ Or.inr hq_pos.le)).continuousAt.tendsto.comp hdiv_zero
    have hlim :=
      ((tendsto_const_nhds (x := K₀ + K₁ * M)).add (hrpow_zero.const_mul K₂)).mul_const ‖u - v‖
    simpa only [mul_zero, add_zero] using hlim
  exact ge_of_tendsto ht_lim (eventually_atTop.mpr ⟨1, fun N hN ↦ h_eps N hN⟩)

end TwoPointBounds

section QuasiSharpnessAndGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `F : H → H` is `p`-quasi-sharp with modulus `μ` on `U : Set H` if for every
`u ∈ U` and every solution `u_star` of `VI(U, F)`,
`μ * Metric.infDist u {x | GameTheory.IsVariationalInequalitySol U F x} ^ p ≤
  inner ℝ (F u) (u - u_star)`. -/
def IsQuasiSharpOn (U : Set H) (F : H → H) (p μ : ℝ) : Prop :=
  ∀ u ∈ U, ∀ u_star ∈ {x | GameTheory.IsVariationalInequalitySol U F x},
    μ * Metric.infDist u {x | GameTheory.IsVariationalInequalitySol U F x} ^ p ≤
      inner ℝ (F u) (u - u_star)

/-- Definitional unfolding of `Optimization.IsQuasiSharpOn`. -/
lemma isQuasiSharpOn_def (U : Set H) (F : H → H) (p μ : ℝ) :
    IsQuasiSharpOn U F p μ =
      (∀ u ∈ U, ∀ u_star ∈ {x | GameTheory.IsVariationalInequalitySol U F x},
        μ * Metric.infDist u {x | GameTheory.IsVariationalInequalitySol U F x} ^ p ≤
          inner ℝ (F u) (u - u_star)) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsQuasiSharpOn`. -/
@[simp, grind =]
lemma isQuasiSharpOn_iff {U : Set H} {F : H → H} {p μ : ℝ} :
    IsQuasiSharpOn U F p μ ↔
      ∀ u ∈ U, ∀ u_star ∈ {x | GameTheory.IsVariationalInequalitySol U F x},
        μ * Metric.infDist u {x | GameTheory.IsVariationalInequalitySol U F x} ^ p ≤
          inner ℝ (F u) (u - u_star) :=
  Iff.rfl

/-- Application lemma for `Optimization.IsQuasiSharpOn`. -/
lemma IsQuasiSharpOn.mul_infDist_rpow_le_inner {U : Set H} {F : H → H} {p μ : ℝ}
    (h : IsQuasiSharpOn U F p μ) {u u_star : H} (hu : u ∈ U)
    (hu_star : u_star ∈ {x | GameTheory.IsVariationalInequalitySol U F x}) :
    μ * Metric.infDist u {x | GameTheory.IsVariationalInequalitySol U F x} ^ p ≤
      inner ℝ (F u) (u - u_star) :=
  h u hu u_star hu_star

/-- The solution set `{x | GameTheory.IsVariationalInequalitySol U F x}` is closed whenever `U`
is closed and `F` is continuous on `U`. -/
theorem isClosed_setOf_isVariationalInequalitySol {U : Set H} (hU : IsClosed U) {F : H → H}
    (hF : ContinuousOn F U) :
    IsClosed {x | GameTheory.IsVariationalInequalitySol U F x} := by
  have heq : {x | GameTheory.IsVariationalInequalitySol U F x} =
      U ∩ ⋂ y ∈ U, {x ∈ U | 0 ≤ inner ℝ (F x) (y - x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, GameTheory.isVariationalInequalitySol_iff, Set.mem_inter_iff,
      Set.mem_iInter]
    exact ⟨fun ⟨hx, hvi⟩ ↦ ⟨hx, fun y hy ↦ ⟨hx, hvi y hy⟩⟩,
      fun ⟨hx, hvi⟩ ↦ ⟨hx, fun y hy ↦ (hvi y hy).2⟩⟩
  rw [heq]
  refine hU.inter (isClosed_biInter fun y _ ↦ ?_)
  have hcont_inner : ContinuousOn (fun x : H ↦ inner ℝ (F x) (y - x)) U :=
    hF.inner (continuous_const.sub continuous_id).continuousOn
  exact hcont_inner.preimage_isClosed_of_isClosed hU isClosed_Ici

/-- In a proper normed space (such as finite-dimensional Euclidean space), any nonempty closed set
`S` admits at least one nearest point `u_star ∈ S` attaining `Metric.infDist x S`. -/
theorem exists_norm_sub_eq_infDist_of_isClosed {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS_closed : IsClosed S) (hS_ne : S.Nonempty) (x : E) :
    ∃ u_star ∈ S, ‖x - u_star‖ = Metric.infDist x S := by
  obtain ⟨u_star, hu_star, hdist⟩ := hS_closed.exists_infDist_eq_dist hS_ne x
  exact ⟨u_star, hu_star, (hdist.trans (dist_eq_norm x u_star)).symm⟩

end QuasiSharpnessAndGeometry

end Optimization

namespace GameTheory

/-- Pythagorean-type contraction for Hilbert metric projections onto a nonempty complete convex
subset `K` of a real inner product space `H`: for every `u ∈ K` and `v : H`,
`‖u - hilbertProjection K hne hcomp hconv v‖ ^ 2 ≤
  ‖u - v‖ ^ 2 - ‖v - hilbertProjection K hne hcomp hconv v‖ ^ 2`. -/
theorem norm_sub_hilbertProjection_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {u : H} (hu : u ∈ K) (v : H) :
    ‖u - hilbertProjection K hne hcomp hconv v‖ ^ 2 ≤
      ‖u - v‖ ^ 2 - ‖v - hilbertProjection K hne hcomp hconv v‖ ^ 2 := by
  set p := hilbertProjection K hne hcomp hconv v
  have hsub : u - v = (u - p) - (v - p) := by abel
  have hexp : ‖u - v‖ ^ 2 = ‖u - p‖ ^ 2 - 2 * inner ℝ (u - p) (v - p) + ‖v - p‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real]
  have hinner : inner ℝ (v - p) (u - p) ≤ 0 := inner_hilbertProjection_le_zero hne hcomp hconv v hu
  rw [real_inner_comm] at hinner
  linarith

end GameTheory

namespace Optimization

/-- **Variable-coefficient Polyak power-law descent**: if `q > 0` and nonnegative scalar sequences
`v, a : ℕ → ℝ` satisfy `v (k + 1) ≤ v k - a k * v k ^ (1 + q)` for all `k ≥ k₀`, then for every
`k ≥ k₀`, `v k ≤ v k₀ / (1 + q * v k₀ ^ q * ∑ i ∈ Finset.Ico k₀ k, a i) ^ (1 / q)`. -/
theorem power_seq_descent_le {q : ℝ} (hq : 0 < q) {k₀ k : ℕ} {v a : ℕ → ℝ}
    (hv : ∀ j ≥ k₀, 0 ≤ v j) (ha : ∀ j ≥ k₀, 0 ≤ a j)
    (hstep : ∀ j ≥ k₀, v (j + 1) ≤ v j - a j * v j ^ (1 + q)) (hk : k₀ ≤ k) :
    v k ≤ v k₀ / (1 + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i) ^ (1 / q) := by
  have hv0 : 0 ≤ v k₀ := hv k₀ le_rfl
  have hsum_nonneg : 0 ≤ ∑ i ∈ Ico k₀ k, a i :=
    sum_nonneg fun i hi ↦ ha i (mem_Ico.mp hi).1
  have hden_base : 0 < 1 + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i := by positivity
  have hden_pos : 0 < (1 + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i) ^ (1 / q) :=
    Real.rpow_pos_of_pos hden_base (1 / q)
  rcases eq_or_lt_of_le (hv k hk) with hvk0 | hvk_pos
  · rw [← hvk0]
    exact div_nonneg hv0 hden_pos.le
  · have hanti : ∀ {m n : ℕ}, k₀ ≤ m → m ≤ n → v n ≤ v m := by
      intro m n hm hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction d with
      | zero => simp
      | succ d ih =>
        have hge : k₀ ≤ m + d := by omega
        have h1 : 0 ≤ a (m + d) * v (m + d) ^ (1 + q) :=
          mul_nonneg (ha _ hge) (Real.rpow_nonneg (hv _ hge) _)
        exact (show v (m + d + 1) ≤ v (m + d) by linarith [hstep (m + d) hge]).trans
          (ih (Nat.le_add_right m d))
    have htele : ∀ n : ℕ, k₀ ≤ n → 0 < v n →
        v k₀ ^ (-q) + q * ∑ i ∈ Ico k₀ n, a i ≤ v n ^ (-q) := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction m with
      | zero => simp
      | succ m ih =>
        intro hpos_succ
        have hge : k₀ ≤ k₀ + m := Nat.le_add_right k₀ m
        have hpos_m : 0 < v (k₀ + m) := hpos_succ.trans_le (hanti hge (Nat.le_succ _))
        have hih := ih hge hpos_m
        have hstep_m : a (k₀ + m) * v (k₀ + m) ^ (1 + q) ≤ v (k₀ + m) - v (k₀ + (m + 1)) := by
          rw [← add_assoc]
          linarith [hstep (k₀ + m) hge]
        have hj := inv_rpow_add_mul_le_inv_rpow_of_sub_ge hq (ha (k₀ + m) hge) (hv (k₀ + m) hge)
          hpos_succ hstep_m
        rw [← add_assoc] at hj ⊢
        rw [Nat.Ico_succ_right_eq_insert_Ico hge, sum_insert (fun h ↦ (mem_Ico.mp h).2.ne rfl)]
        calc v k₀ ^ (-q) + q * (a (k₀ + m) + ∑ i ∈ Ico k₀ (k₀ + m), a i)
            = (v k₀ ^ (-q) + q * ∑ i ∈ Ico k₀ (k₀ + m), a i) + q * a (k₀ + m) := by ring
          _ ≤ v (k₀ + m) ^ (-q) + q * a (k₀ + m) := by gcongr
          _ ≤ v (k₀ + m + 1) ^ (-q) := hj
    have hpos0 : 0 < v k₀ := hvk_pos.trans_le (hanti le_rfl hk)
    have htele_k := htele k hk hvk_pos
    have h0_pos : 0 < v k₀ ^ q := Real.rpow_pos_of_pos hpos0 q
    have hmul := mul_le_mul_of_nonneg_left htele_k h0_pos.le
    have hcancel : v k₀ ^ q * v k₀ ^ (-q) = 1 := by
      rw [← Real.rpow_add hpos0, add_neg_cancel, Real.rpow_zero]
    have hratio : v k₀ ^ q * v k ^ (-q) = (v k₀ / v k) ^ q := by
      rw [Real.div_rpow hpos0.le hvk_pos.le q, Real.rpow_neg hvk_pos.le, div_eq_mul_inv]
    have hle_pow : 1 + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i ≤ (v k₀ / v k) ^ q := by
      have hlhs : v k₀ ^ q * (v k₀ ^ (-q) + q * ∑ i ∈ Ico k₀ k, a i) =
          1 + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i := by
        calc v k₀ ^ q * (v k₀ ^ (-q) + q * ∑ i ∈ Ico k₀ k, a i)
            = v k₀ ^ q * v k₀ ^ (-q) + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i := by ring
          _ = 1 + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i := by rw [hcancel]
      linarith
    have hpow_inv : (1 + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i) ^ (1 / q) ≤ v k₀ / v k := by
      calc (1 + q * v k₀ ^ q * ∑ i ∈ Ico k₀ k, a i) ^ (1 / q)
          ≤ ((v k₀ / v k) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow hden_base.le hle_pow (by positivity)
        _ = v k₀ / v k := by
          rw [← Real.rpow_mul (div_pos hpos0 hvk_pos).le, mul_one_div_cancel hq.ne',
            Real.rpow_one]
    rw [le_div_iff₀ hden_pos]
    rw [le_div_iff₀ hvk_pos] at hpow_inv
    linarith

end Optimization

namespace Metric

/-- **Cluster-point convergence for Fejér monotone sequences** in proper metric spaces: if
`S : Set X` is nonempty, `x : ℕ → X` is Fejér monotone with respect to `S`, and every accumulation
point of `x` belongs to `S`, then `x` converges to some point in `S`. -/
theorem IsFejerMonotone.tendsto_of_clusterPoint {X : Type*} [MetricSpace X] [ProperSpace X]
    {S : Set X} (hS : S.Nonempty) {x : ℕ → X} (hx : IsFejerMonotone S x)
    (hcluster : ∀ y : X, MapClusterPt y atTop x → y ∈ S) :
    ∃ x_star ∈ S, Tendsto x atTop (𝓝 x_star) := by
  have hcomp : IsCompact (closure (range x)) := (hx.isBounded_range hS).isCompact_closure
  obtain ⟨x_star, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self n)
  have hx_map : MapClusterPt x_star atTop x := by
    rw [MapClusterPt, clusterPt_iff_frequently]
    intro U hU
    rw [frequently_map]
    have hev : ∀ᶠ k in atTop, x (φ k) ∈ U := hlim.eventually hU
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    rw [frequently_atTop]
    intro N
    exact ⟨φ (max N K), (le_max_left N K).trans (hφ.id_le _), hK _ (le_max_right N K)⟩
  have hx_mem : x_star ∈ S := hcluster x_star hx_map
  obtain ⟨l, _, hl⟩ := hx.exists_tendsto_dist hx_mem
  have hl_sub : Tendsto (fun k ↦ dist (x (φ k)) x_star) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hl0 : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hl_sub
  exact ⟨x_star, hx_mem, tendsto_iff_dist_tendsto_zero.mpr (hl0 ▸ hl)⟩

end Metric

namespace Optimization

section Witnesses

private lemma abs_cube_sub_cube_le (u v : ℝ) :
    |u ^ 3 - v ^ 3| ≤ 3 * (max |u| |v|) ^ 2 * |u - v| := by
  have hid : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
  have hquad : |u ^ 2 + u * v + v ^ 2| ≤ 3 * (max |u| |v|) ^ 2 := by
    have hm : 0 ≤ max |u| |v| := le_max_of_le_left (abs_nonneg u)
    have hu : |u| ≤ max |u| |v| := le_max_left |u| |v|
    have hv : |v| ≤ max |u| |v| := le_max_right |u| |v|
    calc |u ^ 2 + u * v + v ^ 2|
        ≤ |u ^ 2 + u * v| + |v ^ 2| := abs_add_le _ _
      _ ≤ |u ^ 2| + |u * v| + |v ^ 2| := by gcongr; exact abs_add_le _ _
      _ = |u| ^ 2 + |u| * |v| + |v| ^ 2 := by
        rw [← sq_abs u, ← sq_abs v, abs_of_nonneg (sq_nonneg |u|), abs_of_nonneg (sq_nonneg |v|),
          abs_mul]
      _ ≤ (max |u| |v|) ^ 2 + max |u| |v| * max |u| |v| + (max |u| |v|) ^ 2 := by gcongr
      _ = 3 * (max |u| |v|) ^ 2 := by ring
  calc |u ^ 3 - v ^ 3|
      = |u - v| * |u ^ 2 + u * v + v ^ 2| := by rw [hid, abs_mul]
    _ = |u ^ 2 + u * v + v ^ 2| * |u - v| := mul_comm _ _
    _ ≤ 3 * (max |u| |v|) ^ 2 * |u - v| := mul_le_mul_of_nonneg_right hquad (abs_nonneg (u - v))

/-- Active non-vacuity witness on `ℝ`: the cubic operator `F(x) = x ^ 3` is `1`-symmetric
generalized smooth (`IsAlphaSymmetricSmoothOn Set.univ 3 3 1`) and `4`-quasi-sharp with `μ = 1`
on `Set.univ : Set ℝ`, yet fails global Lipschitz continuity for every `L ≥ 0`. -/
theorem exists_isAlphaSymmetricSmoothOn_not_lipschitz_witness :
    let F : ℝ → ℝ := fun x ↦ x ^ 3
    IsAlphaSymmetricSmoothOn (Set.univ : Set ℝ) 3 3 1 F ∧
      IsQuasiSharpOn (Set.univ : Set ℝ) F 4 1 ∧
      ∀ L : ℝ, ¬ ∀ u v : ℝ, ‖F u - F v‖ ≤ L * ‖u - v‖ := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · intro u _ v _
    simp only [Real.norm_eq_abs, smul_eq_mul, Real.rpow_one]
    have hsup_ge : (max |u| |v|) ^ 2 ≤
        1 + sSup ((fun θ : ℝ ↦ |θ * u + (1 - θ) * v| ^ 3) '' Icc (0 : ℝ) 1) := by
      have hbdd : BddAbove ((fun θ : ℝ ↦ |θ * u + (1 - θ) * v| ^ 3) '' Icc (0 : ℝ) 1) :=
        isCompact_Icc.bddAbove_image (by fun_prop)
      have hu_le : |u| ^ 3 ≤ sSup ((fun θ : ℝ ↦ |θ * u + (1 - θ) * v| ^ 3) '' Icc (0 : ℝ) 1) :=
        le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
      have hv_le : |v| ^ 3 ≤ sSup ((fun θ : ℝ ↦ |θ * u + (1 - θ) * v| ^ 3) '' Icc (0 : ℝ) 1) :=
        le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      have hm_le : (max |u| |v|) ^ 3 ≤
          sSup ((fun θ : ℝ ↦ |θ * u + (1 - θ) * v| ^ 3) '' Icc (0 : ℝ) 1) := by
        rcases le_total |u| |v| with huv | hvu
        · rwa [max_eq_right huv]
        · rwa [max_eq_left hvu]
      have hm0 : 0 ≤ max |u| |v| := le_max_of_le_left (abs_nonneg u)
      nlinarith [sq_nonneg (max |u| |v| - 1)]
    calc |u ^ 3 - v ^ 3|
        ≤ 3 * (max |u| |v|) ^ 2 * |u - v| := abs_cube_sub_cube_le u v
      _ ≤ (3 + 3 * sSup ((fun θ : ℝ ↦ |(θ * u + (1 - θ) * v) ^ 3|) '' Icc (0 : ℝ) 1)) *
            |u - v| := by
        have hpow_eq : ∀ θ : ℝ, |(θ * u + (1 - θ) * v) ^ 3| = |θ * u + (1 - θ) * v| ^ 3 :=
          fun θ ↦ abs_pow _ 3
        simp_rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (u - v))
  · have hsol : {x : ℝ | GameTheory.IsVariationalInequalitySol Set.univ F x} = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, GameTheory.isVariationalInequalitySol_iff, Set.mem_univ,
        true_and, RCLike.inner_apply, conj_trivial, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, ?_⟩
      · by_contra hx
        have hneg := h (x - x ^ 3) trivial
        have hcalc : (x - x ^ 3 - x) * x ^ 3 = -(x ^ 3) ^ 2 := by ring
        rw [hcalc] at hneg
        have hpos : 0 < (x ^ 3) ^ 2 := sq_pos_iff.mpr (pow_ne_zero 3 hx)
        linarith
      · rintro rfl y
        simp [F]
    intro u _ u_star hu_star
    rw [hsol] at hu_star ⊢
    rcases hu_star with rfl
    simp only [Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, one_mul,
      sub_zero, RCLike.inner_apply, conj_trivial, F]
    have hpow4 : (|u| : ℝ) ^ (4 : ℝ) = u ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow u 4,
        abs_of_nonneg (by positivity)]
    rw [hpow4]
    linarith [show u ^ 4 = u ^ 3 * u from by ring]
  · intro L hL
    set M : ℝ := max L 0 + 1
    have hM_pos : 0 < M := by positivity
    have hML : L ≤ M := by dsimp [M]; linarith [le_max_left L 0]
    have h := hL (M + 1) M
    simp only [Real.norm_eq_abs, F] at h
    have hdiff : |(M + 1) ^ 3 - M ^ 3| = 3 * M ^ 2 + 3 * M + 1 := by
      rw [abs_of_pos (by nlinarith [sq_nonneg M])]
      ring
    have hstep : |M + 1 - M| = 1 := by norm_num
    rw [hdiff, hstep, mul_one] at h
    nlinarith [sq_nonneg M]

/-- Sharpness counterexample for the `α ∈ (0, 1)` two-point polynomial characterization: on
`Set.univ : Set ℝ`, the strongly monotone linear operator `F(x) = 2 * x` satisfies the
`(alphaSmoothK0 1 (1 / 2), alphaSmoothK1 1 (1 / 2), alphaSmoothK2 1 (1 / 2))` two-point bound
for all `y, y' : ℝ`, yet fails `IsAlphaSymmetricSmoothOn Set.univ 1 1 (1 / 2) F` with the
uninflated constants `(L₀, L₁) = (1, 1)`. -/
theorem exists_not_isAlphaSymmetricSmoothOn_of_rpow_bound :
    let F : ℝ → ℝ := fun x ↦ 2 * x
    (∀ y y' : ℝ, ‖F y - F y'‖ ≤ ‖y - y'‖ *
        (alphaSmoothK0 1 (1 / 2) + alphaSmoothK1 1 (1 / 2) * ‖F y'‖ ^ (1 / 2 : ℝ) +
          alphaSmoothK2 1 (1 / 2) * ‖y - y'‖ ^ ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))))) ∧
      ¬ IsAlphaSymmetricSmoothOn (Set.univ : Set ℝ) 1 1 (1 / 2) F := by
  intro F
  refine ⟨fun y y' ↦ ?_, fun hF ↦ ?_⟩
  · have hK0 : 2 ≤ alphaSmoothK0 1 (1 / 2) := by
      dsimp [alphaSmoothK0]
      linarith [Real.one_le_rpow one_le_two (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2 / (1 - 1 / 2))]
    have hK1 : 0 ≤ alphaSmoothK1 1 (1 / 2) := by
      dsimp [alphaSmoothK1]; positivity
    have hK2 : 0 ≤ alphaSmoothK2 1 (1 / 2) := by
      dsimp [alphaSmoothK2]; positivity
    have hterm1 : 0 ≤ alphaSmoothK1 1 (1 / 2) * |2 * y'| ^ (1 / 2 : ℝ) := by positivity
    have hterm2 : 0 ≤ alphaSmoothK2 1 (1 / 2) * |y - y'| ^ ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ))) := by
      positivity
    simp only [Real.norm_eq_abs, F]
    rw [show |2 * y - 2 * y'| = |y - y'| * 2 by rw [← mul_sub, abs_mul, mul_comm]; norm_num]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg (y - y'))
  · have h := hF (1 / 4) (Set.mem_univ _) 0 (Set.mem_univ _)
    simp only [Real.norm_eq_abs, smul_eq_mul, mul_zero, add_zero, sub_zero, F] at h
    have hsup : sSup ((fun θ : ℝ ↦ |2 * (θ * (1 / 4))| ^ (1 / 2 : ℝ)) '' Icc (0 : ℝ) 1) ≤
        (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      rw [abs_of_nonneg (by linarith [hθ.1])]
      linarith [hθ.2]
    have hsqrt_lt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 := by
      calc (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 1 := Real.one_rpow _
    have hmul : |(2 : ℝ) * (1 / 4)| ≤ (1 + 1 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) * |(1 / 4 : ℝ)| := by
      refine h.trans ?_
      gcongr
    norm_num at hmul
    linarith

end Witnesses

end Optimization
