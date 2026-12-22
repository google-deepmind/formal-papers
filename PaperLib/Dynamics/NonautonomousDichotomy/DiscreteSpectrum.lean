module

public import PaperLib.Dynamics.NonautonomousDichotomy.TwoSidedDiscrete
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dynamical Subspaces and Extended Spectral Theorem for Two-Sided Discrete Systems

This module develops dynamical stable and unstable subspaces, uniqueness and local constancy of
invariant dichotomy projections, extended interval decomposition in $[-\infty, +\infty]$, strict
monotone inclusions across spectral gaps, boundedness under $\mu$-growth, and concrete
`[Nontrivial]` witnesses for two-sided discrete-time invertible evolution families on real normed
spaces.

## Main declarations

- `Dynamics.discreteZStableSubspace`, `Dynamics.discreteZUnstableSubspace`,
  `Dynamics.discreteZStableSubspace_mono`, `Dynamics.discreteZUnstableSubspace_anti`,
  `Dynamics.discreteZStableSubspace_eq_range_proj`,
  `Dynamics.discreteZUnstableSubspace_eq_ker_proj`,
  `Dynamics.discreteZDichotomyProj_eq_of_dichotomy`: dynamical characterization of invariant
  subspaces and uniqueness of dichotomy projections for $(\mu, \gamma)$-weighted discrete systems.
- `Dynamics.discreteZResolventProj`, `Dynamics.discreteZResolventProj_coe_spec`,
  `Dynamics.discreteZResolventProj_coe_eq_of_dichotomy`,
  `Dynamics.isOpen_discreteZFiniteResolvent`, `Dynamics.isClosed_discreteZFiniteSpectrum`,
  `Dynamics.Ici_subset_discreteZResolvent_of_id`,
  `Dynamics.Iic_subset_discreteZResolvent_of_zero`,
  `Dynamics.discreteZSpectrum_subset_Icc_of_growth`: canonical resolvent projections, topological
  openness of the finite resolvent, and boundedness of the spectrum under $\mu$-bounded growth.
- `Dynamics.discreteZResolventProj_eq_iff_Icc_subset`,
  `Dynamics.discreteZRange_lt_and_ker_gt_of_not_Icc_subset`,
  `Dynamics.exists_discreteZSpectrum_decomposition`: finite-dimensional discrete extended spectral
  decomposition theorem into $1 \le m \le \dim E$ disjoint closed intervals in $[-\infty, +\infty]$,
  resolvent-gap characterization of equal projectors, and strict stable/unstable subspace
  inclusions across distinct spectral gaps.
- `Dynamics.expContractionZ`, `Dynamics.discreteZEvol_expContractionZ`,
  `Dynamics.hasDiscreteZMuDichotomyWith_expContractionZ`,
  `Dynamics.discreteZSpectrum_expContractionZ`: concrete `[Nontrivial]` witnesses on $\mathbb{R}$.

## References

* Néstor Jara, Claudio A. Gallegos, *The interplay of $μ$-dichotomy, bounded growth, and
  spectral properties via growth rate comparisons*, arXiv:2507.21940 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Dynamics

/-! ### 1. Dynamical subspaces and uniqueness of dichotomy projections -/

section SpectralTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward-bounded discrete subspace `S_{μ,γ}(n)` at time `n : ℤ`. -/
noncomputable def discreteZStableSubspace (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ)
    (γ : ℝ) (n : ℤ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ k : ℤ, n ≤ k → ‖discreteZWeightedEvol Φ μ γ k n v‖ ≤ C}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun k hk ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ k hk) (h₂ k hk))⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * C, fun k hk ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC k hk) (abs_nonneg c)⟩

lemma discreteZStableSubspace_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) (γ : ℝ) (n : ℤ) :
    (discreteZStableSubspace Φ μ γ n : Set E) =
      {v : E | ∃ C : ℝ, ∀ k : ℤ, n ≤ k → ‖discreteZWeightedEvol Φ μ γ k n v‖ ≤ C} := rfl

@[simp, grind =]
lemma mem_discreteZStableSubspace_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    {γ : ℝ} {n : ℤ} {v : E} :
    v ∈ discreteZStableSubspace Φ μ γ n ↔
      ∃ C : ℝ, ∀ k : ℤ, n ≤ k → ‖discreteZWeightedEvol Φ μ γ k n v‖ ≤ C := Iff.rfl

/-- Backward-bounded discrete subspace `U_{μ,γ}(n)` at time `n : ℤ`. -/
noncomputable def discreteZUnstableSubspace (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ)
    (γ : ℝ) (n : ℤ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ k : ℤ, k ≤ n → ‖discreteZWeightedEvol Φ μ γ k n v‖ ≤ C}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun k hk ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ k hk) (h₂ k hk))⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * C, fun k hk ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC k hk) (abs_nonneg c)⟩

lemma discreteZUnstableSubspace_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) (γ : ℝ) (n : ℤ) :
    (discreteZUnstableSubspace Φ μ γ n : Set E) =
      {v : E | ∃ C : ℝ, ∀ k : ℤ, k ≤ n → ‖discreteZWeightedEvol Φ μ γ k n v‖ ≤ C} := rfl

@[simp, grind =]
lemma mem_discreteZUnstableSubspace_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    {γ : ℝ} {n : ℤ} {v : E} :
    v ∈ discreteZUnstableSubspace Φ μ γ n ↔
      ∃ C : ℝ, ∀ k : ℤ, k ≤ n → ‖discreteZWeightedEvol Φ μ γ k n v‖ ≤ C := Iff.rfl

/-- Monotonicity of `discreteZStableSubspace` in `γ`. -/
theorem discreteZStableSubspace_mono (Φ : ℤ → ℤ → E →L[ℝ] E) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) (n : ℤ) :
    discreteZStableSubspace Φ μ γ₁ n ≤ discreteZStableSubspace Φ μ γ₂ n := by
  rintro v ⟨C, hC⟩; refine ⟨C, fun k hnk ↦ ?_⟩
  rw [discreteZWeightedEvol_eq_smul Φ hμ γ₂ γ₁ k n, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos k n).le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
    (hμ.one_le_div hnk) (sub_nonpos.mpr hle))).trans (hC k hnk)

/-- Antitonicity of `discreteZUnstableSubspace` in `γ`. -/
theorem discreteZUnstableSubspace_anti (Φ : ℤ → ℤ → E →L[ℝ] E) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) (n : ℤ) :
    discreteZUnstableSubspace Φ μ γ₂ n ≤ discreteZUnstableSubspace Φ μ γ₁ n := by
  rintro v ⟨C, hC⟩; refine ⟨C, fun k hkn ↦ ?_⟩
  rw [discreteZWeightedEvol_eq_smul Φ hμ γ₁ γ₂ k n, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos k n).le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (hμ.div_pos k n).le
    (hμ.div_le_one hkn) (sub_nonneg.mpr hle))).trans (hC k hkn)

private lemma discreteZStableSubspace_map {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    (γ : ℝ) (k n : ℤ) :
    Submodule.map (Φ k n : E →ₗ[ℝ] E) (discreteZStableSubspace Φ μ γ n) =
      discreteZStableSubspace Φ μ γ k := by
  have hsub : ∀ u w : ℤ, Submodule.map (Φ u w : E →ₗ[ℝ] E) (discreteZStableSubspace Φ μ γ w) ≤
      discreteZStableSubspace Φ μ γ u := by
    rintro u w _ ⟨v, ⟨C, hC⟩, rfl⟩
    set c := (μ w / μ u) ^ (-γ)
    have hc : 0 ≤ c := Real.rpow_nonneg (hμ.div_pos w u).le (-γ)
    set S := (Finset.Icc u w).image fun τ ↦
      (μ τ / μ w) ^ (-γ) * ‖Φ τ w v‖
    refine ⟨c * max C (S.fold max 0 id), fun τ hτ ↦ ?_⟩
    have hrel : discreteZWeightedEvol Φ μ γ τ u (Φ u w v) =
        c • discreteZWeightedEvol Φ μ γ τ w v := by
      simp only [c, discreteZWeightedEvol_apply, hΦ.comp_apply τ u w v, smul_smul]
      rw [← Real.mul_rpow (hμ.div_pos w u).le (hμ.div_pos τ w).le]
      congr 2; field_simp [hμ.ne_zero u, hμ.ne_zero w, hμ.ne_zero τ]
    rw [ContinuousLinearMap.coe_coe, hrel, norm_smul, Real.norm_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ((le_or_gt w τ).elim (fun h ↦ (hC τ h).trans
      (le_max_left _ _)) fun hτw ↦ ?_) hc
    have hmem : (μ τ / μ w) ^ (-γ) * ‖Φ τ w v‖ ∈ S :=
      Finset.mem_image.mpr ⟨τ, Finset.mem_Icc.mpr ⟨hτ, hτw.le⟩, rfl⟩
    have hle_fold : (μ τ / μ w) ^ (-γ) * ‖Φ τ w v‖ ≤ S.fold max 0 id :=
      (Finset.le_fold_max _).mpr (Or.inr ⟨_, hmem, le_rfl⟩)
    have hnorm : ‖discreteZWeightedEvol Φ μ γ τ w v‖ = (μ τ / μ w) ^ (-γ) * ‖Φ τ w v‖ := by
      rw [discreteZWeightedEvol_apply, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos τ w).le _)]
    exact (hnorm.trans_le hle_fold).trans (le_max_right _ _)
  exact le_antisymm (hsub k n)
    fun v hv ↦ ⟨Φ n k v, hsub n k ⟨v, hv, rfl⟩, hΦ.comp_symm_apply k n v⟩

private lemma idempotent_apply_self {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (x : E) :
    P (P x) = P x := DFunLike.congr_fun hP.eq x

private lemma eq_of_isIdempotentElem_range_ker {P₁ P₂ : E →L[ℝ] E}
    (h₁ : IsIdempotentElem P₁) (h₂ : IsIdempotentElem P₂)
    (hr : LinearMap.range (P₁ : E →ₗ[ℝ] E) = LinearMap.range (P₂ : E →ₗ[ℝ] E))
    (hk : LinearMap.ker (P₁ : E →ₗ[ℝ] E) = LinearMap.ker (P₂ : E →ₗ[ℝ] E)) : P₁ = P₂ := by
  ext x; obtain ⟨y, hy⟩ : P₁ x ∈ LinearMap.range (P₂ : E →ₗ[ℝ] E) := hr ▸ ⟨x, rfl⟩
  change P₂ y = P₁ x at hy
  have h0 : P₂ (x - P₁ x) = 0 := by
    change x - P₁ x ∈ LinearMap.ker (P₂ : E →ₗ[ℝ] E); rw [← hk]
    change P₁ (x - P₁ x) = 0; simp [idempotent_apply_self h₁ x]
  rw [map_sub, ← hy, idempotent_apply_self h₂ y, hy, sub_eq_zero] at h0; exact h0.symm

/-- Dynamical characterization `S_{μ,γ}(n) = range P(n)`. -/
theorem discreteZStableSubspace_eq_range_proj {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {P : ℤ → E →L[ℝ] E} {γ K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ) P μ K α β) (n : ℤ) :
    discreteZStableSubspace Φ μ γ n = LinearMap.range (P n : E →ₗ[ℝ] E) := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  have hΦw := hΦ.weighted hμ γ
  ext v; simp only [mem_discreteZStableSubspace_iff, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨v, (sub_eq_zero.mp ?_).symm⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hbw : ∀ k : ℤ, n ≤ k → ‖(ContinuousLinearMap.id ℝ E - P n) v‖ ≤
        (K * μ n ^ β * max 0 C) * (μ k) ^ (-β) := fun k hnk ↦ by
      have hcw : ((discreteZWeightedEvol Φ μ γ n k).comp
          (ContinuousLinearMap.id ℝ E - P k)) (discreteZWeightedEvol Φ μ γ k n v) =
          (ContinuousLinearMap.id ℝ E - P n) v := by
        have hc := DFunLike.congr_fun (hcomm k n) v
        simp only [ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.id_apply] at hc ⊢
        rw [hc, ← map_sub (discreteZWeightedEvol Φ μ γ k n), hΦw.comp_symm_apply n k]
      have hb := hbwd n k hnk
      rw [Real.div_rpow (hμ.pos n).le (hμ.pos k).le, div_eq_mul_inv,
        ← Real.rpow_neg (hμ.pos k).le] at hb
      have hKμ : 0 ≤ K * (μ n ^ β * μ k ^ (-β)) := mul_nonneg (by linarith)
        (mul_nonneg (Real.rpow_nonneg (hμ.pos n).le _) (Real.rpow_nonneg (hμ.pos k).le _))
      calc
        ‖(ContinuousLinearMap.id ℝ E - P n) v‖ = ‖((discreteZWeightedEvol Φ μ γ n k).comp
            (ContinuousLinearMap.id ℝ E - P k)) (discreteZWeightedEvol Φ μ γ k n v)‖ := by
          rw [hcw]
        _ ≤ ‖(discreteZWeightedEvol Φ μ γ n k).comp (ContinuousLinearMap.id ℝ E - P k)‖ *
            ‖discreteZWeightedEvol Φ μ γ k n v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * (μ n ^ β * μ k ^ (-β))) * max 0 C :=
          mul_le_mul hb ((hC k hnk).trans (le_max_right 0 C)) (norm_nonneg _) hKμ
        _ = (K * μ n ^ β * max 0 C) * (μ k) ^ (-β) := by ring
    have htend : Tendsto (fun k : ℤ ↦ (K * μ n ^ β * max 0 C) * (μ k) ^ (-β)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun k : ℤ ↦ Real.log (μ k)) atTop atTop :=
        Real.tendsto_log_atTop.comp hμ.tendsto_atTop
      have h0 : Tendsto (fun k : ℤ ↦ (μ k) ^ (-β)) atTop (𝓝 0) := by
        have hexp := Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg
          (neg_lt_zero.mpr hβ) hlog)
        exact hexp.congr fun k ↦ (Real.rpow_def_of_pos (hμ.pos k) (-β)).symm
      simpa only [mul_zero] using h0.const_mul (K * μ n ^ β * max 0 C)
    exact norm_le_zero_iff.mp (ge_of_tendsto htend ((eventually_ge_atTop n).mono hbw))
  · subst hx; refine ⟨K * ‖P n x‖, fun k hnk ↦ ?_⟩
    have h1 : ‖discreteZWeightedEvol Φ μ γ k n (P n x)‖ ≤ (K * (μ k / μ n) ^ α) * ‖P n x‖ := by
      rw [show discreteZWeightedEvol Φ μ γ k n (P n x) =
        ((discreteZWeightedEvol Φ μ γ k n).comp (P n)) (P n x) by
        simp [idempotent_apply_self (hidem n) x]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hfwd k n hnk) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos (hμ.one_le_div hnk) hα.le)) (norm_nonneg _))

/-- Dynamical characterization `U_{μ,γ}(n) = ker P(n)`. -/
theorem discreteZUnstableSubspace_eq_ker_proj {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {P : ℤ → E →L[ℝ] E} {γ K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ) P μ K α β) (n : ℤ) :
    discreteZUnstableSubspace Φ μ γ n = LinearMap.ker (P n : E →ₗ[ℝ] E) := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  have hΦw := hΦ.weighted hμ γ
  ext v; simp only [mem_discreteZUnstableSubspace_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hPv ↦ ⟨K * ‖v‖, fun k hkn ↦ ?_⟩⟩
  · have hbp : ∀ k : ℤ, k ≤ n → ‖P n v‖ ≤ (K * μ n ^ α * max 0 C) * (μ k) ^ (-α) :=
        fun k hkn ↦ by
      have hcz : ((discreteZWeightedEvol Φ μ γ n k).comp (P k))
          (discreteZWeightedEvol Φ μ γ k n v) = P n v := by
        have hc := DFunLike.congr_fun (hcomm k n) v
        simp only [ContinuousLinearMap.comp_apply] at hc ⊢
        rw [hc]; exact hΦw.comp_symm_apply n k (P n v)
      have hf := hfwd n k hkn
      rw [Real.div_rpow (hμ.pos n).le (hμ.pos k).le, div_eq_mul_inv,
        ← Real.rpow_neg (hμ.pos k).le] at hf
      have hKμ : 0 ≤ K * (μ n ^ α * μ k ^ (-α)) := mul_nonneg (by linarith)
        (mul_nonneg (Real.rpow_nonneg (hμ.pos n).le _) (Real.rpow_nonneg (hμ.pos k).le _))
      calc
        ‖P n v‖ = ‖((discreteZWeightedEvol Φ μ γ n k).comp (P k))
            (discreteZWeightedEvol Φ μ γ k n v)‖ := by rw [hcz]
        _ ≤ ‖(discreteZWeightedEvol Φ μ γ n k).comp (P k)‖ *
            ‖discreteZWeightedEvol Φ μ γ k n v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * (μ n ^ α * μ k ^ (-α))) * max 0 C :=
          mul_le_mul hf ((hC k hkn).trans (le_max_right 0 C)) (norm_nonneg _) hKμ
        _ = (K * μ n ^ α * max 0 C) * (μ k) ^ (-α) := by ring
    have htend : Tendsto (fun k : ℤ ↦ (K * μ n ^ α * max 0 C) * (μ k) ^ (-α))
        atBot (𝓝 0) := by
      have hpos_α : 0 < -α := neg_pos.mpr hα
      have hlog : Tendsto (fun k : ℤ ↦ Real.log (μ k)) atBot atBot :=
        Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hμ.tendsto_atBot (Eventually.of_forall hμ.pos))
      have h0 : Tendsto (fun k : ℤ ↦ (μ k) ^ (-α)) atBot (𝓝 0) := by
        have hexp := Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hpos_α hlog)
        exact hexp.congr fun k ↦ (Real.rpow_def_of_pos (hμ.pos k) (-α)).symm
      simpa only [mul_zero] using h0.const_mul (K * μ n ^ α * max 0 C)
    exact norm_le_zero_iff.mp (ge_of_tendsto htend ((eventually_le_atBot n).mono hbp))
  · have h1 : ‖discreteZWeightedEvol Φ μ γ k n v‖ ≤ (K * (μ k / μ n) ^ β) * ‖v‖ := by
      rw [show discreteZWeightedEvol Φ μ γ k n v =
        ((discreteZWeightedEvol Φ μ γ k n).comp (ContinuousLinearMap.id ℝ E - P n)) v by
        simp [hPv]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbwd k n hkn) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one (hμ.div_pos k n).le (hμ.div_le_one hkn) hβ.le)) (norm_nonneg _))

/-- Uniqueness of the invariant projector witnessing `HasDiscreteZMuDichotomyWith` for any
`(μ, γ)`-weighted system. -/
theorem discreteZDichotomyProj_eq_of_dichotomy {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {P₁ P₂ : ℤ → E →L[ℝ] E} {γ K₁ α₁ β₁ K₂ α₂ β₂ : ℝ}
    (h₁ : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ) P₁ μ K₁ α₁ β₁)
    (h₂ : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ) P₂ μ K₂ α₂ β₂) :
    P₁ = P₂ :=
  funext fun n ↦ eq_of_isIdempotentElem_range_ker
    ((hasDiscreteZMuDichotomyWith_iff.mp h₁).2.2.2.1 n)
    ((hasDiscreteZMuDichotomyWith_iff.mp h₂).2.2.2.1 n)
    (by rw [← discreteZStableSubspace_eq_range_proj hΦ hμ h₁ n,
      discreteZStableSubspace_eq_range_proj hΦ hμ h₂ n])
    (by rw [← discreteZUnstableSubspace_eq_ker_proj hΦ hμ h₁ n,
      discreteZUnstableSubspace_eq_ker_proj hΦ hμ h₂ n])

/-- Canonical resolvent projector `P_γ : ℤ → E →L[ℝ] E` on `discreteZResolvent Φ μ`, returning
`id` at `⊤`, `0` at `⊥`, and the unique dichotomy projector at finite `γ ∈ ℝ`. -/
noncomputable def discreteZResolventProj (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    EReal → ℤ → E →L[ℝ] E
  | ⊥ => 0
  | ⊤ => fun _ ↦ ContinuousLinearMap.id ℝ E
  | (r : ℝ) => by
    classical
    exact if h : HasDiscreteZMuDichotomy (discreteZWeightedEvol Φ μ r) μ then
      (hasDiscreteZMuDichotomy_iff.mp h).choose
    else 0

@[simp, grind =]
lemma discreteZResolventProj_top (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    discreteZResolventProj Φ μ ⊤ = fun _ ↦ ContinuousLinearMap.id ℝ E := rfl

@[simp, grind =]
lemma discreteZResolventProj_bot (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    discreteZResolventProj Φ μ ⊥ = 0 := rfl

lemma discreteZResolventProj_coe_spec {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {r : ℝ}
    (hr : r ∈ discreteZFiniteResolvent Φ μ) :
    ∃ K α β : ℝ, HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r)
      (discreteZResolventProj Φ μ (r : EReal)) μ K α β := by
  classical
  have h := hasDiscreteZMuDichotomy_iff.mp (mem_discreteZFiniteResolvent_iff.mp hr)
  have heq : discreteZResolventProj Φ μ (r : EReal) = h.choose := by
    change (if h' : HasDiscreteZMuDichotomy (discreteZWeightedEvol Φ μ r) μ then
      (hasDiscreteZMuDichotomy_iff.mp h').choose else 0) = h.choose
    rw [dite_eq_left_of_eq_true (eq_true (mem_discreteZFiniteResolvent_iff.mp hr))]
  rw [heq]; exact h.choose_spec

lemma discreteZResolventProj_coe_eq_of_dichotomy {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {P : ℤ → E →L[ℝ] E} {r K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r) P μ K α β) :
    discreteZResolventProj Φ μ (r : EReal) = P :=
  let ⟨_, _, _, hd'⟩ := discreteZResolventProj_coe_spec
    (mem_discreteZFiniteResolvent_iff.mpr ⟨P, K, α, β, hd⟩)
  discreteZDichotomyProj_eq_of_dichotomy hΦ hμ hd' hd

private lemma norm_weighted_comp_le {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {γ₀ γ K p : ℝ} {k n : ℤ} {Q : E →L[ℝ] E}
    (hb : ‖(discreteZWeightedEvol Φ μ γ₀ k n).comp Q‖ ≤ K * (μ k / μ n) ^ p) :
    ‖(discreteZWeightedEvol Φ μ γ k n).comp Q‖ ≤ K * (μ k / μ n) ^ (p + γ₀ - γ) := by
  have hdiv := hμ.div_pos k n
  rw [discreteZWeightedEvol_eq_smul Φ hμ γ γ₀ k n, ContinuousLinearMap.smul_comp, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hdiv.le _)).trans_eq ?_
  rw [show (μ k / μ n) ^ (γ₀ - γ) * (K * (μ k / μ n) ^ p) =
    K * ((μ k / μ n) ^ p * (μ k / μ n) ^ (γ₀ - γ)) by ring,
    ← Real.rpow_add hdiv, add_sub_assoc]

/-- Persistence of `HasDiscreteZMuDichotomyWith` under small spectral perturbations. -/
theorem HasDiscreteZMuDichotomyWith.weighted_of_abs_sub_lt {Φ : ℤ → ℤ → E →L[ℝ] E}
    {P : ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {γ₀ γ K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ₀) P μ K α β)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hdist : |γ - γ₀| < min (-α) β) :
    HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ γ) P μ K
      (α + γ₀ - γ) (β + γ₀ - γ) := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, -, -, hidem, hcomm, hfwd, hbwd⟩
  have hd₁ := (abs_lt.mp (hdist.trans_le (min_le_left _ _))).1
  have hd₂ := (abs_lt.mp (hdist.trans_le (min_le_right _ _))).2
  exact hasDiscreteZMuDichotomyWith_iff.mpr ⟨hK, by linarith, by linarith, hidem,
    fun k n ↦ by rw [discreteZWeightedEvol_eq_smul Φ hμ γ γ₀ k n,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hcomm k n],
    fun k n hnk ↦ norm_weighted_comp_le hμ (hfwd k n hnk),
    fun k n hkn ↦ norm_weighted_comp_le hμ (hbwd k n hkn)⟩

/-- `discreteZFiniteResolvent Φ μ` is open in `ℝ`. -/
theorem isOpen_discreteZFiniteResolvent (Φ : ℤ → ℤ → E →L[ℝ] E) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) : IsOpen (discreteZFiniteResolvent Φ μ) :=
  Metric.isOpen_iff.mpr fun γ₀ hγ₀ ↦ by
    obtain ⟨P, K, α, β, hd⟩ :=
      hasDiscreteZMuDichotomy_iff.mp (mem_discreteZFiniteResolvent_iff.mp hγ₀)
    have hα : α < 0 := hd.2.1
    have hβ : 0 < β := hd.2.2.1
    exact ⟨min (-α) β, lt_min (neg_pos.mpr hα) hβ, fun γ hγ ↦
      mem_discreteZFiniteResolvent_iff.mpr ⟨P, K, α + γ₀ - γ, β + γ₀ - γ,
        hd.weighted_of_abs_sub_lt hμ (by simpa [Real.dist_eq] using hγ)⟩⟩

/-- `discreteZFiniteSpectrum Φ μ` is closed in `ℝ`. -/
theorem isClosed_discreteZFiniteSpectrum (Φ : ℤ → ℤ → E →L[ℝ] E) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) : IsClosed (discreteZFiniteSpectrum Φ μ) :=
  (discreteZFiniteSpectrum_eq_compl Φ μ).symm ▸
    (isOpen_discreteZFiniteResolvent Φ hμ).isClosed_compl

private lemma exists_ball_discreteZResolventProj_eq {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {γ₀ : ℝ} (hγ₀ : γ₀ ∈ discreteZFiniteResolvent Φ μ) :
    ∃ δ > 0, ∀ γ : ℝ, |γ - γ₀| < δ → γ ∈ discreteZFiniteResolvent Φ μ ∧
      discreteZResolventProj Φ μ (γ : EReal) = discreteZResolventProj Φ μ (γ₀ : EReal) := by
  obtain ⟨K, α, β, hd₀⟩ := discreteZResolventProj_coe_spec hγ₀
  have hα : α < 0 := hd₀.2.1
  have hβ : 0 < β := hd₀.2.2.1
  refine ⟨min (-α) β, lt_min (neg_pos.mpr hα) hβ, fun γ hdist ↦ ?_⟩
  have hd := hd₀.weighted_of_abs_sub_lt hμ hdist
  exact ⟨mem_discreteZFiniteResolvent_iff.mpr ⟨_, _, _, _, hd⟩,
    discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ hd⟩

private lemma discreteZResolventProj_eq_on_connected {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {S : Set ℝ} (hS : IsPreconnected S) (hsub : S ⊆ discreteZFiniteResolvent Φ μ)
    {γ₁ γ₂ : ℝ} (h₁ : γ₁ ∈ S) (h₂ : γ₂ ∈ S) :
    discreteZResolventProj Φ μ (γ₁ : EReal) = discreteZResolventProj Φ μ (γ₂ : EReal) := by
  set ρ := discreteZFiniteResolvent Φ μ
  set P₀ := discreteZResolventProj Φ μ (γ₁ : EReal)
  have hA : IsOpen {γ ∈ ρ | discreteZResolventProj Φ μ (γ : EReal) = P₀} :=
    Metric.isOpen_iff.mpr fun γ₀ ⟨hρ₀, heq₀⟩ ↦
      let ⟨δ, hδ, hb⟩ := exists_ball_discreteZResolventProj_eq hΦ hμ hρ₀
      ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ)
        ⟨hρ, heq.trans heq₀⟩⟩
  have hB : IsOpen {γ ∈ ρ | discreteZResolventProj Φ μ (γ : EReal) ≠ P₀} :=
    Metric.isOpen_iff.mpr fun γ₀ ⟨hρ₀, hne₀⟩ ↦
      let ⟨δ, hδ, hb⟩ := exists_ball_discreteZResolventProj_eq hΦ hμ hρ₀
      ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ)
        ⟨hρ, heq.symm ▸ hne₀⟩⟩
  by_contra hne
  obtain ⟨_, -, hA', hB'⟩ := hS _ _ hA hB
    (fun γ hγ ↦ (em _).imp (fun h ↦ ⟨hsub hγ, h⟩) (fun h ↦ ⟨hsub hγ, h⟩))
    ⟨γ₁, h₁, hsub h₁, rfl⟩ ⟨γ₂, h₂, hsub h₂, Ne.symm hne⟩
  exact hB'.2 hA'.2

/-- If `Φ_{μ, r}` has `μ`-dichotomy with projector `id`, then `[r, +∞] ⊆ ρ_{μD}(Φ)`. -/
lemma Ici_subset_discreteZResolvent_of_id {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {Φ : ℤ → ℤ → E →L[ℝ] E} {r K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β) :
    Ici (r : EReal) ⊆ discreteZResolvent Φ μ := by
  intro γ hγ
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, -, _, _, hfwd, _⟩
  induction γ with
  | bot => exact absurd hγ (not_le.mpr (EReal.bot_lt_coe r))
  | top => exact mem_discreteZResolvent_iff.mpr ⟨r, K, α, β, hd⟩
  | coe x =>
    have hrx : r ≤ x := EReal.coe_le_coe_iff.mp hγ
    have hd' : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ x)
        (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K (α + r - x) 1 :=
      hasDiscreteZMuDichotomyWith_id hμ hK (by linarith) fun k n hnk ↦ by
        have h1 := norm_weighted_comp_le hμ (γ := x) (Q := ContinuousLinearMap.id ℝ E)
          (hfwd k n hnk)
        simpa using h1
    exact mem_discreteZResolvent_iff.mpr ⟨_, _, _, _, hd'⟩

/-- If `Φ_{μ, r}` has `μ`-dichotomy with projector `0`, then `[-∞, r] ⊆ ρ_{μD}(Φ)`. -/
lemma Iic_subset_discreteZResolvent_of_zero {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {Φ : ℤ → ℤ → E →L[ℝ] E} {r K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r) 0 μ K α β) :
    Iic (r : EReal) ⊆ discreteZResolvent Φ μ := by
  intro γ hγ
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, -, hβ, _, _, _, hbwd⟩
  induction γ with
  | top => exact absurd hγ (not_le.mpr (EReal.coe_lt_top r))
  | bot => exact mem_discreteZResolvent_iff.mpr ⟨r, K, α, β, hd⟩
  | coe x =>
    have hxr : x ≤ r := EReal.coe_le_coe_iff.mp hγ
    have hd' : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ x)
        0 μ K (-1) (β + r - x) :=
      hasDiscreteZMuDichotomyWith_zero hμ hK (by linarith) fun k n hkn ↦ by
        have h1 := norm_weighted_comp_le hμ (γ := x) (Q := ContinuousLinearMap.id ℝ E)
          (by simpa using hbwd k n hkn)
        simpa using h1
    exact mem_discreteZResolvent_iff.mpr ⟨_, _, _, _, hd'⟩

/-- Under `μ`-bounded growth with exponent `a`, the spectrum lies in `[-a, a] ⊂ ℝ`. -/
theorem discreteZSpectrum_subset_Icc_of_growth {Φ : ℤ → ℤ → E →L[ℝ] E}
    {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) {K a : ℝ}
    (hg : HasDiscreteZMuGrowthWith Φ μ K a) :
    discreteZSpectrum Φ μ ⊆ Icc ((-a : ℝ) : EReal) ((a : ℝ) : EReal) := by
  have hK : 1 ≤ K := hg.1
  have hid : ∀ r : ℝ, a < r → HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K (a - r) 1 := fun r hr ↦
    hasDiscreteZMuDichotomyWith_id hμ hK (by linarith) fun k n hnk ↦ by
      have hdiv := hμ.div_pos k n
      rw [discreteZWeightedEvol_def, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
      refine (mul_le_mul_of_nonneg_left (hg.bound_of_le hμ hnk)
        (Real.rpow_nonneg hdiv.le _)).trans_eq ?_
      rw [show (μ k / μ n) ^ (-r) * (K * (μ k / μ n) ^ a) =
        K * ((μ k / μ n) ^ a * (μ k / μ n) ^ (-r)) by ring, ← Real.rpow_add hdiv, sub_eq_add_neg]
  have hzero : ∀ r : ℝ, r < -a → HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r)
      0 μ K (-1) (-(a + r)) := fun r hr ↦
    hasDiscreteZMuDichotomyWith_zero hμ hK (by linarith) fun k n hkn ↦ by
      have hdiv := hμ.div_pos k n
      rw [discreteZWeightedEvol_def, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
      refine (mul_le_mul_of_nonneg_left (hg.bound_of_ge hμ hkn)
        (Real.rpow_nonneg hdiv.le _)).trans_eq ?_
      rw [show (μ k / μ n) ^ (-r) * (K * (μ k / μ n) ^ (-a)) =
        K * ((μ k / μ n) ^ (-a) * (μ k / μ n) ^ (-r)) by ring, ← Real.rpow_add hdiv,
        show -a + -r = -(a + r) by ring]
  intro γ hγ; by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · cases γ with
    | bot =>
      exact hγ ((Iic_subset_discreteZResolvent_of_zero hμ (hzero (-a - 1) (by linarith)))
        (mem_Iic.mpr bot_le))
    | top => exact absurd hlt (not_lt.mpr le_top)
    | coe x =>
      exact hγ ((Iic_subset_discreteZResolvent_of_zero hμ
        (hzero x (EReal.coe_lt_coe_iff.mp hlt))) (mem_Iic.mpr le_rfl))
  · cases γ with
    | bot => exact absurd hgt (not_lt.mpr bot_le)
    | top =>
      exact hγ ((Ici_subset_discreteZResolvent_of_id hμ (hid (a + 1) (by linarith)))
        (mem_Ici.mpr le_top))
    | coe x =>
      exact hγ ((Ici_subset_discreteZResolvent_of_id hμ
        (hid x (EReal.coe_lt_coe_iff.mp hgt))) (mem_Ici.mpr le_rfl))

/-! ### 2. Finite-dimensional spectral decomposition and gap properties -/

/-- Dimension of the stable subspace `S_{μ,γ}(0)` at `n = 0`. -/
noncomputable def discreteZStableFinrank (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ)
    (γ : ℝ) : ℕ := Module.finrank ℝ (discreteZStableSubspace Φ μ γ 0)

lemma discreteZStableFinrank_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) (γ : ℝ) :
    discreteZStableFinrank Φ μ γ = Module.finrank ℝ (discreteZStableSubspace Φ μ γ 0) := rfl

private lemma finrank_range_discreteZResolventProj_eq {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    {r : ℝ} (hr : r ∈ discreteZFiniteResolvent Φ μ) (n : ℤ) :
    Module.finrank ℝ (LinearMap.range (discreteZResolventProj Φ μ (r : EReal) n : E →ₗ[ℝ] E)) =
      discreteZStableFinrank Φ μ r := by
  obtain ⟨_, _, _, hd⟩ := discreteZResolventProj_coe_spec hr
  rw [← discreteZStableSubspace_eq_range_proj hΦ hμ hd n,
    ← discreteZStableSubspace_map hΦ hμ r n 0, discreteZStableFinrank_def]
  exact ((LinearEquiv.ofBijective (Φ n 0 : E →ₗ[ℝ] E) (hΦ.bijective n 0)).submoduleMap
    (discreteZStableSubspace Φ μ r 0)).finrank_eq.symm

private lemma isOpen_discreteZStableFinrank_level {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    (k : ℕ) :
    IsOpen {r ∈ discreteZFiniteResolvent Φ μ | discreteZStableFinrank Φ μ r = k} :=
  Metric.isOpen_iff.mpr fun r₀ ⟨hρ₀, hdim₀⟩ ↦
    let ⟨δ, hδ, hb⟩ := exists_ball_discreteZResolventProj_eq hΦ hμ hρ₀
    ⟨δ, hδ, fun r hr ↦ let ⟨hρ, heq⟩ := hb r (by simpa [Real.dist_eq] using hr)
      ⟨hρ, by rw [← finrank_range_discreteZResolventProj_eq hΦ hμ hρ 0, heq,
        finrank_range_discreteZResolventProj_eq hΦ hμ hρ₀ 0, hdim₀]⟩⟩

/-- Monotonicity of `γ ↦ dim S_{μ,γ}(0)` in finite dimensions. -/
theorem monotone_discreteZStableFinrank [FiniteDimensional ℝ E] (Φ : ℤ → ℤ → E →L[ℝ] E)
    {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) : Monotone (discreteZStableFinrank Φ μ) :=
  fun _ _ hle ↦ Submodule.finrank_mono (discreteZStableSubspace_mono Φ hμ hle 0)

lemma discreteZStableFinrank_le [FiniteDimensional ℝ E] (Φ : ℤ → ℤ → E →L[ℝ] E)
    (μ : ℤ → ℝ) (γ : ℝ) : discreteZStableFinrank Φ μ γ ≤ Module.finrank ℝ E :=
  Submodule.finrank_le _

/-- Gap-filling theorem: if `γ₁ ≤ γ₂` lie in `discreteZFiniteResolvent Φ μ` with the same
stable dimension, then `[γ₁, γ₂] ⊆ discreteZFiniteResolvent Φ μ`. -/
theorem Icc_subset_discreteZFiniteResolvent_of_finrank_eq [FiniteDimensional ℝ E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h₁ : γ₁ ∈ discreteZFiniteResolvent Φ μ) (h₂ : γ₂ ∈ discreteZFiniteResolvent Φ μ)
    (hdim : discreteZStableFinrank Φ μ γ₁ = discreteZStableFinrank Φ μ γ₂) :
    Icc γ₁ γ₂ ⊆ discreteZFiniteResolvent Φ μ := by
  obtain ⟨K₁, α₁, β₁, hd₁⟩ := discreteZResolventProj_coe_spec h₁
  obtain ⟨K₂, α₂, β₂, hd₂⟩ := discreteZResolventProj_coe_spec h₂
  have hP_eq : discreteZResolventProj Φ μ (γ₁ : EReal) =
      discreteZResolventProj Φ μ (γ₂ : EReal) := funext fun n ↦
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker
      (discreteZResolventProj Φ μ (γ₁ : EReal) n : E →ₗ[ℝ] E)
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker
      (discreteZResolventProj Φ μ (γ₂ : EReal) n : E →ₗ[ℝ] E)
    have hfr₁ := finrank_range_discreteZResolventProj_eq hΦ hμ h₁ n
    have hfr₂ := finrank_range_discreteZResolventProj_eq hΦ hμ h₂ n
    eq_of_isIdempotentElem_range_ker
      ((hasDiscreteZMuDichotomyWith_iff.mp hd₁).2.2.2.1 n)
      ((hasDiscreteZMuDichotomyWith_iff.mp hd₂).2.2.2.1 n)
      (Submodule.eq_of_le_of_finrank_eq
        (by rw [← discreteZStableSubspace_eq_range_proj hΦ hμ hd₁ n,
          ← discreteZStableSubspace_eq_range_proj hΦ hμ hd₂ n]
            exact discreteZStableSubspace_mono Φ hμ hle n) (by omega))
      (Submodule.eq_of_le_of_finrank_eq
        (by rw [← discreteZUnstableSubspace_eq_ker_proj hΦ hμ hd₂ n,
          ← discreteZUnstableSubspace_eq_ker_proj hΦ hμ hd₁ n]
            exact discreteZUnstableSubspace_anti Φ hμ hle n) (by omega)).symm
  rw [← hP_eq] at hd₂
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd₁ with ⟨hK₁, hα₁, -, hidem₁, hcomm₁, hfwd₁, -⟩
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd₂ with ⟨hK₂, -, hβ₂, -, -, -, hbwd₂⟩
  have hbd : ∀ (γ₀ γ : ℝ) (k n : ℤ) (K₀ p : ℝ) (Q : E →L[ℝ] E), (μ k / μ n) ^ (γ₀ - γ) ≤ 1 →
      K₀ ≤ max K₁ K₂ →
      ‖(discreteZWeightedEvol Φ μ γ₀ k n).comp Q‖ ≤ K₀ * (μ k / μ n) ^ p →
      ‖(discreteZWeightedEvol Φ μ γ k n).comp Q‖ ≤ max K₁ K₂ * (μ k / μ n) ^ p :=
      fun γ₀ γ k n K₀ p Q hr hK hQ ↦ by
    have hdiv := (hμ.div_pos k n).le
    rw [discreteZWeightedEvol_eq_smul Φ hμ γ γ₀ k n, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hdiv _)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hQ).trans
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hdiv _))
  intro γ ⟨hγ₁, hγ₂⟩
  exact mem_discreteZFiniteResolvent_iff.mpr ⟨_, max K₁ K₂, α₁, β₂,
    hasDiscreteZMuDichotomyWith_iff.mpr ⟨hK₁.trans (le_max_left _ _), hα₁, hβ₂, hidem₁,
      fun k n ↦ by rw [discreteZWeightedEvol_eq_smul Φ hμ γ γ₁ k n,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hcomm₁ k n],
      fun k n hnk ↦ hbd γ₁ γ k n K₁ α₁ _ (Real.rpow_le_one_of_one_le_of_nonpos
        (hμ.one_le_div hnk) (sub_nonpos.mpr hγ₁)) (le_max_left _ _) (hfwd₁ k n hnk),
      fun k n hkn ↦ hbd γ₂ γ k n K₂ β₂ _ (Real.rpow_le_one (hμ.div_pos k n).le
        (hμ.div_le_one hkn) (sub_nonneg.mpr hγ₂)) (le_max_right _ _) (hbwd₂ k n hkn)⟩⟩

private lemma exists_shift_mem_of_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ δ > 0, x - δ ∈ U ∧ x + δ ∈ U :=
  let ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU x hx
  ⟨ε / 2, half_pos hε,
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using half_lt_self hε),
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using half_lt_self hε)⟩

private lemma discreteZResolventProj_eq_id_iff [FiniteDimensional ℝ E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {r : ℝ} (hr : r ∈ discreteZFiniteResolvent Φ μ) :
    discreteZResolventProj Φ μ (r : EReal) = (fun _ ↦ ContinuousLinearMap.id ℝ E) ↔
      discreteZStableFinrank Φ μ r = Module.finrank ℝ E := by
  constructor
  · intro h
    rw [← finrank_range_discreteZResolventProj_eq hΦ hμ hr 0, h]
    change Module.finrank ℝ (LinearMap.range (LinearMap.id : E →ₗ[ℝ] E)) = Module.finrank ℝ E
    rw [LinearMap.range_id, finrank_top]
  · intro hdim
    obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
    have hr0 : LinearMap.range (discreteZResolventProj Φ μ (r : EReal) 0 : E →ₗ[ℝ] E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_range_discreteZResolventProj_eq hΦ hμ hr 0).trans hdim)
    have hP0 : discreteZResolventProj Φ μ (r : EReal) 0 = ContinuousLinearMap.id ℝ E := by
      ext x
      have hx : x ∈ LinearMap.range (discreteZResolventProj Φ μ (r : EReal) 0 : E →ₗ[ℝ] E) := by
        rw [hr0]; trivial
      rcases hx with ⟨y, hy⟩
      have hidem := (hasDiscreteZMuDichotomyWith_iff.mp hd).2.2.2.1 0
      change discreteZResolventProj Φ μ (r : EReal) 0 y = x at hy
      rw [← hy, idempotent_apply_self hidem y, hy]; rfl
    ext n v
    have hcomm := DFunLike.congr_fun
      ((hasDiscreteZMuDichotomyWith_iff.mp hd).2.2.2.2.1 n 0) (Φ 0 n v)
    simp only [ContinuousLinearMap.comp_apply, discreteZWeightedEvol_apply, map_smul, hP0,
      ContinuousLinearMap.id_apply, hΦ.comp_symm_apply n 0 v] at hcomm
    have hc : (μ n / μ 0) ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos (hμ.div_pos n 0) _).ne'
    exact smul_right_injective E hc hcomm

private lemma discreteZResolventProj_eq_zero_iff [FiniteDimensional ℝ E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {r : ℝ} (hr : r ∈ discreteZFiniteResolvent Φ μ) :
    discreteZResolventProj Φ μ (r : EReal) = 0 ↔ discreteZStableFinrank Φ μ r = 0 := by
  constructor
  · intro h
    rw [← finrank_range_discreteZResolventProj_eq hΦ hμ hr 0, h]
    simp
  · intro hdim
    obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
    have hr0 : LinearMap.range (discreteZResolventProj Φ μ (r : EReal) 0 : E →ₗ[ℝ] E) = ⊥ :=
      Submodule.finrank_eq_zero.mp
        ((finrank_range_discreteZResolventProj_eq hΦ hμ hr 0).trans hdim)
    have hP0 : discreteZResolventProj Φ μ (r : EReal) 0 = 0 := by
      ext x
      have hx : discreteZResolventProj Φ μ (r : EReal) 0 x ∈ (⊥ : Submodule ℝ E) :=
        hr0 ▸ LinearMap.mem_range_self _ x
      simpa using hx
    ext n v
    have hcomm := DFunLike.congr_fun
      ((hasDiscreteZMuDichotomyWith_iff.mp hd).2.2.2.2.1 n 0) (Φ 0 n v)
    simp only [ContinuousLinearMap.comp_apply, discreteZWeightedEvol_apply, map_smul, hP0,
      zero_apply, hΦ.comp_symm_apply n 0 v] at hcomm
    have hcomm' : (μ n / μ 0) ^ (-r) • (discreteZResolventProj Φ μ (r : EReal) n) v =
        (μ n / μ 0) ^ (-r) • ((0 : ℤ → E →L[ℝ] E) n v) := by
      simpa using hcomm
    have hc : (μ n / μ 0) ^ (-r) ≠ 0 := (Real.rpow_pos_of_pos (hμ.div_pos n 0) _).ne'
    exact smul_right_injective E hc hcomm'

/-- Extended gap-constancy theorem (Spectral Theorem part (ii)): for `γ, ζ ∈ ρ_{μD}(Φ)` with
`γ < ζ`, `P_ζ = P_γ` if and only if `[γ, ζ] ⊆ ρ_{μD}(Φ)`. -/
theorem discreteZResolventProj_eq_iff_Icc_subset [Nontrivial E] [FiniteDimensional ℝ E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {γ ζ : EReal}
    (hγ : γ ∈ discreteZResolvent Φ μ) (hζ : ζ ∈ discreteZResolvent Φ μ) (hlt : γ < ζ) :
    discreteZResolventProj Φ μ ζ = discreteZResolventProj Φ μ γ ↔
      Icc γ ζ ⊆ discreteZResolvent Φ μ := by
  have hid_ne_zero : (fun _ : ℤ ↦ ContinuousLinearMap.id ℝ E) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (by simpa using DFunLike.congr_fun h0 v)
  have hIcc_coe_top : ∀ r : ℝ, r ∈ discreteZFiniteResolvent Φ μ →
      discreteZResolventProj Φ μ (r : EReal) = (fun _ ↦ ContinuousLinearMap.id ℝ E) →
      Icc (r : EReal) ⊤ ⊆ discreteZResolvent Φ μ := fun r hr heq x hx ↦ by
    obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
    rw [heq] at hd
    exact Ici_subset_discreteZResolvent_of_id hμ hd hx.1
  have hIcc_bot_coe : ∀ r : ℝ, r ∈ discreteZFiniteResolvent Φ μ →
      discreteZResolventProj Φ μ (r : EReal) = 0 →
      Icc ⊥ (r : EReal) ⊆ discreteZResolvent Φ μ := fun r hr heq x hx ↦ by
    obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
    rw [heq] at hd
    exact Iic_subset_discreteZResolvent_of_zero hμ hd hx.2
  cases γ with
  | bot =>
    cases ζ with
    | bot => exact absurd hlt (lt_irrefl ⊥)
    | top =>
      refine ⟨fun h ↦ by
        simp only [discreteZResolventProj_top, discreteZResolventProj_bot] at h
        exact absurd h hid_ne_zero,
        fun hsub ↦ ?_⟩
      exfalso
      obtain ⟨r₁, K₁, α₁, β₁, hd₁⟩ := hγ
      obtain ⟨r₂, K₂, α₂, β₂, hd₂⟩ := hζ
      set a := min r₁ (min r₂ 0)
      set b := max r₁ (max r₂ 0)
      have hab : a ≤ b := ((min_le_right _ _).trans (min_le_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      have hsub' : Icc a b ⊆ discreteZFiniteResolvent Φ μ := fun x _ ↦
        hsub (show (x : EReal) ∈ Icc ⊥ ⊤ from ⟨bot_le, le_top⟩)
      have hPeq := discreteZResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub'
        (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      have hPa : discreteZResolventProj Φ μ (a : EReal) = 0 := by
        rcases hasDiscreteZMuDichotomyWith_iff.mp hd₁ with ⟨hK₁, -, hβ₁, _, _, _, hbwd₁⟩
        exact discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ
          (hasDiscreteZMuDichotomyWith_zero hμ hK₁ (by linarith [min_le_left r₁ (min r₂ 0)])
            fun k n hkn ↦ by
              have hle : (μ k / μ n) ^ (r₁ - a) ≤ 1 := Real.rpow_le_one (hμ.div_pos k n).le
                (hμ.div_le_one hkn) (sub_nonneg.mpr (min_le_left r₁ _))
              have hdiv : (μ k / μ n) ^ (r₁ - a) * (K₁ * (μ k / μ n) ^ β₁) ≤
                  K₁ * (μ k / μ n) ^ β₁ := by
                simpa using mul_le_mul_of_nonneg_right hle
                  (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos k n).le _))
              have h1 := norm_weighted_comp_le hμ (γ := a) (Q := ContinuousLinearMap.id ℝ E)
                (by simpa using hbwd₁ k n hkn)
              have h2 : ‖discreteZWeightedEvol Φ μ a k n‖ ≤
                  K₁ * (μ k / μ n) ^ (β₁ + (r₁ - a)) := by
                simpa [add_sub_assoc] using h1
              rw [Real.rpow_add (hμ.div_pos k n)] at h2
              exact h2.trans (le_of_eq_of_le (by ring) hdiv))
      have hPb : discreteZResolventProj Φ μ (b : EReal) =
          (fun _ ↦ ContinuousLinearMap.id ℝ E) := by
        have hrb : r₂ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
        rcases hasDiscreteZMuDichotomyWith_iff.mp hd₂ with ⟨hK₂, hα₂, -, _, _, hfwd₂, _⟩
        exact discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ
          (hasDiscreteZMuDichotomyWith_id hμ hK₂ (by linarith) fun k n hnk ↦ by
            have hle : (μ k / μ n) ^ (r₂ - b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
              (hμ.one_le_div hnk) (sub_nonpos.mpr hrb)
            have hdiv : (μ k / μ n) ^ (r₂ - b) * (K₂ * (μ k / μ n) ^ α₂) ≤
                K₂ * (μ k / μ n) ^ α₂ := by
              simpa using mul_le_mul_of_nonneg_right hle
                (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos k n).le _))
            have h1 := norm_weighted_comp_le hμ (γ := b) (Q := ContinuousLinearMap.id ℝ E)
              (hfwd₂ k n hnk)
            have h2 : ‖discreteZWeightedEvol Φ μ b k n‖ ≤
                K₂ * (μ k / μ n) ^ (α₂ + (r₂ - b)) := by
              simpa [add_sub_assoc] using h1
            rw [Real.rpow_add (hμ.div_pos k n)] at h2
            exact h2.trans (le_of_eq_of_le (by ring) hdiv))
      exact hid_ne_zero (hPb.symm.trans (hPeq.symm.trans hPa))
    | coe z =>
      constructor
      · intro h
        rw [discreteZResolventProj_bot] at h
        exact hIcc_bot_coe z hζ h
      · intro hsub
        obtain ⟨r₁, K₁, α₁, β₁, hd₁⟩ := hγ
        set a := min r₁ z
        have haz : a ≤ z := min_le_right _ _
        have har : a ≤ r₁ := min_le_left _ _
        have hsub' : Icc a z ⊆ discreteZFiniteResolvent Φ μ := fun x ⟨_, hx2⟩ ↦
          hsub ⟨bot_le, EReal.coe_le_coe_iff.mpr hx2⟩
        have hPeq := discreteZResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub'
          (left_mem_Icc.mpr haz) (right_mem_Icc.mpr haz)
        have hPa : discreteZResolventProj Φ μ (a : EReal) = 0 := by
          rcases hasDiscreteZMuDichotomyWith_iff.mp hd₁ with ⟨hK₁, -, hβ₁, _, _, _, hbwd₁⟩
          exact discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ
            (hasDiscreteZMuDichotomyWith_zero hμ hK₁ (by linarith) fun k n hkn ↦ by
              have hle : (μ k / μ n) ^ (r₁ - a) ≤ 1 := Real.rpow_le_one (hμ.div_pos k n).le
                (hμ.div_le_one hkn) (sub_nonneg.mpr har)
              have hdiv : (μ k / μ n) ^ (r₁ - a) * (K₁ * (μ k / μ n) ^ β₁) ≤
                  K₁ * (μ k / μ n) ^ β₁ := by
                simpa using mul_le_mul_of_nonneg_right hle
                  (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos k n).le _))
              have h1 := norm_weighted_comp_le hμ (γ := a) (Q := ContinuousLinearMap.id ℝ E)
                (by simpa using hbwd₁ k n hkn)
              have h2 : ‖discreteZWeightedEvol Φ μ a k n‖ ≤
                  K₁ * (μ k / μ n) ^ (β₁ + (r₁ - a)) := by
                simpa [add_sub_assoc] using h1
              rw [Real.rpow_add (hμ.div_pos k n)] at h2
              exact h2.trans (le_of_eq_of_le (by ring) hdiv))
        rw [discreteZResolventProj_bot, ← hPeq, hPa]
  | top => exact absurd hlt (not_lt.mpr le_top)
  | coe g =>
    cases ζ with
    | bot => exact absurd hlt (not_lt.mpr bot_le)
    | top =>
      constructor
      · intro h
        rw [discreteZResolventProj_top] at h
        exact hIcc_coe_top g hγ h.symm
      · intro hsub
        obtain ⟨r₂, K₂, α₂, β₂, hd₂⟩ := hζ
        set b := max g r₂
        have hgb : g ≤ b := le_max_left _ _
        have hrb : r₂ ≤ b := le_max_right _ _
        have hsub' : Icc g b ⊆ discreteZFiniteResolvent Φ μ := fun x ⟨hx1, _⟩ ↦
          hsub ⟨EReal.coe_le_coe_iff.mpr hx1, le_top⟩
        have hPeq := discreteZResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub'
          (left_mem_Icc.mpr hgb) (right_mem_Icc.mpr hgb)
        have hPb : discreteZResolventProj Φ μ (b : EReal) =
            (fun _ ↦ ContinuousLinearMap.id ℝ E) := by
          rcases hasDiscreteZMuDichotomyWith_iff.mp hd₂ with ⟨hK₂, hα₂, -, _, _, hfwd₂, _⟩
          exact discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ
            (hasDiscreteZMuDichotomyWith_id hμ hK₂ (by linarith) fun k n hnk ↦ by
              have hle : (μ k / μ n) ^ (r₂ - b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
                (hμ.one_le_div hnk) (sub_nonpos.mpr hrb)
              have hdiv : (μ k / μ n) ^ (r₂ - b) * (K₂ * (μ k / μ n) ^ α₂) ≤
                  K₂ * (μ k / μ n) ^ α₂ := by
                simpa using mul_le_mul_of_nonneg_right hle
                  (mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos k n).le _))
              have h1 := norm_weighted_comp_le hμ (γ := b) (Q := ContinuousLinearMap.id ℝ E)
                (hfwd₂ k n hnk)
              have h2 : ‖discreteZWeightedEvol Φ μ b k n‖ ≤
                  K₂ * (μ k / μ n) ^ (α₂ + (r₂ - b)) := by
                simpa [add_sub_assoc] using h1
              rw [Real.rpow_add (hμ.div_pos k n)] at h2
              exact h2.trans (le_of_eq_of_le (by ring) hdiv))
        rw [discreteZResolventProj_top, hPeq, hPb]
    | coe z =>
      have hgz : g ≤ z := (EReal.coe_lt_coe_iff.mp hlt).le
      constructor
      · intro h
        have hdim : discreteZStableFinrank Φ μ g = discreteZStableFinrank Φ μ z := by
          rw [← finrank_range_discreteZResolventProj_eq hΦ hμ hγ 0, ← h,
            finrank_range_discreteZResolventProj_eq hΦ hμ hζ 0]
        intro x hx
        cases x with
        | bot => exact absurd hx.1 (not_le.mpr (EReal.bot_lt_coe g))
        | top => exact absurd hx.2 (not_le.mpr (EReal.coe_lt_top z))
        | coe y =>
          exact Icc_subset_discreteZFiniteResolvent_of_finrank_eq hΦ hμ hgz hγ hζ hdim
            ⟨EReal.coe_le_coe_iff.mp hx.1, EReal.coe_le_coe_iff.mp hx.2⟩
      · intro hsub
        have hsub' : Icc g z ⊆ discreteZFiniteResolvent Φ μ := fun y ⟨hy1, hy2⟩ ↦
          hsub ⟨EReal.coe_le_coe_iff.mpr hy1, EReal.coe_le_coe_iff.mpr hy2⟩
        exact (discreteZResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub'
          (left_mem_Icc.mpr hgz) (right_mem_Icc.mpr hgz)).symm

/-- Spectral Theorem part (iii): if `γ < ζ` lie in different spectral gaps (`¬ [γ, ζ] ⊆ ρ`),
then `range (P_γ n) < range (P_ζ n)` and `ker (P_ζ n) < ker (P_γ n)` for every `n : ℤ`. -/
theorem discreteZRange_lt_and_ker_gt_of_not_Icc_subset [Nontrivial E] [FiniteDimensional ℝ E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {γ ζ : EReal}
    (hγ : γ ∈ discreteZResolvent Φ μ) (hζ : ζ ∈ discreteZResolvent Φ μ) (hlt : γ < ζ)
    (hnot : ¬ Icc γ ζ ⊆ discreteZResolvent Φ μ) (n : ℤ) :
    LinearMap.range (discreteZResolventProj Φ μ γ n : E →ₗ[ℝ] E) <
        LinearMap.range (discreteZResolventProj Φ μ ζ n : E →ₗ[ℝ] E) ∧
      LinearMap.ker (discreteZResolventProj Φ μ ζ n : E →ₗ[ℝ] E) <
        LinearMap.ker (discreteZResolventProj Φ μ γ n : E →ₗ[ℝ] E) := by
  have hPne : discreteZResolventProj Φ μ ζ ≠ discreteZResolventProj Φ μ γ := fun h ↦
    hnot ((discreteZResolventProj_eq_iff_Icc_subset hΦ hμ hγ hζ hlt).mp h)
  have hle_rk : ∀ (g z : EReal), g ∈ discreteZResolvent Φ μ → z ∈ discreteZResolvent Φ μ →
      g ≤ z →
      LinearMap.range (discreteZResolventProj Φ μ g n : E →ₗ[ℝ] E) ≤
        LinearMap.range (discreteZResolventProj Φ μ z n : E →ₗ[ℝ] E) ∧
      LinearMap.ker (discreteZResolventProj Φ μ z n : E →ₗ[ℝ] E) ≤
        LinearMap.ker (discreteZResolventProj Φ μ g n : E →ₗ[ℝ] E) := by
    intro g z hg hz hgz
    cases g with
    | bot =>
      simp only [discreteZResolventProj_bot, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero,
        LinearMap.range_zero, LinearMap.ker_zero]
      exact ⟨bot_le, le_top⟩
    | top =>
      have hz_top : z = ⊤ := top_unique hgz
      subst hz_top; exact ⟨le_rfl, le_rfl⟩
    | coe g' =>
      cases z with
      | bot => exact absurd hgz (not_le.mpr (EReal.bot_lt_coe g'))
      | top =>
        simp only [discreteZResolventProj_top]
        change LinearMap.range _ ≤ LinearMap.range (LinearMap.id : E →ₗ[ℝ] E) ∧
          LinearMap.ker (LinearMap.id : E →ₗ[ℝ] E) ≤ LinearMap.ker _
        rw [LinearMap.range_id, LinearMap.ker_id]; exact ⟨le_top, bot_le⟩
      | coe z' =>
        have hg'z' : g' ≤ z' := EReal.coe_le_coe_iff.mp hgz
        obtain ⟨_, _, _, hd_g⟩ := discreteZResolventProj_coe_spec hg
        obtain ⟨_, _, _, hd_z⟩ := discreteZResolventProj_coe_spec hz
        rw [← discreteZStableSubspace_eq_range_proj hΦ hμ hd_g n,
          ← discreteZStableSubspace_eq_range_proj hΦ hμ hd_z n,
          ← discreteZUnstableSubspace_eq_ker_proj hΦ hμ hd_g n,
          ← discreteZUnstableSubspace_eq_ker_proj hΦ hμ hd_z n]
        exact ⟨discreteZStableSubspace_mono Φ hμ hg'z' n,
          discreteZUnstableSubspace_anti Φ hμ hg'z' n⟩
  have ⟨hRle, hKle⟩ := hle_rk γ ζ hγ hζ hlt.le
  have hidem_of_mem : ∀ w ∈ discreteZResolvent Φ μ,
      IsIdempotentElem (discreteZResolventProj Φ μ w n) := fun w hw ↦ by
    cases w with
    | bot => simp [IsIdempotentElem]
    | top => rw [discreteZResolventProj_top]; exact ContinuousLinearMap.id_comp _
    | coe w' =>
      obtain ⟨_, _, _, hdw⟩ := discreteZResolventProj_coe_spec hw
      exact (hasDiscreteZMuDichotomyWith_iff.mp hdw).2.2.2.1 n
  have hcomm_of_mem : ∀ w ∈ discreteZResolvent Φ μ, ∀ k m : ℤ,
      (discreteZResolventProj Φ μ w k).comp (Φ k m) =
        (Φ k m).comp (discreteZResolventProj Φ μ w m) := fun w hw k m ↦ by
    cases w with
    | bot => simp
    | top => simp
    | coe w' =>
      obtain ⟨_, _, _, hdw⟩ := discreteZResolventProj_coe_spec hw
      have hc := (hasDiscreteZMuDichotomyWith_iff.mp hdw).2.2.2.2.1 k m
      ext x
      have hx := DFunLike.congr_fun hc x
      simp only [ContinuousLinearMap.comp_apply, discreteZWeightedEvol_apply, map_smul] at hx ⊢
      have hne : (μ k / μ m) ^ (-w') ≠ 0 := (Real.rpow_pos_of_pos (hμ.div_pos k m) _).ne'
      exact smul_right_injective E hne hx
  have hneq_n : discreteZResolventProj Φ μ γ n ≠ discreteZResolventProj Φ μ ζ n := by
    intro heq
    apply hPne
    ext k x
    have hcγ := DFunLike.congr_fun (hcomm_of_mem γ hγ k n) (Φ n k x)
    have hcζ := DFunLike.congr_fun (hcomm_of_mem ζ hζ k n) (Φ n k x)
    simp only [ContinuousLinearMap.comp_apply, hΦ.comp_symm_apply k n x] at hcγ hcζ
    rw [hcζ, hcγ, heq]
  have hRne : LinearMap.range (discreteZResolventProj Φ μ γ n : E →ₗ[ℝ] E) ≠
      LinearMap.range (discreteZResolventProj Φ μ ζ n : E →ₗ[ℝ] E) := by
    intro hReq
    have hfr1 := LinearMap.finrank_range_add_finrank_ker
      (discreteZResolventProj Φ μ γ n : E →ₗ[ℝ] E)
    have hfr2 := LinearMap.finrank_range_add_finrank_ker
      (discreteZResolventProj Φ μ ζ n : E →ₗ[ℝ] E)
    have hKeq : LinearMap.ker (discreteZResolventProj Φ μ ζ n : E →ₗ[ℝ] E) =
        LinearMap.ker (discreteZResolventProj Φ μ γ n : E →ₗ[ℝ] E) :=
      Submodule.eq_of_le_of_finrank_eq hKle (by rw [hReq] at hfr1; omega)
    exact hneq_n (eq_of_isIdempotentElem_range_ker (hidem_of_mem γ hγ) (hidem_of_mem ζ hζ)
      hReq hKeq.symm)
  have hKne : LinearMap.ker (discreteZResolventProj Φ μ ζ n : E →ₗ[ℝ] E) ≠
      LinearMap.ker (discreteZResolventProj Φ μ γ n : E →ₗ[ℝ] E) := by
    intro hKeq
    have hfr1 := LinearMap.finrank_range_add_finrank_ker
      (discreteZResolventProj Φ μ γ n : E →ₗ[ℝ] E)
    have hfr2 := LinearMap.finrank_range_add_finrank_ker
      (discreteZResolventProj Φ μ ζ n : E →ₗ[ℝ] E)
    have hReq : LinearMap.range (discreteZResolventProj Φ μ γ n : E →ₗ[ℝ] E) =
        LinearMap.range (discreteZResolventProj Φ μ ζ n : E →ₗ[ℝ] E) :=
      Submodule.eq_of_le_of_finrank_eq hRle (by rw [hKeq] at hfr2; omega)
    exact hRne hReq
  exact ⟨lt_of_le_of_ne hRle hRne, lt_of_le_of_ne hKle hKne⟩

/-- Finite-dimensional discrete extended spectral decomposition theorem: `Σ_{μD}(Φ)` decomposes
into `1 ≤ m ≤ dim E` disjoint closed intervals in `EReal` (`[-∞, +∞]`). -/
theorem exists_discreteZSpectrum_decomposition [Nontrivial E] [FiniteDimensional ℝ E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ) {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) :
    ∃ (m : ℕ) (a_end b_end : Fin m → EReal), 1 ≤ m ∧ m ≤ Module.finrank ℝ E ∧
      (∀ i : Fin m, a_end i ≤ b_end i) ∧
      (∀ i j : Fin m, i < j → b_end i < a_end j) ∧
      discreteZSpectrum Φ μ = ⋃ i : Fin m, Icc (a_end i) (b_end i) := by
  classical
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  set ρ := discreteZFiniteResolvent Φ μ
  set f := discreteZStableFinrank Φ μ
  have hf_mono : Monotone f := monotone_discreteZStableFinrank Φ hμ
  have hf_le : ∀ x, f x ≤ d := discreteZStableFinrank_le Φ μ
  have hopen : ∀ k, IsOpen {x ∈ ρ | f x = k} := isOpen_discreteZStableFinrank_level hΦ hμ
  have hconv : ∀ k, OrdConnected {x ∈ ρ | f x = k} := fun _ ↦
    ⟨fun _ hx _ hy _ hz ↦ ⟨Icc_subset_discreteZFiniteResolvent_of_finrank_eq hΦ hμ
      (hz.1.trans hz.2) hx.1 hy.1 (hx.2.trans hy.2.symm) hz,
      le_antisymm ((hf_mono hz.2).trans_eq hy.2) (hx.2.symm.trans_le (hf_mono hz.1))⟩⟩
  set U : ℕ → Set ℝ := fun k ↦ {x ∈ ρ | f x = k}
  have hU_lt : ∀ {k₁ k₂}, k₁ < k₂ → ∀ x ∈ U k₁, ∀ y ∈ U k₂, x < y := fun _ x hx y hy ↦ by
    by_contra hnot; have := hf_mono (not_lt.mp hnot); rw [hx.2, hy.2] at this; omega
  have hbot_iff : (⊥ : EReal) ∈ discreteZResolvent Φ μ ↔ (U 0).Nonempty := by
    constructor
    · rintro ⟨r, K, α, β, hd⟩
      have hr : r ∈ ρ := mem_discreteZFiniteResolvent_iff.mpr ⟨0, K, α, β, hd⟩
      exact ⟨r, hr, (discreteZResolventProj_eq_zero_iff hΦ hμ hr).mp
        (discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ hd)⟩
    · rintro ⟨r, hr, hr0⟩
      obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
      rw [(discreteZResolventProj_eq_zero_iff hΦ hμ hr).mpr hr0] at hd
      exact ⟨r, K, α, β, hd⟩
  have htop_iff : (⊤ : EReal) ∈ discreteZResolvent Φ μ ↔ (U d).Nonempty := by
    constructor
    · rintro ⟨r, K, α, β, hd⟩
      have hr : r ∈ ρ := mem_discreteZFiniteResolvent_iff.mpr
        ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, K, α, β, hd⟩
      exact ⟨r, hr, (discreteZResolventProj_eq_id_iff hΦ hμ hr).mp
        (discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ hd)⟩
    · rintro ⟨r, hr, hrd⟩
      obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
      rw [(discreteZResolventProj_eq_id_iff hΦ hμ hr).mpr hrd] at hd
      exact ⟨r, K, α, β, hd⟩
  have hU0_not_bddBelow : (U 0).Nonempty → ¬ BddBelow (U 0) := fun ⟨r, hr, hr0⟩ ⟨B, hB⟩ ↦ by
    obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
    rw [(discreteZResolventProj_eq_zero_iff hΦ hμ hr).mpr hr0] at hd
    have hx : min r (B - 1) ∈ U 0 :=
      ⟨Iic_subset_discreteZResolvent_of_zero hμ hd (EReal.coe_le_coe_iff.mpr (min_le_left _ _)),
        le_antisymm (by simpa only [hr0] using hf_mono (min_le_left r (B - 1))) (Nat.zero_le _)⟩
    linarith [hB hx, min_le_right r (B - 1)]
  have hUd_not_bddAbove : (U d).Nonempty → ¬ BddAbove (U d) := fun ⟨r, hr, hrd⟩ ⟨B, hB⟩ ↦ by
    obtain ⟨K, α, β, hd⟩ := discreteZResolventProj_coe_spec hr
    rw [(discreteZResolventProj_eq_id_iff hΦ hμ hr).mpr hrd] at hd
    have hx : max r (B + 1) ∈ U d :=
      ⟨Ici_subset_discreteZResolvent_of_id hμ hd (EReal.coe_le_coe_iff.mpr (le_max_left _ _)),
        le_antisymm (hf_le _) (by simpa only [hrd] using hf_mono (le_max_left r (B + 1)))⟩
    linarith [hB hx, le_max_right r (B + 1)]
  set S : Finset ℕ := (Finset.range (d + 1)).filter (fun k ↦ (U k).Nonempty)
  set T : Finset ℕ := insert 0 (insert d S)
  have h0T : 0 ∈ T := Finset.mem_insert_self _ _
  have hdT : d ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hT_sub : T ⊆ Finset.range (d + 1) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · exact Finset.mem_range.mpr (Nat.succ_pos d)
    · rcases Finset.mem_insert.mp hk1 with rfl | hk2
      · exact Finset.mem_range.mpr (Nat.lt_succ_self d)
      · exact (Finset.mem_filter.mp hk2).1
  have hT_ge : 2 ≤ T.card := by
    simpa [Finset.card_pair hd_pos.ne'.symm] using
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0T, Finset.singleton_subset_iff.mpr hdT⟩)
  have hT_le : T.card ≤ d + 1 :=
    (Finset.card_le_card hT_sub).trans_eq (Finset.card_range (d + 1))
  set m := T.card - 1
  have hTcard : T.card = m + 1 := by omega
  let ks : Fin (m + 1) ↪o ℕ := T.orderEmbOfFin hTcard
  have hks_mem : ∀ j, ks j ∈ T := Finset.orderEmbOfFin_mem T hTcard
  have hks_surj : ∀ k ∈ T, ∃ j : Fin (m + 1), ks j = k := fun k hk ↦ by
    change k ∈ Set.range ks; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hk
  have hks_zero : ks 0 = 0 :=
    let ⟨j, _⟩ := hks_surj 0 h0T; have := ks.monotone (Fin.zero_le j); by omega
  have hks_last : ks (Fin.last m) = d :=
    let ⟨j, _⟩ := hks_surj d hdT; have := ks.monotone (Fin.le_last j)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hT_sub (hks_mem (Fin.last m))))
    by omega
  have hmemS_iff : ∀ k, k ∈ S ↔ (U k).Nonempty := fun k ↦
    ⟨fun hk ↦ (Finset.mem_filter.mp hk).2, fun hne ↦ by
      obtain ⟨x, hx⟩ := hne
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hx.2 ▸ hf_le x)), ⟨x, hx⟩⟩⟩
  have hks_memS_of_pos_lt : ∀ j : Fin (m + 1), 0 < j → j < Fin.last m → ks j ∈ S :=
    fun j hj0 hjl ↦ by
    have h0_lt : 0 < ks j := hks_zero ▸ ks.strictMono hj0
    have h_lt_d : ks j < d := hks_last ▸ ks.strictMono hjl
    rcases Finset.mem_insert.mp (hks_mem j) with h0' | h1'
    · omega
    · rcases Finset.mem_insert.mp h1' with hd' | hS'
      · omega
      · exact hS'
  set E_set : ℕ → Set EReal := fun k ↦ (fun r : ℝ ↦ (r : EReal)) '' U k
  let a_end : Fin m → EReal := fun i ↦ sSup (E_set (ks i.castSucc))
  let b_end : Fin m → EReal := fun i ↦ sInf (E_set (ks i.succ))
  have ha_le_b : ∀ i : Fin m, a_end i ≤ b_end i := fun i ↦ by
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le
  have hb_lt_a : ∀ i j : Fin m, i < j → b_end i < a_end j := fun i j hij ↦ by
    have hij_succ : i.succ ≤ j.castSucc := hij
    have hjS : ks i.succ ∈ S :=
      hks_memS_of_pos_lt i.succ (Fin.succ_pos i) (lt_of_le_of_lt hij_succ (Fin.castSucc_lt_last j))
    obtain ⟨x₀, hx₀⟩ := (hmemS_iff _).mp hjS
    obtain ⟨δ, hδ, hm, hp⟩ := exists_shift_mem_of_isOpen (hopen (ks i.succ)) hx₀
    have h1 : b_end i ≤ ((x₀ - δ : ℝ) : EReal) := sInf_le ⟨x₀ - δ, hm, rfl⟩
    have h2 : ((x₀ + δ : ℝ) : EReal) ≤ a_end j := by
      rcases hij_succ.eq_or_lt with hEq | hlt
      · exact le_sSup ⟨x₀ + δ, hEq ▸ hp, rfl⟩
      · have hjS2 : ks j.castSucc ∈ S :=
          hks_memS_of_pos_lt j.castSucc (lt_of_lt_of_le (Fin.succ_pos i) hij_succ)
            (Fin.castSucc_lt_last j)
        obtain ⟨y₀, hy₀⟩ := (hmemS_iff _).mp hjS2
        exact (EReal.coe_le_coe_iff.mpr (hU_lt (ks.strictMono hlt) _ hp _ hy₀).le).trans
          (le_sSup ⟨y₀, hy₀, rfl⟩)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h2)
  refine ⟨m, a_end, b_end, by omega, by omega, ha_le_b, hb_lt_a, ?_⟩
  ext γ; constructor
  · intro hγ
    cases γ with
    | bot =>
      rw [mem_discreteZSpectrum_iff, ← mem_discreteZResolvent_iff, hbot_iff] at hγ
      have hm_pos : 0 < m := by omega
      refine mem_iUnion.mpr ⟨⟨0, hm_pos⟩, ?_, bot_le⟩
      have hE0 : E_set (ks (⟨0, hm_pos⟩ : Fin m).castSucc) = ∅ := by
        change E_set (ks 0) = ∅
        rw [hks_zero]
        exact image_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun x hx ↦ hγ ⟨x, hx⟩)
      change a_end ⟨0, hm_pos⟩ ≤ ⊥
      rw [show a_end ⟨0, hm_pos⟩ = sSup (E_set (ks (⟨0, hm_pos⟩ : Fin m).castSucc)) from rfl, hE0,
        sSup_empty]
    | top =>
      rw [mem_discreteZSpectrum_iff, ← mem_discreteZResolvent_iff, htop_iff] at hγ
      have hm_pos : 0 < m := by omega
      set ilast : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
      have hsucc_last : ilast.succ = Fin.last m := Fin.ext (by simp [ilast]; omega)
      refine mem_iUnion.mpr ⟨ilast, le_top, ?_⟩
      have hEd : E_set (ks ilast.succ) = ∅ := by
        rw [hsucc_last, hks_last]
        exact image_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun x hx ↦ hγ ⟨x, hx⟩)
      change ⊤ ≤ b_end ilast
      rw [show b_end ilast = sInf (E_set (ks ilast.succ)) from rfl, hEd, sInf_empty]
    | coe x =>
      have hxρ : x ∉ ρ := hγ
      by_contra hnot
      simp only [mem_iUnion, mem_Icc, not_exists, not_and_or, not_le] at hnot
      have ha_all : ∀ i : Fin m, (x : EReal) < a_end i ∨ b_end i < (x : EReal) := hnot
      have hreach : ∀ j : Fin (m + 1), j ≠ 0 ∨ (U 0).Nonempty →
          ∃ y ∈ U (ks j), y ≤ x := by
        intro j
        induction j using Fin.induction with
        | zero =>
          rintro (habs | hne0)
          · exact absurd rfl habs
          · have hnb : ¬ BddBelow (U 0) := hU0_not_bddBelow hne0
            rw [not_bddBelow_iff] at hnb
            obtain ⟨y, hy, hyx⟩ := hnb x
            exact ⟨y, hks_zero.symm ▸ hy, hyx.le⟩
        | succ i ih =>
          intro _
          have hb_lt : b_end i < (x : EReal) := by
            rcases ha_all i with hlt_a | hlt_b
            · exfalso
              have hi_cond : i.castSucc ≠ 0 ∨ (U 0).Nonempty := by
                by_cases h0eq : i.castSucc = 0
                · right
                  by_contra h0empty
                  have hE0 : E_set (ks i.castSucc) = ∅ := by
                    rw [h0eq, hks_zero]
                    exact image_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun w hw ↦
                      h0empty ⟨w, hw⟩)
                  have ha_bot : a_end i = ⊥ := by
                    change sSup (E_set (ks i.castSucc)) = ⊥
                    rw [hE0, sSup_empty]
                  rw [ha_bot] at hlt_a
                  exact not_lt_of_ge bot_le hlt_a
                · exact Or.inl h0eq
              obtain ⟨y, hy, hyx⟩ := ih hi_cond
              have hlt_sup : (x : EReal) < sSup (E_set (ks i.castSucc)) := hlt_a
              have hex : ∃ z ∈ U (ks i.castSucc), x < z := by
                by_contra hnone; push Not at hnone
                have hsup_le : sSup (E_set (ks i.castSucc)) ≤ (x : EReal) := by
                  refine sSup_le ?_
                  rintro _ ⟨z, hz, rfl⟩
                  exact EReal.coe_le_coe_iff.mpr (hnone z hz)
                exact (lt_irrefl (x : EReal)) (hlt_sup.trans_le hsup_le)
              obtain ⟨z, hz, hxz⟩ := hex
              exact hxρ ((hconv (ks i.castSucc)).out hy hz ⟨hyx, hxz.le⟩).1
            · exact hlt_b
          have hex : ∃ z ∈ U (ks i.succ), z < x := by
            by_contra hnone; push Not at hnone
            have hle_inf : (x : EReal) ≤ sInf (E_set (ks i.succ)) := by
              refine le_sInf ?_
              rintro _ ⟨z, hz, rfl⟩
              exact EReal.coe_le_coe_iff.mpr (hnone z hz)
            have hlt_inf : sInf (E_set (ks i.succ)) < (x : EReal) := hb_lt
            have : sInf (E_set (ks i.succ)) < sInf (E_set (ks i.succ)) :=
              hlt_inf.trans_le hle_inf
            exact (lt_irrefl _) this
          obtain ⟨z, hz, hzx⟩ := hex
          exact ⟨z, hz, hzx.le⟩
      have hm_pos : 0 < m := by omega
      have hlast_ne : Fin.last m ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      obtain ⟨y, hy, hyx⟩ := hreach (Fin.last m) (Or.inl hlast_ne)
      rw [hks_last] at hy
      have hnbd : ¬ BddAbove (U d) := hUd_not_bddAbove ⟨y, hy⟩
      rw [not_bddAbove_iff] at hnbd
      obtain ⟨z, hz, hxz⟩ := hnbd x
      exact hxρ ((hconv d).out hy hz ⟨hyx, hxz.le⟩).1
  · intro hmem hρ
    obtain ⟨i, ha_le, hb_le⟩ := mem_iUnion.mp hmem
    cases γ with
    | bot =>
      have hne0 : (U 0).Nonempty := hbot_iff.mp hρ
      obtain ⟨y, hy⟩ := hne0
      have hi_nonempty : (E_set (ks i.castSucc)).Nonempty := by
        by_cases h0eq : i.castSucc = 0
        · exact ⟨(y : EReal), y, by simpa [h0eq, hks_zero] using hy, rfl⟩
        · have h0lt : 0 < i.castSucc := Fin.pos_of_ne_zero h0eq
          have hjS := hks_memS_of_pos_lt i.castSucc h0lt (Fin.castSucc_lt_last i)
          obtain ⟨z, hz⟩ := (hmemS_iff _).mp hjS
          exact ⟨(z : EReal), z, hz, rfl⟩
      obtain ⟨_, w, hw, rfl⟩ := hi_nonempty
      have hlt : (⊥ : EReal) < a_end i := (EReal.bot_lt_coe w).trans_le (le_sSup ⟨w, hw, rfl⟩)
      exact absurd ha_le (not_le.mpr hlt)
    | top =>
      have hned : (U d).Nonempty := htop_iff.mp hρ
      obtain ⟨y, hy⟩ := hned
      have hsucc_nonempty : (E_set (ks i.succ)).Nonempty := by
        by_cases hlast : i.succ = Fin.last m
        · exact ⟨(y : EReal), y, by simpa [hlast, hks_last] using hy, rfl⟩
        · have hjS := hks_memS_of_pos_lt i.succ (Fin.succ_pos i)
            (lt_of_le_of_ne (Fin.le_last i.succ) hlast)
          obtain ⟨z, hz⟩ := (hmemS_iff _).mp hjS
          exact ⟨(z : EReal), z, hz, rfl⟩
      obtain ⟨_, w, hw, rfl⟩ := hsucc_nonempty
      have hlt : b_end i < ⊤ := (sInf_le (Set.mem_image_of_mem _ hw)).trans_lt (EReal.coe_lt_top w)
      exact absurd hb_le (not_le.mpr hlt)
    | coe x =>
      have hxρ : x ∈ ρ := hρ
      have hfxS : f x ∈ S := (hmemS_iff (f x)).mpr ⟨x, hxρ, rfl⟩
      have hfxT : f x ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hfxS)
      obtain ⟨j, hj⟩ := hks_surj (f x) hfxT
      obtain ⟨δ, hδ, hm, hp⟩ := exists_shift_mem_of_isOpen (hopen (ks j)) ⟨hxρ, hj.symm⟩
      by_cases hji : j ≤ i.castSucc
      · have hle_sup : ((x + δ : ℝ) : EReal) ≤ a_end i := by
          rcases hji.eq_or_lt with hEq | hlt
          · exact le_sSup ⟨x + δ, hEq ▸ hp, rfl⟩
          · have hjS := hks_memS_of_pos_lt i.castSucc (lt_of_le_of_lt (Fin.zero_le _) hlt)
              (Fin.castSucc_lt_last i)
            obtain ⟨y₀, hy₀⟩ := (hmemS_iff _).mp hjS
            exact (EReal.coe_le_coe_iff.mpr (hU_lt (ks.strictMono hlt) _ hp _ hy₀).le).trans
              (le_sSup ⟨y₀, hy₀, rfl⟩)
        have hcontr : x + δ ≤ x := EReal.coe_le_coe_iff.mp (hle_sup.trans ha_le)
        linarith
      · have hij : i.succ ≤ j := by
          have : i.val < j.val := not_le.mp hji; change i.val + 1 ≤ j.val; omega
        have hinf_le : b_end i ≤ ((x - δ : ℝ) : EReal) := by
          rcases hij.eq_or_lt with hEq | hlt
          · exact sInf_le ⟨x - δ, hEq ▸ hm, rfl⟩
          · have hjS := hks_memS_of_pos_lt i.succ (Fin.succ_pos i)
              (hlt.trans_le (Fin.le_last j))
            obtain ⟨y₀, hy₀⟩ := (hmemS_iff _).mp hjS
            exact (sInf_le (Set.mem_image_of_mem _ hy₀)).trans
              (EReal.coe_le_coe_iff.mpr (hU_lt (ks.strictMono hlt) _ hy₀ _ hm).le)
        have hcontr : x ≤ x - δ := EReal.coe_le_coe_iff.mp (hb_le.trans hinf_le)
        linarith

end SpectralTheory

/-! ### 3. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Constant scalar discrete contraction `x(k + 1) = e⁻¹ x(k)` on `ℝ`. -/
noncomputable def expContractionZ : ℤ → ℝ ≃L[ℝ] ℝ :=
  scalarDiscreteEquiv (fun _ ↦ Real.exp (-1)) (fun _ ↦ Real.exp_ne_zero _)

/-- `discreteZEvol expContractionZ k n` equals multiplication by `exp (-(k - n))`. -/
theorem discreteZEvol_expContractionZ (k n : ℤ) (x : ℝ) :
    discreteZEvol expContractionZ k n x = Real.exp (-(k - n : ℝ)) * x := by
  have hpow : ∀ m : ℤ, ∀ d : ℕ, ∀ y : ℝ, discreteZEvolAux expContractionZ m d y =
      Real.exp (-(d : ℝ)) * y := by
    intro m d y
    induction d with
    | zero => simp [discreteZEvolAux_zero]
    | succ d ih =>
      rw [discreteZEvolAux_succ, ContinuousLinearEquiv.trans_apply, ih, expContractionZ,
        scalarDiscreteEquiv_apply, ← mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
  by_cases hnk : n ≤ k
  · rw [discreteZEvol_def]; simp only [hnk, ↓reduceIte]
    rw [hpow n (k - n).toNat x]
    congr 2
    have hto : ((k - n).toNat : ℝ) = (k - n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hnk)
    linarith
  · have hkn : k ≤ n := (not_le.mp hnk).le
    rw [discreteZEvol_def]; simp only [hnk, ↓reduceIte]
    set d := (n - k).toNat
    have hinv : (discreteZEvolAux expContractionZ k d).symm x = Real.exp (d : ℝ) * x := by
      apply (discreteZEvolAux expContractionZ k d).injective
      rw [(discreteZEvolAux expContractionZ k d).apply_symm_apply, hpow k d, ← mul_assoc,
        ← Real.exp_add]
      simp
    change (discreteZEvolAux expContractionZ k d).symm x = Real.exp (-(k - n : ℝ)) * x
    rw [hinv]
    congr 2
    have hd : (d : ℝ) = (n - k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hkn)
    linarith

/-- Positive witness: `expContractionZ` admits uniform `discreteExpZRate`-dichotomy with
projector `id` and `K = 1, α = -1, β = 1`. -/
theorem hasDiscreteZMuDichotomyWith_expContractionZ :
    HasDiscreteZMuDichotomyWith
      (fun k n ↦ (discreteZEvol expContractionZ k n : ℝ →L[ℝ] ℝ))
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) discreteExpZRate 1 (-1) 1 := by
  have hμ := isTwoSidedDiscreteGrowthRate_discreteExpZRate
  refine hasDiscreteZMuDichotomyWith_id hμ le_rfl (by norm_num) fun k n hnk ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_one (Real.rpow_nonneg (hμ.div_pos k n).le _)) fun x ↦ ?_
  simp only [ContinuousLinearEquiv.coe_coe, discreteZEvol_expContractionZ, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.exp_pos _), discreteExpZRate_apply, one_mul]
  rw [← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_neg_one]

/-- Positive witness: the `discreteExpZRate`-spectrum of `expContractionZ` is `{-1}`. -/
theorem discreteZSpectrum_expContractionZ :
    discreteZSpectrum (fun k n ↦ (discreteZEvol expContractionZ k n : ℝ →L[ℝ] ℝ))
      discreteExpZRate = {(-1 : EReal)} := by
  set Φ := fun k n ↦ (discreteZEvol expContractionZ k n : ℝ →L[ℝ] ℝ)
  have hμ := isTwoSidedDiscreteGrowthRate_discreteExpZRate
  have hw : ∀ (γ : ℝ) (k n : ℤ) (x : ℝ), discreteZWeightedEvol Φ discreteExpZRate γ k n x =
      Real.exp (-(γ + 1) * (k - n : ℝ)) * x := fun γ k n x ↦ by
    rw [discreteZWeightedEvol_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      discreteZEvol_expContractionZ, discreteExpZRate_apply, discreteExpZRate_apply,
      ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← mul_assoc,
      ← Real.exp_add]
    congr 2; ring
  have hdiv_rpow : ∀ (p : ℝ) (k n : ℤ),
      (discreteExpZRate k / discreteExpZRate n) ^ p = Real.exp (p * (k - n : ℝ)) := fun p k n ↦ by
    rw [discreteExpZRate_apply, discreteExpZRate_apply, ← Real.exp_sub,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have hnorm_w : ∀ (γ : ℝ) (k n : ℤ), ‖discreteZWeightedEvol Φ discreteExpZRate γ k n‖ =
      (discreteExpZRate k / discreteExpZRate n) ^ (-(γ + 1)) := fun γ k n ↦ by
    rw [hdiv_rpow]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_) ?_
    · rw [hw, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    · have h1 := ContinuousLinearMap.unit_le_opNorm (discreteZWeightedEvol Φ discreteExpZRate γ k n)
        (1 : ℝ) (by norm_num)
      simpa [hw, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h1
  ext γ; constructor
  · intro hγ
    cases γ with
    | bot =>
      exfalso; apply hγ
      refine ⟨-2, 1, -1, 1, hasDiscreteZMuDichotomyWith_zero hμ le_rfl one_pos fun k n _ ↦ ?_⟩
      rw [hnorm_w]; norm_num
    | top =>
      exfalso; apply hγ
      refine ⟨0, 1, -1, 1, ?_⟩
      simpa [discreteZWeightedEvol_zero] using hasDiscreteZMuDichotomyWith_expContractionZ
    | coe r =>
      by_contra hne
      have hne' : r ≠ -1 := fun h ↦ hne (by simp [h])
      apply hγ
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · refine ⟨0, 1, -1, -(r + 1),
          hasDiscreteZMuDichotomyWith_zero hμ le_rfl (by linarith) fun k n _ ↦ ?_⟩
        rw [hnorm_w, one_mul, neg_add]
      · refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, 1, -(r + 1), 1,
          hasDiscreteZMuDichotomyWith_id hμ le_rfl (by linarith) fun k n _ ↦ ?_⟩
        rw [hnorm_w, one_mul]
  · intro hγ hr
    rw [mem_singleton_iff] at hγ
    rw [hγ] at hr
    have hr' : (-1 : ℝ) ∈ discreteZFiniteResolvent Φ discreteExpZRate := hr
    rcases hr' with ⟨P, K, α, β, hd⟩
    rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, _, hfwd, hbwd⟩
    have hnorm1 : ∀ k n : ℤ, ‖discreteZWeightedEvol Φ discreteExpZRate (-1) k n‖ = 1 :=
      fun k n ↦ by rw [hnorm_w]; simp
    have hId_or_0 : P 0 = 0 ∨ P 0 = ContinuousLinearMap.id ℝ ℝ := by
      have hid := idempotent_apply_self (hidem 0) 1
      have hmul : P 0 (P 0 1) = P 0 1 * P 0 1 := by
        conv_lhs => rw [← mul_one (P 0 1), ← smul_eq_mul, map_smul, smul_eq_mul]
      rw [hid] at hmul
      have hroot : P 0 1 = 0 ∨ P 0 1 = 1 := by
        have : P 0 1 * (P 0 1 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases hroot with h0 | h1
      · left; exact ContinuousLinearMap.ext_ring h0
      · right; exact ContinuousLinearMap.ext_ring h1
    rcases hId_or_0 with h0 | h1
    · have ht : Tendsto (fun k : ℤ ↦ K * (discreteExpZRate k / discreteExpZRate 0) ^ β)
          atBot (𝓝 0) := by
        have hlog : Tendsto (fun k : ℤ ↦ Real.log (discreteExpZRate k)) atBot atBot :=
          Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
            _ hμ.tendsto_atBot (Eventually.of_forall hμ.pos))
        have hpow : Tendsto (fun k : ℤ ↦ (discreteExpZRate k) ^ β) atBot (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hβ hlog)).congr
            fun k ↦ (Real.rpow_def_of_pos (hμ.pos k) β).symm
        simpa [hμ.apply_zero] using hpow.const_mul K
      have hge : ∀ k : ℤ, k ≤ 0 → (1 : ℝ) ≤ K * (discreteExpZRate k / discreteExpZRate 0) ^ β :=
        fun k hk ↦ by
        have hb := hbwd k 0 hk
        simp only [h0, sub_zero, ContinuousLinearMap.comp_id] at hb
        have h1' : ‖discreteZWeightedEvol Φ discreteExpZRate (-1) k 0‖ = 1 := hnorm1 k 0
        linarith
      have hlim := ge_of_tendsto ht ((eventually_le_atBot 0).mono hge)
      linarith
    · have ht : Tendsto (fun k : ℤ ↦ K * (discreteExpZRate k / discreteExpZRate 0) ^ α)
          atTop (𝓝 0) := by
        have hlog : Tendsto (fun k : ℤ ↦ Real.log (discreteExpZRate k)) atTop atTop :=
          Real.tendsto_log_atTop.comp hμ.tendsto_atTop
        have hpow : Tendsto (fun k : ℤ ↦ (discreteExpZRate k) ^ α) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hα hlog)).congr
            fun k ↦ (Real.rpow_def_of_pos (hμ.pos k) α).symm
        simpa [hμ.apply_zero] using hpow.const_mul K
      have hge : ∀ k : ℤ, 0 ≤ k → (1 : ℝ) ≤ K * (discreteExpZRate k / discreteExpZRate 0) ^ α :=
        fun k hk ↦ by
        have hf := hfwd k 0 hk
        simp only [h1, ContinuousLinearMap.comp_id] at hf
        have h1' : ‖discreteZWeightedEvol Φ discreteExpZRate (-1) k 0‖ = 1 := hnorm1 k 0
        linarith
      have hlim := ge_of_tendsto ht ((eventually_ge_atTop 0).mono hge)
      linarith

end Witnesses

end Dynamics
