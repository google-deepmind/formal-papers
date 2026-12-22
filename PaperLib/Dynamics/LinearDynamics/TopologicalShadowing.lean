module

public import PaperLib.Dynamics.LinearDynamics.Expansivity.Basic
public import PaperLib.Dynamics.Topological.TopologicalShadowing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

import PaperLib.Dynamics.LinearDynamics.Expansivity.Obstructions
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Expansivity, Hyperbolicity, and the Spectral Conjecture for Topological Shadowing

This module develops normed unit-sphere characterizations of expansive and uniformly expansive
continuous linear automorphisms (`Dynamics.IsExpansiveCLM` and
`Dynamics.IsUniformlyExpansiveCLM`), hyperbolic continuous linear automorphisms on complex normed
spaces (`Dynamics.IsHyperbolicCLM`), Gelfand spectral-radius power decay and spectral inversion
across the unit circle, and the open spectral characterization conjecture for topological
shadowing of invertible bounded linear operators on complex Banach spaces:

1. **Unit-sphere normed characterizations of `IsExpansiveCLM` and `IsUniformlyExpansiveCLM`
   (`Dynamics.isExpansiveCLM_iff_forall_norm_eq_one`,
   `Dynamics.isUniformlyExpansiveCLM_iff_exists_forall_norm_eq_one`)**:
   equivalence between seminorm-based linear expansivity / uniform expansivity and the unit-sphere
   norm conditions `∀ x, ‖x‖ = 1 → ∃ n : ℤ, 2 ≤ ‖(L ^ n) x‖` and
   `∃ m : ℕ, ∀ x, ‖x‖ = 1 → 2 ≤ ‖(L ^ m) x‖ ∨ 2 ≤ ‖(L.symm ^ m) x‖`.
2. **Hyperbolic linear automorphisms and spectral-radius decay (`Dynamics.IsHyperbolicCLM`,
   `Dynamics.exists_norm_pow_le_of_spectrum_subset_ball`,
   `Dynamics.spectrum_symm_subset_ball_of_subset_compl_closedBall`,
   `Dynamics.spectrum_symm_subset_compl_closedBall_of_subset_ball`)**:
   hyperbolicity (`Disjoint (spectrum ℂ (L : X →L[ℂ] X)) (Metric.sphere 0 1)`), exponential norm
   decay when `spectrum ℂ B ⊆ Metric.ball 0 1`, and inversion of spectral containment between
   `Metric.ball 0 1` and `(Metric.closedBall 0 1)ᶜ`.
3. **Open spectral conjecture (`Dynamics.TopologicalShadowingSpectrumConjecture`)**:
   the conjecture that `L : X ≃L[ℂ] X` on a nontrivial complex Banach space has the topological
   shadowing property if and only if its spectrum lies either inside `Metric.ball 0 1` or outside
   `Metric.closedBall 0 1`.

## Main declarations

- `Dynamics.isExpansiveCLM_iff_forall_norm_eq_one`: unit-sphere characterization of
  `Dynamics.IsExpansiveCLM` on normed spaces over `ℝ` or `ℂ`.
- `Dynamics.isUniformlyExpansiveCLM_iff_exists_forall_norm_eq_one`: unit-sphere characterization
  of `Dynamics.IsUniformlyExpansiveCLM` on normed spaces over `ℝ` or `ℂ`.
- `Dynamics.IsHyperbolicCLM`, `Dynamics.isHyperbolicCLM_iff_forall_norm_ne_one`: hyperbolic
  continuous linear automorphisms on complex normed spaces.
- `Dynamics.exists_norm_pow_le_of_spectrum_subset_ball`,
  `Dynamics.spectrum_symm_subset_ball_of_subset_compl_closedBall`,
  `Dynamics.spectrum_symm_subset_compl_closedBall_of_subset_ball`: Gelfand spectral-radius decay
  and spectral inversion across the unit circle.
- `Dynamics.TopologicalShadowingSpectrumConjecture`: open conjecture characterizing topological
  shadowing of linear automorphisms on nontrivial complex Banach spaces via their spectrum.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Dynamics

/-! ### 1. Unit-sphere normed characterizations of `IsExpansiveCLM` and `IsUniformlyExpansiveCLM` -/

section ExpansivityBridges

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma cle_one_apply (x : X) : (1 : X ≃L[𝕜] X) x = x :=
  rfl

private lemma cle_mul_apply (L₁ L₂ : X ≃L[𝕜] X) (x : X) : (L₁ * L₂) x = L₁ (L₂ x) :=
  rfl

private lemma zpow_symm_eq_neg (L : X ≃L[𝕜] X) (n : ℤ) :
    L.symm ^ n = L ^ (-n) := by
  have hinv : L.symm = L⁻¹ := rfl
  rw [hinv, inv_zpow, ← zpow_neg]

private lemma inv_norm_smul_unit {x : X} (hx : x ≠ 0) :
    ‖((‖x‖ : 𝕜))⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma exists_zpow_pow_two_mul_le {L : X ≃L[𝕜] X}
    (hL : ∀ x : X, ‖x‖ = 1 → ∃ n : ℤ, 2 ≤ ‖(L ^ n) x‖) :
    ∀ k : ℕ, ∀ x : X, ∃ n : ℤ, (2 : ℝ) ^ k * ‖x‖ ≤ ‖(L ^ n) x‖ := by
  intro k
  induction k with
  | zero =>
    intro x
    exact ⟨0, by rw [zpow_zero, cle_one_apply, pow_zero, one_mul]⟩
  | succ k ih =>
    intro x
    by_cases hx : x = 0
    · subst hx
      exact ⟨0, by rw [zpow_zero, cle_one_apply, norm_zero, mul_zero]⟩
    · obtain ⟨n₁, hn₁⟩ := ih x
      let y : X := (L ^ n₁) x
      have hy_ne : y ≠ 0 := fun h0 ↦ hx ((L ^ n₁).map_eq_zero_iff.mp h0)
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      obtain ⟨n₂, hn₂⟩ := hL (((‖y‖ : 𝕜))⁻¹ • y) (inv_norm_smul_unit hy_ne)
      refine ⟨n₂ + n₁, ?_⟩
      rw [zpow_add, cle_mul_apply]
      have hmul : 2 * ‖y‖ ≤ ‖(L ^ n₂) y‖ := by
        have hsmul : (L ^ n₂) (((‖y‖ : 𝕜))⁻¹ • y) = ((‖y‖ : 𝕜))⁻¹ • (L ^ n₂) y :=
          (L ^ n₂).map_smul _ _
        rw [hsmul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy_pos] at hn₂
        calc 2 * ‖y‖ ≤ (‖y‖⁻¹ * ‖(L ^ n₂) y‖) * ‖y‖ :=
              mul_le_mul_of_nonneg_right hn₂ hy_pos.le
          _ = ‖(L ^ n₂) y‖ := by
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
      calc (2 : ℝ) ^ (k + 1) * ‖x‖
          = 2 * ((2 : ℝ) ^ k * ‖x‖) := by ring
        _ ≤ 2 * ‖y‖ := mul_le_mul_of_nonneg_left hn₁ zero_le_two
        _ ≤ ‖(L ^ n₂) y‖ := hmul

/-- On a normed space over `ℝ` or `ℂ`, `Dynamics.IsExpansiveCLM L` holds if and only if every unit
vector `x` satisfies `2 ≤ ‖(L ^ n) x‖` for some integer `n : ℤ`. -/
theorem isExpansiveCLM_iff_forall_norm_eq_one (L : X ≃L[𝕜] X) :
    IsExpansiveCLM L ↔ ∀ x : X, ‖x‖ = 1 → ∃ n : ℤ, 2 ≤ ‖(L ^ n) x‖ := by
  rw [isExpansiveCLM_normed_iff]
  refine ⟨fun hCLM x hx1 ↦ ?_, fun hL x hx ⟨M, hM⟩ ↦ ?_⟩
  · have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    by_contra! hlt
    exact hCLM x hx_ne ⟨2, by rintro _ ⟨n, rfl⟩; exact (hlt n).le⟩
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖x‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hx_pos
    obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop M).exists
    obtain ⟨n, hn⟩ := exists_zpow_pow_two_mul_le hL k x
    have hle : ‖(L ^ n) x‖ ≤ M := hM ⟨n, rfl⟩
    linarith

private lemma iter_block_growth_of_sphere_split {L : X ≃L[𝕜] X} {Spos Sneg : Set X} {m : ℕ}
    (hcov : Metric.sphere (0 : X) 1 = Spos ∪ Sneg)
    (hpos : ∀ x ∈ Spos, 2 ≤ ‖(L ^ m) x‖) (hneg : ∀ x ∈ Sneg, 2 ≤ ‖(L.symm ^ m) x‖)
    {x : X} (hx : x ∈ Spos) (k : ℕ) :
    (2 : ℝ) ^ k ≤ ‖(L ^ (k * m)) x‖ := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hcov.symm ▸ Or.inl hx)
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hstep : ∀ j : ℕ, 2 * ‖(L ^ (j * m)) x‖ ≤ ‖(L ^ ((j + 1) * m)) x‖ := by
    intro j
    induction j with
    | zero =>
      rw [Nat.zero_mul, pow_zero, cle_one_apply, hx1, mul_one, Nat.zero_add, one_mul]
      exact hpos x hx
    | succ q _ =>
      let w : X := (L ^ ((q + 1) * m)) x
      have hw_ne : w ≠ 0 := (L ^ ((q + 1) * m)).map_eq_zero_iff.not.mpr hx_ne
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : X := ((‖w‖ : 𝕜))⁻¹ • w
      have hu_sph : u ∈ Metric.sphere (0 : X) 1 :=
        mem_sphere_zero_iff_norm.mpr (inv_norm_smul_unit hw_ne)
      rw [hcov] at hu_sph
      rcases hu_sph with hu_pos | hu_neg
      · have h1 := hpos u hu_pos
        have hpow : (L ^ m) u = ((‖w‖ : 𝕜))⁻¹ • (L ^ ((q + 2) * m)) x := by
          dsimp [u, w]
          rw [map_smul, ← cle_mul_apply, ← pow_add]
          congr 3
          ring
        rw [hpow, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw_pos] at h1
        calc 2 * ‖w‖ ≤ (‖w‖⁻¹ * ‖(L ^ ((q + 2) * m)) x‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right h1 hw_pos.le
          _ = ‖(L ^ ((q + 2) * m)) x‖ := by
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
      · exfalso
        have h1 := hneg u hu_neg
        have hpow : (L.symm ^ m) u = ((‖w‖ : 𝕜))⁻¹ • (L ^ (q * m)) x := by
          dsimp [u]
          rw [map_smul]
          congr 1
          dsimp [w]
          have hadd : (q + 1) * m = m + q * m := by ring
          rw [hadd, pow_add, cle_mul_apply]
          change (L.symm ^ (m : ℤ)) ((L ^ (m : ℤ)) ((L ^ (q * m)) x)) = (L ^ (q * m)) x
          rw [zpow_symm_eq_neg, ← cle_mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            cle_one_apply]
        rw [hpow, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw_pos] at h1
        have hback : 2 * ‖w‖ ≤ ‖(L ^ (q * m)) x‖ :=
          calc 2 * ‖w‖ ≤ (‖w‖⁻¹ * ‖(L ^ (q * m)) x‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right h1 hw_pos.le
            _ = ‖(L ^ (q * m)) x‖ := by
                rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
        linarith
  induction k with
  | zero => rw [pow_zero, Nat.zero_mul, pow_zero, cle_one_apply, hx1]
  | succ k ih =>
    calc (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * ‖(L ^ (k * m)) x‖ := mul_le_mul_of_nonneg_left ih zero_le_two
      _ ≤ ‖(L ^ ((k + 1) * m)) x‖ := hstep k

private lemma pow_norm_le_opNorm_pow (U : X ≃L[𝕜] X) {M : ℝ}
    (hU : ‖(U : X →L[𝕜] X)‖ ≤ M) (j : ℕ) (y : X) :
    ‖(U ^ j) y‖ ≤ M ^ j * ‖y‖ := by
  rw [cle_pow_apply_eq_clm_pow_apply]
  cases j with
  | zero => simp
  | succ k =>
    calc ‖((U : X →L[𝕜] X) ^ (k + 1)) y‖
        ≤ ‖(U : X →L[𝕜] X) ^ (k + 1)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(U : X →L[𝕜] X)‖ ^ (k + 1) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (norm_pow_le' (U : X →L[𝕜] X) k.succ_pos) (norm_nonneg y)
      _ ≤ M ^ (k + 1) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hU (k + 1)) (norm_nonneg y)

private lemma eventually_ge_of_block_split (U : X ≃L[𝕜] X) {S₁ S₂ : Set X} {m : ℕ} (hm1 : 1 ≤ m)
    (hcov : Metric.sphere (0 : X) 1 = S₁ ∪ S₂)
    (hpos : ∀ x ∈ S₁, 2 ≤ ‖(U ^ m) x‖) (hneg : ∀ x ∈ S₂, 2 ≤ ‖(U.symm ^ m) x‖)
    {M : ℝ} (hM1 : 1 ≤ M) (hU : ‖(U : X →L[𝕜] X)‖ ≤ M) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ S₁, B ≤ ‖(U ^ n) x‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let r : ℝ := (2 : ℝ) ^ (1 / (m : ℝ))
  have hr_gt1 : 1 < r := Real.one_lt_rpow one_lt_two (by positivity)
  have hr_pow : r ^ m = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, one_div_mul_cancel hm_pos.ne',
      Real.rpow_one]
  let c : ℝ := 1 / (2 * M ^ m)
  have hc_pos : 0 < c := by positivity
  have htend : Tendsto (fun n : ℕ ↦ c * r ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).const_mul_atTop hc_pos
  filter_upwards [htend.eventually_ge_atTop B] with n hn x hx
  refine hn.trans ?_
  let q : ℕ := n / m
  let rem : ℕ := n % m
  have hdiv : q * m + rem = n := by dsimp [q, rem]; rw [mul_comm, Nat.div_add_mod]
  have hrem_lt : rem < m := Nat.mod_lt n (by omega)
  have hblock : (2 : ℝ) ^ (q + 1) ≤ ‖(U ^ ((q + 1) * m)) x‖ :=
    iter_block_growth_of_sphere_split hcov hpos hneg hx (q + 1)
  have hmul_add : (q + 1) * m = q * m + m := Nat.succ_mul q m
  have hsplit : (q + 1) * m = (m - rem) + n := by omega
  have hub : ‖(U ^ ((q + 1) * m)) x‖ ≤ M ^ m * ‖(U ^ n) x‖ := by
    rw [hsplit, pow_add, cle_mul_apply]
    exact (pow_norm_le_opNorm_pow U hU (m - rem) ((U ^ n) x)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by omega)) (norm_nonneg _))
  have hr_mono : r ^ n ≤ (2 : ℝ) ^ (q + 1) := by
    have hn_le : n ≤ (q + 1) * m := by omega
    calc r ^ n ≤ r ^ ((q + 1) * m) := pow_le_pow_right₀ hr_gt1.le hn_le
      _ = (r ^ m) ^ (q + 1) := by rw [mul_comm, pow_mul]
      _ = (2 : ℝ) ^ (q + 1) := by rw [hr_pow]
  have h2q : r ^ n ≤ 2 * (M ^ m * ‖(U ^ n) x‖) := by
    have h1 : (2 : ℝ) ^ (q + 1) ≤ M ^ m * ‖(U ^ n) x‖ := hblock.trans hub
    have hnn : 0 ≤ M ^ m * ‖(U ^ n) x‖ := by positivity
    linarith
  calc c * r ^ n ≤ c * (2 * (M ^ m * ‖(U ^ n) x‖)) :=
        mul_le_mul_of_nonneg_left h2q hc_pos.le
    _ = ‖(U ^ n) x‖ := by
        have hMm_ne : M ^ m ≠ 0 := pow_ne_zero m hM_pos.ne'
        dsimp [c]
        field_simp [hMm_ne]

/-- On a normed space over `ℝ` or `ℂ`, `Dynamics.IsUniformlyExpansiveCLM L` holds if and only if
there exists `m : ℕ` such that every unit vector `x` satisfies
`2 ≤ ‖(L ^ m) x‖ ∨ 2 ≤ ‖(L.symm ^ m) x‖`. -/
theorem isUniformlyExpansiveCLM_iff_exists_forall_norm_eq_one (L : X ≃L[𝕜] X) :
    IsUniformlyExpansiveCLM L ↔
      ∃ m : ℕ, ∀ x : X, ‖x‖ = 1 → 2 ≤ ‖(L ^ m) x‖ ∨ 2 ≤ ‖(L.symm ^ m) x‖ := by
  refine ⟨fun hCLM ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨Spos, Sneg, c, r, hc, hr, hcov, hpos, hneg⟩ := hCLM.exists_norm_sphere_exp_growth
    have htend : Tendsto (fun m : ℕ ↦ c * r ^ m) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hc
    obtain ⟨m, hm⟩ := (htend.eventually_ge_atTop 2).exists
    refine ⟨m, fun x hx ↦ ?_⟩
    have hmem : x ∈ Spos ∪ Sneg := hcov ▸ mem_sphere_zero_iff_norm.mpr hx
    exact hmem.elim (fun h ↦ Or.inl (hm.trans (hpos x h m)))
      (fun h ↦ Or.inr (hm.trans (hneg x h m)))
  · rw [isUniformlyExpansiveCLM_normed_iff]
    by_cases hne : ∃ x : X, ‖x‖ = 1
    · obtain ⟨x₀, hx₀⟩ := hne
      have hm1 : 1 ≤ m := by
        by_contra! hm0
        obtain rfl : m = 0 := by omega
        rcases hm x₀ hx₀ with h | h <;> rw [pow_zero, cle_one_apply, hx₀] at h <;> norm_num at h
      let Spos : Set X := {x : X | ‖x‖ = 1 ∧ 2 ≤ ‖(L ^ m) x‖}
      let Sneg : Set X := {x : X | ‖x‖ = 1 ∧ 2 ≤ ‖(L.symm ^ m) x‖}
      have hcov : Metric.sphere (0 : X) 1 = Spos ∪ Sneg := by
        ext x
        simp only [mem_sphere_zero_iff_norm, Set.mem_union, Set.mem_ofPred_eq, Spos, Sneg]
        constructor
        · intro hx
          rcases hm x hx with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · exact fun h ↦ h.elim And.left And.left
      have hcov' : Metric.sphere (0 : X) 1 = Sneg ∪ Spos := by rw [hcov, Set.union_comm]
      let M : ℝ := Max.max (Max.max ‖(L : X →L[𝕜] X)‖ ‖(L.symm : X →L[𝕜] X)‖) 1
      have hM1 : 1 ≤ M := le_max_right _ _
      have hL_le : ‖(L : X →L[𝕜] X)‖ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hLsymm_le : ‖(L.symm : X →L[𝕜] X)‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      exact ⟨Spos, Sneg, hcov,
        eventually_ge_of_block_split L hm1 hcov (fun _ h ↦ h.2) (fun _ h ↦ h.2) hM1 hL_le,
        eventually_ge_of_block_split L.symm hm1 hcov'
          (fun _ h ↦ h.2) (fun _ h ↦ h.2) hM1 hLsymm_le⟩
    · have hsph : Metric.sphere (0 : X) 1 = ∅ := by
        ext x
        simp only [mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false]
        exact fun hx ↦ hne ⟨x, hx⟩
      exact ⟨∅, ∅, by simp [hsph],
        fun _ ↦ Eventually.of_forall fun _ _ h ↦ False.elim h,
        fun _ ↦ Eventually.of_forall fun _ _ h ↦ False.elim h⟩

end ExpansivityBridges

/-! ### 2. Hyperbolic continuous linear automorphisms and spectral-radius decay -/

section HyperbolicAndSpectrum

/-- A continuous linear automorphism `L : X ≃L[ℂ] X` on a complex normed space is hyperbolic if
its complex spectrum is disjoint from the unit circle `Metric.sphere 0 1`. -/
def IsHyperbolicCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (L : X ≃L[ℂ] X) :
    Prop :=
  Disjoint (spectrum ℂ (L : X →L[ℂ] X)) (Metric.sphere (0 : ℂ) 1)

/-- Definitional unfolding of `Dynamics.IsHyperbolicCLM`. -/
theorem isHyperbolicCLM_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (L : X ≃L[ℂ] X) :
    IsHyperbolicCLM L = Disjoint (spectrum ℂ (L : X →L[ℂ] X)) (Metric.sphere (0 : ℂ) 1) := by
  rfl

/-- Characterization of `Dynamics.IsHyperbolicCLM`. -/
@[simp, grind =]
theorem isHyperbolicCLM_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {L : X ≃L[ℂ] X} :
    IsHyperbolicCLM L ↔ Disjoint (spectrum ℂ (L : X →L[ℂ] X)) (Metric.sphere (0 : ℂ) 1) := by
  rfl

/-- Characterization of hyperbolicity by non-unit spectral values. -/
theorem isHyperbolicCLM_iff_forall_norm_ne_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {L : X ≃L[ℂ] X} :
    IsHyperbolicCLM L ↔ ∀ z ∈ spectrum ℂ (L : X →L[ℂ] X), ‖z‖ ≠ 1 := by
  rw [isHyperbolicCLM_iff, Set.disjoint_left]
  refine forall₂_congr fun z _ ↦ ?_
  rw [mem_sphere_zero_iff_norm]

/-- If a bounded operator `B : X →L[ℂ] X` on a complex Banach space has spectrum contained in the
open unit disk `Metric.ball 0 1`, then there exist constants `C ≥ 1` and `0 < lam < 1` such that
`‖B ^ n‖ ≤ C * lam ^ n` for all `n : ℕ`. -/
theorem exists_norm_pow_le_of_spectrum_subset_ball {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (B : X →L[ℂ] X) (hspec : spectrum ℂ B ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ (C lam : ℝ), 1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧ ∀ n : ℕ, ‖B ^ n‖ ≤ C * lam ^ n := by
  by_cases hnt : Nontrivial (X →L[ℂ] X)
  · have hne : (spectrum ℂ B).Nonempty := spectrum.nonempty B
    have hsr_lt : spectralRadius ℂ B < 1 := by
      refine spectralRadius_lt_of_forall_lt_of_nonempty hne (r := 1) fun z hz ↦ ?_
      have hball : z ∈ Metric.ball (0 : ℂ) 1 := hspec hz
      rw [mem_ball_zero_iff] at hball
      simpa [← ofReal_norm] using ENNReal.ofReal_lt_one.mpr hball
    let r0 : ℝ := (spectralRadius ℂ B).toReal
    have hr0_lt : r0 < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hsr_lt)
    let lam : ℝ := (r0 + 1) / 2
    have hlam_pos : 0 < lam := by
      dsimp [lam]
      linarith [ENNReal.toReal_nonneg (a := spectralRadius ℂ B)]
    have hlam_lt : lam < 1 := by dsimp [lam]; linarith
    have hsr_lt_lam : spectralRadius ℂ B < ENNReal.ofReal lam := by
      have hr0_lt_lam : r0 < lam := by dsimp [lam]; linarith
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt hsr_lt)]
      exact (ENNReal.ofReal_lt_ofReal_iff hlam_pos).mpr hr0_lt_lam
    have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B
    have hev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (‖B ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal lam :=
      htend.eventually (gt_mem_nhds hsr_lt_lam)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let N : ℕ := max N₀ 1
    have hpow_tail : ∀ n : ℕ, N ≤ n → ‖B ^ n‖ ≤ lam ^ n := by
      intro n hn
      have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
      have hlt := hN₀ n ((le_max_left N₀ 1).trans hn)
      have hle_real : ‖B ^ n‖ ^ (1 / (n : ℝ)) ≤ lam :=
        ((ENNReal.ofReal_lt_ofReal_iff hlam_pos).mp hlt).le
      have hpow_n := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle_real hn_pos.le
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow_n
      exact hpow_n
    let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖B ^ k‖ / lam ^ k
    have hC1 : 1 ≤ C := by
      dsimp [C]
      linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range N) ↦
        div_nonneg (norm_nonneg (B ^ k)) (pow_nonneg hlam_pos.le k))]
    refine ⟨C, lam, hC1, hlam_pos, hlam_lt, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · calc ‖B ^ n‖ ≤ 1 * lam ^ n := by rw [one_mul]; exact hpow_tail n hn
        _ ≤ C * lam ^ n := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hlam_pos.le n)
    · push Not at hn
      have hlamn_pos : 0 < lam ^ n := pow_pos hlam_pos n
      have hterm_le : ‖B ^ n‖ / lam ^ n ≤ C := by
        dsimp [C]
        have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
        have hsingle : ‖B ^ n‖ / lam ^ n ≤ ∑ k ∈ Finset.range N, ‖B ^ k‖ / lam ^ k :=
          Finset.single_le_sum (fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hlam_pos.le k))
            hmem
        linarith
      calc ‖B ^ n‖ = (‖B ^ n‖ / lam ^ n) * lam ^ n := (div_mul_cancel₀ _ hlamn_pos.ne').symm
        _ ≤ C * lam ^ n := mul_le_mul_of_nonneg_right hterm_le hlamn_pos.le
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, 1 / 2, le_rfl, by norm_num, by norm_num, fun n ↦ ?_⟩
    rw [Subsingleton.elim (B ^ n) 0, norm_zero]
    positivity

private lemma mem_spectrum_symm_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X ≃L[ℂ] X) {w : ℂ} (hw : w ≠ 0) :
    w ∈ spectrum ℂ (L.symm : X →L[ℂ] X) ↔ w⁻¹ ∈ spectrum ℂ (L : X →L[ℂ] X) := by
  let v : (X →L[ℂ] X)ˣ :=
    ⟨- (w • (L.symm : X →L[ℂ] X)), - (w⁻¹ • (L : X →L[ℂ] X)),
      by
        ext x
        change - (w • L.symm (- (w⁻¹ • L x))) = x
        rw [map_neg, map_smul, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hw, one_smul,
          L.symm_apply_apply],
      by
        ext x
        change - (w⁻¹ • L (- (w • L.symm x))) = x
        rw [map_neg, map_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hw, one_smul,
          L.apply_symm_apply]⟩
  have hid : algebraMap ℂ (X →L[ℂ] X) w - (L.symm : X →L[ℂ] X) =
      (v : X →L[ℂ] X) * (algebraMap ℂ (X →L[ℂ] X) w⁻¹ - (L : X →L[ℂ] X)) := by
    ext x
    change w • x - L.symm x = - (w • L.symm (w⁻¹ • x - L x))
    rw [map_sub, map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hw, one_smul, L.symm_apply_apply]
    abel
  have hisUnit :
      IsUnit ((v : X →L[ℂ] X) * (algebraMap ℂ (X →L[ℂ] X) w⁻¹ - (L : X →L[ℂ] X))) ↔
        IsUnit (algebraMap ℂ (X →L[ℂ] X) w⁻¹ - (L : X →L[ℂ] X)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ v.isUnit.mul h⟩
    have h1 := (v⁻¹ : (X →L[ℂ] X)ˣ).isUnit.mul h
    rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h1
  rw [spectrum.mem_iff, spectrum.mem_iff, hid, hisUnit]

private lemma zero_not_mem_spectrum_cle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X ≃L[ℂ] X) : (0 : ℂ) ∉ spectrum ℂ (L : X →L[ℂ] X) := by
  rw [spectrum.mem_iff, not_not]
  refine ⟨⟨- (L : X →L[ℂ] X), - (L.symm : X →L[ℂ] X), ?_, ?_⟩, ?_⟩
  · ext x; simp
  · ext x; simp
  · ext x; simp

/-- If `spectrum ℂ (L : X →L[ℂ] X)` lies outside the closed unit disk `(Metric.closedBall 0 1)ᶜ`,
then `spectrum ℂ (L.symm : X →L[ℂ] X)` lies inside the open unit disk `Metric.ball 0 1`. -/
theorem spectrum_symm_subset_ball_of_subset_compl_closedBall {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (L : X ≃L[ℂ] X)
    (hspec : spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ) :
    spectrum ℂ (L.symm : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 := by
  intro w hw
  have hw0 : w ≠ 0 := fun h0 ↦ zero_not_mem_spectrum_cle L.symm (h0 ▸ hw)
  have hwinv : w⁻¹ ∈ spectrum ℂ (L : X →L[ℂ] X) := (mem_spectrum_symm_iff L hw0).mp hw
  have hcompl := hspec hwinv
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv] at hcompl
  rw [mem_ball_zero_iff]
  simpa using inv_lt_one_of_one_lt₀ hcompl

/-- If `spectrum ℂ (L : X →L[ℂ] X)` lies inside the open unit disk `Metric.ball 0 1`, then
`spectrum ℂ (L.symm : X →L[ℂ] X)` lies outside the closed unit disk `(Metric.closedBall 0 1)ᶜ`. -/
theorem spectrum_symm_subset_compl_closedBall_of_subset_ball {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (L : X ≃L[ℂ] X)
    (hspec : spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1) :
    spectrum ℂ (L.symm : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  intro w hw
  have hw0 : w ≠ 0 := fun h0 ↦ zero_not_mem_spectrum_cle L.symm (h0 ▸ hw)
  have hwinv : w⁻¹ ∈ spectrum ℂ (L : X →L[ℂ] X) := (mem_spectrum_symm_iff L hw0).mp hw
  have hball := hspec hwinv
  rw [mem_ball_zero_iff, norm_inv] at hball
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
  have hlt : 1 < (‖w‖⁻¹)⁻¹ :=
    (one_lt_inv₀ (inv_pos.mpr (norm_pos_iff.mpr hw0))).mpr hball
  simpa using hlt

end HyperbolicAndSpectrum

/-! ### 3. Open spectral conjecture for topological shadowing of linear operators -/

section OpenConjecture

universe u

/-- **Linear Operator Topological Shadowing Conjecture** (Y. Yang and C. A. Morales,
*"Topological shadowing for linear operators"*, 2026): a continuous linear automorphism
`L : X ≃L[ℂ] X` on a nontrivial complex Banach space has the topological shadowing property if and
only if its complex spectrum lies either inside the open unit disk `Metric.ball 0 1` or outside
the closed unit disk `(Metric.closedBall 0 1)ᶜ`. -/
def TopologicalShadowingSpectrumConjecture : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    (L : X ≃L[ℂ] X),
    HasTopologicalShadowing L.toEquiv ↔
      spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 ∨
        spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ

/-- Definitional unfolding of `Dynamics.TopologicalShadowingSpectrumConjecture`. -/
theorem topologicalShadowingSpectrumConjecture_def :
    TopologicalShadowingSpectrumConjecture.{u} =
      (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
        (L : X ≃L[ℂ] X),
        HasTopologicalShadowing L.toEquiv ↔
          spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 ∨
            spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
  rfl

/-- Characterization of `Dynamics.TopologicalShadowingSpectrumConjecture`. -/
@[simp, grind =]
theorem topologicalShadowingSpectrumConjecture_iff :
    TopologicalShadowingSpectrumConjecture.{u} ↔
      (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
        (L : X ≃L[ℂ] X),
        HasTopologicalShadowing L.toEquiv ↔
          spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 ∨
            spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
  rfl

/-- Under `Dynamics.TopologicalShadowingSpectrumConjecture`, a continuous linear automorphism on a
nontrivial complex Banach space has the topological shadowing property if and only if its spectrum
lies inside `Metric.ball 0 1` or `(Metric.closedBall 0 1)ᶜ`. -/
theorem TopologicalShadowingSpectrumConjecture.hasTopologicalShadowing_iff
    (hconj : TopologicalShadowingSpectrumConjecture.{u})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    (L : X ≃L[ℂ] X) :
    HasTopologicalShadowing L.toEquiv ↔
      spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 ∨
        spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  exact hconj X L

end OpenConjecture

end Dynamics
