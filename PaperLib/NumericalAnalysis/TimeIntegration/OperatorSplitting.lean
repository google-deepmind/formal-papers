module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Group.Basic
public import TauCeti.Analysis.Semigroups.Identity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Lax–Richtmyer Equivalence, Harten TVD Schemes, and Operator Splitting

Formalizes Lax–Richtmyer equivalence for linear discrete evolutions on `C₀`-semigroups, Harten's
incremental TVD and Rusanov / Lax–Friedrichs CFL theory on `ℤ → ℝ` and `ℓ¹(ℤ)`, and Lie–Trotter /
Strang–Marchuk operator splitting (quasi-contractivity, `C₀`-group time-reversibility, and
Jahnke–Lubich commutator error identities and global `O(h)` / `O(h²)` convergence bounds).

## Main declarations

- `TauCeti.Semigroups.IsLaxRichtmyerStable`, `TauCeti.Semigroups.isLaxRichtmyerStable_id`,
  `TauCeti.Semigroups.not_isLaxRichtmyerStable_two_smul_id`,
  `StronglyContinuousSemigroup.IsConsistentOn`,
  `StronglyContinuousSemigroup.IsLaxRichtmyerConvergent`,
  `StronglyContinuousSemigroup.isConsistentOn_realOperator`,
  `StronglyContinuousSemigroup.isLaxRichtmyerConvergent_realOperator`,
  `StronglyContinuousSemigroup.isLaxRichtmyerStable_realOperator`,
  `StronglyContinuousSemigroup.not_isConsistentOn_id_two_smul_id`,
  `StronglyContinuousSemigroup.not_isLaxRichtmyerConvergent_id_two_smul_id`,
  `StronglyContinuousSemigroup.isLaxRichtmyerConvergent_iff_isLaxRichtmyerStable`.
- `HasBoundedDiscreteTV`, `discreteTotalVariation`, `hasBoundedDiscreteTV_unitStep`,
  `discreteTotalVariation_unitStep`, `hasBoundedDiscreteTV_indicator_zero`,
  `discreteTotalVariation_indicator_zero`, `not_hasBoundedDiscreteTV_intCast`,
  `conservativeFVStep`, `rusanovFlux`, `lp.hasBoundedDiscreteTV`,
  `lp.discreteTotalVariation_le_two_mul_norm`,
  `discreteTotalVariation_le_of_hartenIncremental`, `mem_Icc_of_hartenIncremental`,
  `discreteTotalVariation_conservativeFVStep_rusanovFlux_le`,
  `conservativeFVStep_rusanovFlux_bounds`.
- `StronglyContinuousSemigroup.lieTrotterStep`, `StronglyContinuousSemigroup.strangStep`,
  `StronglyContinuousGroup.strangStep`, `TauCeti.Semigroups.clmCommutator`,
  `StronglyContinuousSemigroup.ofBounded_commutator_exchange`,
  `StronglyContinuousSemigroup.lieTrotterStep_ofBounded_sub_eq`,
  `StronglyContinuousSemigroup.strangStep_ofBounded_sub_eq`,
  `StronglyContinuousSemigroup.norm_lieTrotterStep_ofBounded_pow_sub_le`,
  `StronglyContinuousSemigroup.norm_strangStep_ofBounded_pow_sub_le`.
-/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology
open NormedSpace

/-! ## 1. Linear Discrete Evolutions and the Lax–Richtmyer Equivalence Theorem -/
namespace TauCeti.Semigroups
section LaxRichtmyerNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma clm_id_pow (n : ℕ) :
    (ContinuousLinearMap.id ℝ X) ^ n = ContinuousLinearMap.id ℝ X := by induction n with
  | zero => rw [pow_zero, ContinuousLinearMap.one_def]
  | succ k ih => rw [pow_succ', ih, ContinuousLinearMap.mul_def, ContinuousLinearMap.id_comp]

/-- Lax–Richtmyer stability of `E_h` on `[0, T]` for step sizes `h ∈ (0, h₀]`. -/
def IsLaxRichtmyerStable (E_h : ℝ → X →L[ℝ] X) (h₀ T : ℝ) : Prop :=
  ∃ K ≥ 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n : ℝ) * h ≤ T → ‖(E_h h) ^ n‖ ≤ K

/-- Definitional equality unfolding `IsLaxRichtmyerStable`. -/
lemma isLaxRichtmyerStable_def (E_h : ℝ → X →L[ℝ] X) (h₀ T : ℝ) : IsLaxRichtmyerStable E_h h₀ T =
    (∃ K ≥ 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n : ℝ) * h ≤ T → ‖(E_h h) ^ n‖ ≤ K) := rfl

/-- Characterization of `IsLaxRichtmyerStable` via uniform power bounds on `(0, h₀]` up to `T`. -/
@[simp, grind =] lemma isLaxRichtmyerStable_iff {E_h : ℝ → X →L[ℝ] X} {h₀ T : ℝ} :
    IsLaxRichtmyerStable E_h h₀ T ↔
      ∃ K ≥ 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ n : ℕ, (n : ℝ) * h ≤ T → ‖(E_h h) ^ n‖ ≤ K := Iff.rfl

/-- Positive witness: the constant identity evolution `E_h h = id` is Lax–Richtmyer stable. -/
theorem isLaxRichtmyerStable_id (h₀ T : ℝ) :
    IsLaxRichtmyerStable (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ X) h₀ T :=
  ⟨1, zero_le_one, fun _ _ n _ ↦ by rw [clm_id_pow]; exact ContinuousLinearMap.norm_id_le⟩

/-- Negative separation witness: on nontrivial `X`, `E_h h = 2 • id` is Lax–Richtmyer unstable. -/
theorem not_isLaxRichtmyerStable_two_smul_id [Nontrivial X] {h₀ T : ℝ} (hh₀ : 0 < h₀) (hT : 0 < T) :
    ¬ IsLaxRichtmyerStable (fun _ : ℝ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ X) h₀ T := by
  rintro ⟨K, _, hK⟩; obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set n : ℕ := ⌊K⌋₊ + 1; have hn_pos : (0 : ℝ) < n := by positivity
  have hK_lt_pow : K < (2 : ℝ) ^ n :=
    (show K < (n : ℝ) by dsimp only [n]; push_cast; exact Nat.lt_floor_add_one K).trans_le
      (by exact_mod_cast (Nat.lt_pow_self (a := 2) (n := n) (by decide)).le)
  set h : ℝ := min h₀ (T / n)
  have hh_mem : h ∈ Set.Ioc 0 h₀ := ⟨lt_min hh₀ (div_pos hT hn_pos), min_le_left _ _⟩
  have hnh_le : (n : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hn_pos.le).trans_eq (mul_div_cancel₀ T hn_pos.ne')
  have hnorm_eq : ‖(((2 : ℝ) • ContinuousLinearMap.id ℝ X) ^ n) x‖ = (2 : ℝ) ^ n * ‖x‖ := by
    rw [smul_pow, clm_id_pow, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have hbound : (2 : ℝ) ^ n * ‖x‖ ≤ K * ‖x‖ := hnorm_eq ▸
    ((((2 : ℝ) • ContinuousLinearMap.id ℝ X) ^ n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hK h hh_mem n hnh_le) hx_pos.le)
  exact not_lt_of_ge (le_of_mul_le_mul_right hbound hx_pos) hK_lt_pow
namespace StronglyContinuousSemigroup
private lemma id_realOperator_apply (t : ℝ) (x : X) :
    (StronglyContinuousSemigroup.id X).realOperator t x = x := by
  rcases le_or_gt t 0 with ht | ht
  · exact (StronglyContinuousSemigroup.id X).realOperator_of_nonpos_apply ht x
  · rw [← Real.coe_toNNReal t ht.le, realOperator_coe, id_apply_apply]

private lemma realOperator_natCast_mul (E : StronglyContinuousSemigroup X) {h : ℝ} (hh : 0 ≤ h)
    (n : ℕ) : E.realOperator ((n : ℝ) * h) = (E.realOperator h) ^ n := by
  have hh_coe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh
  have hnh_coe : (((n : ℝ≥0) * h.toNNReal : ℝ≥0) : ℝ) = (n : ℝ) * h := by
    rw [NNReal.coe_mul, NNReal.coe_natCast, hh_coe]
  rw [← hnh_coe, E.realOperator_coe, E.map_natCast_mul, ← E.realOperator_coe, hh_coe]

private lemma pow_apply_sub_realOperator_eq_sum (E : StronglyContinuousSemigroup X) (Φ : X →L[ℝ] X)
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (u : X) :
    (Φ ^ n) u - E.realOperator ((n : ℝ) * h) u = ∑ m ∈ Finset.range n,
      (Φ ^ (n - 1 - m)) ((Φ - E.realOperator h) (E.realOperator ((m : ℝ) * h) u)) := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [Finset.sum_range_succ]; have hsum : ∑ m ∈ Finset.range n,
          (Φ ^ (n + 1 - 1 - m)) ((Φ - E.realOperator h) (E.realOperator ((m : ℝ) * h) u)) =
        Φ ((Φ ^ n) u - E.realOperator ((n : ℝ) * h) u) := by
      rw [ih, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hm
      rw [show n + 1 - 1 - m = (n - 1 - m) + 1 by omega, pow_succ', mul_apply_eq_comp]
    have hstep : E.realOperator (((n + 1 : ℕ) : ℝ) * h) u =
        E.realOperator h (E.realOperator ((n : ℝ) * h) u) := by
      rw [← E.realOperator_add_apply h ((n : ℝ) * h) hh (mul_nonneg (Nat.cast_nonneg n) hh) u]
      congr 2; push_cast; ring
    rw [hsum, show n + 1 - 1 - n = 0 by omega, pow_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, sub_apply, hstep, map_sub, pow_succ', mul_apply_eq_comp]; abel

/-- Trajectory consistency of `E_h` with `E` on `[0, T]` along `D ⊆ X`. -/
def IsConsistentOn (E : StronglyContinuousSemigroup X) (E_h : ℝ → X →L[ℝ] X) (D : Set X)
    (h₀ T : ℝ) : Prop :=
  ∀ v ∈ D, ∀ ε > 0, ∃ δ ∈ Set.Ioc 0 h₀, ∀ h ∈ Set.Ioc 0 δ, ∀ t ∈ Set.Icc 0 T,
    ‖(E_h h - E.realOperator h) (E.realOperator t v)‖ ≤ ε * h

/-- Definitional equality unfolding `IsConsistentOn`. -/
lemma isConsistentOn_def (E : StronglyContinuousSemigroup X) (E_h : ℝ → X →L[ℝ] X) (D : Set X)
    (h₀ T : ℝ) : E.IsConsistentOn E_h D h₀ T = (∀ v ∈ D, ∀ ε > 0, ∃ δ ∈ Set.Ioc 0 h₀,
      ∀ h ∈ Set.Ioc 0 δ, ∀ t ∈ Set.Icc 0 T,
        ‖(E_h h - E.realOperator h) (E.realOperator t v)‖ ≤ ε * h) := rfl

/-- Characterization of `IsConsistentOn` via local $o(h)$ trajectory defects along `D`. -/
@[simp, grind =] lemma isConsistentOn_iff {E : StronglyContinuousSemigroup X}
    {E_h : ℝ → X →L[ℝ] X} {D : Set X} {h₀ T : ℝ} : E.IsConsistentOn E_h D h₀ T ↔
      ∀ v ∈ D, ∀ ε > 0, ∃ δ ∈ Set.Ioc 0 h₀, ∀ h ∈ Set.Ioc 0 δ, ∀ t ∈ Set.Icc 0 T,
        ‖(E_h h - E.realOperator h) (E.realOperator t v)‖ ≤ ε * h := Iff.rfl

/-- Uniform-in-time Lax–Richtmyer convergence of `E_h` to `E` on `[0, T]`. -/
def IsLaxRichtmyerConvergent (E : StronglyContinuousSemigroup X) (E_h : ℝ → X →L[ℝ] X)
    (h₀ T : ℝ) : Prop :=
  ∀ u : X, ∀ ε > 0, ∃ δ ∈ Set.Ioc 0 h₀, ∀ h ∈ Set.Ioc 0 δ, ∀ n : ℕ, (n : ℝ) * h ≤ T →
    ‖((E_h h) ^ n) u - E.realOperator ((n : ℝ) * h) u‖ ≤ ε

/-- Definitional equality unfolding `IsLaxRichtmyerConvergent`. -/
lemma isLaxRichtmyerConvergent_def (E : StronglyContinuousSemigroup X) (E_h : ℝ → X →L[ℝ] X)
    (h₀ T : ℝ) : E.IsLaxRichtmyerConvergent E_h h₀ T = (∀ u : X, ∀ ε > 0, ∃ δ ∈ Set.Ioc 0 h₀,
      ∀ h ∈ Set.Ioc 0 δ, ∀ n : ℕ, (n : ℝ) * h ≤ T →
        ‖((E_h h) ^ n) u - E.realOperator ((n : ℝ) * h) u‖ ≤ ε) := rfl

/-- Characterization of `IsLaxRichtmyerConvergent` via uniform-in-time convergence on `[0, T]`. -/
@[simp, grind =] lemma isLaxRichtmyerConvergent_iff {E : StronglyContinuousSemigroup X}
    {E_h : ℝ → X →L[ℝ] X} {h₀ T : ℝ} : E.IsLaxRichtmyerConvergent E_h h₀ T ↔
      ∀ u : X, ∀ ε > 0, ∃ δ ∈ Set.Ioc 0 h₀, ∀ h ∈ Set.Ioc 0 δ, ∀ n : ℕ, (n : ℝ) * h ≤ T →
        ‖((E_h h) ^ n) u - E.realOperator ((n : ℝ) * h) u‖ ≤ ε := Iff.rfl

/-- Positive witness: `E.realOperator` is consistent with `E` along every `D ⊆ X` when `0 < h₀`. -/
theorem isConsistentOn_realOperator (E : StronglyContinuousSemigroup X) (D : Set X) {h₀ : ℝ}
    (hh₀ : 0 < h₀) (T : ℝ) : E.IsConsistentOn E.realOperator D h₀ T :=
  fun _ _ _ hε ↦ ⟨h₀, ⟨hh₀, le_rfl⟩, fun h hh _ _ ↦ by
    rw [sub_self, zero_apply, norm_zero]; exact mul_nonneg hε.le hh.1.le⟩

/-- Positive witness: `E.realOperator` is Lax–Richtmyer convergent to `E` when `0 < h₀`. -/
theorem isLaxRichtmyerConvergent_realOperator (E : StronglyContinuousSemigroup X) {h₀ : ℝ}
    (hh₀ : 0 < h₀) (T : ℝ) : E.IsLaxRichtmyerConvergent E.realOperator h₀ T :=
  fun _ _ hε ↦ ⟨h₀, ⟨hh₀, le_rfl⟩, fun h hh n _ ↦ by
    rw [← E.realOperator_natCast_mul hh.1.le n, sub_self, norm_zero]; exact hε.le⟩

/-- Negative separation witness: on nontrivial `X`, `E_h h = 2 • id` is inconsistent with `id X`. -/
theorem not_isConsistentOn_id_two_smul_id [Nontrivial X] {h₀ T : ℝ} (hh₀ : 0 < h₀) (hT : 0 ≤ T) :
    ¬ (StronglyContinuousSemigroup.id X).IsConsistentOn
        (fun _ : ℝ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ X) Set.univ h₀ T := by
  intro h_cons; obtain ⟨v, hv⟩ := exists_ne (0 : X); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, hδ⟩ :=
    h_cons v (Set.mem_univ v) (‖v‖ / (2 * h₀)) (div_pos hv_pos (mul_pos two_pos hh₀))
  have h_est := hδ δ ⟨hδ_pos, le_rfl⟩ 0 ⟨le_rfl, hT⟩
  rw [id_realOperator_apply, sub_apply, id_realOperator_apply, smul_apply,
    ContinuousLinearMap.id_apply, two_smul, add_sub_cancel_right] at h_est
  have h_coeff : 0 ≤ ‖v‖ / (2 * h₀) := div_nonneg hv_pos.le (mul_nonneg zero_le_two hh₀.le)
  have h_half : ‖v‖ / (2 * h₀) * δ ≤ ‖v‖ / 2 :=
    (mul_le_mul_of_nonneg_left hδ_le h_coeff).trans_eq (by field_simp [hh₀.ne'])
  linarith [h_est.trans h_half]

/-- Negative separation witness: on nontrivial `X`, `E_h h = 2 • id` fails to converge to `id X`. -/
theorem not_isLaxRichtmyerConvergent_id_two_smul_id [Nontrivial X] (h₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ (StronglyContinuousSemigroup.id X).IsLaxRichtmyerConvergent
        (fun _ : ℝ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ X) h₀ T := by
  intro h_conv; obtain ⟨u, hu⟩ := exists_ne (0 : X); have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨δ, ⟨hδ_pos, _⟩, hδ⟩ := h_conv u (‖u‖ / 2) (half_pos hu_pos)
  have h_est := hδ (min δ T) ⟨lt_min hδ_pos hT, min_le_left _ _⟩ 1
    (by rw [Nat.cast_one, one_mul]; exact min_le_right δ T)
  rw [pow_one, smul_apply, ContinuousLinearMap.id_apply, id_realOperator_apply,
    two_smul, add_sub_cancel_right] at h_est; linarith
end StronglyContinuousSemigroup
end LaxRichtmyerNormed
section LaxRichtmyerComplete
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
namespace StronglyContinuousSemigroup
/-- Positive witness: on a Banach space `X`, `E.realOperator` is Lax–Richtmyer stable. -/
theorem isLaxRichtmyerStable_realOperator (E : StronglyContinuousSemigroup X) (h₀ T : ℝ) :
    IsLaxRichtmyerStable E.realOperator h₀ T := by
  obtain ⟨ω, M, hb⟩ := E.existsGrowthBound; refine ⟨M * Real.exp (max ω 0 * max T 0),
    mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _), fun h hh n hnT ↦ ?_⟩
  rw [← E.realOperator_natCast_mul hh.1.le n]; exact hb.norm_le_mul_exp_max_zero_mul_of_le
    (mul_nonneg (Nat.cast_nonneg n) hh.1.le) (hnT.trans (le_max_left T 0))

private lemma isLaxRichtmyerConvergent_of_isLaxRichtmyerStable {E : StronglyContinuousSemigroup X}
    {E_h : ℝ → X →L[ℝ] X} {D : Set X} {h₀ T : ℝ} (hT : 0 < T) (hD : Dense D)
    (h_cons : E.IsConsistentOn E_h D h₀ T) (h_stab : IsLaxRichtmyerStable E_h h₀ T) :
    E.IsLaxRichtmyerConvergent E_h h₀ T := by
  obtain ⟨K₀, _, hK₀⟩ := h_stab; obtain ⟨ω, M, hb⟩ := E.existsGrowthBound
  set K : ℝ := max K₀ 1; set M_T : ℝ := M * Real.exp (max ω 0 * T)
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_right K₀ 1); have hKM_pos : 0 < K + M_T :=
    add_pos hK_pos (mul_pos (zero_lt_one.trans_le hb.one_le) (Real.exp_pos _))
  intro u ε hε; obtain ⟨v, huv, hvD⟩ := Metric.dense_iff.mp hD u (ε / (2 * (K + M_T)))
    (div_pos hε (mul_pos two_pos hKM_pos))
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at huv; set η : ℝ := ε / (2 * K * T)
  have hη_pos : 0 < η := div_pos hε (mul_pos (mul_pos two_pos hK_pos) hT)
  obtain ⟨δ, hδ_mem, hδ⟩ := h_cons v hvD η hη_pos; refine ⟨δ, hδ_mem, fun h hh n hnT ↦ ?_⟩
  have hh_Ioc : h ∈ Set.Ioc 0 h₀ := ⟨hh.1, hh.2.trans hδ_mem.2⟩
  have hE_nh : ‖E.realOperator ((n : ℝ) * h)‖ ≤ M_T :=
    hb.norm_le_mul_exp_max_zero_mul_of_le (mul_nonneg (Nat.cast_nonneg n) hh.1.le) hnT
  have hEh_n : ‖(E_h h) ^ n‖ ≤ K := (hK₀ h hh_Ioc n hnT).trans (le_max_left _ _)
  have hv_err : ‖((E_h h) ^ n) v - E.realOperator ((n : ℝ) * h) v‖ ≤ ε / 2 := by
    rw [E.pow_apply_sub_realOperator_eq_sum (E_h h) hh.1.le n v]
    have hsum_le : ∑ m ∈ Finset.range n,
          ‖((E_h h) ^ (n - 1 - m)) ((E_h h - E.realOperator h) (E.realOperator ((m : ℝ) * h) v))‖ ≤
        ∑ m ∈ Finset.range n, (fun _ : ℕ ↦ K * (η * h)) m := by
      refine Finset.sum_le_sum fun m hm ↦ ?_; rw [Finset.mem_range] at hm
      have hrem_le : ((n - 1 - m : ℕ) : ℝ) * h ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh.1.le).trans hnT
      have hmh_Icc : (m : ℝ) * h ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg m) hh.1.le,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hh.1.le).trans hnT⟩
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((hK₀ h hh_Ioc (n - 1 - m) hrem_le).trans (le_max_left _ _))
          (hδ h hh ((m : ℝ) * h) hmh_Icc) (norm_nonneg _) hK_pos.le)
    refine ((norm_sum_le _ _).trans hsum_le).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (n : ℝ) * (K * (η * h)) = K * ((n : ℝ) * h) * η by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnT hK_pos.le)
      hη_pos.le).trans_eq (by dsimp only [η]; field_simp [hK_pos.ne', hT.ne'])
  rw [show ((E_h h) ^ n) u - E.realOperator ((n : ℝ) * h) u =
      ((E_h h) ^ n) (u - v) - E.realOperator ((n : ℝ) * h) (u - v) +
        (((E_h h) ^ n) v - E.realOperator ((n : ℝ) * h) v) by simp only [map_sub]; abel]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)))
    hv_err)).trans ?_
  have h_uv : ‖(E_h h) ^ n‖ * ‖u - v‖ + ‖E.realOperator ((n : ℝ) * h)‖ * ‖u - v‖ ≤
      (K + M_T) * (ε / (2 * (K + M_T))) := by
    rw [show ‖(E_h h) ^ n‖ * ‖u - v‖ + ‖E.realOperator ((n : ℝ) * h)‖ * ‖u - v‖ =
      (‖(E_h h) ^ n‖ + ‖E.realOperator ((n : ℝ) * h)‖) * ‖u - v‖ by ring]; gcongr
  exact (add_le_add_left h_uv _).trans_eq (by field_simp [hKM_pos.ne']; ring)

private lemma IsLaxRichtmyerConvergent.isLaxRichtmyerStable {E : StronglyContinuousSemigroup X}
    {E_h : ℝ → X →L[ℝ] X} {h₀ T : ℝ}
    (h_bdd : ∀ δ ∈ Set.Ioc 0 h₀, ∃ B ≥ 0, ∀ h ∈ Set.Icc δ h₀, ‖E_h h‖ ≤ B)
    (h_conv : E.IsLaxRichtmyerConvergent E_h h₀ T) : IsLaxRichtmyerStable E_h h₀ T := by
  let Idx := { p : ℝ × ℕ // p.1 ∈ Set.Ioc 0 h₀ ∧ (p.2 : ℝ) * p.1 ≤ T }
  obtain ⟨ω, M, hb⟩ := E.existsGrowthBound; set M_T : ℝ := M * Real.exp (max ω 0 * max T 0)
  have h_ptwise : ∀ u : X, ∃ C : ℝ, ∀ i : Idx, ‖((E_h i.val.1) ^ i.val.2) u‖ ≤ C := fun u ↦ by
    obtain ⟨δ, hδ_mem, hδ⟩ := h_conv u 1 zero_lt_one; obtain ⟨B, _, hB⟩ := h_bdd δ hδ_mem
    set N : ℕ := ⌊T / δ⌋₊
    refine ⟨max (1 + M_T * ‖u‖) ((max B 1) ^ N * ‖u‖), fun ⟨⟨h, n⟩, hh_mem, hnT⟩ ↦ ?_⟩
    by_cases hhδ : h ≤ δ
    · have hE_le : ‖E.realOperator ((n : ℝ) * h) u‖ ≤ M_T * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (hb.norm_le_mul_exp_max_zero_mul_of_le (mul_nonneg (Nat.cast_nonneg n) hh_mem.1.le)
            (hnT.trans (le_max_left T 0))) (norm_nonneg u))
      have hdiff := hδ h ⟨hh_mem.1, hhδ⟩ n hnT; exact (show ‖((E_h h) ^ n) u‖ ≤ 1 + M_T * ‖u‖ by
        linarith [norm_le_insert' (((E_h h) ^ n) u) (E.realOperator ((n : ℝ) * h) u)]).trans
          (le_max_left _ _)
    · push Not at hhδ
      have hn_le_N : n ≤ N := Nat.le_floor ((le_div_iff₀ hδ_mem.1).mpr
        ((mul_le_mul_of_nonneg_left hhδ.le (Nat.cast_nonneg n)).trans hnT))
      have hEh_le : ‖E_h h‖ ≤ max B 1 := (hB h ⟨hhδ.le, hh_mem.2⟩).trans (le_max_left _ _)
      have hpow_le : ‖(E_h h) ^ n‖ ≤ (max B 1) ^ N := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · rw [pow_zero, ContinuousLinearMap.one_def]
          exact ContinuousLinearMap.norm_id_le.trans (one_le_pow₀ (le_max_right B 1))
        · exact (norm_pow_le' _ hn_pos).trans ((pow_le_pow_left₀ (norm_nonneg _) hEh_le n).trans
            (pow_le_pow_right₀ (le_max_right B 1) hn_le_N))
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg u))).trans (le_max_right _ _)
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun i : Idx ↦ (E_h i.val.1) ^ i.val.2) h_ptwise
  exact ⟨max C' 0, le_max_right _ _, fun h hh n hnT ↦
    (hC' ⟨(h, n), hh, hnT⟩).trans (le_max_left _ _)⟩

/-- **Lax–Richtmyer Equivalence Theorem** on a Banach space `X` (`0 < T`). -/
theorem isLaxRichtmyerConvergent_iff_isLaxRichtmyerStable (E : StronglyContinuousSemigroup X)
    {E_h : ℝ → X →L[ℝ] X} {D : Set X} {h₀ T : ℝ} (hT : 0 < T)
    (h_bdd : ∀ δ ∈ Set.Ioc 0 h₀, ∃ B ≥ 0, ∀ h ∈ Set.Icc δ h₀, ‖E_h h‖ ≤ B)
    (hD : Dense D) (h_cons : E.IsConsistentOn E_h D h₀ T) :
    E.IsLaxRichtmyerConvergent E_h h₀ T ↔ IsLaxRichtmyerStable E_h h₀ T :=
  ⟨fun h_conv ↦ h_conv.isLaxRichtmyerStable h_bdd,
    E.isLaxRichtmyerConvergent_of_isLaxRichtmyerStable hT hD h_cons⟩
end StronglyContinuousSemigroup
end LaxRichtmyerComplete
end TauCeti.Semigroups

/-! ## 2. Harten's Incremental TVD Theorem and Rusanov / Lax–Friedrichs CFL Bound -/
section HartenRusanovTVD
/-- Summability of forward differences `j ↦ |u (j + 1) - u j|` on `ℤ`. -/
def HasBoundedDiscreteTV (u : ℤ → ℝ) : Prop := Summable fun j : ℤ ↦ |u (j + 1) - u j|

/-- Definitional equality unfolding `HasBoundedDiscreteTV`. -/
lemma hasBoundedDiscreteTV_def (u : ℤ → ℝ) :
    HasBoundedDiscreteTV u = Summable (fun j : ℤ ↦ |u (j + 1) - u j|) := rfl

/-- Characterization of `HasBoundedDiscreteTV` as summability of forward differences on `ℤ`. -/
@[simp, grind =] lemma hasBoundedDiscreteTV_iff {u : ℤ → ℝ} :
    HasBoundedDiscreteTV u ↔ Summable fun j : ℤ ↦ |u (j + 1) - u j| := Iff.rfl

/-- Discrete total variation `∑' j : ℤ, |u (j + 1) - u j|` of `u : ℤ → ℝ`. -/
def discreteTotalVariation (u : ℤ → ℝ) : ℝ := ∑' j : ℤ, |u (j + 1) - u j|

/-- Definitional unfolding of `discreteTotalVariation`. -/
lemma discreteTotalVariation_def (u : ℤ → ℝ) :
    discreteTotalVariation u = ∑' j : ℤ, |u (j + 1) - u j| := rfl

/-- Constant sequences on `ℤ` have zero discrete total variation. -/
@[simp] theorem discreteTotalVariation_const (c : ℝ) :
    discreteTotalVariation (fun _ : ℤ ↦ c) = 0 := by simp [discreteTotalVariation]

/-- Positive witness: the discrete Heaviside step on `ℤ` satisfies `HasBoundedDiscreteTV`. -/
theorem hasBoundedDiscreteTV_unitStep :
    HasBoundedDiscreteTV (fun j : ℤ ↦ if 0 ≤ j then (1 : ℝ) else 0) :=
  summable_of_ne_finset_zero (s := {(-1 : ℤ)}) fun j hj ↦ by
    rw [Finset.mem_singleton] at hj
    by_cases h0 : 0 ≤ j
    · simp [h0, show 0 ≤ j + 1 by omega]
    · simp [h0, show ¬ 0 ≤ j + 1 by omega]

/-- Nontrivial total-variation witness: the discrete Heaviside step on `ℤ` has variation `1`. -/
theorem discreteTotalVariation_unitStep :
    discreteTotalVariation (fun j : ℤ ↦ if 0 ≤ j then (1 : ℝ) else 0) = 1 := by
  rw [discreteTotalVariation_def, tsum_eq_single (-1 : ℤ)]
  · norm_num
  · intro j hj
    by_cases h0 : 0 ≤ j
    · simp [h0, show 0 ≤ j + 1 by omega]
    · simp [h0, show ¬ 0 ≤ j + 1 by omega]

/-- Positive witness: the indicator of `0` on `ℤ` satisfies `HasBoundedDiscreteTV`. -/
theorem hasBoundedDiscreteTV_indicator_zero :
    HasBoundedDiscreteTV (fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0) :=
  summable_of_ne_finset_zero (s := {(-1 : ℤ), 0}) fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.2, show j + 1 ≠ 0 by omega]

/-- Nontrivial total-variation witness: the indicator of `0` on `ℤ` has variation `2`. -/
theorem discreteTotalVariation_indicator_zero :
    discreteTotalVariation (fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0) = 2 := by
  rw [discreteTotalVariation_def, tsum_eq_sum (s := {(-1 : ℤ), 0})]
  · simp; norm_num
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.2, show j + 1 ≠ 0 by omega]

/-- Negative separation witness: `j ↦ (j : ℝ)` does not have bounded discrete total variation. -/
theorem not_hasBoundedDiscreteTV_intCast : ¬ HasBoundedDiscreteTV (fun j : ℤ ↦ (j : ℝ)) := by
  rw [hasBoundedDiscreteTV_iff, show (fun j : ℤ ↦ |((j + 1 : ℤ) : ℝ) - (j : ℝ)|) =
    fun _ : ℤ ↦ (1 : ℝ) by ext j; push_cast; simp]
  intro h; have hnat : Summable (fun _ : ℕ ↦ (1 : ℝ)) := h.comp_injective Int.ofNat_injective
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnat.tendsto_atTop_zero)

/-- Conservative finite-volume step on `ℤ` with mesh ratio `lam` and numerical flux `fHat`. -/
def conservativeFVStep (lam : ℝ) (fHat : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j - lam * (fHat (u j) (u (j + 1)) - fHat (u (j - 1)) (u j))

/-- Definitional unfolding of `conservativeFVStep`. -/
lemma conservativeFVStep_def (lam : ℝ) (fHat : ℝ → ℝ → ℝ) (u : ℤ → ℝ) :
    conservativeFVStep lam fHat u =
      fun j : ℤ ↦ u j - lam * (fHat (u j) (u (j + 1)) - fHat (u (j - 1)) (u j)) := rfl

/-- Pointwise evaluation of `conservativeFVStep` at cell index `j : ℤ`. -/
@[simp, grind =] lemma conservativeFVStep_apply (lam : ℝ) (fHat : ℝ → ℝ → ℝ) (u : ℤ → ℝ)
    (j : ℤ) : conservativeFVStep lam fHat u j =
      u j - lam * (fHat (u j) (u (j + 1)) - fHat (u (j - 1)) (u j)) := rfl

/-- Rusanov / local Lax–Friedrichs flux `(1 / 2) * (f uL + f uR) - (α / 2) * (uR - uL)`. -/
def rusanovFlux (f : ℝ → ℝ) (α uL uR : ℝ) : ℝ := (1 / 2 : ℝ) * (f uL + f uR) - (α / 2) * (uR - uL)

/-- Definitional unfolding of `rusanovFlux`. -/
lemma rusanovFlux_def (f : ℝ → ℝ) (α uL uR : ℝ) :
    rusanovFlux f α uL uR = (1 / 2 : ℝ) * (f uL + f uR) - (α / 2) * (uR - uL) := rfl

/-- Diagonal consistency of the Rusanov flux: `rusanovFlux f α w w = f w`. -/
@[simp, grind =] theorem rusanovFlux_diag (f : ℝ → ℝ) (α w : ℝ) : rusanovFlux f α w w = f w := by
  rw [rusanovFlux_def]; ring

/-- Every sequence `u ∈ ℓ¹(ℤ)` (`lp (fun _ : ℤ ↦ ℝ) 1`) satisfies `HasBoundedDiscreteTV u`. -/
theorem lp.hasBoundedDiscreteTV (u : lp (fun _ : ℤ ↦ ℝ) 1) : HasBoundedDiscreteTV u := by
  have hu_sum : Summable (fun j : ℤ ↦ |u j|) := by
    simpa using (lp.memℓp u).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  exact (((Equiv.addRight (1 : ℤ)).summable_iff.mpr hu_sum).add hu_sum).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun j ↦ abs_sub (u (j + 1)) (u j)

/-- For every `u ∈ ℓ¹(ℤ)` (`lp (fun _ : ℤ ↦ ℝ) 1`), `discreteTotalVariation u ≤ 2 * ‖u‖`. -/
theorem lp.discreteTotalVariation_le_two_mul_norm (u : lp (fun _ : ℤ ↦ ℝ) 1) :
    discreteTotalVariation u ≤ 2 * ‖u‖ := by
  have hu_has : HasSum (fun j : ℤ ↦ |u j|) ‖u‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) u
  have hsum_add : HasSum (fun j : ℤ ↦ |u (j + 1)| + |u j|) (2 * ‖u‖) := by
    simpa [two_mul] using ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hu_has).add hu_has
  rw [discreteTotalVariation_def, ← hsum_add.tsum_eq]
  exact Summable.tsum_le_tsum (fun j ↦ abs_sub (u (j + 1)) (u j))
    (lp.hasBoundedDiscreteTV u) hsum_add.summable

private lemma summable_mul_of_unit_interval {Δ : ℤ → ℝ} (w : ℤ → ℝ) (hΔ : Summable Δ)
    (hΔ_nn : ∀ k, 0 ≤ Δ k) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) :
    Summable (fun k : ℤ ↦ w k * Δ k) :=
  hΔ.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 k) (hΔ_nn k))
    (fun k ↦ mul_le_of_le_one_left (hΔ_nn k) (hw1 k))

private lemma hartenIncremental_tvd_aux {u uPlus C D : ℤ → ℝ} (hu : HasBoundedDiscreteTV u)
    (h_inc : ∀ j : ℤ, uPlus j = u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j) (hCD : ∀ j : ℤ, C j + D j ≤ 1) :
    HasBoundedDiscreteTV uPlus ∧ discreteTotalVariation uPlus ≤ discreteTotalVariation u := by
  set Δ : ℤ → ℝ := fun k ↦ |u (k + 1) - u k|
  have h0_sum := summable_mul_of_unit_interval (fun j ↦ 1 - C j - D j) hu (fun _ ↦ abs_nonneg _)
    (fun j ↦ by linarith [hCD j]) (fun j ↦ by linarith [hC j, hD j])
  have hC_base := summable_mul_of_unit_interval C hu (fun _ ↦ abs_nonneg _) hC
    (fun k ↦ by linarith [hD k, hCD k])
  have hD_base := summable_mul_of_unit_interval D hu (fun _ ↦ abs_nonneg _) hD
    (fun k ↦ by linarith [hC k, hCD k])
  have hC_shift : Summable (fun j : ℤ ↦ C (j + 1) * Δ (j + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hC_base
  have hD_shift : Summable (fun j : ℤ ↦ D (j - 1) * Δ (j - 1)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hD_base
  have hmaj_sum := (h0_sum.add hC_shift).add hD_shift
  have h_ptwise : ∀ j : ℤ, |uPlus (j + 1) - uPlus j| ≤
      (1 - C j - D j) * Δ j + C (j + 1) * Δ (j + 1) + D (j - 1) * Δ (j - 1) := fun j ↦ by
    have h1 := h_inc (j + 1); have h2 := h_inc j; simp only [add_sub_cancel_right] at h1
    rw [show uPlus (j + 1) - uPlus j = (1 - C j - D j) * (u (j + 1) - u j) +
        C (j + 1) * (u (j + 1 + 1) - u (j + 1)) + D (j - 1) * (u (j - 1 + 1) - u (j - 1)) by
      simp only [sub_add_cancel]; linarith]
    have htri : |(1 - C j - D j) * (u (j + 1) - u j) + C (j + 1) * (u (j + 1 + 1) - u (j + 1)) +
          D (j - 1) * (u (j - 1 + 1) - u (j - 1))| ≤
        |(1 - C j - D j) * (u (j + 1) - u j)| + |C (j + 1) * (u (j + 1 + 1) - u (j + 1))| +
          |D (j - 1) * (u (j - 1 + 1) - u (j - 1))| := by
      linarith [abs_add_le ((1 - C j - D j) * (u (j + 1) - u j) +
          C (j + 1) * (u (j + 1 + 1) - u (j + 1))) (D (j - 1) * (u (j - 1 + 1) - u (j - 1))),
        abs_add_le ((1 - C j - D j) * (u (j + 1) - u j)) (C (j + 1) * (u (j + 1 + 1) - u (j + 1)))]
    exact htri.trans_eq (by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith [hCD j]),
      abs_of_nonneg (hC (j + 1)), abs_of_nonneg (hD (j - 1))])
  have huPlus_sum : HasBoundedDiscreteTV uPlus :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) h_ptwise
  have hC_tsum := (Equiv.addRight (1 : ℤ)).tsum_eq (fun k ↦ C k * Δ k)
  have hD_tsum := (Equiv.subRight (1 : ℤ)).tsum_eq (fun k ↦ D k * Δ k)
  refine ⟨huPlus_sum, (Summable.tsum_le_tsum h_ptwise huPlus_sum hmaj_sum).trans_eq ?_⟩
  rw [Summable.tsum_add (h0_sum.add hC_shift) hD_shift, Summable.tsum_add h0_sum hC_shift,
    show (∑' j : ℤ, C (j + 1) * Δ (j + 1)) = ∑' j : ℤ, C j * Δ j from hC_tsum,
    show (∑' j : ℤ, D (j - 1) * Δ (j - 1)) = ∑' j : ℤ, D j * Δ j from hD_tsum,
    ← Summable.tsum_add h0_sum hC_base, ← Summable.tsum_add (h0_sum.add hC_base) hD_base]
  exact tsum_congr fun j ↦ by ring

/-- **Harten's Incremental TVD Theorem (summability)**. -/
theorem hasBoundedDiscreteTV_of_hartenIncremental {u uPlus C D : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (h_inc : ∀ j : ℤ, uPlus j = u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j) (hCD : ∀ j : ℤ, C j + D j ≤ 1) :
    HasBoundedDiscreteTV uPlus := (hartenIncremental_tvd_aux hu h_inc hC hD hCD).1

/-- **Harten's Incremental TVD Theorem (TVD bound)**. -/
theorem discreteTotalVariation_le_of_hartenIncremental {u uPlus C D : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (h_inc : ∀ j : ℤ, uPlus j = u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j) (hCD : ∀ j : ℤ, C j + D j ≤ 1) :
    discreteTotalVariation uPlus ≤ discreteTotalVariation u :=
  (hartenIncremental_tvd_aux hu h_inc hC hD hCD).2

/-- **Harten's Pointwise Maximum Principle** under `0 ≤ C j`, `0 ≤ D j`, `C j + D (j - 1) ≤ 1`. -/
theorem mem_Icc_of_hartenIncremental {u uPlus C D : ℤ → ℝ} {m M : ℝ}
    (h_inc : ∀ j : ℤ, uPlus j = u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1)))
    (hC : ∀ j : ℤ, 0 ≤ C j) (hD : ∀ j : ℤ, 0 ≤ D j) (hCD_shift : ∀ j : ℤ, C j + D (j - 1) ≤ 1)
    (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) : m ≤ uPlus j ∧ uPlus j ≤ M := by
  rw [show uPlus j = (1 - C j - D (j - 1)) * u j + C j * u (j + 1) + D (j - 1) * u (j - 1) by
    rw [h_inc j]; ring]
  have hw0 : 0 ≤ 1 - C j - D (j - 1) := by linarith [hCD_shift j]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hu_bdd j).1 hw0,
      mul_le_mul_of_nonneg_left (hu_bdd (j + 1)).1 (hC j),
      mul_le_mul_of_nonneg_left (hu_bdd (j - 1)).1 (hD (j - 1))],
    by linarith [mul_le_mul_of_nonneg_left (hu_bdd j).2 hw0,
      mul_le_mul_of_nonneg_left (hu_bdd (j + 1)).2 (hC j),
      mul_le_mul_of_nonneg_left (hu_bdd (j - 1)).2 (hD (j - 1))]⟩

private lemma rusanov_harten_coeffs {f : ℝ → ℝ} {aMax α lam : ℝ}
    (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|) (hα : aMax ≤ α)
    (hlam : 0 ≤ lam) (hcfl : lam * α ≤ 1) (u : ℤ → ℝ) :
    ∃ C D : ℤ → ℝ, (∀ j : ℤ, conservativeFVStep lam (rusanovFlux f α) u j =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1))) ∧
      (∀ j : ℤ, 0 ≤ C j) ∧ (∀ j : ℤ, 0 ≤ D j) ∧ (∀ j : ℤ, C j + D j ≤ 1) := by
  have haMax : 0 ≤ aMax := by simpa using (abs_nonneg (f 1 - f 0)).trans (hf 0 1)
  let q : ℤ → ℝ := fun j ↦
    if u (j + 1) = u j then 0 else (f (u (j + 1)) - f (u j)) / (u (j + 1) - u j)
  have hq_mul : ∀ j : ℤ, f (u (j + 1)) - f (u j) = q j * (u (j + 1) - u j) := fun j ↦ by
    dsimp only [q]; split_ifs with h_eq
    · simp [h_eq]
    · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h_eq)).symm
  have hq_abs : ∀ j : ℤ, |q j| ≤ α := fun j ↦ by
    dsimp only [q]; split_ifs with h_eq
    · simpa using haMax.trans hα
    · have hpos : 0 < |u (j + 1) - u j| := abs_pos.mpr (sub_ne_zero.mpr h_eq)
      rw [abs_div, div_le_iff₀ hpos]
      exact (hf (u j) (u (j + 1))).trans (mul_le_mul_of_nonneg_right hα hpos.le)
  refine ⟨fun j ↦ (lam / 2) * (α - q j), fun j ↦ (lam / 2) * (α + q j),
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun _ ↦ by linarith⟩
  · have h1 := hq_mul j; have h2 := hq_mul (j - 1); simp only [sub_add_cancel] at h2
    have hflux : f (u j) + f (u (j + 1)) - (f (u (j - 1)) + f (u j)) =
        q j * (u (j + 1) - u j) + q (j - 1) * (u j - u (j - 1)) := by linarith
    dsimp only [conservativeFVStep, rusanovFlux]; linear_combination -lam * (1 / 2) * hflux
  · exact mul_nonneg (div_nonneg hlam zero_le_two) (by linarith [(abs_le.mp (hq_abs j)).2])
  · exact mul_nonneg (div_nonneg hlam zero_le_two) (by linarith [(abs_le.mp (hq_abs j)).1])

/-- **Rusanov / Lax–Friedrichs CFL Theorem (TV summability)** under `aMax ≤ α`, `lam * α ≤ 1`. -/
theorem hasBoundedDiscreteTV_conservativeFVStep_rusanovFlux {f : ℝ → ℝ} {aMax α lam : ℝ}
    (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|) (hα : aMax ≤ α)
    (hlam : 0 ≤ lam) (hcfl : lam * α ≤ 1) {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (conservativeFVStep lam (rusanovFlux f α) u) := by
  let ⟨_, _, h_inc, hC, hD, hCD⟩ := rusanov_harten_coeffs hf hα hlam hcfl u
  exact hasBoundedDiscreteTV_of_hartenIncremental hu h_inc hC hD hCD

/-- **Rusanov / Lax–Friedrichs CFL Theorem (TVD bound)** under `aMax ≤ α`, `lam * α ≤ 1`. -/
theorem discreteTotalVariation_conservativeFVStep_rusanovFlux_le {f : ℝ → ℝ} {aMax α lam : ℝ}
    (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|) (hα : aMax ≤ α)
    (hlam : 0 ≤ lam) (hcfl : lam * α ≤ 1) {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (conservativeFVStep lam (rusanovFlux f α) u) ≤
      discreteTotalVariation u := by
  obtain ⟨C, D, h_inc, hC, hD, hCD⟩ := rusanov_harten_coeffs hf hα hlam hcfl u
  exact discreteTotalVariation_le_of_hartenIncremental hu h_inc hC hD hCD

/-- **Rusanov / Lax–Friedrichs Pointwise Maximum Principle** under `aMax ≤ α`, `lam * α ≤ 1`. -/
theorem conservativeFVStep_rusanovFlux_bounds {f : ℝ → ℝ} {aMax α lam m M : ℝ}
    (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|) (hα : aMax ≤ α)
    (hlam : 0 ≤ lam) (hcfl : lam * α ≤ 1) {u : ℤ → ℝ}
    (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) :
    m ≤ conservativeFVStep lam (rusanovFlux f α) u j ∧
      conservativeFVStep lam (rusanovFlux f α) u j ≤ M := by
  have hg : ∀ {a b : ℝ}, a ≤ b → (α * a - f a ≤ α * b - f b) ∧ (α * a + f a ≤ α * b + f b) :=
    fun {a b} hab ↦ by
      have hlip := abs_le.mp ((hf a b).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]))
      have hmul := mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr hab)
      exact ⟨by linarith [hlip.2], by linarith [hlip.1]⟩
  rw [show conservativeFVStep lam (rusanovFlux f α) u j = (1 - lam * α) * u j +
      (lam / 2) * (α * u (j + 1) - f (u (j + 1))) + (lam / 2) * (α * u (j - 1) + f (u (j - 1))) by
    dsimp only [conservativeFVStep, rusanovFlux]; ring]
  have h1 : 0 ≤ 1 - lam * α := sub_nonneg.mpr hcfl
  have h2 : 0 ≤ lam / 2 := div_nonneg hlam zero_le_two
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hu_bdd j).1 h1,
      mul_le_mul_of_nonneg_left ((hg (hu_bdd (j + 1)).1).1) h2,
      mul_le_mul_of_nonneg_left ((hg (hu_bdd (j - 1)).1).2) h2],
    by linarith [mul_le_mul_of_nonneg_left (hu_bdd j).2 h1,
      mul_le_mul_of_nonneg_left ((hg (hu_bdd (j + 1)).2).1) h2,
      mul_le_mul_of_nonneg_left ((hg (hu_bdd (j - 1)).2).2) h2]⟩
end HartenRusanovTVD

/-! ## 3. Lie–Trotter and Strang–Marchuk Operator Splitting -/
namespace TauCeti.Semigroups
section SplittingNormed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private lemma norm_pow_le_exp_of_step {Φ : X →L[ℝ] X} {r h : ℝ}
    (hstep : ‖Φ‖ ≤ Real.exp (r * h)) (n : ℕ) : ‖Φ ^ n‖ ≤ Real.exp (r * ((n : ℝ) * h)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' _ hn).trans ((pow_le_pow_left₀ (norm_nonneg _) hstep n).trans_eq
      (by rw [← Real.exp_natCast_mul]; congr 1; ring))

private lemma norm_pow_le_one_of_step {Φ : X →L[ℝ] X} (hstep : ‖Φ‖ ≤ 1) (n : ℕ) : ‖Φ ^ n‖ ≤ 1 := by
  simpa using norm_pow_le_exp_of_step (r := 0) (h := 0) (by simpa using hstep) n

/-- Lie–Trotter splitting propagator `(SA.realOperator h).comp (SB.realOperator h)`. -/
def StronglyContinuousSemigroup.lieTrotterStep
    (SA SB : StronglyContinuousSemigroup X) (h : ℝ) : X →L[ℝ] X :=
  (SA.realOperator h).comp (SB.realOperator h)

/-- Definitional unfolding of `StronglyContinuousSemigroup.lieTrotterStep`. -/
lemma StronglyContinuousSemigroup.lieTrotterStep_def
    (SA SB : StronglyContinuousSemigroup X) (h : ℝ) :
    SA.lieTrotterStep SB h = (SA.realOperator h).comp (SB.realOperator h) := rfl

/-- Evaluation of `StronglyContinuousSemigroup.lieTrotterStep` on a vector `u : X`. -/
@[simp, grind =] lemma StronglyContinuousSemigroup.lieTrotterStep_apply
    (SA SB : StronglyContinuousSemigroup X) (h : ℝ) (u : X) :
    SA.lieTrotterStep SB h u = SA.realOperator h (SB.realOperator h u) := rfl

/-- Strang–Marchuk symmetric splitting propagator for `C₀`-semigroups. -/
def StronglyContinuousSemigroup.strangStep
    (SA SB : StronglyContinuousSemigroup X) (h : ℝ) : X →L[ℝ] X :=
  (SA.realOperator (h / 2)).comp ((SB.realOperator h).comp (SA.realOperator (h / 2)))

/-- Definitional unfolding of `StronglyContinuousSemigroup.strangStep`. -/
lemma StronglyContinuousSemigroup.strangStep_def (SA SB : StronglyContinuousSemigroup X) (h : ℝ) :
    SA.strangStep SB h =
      (SA.realOperator (h / 2)).comp ((SB.realOperator h).comp (SA.realOperator (h / 2))) := rfl

/-- Evaluation of `StronglyContinuousSemigroup.strangStep` on a vector `u : X`. -/
@[simp, grind =] lemma StronglyContinuousSemigroup.strangStep_apply
    (SA SB : StronglyContinuousSemigroup X) (h : ℝ) (u : X) : SA.strangStep SB h u =
      SA.realOperator (h / 2) (SB.realOperator h (SA.realOperator (h / 2) u)) := rfl

/-- Real-time Strang–Marchuk splitting propagator for `C₀`-groups `UA` and `UB`. -/
def StronglyContinuousGroup.strangStep (UA UB : StronglyContinuousGroup X) (h : ℝ) : X →L[ℝ] X :=
  (UA (h / 2)).comp ((UB h).comp (UA (h / 2)))

/-- Definitional unfolding of `StronglyContinuousGroup.strangStep`. -/
lemma StronglyContinuousGroup.strangStep_def (UA UB : StronglyContinuousGroup X) (h : ℝ) :
    UA.strangStep UB h = (UA (h / 2)).comp ((UB h).comp (UA (h / 2))) := rfl

/-- Evaluation of `StronglyContinuousGroup.strangStep` on a vector `u : X`. -/
@[simp, grind =] lemma StronglyContinuousGroup.strangStep_apply
    (UA UB : StronglyContinuousGroup X) (h : ℝ) (u : X) :
    UA.strangStep UB h u = UA (h / 2) (UB h (UA (h / 2) u)) := rfl

/-- Unconditional quasi-contractivity of Lie–Trotter splitting under `(ω_A, 1)` and `(ω_B, 1)`. -/
theorem StronglyContinuousSemigroup.norm_lieTrotterStep_pow_le
    {SA SB : StronglyContinuousSemigroup X} {ω_A ω_B h : ℝ}
    (hSA : SA.HasGrowthBound ω_A 1) (hSB : SB.HasGrowthBound ω_B 1) (hh : 0 ≤ h) (n : ℕ) :
    ‖(SA.lieTrotterStep SB h) ^ n‖ ≤ Real.exp ((ω_A + ω_B) * ((n : ℝ) * h)) :=
  norm_pow_le_exp_of_step ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hSA.bound h hh) (hSB.bound h hh) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [one_mul, one_mul, ← Real.exp_add]; congr 1; ring))) n

/-- Unconditional quasi-contractivity of Strang splitting under `(ω_A, 1)` and `(ω_B, 1)`. -/
theorem StronglyContinuousSemigroup.norm_strangStep_pow_le
    {SA SB : StronglyContinuousSemigroup X} {ω_A ω_B h : ℝ}
    (hSA : SA.HasGrowthBound ω_A 1) (hSB : SB.HasGrowthBound ω_B 1) (hh : 0 ≤ h) (n : ℕ) :
    ‖(SA.strangStep SB h) ^ n‖ ≤ Real.exp ((ω_A + ω_B) * ((n : ℝ) * h)) := by
  have hh2 : 0 ≤ h / 2 := div_nonneg hh zero_le_two; have hcomp : ‖SA.strangStep SB h‖ ≤
      ‖SA.realOperator (h / 2)‖ * (‖SB.realOperator h‖ * ‖SA.realOperator (h / 2)‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  refine norm_pow_le_exp_of_step (hcomp.trans ?_) n
  exact (mul_le_mul (hSA.bound (h / 2) hh2) (mul_le_mul (hSB.bound h hh) (hSA.bound (h / 2) hh2)
    (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
    (by rw [one_mul, one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)

/-- Unconditional contractivity of Lie–Trotter splitting on contraction semigroups. -/
theorem ContractionSemigroup.norm_lieTrotterStep_pow_le
    (SA SB : ContractionSemigroup X) (h : ℝ) (n : ℕ) :
    ‖(SA.toStronglyContinuousSemigroup.lieTrotterStep
        SB.toStronglyContinuousSemigroup h) ^ n‖ ≤ 1 := by
  have h1 := mul_le_mul (SA.contracting_real h) (SB.contracting_real h) (norm_nonneg _) zero_le_one
  exact norm_pow_le_one_of_step
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (h1.trans_eq (one_mul 1))) n

/-- Unconditional contractivity of Strang splitting on contraction semigroups. -/
theorem ContractionSemigroup.norm_strangStep_pow_le
    (SA SB : ContractionSemigroup X) (h : ℝ) (n : ℕ) :
    ‖(SA.toStronglyContinuousSemigroup.strangStep SB.toStronglyContinuousSemigroup h) ^ n‖ ≤ 1 :=
  norm_pow_le_one_of_step (((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
    ((mul_le_mul (SA.contracting_real (h / 2))
      (mul_le_mul (SB.contracting_real h) (SA.contracting_real (h / 2)) (norm_nonneg _) zero_le_one)
      (by positivity) zero_le_one).trans_eq (by norm_num))) n

/-- Left time-reversibility `(UA.strangStep UB (-h)).comp (UA.strangStep UB h) = id`. -/
theorem StronglyContinuousGroup.strangStep_neg_comp_strangStep
    (UA UB : StronglyContinuousGroup X) (h : ℝ) :
    (UA.strangStep UB (-h)).comp (UA.strangStep UB h) = ContinuousLinearMap.id ℝ X := by
  ext x; simp [neg_div]

/-- Right time-reversibility `(UA.strangStep UB h).comp (UA.strangStep UB (-h)) = id`. -/
theorem StronglyContinuousGroup.strangStep_comp_strangStep_neg
    (UA UB : StronglyContinuousGroup X) (h : ℝ) :
    (UA.strangStep UB h).comp (UA.strangStep UB (-h)) = ContinuousLinearMap.id ℝ X := by
  simpa only [neg_neg] using UA.strangStep_neg_comp_strangStep UB (-h)

/-- Bounded-operator commutator `[P, Q] := P ∘L Q - Q ∘L P` on `X →L[ℝ] X`. -/
def clmCommutator (P Q : X →L[ℝ] X) : X →L[ℝ] X := P.comp Q - Q.comp P

/-- Definitional unfolding of `clmCommutator`. -/
lemma clmCommutator_def (P Q : X →L[ℝ] X) : clmCommutator P Q = P.comp Q - Q.comp P := rfl

/-- Evaluation of `clmCommutator P Q` on a vector `x : X`. -/
@[simp, grind =] lemma clmCommutator_apply (P Q : X →L[ℝ] X) (x : X) :
    clmCommutator P Q x = P (Q x) - Q (P x) := rfl

/-- Self-commutator vanishes: `[P, P] = 0`. -/
@[simp, grind =] lemma clmCommutator_self (P : X →L[ℝ] X) : clmCommutator P P = 0 := sub_self _

/-- Skew-symmetry of the bounded-operator commutator: `clmCommutator P Q = -clmCommutator Q P`. -/
lemma clmCommutator_swap (P Q : X →L[ℝ] X) : clmCommutator P Q = -clmCommutator Q P := by
  ext x; simp

private lemma hasGrowthBound_omegaBar {SA SB SAB : StronglyContinuousSemigroup X}
    {ω_A ω_B ω_AB : ℝ} (hSA : SA.HasGrowthBound ω_A 1) (hSB : SB.HasGrowthBound ω_B 1)
    (hSAB : SAB.HasGrowthBound ω_AB 1) :
    0 ≤ max (max ω_A ω_B) (max ω_AB 0) ∧ SA.HasGrowthBound (max (max ω_A ω_B) (max ω_AB 0)) 1 ∧
      SB.HasGrowthBound (max (max ω_A ω_B) (max ω_AB 0)) 1 ∧
      SAB.HasGrowthBound (max (max ω_A ω_B) (max ω_AB 0)) 1 :=
  ⟨(le_max_right ω_AB 0).trans (le_max_right (max ω_A ω_B) (max ω_AB 0)),
    hSA.mono_omega ((le_max_left ω_A ω_B).trans (le_max_left (max ω_A ω_B) (max ω_AB 0))),
    hSB.mono_omega ((le_max_right ω_A ω_B).trans (le_max_left (max ω_A ω_B) (max ω_AB 0))),
    hSAB.mono_omega ((le_max_left ω_AB 0).trans (le_max_right (max ω_A ω_B) (max ω_AB 0)))⟩

private lemma norm_realOperator_apply_le_of_hasGrowthBound_one
    {S : StronglyContinuousSemigroup X} {ω t : ℝ} (hb : S.HasGrowthBound ω 1) (ht : 0 ≤ t)
    (x : X) : ‖S.realOperator t x‖ ≤ Real.exp (ω * t) * ‖x‖ :=
  ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x))).trans_eq (by ring)

private lemma norm_three_semigroups_comm_le
    {S₁ S₂ S₃ : StronglyContinuousSemigroup X} {ω t₁ t₂ t₃ : ℝ}
    (h₁ : S₁.HasGrowthBound ω 1) (h₂ : S₂.HasGrowthBound ω 1) (h₃ : S₃.HasGrowthBound ω 1)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (K : X →L[ℝ] X) (v : X) :
    ‖S₁.realOperator t₁ (K (S₂.realOperator t₂ (S₃.realOperator t₃ v)))‖ ≤
      ‖K‖ * Real.exp (ω * (t₁ + t₂ + t₃)) * ‖v‖ := by
  have h23 := (norm_realOperator_apply_le_of_hasGrowthBound_one h₂ ht₂ _).trans
    (mul_le_mul_of_nonneg_left (norm_realOperator_apply_le_of_hasGrowthBound_one h₃ ht₃ v)
      (Real.exp_nonneg _))
  refine ((norm_realOperator_apply_le_of_hasGrowthBound_one h₁ ht₁ _).trans
    (mul_le_mul_of_nonneg_left ((K.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h23 (norm_nonneg K))) (Real.exp_nonneg _))).trans_eq ?_
  rw [show Real.exp (ω * t₁) * (‖K‖ * (Real.exp (ω * t₂) * (Real.exp (ω * t₃) * ‖v‖))) =
    ‖K‖ * (Real.exp (ω * t₁) * Real.exp (ω * t₂) * Real.exp (ω * t₃)) * ‖v‖ by ring,
    ← Real.exp_add, ← Real.exp_add]; congr 3; ring

private lemma norm_sab_apply_le {SAB : StronglyContinuousSemigroup X} {ω h s c m : ℝ} {z : X}
    (hω : 0 ≤ ω) (hSAB : SAB.HasGrowthBound ω 1) (hs : s ≤ h) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hz : ‖z‖ ≤ (c * Real.exp (2 * ω * s)) * m) :
    ‖SAB.realOperator (h - s) z‖ ≤ (c * Real.exp (2 * ω * h)) * m := by
  have hexp : Real.exp (ω * (h - s)) * Real.exp (2 * ω * s) ≤ Real.exp (2 * ω * h) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hs hω])
  refine ((norm_realOperator_apply_le_of_hasGrowthBound_one hSAB (sub_nonneg.mpr hs) z).trans
    (mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _))).trans ?_
  rw [show Real.exp (ω * (h - s)) * (c * Real.exp (2 * ω * s) * m) =
    c * (Real.exp (ω * (h - s)) * Real.exp (2 * ω * s)) * m by ring]; gcongr

private lemma norm_pow_sub_realOperator_le_of_local
    {S : StronglyContinuousSemigroup X} {Φ : X →L[ℝ] X} {ωBar h T L : ℝ}
    (hω : 0 ≤ ωBar) (hS : S.HasGrowthBound ωBar 1) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hΦ : ∀ m : ℕ, ‖Φ ^ m‖ ≤ Real.exp (2 * ωBar * ((m : ℝ) * h)))
    (hloc : ∀ v : X, ‖Φ v - S.realOperator h v‖ ≤ L * Real.exp (2 * ωBar * h) * ‖v‖)
    {n : ℕ} (hnT : (n : ℝ) * h ≤ T) (u₀ : X) :
    ‖(Φ ^ n) u₀ - S.realOperator ((n : ℝ) * h) u₀‖ ≤
      (n : ℝ) * L * Real.exp (2 * ωBar * T) * ‖u₀‖ := by
  rw [S.pow_apply_sub_realOperator_eq_sum Φ hh n u₀]; refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ L * Real.exp (2 * ωBar * T) * ‖u₀‖) fun m hm ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))
  rw [Finset.mem_range] at hm; have hmh_nn : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
  have hexp_prod : Real.exp (2 * ωBar * (((n - 1 - m : ℕ) : ℝ) * h)) *
      Real.exp (2 * ωBar * h) * Real.exp (ωBar * ((m : ℝ) * h)) ≤ Real.exp (2 * ωBar * T) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h_eq : ((n - 1 - m : ℕ) : ℝ) + 1 + (m : ℝ) = (n : ℝ) := by exact_mod_cast (by omega)
    have h_id : 2 * ωBar * (((n - 1 - m : ℕ) : ℝ) * h) + 2 * ωBar * h + ωBar * ((m : ℝ) * h) =
        2 * ωBar * ((n : ℝ) * h) - ωBar * ((m : ℝ) * h) := by linear_combination 2 * ωBar * h * h_eq
    exact (h_id.trans_le (sub_le_self _ (mul_nonneg hω hmh_nn))).trans
      (mul_le_mul_of_nonneg_left hnT (by positivity))
  have hstep : ‖(Φ - S.realOperator h) (S.realOperator ((m : ℝ) * h) u₀)‖ ≤
      L * Real.exp (2 * ωBar * h) * (Real.exp (ωBar * ((m : ℝ) * h)) * ‖u₀‖) := by
    rw [sub_apply]; exact (hloc _).trans (mul_le_mul_of_nonneg_left
      (norm_realOperator_apply_le_of_hasGrowthBound_one hS hmh_nn u₀) (by positivity))
  refine ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hΦ (n - 1 - m)) hstep (norm_nonneg _) (Real.exp_nonneg _))).trans ?_
  rw [show Real.exp (2 * ωBar * (((n - 1 - m : ℕ) : ℝ) * h)) *
    (L * Real.exp (2 * ωBar * h) * (Real.exp (ωBar * ((m : ℝ) * h)) * ‖u₀‖)) =
    L * (Real.exp (2 * ωBar * (((n - 1 - m : ℕ) : ℝ) * h)) * Real.exp (2 * ωBar * h) *
      Real.exp (ωBar * ((m : ℝ) * h))) * ‖u₀‖ by ring]; gcongr

private lemma norm_integral_le_mul_sub {a b C : ℝ} {f : ℝ → X} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Ioc a b, ‖f t‖ ≤ C) : ‖∫ t in a..b, f t‖ ≤ C * (b - a) :=
  (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
    hf t ((Set.uIoc_of_le hab).symm ▸ ht)).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
end SplittingNormed

/-! ## 4. Jahnke–Lubich Commutator Identities and Global Splitting Error Bounds -/
section JahnkeLubich
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
private lemma exp_smul_apply_comm (C : X →L[ℝ] X) (t : ℝ) (x : X) :
    exp (t • C) (C x) = C (exp (t • C) x) := by
  simpa only [mul_apply_eq_comp] using congr_arg (fun L : X →L[ℝ] X ↦ L x)
    ((hasDerivAt_exp_smul_const C t).unique (hasDerivAt_exp_smul_const' C t))

private lemma hasDerivAt_exp_const_sub_smul_apply (C : X →L[ℝ] X) (r τ : ℝ) (w : X) :
    HasDerivAt (fun u : ℝ ↦ exp ((r - u) • C) w) (-(C (exp ((r - τ) • C) w))) τ := by
  have hrew : ∀ u : ℝ, exp ((r - u) • C) w = exp (u • (-C)) (exp (r • C) w) := fun u ↦ by
    rw [show r - u = -u + r by ring, ContinuousLinearMap.exp_add_smul,
      ContinuousLinearMap.comp_apply, smul_neg, neg_smul]
  rw [show (fun u : ℝ ↦ exp ((r - u) • C) w) = fun u : ℝ ↦ exp (u • (-C)) (exp (r • C) w) by
    ext u; exact hrew u]
  refine ((hasDerivAt_exp_smul_const' (-C) τ).clm_apply
    (hasDerivAt_const τ (exp (r • C) w))).congr_deriv ?_
  rw [hrew τ]; simp only [mul_apply_eq_comp, neg_apply, map_zero, add_zero]

private lemma hasDerivAt_exp_half_smul_apply (C : X →L[ℝ] X) {g : ℝ → X} {g' : X} {s : ℝ}
    (hg : HasDerivAt g g' s) : HasDerivAt (fun u : ℝ ↦ exp ((u / 2) • C) (g u))
      ((1 / 2 : ℝ) • C (exp ((s / 2) • C) (g s)) + exp ((s / 2) • C) g') s := by
  have hhalf : ∀ u : ℝ, (u / 2) • C = u • ((1 / 2 : ℝ) • C) := fun u ↦ by
    rw [smul_smul, div_eq_mul_one_div]
  rw [show (fun u : ℝ ↦ exp ((u / 2) • C) (g u)) =
    fun u : ℝ ↦ exp (u • ((1 / 2 : ℝ) • C)) (g u) by ext u; rw [hhalf]]
  refine ((hasDerivAt_exp_smul_const' ((1 / 2 : ℝ) • C) s).clm_apply hg).congr_deriv ?_
  rw [← hhalf s]; simp only [mul_apply_eq_comp, smul_apply]

private lemma continuous_exp_sandwich (C K : X →L[ℝ] X) (r : ℝ) (w : X) :
    Continuous (fun τ : ℝ ↦ exp (τ • C) (K (exp ((r - τ) • C) w))) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _; fun_prop

private lemma exp_commutator_integral (C G : X →L[ℝ] X) (a b r : ℝ) (w : X) :
    ∫ τ in a..b, exp (τ • C) (clmCommutator C G (exp ((r - τ) • C) w)) =
      exp (b • C) (G (exp ((r - b) • C) w)) - exp (a • C) (G (exp ((r - a) • C) w)) := by
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ exp (u • C) (G (exp ((r - u) • C) w)))
      (exp (τ • C) (clmCommutator C G (exp ((r - τ) • C) w))) τ := fun τ ↦ by
    have hG : HasDerivAt (fun u : ℝ ↦ G (exp ((r - u) • C) w))
        (-(G (C (exp ((r - τ) • C) w)))) τ := by
      simpa using (hasDerivAt_const τ G).clm_apply (hasDerivAt_exp_const_sub_smul_apply C r τ w)
    refine ((hasDerivAt_exp_smul_const C τ).clm_apply hG).congr_deriv ?_
    simp only [mul_apply_eq_comp, map_neg, clmCommutator_apply, map_sub]; abel
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
    ((continuous_exp_sandwich C (clmCommutator C G) r w).intervalIntegrable a b)

private lemma exp_duhamel_defect (M : X →L[ℝ] X) {ψ ψ' : ℝ → X}
    (hψ : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s) (hψ'_cont : Continuous ψ') (h : ℝ) :
    ψ h - exp (h • M) (ψ 0) = ∫ s in (0 : ℝ)..h, exp ((h - s) • M) (ψ' s - M (ψ s)) := by
  have hrew : ∀ u : ℝ, ∀ y : X, exp (h • M) (exp (u • (-M)) y) = exp ((h - u) • M) y :=
    fun u y ↦ by rw [sub_eq_add_neg, ContinuousLinearMap.exp_add_smul,
      ContinuousLinearMap.comp_apply, smul_neg, neg_smul]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ exp ((h - u) • M) (ψ u))
      (exp ((h - s) • M) (ψ' s - M (ψ s))) s := fun s ↦ by
    rw [show (fun u : ℝ ↦ exp ((h - u) • M) (ψ u)) =
      fun u : ℝ ↦ exp (h • M) (exp (u • (-M)) (ψ u)) by ext u; exact (hrew u (ψ u)).symm]
    refine ((hasDerivAt_const s (exp (h • M))).clm_apply
      ((hasDerivAt_exp_smul_const (-M) s).clm_apply (hψ s))).congr_deriv ?_
    rw [zero_apply, zero_add, (exp (h • M)).map_add, mul_apply_eq_comp, neg_apply, map_neg,
      (exp (h • M)).map_neg, hrew s, hrew s, map_sub]; abel
  have hψ_diff : Differentiable ℝ ψ := fun s ↦ (hψ s).differentiableAt
  have hψ_cont := hψ_diff.continuous
  have hcont : Continuous (fun s : ℝ ↦ exp ((h - s) • M) (ψ' s - M (ψ s))) := by
    let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable 0 h)]
  simp only [sub_self, sub_zero, zero_smul, exp_zero, one_apply_eq_self]

private lemma integral_linear_zero (c b : ℝ) : ∫ s in (0 : ℝ)..b, c * s = c * b ^ 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ c * x ^ 2 / 2)
    (f' := fun s ↦ c * s) (fun s _ ↦ (((hasDerivAt_pow 2 s).const_mul c).div_const 2).congr_deriv
      (by push_cast; ring)) ((continuous_const.mul continuous_id).intervalIntegrable 0 b)]; ring

private lemma integral_sq_zero (c b : ℝ) : ∫ s in (0 : ℝ)..b, c * s ^ 2 = c * b ^ 3 / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ c * x ^ 3 / 3)
    (f' := fun s ↦ c * s ^ 2) (fun s _ ↦
      (((hasDerivAt_pow 3 s).const_mul c).div_const 3).congr_deriv (by push_cast; ring))
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 b)]; ring

private lemma integral_strang_theta (c₁ c₂ s : ℝ) :
    ∫ θ in (0 : ℝ)..(s / 2), (c₁ * (s / 2 - θ) + c₂ * (2 * θ)) = (c₁ / 8 + c₂ / 4) * s ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ c₁ * (s / 2 * x - x ^ 2 / 2) + c₂ * x ^ 2)
    (f' := fun θ ↦ c₁ * (s / 2 - θ) + c₂ * (2 * θ)) (fun θ _ ↦
      (((((hasDerivAt_id θ).const_mul (s / 2)).sub ((hasDerivAt_pow 2 θ).div_const 2)).const_mul
        c₁).add ((hasDerivAt_pow 2 θ).const_mul c₂)).congr_deriv (by push_cast; ring))
    ((by fun_prop : Continuous _).intervalIntegrable 0 (s / 2))]; ring
namespace StronglyContinuousSemigroup
private lemma ofBounded_commutator_integral (C G : X →L[ℝ] X) {a b r : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbr : b ≤ r) (w : X) :
    ∫ τ in a..b, (ofBounded C).realOperator τ
        (clmCommutator C G ((ofBounded C).realOperator (r - τ) w)) =
      exp (b • C) (G (exp ((r - b) • C) w)) - exp (a • C) (G (exp ((r - a) • C) w)) := by
  rw [← exp_commutator_integral C G a b r w]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; rw [Set.uIcc_of_le hab] at hτ
  rw [ofBounded_realOperator_of_nonneg C (ha.trans hτ.1),
    ofBounded_realOperator_of_nonneg C (sub_nonneg.mpr (hτ.2.trans hbr))]

/-- **Commutator Exchange Identity** (`r ≥ 0`). -/
theorem ofBounded_commutator_exchange (C G : X →L[ℝ] X) {r : ℝ} (hr : 0 ≤ r) (w : X) :
    (((ofBounded C).realOperator r).comp G - G.comp ((ofBounded C).realOperator r)) w =
      ∫ τ in (0 : ℝ)..r, (ofBounded C).realOperator τ
        (clmCommutator C G ((ofBounded C).realOperator (r - τ) w)) := by
  rw [ofBounded_commutator_integral C G le_rfl hr le_rfl w, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ofBounded_realOperator_of_nonneg C hr]
  simp only [sub_self, sub_zero, zero_smul, exp_zero, one_apply_eq_self]

/-- **Jahnke–Lubich Exact Local Error Representation for Lie–Trotter Splitting** (`h ≥ 0`). -/
theorem lieTrotterStep_ofBounded_sub_eq (A B : X →L[ℝ] X) {h : ℝ} (hh : 0 ≤ h) (u : X) :
    ((ofBounded A).lieTrotterStep (ofBounded B) h) u - (ofBounded (A + B)).realOperator h u =
      ∫ s in (0 : ℝ)..h, (ofBounded (A + B)).realOperator (h - s)
        (∫ τ in (0 : ℝ)..s, (ofBounded A).realOperator τ
          (clmCommutator A B ((ofBounded A).realOperator (s - τ)
            ((ofBounded B).realOperator s u)))) := by
  let ψ : ℝ → X := fun s ↦ exp (s • A) (exp (s • B) u)
  let ψ' : ℝ → X := fun s ↦ A (ψ s) + exp (s • A) (B (exp (s • B) u))
  have hψ : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦
    ((hasDerivAt_exp_smul_const' A s).clm_apply
      (by simpa [mul_apply_eq_comp] using
        (hasDerivAt_exp_smul_const' B s).clm_apply (hasDerivAt_const s u))).congr_deriv
      (by simp only [ψ, ψ', mul_apply_eq_comp])
  have hduhamel := exp_duhamel_defect (A + B) hψ
    (by let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
        dsimp only [ψ', ψ]; fun_prop) h
  rw [show ψ 0 = u by simp [ψ]] at hduhamel
  rw [lieTrotterStep_apply, ofBounded_realOperator_of_nonneg A hh,
    ofBounded_realOperator_of_nonneg B hh, ofBounded_realOperator_of_nonneg (A + B) hh,
    show exp (h • A) (exp (h • B) u) = ψ h from rfl, hduhamel]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le hh] at hs
  have hexch := ofBounded_commutator_exchange A B hs.1 ((ofBounded B).realOperator s u)
  rw [ofBounded_realOperator_of_nonneg B hs.1] at hexch
  have hdef : ψ' s - (A + B) (ψ s) = ∫ τ in (0 : ℝ)..s, (ofBounded A).realOperator τ
      (clmCommutator A B
        ((ofBounded A).realOperator (s - τ) ((ofBounded B).realOperator s u))) := by
    rw [ofBounded_realOperator_of_nonneg B hs.1, ← hexch, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ofBounded_realOperator_of_nonneg A hs.1]; simp only [ψ, ψ', add_apply]; abel
  rw [hdef, ofBounded_realOperator_of_nonneg (A + B) (sub_nonneg.mpr hs.2)]

/-- **Jahnke–Lubich Exact Local Error Representation for Strang Splitting** (`h ≥ 0`). -/
theorem strangStep_ofBounded_sub_eq (A B : X →L[ℝ] X) {h : ℝ} (hh : 0 ≤ h) (u : X) :
    ((ofBounded A).strangStep (ofBounded B) h) u - (ofBounded (A + B)).realOperator h u =
      -∫ s in (0 : ℝ)..h, (ofBounded (A + B)).realOperator (h - s) (∫ θ in (0 : ℝ)..(s / 2),
          ((∫ σ in θ..(s / 2), (ofBounded A).realOperator σ
              (clmCommutator A (clmCommutator A B) ((ofBounded A).realOperator (s / 2 - σ)
                ((ofBounded B).realOperator s ((ofBounded A).realOperator (s / 2) u))))) +
            (∫ η in (0 : ℝ)..(2 * θ), (ofBounded A).realOperator (s / 2)
              ((ofBounded B).realOperator η (clmCommutator B (clmCommutator A B)
                ((ofBounded B).realOperator (s - η)
                  ((ofBounded A).realOperator (s / 2) u))))))) := by
  let SA := ofBounded A; let SB := ofBounded B; let C_AB := clmCommutator A B
  let K₁ := clmCommutator A C_AB; let K₂ := clmCommutator B C_AB
  let w : ℝ → X := fun s ↦ exp ((s / 2) • A) u
  let ψ : ℝ → X := fun s ↦ exp ((s / 2) • A) (exp (s • B) (w s))
  let ψ' : ℝ → X := fun s ↦ (1 / 2 : ℝ) • A (ψ s) +
    exp ((s / 2) • A) (B (exp (s • B) (w s)) + (1 / 2 : ℝ) • exp (s • B) (A (w s)))
  let I₁ : ℝ → ℝ → X := fun s θ ↦ ∫ σ in θ..(s / 2), SA.realOperator σ
    (K₁ (SA.realOperator (s / 2 - σ) (SB.realOperator s (SA.realOperator (s / 2) u))))
  let I₂ : ℝ → ℝ → X := fun s θ ↦ ∫ η in (0 : ℝ)..(2 * θ), SA.realOperator (s / 2)
    (SB.realOperator η (K₂ (SB.realOperator (s - η) (SA.realOperator (s / 2) u))))
  have hψ : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hw : HasDerivAt w ((1 / 2 : ℝ) • A (w s)) s := by
      simpa [w] using hasDerivAt_exp_half_smul_apply A (hasDerivAt_const s u)
    have hBw : HasDerivAt (fun v : ℝ ↦ exp (v • B) (w v))
        (B (exp (s • B) (w s)) + (1 / 2 : ℝ) • exp (s • B) (A (w s))) s :=
      ((hasDerivAt_exp_smul_const' B s).clm_apply hw).congr_deriv
        (by simp only [mul_apply_eq_comp, _root_.map_smul])
    exact hasDerivAt_exp_half_smul_apply A hBw
  have hduhamel := exp_duhamel_defect (A + B) hψ
    (by let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
        dsimp only [ψ', ψ, w]; fun_prop) h
  rw [show ψ 0 = u by simp [ψ, w]] at hduhamel; have hh2 : 0 ≤ h / 2 := div_nonneg hh zero_le_two
  rw [strangStep_apply, ofBounded_realOperator_of_nonneg A hh2,
    ofBounded_realOperator_of_nonneg B hh, ofBounded_realOperator_of_nonneg (A + B) hh,
    show exp ((h / 2) • A) (exp (h • B) (exp ((h / 2) • A) u)) = ψ h from rfl,
    hduhamel, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hh] at hs; have hs2 : 0 ≤ s / 2 := div_nonneg hs.1 zero_le_two
  have h_inner : ∀ θ ∈ Set.uIcc (0 : ℝ) (s / 2), I₁ s θ + I₂ s θ =
      exp ((s / 2) • A) (exp ((2 * θ) • B) (C_AB (exp ((s - 2 * θ) • B) (w s)))) -
        exp (θ • A) (C_AB (exp ((s / 2 - θ) • A) (exp (s • B) (w s)))) := by
    intro θ hθ; rw [Set.uIcc_of_le hs2] at hθ
    have hI1 : I₁ s θ = exp ((s / 2) • A) (C_AB (exp (s • B) (w s))) -
        exp (θ • A) (C_AB (exp ((s / 2 - θ) • A) (exp (s • B) (w s)))) := by
      dsimp only [I₁, SA, SB]
      rw [ofBounded_realOperator_of_nonneg B hs.1, ofBounded_realOperator_of_nonneg A hs2,
        ofBounded_commutator_integral A C_AB hθ.1 hθ.2 le_rfl (exp (s • B) (w s))]
      simp only [sub_self, zero_smul, exp_zero, one_apply_eq_self]
    have h2θ_nn : 0 ≤ 2 * θ := mul_nonneg zero_le_two hθ.1
    have hI2 : I₂ s θ = exp ((s / 2) • A) (exp ((2 * θ) • B) (C_AB (exp ((s - 2 * θ) • B) (w s)))) -
        exp ((s / 2) • A) (C_AB (exp (s • B) (w s))) := by
      have hrew : I₂ s θ = ∫ η in (0 : ℝ)..(2 * θ),
          exp ((s / 2) • A) (exp (η • B) (K₂ (exp ((s - η) • B) (w s)))) := by
        refine intervalIntegral.integral_congr fun η hη ↦ ?_; rw [Set.uIcc_of_le h2θ_nn] at hη
        rw [ofBounded_realOperator_of_nonneg A hs2, ofBounded_realOperator_of_nonneg B hη.1,
          ofBounded_realOperator_of_nonneg B (sub_nonneg.mpr (by linarith [hη.2, hθ.2]))]
      rw [hrew, (exp ((s / 2) • A)).intervalIntegral_comp_comm
        ((continuous_exp_sandwich B K₂ s (w s)).intervalIntegrable 0 (2 * θ)),
        exp_commutator_integral B C_AB 0 (2 * θ) s (w s), map_sub]
      simp only [sub_zero, zero_smul, exp_zero, one_apply_eq_self]
    rw [hI1, hI2]; abel
  have hθ_int : (∫ θ in (0 : ℝ)..(s / 2), (I₁ s θ + I₂ s θ)) = -(ψ' s - (A + B) (ψ s)) := by
    rw [intervalIntegral.integral_congr h_inner]; let g1 : ℝ → X := fun θ ↦
      exp ((s / 2) • A) (exp ((2 * θ) • B) (C_AB (exp ((s - 2 * θ) • B) (w s))))
    let g2 : ℝ → X := fun θ ↦ exp (θ • A) (C_AB (exp ((s / 2 - θ) • A) (exp (s • B) (w s))))
    have hg1_cont : Continuous g1 := (exp ((s / 2) • A)).continuous.comp
      ((continuous_exp_sandwich B C_AB s (w s)).comp (continuous_const.mul continuous_id))
    have hg2_int : IntervalIntegrable g2 MeasureTheory.volume 0 (s / 2) :=
      (continuous_exp_sandwich A C_AB (s / 2) (exp (s • B) (w s))).intervalIntegrable 0 (s / 2)
    rw [intervalIntegral.integral_sub (hg1_cont.intervalIntegrable 0 (s / 2)) hg2_int]
    have hint2 : ∫ θ in (0 : ℝ)..(s / 2), g2 θ =
        exp ((s / 2) • A) (B (exp (s • B) (w s))) - B (ψ s) := by
      simpa only [sub_self, sub_zero, zero_smul, exp_zero, one_apply_eq_self] using
        exp_commutator_integral A B 0 (s / 2) (s / 2) (exp (s • B) (w s))
    have hint1 : ∫ θ in (0 : ℝ)..(s / 2), g1 θ =
        (1 / 2 : ℝ) • (A (ψ s) - exp ((s / 2) • A) (exp (s • B) (A (w s)))) := by
      let fB : ℝ → X := fun τ ↦ exp ((s / 2) • A) (exp (τ • B) (C_AB (exp ((s - τ) • B) (w s))))
      rw [show (∫ θ in (0 : ℝ)..(s / 2), g1 θ) = ∫ θ in (0 : ℝ)..(s / 2), fB (2 * θ) from rfl,
        intervalIntegral.integral_comp_mul_left fB two_ne_zero, mul_zero,
        mul_div_cancel₀ s two_ne_zero]
      have hcB := exp_commutator_integral B A 0 s s (w s)
      simp only [sub_self, sub_zero, zero_smul, exp_zero, one_apply_eq_self] at hcB
      have hswap : (∫ τ in (0 : ℝ)..s, exp (τ • B) (C_AB (exp ((s - τ) • B) (w s)))) =
          -(∫ τ in (0 : ℝ)..s, exp (τ • B) (clmCommutator B A (exp ((s - τ) • B) (w s)))) := by
        rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun _ _ ↦ ?_
        dsimp only [C_AB]; rw [clmCommutator_swap A B, neg_apply, map_neg]
      rw [(exp ((s / 2) • A)).intervalIntegral_comp_comm
          ((continuous_exp_sandwich B C_AB s (w s)).intervalIntegrable 0 s),
        hswap, hcB, neg_sub, map_sub, exp_smul_apply_comm A (s / 2) (exp (s • B) (w s)), one_div]
    rw [hint1, hint2]; dsimp only [ψ']; rw [add_apply, _root_.map_add, _root_.map_smul]; module
  rw [ofBounded_realOperator_of_nonneg (A + B) (sub_nonneg.mpr hs.2),
    show (∫ θ in (0 : ℝ)..(s / 2), (I₁ s θ + I₂ s θ)) = -(ψ' s - (A + B) (ψ s)) from hθ_int,
    map_neg, neg_neg]

private lemma norm_lieTrotterStep_ofBounded_sub_le {A B : X →L[ℝ] X} {ω_A ω_B ω_AB h : ℝ}
    (hSA : (ofBounded A).HasGrowthBound ω_A 1) (hSB : (ofBounded B).HasGrowthBound ω_B 1)
    (hSAB : (ofBounded (A + B)).HasGrowthBound ω_AB 1) (hh : 0 ≤ h) (v : X) :
    ‖((ofBounded A).lieTrotterStep (ofBounded B) h) v - (ofBounded (A + B)).realOperator h v‖ ≤
      (‖clmCommutator A B‖ / 2) * h ^ 2 *
        Real.exp (2 * max (max ω_A ω_B) (max ω_AB 0) * h) * ‖v‖ := by
  obtain ⟨hω, hSA', hSB', hSAB'⟩ := hasGrowthBound_omegaBar hSA hSB hSAB
  set ωBar : ℝ := max (max ω_A ω_B) (max ω_AB 0); rw [lieTrotterStep_ofBounded_sub_eq A B hh v]
  set C_h : ℝ := ‖clmCommutator A B‖ * Real.exp (2 * ωBar * h) * ‖v‖
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ C_h * s) hh
    (Filter.Eventually.of_forall fun s hs ↦ ?_)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 h)).trans
    (by rw [integral_linear_zero]; dsimp only [C_h]; exact le_of_eq (by ring))
  have hinner : ‖∫ τ in (0 : ℝ)..s, (ofBounded A).realOperator τ (clmCommutator A B
        ((ofBounded A).realOperator (s - τ) ((ofBounded B).realOperator s v)))‖ ≤
      (‖clmCommutator A B‖ * Real.exp (2 * ωBar * s)) * (‖v‖ * s) :=
    (norm_integral_le_mul_sub hs.1.le fun τ hτ ↦ by
      simpa only [show ωBar * (τ + (s - τ) + s) = 2 * ωBar * s by ring] using
        norm_three_semigroups_comm_le hSA' hSA' hSB' hτ.1.le (sub_nonneg.mpr hτ.2) hs.1.le
          (clmCommutator A B) v).trans_eq (by ring)
  exact (norm_sab_apply_le hω hSAB' hs.2 (norm_nonneg _) (mul_nonneg (norm_nonneg v) hs.1.le)
    hinner).trans_eq (by dsimp only [C_h]; ring)

private lemma norm_strangStep_ofBounded_sub_le {A B : X →L[ℝ] X} {ω_A ω_B ω_AB h : ℝ}
    (hSA : (ofBounded A).HasGrowthBound ω_A 1) (hSB : (ofBounded B).HasGrowthBound ω_B 1)
    (hSAB : (ofBounded (A + B)).HasGrowthBound ω_AB 1) (hh : 0 ≤ h) (v : X) :
    ‖((ofBounded A).strangStep (ofBounded B) h) v - (ofBounded (A + B)).realOperator h v‖ ≤
      (‖clmCommutator A (clmCommutator A B)‖ / 24 +
          ‖clmCommutator B (clmCommutator A B)‖ / 12) * h ^ 3 *
        Real.exp (2 * max (max ω_A ω_B) (max ω_AB 0) * h) * ‖v‖ := by
  obtain ⟨hω, hSA', hSB', hSAB'⟩ := hasGrowthBound_omegaBar hSA hSB hSAB
  set ωBar : ℝ := max (max ω_A ω_B) (max ω_AB 0); let SA := ofBounded A; let SB := ofBounded B
  let K₁ := clmCommutator A (clmCommutator A B); let K₂ := clmCommutator B (clmCommutator A B)
  let I₁ : ℝ → ℝ → X := fun s θ ↦ ∫ σ in θ..(s / 2), SA.realOperator σ
    (K₁ (SA.realOperator (s / 2 - σ) (SB.realOperator s (SA.realOperator (s / 2) v))))
  let I₂ : ℝ → ℝ → X := fun s θ ↦ ∫ η in (0 : ℝ)..(2 * θ), SA.realOperator (s / 2)
    (SB.realOperator η (K₂ (SB.realOperator (s - η) (SA.realOperator (s / 2) v))))
  rw [strangStep_ofBounded_sub_eq A B hh v, norm_neg]
  set C_h : ℝ := (‖K₁‖ / 8 + ‖K₂‖ / 4) * Real.exp (2 * ωBar * h) * ‖v‖
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s ↦ C_h * s ^ 2) hh
    (Filter.Eventually.of_forall fun s hs ↦ ?_)
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 h)).trans
    (by rw [integral_sq_zero]; dsimp only [C_h]; exact le_of_eq (by ring))
  have hs0 : 0 ≤ s := hs.1.le; have hs2 : 0 ≤ s / 2 := div_nonneg hs0 zero_le_two
  set c₁ : ℝ := ‖K₁‖ * Real.exp (2 * ωBar * s) * ‖v‖
  set c₂ : ℝ := ‖K₂‖ * Real.exp (2 * ωBar * s) * ‖v‖
  have hθ_bound : ‖∫ θ in (0 : ℝ)..(s / 2), (I₁ s θ + I₂ s θ)‖ ≤
      ((‖K₁‖ / 8 + ‖K₂‖ / 4) * Real.exp (2 * ωBar * s)) * (‖v‖ * s ^ 2) := by
    have hcont_θ : IntervalIntegrable (fun θ : ℝ ↦ c₁ * (s / 2 - θ) + c₂ * (2 * θ))
        MeasureTheory.volume 0 (s / 2) := (by fun_prop : Continuous _).intervalIntegrable 0 (s / 2)
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun θ ↦ c₁ * (s / 2 - θ) + c₂ * (2 * θ)) hs2
      (Filter.Eventually.of_forall fun θ hθ ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_))
      hcont_θ).trans_eq ((integral_strang_theta c₁ c₂ s).trans (by dsimp only [c₁, c₂]; ring))
    · exact norm_integral_le_mul_sub (C := c₁) hθ.2 fun σ hσ ↦ by
        refine ((norm_three_semigroups_comm_le hSA' hSA' hSB' (hθ.1.le.trans hσ.1.le)
          (sub_nonneg.mpr hσ.2) hs0 K₁ (SA.realOperator (s / 2) v)).trans
          (mul_le_mul_of_nonneg_left (norm_realOperator_apply_le_of_hasGrowthBound_one hSA' hs2 v)
            (by positivity))).trans_eq ?_
        have he : Real.exp (ωBar * (σ + (s / 2 - σ) + s)) * Real.exp (ωBar * (s / 2)) =
            Real.exp (2 * ωBar * s) := by rw [← Real.exp_add]; congr 1; ring
        dsimp only [c₁]; linear_combination ‖K₁‖ * ‖v‖ * he
    · refine (norm_integral_le_mul_sub (C := c₂) (mul_nonneg zero_le_two hθ.1.le)
        fun η hη ↦ ?_).trans_eq (by ring)
      have h3 := norm_three_semigroups_comm_le hSB' hSB' hSA' hη.1.le
        (sub_nonneg.mpr (show η ≤ s by linarith [hη.2, hθ.2])) hs2 K₂ v
      refine ((norm_realOperator_apply_le_of_hasGrowthBound_one hSA' hs2 _).trans
        (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _))).trans_eq ?_
      have he : Real.exp (ωBar * (s / 2)) * Real.exp (ωBar * (η + (s - η) + s / 2)) =
          Real.exp (2 * ωBar * s) := by rw [← Real.exp_add]; congr 1; ring
      dsimp only [c₂]; linear_combination ‖K₂‖ * ‖v‖ * he
  exact (norm_sab_apply_le hω hSAB' hs.2 (by positivity) (by positivity) hθ_bound).trans_eq
    (by dsimp only [C_h]; ring)

/-- **Global `O(h)` Convergence Bound for Lie–Trotter Splitting** (`h ≥ 0`, `(n : ℝ) * h ≤ T`). -/
theorem norm_lieTrotterStep_ofBounded_pow_sub_le {A B : X →L[ℝ] X} {ω_A ω_B ω_AB h T : ℝ}
    (hSA : (ofBounded A).HasGrowthBound ω_A 1) (hSB : (ofBounded B).HasGrowthBound ω_B 1)
    (hSAB : (ofBounded (A + B)).HasGrowthBound ω_AB 1)
    (hh : 0 ≤ h) {n : ℕ} (hnT : (n : ℝ) * h ≤ T) (u₀ : X) :
    ‖(((ofBounded A).lieTrotterStep (ofBounded B) h) ^ n) u₀ -
      (ofBounded (A + B)).realOperator ((n : ℝ) * h) u₀‖ ≤
      (‖clmCommutator A B‖ / 2) * ((n : ℝ) * h) * h *
        Real.exp (2 * max (max ω_A ω_B) (max ω_AB 0) * T) * ‖u₀‖ := by
  obtain ⟨hω, hSA', hSB', hSAB'⟩ := hasGrowthBound_omegaBar hSA hSB hSAB
  exact (norm_pow_sub_realOperator_le_of_local hω hSAB' hh
    (L := (‖clmCommutator A B‖ / 2) * h ^ 2) (by positivity)
    (fun m ↦ by simpa only [two_mul] using norm_lieTrotterStep_pow_le hSA' hSB' hh m)
    (norm_lieTrotterStep_ofBounded_sub_le hSA hSB hSAB hh) hnT u₀).trans_eq (by ring)

/-- **Global `O(h²)` Convergence Bound for Strang Splitting** (`h ≥ 0`, `(n : ℝ) * h ≤ T`). -/
theorem norm_strangStep_ofBounded_pow_sub_le {A B : X →L[ℝ] X} {ω_A ω_B ω_AB h T : ℝ}
    (hSA : (ofBounded A).HasGrowthBound ω_A 1) (hSB : (ofBounded B).HasGrowthBound ω_B 1)
    (hSAB : (ofBounded (A + B)).HasGrowthBound ω_AB 1)
    (hh : 0 ≤ h) {n : ℕ} (hnT : (n : ℝ) * h ≤ T) (u₀ : X) :
    ‖(((ofBounded A).strangStep (ofBounded B) h) ^ n) u₀ -
      (ofBounded (A + B)).realOperator ((n : ℝ) * h) u₀‖ ≤
      (‖clmCommutator A (clmCommutator A B)‖ / 24 +
          ‖clmCommutator B (clmCommutator A B)‖ / 12) * ((n : ℝ) * h) * h ^ 2 *
        Real.exp (2 * max (max ω_A ω_B) (max ω_AB 0) * T) * ‖u₀‖ := by
  obtain ⟨hω, hSA', hSB', hSAB'⟩ := hasGrowthBound_omegaBar hSA hSB hSAB
  exact (norm_pow_sub_realOperator_le_of_local hω hSAB' hh
    (L := (‖clmCommutator A (clmCommutator A B)‖ / 24 +
      ‖clmCommutator B (clmCommutator A B)‖ / 12) * h ^ 3) (by positivity)
    (fun m ↦ by simpa only [two_mul] using norm_strangStep_pow_le hSA' hSB' hh m)
    (norm_strangStep_ofBounded_sub_le hSA hSB hSAB hh) hnT u₀).trans_eq (by ring)
end StronglyContinuousSemigroup
end JahnkeLubich
end TauCeti.Semigroups
end
