/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hill.SpectralIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ground State Simplicity and Two-Zero Oscillation Bounds for Hill Operators

This module establishes the strict simplicity and nonvanishing of the ground state of the
periodic Hill operator `L_Q u := -u'' + Q u` on `H²_per([0, L]) ⊂ L²(AddCircle L)`, the integral
and glued quadratic-form identities for `H¹_per` and `C²` periodic test functions, and the Morse
index bounds `1 ≤ n_-(L_Q) ≤ 2` in the presence of a periodic kernel element with two simple
zeros in `[0, L)`.

## Main declarations

* **Quadratic form minimization & integral identities**:
  `HillOperator.quad_min_eq_zero`, `HillOperator.hillForm_periodicGlue_eq`,
  `HillOperator.integral_deriv_sq_add_mul_sq_eq_zero_of_isHillSol`,
  `HillOperator.hillForm_ofContDiffTwo`.
* **Ground state positivity and simplicity**:
  `HillOperator.hillEigenfunction_zero_ne_zero`, `HillOperator.hillEigenvalue_zero_lt_one`.
* **Two-zero periodic kernel dichotomy**:
  `HillOperator.one_le_hillNegIndex_of_two_zeros`, `HillOperator.hillNegIndex_le_two_of_two_zeros`.

## References

* Giovana Alves, Fábio Natali, *Monotonicity of the period map for the equation
  $-\varphi''+\varphi-\varphi^{k}=0$*, arXiv:2212.07561 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped InnerProductSpace Real Topology

namespace HillOperator

/-- A nonnegative symmetric bilinear form `B` on a cone `P` vanishes against `w ∈ P` at any
minimizer `v ∈ P` satisfying `B v v = 0`. -/
theorem quad_min_eq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (B : H → H → ℝ) (P : H → Prop)
    (hP_add : ∀ {a b}, P a → P b → P (a + b)) (hP_smul : ∀ (r : ℝ) {a}, P a → P (r • a))
    (hB_add_left : ∀ a b c, B (a + b) c = B a c + B b c)
    (hB_add_right : ∀ a b c, B a (b + c) = B a b + B a c)
    (hB_smul_left : ∀ r a b, B (r • a) b = r * B a b)
    (hB_smul_right : ∀ r a b, B a (r • b) = r * B a b)
    (hB_symm : ∀ a b, B a b = B b a) (hB_nn : ∀ a, P a → 0 ≤ B a a)
    {v : H} (hvP : P v) (hv : B v v = 0) {w : H} (hwP : P w) : B v w = 0 := by
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * B v w + t ^ 2 * B w w := fun t ↦ by
    have h0 := hB_nn (v + t • w) (hP_add hvP (hP_smul t hwP))
    rw [hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_right,
      hB_smul_left, hB_smul_right, hB_symm w v, hv] at h0
    linarith
  by_contra hne
  let denom : ℝ := max 0 (B w w) + 1
  have hdenom_pos : 0 < denom := by positivity
  let t : ℝ := -B v w / denom
  have ht := hquad t
  have hdiv : t ^ 2 * B w w ≤ t ^ 2 * max 0 (B w w) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
  have hcalc : 2 * t * B v w + t ^ 2 * max 0 (B w w) =
      -((B v w) ^ 2 * (max 0 (B w w) + 2) / denom ^ 2) := by
    dsimp [t, denom]; field_simp [hdenom_pos.ne']; ring
  have hpos : 0 < (B v w) ^ 2 * (max 0 (B w w) + 2) / denom ^ 2 :=
    div_pos (mul_pos (sq_pos_of_ne_zero hne) (by linarith [le_max_left 0 (B w w)]))
      (sq_pos_of_pos hdenom_pos)
  linarith

/-! ### 1. Ground state nonvanishing and simplicity -/

section GroundState

variable (L : ℝ) [hL : Fact (0 < L)] (Q : C(AddCircle L, ℝ))

private theorem periodicH_coeFn_ae (u : AddCircle.PeriodicH L 1) :
    (fun x : AddCircle L ↦ u.val x) =ᵐ[volume] u.toContinuousMap L le_rfl := by
  have hlift : AddCircle.liftContinuous L
      ((u.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L))
      (AddCircle.PeriodicH.periodic_toContinuousMap_coe L u le_rfl) =
      u.toContinuousMap L le_rfl := by
    ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp [AddCircle.liftContinuous_coe]
  rw [← AddCircle.PeriodicH.liftRealL2_toContinuousMap L le_rfl u]
  refine (AddCircle.coeFn_liftRealL2 L
    ((u.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L))
    (AddCircle.PeriodicH.periodic_toContinuousMap_coe L u le_rfl)).trans ?_
  exact Filter.EventuallyEq.of_eq (congrArg DFunLike.coe hlift)

private theorem hillForm_abs_le (u : AddCircle.PeriodicH L 1) :
    hillForm L Q (u.abs L) (u.abs L) ≤ hillForm L Q u u := by
  have hpot : ⟪AddCircle.mulContL2 L Q (u.abs L).val, (u.abs L).val⟫_ℝ =
      ⟪AddCircle.mulContL2 L Q u.val, u.val⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [AddCircle.coeFn_mulContL2 L Q (u.abs L).val,
      AddCircle.coeFn_mulContL2 L Q u.val, periodicH_coeFn_ae L (u.abs L),
      periodicH_coeFn_ae L u] with x h1 h2 h3 h4
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h3, h4,
      AddCircle.PeriodicH.toContinuousMap_abs]
    have hsq : |u.toContinuousMap L le_rfl x| ^ 2 = (u.toContinuousMap L le_rfl x) ^ 2 :=
      sq_abs _
    calc
      |u.toContinuousMap L le_rfl x| * (Q x * |u.toContinuousMap L le_rfl x|)
          = Q x * |u.toContinuousMap L le_rfl x| ^ 2 := by ring
      _ = Q x * (u.toContinuousMap L le_rfl x) ^ 2 := by rw [hsq]
      _ = u.toContinuousMap L le_rfl x * (Q x * u.toContinuousMap L le_rfl x) := by ring
  rw [hillForm_apply, hillForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hpot]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (AddCircle.PeriodicH.norm_deriv_abs_le L u) 2]

private theorem ground_eigenspace_ne_zero (u : AddCircle.PeriodicH L 2) (hu_ne : u ≠ 0)
    (heig : hillOp L Q u = hillEigenvalue L Q 0 • u.val) (x : AddCircle L) :
    u.toContinuousMap L (by decide) x ≠ 0 := by
  intro hx0
  let u₁ : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) u
  have hu₁_val_ne : u₁.val ≠ 0 := fun h0 ↦
    hu_ne (AddCircle.PeriodicH.val_injective (by simpa [u₁] using h0))
  have hnorm_pos : 0 < ‖u₁.val‖ := norm_pos_iff.2 hu₁_val_ne
  let c : ℝ := ‖u₁.val‖⁻¹
  let w₁ : AddCircle.PeriodicH L 1 := c • u₁
  have hw₁_norm : ‖w₁.val‖ = 1 := by
    rw [AddCircle.PeriodicH.val_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hform_u₁ : hillForm L Q u₁ u₁ = hillEigenvalue L Q 0 * ‖u₁.val‖ ^ 2 := by
    have h1 := inner_hillOp_left L Q u u₁
    rw [heig, inner_smul_left, RCLike.conj_to_real] at h1
    have h1' : hillEigenvalue L Q 0 * ⟪u₁.val, u₁.val⟫_ℝ = hillForm L Q u₁ u₁ := by
      simpa only [u₁, AddCircle.PeriodicH.val_toLower] using h1
    rw [← h1', real_inner_self_eq_norm_sq]
  have hform_w₁ : hillForm L Q w₁ w₁ = hillEigenvalue L Q 0 := by
    dsimp [w₁]
    rw [hillForm_smul_left, hillForm_smul_right, hform_u₁]
    have hc : c * ‖u₁.val‖ = 1 := inv_mul_cancel₀ hnorm_pos.ne'
    calc
      c * (c * (hillEigenvalue L Q 0 * ‖u₁.val‖ ^ 2)) =
          hillEigenvalue L Q 0 * (c * ‖u₁.val‖) ^ 2 := by ring
      _ = hillEigenvalue L Q 0 := by rw [hc, one_pow, mul_one]
  let v : AddCircle.PeriodicH L 1 := w₁.abs L
  have hv_norm : ‖v.val‖ = 1 := (AddCircle.PeriodicH.norm_val_abs L w₁).trans hw₁_norm
  have hv_form_eq : hillForm L Q v v = hillEigenvalue L Q 0 := by
    have hlow := hillEigenvalue_le_hillForm_of_orthogonal L Q 0 v
      (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
    rw [hv_norm, one_pow, mul_one] at hlow
    exact le_antisymm ((hillForm_abs_le L Q w₁).trans_eq hform_w₁) hlow
  let B : AddCircle.PeriodicH L 1 → AddCircle.PeriodicH L 1 → ℝ :=
    fun a b ↦ hillForm L Q a b - hillEigenvalue L Q 0 * ⟪a.val, b.val⟫_ℝ
  have hweak : ∀ w : AddCircle.PeriodicH L 1,
      hillForm L Q v w = ⟪hillEigenvalue L Q 0 • v.val, w.val⟫_ℝ := fun w ↦ by
    have hB_vw : B v w = 0 := quad_min_eq_zero B (fun _ ↦ True) (fun _ _ ↦ trivial)
      (fun _ _ _ ↦ trivial)
      (fun a b c ↦ by dsimp [B]; rw [hillForm_add_left, inner_add_left]; ring)
      (fun a b c ↦ by dsimp [B]; rw [hillForm_add_right, inner_add_right]; ring)
      (fun r a b ↦ by
        dsimp [B]; rw [hillForm_smul_left, inner_smul_left, RCLike.conj_to_real]; ring)
      (fun r a b ↦ by
        dsimp [B]; rw [hillForm_smul_right, inner_smul_right]; ring)
      (fun a b ↦ by dsimp [B]; rw [hillForm_symm, real_inner_comm])
      (fun a _ ↦ by
        dsimp [B]; rw [real_inner_self_eq_norm_sq]
        linarith [hillEigenvalue_le_hillForm_of_orthogonal L Q 0 a
          (fun j hj ↦ (Nat.not_lt_zero j hj).elim)])
      trivial (by
        dsimp [B]; rw [real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hv_form_eq, sub_self])
      trivial
    dsimp [B] at hB_vw; rw [inner_smul_left, RCLike.conj_to_real]; linarith
  obtain ⟨u₂, hu₂_val, hu₂_op⟩ :=
    contDiff_two_of_forall_hillForm_eq L Q v (hillEigenvalue L Q 0 • v.val) hweak
  let Q_s : ℝ → ℝ := fun t : ℝ ↦ Q (t : AddCircle L) - hillEigenvalue L Q 0
  have hQs : Continuous Q_s := (Q.continuous.comp (AddCircle.continuous_mk' L)).sub continuous_const
  have hpQs : Function.Periodic Q_s L := fun t ↦ by simp [Q_s]
  have hop0 : hillOp L (AddCircle.liftContinuous L hQs hpQs) u₂ = 0 := by
    have hQl : AddCircle.liftContinuous L hQs hpQs =
        Q - ContinuousMap.const (AddCircle L) (hillEigenvalue L Q 0) := by
      ext z; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
      simp [AddCircle.liftContinuous_coe, Q_s]
    rw [hQl, hillOp_apply]
    have hmul : AddCircle.mulContL2 L
        (Q - ContinuousMap.const (AddCircle L) (hillEigenvalue L Q 0)) u₂.val =
        AddCircle.mulContL2 L Q u₂.val - hillEigenvalue L Q 0 • u₂.val := by
      apply Lp.ext
      filter_upwards [AddCircle.coeFn_mulContL2 L _ u₂.val,
        AddCircle.coeFn_mulContL2 L Q u₂.val,
        Lp.coeFn_sub (AddCircle.mulContL2 L Q u₂.val) (hillEigenvalue L Q 0 • u₂.val),
        Lp.coeFn_smul (hillEigenvalue L Q 0) u₂.val] with z h1 h2 h3 h4
      rw [h1, h3, Pi.sub_apply, h2, h4, Pi.smul_apply, smul_eq_mul, sub_apply,
        ContinuousMap.const_apply]; ring
    have heq2 : -(u₂.deriv 2) + AddCircle.mulContL2 L Q u₂.val =
        hillEigenvalue L Q 0 • u₂.val := by
      rw [← hillOp_apply, hu₂_op, hu₂_val]
    rw [hmul, ← sub_eq_zero.2 heq2]; abel
  have hsol : IsHillSol Q_s (fun t : ℝ ↦ u₂.toContinuousMap L (by decide) t) :=
    (hillOp_eq_zero_iff_isHillSol L hQs hpQs u₂).1 hop0
  have hu₂_toLower : AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) u₂ = v :=
    AddCircle.PeriodicH.val_injective (by simpa using hu₂_val)
  have hu₂_cmap : ∀ z : AddCircle L,
      u₂.toContinuousMap L (by decide) z = c * |u.toContinuousMap L (by decide) z| := fun z ↦ by
    rw [← AddCircle.PeriodicH.toContinuousMap_toLower L (by decide : 1 ≤ 2) le_rfl u₂,
      hu₂_toLower]
    dsimp [v]
    rw [AddCircle.PeriodicH.toContinuousMap_abs]
    have h2 : w₁.toContinuousMap L le_rfl z = c * u.toContinuousMap L (by decide) z := by
      change (c • u₁).toContinuousMap L le_rfl z = _
      rw [map_smul, smul_apply, smul_eq_mul,
        AddCircle.PeriodicH.toContinuousMap_toLower]
    rw [h2, abs_mul, abs_of_pos (inv_pos.2 hnorm_pos)]
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  let f : ℝ → ℝ := fun t : ℝ ↦ u₂.toContinuousMap L (by decide) t
  have hft₀ : f t₀ = 0 := by dsimp [f]; rw [hu₂_cmap, hx0, abs_zero, mul_zero]
  have hmin : IsLocalMin f t₀ := Filter.Eventually.of_forall fun t ↦ by
    change f t₀ ≤ f t
    rw [hft₀]; dsimp [f]; rw [hu₂_cmap]
    exact mul_nonneg (inv_nonneg.2 hnorm_pos.le) (abs_nonneg _)
  have hf_zero : ∀ t : ℝ, f t = 0 := fun t ↦ hsol.eq_zero_of_init_zero hQs hft₀ hmin.deriv_eq_zero t
  have hu_cmap0 : u.toContinuousMap L (by decide) = 0 := by
    ext z; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hft := hf_zero t; dsimp [f] at hft; rw [hu₂_cmap] at hft
    exact (mul_eq_zero.1 hft).resolve_left (inv_ne_zero hnorm_pos.ne') |> abs_eq_zero.1
  exact hu_ne (AddCircle.PeriodicH.toContinuousMap_injective L (by decide)
    (hu_cmap0.trans (map_zero _).symm))

/-- **Nonvanishing of the ground state**: the continuous representative of the `0`-th periodic
Hill eigenfunction `hillEigenfunction L Q 0` vanishes nowhere on `AddCircle L`. -/
theorem hillEigenfunction_zero_ne_zero (x : AddCircle L) :
    (hillEigenfunction L Q 0).toContinuousMap L (by decide) x ≠ 0 := by
  refine ground_eigenspace_ne_zero L Q (hillEigenfunction L Q 0) ?_
    (hillOp_hillEigenfunction L Q 0) x
  intro h0
  have hn : ‖(hillEigenfunction L Q 0).val‖ = 1 := (orthonormal_hillEigenfunction L Q).1 0
  rw [h0, AddCircle.PeriodicH.val_zero, norm_zero] at hn; norm_num at hn

/-- **Simplicity of the ground state eigenvalue**: `hillEigenvalue L Q 0 < hillEigenvalue L Q 1`. -/
theorem hillEigenvalue_zero_lt_one :
    hillEigenvalue L Q 0 < hillEigenvalue L Q 1 := by
  refine lt_of_le_of_ne (monotone_hillEigenvalue L Q (Nat.zero_le 1)) fun heq ↦ ?_
  let e₀ := hillEigenfunction L Q 0
  let e₁ := hillEigenfunction L Q 1
  have he₀_0 : e₀.toContinuousMap L (by decide) 0 ≠ 0 := hillEigenfunction_zero_ne_zero L Q 0
  let c : ℝ := e₁.toContinuousMap L (by decide) 0 / e₀.toContinuousMap L (by decide) 0
  let w : AddCircle.PeriodicH L 2 := e₁ - c • e₀
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hval : e₁.val = c • e₀.val := sub_eq_zero.1 (congrArg AddCircle.PeriodicH.val hw0)
    have horth : ⟪e₁.val, e₀.val⟫_ℝ = 0 := (orthonormal_hillEigenfunction L Q).2 Nat.one_ne_zero
    rw [hval, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      (orthonormal_hillEigenfunction L Q).1 0, one_pow, mul_one] at horth
    have hn1 : ‖e₁.val‖ = 1 := (orthonormal_hillEigenfunction L Q).1 1
    rw [hval, horth, zero_smul, norm_zero] at hn1; norm_num at hn1
  have hw_eig : hillOp L Q w = hillEigenvalue L Q 0 • w.val := by
    dsimp [w]; rw [map_sub, map_smul, hillOp_hillEigenfunction, hillOp_hillEigenfunction, ← heq]
    change hillEigenvalue L Q 0 • e₁.val - c • (hillEigenvalue L Q 0 • e₀.val) =
      hillEigenvalue L Q 0 • (e₁.val - c • e₀.val)
    rw [smul_sub, smul_smul, mul_comm c, ← smul_smul]
  have hw_zero : w.toContinuousMap L (by decide) 0 = 0 := by
    dsimp [w, c]; rw [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, div_mul_cancel₀ _ he₀_0, sub_self]
  exact ground_eigenspace_ne_zero L Q w hw_ne hw_eig 0 hw_zero

end GroundState

/-! ### 2. Two-zero periodic kernel dichotomy -/

section TwoZeros

private theorem nonpos_of_eigenvalue_zero_le (L : ℝ) [hL : Fact (0 < L)]
    (Q : C(AddCircle L, ℝ)) (hpos : 0 ≤ hillEigenvalue L Q 0) (v : AddCircle.PeriodicH L 1) :
    0 ≤ hillForm L Q v v :=
  le_trans (mul_nonneg hpos (sq_nonneg _))
    (hillEigenvalue_le_hillForm_of_orthogonal L Q 0 v fun j hj ↦ (Nat.not_lt_zero j hj).elim)

private theorem hillForm_eq_zero_of_all_nonneg_self (L : ℝ) [hL : Fact (0 < L)]
    (Q : C(AddCircle L, ℝ)) (hnn : ∀ w : AddCircle.PeriodicH L 1, 0 ≤ hillForm L Q w w)
    (v : AddCircle.PeriodicH L 1) (hv0 : hillForm L Q v v = 0)
    (w : AddCircle.PeriodicH L 1) : hillForm L Q v w = 0 :=
  quad_min_eq_zero (hillForm L Q) (fun _ ↦ True) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (hillForm_add_left L Q) (hillForm_add_right L Q) (hillForm_smul_left L Q)
    (hillForm_smul_right L Q) (hillForm_symm L Q) (fun a _ ↦ hnn a) trivial hv0 trivial

/-- Quadratic form `hillForm` evaluated on a zero-boundary glued function `periodicGlue`. -/
theorem hillForm_periodicGlue_eq {L : ℝ} [hL : Fact (0 < L)] {Q_r : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L) {a b : ℝ} (hab : a < b)
    (habL : b - a ≤ L) {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) (hga : g a = 0) (hgb : g b = 0) :
    let u := AddCircle.PeriodicH.periodicGlue L hab habL hg_cont hg'_cont hg_deriv hga hgb
    hillForm L (AddCircle.liftContinuous L hQr hpQr) u u =
      ∫ x in a..b, (g' x ^ 2 + Q_r x * g x ^ 2) := by
  intro u
  let Q := AddCircle.liftContinuous L hQr hpQr
  rw [hillForm_apply, real_inner_self_eq_norm_sq, AddCircle.PeriodicH.norm_sq_deriv_periodicGlue]
  have hpot : ⟪AddCircle.mulContL2 L Q u.val, u.val⟫_ℝ = ∫ x in a..b, Q_r x * g x ^ 2 := by
    rw [L2.inner_def]
    have hae : (fun x : AddCircle L ↦ ⟪AddCircle.mulContL2 L Q u.val x, u.val x⟫_ℝ) =ᵐ[volume]
        fun x : AddCircle L ↦ Q x * (u.toContinuousMap L le_rfl x) ^ 2 := by
      filter_upwards [AddCircle.coeFn_mulContL2 L Q u.val, periodicH_coeFn_ae L u] with x h1 h2
      rw [h1, RCLike.inner_apply, conj_trivial, h2]
      ring
    rw [integral_congr_ae hae, ← AddCircle.intervalIntegral_preimage L a]
    have hbL : b ≤ a + L := by linarith
    have hcongr : ∫ x in a..(a + L),
        Q (x : AddCircle L) * (u.toContinuousMap L le_rfl (x : AddCircle L)) ^ 2 =
        ∫ x in a..(a + L), if x ≤ b then Q_r x * g x ^ 2 else 0 := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [Set.uIoc_of_le (le_add_of_nonneg_right hL.out.le)] at hx
      dsimp [Q]
      rw [AddCircle.liftContinuous_coe]
      by_cases hxb : x ≤ b
      · have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hxb⟩
        rw [AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hab habL hg_cont hg'_cont
          hg_deriv hga hgb hxIcc, ite_eq_left_iff.2 fun h ↦ absurd hxb h]
      · have hzero : u.toContinuousMap L le_rfl (x : AddCircle L) = 0 := by
          rcases eq_or_lt_of_le hx.2 with rfl | hxlt
          · have haL : ((a + L : ℝ) : AddCircle L) = (a : AddCircle L) := by simp
            rw [haL, AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hab habL hg_cont
              hg'_cont hg_deriv hga hgb ⟨le_rfl, hab.le⟩, hga]
          · exact AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hab habL hg_cont
              hg'_cont hg_deriv hga hgb ⟨lt_of_not_ge hxb, hxlt⟩
        simp [hxb, hzero]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ b then Q_r x * g x ^ 2 else 0)
        volume a b :=
      ((hQr.continuousOn.mul (hg_cont.pow 2)).intervalIntegrable_of_Icc hab.le).congr
        fun x hx ↦ by rw [Set.uIoc_of_le hab.le] at hx; simp [hx.2]
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ if x ≤ b then Q_r x * g x ^ 2 else 0)
        volume b (a + L) :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr
        fun x hx ↦ by rw [Set.uIoc_of_le hbL] at hx; simp [not_le.2 hx.1]
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hi1 : (∫ x in a..b, if x ≤ b then Q_r x * g x ^ 2 else 0) =
        ∫ x in a..b, Q_r x * g x ^ 2 :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Set.uIoc_of_le hab.le] at hx; simp [hx.2])
    have hi2 : (∫ x in b..(a + L), if x ≤ b then Q_r x * g x ^ 2 else 0) = 0 := by
      rw [← intervalIntegral.integral_zero (a := b) (b := a + L) (μ := volume) (E := ℝ)]
      exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Set.uIoc_of_le hbL] at hx; simp [not_le.2 hx.1])
    rw [hi1, hi2, add_zero]
  rw [hpot, ← intervalIntegral.integral_add (f := fun x ↦ g' x ^ 2) (g := fun x ↦ Q_r x * g x ^ 2)
    ((hg'_cont.pow 2).intervalIntegrable_of_Icc hab.le)
    ((hQr.continuousOn.mul (hg_cont.pow 2)).intervalIntegrable_of_Icc hab.le)]

private theorem isHillSol_differentiable {Q_r p : ℝ → ℝ} (hp : IsHillSol Q_r p) :
    Differentiable ℝ p :=
  ((isHillSol_iff _ _).1 hp).1.differentiable (by norm_num)

private theorem periodicH_deriv_toLower {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) {j : ℕ} (hj : j ≤ m₁) (u : AddCircle.PeriodicH L m₂) :
    (AddCircle.PeriodicH.toLower L h u).deriv j = u.deriv j := by
  apply AddCircle.realL2ToCircleSobolev0_injective L
  ext n
  rw [AddCircle.PeriodicH.deriv_of_le hj, AddCircle.PeriodicH.deriv_of_le (hj.trans h),
    AddCircle.coeff_realL2ToCircleSobolev0_periodicIterDeriv,
    AddCircle.coeff_realL2ToCircleSobolev0_periodicIterDeriv,
    AddCircle.PeriodicH.val_toLower]

private theorem hillForm_sum_left {L : ℝ} [hL : Fact (0 < L)] (Q : C(AddCircle L, ℝ))
    {ι : Type*} (s : Finset ι) (f : ι → AddCircle.PeriodicH L 1) (v : AddCircle.PeriodicH L 1) :
    hillForm L Q (∑ i ∈ s, f i) v = ∑ i ∈ s, hillForm L Q (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hillForm_add_left, ih, Finset.sum_insert ha]

private theorem hillForm_sum_right {L : ℝ} [hL : Fact (0 < L)] (Q : C(AddCircle L, ℝ))
    {ι : Type*} (u : AddCircle.PeriodicH L 1) (s : Finset ι) (f : ι → AddCircle.PeriodicH L 1) :
    hillForm L Q u (∑ i ∈ s, f i) = ∑ i ∈ s, hillForm L Q u (f i) := by
  rw [hillForm_symm, hillForm_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ hillForm_symm L Q _ _

/-- For a classical solution `p` of `-u'' + Q_r u = 0` vanishing at `a` and `b`,
`∫ x in a..b, (deriv p x ^ 2 + Q_r x * p x ^ 2) = 0`. -/
theorem integral_deriv_sq_add_mul_sq_eq_zero_of_isHillSol
    {Q_r p : ℝ → ℝ} (hp : IsHillSol Q_r p) (a b : ℝ)
    (hpa : p a = 0) (hpb : p b = 0) :
    ∫ x in a..b, (deriv p x ^ 2 + Q_r x * p x ^ 2) = 0 := by
  have hp_diff : Differentiable ℝ p := isHillSol_differentiable hp
  have hdp_diff : Differentiable ℝ (deriv p) := by
    have h1 := ((isHillSol_iff _ _).1 hp).1.differentiable_iteratedDeriv 1 (by norm_num)
    have hfun : iteratedDeriv 1 p = deriv p := iteratedDeriv_one
    rwa [hfun] at h1
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ p t * deriv p t) (deriv p x ^ 2 + Q_r x * p x ^ 2) x := by
    intro x _
    have h1 := (hp_diff x).hasDerivAt.mul (hdp_diff x).hasDerivAt
    have hdd : deriv (deriv p) x = Q_r x * p x := by
      have heq := ((isHillSol_iff _ _).1 hp).2 x
      rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
      linarith
    rw [hdd] at h1
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun x ↦ deriv p x ^ 2 + Q_r x * p x ^ 2) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    have hcont_dp : Continuous (deriv p) := hdp_diff.continuous
    have hcont_ddp : Continuous (deriv (deriv p)) := by
      have h2 := ((isHillSol_iff _ _).1 hp).1.continuous_iteratedDeriv 2 le_rfl
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2
    have hfun : (fun x ↦ deriv p x ^ 2 + Q_r x * p x ^ 2) =
        fun x ↦ deriv p x ^ 2 + deriv (deriv p) x * p x := by
      ext x
      have heq := ((isHillSol_iff _ _).1 hp).2 x
      rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
      have hdd : deriv (deriv p) x = Q_r x * p x := by linarith
      rw [hdd]; ring
    rw [hfun]
    exact (hcont_dp.pow 2).add (hcont_ddp.mul hp_diff.continuous)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hpa, hpb, zero_mul, zero_mul,
    sub_zero]

/-- If an `L`-periodic classical solution `p` of `-u'' + Q_r u = 0` has two simple zeros in
`[0, L)`, then the Morse index `hillNegIndex L Q` is at least `1`. -/
theorem one_le_hillNegIndex_of_two_zeros {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a}) :
    1 ≤ hillNegIndex L (AddCircle.liftContinuous L hQr hpQr) := by
  let Q := AddCircle.liftContinuous L hQr hpQr
  have hsturm := sturm_separation_two_zeros hL.out hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros
  have hp_pos : ∀ x ∈ Set.Ioo 0 a, 0 < p x := hsturm.1
  have hpa : p a = 0 := by
    have hmem : a ∈ ({0, a} : Set ℝ) := Or.inr rfl
    rw [← hzeros] at hmem
    exact hmem.2
  have hp_cd := ((isHillSol_iff _ _).1 hp).1
  have hp_cont : Continuous p := hp_cd.continuous
  have hdp_cont : Continuous (deriv p) := by
    simpa [iteratedDeriv_one] using hp_cd.continuous_iteratedDeriv 1 (by norm_num)
  let u₁ : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.periodicGlue L ha0
    (by linarith : a - 0 ≤ L) hp_cont.continuousOn hdp_cont.continuousOn
    (fun x _ ↦ ((isHillSol_differentiable hp) x).hasDerivAt) hp0 hpa
  have hu₁_form : hillForm L Q u₁ u₁ = 0 := by
    dsimp [u₁, Q]
    rw [hillForm_periodicGlue_eq hQr hpQr ha0 (by linarith) hp_cont.continuousOn
      hdp_cont.continuousOn (fun x _ ↦ ((isHillSol_differentiable hp) x).hasDerivAt) hp0 hpa,
      integral_deriv_sq_add_mul_sq_eq_zero_of_isHillSol hp 0 a hp0 hpa]
  by_contra hlt
  have hidx0 : hillNegIndex L Q = 0 := by
    have hlt' : ¬ 1 ≤ hillNegIndex L Q := hlt
    omega
  have hlam0_nn : 0 ≤ hillEigenvalue L Q 0 := by
    by_contra hneg
    push Not at hneg
    have h0 : 0 < hillNegIndex L Q := (hillEigenvalue_lt_zero_iff L Q 0).1 hneg
    omega
  have hnn : ∀ w : AddCircle.PeriodicH L 1, 0 ≤ hillForm L Q w w :=
    nonpos_of_eigenvalue_zero_le L Q hlam0_nn
  have hweak : ∀ w : AddCircle.PeriodicH L 1, hillForm L Q u₁ w = ⟪(0 : Lp ℝ 2 volume), w.val⟫_ℝ :=
    fun w ↦ by
      rw [inner_zero_left]
      exact hillForm_eq_zero_of_all_nonneg_self L Q hnn u₁ hu₁_form w
  obtain ⟨u₂, hu₂_val, hu₂_op⟩ := contDiff_two_of_forall_hillForm_eq L Q u₁ 0 hweak
  have hu₂_sol : IsHillSol Q_r (fun x : ℝ ↦ u₂.toContinuousMap L (by decide) x) :=
    (hillOp_eq_zero_iff_isHillSol L hQr hpQr u₂).1 hu₂_op
  have hu₂_toLower : AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) u₂ = u₁ :=
    AddCircle.PeriodicH.val_injective (by simpa using hu₂_val)
  have hu₂_eq_u₁ : ∀ x : ℝ,
      u₂.toContinuousMap L (by decide) (x : AddCircle L) =
        u₁.toContinuousMap L le_rfl (x : AddCircle L) := fun x ↦ by
    rw [← hu₂_toLower, AddCircle.PeriodicH.toContinuousMap_toLower]
  let m : ℝ := (a + L) / 2
  have hm_mem : m ∈ Set.Ioo a (0 + L) := by dsimp [m]; exact ⟨by linarith, by linarith⟩
  have hu₂_vanish : ∀ x ∈ Set.Ioo a (0 + L),
      u₂.toContinuousMap L (by decide) (x : AddCircle L) = 0 := fun x hx ↦ by
    rw [hu₂_eq_u₁]
    exact AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L ha0
      (by linarith) hp_cont.continuousOn hdp_cont.continuousOn
      (fun y _ ↦ ((isHillSol_differentiable hp) y).hasDerivAt) hp0 hpa hx
  have hu₂_m0 : u₂.toContinuousMap L (by decide) (m : AddCircle L) = 0 := hu₂_vanish m hm_mem
  have hdu₂_m0 : deriv (fun x : ℝ ↦ u₂.toContinuousMap L (by decide) (x : AddCircle L)) m = 0 := by
    have hev : (fun x : ℝ ↦ u₂.toContinuousMap L (by decide) (x : AddCircle L)) =ᶠ[𝓝 m]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hm_mem.1 hm_mem.2) hu₂_vanish
    rw [hev.deriv_eq, deriv_const]
  have hu₂_zero : ∀ x : ℝ, u₂.toContinuousMap L (by decide) (x : AddCircle L) = 0 :=
    fun x ↦ hu₂_sol.eq_zero_of_init_zero hQr hu₂_m0 hdu₂_m0 x
  let p₀ : ℝ := (0 + a) / 2
  have hp₀_Icc : p₀ ∈ Set.Icc 0 a := ⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩
  have hp₀_Ioo : p₀ ∈ Set.Ioo 0 a := ⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩
  have h1 := hu₂_zero p₀
  rw [hu₂_eq_u₁ p₀, AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L ha0
    (by linarith) hp_cont.continuousOn hdp_cont.continuousOn
    (fun y _ ↦ ((isHillSol_differentiable hp) y).hasDerivAt) hp0 hpa hp₀_Icc] at h1
  exact absurd h1 (hp_pos p₀ hp₀_Ioo).ne'

/-- Integral formula for `hillForm` evaluated on a `C²` `L`-periodic function. -/
theorem hillForm_ofContDiffTwo {L : ℝ} [hL : Fact (0 < L)] {Q_r : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hper : Function.Periodic u L) :
    let uH1 := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
      (AddCircle.PeriodicH.ofContDiffTwo L hu hper)
    hillForm L (AddCircle.liftContinuous L hQr hpQr) uH1 uH1 =
      ∫ x in (0 : ℝ)..L, (_root_.deriv u x ^ 2 + Q_r x * u x ^ 2) := by
  intro uH1
  have hd_cont : Continuous (_root_.deriv u) := by
    simpa [iteratedDeriv_one] using hu.continuous_iteratedDeriv 1 (by norm_num)
  have hd_per : Function.Periodic (_root_.deriv u) L := fun x ↦ by
    simpa [deriv_comp_add_const] using congrFun (congrArg _root_.deriv (funext hper)) x
  have hv : uH1.val = AddCircle.liftRealL2 L hu.continuous hper := by
    dsimp [uH1]; rw [AddCircle.PeriodicH.val_toLower, AddCircle.PeriodicH.val_ofContDiffTwo]
  have hd : uH1.deriv 1 = AddCircle.liftRealL2 L hd_cont hd_per := by
    dsimp [uH1]; rw [periodicH_deriv_toLower (by decide : 1 ≤ 2) le_rfl,
      AddCircle.PeriodicH.deriv_one_ofContDiffTwo]
  exact (hillForm_eq_integral_of_lifts L hQr hpQr hu.continuous hper hd_cont hd_per
    hu.continuous hper hd_cont hd_per hv hd hv hd).trans
    (intervalIntegral.integral_congr fun x _ ↦ by ring)

/-- Approximation of `v ∈ H¹_per` vanishing at `0` and `a` by smooth `L`-periodic functions
vanishing at `0` and `a`, yielding `0 ≤ hillForm L Q v v`. -/
private theorem hillForm_nonneg_of_vanish_two {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a})
    (v : AddCircle.PeriodicH L 1)
    (hv0 : v.toContinuousMap L le_rfl (0 : AddCircle L) = 0)
    (hva : v.toContinuousMap L le_rfl (a : AddCircle L) = 0) :
    0 ≤ hillForm L (AddCircle.liftContinuous L hQr hpQr) v v := by
  let Q := AddCircle.liftContinuous L hQr hpQr
  have hsturm := sturm_separation_two_zeros hL.out hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros
  have hp_pos_0a : ∀ x ∈ Set.Ioo 0 a, 0 < p x := hsturm.1
  have hp_neg_aL : ∀ x ∈ Set.Ioo a L, p x < 0 := hsturm.2.2.1
  have hp_cd := ((isHillSol_iff _ _).1 hp).1
  have hpeq : ∀ x : ℝ, -iteratedDeriv 2 p x + Q_r x * p x = 0 := ((isHillSol_iff _ _).1 hp).2
  have hsub_nn : ∀ (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (hper : Function.Periodic u L),
      u 0 = 0 → u a = 0 →
      0 ≤ hillForm L Q (AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
        (AddCircle.PeriodicH.ofContDiffTwo L hu hper))
        (AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
          (AddCircle.PeriodicH.ofContDiffTwo L hu hper)) := fun u hu hper hu0 hua ↦ by
    have huL : u L = 0 := by simpa [hu0] using hper 0
    have hd_cont : Continuous (_root_.deriv u) := by
      simpa [iteratedDeriv_one] using hu.continuous_iteratedDeriv 1 (by norm_num)
    have hint : ∀ α β : ℝ, IntervalIntegrable
        (fun x ↦ _root_.deriv u x ^ 2 + Q_r x * u x ^ 2) volume α β := fun α β ↦
      ((hd_cont.pow 2).add (hQr.mul (hu.continuous.pow 2))).intervalIntegrable α β
    have hpic1 := (picone_nonneg_and_rigidity ha0 hQr.continuousOn hp_cd
      (fun x _ ↦ hpeq x) (fun x hx ↦ (hp_pos_0a x hx).ne') (hu.of_le (by norm_num)) hu0 hua).1
    have hpic2 := (picone_nonneg_and_rigidity haL hQr.continuousOn hp_cd
      (fun x _ ↦ hpeq x) (fun x hx ↦ (hp_neg_aL x hx).ne) (hu.of_le (by norm_num)) hua huL).1
    change 0 ≤ hillForm L (AddCircle.liftContinuous L hQr hpQr) _ _
    rw [hillForm_ofContDiffTwo hQr hpQr hu hper,
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a L)]
    exact add_nonneg hpic1 hpic2
  let ω : ℝ := 2 * Real.pi / L
  let α : ℝ := ω * a
  have hα_pos : 0 < α := mul_pos (div_pos (mul_pos zero_lt_two Real.pi_pos) hL.out) ha0
  have hα_lt : α < 2 * Real.pi := by
    have : a / L < 1 := (div_lt_one hL.out).2 haL
    calc
      ω * a = 2 * Real.pi * (a / L) := by dsimp [ω]; ring
      _ < 2 * Real.pi * 1 := mul_lt_mul_of_pos_left this (mul_pos zero_lt_two Real.pi_pos)
      _ = 2 * Real.pi := mul_one _
  have hcos_ne_one : Real.cos α < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one α) fun hcos1 ↦ ?_
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff α).1 hcos1
    have hk_eq : (k : ℝ) = α / (2 * Real.pi) :=
      (eq_div_iff (mul_pos zero_lt_two Real.pi_pos).ne').2 (by linarith)
    have hk0 : (0 : ℤ) < k :=
      (Int.cast_pos (R := ℝ)).1 (hk_eq ▸ div_pos hα_pos (mul_pos zero_lt_two Real.pi_pos))
    have hk1 : k < 1 := (Int.cast_lt (R := ℝ)).1 (by
      rw [Int.cast_one, hk_eq]; exact (div_lt_one (mul_pos zero_lt_two Real.pi_pos)).2 hα_lt)
    omega
  let denom_c : ℝ := 1 - Real.cos α
  have hdenom_pos : 0 < denom_c := sub_pos.2 hcos_ne_one
  let η₀ : ℝ → ℝ := fun x ↦ (Real.cos (ω * x) - Real.cos α) / denom_c
  let η₁ : ℝ → ℝ := fun x ↦ (1 - Real.cos (ω * x)) / denom_c
  have hη₀_cd : ContDiff ℝ 2 η₀ :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _
  have hη₁_cd : ContDiff ℝ 2 η₁ :=
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _
  have hper_cos : Function.Periodic (fun x : ℝ ↦ Real.cos (ω * x)) L := fun x ↦ by
    have hmul : ω * (x + L) = ω * x + 2 * Real.pi := by dsimp [ω]; field_simp [hL.out.ne']
    change Real.cos (ω * (x + L)) = Real.cos (ω * x); rw [hmul, Real.cos_add_two_pi]
  have hη₀_per : Function.Periodic η₀ L := fun x ↦ by simp [η₀, hper_cos x]
  have hη₁_per : Function.Periodic η₁ L := fun x ↦ by simp [η₁, hper_cos x]
  have hη₀_0 : η₀ 0 = 1 := by simp [η₀, denom_c, div_self hdenom_pos.ne']
  have hη₀_a : η₀ a = 0 := by simp [η₀, α]
  have hη₁_0 : η₁ 0 = 0 := by simp [η₁]
  have hη₁_a : η₁ a = 1 := by simp [η₁, α, denom_c, div_self hdenom_pos.ne']
  let ξ₀ : AddCircle.PeriodicH L 2 := AddCircle.PeriodicH.ofContDiffTwo L hη₀_cd hη₀_per
  let ξ₁ : AddCircle.PeriodicH L 2 := AddCircle.PeriodicH.ofContDiffTwo L hη₁_cd hη₁_per
  let ξ₀_1 : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.toLower L (by decide) ξ₀
  let ξ₁_1 : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.toLower L (by decide) ξ₁
  let coeff : ℕ → ℝ := fun n ↦ ⟪v.val, (hillEigenfunction L Q n).val⟫_ℝ
  let eigenH1 : ℕ → AddCircle.PeriodicH L 1 :=
    fun n ↦ AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q n)
  let s : ℕ → AddCircle.PeriodicH L 1 := fun N ↦ ∑ n ∈ Finset.range N, coeff n • eigenH1 n
  have hs_val : ∀ N : ℕ,
      (s N).val = ∑ n ∈ Finset.range N, coeff n • (hillEigenfunction L Q n).val := fun N ↦ by
    rw [← AddCircle.PeriodicH.toL2_apply L (s N)]
    exact (map_sum (AddCircle.PeriodicH.toL2 L 1)
      (fun n ↦ coeff n • eigenH1 n) (Finset.range N)).trans
      (Finset.sum_congr rfl fun n _ ↦ by
        rw [AddCircle.PeriodicH.toL2_apply, AddCircle.PeriodicH.val_smul,
          AddCircle.PeriodicH.val_toLower])
  have hs_L2_tendsto : Tendsto (fun N : ℕ ↦ (s N).val) atTop (𝓝 v.val) := by
    have hhas := (hillEigenbasis L Q).hasSum_repr v.val
    have hsum : (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (hillEigenbasis L Q).repr v.val n • (hillEigenbasis L Q) n) = fun N ↦ (s N).val := by
      funext N; rw [hs_val N]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [(hillEigenbasis L Q).repr_apply_apply, hillEigenbasis_apply, real_inner_comm]
    rw [← hsum]; exact hhas.tendsto_sum_nat
  have hs_form_diff : ∀ N : ℕ, hillForm L Q (v - s N) (v - s N) =
      hillForm L Q v v - ∑ n ∈ Finset.range N, hillEigenvalue L Q n * coeff n ^ 2 := fun N ↦ by
    have hv_s : hillForm L Q v (s N) =
        ∑ n ∈ Finset.range N, hillEigenvalue L Q n * coeff n ^ 2 := by
      dsimp [s]; rw [hillForm_sum_right]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hillForm_smul_right, hillForm_symm]
      dsimp only [eigenH1]; rw [hillForm_hillEigenfunction_right, real_inner_comm]; ring
    have hs_s : hillForm L Q (s N) (s N) =
        ∑ n ∈ Finset.range N, hillEigenvalue L Q n * coeff n ^ 2 := by
      dsimp [s]; rw [hillForm_sum_left]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hillForm_smul_left, hillForm_sum_right, Finset.sum_eq_single m]
      · rw [hillForm_smul_right]; dsimp only [eigenH1]
        rw [hillForm_hillEigenfunction_right, AddCircle.PeriodicH.val_toLower,
          real_inner_self_eq_norm_sq, (orthonormal_hillEigenfunction L Q).1 m, one_pow, mul_one]
        ring
      · intro n _ hnm
        rw [hillForm_smul_right]; dsimp only [eigenH1]
        rw [hillForm_hillEigenfunction_right, AddCircle.PeriodicH.val_toLower,
          (orthonormal_hillEigenfunction L Q).2 (Ne.symm hnm), mul_zero, mul_zero]
      · intro hm'; exact absurd hm hm'
    rw [hillForm_sub_left, hillForm_sub_right, hillForm_sub_right, hillForm_symm L Q (s N) v,
      hv_s, hs_s]; ring
  have hts := hillForm_eq_tsum L Q v
  have hs_form_tendsto : Tendsto (fun N : ℕ ↦ hillForm L Q (v - s N) (v - s N)) atTop (𝓝 0) := by
    have hts2 : hillForm L Q v v = ∑' n : ℕ, hillEigenvalue L Q n * coeff n ^ 2 := hts.2
    have hsub := (tendsto_const_nhds (x := hillForm L Q v v)).sub hts.1.hasSum.tendsto_sum_nat
    rw [← hts2, sub_self] at hsub
    exact hsub.congr fun N ↦ (hs_form_diff N).symm
  have hs_norm_sq_le : ∀ w : AddCircle.PeriodicH L 1,
      ‖w‖ ^ 2 ≤ hillForm L Q w w + (‖Q‖ + 1) * ‖w.val‖ ^ 2 := fun w ↦ by
    have hnorm : ‖w‖ ^ 2 = ‖w.val‖ ^ 2 + ‖w.deriv 1‖ ^ 2 := by
      rw [AddCircle.PeriodicH.norm_sq_eq]; simp [Finset.Icc_self]
    have hform : hillForm L Q w w = ‖w.deriv 1‖ ^ 2 + ⟪AddCircle.mulContL2 L Q w.val, w.val⟫_ℝ := by
      rw [hillForm_apply, real_inner_self_eq_norm_sq]
    have hcs : |⟪AddCircle.mulContL2 L Q w.val, w.val⟫_ℝ| ≤ ‖Q‖ * ‖w.val‖ ^ 2 := by
      calc
        |⟪AddCircle.mulContL2 L Q w.val, w.val⟫_ℝ| ≤
            ‖AddCircle.mulContL2 L Q w.val‖ * ‖w.val‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖Q‖ * ‖w.val‖) * ‖w.val‖ :=
            mul_le_mul_of_nonneg_right (AddCircle.norm_mulContL2_apply_le L Q w.val) (norm_nonneg _)
        _ = ‖Q‖ * ‖w.val‖ ^ 2 := by ring
    linarith [neg_abs_le ⟪AddCircle.mulContL2 L Q w.val, w.val⟫_ℝ]
  have hs_tendsto : Tendsto s atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hval_lim : Tendsto (fun N : ℕ ↦ ‖(v - s N).val‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hs_L2_tendsto).congr fun N ↦ by
        rw [AddCircle.PeriodicH.val_sub, norm_sub_rev]
    have hrhs : Tendsto (fun N : ℕ ↦
        hillForm L Q (v - s N) (v - s N) + (‖Q‖ + 1) * ‖(v - s N).val‖ ^ 2) atTop (𝓝 0) := by
      simpa using hs_form_tendsto.add (tendsto_const_nhds.mul (hval_lim.pow 2))
    have hsq_lim : Tendsto (fun N : ℕ ↦ ‖s N - v‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun N ↦ by rw [norm_sub_rev]; exact hs_norm_sq_le (v - s N)) hrhs
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0 |>.comp hsq_lim).congr fun N ↦
      Real.sqrt_sq (norm_nonneg _)
  have hs_eval_lim : ∀ z : AddCircle L,
      Tendsto (fun N : ℕ ↦ (s N).toContinuousMap L le_rfl z) atTop
        (𝓝 (v.toContinuousMap L le_rfl z)) := fun z ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ N : ℕ, ‖(s N).toContinuousMap L le_rfl z - v.toContinuousMap L le_rfl z‖ ≤
        ‖(AddCircle.PeriodicH.toContinuousMap L le_rfl) (s N - v)‖ := fun N ↦ by
      rw [← sub_apply, ← map_sub]
      exact ContinuousMap.norm_coe_le_norm _ z
    have hmap_lim : Tendsto (fun N : ℕ ↦
        ‖(AddCircle.PeriodicH.toContinuousMap L le_rfl) (s N - v)‖) atTop (𝓝 0) := by
      simpa using ((AddCircle.PeriodicH.toContinuousMap L le_rfl).continuous.tendsto 0 |>.comp
        (tendsto_sub_nhds_zero_iff.2 hs_tendsto)).norm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hmap_lim
  let c₀ : ℕ → ℝ := fun N ↦ (s N).toContinuousMap L le_rfl (0 : AddCircle L)
  let c₁ : ℕ → ℝ := fun N ↦ (s N).toContinuousMap L le_rfl (a : AddCircle L)
  have hc₀_lim : Tendsto c₀ atTop (𝓝 0) := by simpa [c₀, hv0] using hs_eval_lim 0
  have hc₁_lim : Tendsto c₁ atTop (𝓝 0) := by simpa [c₁, hva] using hs_eval_lim (a : AddCircle L)
  let t : ℕ → AddCircle.PeriodicH L 1 := fun N ↦ s N - c₀ N • ξ₀_1 - c₁ N • ξ₁_1
  have ht_lim : Tendsto t atTop (𝓝 v) := by
    simpa [t] using (hs_tendsto.sub (hc₀_lim.smul_const ξ₀_1)).sub (hc₁_lim.smul_const ξ₁_1)
  have ht_nn : ∀ N : ℕ, 0 ≤ hillForm L Q (t N) (t N) := fun N ↦ by
    let s₂ : AddCircle.PeriodicH L 2 := ∑ n ∈ Finset.range N, coeff n • hillEigenfunction L Q n
    let u₂ : AddCircle.PeriodicH L 2 := s₂ - c₀ N • ξ₀ - c₁ N • ξ₁
    have ht_eq : t N = AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) u₂ := by
      dsimp [t, u₂, s₂, s, eigenH1, ξ₀_1, ξ₁_1]
      rw [map_sub, map_sub, map_smul, map_smul, map_sum]
      exact congrArg (· - _ - _) (Finset.sum_congr rfl fun n _ ↦ by rw [map_smul])
    let u_fn : ℝ → ℝ := fun x ↦ u₂.toContinuousMap L (by decide) x
    have hu_cd : ContDiff ℝ 2 u_fn := by
      have hfn : u_fn = fun x : ℝ ↦
          (∑ n ∈ Finset.range N,
            coeff n * (hillEigenfunction L Q n).toContinuousMap L (by decide) x) -
            c₀ N * η₀ x - c₁ N * η₁ x := by
        ext x; dsimp [u_fn, u₂, s₂]
        rw [map_sub, map_sub, map_smul, map_smul, map_sum, sub_apply,
          sub_apply, smul_apply, smul_apply, FunLike.coe_sum]
        simp only [Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
        rw [AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hη₀_cd hη₀_per x,
          AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hη₁_cd hη₁_per x]
      rw [hfn]
      exact ((ContDiff.sum fun n _ ↦ contDiff_const.mul
        ((isHillSol_iff _ _).1 (isHillSol_hillEigenfunction L Q n)).1).sub
        (contDiff_const.mul hη₀_cd)).sub (contDiff_const.mul hη₁_cd)
    have hu_per : Function.Periodic u_fn L :=
      AddCircle.PeriodicH.periodic_toContinuousMap_coe L u₂ (by decide)
    have ht_val : ∀ x : ℝ, u_fn x = (t N).toContinuousMap L le_rfl (x : AddCircle L) := fun x ↦ by
      dsimp [u_fn]
      rw [← AddCircle.PeriodicH.toContinuousMap_toLower L (by decide : 1 ≤ 2) le_rfl u₂, ← ht_eq]
    have hξ₀_0 : ξ₀.toContinuousMap L (by decide) (0 : AddCircle L) = η₀ 0 := by
      rw [← AddCircle.coe_zero L]
      exact AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hη₀_cd hη₀_per 0
    have hξ₁_0 : ξ₁.toContinuousMap L (by decide) (0 : AddCircle L) = η₁ 0 := by
      rw [← AddCircle.coe_zero L]
      exact AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hη₁_cd hη₁_per 0
    have hξ₀_a : ξ₀.toContinuousMap L (by decide) (a : AddCircle L) = η₀ a :=
      AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hη₀_cd hη₀_per a
    have hξ₁_a : ξ₁.toContinuousMap L (by decide) (a : AddCircle L) = η₁ a :=
      AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hη₁_cd hη₁_per a
    have hu_0 : u_fn 0 = 0 := by
      rw [ht_val 0]; dsimp [t, ξ₀_1, ξ₁_1]
      rw [map_sub, map_sub, map_smul, map_smul, sub_apply, sub_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        AddCircle.PeriodicH.toContinuousMap_toLower, AddCircle.PeriodicH.toContinuousMap_toLower,
        hξ₀_0, hξ₁_0, hη₀_0, hη₁_0]
      dsimp [c₀]; ring
    have hu_a : u_fn a = 0 := by
      rw [ht_val a]; dsimp [t, ξ₀_1, ξ₁_1]
      rw [map_sub, map_sub, map_smul, map_smul, sub_apply, sub_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        AddCircle.PeriodicH.toContinuousMap_toLower, AddCircle.PeriodicH.toContinuousMap_toLower,
        hξ₀_a, hξ₁_a, hη₀_a, hη₁_a]
      dsimp [c₁]; ring
    have hu₂_eq : AddCircle.PeriodicH.ofContDiffTwo L hu_cd hu_per = u₂ := by
      apply AddCircle.PeriodicH.toContinuousMap_injective L (by decide)
      ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo]
    rw [ht_eq, ← hu₂_eq]
    exact hsub_nn u_fn hu_cd hu_per hu_0 hu_a
  have ht_form_lim :
      Tendsto (fun N : ℕ ↦ hillForm L Q (t N) (t N)) atTop (𝓝 (hillForm L Q v v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_le : ∀ N : ℕ, ‖hillForm L Q (t N) (t N) - hillForm L Q v v‖ ≤
        max 1 ‖Q‖ * ‖t N - v‖ * (‖t N‖ + ‖v‖) := fun N ↦ by
      have heq : hillForm L Q (t N) (t N) - hillForm L Q v v =
          hillForm L Q (t N - v) (t N) + hillForm L Q v (t N - v) := by
        rw [hillForm_sub_left L Q (t N) v (t N), hillForm_sub_right L Q v (t N) v,
          hillForm_symm L Q v (t N)]
        ring
      rw [heq, Real.norm_eq_abs]
      calc
        |hillForm L Q (t N - v) (t N) + hillForm L Q v (t N - v)| ≤
            |hillForm L Q (t N - v) (t N)| + |hillForm L Q v (t N - v)| := abs_add_le _ _
        _ ≤ max 1 ‖Q‖ * ‖t N - v‖ * ‖t N‖ + max 1 ‖Q‖ * ‖v‖ * ‖t N - v‖ :=
            add_le_add (abs_hillForm_le L Q (t N - v) (t N)) (abs_hillForm_le L Q v (t N - v))
        _ = max 1 ‖Q‖ * ‖t N - v‖ * (‖t N‖ + ‖v‖) := by ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le ?_
    simpa using (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 ht_lim)).mul
      (ht_lim.norm.add tendsto_const_nhds)
  exact ge_of_tendsto ht_form_lim (Filter.Eventually.of_forall ht_nn)

/-- If an `L`-periodic classical solution `p` of `-u'' + Q_r u = 0` has two simple zeros in
`[0, L)`, then the Morse index `hillNegIndex L Q` is at most `2`. -/
theorem hillNegIndex_le_two_of_two_zeros {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a}) :
    hillNegIndex L (AddCircle.liftContinuous L hQr hpQr) ≤ 2 := by
  let f : AddCircle.PeriodicH L 1 →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i ↦
        if i = 0 then v.toContinuousMap L le_rfl (0 : AddCircle L)
        else v.toContinuousMap L le_rfl (a : AddCircle L)
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [map_smul, smul_eq_mul] }
  refine hillNegIndex_le_of_nonneg_on_ker L (AddCircle.liftContinuous L hQr hpQr) f fun v hv ↦ ?_
  exact hillForm_nonneg_of_vanish_two hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros v
    (by simpa [f] using congrFun (LinearMap.mem_ker.1 hv) 0)
    (by simpa [f] using congrFun (LinearMap.mem_ker.1 hv) 1)

end TwoZeros

end HillOperator
