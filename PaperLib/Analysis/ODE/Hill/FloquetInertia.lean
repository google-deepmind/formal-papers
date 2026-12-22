/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hill.OscillationBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Neves' Floquet Inertia Theorem and Spectral Benchmarks for Hill Operators

This module establishes Neves' Floquet inertia theorem relating the Morse index and nullity
`(n_-(L_Q), z(L_Q))` of the periodic Hill operator `L_Q u := -u'' + Q u` on `H²_per([0, L])` to
the sign of the Floquet monodromy shift `θ` when `ker(L_Q)` contains a periodic element with two
simple zeros in `[0, L)`, together with a constant-potential spectral benchmark on `[0, 2π]`.

## Main declarations

* **Neves' Floquet inertia theorem**:
  `HillOperator.hillNullity_eq_one_of_floquetShift_ne_zero`,
  `HillOperator.hillNullity_eq_two_of_floquetShift_eq_zero`,
  `HillOperator.floquetInertia_of_pos_shift`,
  `HillOperator.floquetInertia_of_neg_shift`,
  `HillOperator.floquetInertia_of_zero_shift`.
* **Constant-potential benchmark**:
  `HillOperator.benchmark_negOne_twoPi`.

## References

* Giovana Alves, Fábio Natali, *Monotonicity of the period map for the equation
  $-\varphi''+\varphi-\varphi^{k}=0$*, arXiv:2212.07561 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Real Topology

namespace HillOperator

private theorem isHillSol_differentiable {Q_r p : ℝ → ℝ} (hp : IsHillSol Q_r p) :
    Differentiable ℝ p :=
  ((isHillSol_iff _ _).1 hp).1.differentiable (by norm_num)

/-! ### 1. Neves' Floquet inertia theorem -/

section NevesInertia

private theorem hillNullity_eq_of_two_zeros_aux {L : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    let Q := AddCircle.liftContinuous L hQr hpQr
    let yBar := normalizedFloquetSol hQr hp hp_ne hp0
    let hyBar := normalizedFloquetSol_isHillSol hQr hp hp_ne hp0
    let hW : hillWronskian p yBar 0 ≠ 0 := by
      rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero
    let θ := floquetShift hL.out hQr hpQr hp hperp hp_ne hyBar hW
    (θ ≠ 0 → hillNullity L Q = 1) ∧ (θ = 0 → hillNullity L Q = 2) := by
  classical
  intro Q yBar hyBar hW θ
  have hp_cd := ((isHillSol_iff _ _).1 hp).1
  let pH2 : AddCircle.PeriodicH L 2 := AddCircle.PeriodicH.ofContDiffTwo L hp_cd hperp
  have hp_ker : hillOp L Q pH2 = 0 := by
    rw [hillOp_eq_zero_iff_isHillSol L hQr hpQr pH2]
    have hfn : (fun x : ℝ ↦ pH2.toContinuousMap L (by decide) x) = p := by
      ext x; exact AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hp_cd hperp x
    simpa [hfn] using hp
  have hpH2_ne : pH2 ≠ 0 := fun h0 ↦ hp_ne <| by
    ext x
    have h1 := AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hp_cd hperp x
    change pH2.toContinuousMap L (by decide) (x : AddCircle L) = p x at h1
    rw [h0, map_zero, zero_apply] at h1; exact h1.symm
  have h1_le_null : 1 ≤ hillNullity L Q := by
    by_contra hlt
    have h0 : hillNullity L Q = 0 := by omega
    have heig_ne : ∀ n : ℕ, hillEigenvalue L Q n ≠ 0 := fun n h ↦ by
      have := (hillEigenvalue_eq_zero_iff L Q n).1 h; omega
    have horth : ∀ n : ℕ, ⟪(hillEigenbasis L Q) n, pH2.val⟫_ℝ = 0 := fun n ↦ by
      have h1 : ⟪pH2.val, hillOp L Q (hillEigenfunction L Q n)⟫_ℝ = 0 := by
        rw [← inner_hillOp_comm, hp_ker, inner_zero_left]
      rw [hillOp_hillEigenfunction, inner_smul_right, mul_eq_zero] at h1
      rw [hillEigenbasis_apply, real_inner_comm]; exact h1.resolve_left (heig_ne n)
    have hsum := (hillEigenbasis L Q).hasSum_repr pH2.val
    have hzero_seq : (fun n : ℕ ↦
        (hillEigenbasis L Q).repr pH2.val n • (hillEigenbasis L Q) n) = fun _ ↦ 0 := by
      funext n; rw [(hillEigenbasis L Q).repr_apply_apply, horth n, zero_smul]
    have hzero : pH2.val = 0 := hsum.unique (hzero_seq ▸ hasSum_zero)
    exact hpH2_ne (AddCircle.PeriodicH.val_injective hzero)
  constructor
  · intro hθ
    refine le_antisymm ?_ h1_le_null
    by_contra hlt
    have hnull2 : hillNullity L Q = 2 := le_antisymm (hillNullity_le_two L Q) (by omega)
    let a := hillNegIndex L Q
    have ha0_ker : hillOp L Q (hillEigenfunction L Q a) = 0 := by
      rw [hillOp_hillEigenfunction, (hillEigenvalue_eq_zero_iff L Q a).2 ⟨le_rfl, by omega⟩,
        zero_smul]
    have ha1_ker : hillOp L Q (hillEigenfunction L Q (a + 1)) = 0 := by
      rw [hillOp_hillEigenfunction,
        (hillEigenvalue_eq_zero_iff L Q (a + 1)).2 ⟨Nat.le_add_right a 1, by omega⟩, zero_smul]
    let e0 := hillEigenfunction L Q a
    let e1 := hillEigenfunction L Q (a + 1)
    let qH2 : AddCircle.PeriodicH L 2 :=
      if ∀ c : ℝ, e0.val ≠ c • pH2.val then e0 else e1
    have hq_ker : hillOp L Q qH2 = 0 := by
      dsimp [qH2]; split_ifs with h
      · exact ha0_ker
      · exact ha1_ker
    have hq_not : ∀ c : ℝ, qH2.val ≠ c • pH2.val := fun c hqc ↦ by
      dsimp [qH2] at hqc
      split_ifs at hqc with h
      · exact h c hqc
      · push Not at h; obtain ⟨c', hc'⟩ := h
        have hdp : c * c' = 0 := by
          have horth : ⟪e1.val, e0.val⟫_ℝ = 0 := (orthonormal_hillEigenfunction L Q).2 (by omega)
          rw [hqc, hc', inner_smul_left, inner_smul_right, RCLike.conj_to_real] at horth
          have hp2_ne : ‖pH2.val‖ ^ 2 ≠ 0 := pow_ne_zero 2
            (norm_ne_zero_iff.2 fun h0 ↦ hpH2_ne (AddCircle.PeriodicH.val_injective h0))
          rw [real_inner_self_eq_norm_sq, ← mul_assoc] at horth
          exact (mul_eq_zero.1 horth).resolve_right hp2_ne
        have he10 : ‖e1.val‖ = 0 := by
          rcases mul_eq_zero.1 hdp with hc0 | hc'0
          · rw [hqc, hc0, zero_smul, norm_zero]
          · have : ‖e0.val‖ = 0 := by rw [hc', hc'0, zero_smul, norm_zero]
            have hn0 : ‖e0.val‖ = 1 := (orthonormal_hillEigenfunction L Q).1 a
            linarith
        have hn1 : ‖e1.val‖ = 1 := (orthonormal_hillEigenfunction L Q).1 (a + 1)
        linarith
    let q_fn : ℝ → ℝ := fun x ↦ qH2.toContinuousMap L (by decide) x
    have hq_sol : IsHillSol Q_r q_fn := (hillOp_eq_zero_iff_isHillSol L hQr hpQr qH2).1 hq_ker
    have hq_per : Function.Periodic q_fn L :=
      AddCircle.PeriodicH.periodic_toContinuousMap_coe L qH2 (by decide)
    have hy_lin : ∀ c : ℝ, q_fn ≠ fun x ↦ c * p x := fun c hqc ↦ hq_not c <| by
      rw [← AddCircle.PeriodicH.val_smul]
      refine congrArg AddCircle.PeriodicH.val ?_
      apply AddCircle.PeriodicH.toContinuousMap_injective L (by decide)
      ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [map_smul, smul_apply, smul_eq_mul,
        AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo]
      exact congrFun hqc x
    have hdp0 : deriv p 0 ≠ 0 := deriv_zero_ne_zero_of_isHillSol hQr hp hp_ne hp0
    have hy0_ne : yBar 0 ≠ 0 := by
      have hw0 := hillWronskian_normalizedFloquetSol hQr hp hp_ne hp0 0
      rw [hillWronskian_apply, hp0, zero_mul, zero_sub] at hw0
      intro h0'; change normalizedFloquetSol hQr hp hp_ne hp0 0 = 0 at h0'
      rw [h0', mul_zero, neg_zero] at hw0; norm_num at hw0
    let c₂ : ℝ := q_fn 0 / yBar 0
    let c₁ : ℝ := (deriv q_fn 0 - c₂ * deriv yBar 0) / deriv p 0
    have hq_comb : q_fn = fun x ↦ c₁ * p x + c₂ * yBar x := by
      refine hq_sol.eq_of_init_eq hQr ((hp.smul c₁).add (hyBar.smul c₂)) (x₀ := 0)
        (by dsimp [c₂]; rw [hp0, mul_zero, zero_add, div_mul_cancel₀ _ hy0_ne]) ?_
      have hd_comb : deriv (fun x ↦ c₁ * p x + c₂ * yBar x) 0 =
          c₁ * deriv p 0 + c₂ * deriv yBar 0 :=
        (((isHillSol_differentiable hp) 0).hasDerivAt.const_mul c₁ |>.add
          (((isHillSol_differentiable hyBar) 0).hasDerivAt.const_mul c₂)).deriv
      rw [hd_comb]; dsimp [c₁]; rw [div_mul_cancel₀ _ hdp0, sub_add_cancel]
    have hc₂_ne : c₂ ≠ 0 := fun hc2 ↦ hy_lin c₁ <| by
      ext x; simpa [hc2] using congrFun hq_comb x
    have hd_qL : deriv q_fn L = deriv q_fn 0 := by
      have hd := congrFun (congrArg deriv (funext hq_per)) 0
      simpa [deriv_comp_add_const] using hd
    have hdy_L : deriv yBar L = deriv yBar 0 + θ * deriv p 0 := by
      have hfn : (fun x ↦ yBar (x + L)) = fun x ↦ yBar x + θ * p x :=
        funext (floquetShift_spec hL.out hQr hpQr hp hperp hp_ne hyBar hW)
      have hd := congrFun (congrArg deriv hfn) 0
      have hd0 : deriv (fun x ↦ yBar x + θ * p x) 0 = deriv yBar 0 + θ * deriv p 0 :=
        (((isHillSol_differentiable hyBar) 0).hasDerivAt.add
          (((isHillSol_differentiable hp) 0).hasDerivAt.const_mul θ)).deriv
      rw [deriv_comp_add_const, zero_add, hd0] at hd; exact hd
    have hdp_L : deriv p L = deriv p 0 := by
      have hd := congrFun (congrArg deriv (funext hperp)) 0
      simpa [deriv_comp_add_const] using hd
    have hd_comb_0 : deriv q_fn 0 = c₁ * deriv p 0 + c₂ * deriv yBar 0 := by
      rw [hq_comb]
      exact (((isHillSol_differentiable hp) 0).hasDerivAt.const_mul c₁ |>.add
        (((isHillSol_differentiable hyBar) 0).hasDerivAt.const_mul c₂)).deriv
    have hd_comb_L : deriv q_fn L = c₁ * deriv p L + c₂ * deriv yBar L := by
      rw [hq_comb]
      exact (((isHillSol_differentiable hp) L).hasDerivAt.const_mul c₁ |>.add
        (((isHillSol_differentiable hyBar) L).hasDerivAt.const_mul c₂)).deriv
    rw [hdp_L, hdy_L, hd_qL, hd_comb_0] at hd_comb_L
    have hmul0 : c₂ * θ * deriv p 0 = 0 := by linarith
    exact hθ (((mul_eq_zero.1 hmul0).resolve_right hdp0 |> mul_eq_zero.1).resolve_left hc₂_ne)
  · intro hθ0
    have hyBar_per : Function.Periodic yBar L :=
      (floquetShift_eq_zero_iff_periodic hL.out hQr hpQr hp hperp hp_ne hyBar hW).1 hθ0
    have hyBar_cd := ((isHillSol_iff _ _).1 hyBar).1
    let yH2 : AddCircle.PeriodicH L 2 := AddCircle.PeriodicH.ofContDiffTwo L hyBar_cd hyBar_per
    have hy_ker : hillOp L Q yH2 = 0 := by
      rw [hillOp_eq_zero_iff_isHillSol L hQr hpQr yH2]
      have hfn : (fun x : ℝ ↦ yH2.toContinuousMap L (by decide) x) = yBar := by
        ext x; exact AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hyBar_cd hyBar_per x
      simpa [hfn] using hyBar
    let v : Fin 2 → LinearMap.ker (hillOp L Q).toLinearMap := ![⟨pH2, hp_ker⟩, ⟨yH2, hy_ker⟩]
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hfun : ∀ x : ℝ, c 0 * p x + c 1 * yBar x = 0 := fun x ↦ by
        have hval := congrArg (fun z : LinearMap.ker (hillOp L Q).toLinearMap ↦
          z.val.toContinuousMap L (by decide) (x : AddCircle L)) hc
        rw [Fin.sum_univ_two] at hval
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, AddMemClass.coe_add,
          SetLike.val_smul, map_add, map_smul, add_apply, smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, map_zero, zero_apply] at hval
        rwa [AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo,
          AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo] at hval
      have hc1 : c 1 = 0 := by
        have h0 := hfun 0; rw [hp0, mul_zero, zero_add] at h0
        have hy0 : yBar 0 ≠ 0 := by
          have hw0 := hillWronskian_normalizedFloquetSol hQr hp hp_ne hp0 0
          rw [hillWronskian_apply, hp0, zero_mul, zero_sub] at hw0
          intro h0'; change normalizedFloquetSol hQr hp hp_ne hp0 0 = 0 at h0'
          rw [h0', mul_zero, neg_zero] at hw0; norm_num at hw0
        exact (mul_eq_zero.1 h0).resolve_right hy0
      have hc0 : c 0 = 0 := by
        have hfn : (fun x : ℝ ↦ c 0 * p x) = 0 := by ext x; simpa [hc1] using hfun x
        by_contra hc0_ne; apply hp_ne; ext x
        exact (mul_eq_zero.1 (congrFun hfn x)).resolve_left hc0_ne
      fin_cases i <;> assumption
    have hnull_ge : 2 ≤ hillNullity L Q := by
      rw [← finrank_ker_hillOp_eq_hillNullity L Q]
      have : Module.Finite ℝ (LinearMap.ker (hillOp L Q).toLinearMap) :=
        Module.finite_of_finrank_pos (by rw [finrank_ker_hillOp_eq_hillNullity L Q]; omega)
      simpa using hv_li.fintype_card_le_finrank
    exact le_antisymm (hillNullity_le_two L Q) hnull_ge

/-- If the Floquet monodromy shift `θ` is nonzero, the nullity of `L_Q` is `1`. -/
theorem hillNullity_eq_one_of_floquetShift_ne_zero {L : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp_ne : p ≠ 0) (hp0 : p 0 = 0)
    (hθ : floquetShift hL.out hQr hpQr hp hperp hp_ne
      (normalizedFloquetSol_isHillSol hQr hp hp_ne hp0)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) ≠ 0) :
    hillNullity L (AddCircle.liftContinuous L hQr hpQr) = 1 :=
  (hillNullity_eq_of_two_zeros_aux hQr hpQr hp hperp hp_ne hp0).1 hθ

/-- If the Floquet monodromy shift `θ` vanishes, the nullity of `L_Q` is `2`. -/
theorem hillNullity_eq_two_of_floquetShift_eq_zero {L : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp_ne : p ≠ 0) (hp0 : p 0 = 0)
    (hθ : floquetShift hL.out hQr hpQr hp hperp hp_ne
      (normalizedFloquetSol_isHillSol hQr hp hp_ne hp0)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) = 0) :
    hillNullity L (AddCircle.liftContinuous L hQr hpQr) = 2 :=
  (hillNullity_eq_of_two_zeros_aux hQr hpQr hp hperp hp_ne hp0).2 hθ

/-- **Neves' Floquet inertia theorem (positive shift case)**: if `p` has two simple zeros in
`[0, L)` and `θ > 0`, then `hillNegIndex L Q = 2` and `hillNullity L Q = 1`. -/
theorem floquetInertia_of_pos_shift {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a})
    (hθ : let hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0;
      0 < floquetShift hL.out hQr hpQr hp hperp hp_ne
        (normalizedFloquetSol_isHillSol hQr hp hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)) :
    hillNegIndex L (AddCircle.liftContinuous L hQr hpQr) = 2 ∧
      hillNullity L (AddCircle.liftContinuous L hQr hpQr) = 1 := by
  let Q := AddCircle.liftContinuous L hQr hpQr
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0
  have hnull1 : hillNullity L Q = 1 :=
    hillNullity_eq_one_of_floquetShift_ne_zero hQr hpQr hp hperp hp_ne hp0 hθ.ne'
  refine ⟨?_, hnull1⟩
  have h1_le := one_le_hillNegIndex_of_two_zeros hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros
  have hle_2 := hillNegIndex_le_two_of_two_zeros hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros
  change 1 ≤ hillNegIndex L Q at h1_le
  change hillNegIndex L Q ≤ 2 at hle_2
  by_contra hne2
  have hne2' : hillNegIndex L Q ≠ 2 := hne2
  have hidx1 : hillNegIndex L Q = 1 := by omega
  have hlam1_eq : hillEigenvalue L Q 1 = 0 :=
    (hillEigenvalue_eq_zero_iff L Q 1).2 ⟨hidx1.le, by rw [hidx1, hnull1]; omega⟩
  have hge0_of_ortho : ∀ w : AddCircle.PeriodicH L 1,
      ⟪w.val, (hillEigenfunction L Q 0).val⟫_ℝ = 0 → 0 ≤ hillForm L Q w w := fun w hw0 ↦ by
    have h := hillEigenvalue_le_hillForm_of_orthogonal L Q 1 w (fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; exact hw0)
    rwa [hlam1_eq, zero_mul] at h
  let yBar := normalizedFloquetSol hQr hp hp_ne hp0
  have hyBar : IsHillSol Q_r yBar := normalizedFloquetSol_isHillSol hQr hp hp_ne hp0
  have hyBar_cd := ((isHillSol_iff _ _).1 hyBar).1
  have hyBar_cont : Continuous yBar := hyBar_cd.continuous
  have hdyBar_cont : Continuous (deriv yBar) := by
    simpa [iteratedDeriv_one] using hyBar_cd.continuous_iteratedDeriv 1 (by norm_num)
  have hsturm := sturm_separation_two_zeros hL.out hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros
  obtain ⟨z₁, hz₁, z₂, hz₂, hyBarz₁, hyBarz₂, _, hyBar_pos_z₁z₂, hyBar_neg_z₂L,
    _, _, _, hz₃_ex, _⟩ := hsturm.2.2.2.2.2.2
  obtain ⟨z₃, hz₃, hyBarz₃⟩ := hz₃_ex hθ
  have hz₁z₂ : z₁ < z₂ := hz₁.2.trans hz₂.1
  have hz₂z₃ : z₂ < z₃ := hz₂.2.trans hz₃.1
  have hz₁z₃ : z₁ < z₃ := hz₁z₂.trans hz₂z₃
  have hz₁z₂_L : z₂ - z₁ ≤ L := by linarith [hz₁.1, hz₂.2]
  have hz₂z₃_L : z₃ - z₂ ≤ L := by linarith [hz₂.1, hz₃.2]
  have hz₁z₃_L : z₃ - z₁ ≤ L := by linarith [hz₃.2]
  let u₁ : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.periodicGlue L hz₁z₂ hz₁z₂_L
    hyBar_cont.continuousOn hdyBar_cont.continuousOn
    (fun x _ ↦ ((isHillSol_differentiable hyBar) x).hasDerivAt) hyBarz₁ hyBarz₂
  let u₂ : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.periodicGlue L hz₂z₃ hz₂z₃_L
    hyBar_cont.continuousOn hdyBar_cont.continuousOn
    (fun x _ ↦ ((isHillSol_differentiable hyBar) x).hasDerivAt) hyBarz₂ hyBarz₃
  let u₁₂ : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.periodicGlue L hz₁z₃ hz₁z₃_L
    hyBar_cont.continuousOn hdyBar_cont.continuousOn
    (fun x _ ↦ ((isHillSol_differentiable hyBar) x).hasDerivAt) hyBarz₁ hyBarz₃
  have hform_glue : ∀ {α β : ℝ} (hαβ : α < β) (hαβL : β - α ≤ L)
      (hα : yBar α = 0) (hβ : yBar β = 0),
      hillForm L Q (AddCircle.PeriodicH.periodicGlue L hαβ hαβL hyBar_cont.continuousOn
        hdyBar_cont.continuousOn (fun x _ ↦ ((isHillSol_differentiable hyBar) x).hasDerivAt) hα hβ)
        (AddCircle.PeriodicH.periodicGlue L hαβ hαβL hyBar_cont.continuousOn
          hdyBar_cont.continuousOn (fun x _ ↦ ((isHillSol_differentiable hyBar) x).hasDerivAt)
          hα hβ) = 0 := fun hαβ hαβL hα hβ ↦ by
    dsimp [Q]
    rw [hillForm_periodicGlue_eq hQr hpQr hαβ hαβL hyBar_cont.continuousOn hdyBar_cont.continuousOn
      (fun x _ ↦ ((isHillSol_differentiable hyBar) x).hasDerivAt) hα hβ,
      integral_deriv_sq_add_mul_sq_eq_zero_of_isHillSol hyBar _ _ hα hβ]
  have hu₁_form : hillForm L Q u₁ u₁ = 0 := hform_glue hz₁z₂ hz₁z₂_L hyBarz₁ hyBarz₂
  have hu₂_form : hillForm L Q u₂ u₂ = 0 := hform_glue hz₂z₃ hz₂z₃_L hyBarz₂ hyBarz₃
  have hu₁₂_form : hillForm L Q u₁₂ u₁₂ = 0 := hform_glue hz₁z₃ hz₁z₃_L hyBarz₁ hyBarz₃
  have hu₁₂_eq : u₁ + u₂ = u₁₂ := by
    apply AddCircle.PeriodicH.toContinuousMap_injective L le_rfl
    ext z; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    let k : ℤ := ⌊(t - z₁) / L⌋
    let x : ℝ := t - k * L
    have hx_ge : z₁ ≤ x := by
      have hfl := (le_div_iff₀ hL.out).1 (Int.floor_le ((t - z₁) / L))
      dsimp [x, k]; linarith
    have hx_lt : x < z₁ + L := by
      have hfl := (div_lt_iff₀ hL.out).1 (Int.lt_floor_add_one ((t - z₁) / L))
      dsimp [x, k]; linarith
    have hcircle : (t : AddCircle L) = (x : AddCircle L) := by
      have hper : Function.Periodic (fun s : ℝ ↦ (s : AddCircle L)) L := fun s ↦ by simp
      rw [show t = x + (k : ℤ) • L by dsimp [x]; rw [zsmul_eq_mul]; ring]
      exact hper.zsmul k x
    rw [map_add, add_apply, hcircle]
    rcases le_or_gt x z₂ with hxz₂ | hz₂x
    · have hu₂_x : u₂.toContinuousMap L le_rfl (x : AddCircle L) = 0 := by
        rcases eq_or_lt_of_le hxz₂ with rfl | hxz₂_lt
        · rw [AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hz₂z₃ hz₂z₃_L
            hyBar_cont.continuousOn hdyBar_cont.continuousOn
            (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₂ hyBarz₃
            ⟨le_rfl, hz₂z₃.le⟩]; exact hyBarz₂
        · have hxL_eq : ((x : ℝ) : AddCircle L) = ((x + L : ℝ) : AddCircle L) := by simp
          rw [hxL_eq]
          exact AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hz₂z₃ hz₂z₃_L
            hyBar_cont.continuousOn hdyBar_cont.continuousOn
            (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₂ hyBarz₃
            ⟨by linarith [hz₃.2], by linarith⟩
      rw [AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hz₁z₂ hz₁z₂_L
          hyBar_cont.continuousOn hdyBar_cont.continuousOn
          (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₁ hyBarz₂ ⟨hx_ge, hxz₂⟩,
        hu₂_x, add_zero, AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hz₁z₃ hz₁z₃_L
          hyBar_cont.continuousOn hdyBar_cont.continuousOn
          (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₁ hyBarz₃
          ⟨hx_ge, hxz₂.trans hz₂z₃.le⟩]
    · rcases le_or_gt x z₃ with hxz₃ | hz₃x
      · have hu₁_x : u₁.toContinuousMap L le_rfl (x : AddCircle L) = 0 :=
          AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hz₁z₂ hz₁z₂_L
            hyBar_cont.continuousOn hdyBar_cont.continuousOn
            (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₁ hyBarz₂
            ⟨hz₂x, by linarith⟩
        rw [hu₁_x, zero_add, AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hz₂z₃
            hz₂z₃_L hyBar_cont.continuousOn hdyBar_cont.continuousOn
            (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₂ hyBarz₃
            ⟨hz₂x.le, hxz₃⟩,
          AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hz₁z₃ hz₁z₃_L
            hyBar_cont.continuousOn hdyBar_cont.continuousOn
            (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₁ hyBarz₃
            ⟨hx_ge, hxz₃⟩]
      · have hu₁_x : u₁.toContinuousMap L le_rfl (x : AddCircle L) = 0 :=
          AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hz₁z₂ hz₁z₂_L
            hyBar_cont.continuousOn hdyBar_cont.continuousOn
            (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₁ hyBarz₂
            ⟨hz₂z₃.trans hz₃x, hx_lt⟩
        have hu₂_x : u₂.toContinuousMap L le_rfl (x : AddCircle L) = 0 :=
          AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hz₂z₃ hz₂z₃_L
            hyBar_cont.continuousOn hdyBar_cont.continuousOn
            (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₂ hyBarz₃
            ⟨hz₃x, by linarith⟩
        have hu₁₂_x : u₁₂.toContinuousMap L le_rfl (x : AddCircle L) = 0 :=
          AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hz₁z₃ hz₁z₃_L
            hyBar_cont.continuousOn hdyBar_cont.continuousOn
            (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₁ hyBarz₃
            ⟨hz₃x, hx_lt⟩
        rw [hu₁_x, hu₂_x, add_zero, hu₁₂_x]
  have hu₁u₂_form : hillForm L Q u₁ u₂ = 0 := by
    have hsum : hillForm L Q u₁₂ u₁₂ =
        hillForm L Q u₁ u₁ + 2 * hillForm L Q u₁ u₂ + hillForm L Q u₂ u₂ := by
      rw [← hu₁₂_eq, hillForm_add_left, hillForm_add_right, hillForm_add_right,
        hillForm_symm L Q u₂ u₁]; ring
    linarith
  let e₀ := hillEigenfunction L Q 0
  let α₁ : ℝ := ⟪u₁.val, e₀.val⟫_ℝ
  let α₂ : ℝ := ⟪u₂.val, e₀.val⟫_ℝ
  let c₁ : ℝ := if α₁ = 0 ∧ α₂ = 0 then 1 else α₂
  let c₂ : ℝ := if α₁ = 0 ∧ α₂ = 0 then 0 else -α₁
  have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_cases h0 : α₁ = 0 ∧ α₂ = 0
    · left; simp [c₁, h0]
    · rw [not_and_or] at h0; rcases h0 with h1 | h2
      · right; simp [c₂, ite_eq_right_iff.2 (fun h : α₁ = 0 ∧ α₂ = 0 ↦ absurd h.1 h1), h1]
      · left; simp [c₁, ite_eq_right_iff.2 (fun h : α₁ = 0 ∧ α₂ = 0 ↦ absurd h.2 h2), h2]
  let w : AddCircle.PeriodicH L 1 := c₁ • u₁ + c₂ • u₂
  have hw_ortho : ⟪w.val, e₀.val⟫_ℝ = 0 := by
    change ⟪c₁ • u₁.val + c₂ • u₂.val, e₀.val⟫_ℝ = 0
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    by_cases h0 : α₁ = 0 ∧ α₂ = 0
    · simp [c₁, c₂, h0, α₁, α₂]
    · rw [show c₁ = α₂ from ite_eq_right_iff.2 fun h ↦ absurd h h0,
        show c₂ = -α₁ from ite_eq_right_iff.2 fun h ↦ absurd h h0]
      change α₂ * α₁ + (-α₁) * α₂ = 0; ring
  have hw_form : hillForm L Q w w = 0 := by
    dsimp [w]
    rw [hillForm_add_left, hillForm_add_right, hillForm_add_right,
      hillForm_smul_left, hillForm_smul_right, hillForm_smul_left, hillForm_smul_right,
      hillForm_smul_left, hillForm_smul_right, hillForm_smul_left, hillForm_smul_right,
      hillForm_symm L Q u₂ u₁, hu₁_form, hu₂_form, hu₁u₂_form]; ring
  have hweak_ortho : ∀ v : AddCircle.PeriodicH L 1,
      ⟪v.val, e₀.val⟫_ℝ = 0 → hillForm L Q w v = 0 := fun v hv0 ↦
    quad_min_eq_zero (hillForm L Q) (fun a ↦ ⟪a.val, e₀.val⟫_ℝ = 0)
      (fun {a b} ha hb ↦ by rw [AddCircle.PeriodicH.val_add, inner_add_left, ha, hb, add_zero])
      (fun r {a} ha ↦ by
        rw [AddCircle.PeriodicH.val_smul, inner_smul_left, RCLike.conj_to_real, ha, mul_zero])
      (hillForm_add_left L Q) (hillForm_add_right L Q) (hillForm_smul_left L Q)
      (hillForm_smul_right L Q) (hillForm_symm L Q) hge0_of_ortho hw_ortho hw_form hv0
  have hweak_all : ∀ v : AddCircle.PeriodicH L 1,
      hillForm L Q w v = ⟪(0 : Lp ℝ 2 volume), v.val⟫_ℝ := fun v ↦ by
    rw [inner_zero_left]
    let α := ⟪v.val, e₀.val⟫_ℝ
    let e₀₁ : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) e₀
    have hv_ortho : ⟪(v - α • e₀₁).val, e₀.val⟫_ℝ = 0 := by
      rw [AddCircle.PeriodicH.val_sub, AddCircle.PeriodicH.val_smul, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real]
      dsimp [e₀₁]
      rw [AddCircle.PeriodicH.val_toLower, real_inner_self_eq_norm_sq,
        (orthonormal_hillEigenfunction L Q).1 0, one_pow, mul_one, sub_self]
    have h1 := hweak_ortho (v - α • e₀₁) hv_ortho
    have he₀ : hillForm L Q w e₀₁ = 0 := by
      rw [hillForm_symm]
      dsimp [e₀₁]; rw [hillForm_hillEigenfunction_right, real_inner_comm, hw_ortho, mul_zero]
    rw [hillForm_sub_right, hillForm_smul_right, he₀, mul_zero, sub_zero] at h1; exact h1
  obtain ⟨w₂, hw₂_val, hw₂_op⟩ := contDiff_two_of_forall_hillForm_eq L Q w 0 hweak_all
  have hw₂_sol : IsHillSol Q_r (fun x : ℝ ↦ w₂.toContinuousMap L (by decide) x) :=
    (hillOp_eq_zero_iff_isHillSol L hQr hpQr w₂).1 hw₂_op
  have hw₂_eq_w : ∀ x : ℝ,
      w₂.toContinuousMap L (by decide) (x : AddCircle L) =
        w.toContinuousMap L le_rfl (x : AddCircle L) := fun x ↦ by
    have h1 : AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) w₂ = w :=
      AddCircle.PeriodicH.val_injective (by simpa using hw₂_val)
    rw [← h1, AddCircle.PeriodicH.toContinuousMap_toLower]
  let m : ℝ := (z₃ + (z₁ + L)) / 2
  have hm_mem : m ∈ Set.Ioo z₃ (z₁ + L) := by
    dsimp [m]; exact ⟨by linarith [hz₃.2], by linarith [hz₃.2]⟩
  have hw₂_vanish : ∀ x ∈ Set.Ioo z₃ (z₁ + L),
      w₂.toContinuousMap L (by decide) (x : AddCircle L) = 0 := fun x hx ↦ by
    rw [hw₂_eq_w]; dsimp [w]
    rw [map_add, map_smul, map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul]
    have hu₁_0 : u₁.toContinuousMap L le_rfl (x : AddCircle L) = 0 :=
      AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hz₁z₂ hz₁z₂_L
        hyBar_cont.continuousOn hdyBar_cont.continuousOn
        (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₁ hyBarz₂
        ⟨hz₂z₃.trans hx.1, hx.2⟩
    have hu₂_0 : u₂.toContinuousMap L le_rfl (x : AddCircle L) = 0 :=
      AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hz₂z₃ hz₂z₃_L
        hyBar_cont.continuousOn hdyBar_cont.continuousOn
        (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₂ hyBarz₃
        ⟨hx.1, by linarith [hx.2, hz₁z₂]⟩
    rw [hu₁_0, hu₂_0, mul_zero, mul_zero, add_zero]
  have hdw₂_m0 : deriv (fun x : ℝ ↦ w₂.toContinuousMap L (by decide) (x : AddCircle L)) m = 0 := by
    have hev : (fun x : ℝ ↦ w₂.toContinuousMap L (by decide) (x : AddCircle L)) =ᶠ[𝓝 m]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hm_mem.1 hm_mem.2) hw₂_vanish
    rw [hev.deriv_eq, deriv_const]
  have hw₂_zero : ∀ x : ℝ, w₂.toContinuousMap L (by decide) (x : AddCircle L) = 0 :=
    fun x ↦ hw₂_sol.eq_zero_of_init_zero hQr (hw₂_vanish m hm_mem) hdw₂_m0 x
  let p₁ : ℝ := (z₁ + z₂) / 2
  have hp₁_oo : p₁ ∈ Set.Ioo z₁ z₂ := ⟨by dsimp [p₁]; linarith, by dsimp [p₁]; linarith⟩
  let p₂ : ℝ := (z₂ + L) / 2
  have hp₂_z2L : p₂ ∈ Set.Ioc z₂ L :=
    ⟨by dsimp [p₂]; linarith [hz₂.2], by dsimp [p₂]; linarith [hz₂.2]⟩
  have hc₁0 : c₁ = 0 := by
    have h1 := hw₂_zero p₁
    rw [hw₂_eq_w] at h1; dsimp [w] at h1
    rw [map_add, map_smul, map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul] at h1
    have hu₁_p₁ : u₁.toContinuousMap L le_rfl (p₁ : AddCircle L) = yBar p₁ :=
      AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hz₁z₂ hz₁z₂_L
        hyBar_cont.continuousOn hdyBar_cont.continuousOn
        (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₁ hyBarz₂
        ⟨hp₁_oo.1.le, hp₁_oo.2.le⟩
    have hu₂_p₁ : u₂.toContinuousMap L le_rfl (p₁ : AddCircle L) = 0 := by
      have hp₁L : ((p₁ : ℝ) : AddCircle L) = ((p₁ + L : ℝ) : AddCircle L) := by simp
      rw [hp₁L]
      exact AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Ioo L hz₂z₃ hz₂z₃_L
        hyBar_cont.continuousOn hdyBar_cont.continuousOn
        (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₂ hyBarz₃
        ⟨by linarith [hz₃.2, hp₁_oo.1], by linarith [hp₁_oo.2]⟩
    rw [hu₁_p₁, hu₂_p₁, mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right (hyBar_pos_z₁z₂ p₁ hp₁_oo).ne'
  have hc₂0 : c₂ = 0 := by
    have h2 := hw₂_zero p₂
    rw [hw₂_eq_w] at h2; dsimp [w] at h2
    rw [map_add, map_smul, map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, hc₁0, zero_mul, zero_add] at h2
    have hu₂_p₂ : u₂.toContinuousMap L le_rfl (p₂ : AddCircle L) = yBar p₂ :=
      AddCircle.PeriodicH.toContinuousMap_periodicGlue_of_mem_Icc L hz₂z₃ hz₂z₃_L
        hyBar_cont.continuousOn hdyBar_cont.continuousOn
        (fun y _ ↦ ((isHillSol_differentiable hyBar) y).hasDerivAt) hyBarz₂ hyBarz₃
        ⟨hp₂_z2L.1.le, hp₂_z2L.2.trans hz₃.1.le⟩
    rw [hu₂_p₂] at h2
    exact (mul_eq_zero.1 h2).resolve_right (hyBar_neg_z₂L p₂ hp₂_z2L).ne
  rcases hc_ne with hc1 | hc2
  · exact hc1 hc₁0
  · exact hc2 hc₂0

private theorem neg_index_neg_or_zero_shift {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a})
    (hθ : let hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0;
      floquetShift hL.out hQr hpQr hp hperp hp_ne
        (normalizedFloquetSol_isHillSol hQr hp hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) ≤ 0) :
    hillNegIndex L (AddCircle.liftContinuous L hQr hpQr) = 1 := by
  let Q := AddCircle.liftContinuous L hQr hpQr
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0
  have h1_le := one_le_hillNegIndex_of_two_zeros hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros
  have hle_2 := hillNegIndex_le_two_of_two_zeros hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros
  change 1 ≤ hillNegIndex L Q at h1_le
  change hillNegIndex L Q ≤ 2 at hle_2
  by_contra hne1
  have hne1' : hillNegIndex L Q ≠ 1 := hne1
  have hidx2 : hillNegIndex L Q = 2 := by omega
  let yBar := normalizedFloquetSol hQr hp hp_ne hp0
  have hyBar : IsHillSol Q_r yBar := normalizedFloquetSol_isHillSol hQr hp hp_ne hp0
  let hW : hillWronskian p yBar 0 ≠ 0 := by
    rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero
  let θ := floquetShift hL.out hQr hpQr hp hperp hp_ne hyBar hW
  change θ ≤ 0 at hθ
  have hyBar_cd := ((isHillSol_iff _ _).1 hyBar).1
  have hyBar_cont : Continuous yBar := hyBar_cd.continuous
  have hp_cd := ((isHillSol_iff _ _).1 hp).1
  have hsturm := sturm_separation_two_zeros hL.out hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros
  have hp_neg_aL : ∀ x ∈ Set.Ioo a L, p x < 0 := hsturm.2.2.1
  have hp_pos_LaL : ∀ x ∈ Set.Ioo L (a + L), 0 < p x := hsturm.2.2.2.2.2.1
  obtain ⟨z₁, hz₁, z₂, hz₂, _, hyBarz₂, hyBar_neg_0z₁, hyBar_pos_z₁z₂, hyBar_neg_z₂L,
    _, hyBar_z₁L, _, _, hyBar_neg_theta⟩ := hsturm.2.2.2.2.2.2
  have hpz₂_neg : p z₂ < 0 := hp_neg_aL z₂ hz₂
  have hpz₂_ne : p z₂ ≠ 0 := hpz₂_neg.ne
  have hspec : ∀ x, yBar (x + L) = yBar x + θ * p x :=
    floquetShift_spec hL.out hQr hpQr hp hperp hp_ne hyBar hW
  have hyBar_neg_Lz₁L : ∀ x ∈ Set.Ioo z₂ (z₁ + L), yBar x < 0 := by
    rcases eq_or_lt_of_le hθ with hθ0 | hθ_neg
    · intro x hx; rcases le_or_gt x L with hxL | _
      · exact hyBar_neg_z₂L x ⟨hx.1, hxL⟩
      · have hyx : yBar x = yBar (x - L) := by
          have h := hspec (x - L)
          change yBar (x - L + L) = yBar (x - L) + θ * p (x - L) at h
          rw [sub_add_cancel, hθ0, zero_mul, add_zero] at h; exact h
        rw [hyx]; exact hyBar_neg_0z₁ (x - L) ⟨by linarith, by linarith [hx.2]⟩
    · intro x hx; exact hyBar_neg_theta hθ_neg x ⟨hx.1, hx.2.le⟩
  have hW_all : ∀ x, hillWronskian p yBar x = 1 :=
    hillWronskian_normalizedFloquetSol hQr hp hp_ne hp0
  have hp_aL : p (a + L) = 0 := by
    have hmem : a ∈ ({0, a} : Set ℝ) := Or.inr rfl; rw [← hzeros] at hmem
    simpa [hmem.2] using hperp a
  have hdp_aL : deriv p (a + L) < 0 := by
    have hd := congrFun (congrArg deriv (funext hperp)) a
    rw [deriv_comp_add_const] at hd; linarith [hsturm.2.1]
  have hyBar_aL_pos : 0 < yBar (a + L) := by
    have hWa := hW_all (a + L); rw [hillWronskian_apply, hp_aL, zero_mul, zero_sub] at hWa
    nlinarith
  have hz₁L_lt_aL : z₁ + L < a + L := by linarith [hz₁.2]
  have haL_lt_z₂L : a + L < z₂ + L := by linarith [hz₂.1]
  have hz₂_lt_z₁L : z₂ < z₁ + L := by linarith [hz₁.1, hz₂.2]
  have hzstar_ex : ∃ zstar ∈ Set.Ioo z₂ (z₂ + L),
      yBar zstar = 0 ∧ (∀ x ∈ Set.Ioo z₂ zstar, yBar x ≠ 0) ∧
        (∀ x ∈ Set.Ioo zstar (z₂ + L), yBar x ≠ 0) := by
    rcases eq_or_lt_of_le hθ with hθ0 | hθ_neg
    · have hyBar_pos_z₁Lz₂L : ∀ x ∈ Set.Ioo (z₁ + L) (z₂ + L), 0 < yBar x := fun x hx ↦ by
        have hyx : yBar x = yBar (x - L) := by
          have h := hspec (x - L)
          change yBar (x - L + L) = yBar (x - L) + θ * p (x - L) at h
          rw [sub_add_cancel, hθ0, zero_mul, add_zero] at h; exact h
        rw [hyx]; exact hyBar_pos_z₁z₂ (x - L) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨z₁ + L, ⟨hz₂_lt_z₁L, by linarith [hz₁.2, hz₂.2]⟩, ?_,
        fun x hx ↦ (hyBar_neg_Lz₁L x hx).ne, fun x hx ↦ (hyBar_pos_z₁Lz₂L x hx).ne'⟩
      have h := hyBar_z₁L; change yBar (z₁ + L) = θ * p z₁ at h; rw [h, hθ0, zero_mul]
    · have hyBar_z₁L_neg : yBar (z₁ + L) < 0 :=
        hyBar_neg_theta hθ_neg (z₁ + L) ⟨hz₂_lt_z₁L, le_rfl⟩
      obtain ⟨zstar, hzstar_mem, hzstar_eq⟩ :=
        intermediate_value_Icc hz₁L_lt_aL.le hyBar_cont.continuousOn
          ⟨hyBar_z₁L_neg.le, hyBar_aL_pos.le⟩
      have hzstar : zstar ∈ Set.Ioo (z₁ + L) (a + L) :=
        ⟨lt_of_le_of_ne hzstar_mem.1 (fun heq ↦ by rw [← heq] at hzstar_eq; linarith),
         lt_of_le_of_ne hzstar_mem.2 (fun heq ↦ by rw [heq] at hzstar_eq; linarith)⟩
      have hmono : ∀ {α β : ℝ}, (∀ x ∈ Set.Ioo α β, p x ≠ 0) →
          StrictMonoOn (fun x ↦ yBar x / p x) (Set.Ioo α β) := fun {α β} hpne ↦ by
        refine strictMonoOn_of_deriv_pos (convex_Ioo α β) (fun x hx ↦
          (hyBar_cont.continuousAt.div hp_cd.continuous.continuousAt
            (hpne x hx)).continuousWithinAt) (fun x hx ↦ ?_)
        rw [interior_Ioo] at hx; have hpx := hpne x hx
        have hd := (isHillSol_differentiable hyBar x).hasDerivAt.div
          (isHillSol_differentiable hp x).hasDerivAt hpx
        change HasDerivAt (fun t ↦ yBar t / p t) _ x at hd
        change 0 < deriv (fun t ↦ yBar t / p t) x
        rw [hd.deriv]
        have hnum : deriv yBar x * p x - yBar x * deriv p x = 1 := by
          have hw := hW_all x; rw [hillWronskian_apply] at hw; linarith
        rw [hnum]; exact div_pos zero_lt_one (sq_pos_of_ne_zero hpx)
      have hmono_LaL := hmono (fun x hx ↦ (hp_pos_LaL x hx).ne')
      have hzstar_LaL : zstar ∈ Set.Ioo L (a + L) :=
        ⟨(by linarith [hz₁.1] : L < z₁ + L).trans hzstar.1, hzstar.2⟩
      have hp_neg_aLz₂L : ∀ x ∈ Set.Ioo (a + L) (z₂ + L), p x < 0 := fun x hx ↦ by
        have hpx : p x = p (x - L) := by simpa [sub_add_cancel] using hperp (x - L)
        rw [hpx]
        exact hp_neg_aL (x - L)
          ⟨by linarith [hx.1], (by linarith [hx.2] : x - L < z₂).trans hz₂.2⟩
      have hmono_aLz₂L := hmono (fun x hx ↦ (hp_neg_aLz₂L x hx).ne)
      have hyBar_z₂L_pos : 0 < yBar (z₂ + L) := by
        change yBar z₂ = 0 at hyBarz₂
        rw [hspec z₂, hyBarz₂, zero_add]; exact mul_pos_of_neg_of_neg hθ_neg hpz₂_neg
      have hyBar_pos_zstar_z₂L : ∀ x ∈ Set.Ioo zstar (z₂ + L), 0 < yBar x := fun x hx ↦ by
        rcases lt_trichotomy x (a + L) with hxaL | rfl | haLx
        · have hx_LaL : x ∈ Set.Ioo L (a + L) := ⟨hzstar_LaL.1.trans hx.1, hxaL⟩
          have hdiv : 0 < yBar x / p x := by
            simpa [hzstar_eq] using hmono_LaL hzstar_LaL hx_LaL hx.1
          exact (div_pos_iff.1 hdiv).resolve_right
            (fun h ↦ not_lt.2 h.2.le (hp_pos_LaL x hx_LaL)) |>.1
        · exact hyBar_aL_pos
        · have hx_aLz₂L : x ∈ Set.Ioo (a + L) (z₂ + L) := ⟨haLx, hx.2⟩
          by_contra hxle; push Not at hxle
          have hdiv_x : 0 ≤ yBar x / p x :=
            div_nonneg_of_nonpos hxle (hp_neg_aLz₂L x hx_aLz₂L).le
          let m := (x + (z₂ + L)) / 2
          have hxm : x < m := by dsimp [m]; linarith [hx.2]
          have hlim_neg : ∀ᶠ t in 𝓝[<] (z₂ + L), yBar t / p t < 0 := by
            have hp_z₂L : p (z₂ + L) = p z₂ := hperp z₂
            have hpt : Tendsto (fun t ↦ yBar t / p t) (𝓝[<] (z₂ + L))
                (𝓝 (yBar (z₂ + L) / p (z₂ + L))) :=
              (hyBar_cont.continuousAt.div hp_cd.continuous.continuousAt
                (by rw [hp_z₂L]; exact hpz₂_ne)).tendsto.mono_left nhdsWithin_le_nhds
            exact hpt.eventually (Iio_mem_nhds
              (by rw [hp_z₂L]; exact div_neg_of_pos_of_neg hyBar_z₂L_pos hpz₂_neg))
          obtain ⟨t, ht_neg, ht_mem⟩ := (hlim_neg.and
            (Ioo_mem_nhdsLT (by dsimp [m]; linarith [hx.2] : m < z₂ + L))).exists
          have ht_aLz₂L : t ∈ Set.Ioo (a + L) (z₂ + L) :=
            ⟨(by dsimp [m]; linarith [haLx, hx.2] : a + L < m).trans ht_mem.1, ht_mem.2⟩
          have hlt := hmono_aLz₂L hx_aLz₂L ht_aLz₂L (hxm.trans ht_mem.1)
          exact absurd hlt (not_lt.2 (ht_neg.le.trans hdiv_x))
      have hyBar_neg_z₂_zstar : ∀ x ∈ Set.Ioo z₂ zstar, yBar x < 0 := fun x hx ↦ by
        rcases le_or_gt x (z₁ + L) with hxz₁L | hz₁Lx
        · exact hyBar_neg_theta hθ_neg x ⟨hx.1, hxz₁L⟩
        · have hx_LaL : x ∈ Set.Ioo L (a + L) :=
            ⟨by linarith [hz₁.1, hz₁Lx], hx.2.trans hzstar.2⟩
          have hdiv : yBar x / p x < 0 := by
            simpa [hzstar_eq] using hmono_LaL hx_LaL hzstar_LaL hx.2
          exact (div_neg_iff.1 hdiv).resolve_left
            (fun h ↦ not_lt.2 h.2.le (hp_pos_LaL x hx_LaL)) |>.1
      refine ⟨zstar, ⟨hz₂_lt_z₁L.trans hzstar.1, hzstar.2.trans haL_lt_z₂L⟩, hzstar_eq,
        fun x hx ↦ (hyBar_neg_z₂_zstar x hx).ne, fun x hx ↦ (hyBar_pos_zstar_z₂L x hx).ne'⟩
  obtain ⟨zstar, hzstar_mem, _, hyBar_ne1, hyBar_ne2⟩ := hzstar_ex
  let e₀ := hillEigenfunction L Q 0
  let e₁ := hillEigenfunction L Q 1
  let e₀_fn : ℝ → ℝ := fun x ↦ e₀.toContinuousMap L (by decide) x
  let e₁_fn : ℝ → ℝ := fun x ↦ e₁.toContinuousMap L (by decide) x
  let A₀ : ℝ := p zstar * e₀_fn z₂ - p z₂ * e₀_fn zstar
  let A₁ : ℝ := p zstar * e₁_fn z₂ - p z₂ * e₁_fn zstar
  let c₀ : ℝ := if A₀ = 0 ∧ A₁ = 0 then 1 else A₁
  let c₁ : ℝ := if A₀ = 0 ∧ A₁ = 0 then 0 else -A₀
  have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
    by_cases h0 : A₀ = 0 ∧ A₁ = 0
    · left; simp [c₀, h0]
    · rw [not_and_or] at h0; rcases h0 with h1 | h2
      · right; simp [c₁, ite_eq_right_iff.2 (fun h : A₀ = 0 ∧ A₁ = 0 ↦ absurd h.1 h1), h1]
      · left; simp [c₀, ite_eq_right_iff.2 (fun h : A₀ = 0 ∧ A₁ = 0 ↦ absurd h.2 h2), h2]
  let uH2 : AddCircle.PeriodicH L 2 := c₀ • e₀ + c₁ • e₁
  let u : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) uH2
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hu_val0 : c₀ • e₀.val + c₁ • e₁.val = 0 := by
      simpa [u, uH2] using congrArg AddCircle.PeriodicH.val hu0
    have hc0_0 : c₀ = 0 := by
      have h := congrArg (fun z : Lp ℝ 2 (volume : Measure (AddCircle L)) ↦ ⟪z, e₀.val⟫_ℝ) hu_val0
      rw [inner_zero_left, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        (orthonormal_hillEigenfunction L Q).1 0, (orthonormal_hillEigenfunction L Q).2 one_ne_zero]
        at h
      simpa using h
    have hc1_0 : c₁ = 0 := by
      have h := congrArg (fun z : Lp ℝ 2 (volume : Measure (AddCircle L)) ↦ ⟪z, e₁.val⟫_ℝ) hu_val0
      rw [inner_zero_left, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        (orthonormal_hillEigenfunction L Q).1 1, (orthonormal_hillEigenfunction L Q).2 zero_ne_one]
        at h
      simpa using h
    rcases hc_ne with hc0 | hc1 <;> [exact hc0 hc0_0; exact hc1 hc1_0]
  have hu_span : u ∈ Submodule.span ℝ (Set.range fun j : Fin (hillNegIndex L Q) ↦
      AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val)) := by
    have hu_eq : u = c₀ • AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) e₀ +
        c₁ • AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) e₁ := by
      dsimp [u, uH2]; rw [map_add, map_smul, map_smul]
    rw [hu_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩))
  have hu_form_neg : hillForm L Q u u < 0 := hillForm_neg_of_mem_neg_span L Q hu_ne hu_span
  let u_fn : ℝ → ℝ := fun x ↦ uH2.toContinuousMap L (by decide) x
  have hu_det : p zstar * u_fn z₂ - p z₂ * u_fn zstar = 0 := by
    have hu_eval : ∀ x, u_fn x = c₀ * e₀_fn x + c₁ * e₁_fn x := fun x ↦ by
      dsimp [u_fn, uH2, e₀_fn, e₁_fn]
      rw [map_add, map_smul, map_smul, add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hu_eval z₂, hu_eval zstar]
    by_cases h0 : A₀ = 0 ∧ A₁ = 0
    · have hA0 : p zstar * e₀_fn z₂ - p z₂ * e₀_fn zstar = 0 := h0.1
      have hc0 : c₀ = 1 := ite_eq_left h0
      have hc1 : c₁ = 0 := ite_eq_left h0
      rw [hc0, hc1]; linarith
    · rw [show c₀ = A₁ from ite_eq_right_iff.2 fun h ↦ absurd h h0,
        show c₁ = -A₀ from ite_eq_right_iff.2 fun h ↦ absurd h h0]
      dsimp [A₀, A₁]; ring
  let d : ℝ := u_fn z₂ / p z₂
  let pH2 : AddCircle.PeriodicH L 2 := AddCircle.PeriodicH.ofContDiffTwo L hp_cd hperp
  let pH1 : AddCircle.PeriodicH L 1 := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) pH2
  let wH2 : AddCircle.PeriodicH L 2 := uH2 - d • pH2
  let w : AddCircle.PeriodicH L 1 := u - d • pH1
  have hp_ker : hillOp L Q pH2 = 0 := by
    rw [hillOp_eq_zero_iff_isHillSol L hQr hpQr pH2]
    have hfn : (fun x : ℝ ↦ pH2.toContinuousMap L (by decide) x) = p := by
      ext x; exact AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo L hp_cd hperp x
    simpa [hfn] using hp
  have hp_form_zero : ∀ v : AddCircle.PeriodicH L 1, hillForm L Q pH1 v = 0 := fun v ↦ by
    dsimp [pH1]; rw [← inner_hillOp_left, hp_ker, inner_zero_left]
  have hw_form_eq : hillForm L Q w w = hillForm L Q u u := by
    dsimp [w]
    rw [hillForm_sub_left, hillForm_sub_right, hillForm_sub_right, hillForm_smul_left,
      hillForm_smul_right, hillForm_smul_left, hillForm_smul_right, hillForm_symm L Q u pH1,
      hp_form_zero u, hp_form_zero pH1]; ring
  let w_fn : ℝ → ℝ := fun x ↦ wH2.toContinuousMap L (by decide) x
  have hw_cd : ContDiff ℝ 2 w_fn := by
    have heq : w_fn = fun x ↦ c₀ * e₀_fn x + c₁ * e₁_fn x - d * p x := by
      ext x; dsimp [w_fn, wH2, uH2, e₀_fn, e₁_fn, pH2]
      rw [map_sub, map_add, map_smul, map_smul, map_smul, sub_apply,
        add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo]
    rw [heq]
    exact ((contDiff_const.mul ((isHillSol_iff _ _).1 (isHillSol_hillEigenfunction L Q 0)).1).add
      (contDiff_const.mul ((isHillSol_iff _ _).1 (isHillSol_hillEigenfunction L Q 1)).1)).sub
      (contDiff_const.mul hp_cd)
  have hw_per : Function.Periodic w_fn L :=
    AddCircle.PeriodicH.periodic_toContinuousMap_coe L wH2 (by decide)
  have hw_z2 : w_fn z₂ = 0 := by
    dsimp [w_fn, wH2, u_fn, pH2]
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo]
    dsimp [d]; rw [div_mul_cancel₀ _ hpz₂_ne, sub_self]
  have hw_zstar : w_fn zstar = 0 := by
    dsimp [w_fn, wH2, u_fn, pH2]
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo]
    have h : (p zstar * u_fn z₂ - p z₂ * u_fn zstar) / p z₂ = 0 := by rw [hu_det, zero_div]
    rw [sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hpz₂_ne] at h
    dsimp [d]; linarith
  have hw_z2L : w_fn (z₂ + L) = 0 := by rw [hw_per z₂, hw_z2]
  have hw_deriv_cont : Continuous (_root_.deriv w_fn) := by
    simpa [iteratedDeriv_one] using hw_cd.continuous_iteratedDeriv 1 (by norm_num)
  have hw_deriv_per : Function.Periodic (_root_.deriv w_fn) L := fun x ↦ by
    simpa [deriv_comp_add_const] using congrFun (congrArg _root_.deriv (funext hw_per)) x
  have hw_eq_toLower : w = AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) wH2 := by
    dsimp [w, wH2, u, pH1]; rw [map_sub, map_smul]
  have hw_eq_ofContDiff : w = AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
      (AddCircle.PeriodicH.ofContDiffTwo L hw_cd hw_per) := by
    have h1 : wH2 = AddCircle.PeriodicH.ofContDiffTwo L hw_cd hw_per := by
      apply AddCircle.PeriodicH.toContinuousMap_injective L (by decide)
      ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo]
    rw [hw_eq_toLower, h1]
  have hQ_per_L : hillForm L Q w w =
      ∫ x in z₂..(z₂ + L), (_root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2) := by
    have h0L : hillForm L Q w w =
        ∫ x in (0 : ℝ)..L, (_root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2) := by
      rw [hw_eq_ofContDiff]; exact hillForm_ofContDiffTwo hQr hpQr hw_cd hw_per
    rw [h0L]
    have hper_int : Function.Periodic
        (fun x ↦ _root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2) L := fun x ↦ by
      change _root_.deriv w_fn (x + L) ^ 2 + Q_r (x + L) * w_fn (x + L) ^ 2 =
        _root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2
      rw [hw_deriv_per x, hpQr x, hw_per x]
    have hint_all : ∀ a b : ℝ,
        IntervalIntegrable (fun x ↦ _root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2) volume a b :=
      fun a b ↦ ((hw_deriv_cont.pow 2).add (hQr.mul (hw_cd.continuous.pow 2))).intervalIntegrable
        a b
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_all 0 z₂) (hint_all z₂ L)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all z₂ L) (hint_all L (z₂ + L))
    have hshift : (∫ x in L..(z₂ + L), (_root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2)) =
        ∫ x in (0 : ℝ)..z₂, (_root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun x ↦ _root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2) (a := 0) (b := z₂) L
      simp only [zero_add] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun x _ ↦ hper_int x
    linarith
  have hyBar_eq : ∀ x : ℝ, -iteratedDeriv 2 yBar x + Q_r x * yBar x = 0 :=
    ((isHillSol_iff _ _).1 hyBar).2
  have hpic1 := (picone_nonneg_and_rigidity hzstar_mem.1 hQr.continuousOn hyBar_cd
    (fun x _ ↦ hyBar_eq x) hyBar_ne1 (hw_cd.of_le (by norm_num)) hw_z2 hw_zstar).1
  have hpic2 := (picone_nonneg_and_rigidity hzstar_mem.2 hQr.continuousOn hyBar_cd
    (fun x _ ↦ hyBar_eq x) hyBar_ne2 (hw_cd.of_le (by norm_num)) hw_zstar hw_z2L).1
  have hint_split : (∫ x in z₂..(z₂ + L), (_root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2)) =
      (∫ x in z₂..zstar, (_root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2)) +
        ∫ x in zstar..(z₂ + L), (_root_.deriv w_fn x ^ 2 + Q_r x * w_fn x ^ 2) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact ((hw_deriv_cont.pow 2).add (hQr.mul (hw_cd.continuous.pow 2))).intervalIntegrable _ _
  have hw_nn : 0 ≤ hillForm L Q w w := by
    rw [hQ_per_L, hint_split]; exact add_nonneg hpic1 hpic2
  linarith

/-- **Neves' Floquet inertia theorem (negative shift case)**: if `p` has two simple zeros in
`[0, L)` and `θ < 0`, then `hillNegIndex L Q = 1` and `hillNullity L Q = 1`. -/
theorem floquetInertia_of_neg_shift {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a})
    (hθ : let hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0;
      floquetShift hL.out hQr hpQr hp hperp hp_ne
        (normalizedFloquetSol_isHillSol hQr hp hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) < 0) :
    hillNegIndex L (AddCircle.liftContinuous L hQr hpQr) = 1 ∧
      hillNullity L (AddCircle.liftContinuous L hQr hpQr) = 1 := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0
  exact ⟨neg_index_neg_or_zero_shift hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros hθ.le,
    hillNullity_eq_one_of_floquetShift_ne_zero hQr hpQr hp hperp hp_ne hp0 hθ.ne⟩

/-- **Neves' Floquet inertia theorem (zero shift case)**: if `p` has two simple zeros in
`[0, L)` and `θ = 0`, then `hillNegIndex L Q = 1` and `hillNullity L Q = 2`. -/
theorem floquetInertia_of_zero_shift {L a : ℝ} [hL : Fact (0 < L)] {Q_r p : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hp : IsHillSol Q_r p) (hperp : Function.Periodic p L)
    (hp0 : p 0 = 0) (hdp0 : 0 < deriv p 0) (ha0 : 0 < a) (haL : a < L)
    (hzeros : {x ∈ Set.Ico 0 L | p x = 0} = {0, a})
    (hθ : let hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0;
      floquetShift hL.out hQr hpQr hp hperp hp_ne
        (normalizedFloquetSol_isHillSol hQr hp hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) = 0) :
    hillNegIndex L (AddCircle.liftContinuous L hQr hpQr) = 1 ∧
      hillNullity L (AddCircle.liftContinuous L hQr hpQr) = 2 := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdp0
  exact ⟨neg_index_neg_or_zero_shift hQr hpQr hp hperp hp0 hdp0 ha0 haL hzeros hθ.le,
    hillNullity_eq_two_of_floquetShift_eq_zero hQr hpQr hp hperp hp_ne hp0 hθ⟩

end NevesInertia


/-! ### 2. Constant-potential spectral benchmark -/

section Benchmark

/-- **Constant-potential benchmark on `[0, 2π]`**: for `Q_r ≡ -1` and `p(x) = sin x`, the
Floquet monodromy shift vanishes and `(hillNegIndex, hillNullity) = (1, 2)`. -/
theorem benchmark_negOne_twoPi :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let Q_r : ℝ → ℝ := fun _ ↦ -1
    let hQr : Continuous Q_r := continuous_const
    let hpQr : Function.Periodic Q_r (2 * Real.pi) := fun _ ↦ rfl
    let Q := AddCircle.liftContinuous (2 * Real.pi) hQr hpQr
    let hp : IsHillSol Q_r Real.sin := by
      refine (isHillSol_iff _ _).2 ⟨Real.contDiff_sin, fun x ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin]
      have hc : deriv Real.cos x = -Real.sin x := Real.deriv_cos
      rw [hc]; simp [Q_r]
    let hp_ne : Real.sin ≠ 0 := fun h ↦ by
      have h1 := congrFun h (Real.pi / 2)
      simp [Real.sin_pi_div_two] at h1
    let hyBar := normalizedFloquetSol_isHillSol hQr hp hp_ne Real.sin_zero
    let hW : hillWronskian Real.sin (normalizedFloquetSol hQr hp hp_ne Real.sin_zero) 0 ≠ 0 := by
      rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero
    floquetShift Real.two_pi_pos hQr hpQr hp Real.sin_periodic hp_ne hyBar hW = 0 ∧
      hillNegIndex (2 * Real.pi) Q = 1 ∧ hillNullity (2 * Real.pi) Q = 2 := by
  intro _ Q_r hQr hpQr Q hp hp_ne hyBar hW
  have hdp0 : 0 < deriv Real.sin 0 := by rw [Real.deriv_sin, Real.cos_zero]; exact one_pos
  have ha0 : 0 < Real.pi := Real.pi_pos
  have haL : Real.pi < 2 * Real.pi := by linarith [Real.pi_pos]
  have hzeros : {x ∈ Set.Ico 0 (2 * Real.pi) | Real.sin x = 0} = {0, Real.pi} := by
    ext x
    simp only [Set.mem_Ico, Real.sin_eq_zero_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx2pi⟩, ⟨n, rfl⟩⟩
      have hn0 : (0 : ℤ) ≤ n := by
        by_contra hlt; push Not at hlt
        have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos]
      have hn2 : n < 2 := by
        by_contra hge; push Not at hge
        have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hge
        nlinarith [Real.pi_pos]
      interval_cases n
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, Real.two_pi_pos⟩, ⟨0, by simp⟩⟩
      · exact ⟨⟨Real.pi_pos.le, haL⟩, ⟨1, by simp⟩⟩
  let yBar := normalizedFloquetSol hQr hp hp_ne Real.sin_zero
  have hcos_sol : IsHillSol Q_r Real.cos := by
    refine (isHillSol_iff _ _).2 ⟨Real.contDiff_cos, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv Real.cos = fun t ↦ -Real.sin t from funext fun _ ↦ Real.deriv_cos]
    have hs : deriv (fun t ↦ -Real.sin t) x = -Real.cos x := by
      have h := (Real.hasDerivAt_sin x).neg; exact h.deriv
    rw [hs]; simp [Q_r]
  let a := yBar 0
  let b := deriv yBar 0
  have hcomb_sol : IsHillSol Q_r (fun x ↦ a * Real.cos x + b * Real.sin x) :=
    (hcos_sol.smul a).add (hp.smul b)
  have hyBar_eq : yBar = fun x ↦ a * Real.cos x + b * Real.sin x := by
    refine hyBar.eq_of_init_eq hQr hcomb_sol (x₀ := 0) ?_ ?_
    · simp [a]
    · have hder : HasDerivAt (fun x ↦ a * Real.cos x + b * Real.sin x)
          (a * (-Real.sin 0) + b * Real.cos 0) 0 :=
        ((Real.hasDerivAt_cos 0).const_mul a).add ((Real.hasDerivAt_sin 0).const_mul b)
      rw [hder.deriv]; simp [b]
  have hyBar_per : Function.Periodic yBar (2 * Real.pi) := by
    rw [hyBar_eq]; intro x; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hθ0 : floquetShift Real.two_pi_pos hQr hpQr hp Real.sin_periodic hp_ne hyBar hW = 0 :=
    (floquetShift_eq_zero_iff_periodic Real.two_pi_pos hQr hpQr hp Real.sin_periodic hp_ne
      hyBar hW).2 hyBar_per
  have hfin := floquetInertia_of_zero_shift hQr hpQr hp Real.sin_periodic Real.sin_zero hdp0 ha0
    haL hzeros hθ0
  exact ⟨hθ0, hfin⟩

end Benchmark

end HillOperator
