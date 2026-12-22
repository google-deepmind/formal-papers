/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Frostman.Basic
public import PaperLib.Analysis.Complex.HardySpace.Frostman.Preimages

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary

/-!
# Hardy Space Frostman Shifts, Multiplier Frostman Theorem, and Witnesses

This module re-exports the standard Lean axioms disc Frostman theory from
`PaperLib.Analysis.Complex.HardySpace.Frostman.Basic` and
`PaperLib.Analysis.Complex.HardySpace.Frostman.Preimages`, establishes the boundary
$L^\infty(\mathbb{T})$ multiplier Frostman shift API, Disc Frostman Theorem, and non-automorphic
preimage multiplicity on `TauCeti.HardySpace`, and provides positive and negative witnesses,

## Main declarations

- `Hardy.multiplierHInfty`, `Hardy.multiplierHInfty_def`, `Hardy.coe_multiplierHInfty_apply`,
  `Hardy.isInnerElement_multiplierHInfty`, `Hardy.isBlaschkeMultiplier_of_isBlaschkeElement`:
  embedding $H^\infty(\mathbb{T})$ multipliers into `Complex.HInftyBanachAlg (ball (0 : ℂ) 1)` and
  transferring inner and Blaschke structure.
- `Hardy.memLp_frostmanShift_boundary`, `Hardy.frostmanShiftMultiplier`,
  `Hardy.frostmanShiftMultiplier_def`, `Hardy.coe_frostmanShiftMultiplier_ae`,
  `Hardy.mem_hardyMultiplierAlgebra_and_diskFunction_frostmanShiftMultiplier`,
  `Hardy.mem_hardyMultiplierAlgebra_frostmanShiftMultiplier`,
  `Hardy.diskFunction_toeplitz_frostmanShiftMultiplier`,
  `Hardy.isInnerMultiplier_frostmanShiftMultiplier`,
  `Hardy.isInnerMultiplier_neg`, `Hardy.isBlaschkeMultiplier_neg`:
  boundary $L^\infty(\mathbb{T})$ Frostman shifts, their membership in `hardyMultiplierAlgebra`,
  innerness, and negation invariance.
- `Hardy.ae_isBlaschkeMultiplier_frostmanShiftMultiplier`,
  `Hardy.ae_isBlaschkeMultiplier_neg_frostmanShiftMultiplier`,
  `Hardy.mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier`,
  `Hardy.ae_exists_ne_diskFunction_eq_of_isInnerMultiplier`:
  Frostman's theorem and non-automorphic inner preimage multiplicity on `TauCeti.HardySpace`.
- Positive and negative witnesses:
  `Complex.bijOn_ball_hInftyCoord`, `Complex.not_bijOn_ball_hInftyCoord_sq`,
  `Complex.not_mapsTo_ball_one`, `Hardy.not_isBlaschkeMultiplier_atomicSingularInner_one`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

open TauCeti

namespace Hardy

/-! ### Hardy space $L^\infty(\mathbb{T})$ multiplier Frostman shifts -/

section HardyMultiplierFrostman

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
    smul_eq_mul, mul_one]

/-- Embed an analytic multiplier `a ∈ hardyMultiplierAlgebra` into the bounded holomorphic algebra
`Complex.HInftyBanachAlg (ball (0 : ℂ) 1)` via its disk function `F_{T_a e_0}`. -/
@[expose] def multiplierHInfty (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (ha : a ∈ hardyMultiplierAlgebra) : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  Complex.toHInftyBanachAlg ⟨(toeplitz a (hardyBasis 0)).differentiableOn_diskFunction, ‖a‖,
    norm_nonneg a, fun _ hw ↦ norm_diskFunction_toeplitz_hardyBasis_zero_le ha hw⟩

/-- Explicit construction of `Hardy.multiplierHInfty`. -/
theorem multiplierHInfty_def (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (ha : a ∈ hardyMultiplierAlgebra) :
    multiplierHInfty a ha = Complex.toHInftyBanachAlg
      ⟨(toeplitz a (hardyBasis 0)).differentiableOn_diskFunction, ‖a‖, norm_nonneg a,
        fun _ hw ↦ norm_diskFunction_toeplitz_hardyBasis_zero_le ha hw⟩ := rfl

/-- Pointwise evaluation of `Hardy.multiplierHInfty` on $B(0, 1)$. -/
@[simp, grind =]
theorem coe_multiplierHInfty_apply (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (ha : a ∈ hardyMultiplierAlgebra) (w : Metric.ball (0 : ℂ) 1) :
    (multiplierHInfty a ha).val w = (toeplitz a (hardyBasis 0)).diskFunction w.val := by
  have hbh : Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1)
      (toeplitz a (hardyBasis 0)).diskFunction :=
    ⟨(toeplitz a (hardyBasis 0)).differentiableOn_diskFunction, ‖a‖,
      norm_nonneg a, fun _ hw ↦ norm_diskFunction_toeplitz_hardyBasis_zero_le ha hw⟩
  change (Complex.toHInftyBanachAlg hbh).val w = _
  rw [Complex.coe_toHInftyBanachAlg_apply hbh w]

private def radSeqM (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radSeqM_pos (n : ℕ) : 0 < radSeqM n := by
  have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radSeqM]; linarith

private lemma radSeqM_lt_one (n : ℕ) : radSeqM n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radSeqM : Tendsto radSeqM atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  rw [show radSeqM = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) from rfl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radSeqM_nhdsLT : Tendsto radSeqM atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radSeqM
    (Eventually.of_forall radSeqM_lt_one)

/-- Every inner multiplier induces an inner element in `Complex.HInftyBanachAlg (ball 0 1)`. -/
theorem isInnerElement_multiplierHInfty {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) :
    Complex.IsInnerElement (multiplierHInfty θ hθ.mem_hardyMultiplierAlgebra) := by
  refine Complex.isInnerElement_iff.mpr ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr
    fun w ↦ by
      change ‖(multiplierHInfty θ hθ.mem_hardyMultiplierAlgebra).val w‖ ≤ 1
      rw [coe_multiplierHInfty_apply]
      exact (norm_diskFunction_toeplitz_hardyBasis_zero_le
        hθ.mem_hardyMultiplierAlgebra w.property).trans hθ.norm_eq_one.le, ?_⟩
  obtain ⟨ns, hns_mono, hae_seq⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    ((toeplitz θ (hardyBasis 0)).tendsto_eLpNorm_diskFunction_sub.comp
      tendsto_radSeqM_nhdsLT)).exists_seq_tendsto_ae
  rw [haar_vol]
  filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty
      (multiplierHInfty θ hθ.mem_hardyMultiplierAlgebra),
    hae_seq, coe_toeplitz_hardyBasis_zero_ae hθ.mem_hardyMultiplierAlgebra, hθ.ae_norm_eq_one]
    with t ⟨L, hL⟩ hseq hct h1t
  refine ⟨L, hL, ?_⟩
  have hL_seq : Tendsto (fun k ↦ (toeplitz θ (hardyBasis 0)).diskFunction
      ((radSeqM (ns k) : ℂ) * toC t)) atTop (𝓝 L) :=
    ((Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp
      (tendsto_radSeqM_nhdsLT.comp hns_mono.tendsto_atTop)).congr fun k ↦ by
        have hmem : (radSeqM (ns k) : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_of_nonneg (radSeqM_pos _).le]; exact radSeqM_lt_one _
        simp only [Function.comp_apply, Complex.bcfZeroExtend_of_mem _ hmem]
        exact coe_multiplierHInfty_apply θ hθ.mem_hardyMultiplierAlgebra ⟨_, hmem⟩
  rw [tendsto_nhds_unique hL_seq hseq, hct, h1t]

private def factorPhaseAux' (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg a),
      div_self (norm_pos_iff.mpr ha0).ne']⟩

private lemma list_map_prod_eq_fin_prod' (f : ℂ → ℂ) (l : List ℂ) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ (f := fun i : Fin (t.length + 1) ↦ f ((a :: t).get i))).symm

/-- If an inner multiplier `b` agrees on $B(0, 1)$ with a Blaschke element `B` in
`Complex.HInftyBanachAlg (ball 0 1)`, then `b` is a Blaschke multiplier in $L^\infty(\mathbb{T})$.
-/
theorem isBlaschkeMultiplier_of_isBlaschkeElement {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : IsInnerMultiplier b) {B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB : Complex.IsBlaschkeElement B)
    (heq : ∀ w : Metric.ball (0 : ℂ) 1,
      (toeplitz b (hardyBasis 0)).diskFunction w.val = B.val w) :
    IsBlaschkeMultiplier b := by
  refine isBlaschkeMultiplier_iff.mpr ⟨hb, ?_⟩
  rcases Complex.isBlaschkeElement_iff.mp hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · obtain ⟨l, hl⟩ := Quotient.exists_rep A
    have hA' : A = (l : Multiset ℂ) := hl.symm; subst hA'
    let z : Fin l.length → ℂ := fun i ↦ l.get i
    let P : Circle := ∏ i : Fin l.length, factorPhaseAux' (z i)
    have hP_coe : (P : ℂ) = ∏ i : Fin l.length, (factorPhaseAux' (z i) : ℂ) :=
      map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ
    refine ⟨Fin l.length, inferInstance, u * P⁻¹, z,
      Complex.isBlaschkeSeq_of_finite fun i ↦ mem_ball_zero_iff.mpr (hA (l.get i) (by simp)),
      fun w hw ↦ ?_⟩
    have hprod_eq : ∏ i : Fin l.length, Complex.normalizedBlaschkeFactor (z i) w =
        (P : ℂ) * ∏ i : Fin l.length, Complex.blaschkeFactor (z i) w := by
      rw [hP_coe, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : z i = 0
      · simp [Complex.normalizedBlaschkeFactor_def, factorPhaseAux', hi, Complex.blaschkeFactor_def]
      · simp only [Complex.normalizedBlaschkeFactor_def, factorPhaseAux', hi, ↓reduceIte,
          ↓reduceDIte, Complex.blaschkeFactor_def]; ring
    rw [heq ⟨w, hw⟩, Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_def,
      Complex.blaschkeSeqMap_def, tprod_fintype, Multiset.map_coe, Multiset.prod_coe,
      list_map_prod_eq_fin_prod', hprod_eq, Circle.coe_mul, Circle.coe_inv, mul_assoc,
      ← mul_assoc _ (P : ℂ), inv_mul_cancel₀ (Circle.coe_ne_zero P), one_mul]
  · exact ⟨ℕ, inferInstance, u, z, hz, fun w hw ↦ by
      rw [heq ⟨w, hw⟩, Complex.coe_blaschkeSeqHInfty_apply]⟩

/-- The boundary Frostman shift function $t \mapsto (\theta(t) - w)/(1 - \bar{w}\theta(t))$ belongs
to $L^\infty(\mathbb{T})$ for any inner multiplier $\theta$ and $w \in B(0, 1)$. -/
theorem memLp_frostmanShift_boundary (w : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    MemLp (fun t : UnitAddCircle ↦ (θ t - w.val) / (1 - starRingEnd ℂ w.val * θ t)) ∞
      (AddCircle.haarAddCircle (T := 1)) := by
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  have hae_meas : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ (θ t - w.val) / (1 - starRingEnd ℂ w.val * θ t))
      (AddCircle.haarAddCircle (T := 1)) :=
    (((Lp.aestronglyMeasurable θ).aemeasurable.sub_const w.val).div
      (aemeasurable_const.sub (aemeasurable_const.mul
        (Lp.aestronglyMeasurable θ).aemeasurable))).aestronglyMeasurable
  refine memLp_top_of_bound hae_meas 1 ?_
  filter_upwards [hθ.ae_norm_eq_one] with t ht
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one ht.le hw_lt
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (θ t) w.val
  rw [ht, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
  rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) hden_pos.le).mp hid.symm, div_self hden_pos.ne']

/-- The Frostman shift of an inner multiplier `θ ∈ L^∞(𝕋)` at $w \in B(0, 1)$, defined pointwise
almost everywhere by $t \mapsto (\theta(t) - w)/(1 - \bar{w}\theta(t))$. -/
@[expose] def frostmanShiftMultiplier (w : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_frostmanShift_boundary w hθ).toLp
    (fun t : UnitAddCircle ↦ (θ t - w.val) / (1 - starRingEnd ℂ w.val * θ t))

/-- Explicit `MemLp.toLp` definition of `Hardy.frostmanShiftMultiplier`. -/
theorem frostmanShiftMultiplier_def (w : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ) :
    frostmanShiftMultiplier w θ hθ = (memLp_frostmanShift_boundary w hθ).toLp
      (fun t : UnitAddCircle ↦ (θ t - w.val) / (1 - starRingEnd ℂ w.val * θ t)) := rfl

/-- Pointwise almost-everywhere boundary values of `Hardy.frostmanShiftMultiplier`. -/
@[simp]
theorem coe_frostmanShiftMultiplier_ae (w : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ) :
    (frostmanShiftMultiplier w θ hθ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ (θ t - w.val) / (1 - starRingEnd ℂ w.val * θ t) :=
  (memLp_frostmanShift_boundary w hθ).coeFn_toLp

/-- Every Frostman shift multiplier `frostmanShiftMultiplier w θ hθ` belongs to
`hardyMultiplierAlgebra` and its disk function agrees on $B(0, 1)$ with
`PaperLib.Complex.frostmanShift`. -/
theorem mem_hardyMultiplierAlgebra_and_diskFunction_frostmanShiftMultiplier
    (w : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ) :
    frostmanShiftMultiplier w θ hθ ∈ hardyMultiplierAlgebra ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (frostmanShiftMultiplier w θ hθ) (hardyBasis 0)).diskFunction z =
          ((toeplitz θ (hardyBasis 0)).diskFunction z - w.val) /
            (1 - starRingEnd ℂ w.val * (toeplitz θ (hardyBasis 0)).diskFunction z) := by
  let Bw := PaperLib.Complex.frostmanShift w (multiplierHInfty θ hθ.mem_hardyMultiplierAlgebra)
    (isInnerElement_multiplierHInfty hθ).norm_le_one
  obtain ⟨ns, hns_mono, hae_seq⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    ((toeplitz θ (hardyBasis 0)).tendsto_eLpNorm_diskFunction_sub.comp
      tendsto_radSeqM_nhdsLT)).exists_seq_tendsto_ae
  let rn : ℕ → ℝ := fun k ↦ radSeqM (ns k)
  have hae_lim : ∀ᵐ t ∂μT, Tendsto (fun k ↦ Complex.bcfZeroExtend Bw.val
      ((rn k : ℂ) * toC t)) atTop (𝓝 ((frostmanShiftMultiplier w θ hθ) t)) := by
    have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
    filter_upwards [coe_frostmanShiftMultiplier_ae w θ hθ,
      coe_toeplitz_hardyBasis_zero_ae hθ.mem_hardyMultiplierAlgebra,
      hae_seq, hθ.ae_norm_eq_one] with t hft hct hseq h1t
    rw [hft]
    have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one h1t.le hw_lt
    have hseq' : Tendsto (fun k ↦ (toeplitz θ (hardyBasis 0)).diskFunction
        ((rn k : ℂ) * toC t)) atTop (𝓝 (θ t)) := hct ▸ hseq
    refine ((hseq'.sub tendsto_const_nhds).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hseq')) hden).congr fun k ↦ ?_
    have hmem : (rn k : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg (radSeqM_pos _).le]; exact radSeqM_lt_one _
    rw [Complex.bcfZeroExtend_of_mem _ hmem]
    change ((toeplitz θ (hardyBasis 0)).diskFunction ((rn k : ℂ) * toC t) - w.val) /
        (1 - starRingEnd ℂ w.val * (toeplitz θ (hardyBasis 0)).diskFunction ((rn k : ℂ) * toC t)) =
      Bw.val ⟨_, hmem⟩
    rw [PaperLib.Complex.coe_frostmanShift_apply, coe_multiplierHInfty_apply]
  have hspec := mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend Bw).1
    (fun z _ ↦ (Complex.norm_bcfZeroExtend_le_norm Bw z).trans
      (PaperLib.Complex.norm_frostmanShift_le_one w _
        (isInnerElement_multiplierHInfty hθ).norm_le_one))
    (fun k ↦ radSeqM_pos (ns k)) (fun k ↦ radSeqM_lt_one (ns k))
    (tendsto_radSeqM.comp hns_mono.tendsto_atTop) hae_lim
  refine ⟨hspec.1, fun z hz ↦ ?_⟩
  rw [hspec.2 z hz, Complex.bcfZeroExtend_of_mem _ hz,
    PaperLib.Complex.coe_frostmanShift_apply, coe_multiplierHInfty_apply]

/-- Membership of `Hardy.frostmanShiftMultiplier` in `hardyMultiplierAlgebra`. -/
theorem mem_hardyMultiplierAlgebra_frostmanShiftMultiplier (w : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ) :
    frostmanShiftMultiplier w θ hθ ∈ hardyMultiplierAlgebra :=
  (mem_hardyMultiplierAlgebra_and_diskFunction_frostmanShiftMultiplier w θ hθ).1

/-- Disk function formula for `Hardy.frostmanShiftMultiplier`. -/
theorem diskFunction_toeplitz_frostmanShiftMultiplier (w : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz (frostmanShiftMultiplier w θ hθ) (hardyBasis 0)).diskFunction z =
      ((toeplitz θ (hardyBasis 0)).diskFunction z - w.val) /
        (1 - starRingEnd ℂ w.val * (toeplitz θ (hardyBasis 0)).diskFunction z) :=
  (mem_hardyMultiplierAlgebra_and_diskFunction_frostmanShiftMultiplier w θ hθ).2 z hz

/-- Every Frostman shift multiplier `frostmanShiftMultiplier w θ hθ` is an inner multiplier. -/
theorem isInnerMultiplier_frostmanShiftMultiplier (w : Metric.ball (0 : ℂ) 1)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hθ : IsInnerMultiplier θ) :
    IsInnerMultiplier (frostmanShiftMultiplier w θ hθ) := by
  refine isInnerMultiplier_iff.mpr ⟨mem_hardyMultiplierAlgebra_frostmanShiftMultiplier w θ hθ, ?_⟩
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  filter_upwards [coe_frostmanShiftMultiplier_ae w θ hθ, hθ.ae_norm_eq_one] with t hft h1t
  rw [hft]
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one h1t.le hw_lt
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (θ t) w.val
  rw [h1t, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
  rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) hden_pos.le).mp hid.symm, div_self hden_pos.ne']

/-- Negating an inner multiplier preserves innerness. -/
theorem isInnerMultiplier_neg {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) : IsInnerMultiplier (-θ) := by
  have heq : -θ = ((-1 : Circle) : ℂ) • θ := by simp
  exact heq ▸ hθ.smul_circle (-1)

/-- Negating a Blaschke multiplier yields a Blaschke multiplier. -/
theorem isBlaschkeMultiplier_neg {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : IsBlaschkeMultiplier b) : IsBlaschkeMultiplier (-b) := by
  rcases isBlaschkeMultiplier_iff.mp hb with ⟨hb_in, ι, hι, u, z, hz, hmap⟩
  refine isBlaschkeMultiplier_iff.mpr ⟨isInnerMultiplier_neg hb_in, ι, hι, (-1 : Circle) * u, z, hz,
    fun w hw ↦ ?_⟩
  rw [map_neg, neg_apply, HardySpace.diskFunction_neg, hmap w hw,
    Complex.blaschkeSeqMap_def, Complex.blaschkeSeqMap_def, Circle.coe_mul]
  simp [Circle.coe_neg]

/-- **Frostman's Theorem for $H^\infty(\mathbb{T})$ Inner Multipliers**: for every inner multiplier
`θ`, for area-almost every $\zeta \in B(0, 1)$, `frostmanShiftMultiplier ⟨ζ, hζ⟩ θ hθ` is a
Blaschke multiplier. -/
theorem ae_isBlaschkeMultiplier_frostmanShiftMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    ∀ᵐ ζ : ℂ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)), ∃ hζ : ζ ∈ Metric.ball (0 : ℂ) 1,
      IsBlaschkeMultiplier (frostmanShiftMultiplier ⟨ζ, hζ⟩ θ hθ) := by
  filter_upwards [Complex.ae_isBlaschkeElement_frostmanShift (isInnerElement_multiplierHInfty hθ)]
    with ζ ⟨hζ, hB⟩
  refine ⟨hζ, isBlaschkeMultiplier_of_isBlaschkeElement
    (isInnerMultiplier_frostmanShiftMultiplier ⟨ζ, hζ⟩ θ hθ) hB fun w ↦ ?_⟩
  rw [diskFunction_toeplitz_frostmanShiftMultiplier ⟨ζ, hζ⟩ θ hθ w.property,
    PaperLib.Complex.coe_frostmanShift_apply, coe_multiplierHInfty_apply]

/-- **Frostman's Theorem for $H^\infty(\mathbb{T})$ Inner Multipliers (negated shift)**: for every
inner multiplier `θ`, for area-almost every $\zeta \in B(0, 1)$,
`-frostmanShiftMultiplier ⟨ζ, hζ⟩ θ hθ` (representing $(\zeta - \theta)/(1 - \bar{\zeta}\theta)$)
is a Blaschke multiplier. -/
theorem ae_isBlaschkeMultiplier_neg_frostmanShiftMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    ∀ᵐ ζ : ℂ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)), ∃ hζ : ζ ∈ Metric.ball (0 : ℂ) 1,
      IsBlaschkeMultiplier (-frostmanShiftMultiplier ⟨ζ, hζ⟩ θ hθ) :=
  (ae_isBlaschkeMultiplier_frostmanShiftMultiplier hθ).mono fun _ ⟨hζ, hB⟩ ↦
    ⟨hζ, isBlaschkeMultiplier_neg hB⟩

/-- An inner multiplier `θ` is nonconstant (not a unimodular scalar multiple of `1`) if and only
if its disk function maps $B(0, 1)$ into $B(0, 1)$. -/
theorem mapsTo_diskFunction_iff_not_const_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    MapsTo (toeplitz θ (hardyBasis 0)).diskFunction (Metric.ball (0 : ℂ) 1)
        (Metric.ball (0 : ℂ) 1) ↔
      ∀ u : Circle, θ ≠ (u : ℂ) • 1 := by
  let Θ := multiplierHInfty θ hθ.mem_hardyMultiplierAlgebra
  have heq_maps :
      MapsTo (Complex.bcfZeroExtend Θ.val) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ↔
      MapsTo (toeplitz θ (hardyBasis 0)).diskFunction (Metric.ball (0 : ℂ) 1)
        (Metric.ball (0 : ℂ) 1) :=
    ⟨fun h z hz ↦ by simpa [Θ, Complex.bcfZeroExtend_of_mem _ hz] using h hz,
      fun h z hz ↦ by
        rw [Complex.bcfZeroExtend_of_mem _ hz, coe_multiplierHInfty_apply]; exact h hz⟩
  have h1_df : ∀ w : ℂ, (toeplitz (1 : LinfT) (hardyBasis 0)).diskFunction w = 1 := fun w ↦ by
    rw [show (1 : LinfT) = algebraMap ℂ _ 1 from (map_one _).symm, toeplitz_algebraMap,
      one_smul, ContinuousLinearMap.coe_id', id_eq, HardySpace.diskFunction_hardyBasis,
      pow_zero]
  rw [← heq_maps,
    Complex.mapsTo_ball_iff_not_const_of_isInnerElement (isInnerElement_multiplierHInfty hθ)]
  refine ⟨fun h u hu ↦ h u ?_, fun h u hu ↦ h u ?_⟩
  · apply Subtype.ext; ext w
    rw [coe_multiplierHInfty_apply, hu, map_smul, smul_apply, HardySpace.diskFunction_smul,
      h1_df, mul_one]
    simp [Algebra.algebraMap_eq_smul_one]
  · refine eq_of_eqOn_diskFunction_toeplitz hθ.mem_hardyMultiplierAlgebra
      (Subalgebra.smul_mem hardyMultiplierAlgebra (one_mem _) (u : ℂ)) fun w hw ↦ ?_
    have hval := congrArg
      (fun f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ f.val ⟨w, hw⟩) hu
    rw [coe_multiplierHInfty_apply] at hval
    rw [hval, map_smul, smul_apply, HardySpace.diskFunction_smul, h1_df, mul_one]
    simp [Algebra.algebraMap_eq_smul_one]

/-- **Non-Automorphic Inner Multiplicity on $H^2(\mathbb{T})$**: let `θ` be a nonconstant inner
multiplier whose disk function is not a holomorphic bijection of $B(0, 1)$ onto $B(0, 1)$. Then for
area-almost every $\zeta \in B(0, 1)$, there exist $\alpha \ne \beta$ in $B(0, 1)$ with
$F_{T_\theta e_0}(\alpha) = F_{T_\theta e_0}(\beta) = \zeta$. -/
theorem ae_exists_ne_diskFunction_eq_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (hmaps : MapsTo (toeplitz θ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hnbij : ¬ BijOn (toeplitz θ (hardyBasis 0)).diskFunction
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ ζ : ℂ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
      ∃ α ∈ Metric.ball (0 : ℂ) 1, ∃ β ∈ Metric.ball (0 : ℂ) 1, α ≠ β ∧
        (toeplitz θ (hardyBasis 0)).diskFunction α = ζ ∧
        (toeplitz θ (hardyBasis 0)).diskFunction β = ζ := by
  let Θ := multiplierHInfty θ hθ.mem_hardyMultiplierAlgebra
  have hΘ_maps : MapsTo (Complex.bcfZeroExtend Θ.val)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [Complex.bcfZeroExtend_of_mem _ hz, coe_multiplierHInfty_apply]; exact hmaps hz
  have hΘ_nbij : ¬ BijOn (Complex.bcfZeroExtend Θ.val)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun hbij ↦
    hnbij (hbij.congr fun z hz ↦ by
      rw [Complex.bcfZeroExtend_of_mem _ hz, coe_multiplierHInfty_apply])
  filter_upwards [Complex.ae_exists_ne_eq_of_isInnerElement (isInnerElement_multiplierHInfty hθ)
    hΘ_maps hΘ_nbij] with ζ ⟨α, β, hab, hα, hβ⟩
  exact ⟨α.val, α.property, β.val, β.property, fun h ↦ hab (Subtype.ext h),
    by simpa [Θ, coe_multiplierHInfty_apply] using hα,
    by simpa [Θ, coe_multiplierHInfty_apply] using hβ⟩

end HardyMultiplierFrostman

end Hardy

namespace Complex

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: `hInftyCoord` ($z \mapsto z$) is a holomorphic bijection of $B(0, 1)$. -/
theorem bijOn_ball_hInftyCoord :
    BijOn (bcfZeroExtend hInftyCoord.val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  ⟨fun z hz ↦ by simpa [bcfZeroExtend_of_mem _ hz] using hz,
    fun z₁ hz₁ z₂ hz₂ h ↦ by simpa [bcfZeroExtend_of_mem _ hz₁, bcfZeroExtend_of_mem _ hz₂] using h,
    fun w hw ↦ ⟨w, hw, by simp [bcfZeroExtend_of_mem _ hw]⟩⟩

/-- Positive non-automorphism witness: `hInftyCoord ^ 2` ($z \mapsto z^2$) is a nonconstant inner
element that is not a disc automorphism (both $1/2$ and $-1/2$ map to $1/4$). -/
theorem not_bijOn_ball_hInftyCoord_sq :
    IsInnerElement (hInftyCoord ^ 2) ∧
      MapsTo (bcfZeroExtend (hInftyCoord ^ 2).val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ¬ BijOn (bcfZeroExtend (hInftyCoord ^ 2).val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hmaps : MapsTo (bcfZeroExtend (hInftyCoord ^ 2).val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz; rw [mem_ball_zero_iff, bcfZeroExtend_of_mem _ hz]
    rw [show (hInftyCoord ^ 2).val ⟨z, hz⟩ =
        hInftyCoord.val ⟨z, hz⟩ * hInftyCoord.val ⟨z, hz⟩ from by
      rw [sq]; rfl, coe_hInftyCoord_apply, norm_mul, ← sq]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  refine ⟨by rw [sq]; exact isInnerElement_hInftyCoord.mul isInnerElement_hInftyCoord, hmaps,
    fun hbij ↦ ?_⟩
  have h1 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num)]; norm_num
  have h2 : ((-(1 / 2 : ℝ) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have heq : bcfZeroExtend (hInftyCoord ^ 2).val ((1 / 2 : ℝ) : ℂ) =
      bcfZeroExtend (hInftyCoord ^ 2).val ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [bcfZeroExtend_of_mem _ h1, bcfZeroExtend_of_mem _ h2]
    rw [show (hInftyCoord ^ 2).val ⟨_, h1⟩ =
        hInftyCoord.val ⟨_, h1⟩ * hInftyCoord.val ⟨_, h1⟩ from by
      rw [sq]; rfl]
    rw [show (hInftyCoord ^ 2).val ⟨_, h2⟩ =
        hInftyCoord.val ⟨_, h2⟩ * hInftyCoord.val ⟨_, h2⟩ from by
      rw [sq]; rfl]
    rw [coe_hInftyCoord_apply, coe_hInftyCoord_apply]; push_cast; ring
  have hne := hbij.injOn h1 h2 heq
  norm_num at hne

/-- Negative non-constancy witness: the inner unit `1` does not map $B(0, 1)$ into $B(0, 1)$. -/
theorem not_mapsTo_ball_one :
    ¬ MapsTo (bcfZeroExtend (1 : HInftyBanachAlg (ball (0 : ℂ) 1)).val)
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun h ↦ by
  have h0 := h (mem_ball_self zero_lt_one)
  rw [mem_ball_zero_iff, bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one)] at h0; simp at h0

end Witnesses

end Complex

namespace Hardy

/-- Negative non-Blaschke witness: `atomicSingularInner 1` is an inner (singular inner) multiplier
that is not a Blaschke multiplier. -/
theorem not_isBlaschkeMultiplier_atomicSingularInner_one :
    IsInnerMultiplier (atomicSingularInner 1) ∧
      ¬ IsBlaschkeMultiplier (atomicSingularInner 1) := by
  refine ⟨isInnerMultiplier_atomicSingularInner 1 zero_le_one, fun hbl ↦ ?_⟩
  obtain ⟨u, hu⟩ := hbl.eq_smul_one_of_forall_diskFunction_ne_zero fun w hw ↦
    (isSingularInnerMultiplier_atomicSingularInner 1 zero_le_one).diskFunction_ne_zero hw
  have h0 : (toeplitz (atomicSingularInner 1) (hardyBasis 0)).diskFunction 0 =
      (toeplitz ((u : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
        (hardyBasis 0)).diskFunction 0 := by rw [hu]
  rw [diskFunction_toeplitz_atomicSingularInner 1 zero_le_one (hardyBasis 0) (by norm_num),
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one, map_smul, smul_apply,
    HardySpace.diskFunction_smul,
    show (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = algebraMap ℂ _ 1 from (map_one _).symm,
    toeplitz_algebraMap, one_smul, ContinuousLinearMap.coe_id', id_eq,
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one] at h0
  simp only [add_zero, sub_zero, div_one, mul_one] at h0
  have hnorm := congrArg norm h0
  rw [Complex.norm_exp] at hnorm
  simp only [Complex.neg_re, Complex.ofReal_one, Complex.one_re, Circle.norm_coe] at hnorm
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end Hardy

end
