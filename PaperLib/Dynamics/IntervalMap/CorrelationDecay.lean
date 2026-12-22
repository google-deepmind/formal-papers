module

public import PaperLib.Dynamics.IntervalMap.RuellePerronFrobenius

import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exponential Decay of Correlations on $BV([0, 1))$ and Integer $\beta$-Transformations

Under standard Lean axioms, derivation of $BV$-vs-$L^1$ exponential decay of correlations from the
Ruelle–Perron–Frobenius spectral gap theorem on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`,
together with its specialization to integer $\beta$-transformations `Dynamics.betaMap (p : ℝ)`
($2 \le p$) and Lebesgue measure on $[0, 1]$ and $[0, 1)$:

1. **Transfer-operator adjointness and general $BV$-vs-$L^1$ correlation decay**:
   one-step and $n$-step adjointness of `intervalTransferOp T φ` against any conformal measure
   `ν` and against the equilibrium measure `m = ν.withDensity (ENNReal.ofReal ∘ h)`, followed by
   exponential decay of `|(∫ u(x) g(T^n x) dm) - (∫ u dm)(∫ g dm)|` for every `u ∈ BV([0, 1))`
   and every `g ∈ L¹(m)` (including `n = 0` and unbounded `g`).
2. **Integer $\beta$-transformations `betaMap (p : ℝ)` ($2 \le p$)**:
   explicit transfer-sum formula `intervalTransferOp (betaMap p) 0 1 x = p` on $[0, 1)$,
   growth rates `potentialTopRate (betaMap p) 0 = 1 < p = transferVolRate (betaMap p) 0`,
   branch-by-branch Lebesgue change-of-variables on `[k/p, (k+1)/p)`, identification of the
   Ruelle–Perron–Frobenius eigenpair as `(restrictIcoMeasure volume, BoundedVariationFun.const 1)`,
   and exponential $BV$-vs-$L^1$ correlation decay on `Set.Icc (0 : ℝ) 1` and `Set.Ico (0 : ℝ) 1`.
3. **Positive and negative witnesses**:
   explicit nontrivial decay on the doubling map `betaMap 2` and non-decay failure on `id`.

## Main declarations

* `Dynamics.IsPiecewiseMonotoneWith.integral_intervalTransferOp_mul_eq`,
  `Dynamics.IsPiecewiseMonotoneWith.integral_pow_smul_intervalTransferCLM_mul_eq`,
  `Dynamics.IsPiecewiseMonotoneWith.integral_intervalTransferOp_normalizedPotential_mul_eq`:
  one-step and iterated transfer-operator adjointness against conformal and equilibrium measures.
* `Dynamics.IsPiecewiseMonotoneWith.bv_l1_correlation_decay_of_eigenpair`,
  `Dynamics.IsPiecewiseMonotoneWith.exists_bv_l1_correlation_decay`:
  general $BV$-vs-$L^1$ exponential decay of correlations for topologically exact piecewise
  monotone interval maps with a spectral gap.
* `Dynamics.intervalTransferOp_betaMap_natCast`,
  `Dynamics.intervalTransferOp_betaMap_natCast_one`,
  `Dynamics.potentialTopRate_betaMap_natCast_zero`,
  `Dynamics.transferVolRate_betaMap_natCast_zero`,
  `Dynamics.setIntegral_betaBranch_natCast`,
  `Dynamics.setIntegral_intervalTransferOp_betaMap_natCast_mul`:
  transfer-operator, growth-rate, and branch-change-of-variables formulas for integer
  $\beta$-transformations.
* `Dynamics.ruellePerronFrobenius_betaMap_natCast_zero`,
  `Dynamics.betaMap_natCast_correlation_decay_Ico`,
  `Dynamics.betaMap_natCast_correlation_decay_Icc`:
  RPF eigenpair identification (`ν = restrictIcoMeasure volume`, `h = const 1`) and exponential
  $BV$-vs-$L^1$ correlation decay for `betaMap (p : ℝ)` ($2 \le p$) on `[0, 1)` and `[0, 1]`.
* `Dynamics.doublingMap_correlation_decay_witness`,
  `Dynamics.not_correlation_decay_id_Icc`:
  positive doubling-map witness and negative identity-map sharpness witness.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics PaperLib.Analysis.BoundedVariation

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

/-! ### Section 1: Transfer-Operator Adjointness and General $BV$-vs-$L^1$ Correlation Decay -/

section GeneralCorrelationDecay

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

private lemma integral_withDensity_bv' {ν : Measure Ico01} {h : BV01} (hh_nn : ∀ x, 0 ≤ h x)
    (f : Ico01 → ℝ) :
    ∫ x, f x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (h x)) = ∫ x, h x * f x ∂ν := by
  change ∫ x, f x ∂(ν.withDensity (ENNReal.ofReal ∘ h)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (measurable_boundedVariationFun h))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_apply]; rw [ENNReal.toReal_ofReal (hh_nn x), smul_eq_mul])

private lemma measure_eq_of_forall_bv_integral_eq' {μ₁ μ₂ : Measure Ico01}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ f : BV01, ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) : μ₁ = μ₂ := by
  have hlift : liftIcoMeasure μ₁ = liftIcoMeasure μ₂ := by
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₁)
    have _ := isProbabilityMeasure_liftIcoMeasure_iff.mpr (inferInstance : IsProbabilityMeasure μ₂)
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    let χ : Ico01 → ℝ := (Subtype.val ⁻¹' Iic t).indicator 1
    have hanti : Antitone χ := fun x y hxy ↦ by
      dsimp only [χ]; by_cases hy : y ∈ Subtype.val ⁻¹' Iic t
      · simp [hy, show x ∈ Subtype.val ⁻¹' Iic t from
          le_trans (Subtype.coe_le_coe.mpr hxy) hy]
      · rw [indicator_of_notMem hy]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hχ_mem : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      dsimp only [χ]; by_cases hx : x ∈ Subtype.val ⁻¹' Iic t <;> simp [hx]
    have hbv : BoundedVariationOn χ univ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_)
      have hstep : ∀ i ∈ Finset.range n,
          edist (χ (u (i + 1))) (χ (u i)) = ENNReal.ofReal (χ (u i) - χ (u (i + 1))) :=
        fun i _ ↦ by
          rw [edist_dist, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hanti (hu (Nat.le_succ i))))]
      rw [Finset.sum_congr rfl hstep, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hanti (hu (Nat.le_succ i))), Finset.sum_range_sub' (fun i ↦ χ (u i)),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hχ_mem (u 0)).2, (hχ_mem (u n)).1])
    have heq := h ⟨χ, hbv⟩
    change ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Ico01 → ℝ) x ∂μ₁ =
      ∫ x, (Subtype.val ⁻¹' Iic t).indicator (1 : Ico01 → ℝ) x ∂μ₂ at heq
    rw [integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      integral_indicator_one (measurableSet_Iic.preimage measurable_subtypeVal),
      Measure.real, Measure.real] at heq
    rw [liftIcoMeasure_apply _ measurableSet_Iic, liftIcoMeasure_apply _ measurableSet_Iic]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp heq
  rw [← restrictIcoMeasure_liftIcoMeasure μ₁, ← restrictIcoMeasure_liftIcoMeasure μ₂, hlift]

/-- One-step transfer-operator adjointness against any `lam`-conformal measure `ν` on
`Set.Ico (0 : ℝ) 1` for bounded measurable test functions. -/
theorem IsPiecewiseMonotoneWith.integral_intervalTransferOp_mul_eq
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    {φ : ℝ → ℝ} {lam : ℝ} {ν : Measure (Set.Ico (0 : ℝ) 1)}
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_bdd : ∃ Cw, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ Cw)
    {v : Set.Ico (0 : ℝ) 1 → ℝ} (hv_meas : Measurable v)
    (hv_bdd : ∃ Cv, ∀ x : Set.Ico (0 : ℝ) 1, |v x| ≤ Cv) :
    ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val * v x ∂ν =
      lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val * v (restrictIcoMap T x) ∂ν := by
  obtain ⟨Cw, hCw⟩ := hw_bdd
  obtain ⟨Cv, hCv⟩ := hv_bdd
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0 ⟨le_rfl, zero_lt_one⟩)
  let w' : ℝ → ℝ := extendIco (fun y : Ico01 ↦ w y.val * v (restrictIcoMap T y))
  have hw'_meas : Measurable w' :=
    measurable_extendIco
      ((hw_meas.comp measurable_subtypeVal).mul (hv_meas.comp hd.measurable_restrictIcoMap))
  have hw'_bdd : ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w' x| ≤ C := ⟨Cw * Cv, fun x hx ↦ by
    dsimp only [w']
    rw [extendIco_of_mem _ hx, abs_mul]
    exact mul_le_mul (hCw x hx) (hCv _) (abs_nonneg _) hCw0⟩
  have hLw' : ∀ x : Ico01,
      intervalTransferOp T φ w' x.val = intervalTransferOp T φ w x.val * v x := fun x ↦ by
    rw [intervalTransferOp_def, intervalTransferOp_def,
      finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_Ico x.val),
      finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_Ico x.val), Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨hyI, hyx⟩ := (hd.finite_preimage_Ico x.val).mem_toFinset.mp hy
    have hTy : restrictIcoMap T ⟨y, hyI⟩ = x :=
      Subtype.ext ((coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico ⟨y, hyI⟩).trans hyx)
    dsimp only [w']
    rw [extendIco_of_mem _ hyI, hTy]
    ring
  have hconf := hν_conf w' hw'_meas hw'_bdd
  rw [integral_congr_ae (Eventually.of_forall hLw')] at hconf
  refine hconf.trans (congrArg (lam * ·) (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
  dsimp only [w']
  exact extendIco_coe _ x

/-- Iterated adjointness of `lam⁻¹ • intervalTransferCLM hd hφ_bv` against a `lam`-conformal
measure `ν` on `Set.Ico (0 : ℝ) 1`. -/
theorem IsPiecewiseMonotoneWith.integral_pow_smul_intervalTransferCLM_mul_eq
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    {φ : ℝ → ℝ} (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure (Set.Ico (0 : ℝ) 1)}
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν)
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    {v : Set.Ico (0 : ℝ) 1 → ℝ} (hv_meas : Measurable v)
    (hv_bdd : ∃ Cv, ∀ x : Set.Ico (0 : ℝ) 1, |v x| ≤ Cv) (n : ℕ) :
    ∫ x : Set.Ico (0 : ℝ) 1,
        (((lam⁻¹ • intervalTransferCLM hd hφ_bv) ^ n) w) x * v x ∂ν =
      ∫ x : Set.Ico (0 : ℝ) 1, w x * v ((restrictIcoMap T)^[n] x) ∂ν := by
  induction n generalizing v with
  | zero => simp
  | succ k ih =>
    set L := lam⁻¹ • intervalTransferCLM hd hφ_bv
    set u : BV01 := (L ^ k) w
    have hpow : (L ^ (k + 1)) w = L u := by rw [pow_succ']; rfl
    have hu_meas : Measurable (extendIco (u : Ico01 → ℝ)) :=
      measurable_extendIco (measurable_boundedVariationFun u)
    have hu_bdd : ∃ Cu, ∀ x ∈ Ico (0 : ℝ) 1, |extendIco (u : Ico01 → ℝ) x| ≤ Cu :=
      ⟨u.supNorm, fun x hx ↦ by
        rw [extendIco_of_mem _ hx]
        simpa [Real.norm_eq_abs] using u.norm_apply_le_supNorm ⟨x, hx⟩⟩
    have h1 := hd.integral_intervalTransferOp_mul_eq hν_conf hu_meas hu_bdd hv_meas hv_bdd
    have hstep : ∫ x : Ico01, (L u) x * v x ∂ν =
        ∫ x : Ico01, u x * v (restrictIcoMap T x) ∂ν := by
      have hLu : ∀ x : Ico01,
          (L u) x * v x = lam⁻¹ * (intervalTransferOp T φ (extendIco u) x.val * v x) :=
        fun x ↦ by
          change (lam⁻¹ * intervalTransferCLM hd hφ_bv u x) * v x = _
          rw [intervalTransferCLM_apply_eq_of_eqOn hd hφ_bv u (extendIco_coe u) x]
          ring
      rw [integral_congr_ae (Eventually.of_forall hLu), integral_const_mul, h1]
      have hext : ∫ x : Ico01, extendIco (u : Ico01 → ℝ) x.val * v (restrictIcoMap T x) ∂ν =
          ∫ x : Ico01, u x * v (restrictIcoMap T x) ∂ν :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [extendIco_coe (u : Ico01 → ℝ) x])
      rw [hext, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    obtain ⟨Cv, hCv⟩ := hv_bdd
    have hih := ih (v := fun x ↦ v (restrictIcoMap T x))
      (hv_meas.comp hd.measurable_restrictIcoMap) ⟨Cv, fun x ↦ hCv _⟩
    rw [hpow, hstep]
    refine hih.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    dsimp only; rw [← Function.iterate_succ_apply' (restrictIcoMap T) k x]

/-- One-step transfer-operator adjointness for the normalized potential `normalizedPotential T φ
lam h` against the equilibrium measure `m = ν.withDensity (ENNReal.ofReal ∘ h)`. -/
theorem IsPiecewiseMonotoneWith.integral_intervalTransferOp_normalizedPotential_mul_eq
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    {φ : ℝ → ℝ} (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure (Set.Ico (0 : ℝ) 1)}
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν)
    {h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ} (hh_pos : ∀ x, 0 < h x)
    (u : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    {v : Set.Ico (0 : ℝ) 1 → ℝ} (hv_meas : Measurable v)
    (hv_bdd : ∃ Cv, ∀ x : Set.Ico (0 : ℝ) 1, |v x| ≤ Cv) :
    let ψ := normalizedPotential T φ lam h
    let m := ν.withDensity (fun x ↦ ENNReal.ofReal (h x))
    ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T ψ (extendIco u) x.val * v x ∂m =
      ∫ x : Set.Ico (0 : ℝ) 1, u x * v (restrictIcoMap T x) ∂m := by
  intro ψ m
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (hh_pos x).le
  have h1 := hd.integral_pow_smul_intervalTransferCLM_mul_eq hφ_bv hlam hν_conf (h * u)
    hv_meas hv_bdd 1
  simp only [pow_one, Function.iterate_one] at h1
  rw [integral_withDensity_bv' hh_nn, integral_withDensity_bv' hh_nn]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    (h1.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
  · dsimp only
    rw [intervalTransferOp_def,
      finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_Ico x.val)]
    have hsum_eq : ∑ y ∈ (hd.finite_preimage_Ico x.val).toFinset,
        Real.exp (ψ y) * extendIco (u : Ico01 → ℝ) y =
        (h x)⁻¹ * (lam⁻¹ * intervalTransferCLM hd hφ_bv (h * u) x) := by
      rw [intervalTransferCLM_apply_eq_of_eqOn hd hφ_bv (h * u) (extendIco_coe (h * u)) x,
        intervalTransferOp_def, finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_Ico x.val),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨hyI, hyx⟩ := (hd.finite_preimage_Ico x.val).mem_toFinset.mp hy
      have hTy : restrictIcoMap T ⟨y, hyI⟩ = x :=
        Subtype.ext ((coe_restrictIcoMap_of_mapsTo hd.mapsTo_Ico ⟨y, hyI⟩).trans hyx)
      dsimp only [ψ]
      rw [normalizedPotential_of_mem T φ lam h hyI, Real.exp_sub, Real.exp_add, Real.exp_sub,
        Real.exp_log hlam, Real.exp_log (hh_pos ⟨y, hyI⟩),
        Real.exp_log (hh_pos (restrictIcoMap T ⟨y, hyI⟩)), hTy,
        extendIco_of_mem (u : Ico01 → ℝ) hyI,
        extendIco_of_mem (⇑h * ⇑u) hyI, Pi.mul_apply]
      field_simp [hlam.ne', (hh_pos x).ne', (hh_pos ⟨y, hyI⟩).ne']
    rw [hsum_eq, ← mul_assoc (h x), ← mul_assoc (h x) (h x)⁻¹, mul_inv_cancel₀ (hh_pos x).ne',
      one_mul]
    rfl
  · dsimp only; rw [BoundedVariationFun.mul_apply]; ring

private lemma bv_l1_correlation_decay_of_bounded_measurable
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    {φ : ℝ → ℝ} (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν)
    {h : BV01} {a : ℝ} (ha : 0 < a) (ha_le : ∀ x, a ≤ h x)
    {C₀ ρ : ℝ} (hC₀ : 0 < C₀) (hρ_nn : 0 ≤ ρ)
    (hgap : ∀ (w : BV01) (n : ℕ),
      ‖((lam⁻¹ • intervalTransferCLM hd hφ_bv) ^ n) w - (∫ y, w y ∂ν) • h‖ ≤
        C₀ * ρ ^ n * ‖w‖)
    (u : BV01) {g : Ico01 → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ K, ∀ x : Ico01, |g x| ≤ K) (n : ℕ) :
    let m := ν.withDensity (fun x ↦ ENNReal.ofReal (h x))
    |∫ x, u x * g ((restrictIcoMap T)^[n] x) ∂m - (∫ x, u x ∂m) * (∫ x, g x ∂m)| ≤
      (C₀ * ‖h‖ * a⁻¹) * ρ ^ n * ‖u‖ * ∫ x, |g x| ∂m := by
  intro m
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (ha.trans_le (ha_le x)).le
  set L := lam⁻¹ • intervalTransferCLM hd hφ_bv
  have h1 := hd.integral_pow_smul_intervalTransferCLM_mul_eq hφ_bv hlam hν_conf (h * u)
    hg_meas hg_bdd n
  have hlhs : ∫ x, u x * g ((restrictIcoMap T)^[n] x) ∂m =
      ∫ x, ((L ^ n) (h * u)) x * g x ∂ν := by
    rw [integral_withDensity_bv' hh_nn]
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [BoundedVariationFun.mul_apply, mul_assoc])).trans h1.symm
  have hrhs : (∫ x, u x ∂m) * (∫ x, g x ∂m) =
      ∫ x, ((∫ y, (h * u) y ∂ν) • h) x * g x ∂ν := by
    rw [integral_withDensity_bv' hh_nn, integral_withDensity_bv' hh_nn, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [BoundedVariationFun.smul_apply, smul_eq_mul]
      simp_rw [BoundedVariationFun.mul_apply, mul_assoc])
  set r : BV01 := (L ^ n) (h * u) - (∫ y, (h * u) y ∂ν) • h
  obtain ⟨K, hK⟩ := hg_bdd
  have hr_int : Integrable (fun x : Ico01 ↦ ((L ^ n) (h * u)) x * g x) ν :=
    Integrable.of_bound
      ((measurable_boundedVariationFun ((L ^ n) (h * u))).mul hg_meas).aestronglyMeasurable
      (‖(L ^ n) (h * u)‖ * K) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using ((L ^ n) (h * u)).norm_apply_le_norm x)
          (hK x) (abs_nonneg _) (norm_nonneg _))
  have hh_int : Integrable (fun x : Ico01 ↦ ((∫ y, (h * u) y ∂ν) • h) x * g x) ν :=
    Integrable.of_bound
      ((measurable_boundedVariationFun ((∫ y, (h * u) y ∂ν) • h)).mul hg_meas).aestronglyMeasurable
      (‖(∫ y, (h * u) y ∂ν) • h‖ * K) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (by simpa [Real.norm_eq_abs] using ((∫ y, (h * u) y ∂ν) • h).norm_apply_le_norm x)
          (hK x) (abs_nonneg _) (norm_nonneg _))
  have hg_abs_meas : Measurable fun x : Ico01 ↦ |g x| := continuous_abs.measurable.comp hg_meas
  have hg_abs_int : Integrable (fun x : Ico01 ↦ |g x|) ν :=
    Integrable.of_bound hg_abs_meas.aestronglyMeasurable K
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hK x)
  have hsub : ∫ x, u x * g ((restrictIcoMap T)^[n] x) ∂m - (∫ x, u x ∂m) * (∫ x, g x ∂m) =
      ∫ x, r x * g x ∂ν := by
    rw [hlhs, hrhs, ← integral_sub hr_int hh_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [r]; rw [BoundedVariationFun.sub_apply, sub_mul])
  have hrg_abs_int : Integrable (fun x : Ico01 ↦ |r x * g x|) ν :=
    ((hr_int.sub hh_int).norm).congr (Eventually.of_forall fun x ↦ by
      dsimp only [r]
      rw [Real.norm_eq_abs, Pi.sub_apply, BoundedVariationFun.sub_apply, sub_mul])
  have hbound_ν : |∫ x, r x * g x ∂ν| ≤ ‖r‖ * ∫ x, |g x| ∂ν := by
    calc |∫ x, r x * g x ∂ν|
        ≤ ∫ x, |r x * g x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖r‖ * |g x| ∂ν := by
          refine integral_mono hrg_abs_int (hg_abs_int.const_mul _) fun x ↦ ?_
          dsimp only; rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using r.norm_apply_le_norm x) (abs_nonneg _)
      _ = ‖r‖ * ∫ x, |g x| ∂ν := integral_const_mul _ _
  have hm_abs : a * ∫ x, |g x| ∂ν ≤ ∫ x, |g x| ∂m := by
    rw [integral_withDensity_bv' hh_nn, ← integral_const_mul]
    have hm_int : Integrable (fun x : Ico01 ↦ h x * |g x|) ν :=
      Integrable.of_bound ((measurable_boundedVariationFun h).mul hg_abs_meas).aestronglyMeasurable
        (‖h‖ * K) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using h.norm_apply_le_norm x)
            (hK x) (abs_nonneg _) (norm_nonneg _))
    exact integral_mono (hg_abs_int.const_mul a) hm_int fun x ↦
      mul_le_mul_of_nonneg_right (ha_le x) (abs_nonneg _)
  have hν_le_m : ∫ x, |g x| ∂ν ≤ a⁻¹ * ∫ x, |g x| ∂m := by
    rw [← le_div_iff₀' ha] at hm_abs
    simpa [div_eq_inv_mul] using hm_abs
  have hr_le : ‖r‖ ≤ C₀ * ρ ^ n * (‖h‖ * ‖u‖) :=
    (hgap (h * u) n).trans (mul_le_mul_of_nonneg_left (BoundedVariationFun.norm_mul_le h u)
      (mul_nonneg hC₀.le (pow_nonneg hρ_nn n)))
  rw [hsub]
  calc |∫ x, r x * g x ∂ν|
      ≤ ‖r‖ * ∫ x, |g x| ∂ν := hbound_ν
    _ ≤ (C₀ * ρ ^ n * (‖h‖ * ‖u‖)) * (a⁻¹ * ∫ x, |g x| ∂m) :=
        mul_le_mul hr_le hν_le_m (integral_nonneg fun _ ↦ abs_nonneg _)
          (mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hρ_nn n))
            (mul_nonneg (norm_nonneg h) (norm_nonneg u)))
    _ = (C₀ * ‖h‖ * a⁻¹) * ρ ^ n * ‖u‖ * ∫ x, |g x| ∂m := by ring

/-- **BV-vs-$L^1$ exponential decay of correlations from an RPF eigenpair**: given a conformal
probability measure `ν`, a strictly positive $BV$ eigenfunction `h` (`a ≤ h`, `∫ h dν = 1`)
satisfying the $BV$ exponential spectral gap, the equilibrium measure
`m := ν.withDensity (ENNReal.ofReal ∘ h)` exhibits exponential decay of correlations against
arbitrary `u ∈ BV([0, 1))` and `g ∈ L¹(m)` for all `n : ℕ` (including `n = 0`). -/
theorem IsPiecewiseMonotoneWith.bv_l1_correlation_decay_of_eigenpair
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    {φ : ℝ → ℝ} (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hν_conf : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Set.Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        lam * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν)
    {h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ} {a : ℝ} (ha : 0 < a) (ha_le : ∀ x, a ≤ h x)
    (hνh : ∫ x, h x ∂ν = 1)
    (hpt_h : ∀ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ (extendIco h) x.val = lam * h x)
    {C₀ ρ : ℝ} (hC₀ : 0 < C₀) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (n : ℕ),
      ‖((lam⁻¹ • intervalTransferCLM hd hφ_bv) ^ n) w - (∫ y, w y ∂ν) • h‖ ≤
        C₀ * ρ ^ n * ‖w‖) :
    let m := ν.withDensity (fun x ↦ ENNReal.ofReal (h x))
    0 < C₀ * ‖h‖ * a⁻¹ ∧
    MeasurePreserving (restrictIcoMap T) m m ∧
    ∀ (u : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (g : Set.Ico (0 : ℝ) 1 → ℝ),
      Integrable g m → ∀ n : ℕ,
        |∫ x, u x * g ((restrictIcoMap T)^[n] x) ∂m - (∫ x, u x ∂m) * (∫ x, g x ∂m)| ≤
          (C₀ * ‖h‖ * a⁻¹) * ρ ^ n * ‖u‖ * ∫ x, |g x| ∂m := by
  intro m
  have hh_pos : ∀ x, 0 < h x := fun x ↦ ha.trans_le (ha_le x)
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (hh_pos x).le
  have hh_norm_pos : 0 < ‖h‖ := by
    let x0 : Ico01 := ⟨0, le_rfl, zero_lt_one⟩
    have hx0 := ha.trans_le (ha_le x0)
    have hnorm : |h x0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_apply_le_norm x0
    exact hx0.trans_le ((le_abs_self (h x0)).trans hnorm)
  have hC_pos : 0 < C₀ * ‖h‖ * a⁻¹ := by positivity
  have hm_prob : IsProbabilityMeasure m := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_boundedVariationFun h)
        (Eventually.of_forall hh_nn),
      hνh, ENNReal.ofReal_one]⟩
  have hm_mp : MeasurePreserving (restrictIcoMap T) m m := by
    refine ⟨hd.measurable_restrictIcoMap, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hd.measurable_restrictIcoMap hA]
    have h1 := hd.integral_intervalTransferOp_mul_eq hν_conf
      (measurable_extendIco (measurable_boundedVariationFun h))
      ⟨h.supNorm, fun x hx ↦ by
        rw [extendIco_of_mem _ hx]
        simpa [Real.norm_eq_abs] using h.norm_apply_le_supNorm ⟨x, hx⟩⟩
      (v := A.indicator 1) (measurable_const.indicator hA)
      ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
    have hL : ∫ x : Ico01, intervalTransferOp T φ (extendIco h) x.val * A.indicator 1 x ∂ν =
        lam * (m A).toReal := by
      have hL1 : (fun x : Ico01 ↦
            intervalTransferOp T φ (extendIco h) x.val * A.indicator 1 x) =
          fun x : Ico01 ↦ lam * (h x * A.indicator 1 x) := funext fun x ↦ by
        rw [hpt_h x, mul_assoc]
      rw [hL1, integral_const_mul, ← integral_withDensity_bv' hh_nn,
        integral_indicator_one hA, Measure.real]
    have hR : ∫ x : Ico01, extendIco (h : Ico01 → ℝ) x.val * A.indicator 1 (restrictIcoMap T x) ∂ν =
        (m (restrictIcoMap T ⁻¹' A)).toReal := by
      have hR1 : (fun x : Ico01 ↦
            extendIco (h : Ico01 → ℝ) x.val * A.indicator 1 (restrictIcoMap T x)) =
          fun x : Ico01 ↦ h x * (restrictIcoMap T ⁻¹' A).indicator 1 x := funext fun x ↦ by
        rw [extendIco_coe (h : Ico01 → ℝ) x]
        by_cases hx : restrictIcoMap T x ∈ A <;> simp [hx]
      rw [hR1, ← integral_withDensity_bv' hh_nn,
        integral_indicator_one (hA.preimage hd.measurable_restrictIcoMap), Measure.real]
    rw [hL, hR] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top m _) (measure_ne_top m _)).mp
      (mul_left_cancel₀ hlam.ne' h1.symm)
  refine ⟨hC_pos, hm_mp, fun u g hg n ↦ ?_⟩
  let g₀ : Ico01 → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.measurable_mk
  have hg_ae : g =ᵐ[m] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ m := hg.congr hg_ae
  have hm_mp_n : MeasurePreserving ((restrictIcoMap T)^[n]) m m := hm_mp.iterate n
  have hg_ae_n : (fun x ↦ g ((restrictIcoMap T)^[n] x)) =ᵐ[m]
      fun x ↦ g₀ ((restrictIcoMap T)^[n] x) :=
    hm_mp_n.quasiMeasurePreserving.ae_eq_comp hg_ae
  have hgu_ae : (fun x ↦ u x * g ((restrictIcoMap T)^[n] x)) =ᵐ[m]
      fun x ↦ u x * g₀ ((restrictIcoMap T)^[n] x) :=
    hg_ae_n.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have h_eq1 : ∫ x, u x * g ((restrictIcoMap T)^[n] x) ∂m =
      ∫ x, u x * g₀ ((restrictIcoMap T)^[n] x) ∂m := integral_congr_ae hgu_ae
  have h_eq2 : ∫ x, g x ∂m = ∫ x, g₀ x ∂m := integral_congr_ae hg_ae
  have h_eq3 : ∫ x, |g x| ∂m = ∫ x, |g₀ x| ∂m :=
    integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h_eq1, h_eq2, h_eq3]
  let g_k : ℕ → Ico01 → ℝ := fun k x ↦ if |g₀ x| ≤ (k : ℝ) then g₀ x else 0
  have hg₀_abs_meas : Measurable fun x : Ico01 ↦ |g₀ x| :=
    continuous_abs.measurable.comp hg₀_meas
  have hgk_meas : ∀ k, Measurable (g_k k) := fun k ↦
    hg₀_meas.ite (measurableSet_le hg₀_abs_meas measurable_const) measurable_const
  have hgk_bdd : ∀ k, ∃ K, ∀ x, |g_k k x| ≤ K := fun k ↦ ⟨(k : ℝ), fun x ↦ by
    dsimp only [g_k]; split_ifs with hle
    · exact hle
    · simp⟩
  have hgk_le_abs : ∀ k x, |g_k k x| ≤ |g₀ x| := fun k x ↦ by
    simp only [g_k]; split_ifs with hle
    · exact le_rfl
    · simp
  have hgk_tendsto : ∀ x, Tendsto (fun k ↦ g_k k x) atTop (𝓝 (g₀ x)) := fun x ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨⌈|g₀ x|⌉₊, fun k hk ↦ by
      have hk_le : |g₀ x| ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      simp [g_k, hk_le]⟩)
  have hbound_k : ∀ k,
      |∫ x, u x * g_k k ((restrictIcoMap T)^[n] x) ∂m - (∫ x, u x ∂m) * (∫ x, g_k k x ∂m)| ≤
        (C₀ * ‖h‖ * a⁻¹) * ρ ^ n * ‖u‖ * ∫ x, |g₀ x| ∂m := fun k ↦ by
    have hk := bv_l1_correlation_decay_of_bounded_measurable hd hφ_bv hlam hν_conf ha ha_le hC₀
      hρ.1.le hgap u (hgk_meas k) (hgk_bdd k) n
    have hint_le : ∫ x, |g_k k x| ∂m ≤ ∫ x, |g₀ x| ∂m := by
      refine integral_mono ?_ hg₀_int.abs (hgk_le_abs k)
      exact Integrable.of_bound (continuous_abs.measurable.comp (hgk_meas k)).aestronglyMeasurable
        (k : ℝ) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          dsimp only [g_k]; split_ifs with hle
          · exact hle
          · simp)
    have hcoeff_nn : 0 ≤ (C₀ * ‖h‖ * a⁻¹) * ρ ^ n * ‖u‖ :=
      mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hρ.1.le n)) (norm_nonneg u)
    exact hk.trans (mul_le_mul_of_nonneg_left hint_le hcoeff_nn)
  have hcomp_int : Integrable (fun x ↦ g₀ ((restrictIcoMap T)^[n] x)) m := by
    have hg₀' : Integrable g₀ (Measure.map ((restrictIcoMap T)^[n]) m) := by
      rwa [hm_mp_n.map_eq]
    exact (integrable_map_measure hg₀'.aestronglyMeasurable
      (hd.measurable_restrictIcoMap.iterate n).aemeasurable).mp hg₀'
  have htend1 : Tendsto (fun k ↦ ∫ x, u x * g_k k ((restrictIcoMap T)^[n] x) ∂m) atTop
      (𝓝 (∫ x, u x * g₀ ((restrictIcoMap T)^[n] x) ∂m)) := by
    have hcomp_abs : Integrable (fun x ↦ ‖u‖ * |g₀ ((restrictIcoMap T)^[n] x)|) m :=
      hcomp_int.abs.const_mul ‖u‖
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x ↦ ‖u‖ * |g₀ ((restrictIcoMap T)^[n] x)|)
      (fun k ↦ ((measurable_boundedVariationFun u).mul ((hgk_meas k).comp
        (hd.measurable_restrictIcoMap.iterate n))).aestronglyMeasurable)
      hcomp_abs (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.mul (hgk_tendsto _))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using u.norm_apply_le_norm x)
      (hgk_le_abs k _) (abs_nonneg _) (norm_nonneg _)
  have htend2 : Tendsto (fun k ↦ ∫ x, g_k k x ∂m) atTop (𝓝 (∫ x, g₀ x ∂m)) :=
    tendsto_integral_of_dominated_convergence (bound := fun x ↦ |g₀ x|)
      (fun k ↦ (hgk_meas k).aestronglyMeasurable) hg₀_int.abs
      (fun k ↦ Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hgk_le_abs k x)
      (Eventually.of_forall hgk_tendsto)
  have htend_lhs : Tendsto (fun k ↦
      |∫ x, u x * g_k k ((restrictIcoMap T)^[n] x) ∂m - (∫ x, u x ∂m) * (∫ x, g_k k x ∂m)|)
      atTop (𝓝 |∫ x, u x * g₀ ((restrictIcoMap T)^[n] x) ∂m - (∫ x, u x ∂m) * (∫ x, g₀ x ∂m)|) :=
    (htend1.sub (tendsto_const_nhds.mul htend2)).abs
  exact le_of_tendsto htend_lhs (Eventually.of_forall hbound_k)

/-- **General $BV$-vs-$L^1$ Exponential Decay of Correlations**: for a topologically exact
piecewise strictly monotone interval map `T` and a continuous bounded-variation potential `φ` on
`[0, 1)` satisfying `potentialTopRate T φ < transferVolRate T φ`, the unique equilibrium measure
`m` satisfies exponential $BV$-vs-$L^1$ decay of correlations for all `u ∈ BV([0, 1))`, all
`g ∈ L¹(m)`, and all `n : ℕ`. -/
theorem IsPiecewiseMonotoneWith.exists_bv_l1_correlation_decay
    {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Set.Ico (0 : ℝ) 1)) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ico (0 : ℝ) 1))
    (hφ_bv : BoundedVariationOn φ (Set.Ico (0 : ℝ) 1))
    (hgap : potentialTopRate T φ < transferVolRate T φ) :
    ∃ m : Measure (Set.Ico (0 : ℝ) 1),
      IsProbabilityMeasure m ∧ (∀ y : Set.Ico (0 : ℝ) 1, m {y} = 0) ∧
      MeasurePreserving (restrictIcoMap T) m m ∧
      intervalMeasureFreeEnergy T φ m = intervalVariationalPressure T φ ∧
      ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (u : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (g : Set.Ico (0 : ℝ) 1 → ℝ),
          Integrable g m → ∀ n : ℕ,
            |∫ x, u x * g ((restrictIcoMap T)^[n] x) ∂m -
                (∫ x, u x ∂m) * (∫ x, g x ∂m)| ≤
              C * ρ ^ n * ‖u‖ * ∫ x, |g x| ∂m := by
  obtain ⟨hlam, ν, h, hν_prob, hν_na, _, hν_conf, hCLM_h, hpt_h, hνh,
    ⟨a, ha_pos, ha_le⟩, _, ⟨C₀, hC₀_pos, ρ, hρ_mem, hgap_bv⟩, _⟩ :=
    hd.exists_ruellePerronFrobenius_bv hex hφ_cont hφ_bv hgap
  obtain ⟨m', hm'_prob, _, hm'_mp, _, hm'_free, hpress, _, _⟩ :=
    hd.variationalPrinciple_and_ekp_bv hex hφ_cont hφ_bv hgap
  set lam := transferVolRate T φ
  set m := ν.withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hh_pos : ∀ x, 0 < h x := fun x ↦ ha_pos.trans_le (ha_le x)
  obtain ⟨hm_prob, hm_na, hm_mp, _⟩ :=
    hd.measurePreserving_withDensity_of_eigenpair hlam hν_na hν_conf hh_pos hνh hpt_h
  have hcons : ∀ w : BV01, ∫ x, (lam⁻¹ • intervalTransferCLM hd hφ_bv) w x ∂ν = ∫ x, w x ∂ν :=
    fun w ↦ by
      have h1 := hν_conf (extendIco w) (measurable_extendIco (measurable_boundedVariationFun w))
        ⟨w.supNorm, fun x hx ↦ by
          rw [extendIco_of_mem _ hx]
          simpa [Real.norm_eq_abs] using w.norm_apply_le_supNorm ⟨x, hx⟩⟩
      rw [integral_congr_ae (Eventually.of_forall fun x ↦ extendIco_coe (w : Ico01 → ℝ) x)] at h1
      calc ∫ x, (lam⁻¹ • intervalTransferCLM hd hφ_bv) w x ∂ν
          = lam⁻¹ * ∫ x, intervalTransferOp T φ (extendIco w) x.val ∂ν := by
              rw [← integral_const_mul]
              exact integral_congr_ae (Eventually.of_forall fun x ↦ by
                change lam⁻¹ * intervalTransferCLM hd hφ_bv w x = _
                rw [intervalTransferCLM_apply_eq_of_eqOn hd hφ_bv w (extendIco_coe w) x])
        _ = lam⁻¹ * (lam * ∫ x, w x ∂ν) := by rw [h1]
        _ = ∫ x, w x ∂ν := inv_mul_cancel_left₀ hlam.ne' _
  have hLh : (lam⁻¹ • intervalTransferCLM hd hφ_bv) h = h := by
    change lam⁻¹ • intervalTransferCLM hd hφ_bv h = h
    rw [hCLM_h, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  obtain ⟨C₁, _, hres⟩ :=
    hd.dual_bv_resolvent_bound hφ_bv hlam hcons ha_pos ha_le hLh hνh hρ_mem.1.le hρ_mem.2 hgap_bv
  have hpin := (hd.dual_bv_pinsker_and_branch_discrepancy hex hφ_cont hφ_bv hlam ha_pos ha_le
    hpt_h hm'_mp).2.2
  have hm_eq_m' : m' = m := measure_eq_of_forall_bv_integral_eq' fun f ↦ by
    have h0 : ∀ g : BV01,
        |∫ x, (intervalTransferOp T (normalizedPotential T φ lam h) (extendIco g) x.val -
          g x) ∂m'| ≤ 0 * ‖g‖ := fun g ↦ by
      have hg := hpin g
      rw [hm'_free, sub_self, mul_zero, Real.sqrt_zero, mul_zero] at hg
      simpa using hg
    have hb := hres m' 0 le_rfl h0 f
    rw [mul_zero, zero_mul] at hb
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)
  have hm_free : intervalMeasureFreeEnergy T φ m = intervalVariationalPressure T φ := by
    rw [← hm_eq_m', hm'_free, hpress]
  obtain ⟨hC_pos, _, hdec⟩ :=
    hd.bv_l1_correlation_decay_of_eigenpair hφ_bv hlam hν_conf ha_pos ha_le hνh hpt_h
      hC₀_pos hρ_mem hgap_bv
  exact ⟨m, hm_prob, hm_na, hm_mp, hm_free,
    C₀ * ‖h‖ * a⁻¹, hC_pos, ρ, hρ_mem, hdec⟩

end GeneralCorrelationDecay

/-! ### Section 2: Integer $\beta$-Transformations `betaMap (p : ℝ)` ($2 \le p$) -/

section BetaNatCorrelationDecay

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

/-- Explicit transfer-operator formula for an integer $\beta$-transformation `betaMap (p : ℝ)`
(`1 ≤ p`) and zero potential on `[0, 1)`. -/
theorem intervalTransferOp_betaMap_natCast {p : ℕ} (hp : 1 ≤ p) (w : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    intervalTransferOp (betaMap (p : ℝ)) 0 w x = ∑ k : Fin p, w ((x + (k : ℝ)) / (p : ℝ)) := by
  classical
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  let g : Fin p → ℝ := fun k ↦ (x + (k : ℝ)) / (p : ℝ)
  have hg_inj : Injective g := fun k₁ k₂ h ↦ by
    dsimp only [g] at h
    have h1 : x + (k₁ : ℝ) = x + (k₂ : ℝ) := by
      have := congrArg (· * (p : ℝ)) h
      simpa [div_mul_cancel₀ _ hp_pos.ne'] using this
    exact Fin.ext (by exact_mod_cast add_left_cancel h1)
  have hpre : {y ∈ Ico (0 : ℝ) 1 | betaMap (p : ℝ) y = x} =
      ((Finset.univ : Finset (Fin p)).image g : Set ℝ) := by
    ext y
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range, mem_ofPred_eq,
      betaMap_def]
    refine ⟨fun ⟨⟨hy0, hy1⟩, hyx⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hpy_nn : 0 ≤ (p : ℝ) * y := mul_nonneg hp_pos.le hy0
      have hpy_lt : (p : ℝ) * y < p := by nlinarith
      have hk_lt : ⌊(p : ℝ) * y⌋₊ < p := by
        exact_mod_cast (Nat.floor_le hpy_nn).trans_lt hpy_lt
      refine ⟨⟨⌊(p : ℝ) * y⌋₊, hk_lt⟩, ?_⟩
      have hfl : (⌊(p : ℝ) * y⌋ : ℝ) = (⌊(p : ℝ) * y⌋₊ : ℝ) := by
        rw [← Int.cast_natCast]
        exact congrArg Int.cast (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hpy_nn,
          by exact_mod_cast Nat.lt_floor_add_one ((p : ℝ) * y)⟩)
      have hfr : (p : ℝ) * y - (⌊(p : ℝ) * y⌋₊ : ℝ) = x := by
        change (p : ℝ) * y - (⌊(p : ℝ) * y⌋ : ℝ) = x at hyx
        rwa [← hfl]
      dsimp only [g]
      field_simp [hp_pos.ne']
      linarith
    · subst hk
      have hk_le : (k : ℝ) + 1 ≤ p := by exact_mod_cast k.isLt
      refine ⟨⟨div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) hp_pos.le,
        (div_lt_one hp_pos).mpr (by linarith [hx.2])⟩, ?_⟩
      dsimp only [g]
      rw [mul_div_cancel₀ _ hp_pos.ne', show x + (k : ℝ) = x + ((k : ℤ) : ℝ) by norm_cast,
        Int.fract_add_intCast, Int.fract_eq_self.mpr hx]
  rw [intervalTransferOp_def, hpre, finsum_mem_coe_finset,
    Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change Real.exp 0 * w (g k) = w ((x + (k : ℝ)) / (p : ℝ))
  rw [Real.exp_zero, one_mul]

/-- For every integer `p ≥ 1` and `x ∈ [0, 1)`,
`intervalTransferOp (betaMap (p : ℝ)) 0 (fun _ ↦ 1) x = p`. -/
theorem intervalTransferOp_betaMap_natCast_one {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    intervalTransferOp (betaMap (p : ℝ)) 0 (fun _ ↦ 1) x = (p : ℝ) := by
  rw [intervalTransferOp_betaMap_natCast hp (fun _ ↦ 1) hx]
  simp

/-- For every integer `p`, `potentialTopRate (betaMap (p : ℝ)) 0 = 1`. -/
theorem potentialTopRate_betaMap_natCast_zero {p : ℕ} :
    potentialTopRate (betaMap (p : ℝ)) 0 = 1 := by
  have hne : (Ico (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_lt_one⟩
  simp [potentialTopRate_def, show ∀ n, potentialTopGrowth (betaMap (p : ℝ)) 0 n = 1 from
    fun _ ↦ by simp [potentialTopGrowth_def, hne]]

/-- For every integer `p ≥ 1`, `transferVolRate (betaMap (p : ℝ)) 0 = (p : ℝ)`. -/
theorem transferVolRate_betaMap_natCast_zero {p : ℕ} (hp : 1 ≤ p) :
    transferVolRate (betaMap (p : ℝ)) 0 = (p : ℝ) := by
  have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hit : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1,
      (intervalTransferOp (betaMap (p : ℝ)) 0)^[n] 1 x = (p : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ k ih =>
      intro x hx; rw [Function.iterate_succ_apply']
      calc intervalTransferOp (betaMap (p : ℝ)) 0
            ((intervalTransferOp (betaMap (p : ℝ)) 0)^[k] 1) x
          = intervalTransferOp (betaMap (p : ℝ)) 0 (((p : ℝ) ^ k) • (1 : ℝ → ℝ)) x :=
            intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) (fun y hy ↦ by simp [ih y hy]) x
        _ = (p : ℝ) ^ k * intervalTransferOp (betaMap (p : ℝ)) 0 1 x :=
            intervalTransferOp_smul _ _ _ _ _
        _ = (p : ℝ) ^ (k + 1) := by
            rw [show (1 : ℝ → ℝ) = fun _ ↦ 1 from rfl,
              intervalTransferOp_betaMap_natCast_one hp hx, pow_succ]
  have hg : ∀ n, transferVolGrowth (betaMap (p : ℝ)) 0 n = (p : ℝ) ^ n := fun n ↦ by
    rw [transferVolGrowth_def, setIntegral_congr_fun measurableSet_Ico fun x hx ↦ hit n x hx,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_mul]
  rw [transferVolRate_def]
  exact (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    rw [hg n, ← Real.rpow_natCast, ← Real.rpow_mul hp_nn,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]⟩)).limsup_eq

/-- For every integer `p ≥ 2`, `potentialTopRate (betaMap (p : ℝ)) 0 < transferVolRate
(betaMap (p : ℝ)) 0`. -/
theorem potentialTopRate_lt_transferVolRate_betaMap_natCast_zero {p : ℕ} (hp : 2 ≤ p) :
    potentialTopRate (betaMap (p : ℝ)) 0 < transferVolRate (betaMap (p : ℝ)) 0 := by
  rw [potentialTopRate_betaMap_natCast_zero, transferVolRate_betaMap_natCast_zero (by omega)]
  exact_mod_cast (by omega : 1 < p)

private lemma mem_betaBranch_natCast_iff {p : ℕ} (hp : 1 ≤ p) (k : Fin p) {y : ℝ} :
    y ∈ betaBranch (p : ℝ) k.val ↔ y ∈ Ico ((k : ℝ) / (p : ℝ)) (((k : ℝ) + 1) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hle : ((k : ℝ) + 1) / (p : ℝ) ≤ 1 :=
    (div_le_one hp_pos).mpr (by exact_mod_cast k.isLt)
  rw [betaBranch_of_pos hp_pos, min_eq_left hle]

/-- Elementary Lebesgue change-of-variables on each branch `[k / p, (k + 1) / p)` of
`betaMap (p : ℝ)` (`1 ≤ p`). -/
theorem setIntegral_betaBranch_natCast {p : ℕ} (hp : 1 ≤ p) (k : Fin p) (w v : ℝ → ℝ) :
    ∫ x in Set.Ico (0 : ℝ) 1, ((p : ℝ)⁻¹ * w ((x + (k : ℝ)) / (p : ℝ))) * v x =
      ∫ y in Set.Ico ((k : ℝ) / (p : ℝ)) (((k : ℝ) + 1) / (p : ℝ)),
        w y * v (betaMap (p : ℝ) y) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  let J : Set ℝ := Ico ((k : ℝ) / (p : ℝ)) (((k : ℝ) + 1) / (p : ℝ))
  let f : ℝ → ℝ := fun y ↦ w y * v (betaMap (p : ℝ) y)
  let g : ℝ → ℝ := J.indicator f
  have hJ_iff : ∀ x : ℝ, (x + (k : ℝ)) / (p : ℝ) ∈ J ↔ x ∈ Ico (0 : ℝ) 1 := fun x ↦ by
    dsimp only [J]
    rw [mem_Ico, mem_Ico, div_le_div_iff_of_pos_right hp_pos, div_lt_div_iff_of_pos_right hp_pos]
    constructor <;> intro h <;> constructor <;> linarith
  have hbeta_eq : ∀ x ∈ Ico (0 : ℝ) 1, betaMap (p : ℝ) ((x + (k : ℝ)) / (p : ℝ)) = x :=
    fun x hx ↦ by
      rw [betaMap_def]; dsimp only
      rw [mul_div_cancel₀ _ hp_pos.ne',
        show x + (k : ℝ) = x + ((k : ℤ) : ℝ) by norm_cast, Int.fract_add_intCast,
        Int.fract_eq_self.mpr hx]
  have hcongr_Ico : EqOn (fun x ↦ ((p : ℝ)⁻¹ * w ((x + (k : ℝ)) / (p : ℝ))) * v x)
      (fun x ↦ (p : ℝ)⁻¹ * g ((x + (k : ℝ)) / (p : ℝ))) (Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only [g]
    rw [indicator_of_mem ((hJ_iff x).mpr hx)]
    dsimp only [f]
    rw [hbeta_eq x hx]
    ring
  have hcompl : ∀ x ∉ Ico (0 : ℝ) 1, (p : ℝ)⁻¹ * g ((x + (k : ℝ)) / (p : ℝ)) = 0 :=
    fun x hx ↦ by
      dsimp only [g]
      rw [indicator_of_notMem (mt (hJ_iff x).mp hx), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr_Ico,
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_const_mul,
    integral_add_right_eq_self (fun u ↦ g (u / (p : ℝ))) (k : ℝ),
    Measure.integral_comp_div g (p : ℝ), abs_of_pos hp_pos, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hp_pos.ne', one_mul, integral_indicator measurableSet_Ico]

/-- Elementary Lebesgue change-of-variables for `intervalTransferOp (betaMap (p : ℝ)) 0` on
`Set.Ico (0 : ℝ) 1` (`1 ≤ p`). -/
theorem setIntegral_intervalTransferOp_betaMap_natCast_mul {p : ℕ} (hp : 1 ≤ p)
    {w v : ℝ → ℝ}
    (hwv : IntegrableOn (fun y ↦ w y * v (betaMap (p : ℝ) y)) (Set.Ico (0 : ℝ) 1) volume) :
    ∫ x in Set.Ico (0 : ℝ) 1,
        ((p : ℝ)⁻¹ * intervalTransferOp (betaMap (p : ℝ)) 0 w x) * v x =
      ∫ x in Set.Ico (0 : ℝ) 1, w x * v (betaMap (p : ℝ) x) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hcongr : EqOn
      (fun x ↦ ((p : ℝ)⁻¹ * intervalTransferOp (betaMap (p : ℝ)) 0 w x) * v x)
      (fun x ↦ ∑ k : Fin p, ((p : ℝ)⁻¹ * w ((x + (k : ℝ)) / (p : ℝ))) * v x)
      (Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only
    rw [intervalTransferOp_betaMap_natCast hp w hx, Finset.mul_sum, Finset.sum_mul]
  have hint_term : ∀ k : Fin p,
      IntegrableOn (fun x ↦ ((p : ℝ)⁻¹ * w ((x + (k : ℝ)) / (p : ℝ))) * v x)
        (Ico (0 : ℝ) 1) volume := fun k ↦ by
    let J : Set ℝ := Ico ((k : ℝ) / (p : ℝ)) (((k : ℝ) + 1) / (p : ℝ))
    have hJ_sub : J ⊆ Ico (0 : ℝ) 1 := by
      rw [show J = betaBranch (p : ℝ) k.val from
        Set.ext fun _ ↦ (mem_betaBranch_natCast_iff hp k).symm]
      exact betaBranch_subset_Ico (p : ℝ) k.val
    have hJ_int : Integrable (J.indicator (fun y ↦ w y * v (betaMap (p : ℝ) y))) volume :=
      (hwv.mono_set hJ_sub).integrable_indicator measurableSet_Ico
    have hcomp_int : Integrable (fun x ↦ (p : ℝ)⁻¹ *
        J.indicator (fun y ↦ w y * v (betaMap (p : ℝ) y)) ((x + (k : ℝ)) / (p : ℝ))) volume :=
      ((hJ_int.comp_div hp_pos.ne').comp_add_right (k : ℝ)).const_mul (p : ℝ)⁻¹
    refine hcomp_int.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ico
    dsimp only
    have hxJ : (x + (k : ℝ)) / (p : ℝ) ∈ J := by
      dsimp only [J, mem_Ico]
      exact ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hp_pos.le,
        div_lt_div_of_pos_right (by linarith [hx.2]) hp_pos⟩
    have hbeta : betaMap (p : ℝ) ((x + (k : ℝ)) / (p : ℝ)) = x := by
      rw [betaMap_def]; dsimp only
      rw [mul_div_cancel₀ _ hp_pos.ne',
        show x + (k : ℝ) = x + ((k : ℤ) : ℝ) by norm_cast, Int.fract_add_intCast,
        Int.fract_eq_self.mpr hx]
    rw [indicator_of_mem hxJ, hbeta]; ring
  rw [setIntegral_congr_fun measurableSet_Ico hcongr,
    integral_finsetSum Finset.univ (fun k _ ↦ hint_term k)]
  have hsum_branches :
      (∑ k : Fin p, ∫ x in Ico (0 : ℝ) 1, ((p : ℝ)⁻¹ * w ((x + (k : ℝ)) / (p : ℝ))) * v x) =
      ∑ k : Fin p, ∫ y in betaBranch (p : ℝ) k.val, w y * v (betaMap (p : ℝ) y) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_betaBranch_natCast hp k w v,
      show Ico ((k : ℝ) / (p : ℝ)) (((k : ℝ) + 1) / (p : ℝ)) = betaBranch (p : ℝ) k.val from
        Set.ext fun _ ↦ (mem_betaBranch_natCast_iff hp k).symm]
  have hbi := integral_biUnion_finset (Finset.univ : Finset (Fin p))
    (fun (k : Fin p) _ ↦ (betaBranch_of_pos hp_pos k.val).symm ▸ measurableSet_Ico)
    (fun (_ : Fin p) _ (_ : Fin p) _ hne ↦ pairwise_disjoint_betaBranch (p : ℝ)
      (Fin.val_ne_of_ne hne))
    (fun (k : Fin p) _ ↦ hwv.mono_set (betaBranch_subset_Ico (p : ℝ) k.val))
  rw [hsum_branches, ← hbi]
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin p)), betaBranch (p : ℝ) k.val) =
      Ico (0 : ℝ) 1 := by
    ext y
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    refine ⟨fun ⟨k, hk⟩ ↦ betaBranch_subset_Ico _ _ hk, fun hy ↦ ?_⟩
    have hy_nn : 0 ≤ (p : ℝ) * y := mul_nonneg hp_pos.le hy.1
    have hy_lt : (p : ℝ) * y < p := by nlinarith [hy.2]
    have hk_lt : ⌊(p : ℝ) * y⌋₊ < p := by
      exact_mod_cast (Nat.floor_le hy_nn).trans_lt hy_lt
    refine ⟨⟨⌊(p : ℝ) * y⌋₊, hk_lt⟩, (mem_betaBranch_natCast_iff hp ⟨_, hk_lt⟩).mpr ?_⟩
    refine ⟨(div_le_iff₀ hp_pos).mpr ?_, (lt_div_iff₀ hp_pos).mpr ?_⟩
    · simpa only [mul_comm] using Nat.floor_le hy_nn
    · simpa only [mul_comm] using Nat.lt_floor_add_one ((p : ℝ) * y)
  rw [hunion]

private lemma liftIcoMeasure_restrictIcoMeasure_volume :
    liftIcoMeasure (restrictIcoMeasure (volume : Measure ℝ)) =
      (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
  ext A hA
  rw [liftIcoMeasure_apply _ hA, restrictIcoMeasure_apply _ (hA.preimage measurable_subtypeVal),
    Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]

private lemma restrictIcoMeasure_volume_conformal {p : ℕ} (hp : 1 ≤ p) :
    ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Ico01, intervalTransferOp (betaMap (p : ℝ)) 0 w x.val
          ∂(restrictIcoMeasure (volume : Measure ℝ)) =
        (p : ℝ) * ∫ x : Ico01, w x.val ∂(restrictIcoMeasure (volume : Measure ℝ)) := by
  rintro w hw ⟨C, hC⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hw_int : IntegrableOn w (Ico (0 : ℝ) 1) volume :=
    Integrable.of_bound hw.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hC x hx))
  have hcov := setIntegral_intervalTransferOp_betaMap_natCast_mul hp (v := fun _ ↦ 1) (by
    simpa only [mul_one] using hw_int)
  have hd := isPiecewiseMonotoneWith_betaMap hp_pos
  have hL_meas : Measurable (intervalTransferOp (betaMap (p : ℝ)) 0 w) :=
    hd.measurable_intervalTransferOp measurable_const hw
  have hL_eq : ∫ x : Ico01, intervalTransferOp (betaMap (p : ℝ)) 0 w x.val
        ∂(restrictIcoMeasure (volume : Measure ℝ)) =
      ∫ x in Ico (0 : ℝ) 1, intervalTransferOp (betaMap (p : ℝ)) 0 w x := by
    rw [← integral_liftIcoMeasure (hL_meas.indicator measurableSet_Ico),
      liftIcoMeasure_restrictIcoMeasure_volume]
  have hR_eq : ∫ x : Ico01, w x.val ∂(restrictIcoMeasure (volume : Measure ℝ)) =
      ∫ x in Ico (0 : ℝ) 1, w x := by
    rw [← integral_liftIcoMeasure (hw.indicator measurableSet_Ico),
      liftIcoMeasure_restrictIcoMeasure_volume]
  rw [hL_eq, hR_eq]
  have hmul : ∫ x in Ico (0 : ℝ) 1,
        ((p : ℝ)⁻¹ * intervalTransferOp (betaMap (p : ℝ)) 0 w x) * 1 =
      (p : ℝ)⁻¹ * ∫ x in Ico (0 : ℝ) 1, intervalTransferOp (betaMap (p : ℝ)) 0 w x := by
    simpa only [mul_one] using integral_const_mul (p : ℝ)⁻¹
      (intervalTransferOp (betaMap (p : ℝ)) 0 w)
  rw [hmul] at hcov
  have hcov' : (p : ℝ)⁻¹ * ∫ x in Ico (0 : ℝ) 1, intervalTransferOp (betaMap (p : ℝ)) 0 w x =
      ∫ x in Ico (0 : ℝ) 1, w x := by simpa only [mul_one] using hcov
  calc ∫ x in Ico (0 : ℝ) 1, intervalTransferOp (betaMap (p : ℝ)) 0 w x
      = (p : ℝ) * ((p : ℝ)⁻¹ * ∫ x in Ico (0 : ℝ) 1,
          intervalTransferOp (betaMap (p : ℝ)) 0 w x) := (mul_inv_cancel_left₀ hp_pos.ne' _).symm
    _ = (p : ℝ) * ∫ x in Ico (0 : ℝ) 1, w x := by rw [hcov']

/-- **Ruelle–Perron–Frobenius Eigenpair Identification for Integer $\beta$-Transformations**:
for every integer `p ≥ 2` and zero potential `φ = 0`, any RPF eigenpair `(ν, h)` from
`IsPiecewiseMonotoneWith.exists_ruellePerronFrobenius_bv` satisfies
`ν = restrictIcoMeasure volume`, `h = BoundedVariationFun.const 1`, and equilibrium measure
`ν.withDensity (ENNReal.ofReal ∘ h) = restrictIcoMeasure volume`, and the $BV$ exponential
spectral gap holds directly with `(restrictIcoMeasure volume, BoundedVariationFun.const 1)`. -/
theorem ruellePerronFrobenius_betaMap_natCast_zero {p : ℕ} (hp : 2 ≤ p) :
    let hd := isPiecewiseMonotoneWith_betaMap (by exact_mod_cast (by omega : 0 < p) : (0 : ℝ) < p)
    let leb := restrictIcoMeasure (volume : Measure ℝ)
    let constOne : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ := BoundedVariationFun.const 1
    let hbv0 : BoundedVariationOn (0 : ℝ → ℝ) (Set.Ico (0 : ℝ) 1) := by
      rw [BoundedVariationOn, eVariationOn.constant_on (subsingleton_of_forall_eq 0
        (by rintro _ ⟨_, _, rfl⟩; rfl))]
      exact ENNReal.zero_ne_top
    transferVolRate (betaMap (p : ℝ)) 0 = (p : ℝ) ∧
    (∀ (ν : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure ν]
       (h : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ),
       intervalTransferCLM hd hbv0 h = (p : ℝ) • h →
       ∫ x, h x ∂ν = 1 →
       (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
         ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (n : ℕ),
           ‖(((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w - (∫ y, w y ∂ν) • h‖ ≤
             C * ρ ^ n * ‖w‖) →
       (∀ h' : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
         intervalTransferCLM hd hbv0 h' = (p : ℝ) • h' → ∫ x, h' x ∂ν = 1 → h' = h) →
       ν = leb ∧ h = constOne ∧ ν.withDensity (fun x ↦ ENNReal.ofReal (h x)) = leb) ∧
    (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (n : ℕ),
        ‖(((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w - (∫ y, w y ∂leb) • constOne‖ ≤
          C * ρ ^ n * ‖w‖) := by
  intro hd leb constOne hbv0
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
  have h1 : 1 < (p : ℝ) := by exact_mod_cast hp
  have hvol : transferVolRate (betaMap (p : ℝ)) 0 = (p : ℝ) :=
    transferVolRate_betaMap_natCast_zero hp1
  have _ : IsProbabilityMeasure leb := isProbabilityMeasure_restrictIcoMeasure_volume
  have hleb_conf := restrictIcoMeasure_volume_conformal hp1
  have hleb_cons : ∀ (n : ℕ) (w : BV01),
      ∫ x, (((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w x ∂leb = ∫ x, w x ∂leb := by
    intro n w
    induction n generalizing w with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change ∫ x, ((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0)
        ((((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ k) w) x ∂leb = _
      set u : BV01 := (((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ k) w
      have hconf := hleb_conf (extendIco u)
        (measurable_extendIco (measurable_boundedVariationFun u))
        ⟨u.supNorm, fun x hx ↦ by
          rw [extendIco_of_mem _ hx]
          simpa [Real.norm_eq_abs] using u.norm_apply_le_supNorm ⟨x, hx⟩⟩
      rw [integral_congr_ae (Eventually.of_forall fun x ↦ extendIco_coe (u : Ico01 → ℝ) x)] at hconf
      calc ∫ x, ((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) u x ∂leb
          = (p : ℝ)⁻¹ * ∫ x, intervalTransferOp (betaMap (p : ℝ)) 0 (extendIco u) x.val ∂leb := by
              rw [← integral_const_mul]
              exact integral_congr_ae (Eventually.of_forall fun x ↦ by
                change (p : ℝ)⁻¹ * intervalTransferCLM hd hbv0 u x = _
                rw [intervalTransferCLM_apply_eq_of_eqOn hd hbv0 u (extendIco_coe u) x])
        _ = (p : ℝ)⁻¹ * ((p : ℝ) * ∫ x, u x ∂leb) := by rw [hconf]
        _ = ∫ x, u x ∂leb := inv_mul_cancel_left₀ hp_pos.ne' _
        _ = ∫ x, w x ∂leb := ih w
  have hCLM_one : intervalTransferCLM hd hbv0 constOne = (p : ℝ) • constOne := by
    ext x
    rw [intervalTransferCLM_apply_eq_of_eqOn hd hbv0 constOne (extendIco_coe constOne) x,
      intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) (fun y hy ↦ by
        rw [extendIco_of_mem (constOne : Ico01 → ℝ) hy]
        exact BoundedVariationFun.const_apply 1 (⟨y, hy⟩ : Ico01)) x.val,
      intervalTransferOp_betaMap_natCast_one hp1 x.property]
    simp [constOne, BoundedVariationFun.smul_apply]
  have hid : ∀ (ν : Measure Ico01) [IsProbabilityMeasure ν] (h : BV01),
      intervalTransferCLM hd hbv0 h = (p : ℝ) • h →
      ∫ x, h x ∂ν = 1 →
      (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (w : BV01) (n : ℕ),
          ‖(((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w - (∫ y, w y ∂ν) • h‖ ≤
            C * ρ ^ n * ‖w‖) →
      (∀ h' : BV01, intervalTransferCLM hd hbv0 h' = (p : ℝ) • h' → ∫ x, h' x ∂ν = 1 → h' = h) →
      ν = leb ∧ h = constOne ∧ ν.withDensity (fun x ↦ ENNReal.ofReal (h x)) = leb := by
    intro ν _ h _ _ ⟨C, hC_pos, ρ, hρ_mem, hgap⟩ huniq
    have hint_eq : ∀ w : BV01, ∫ x, w x ∂leb = (∫ y, w y ∂ν) * ∫ x, h x ∂leb := fun w ↦ by
      have hbound : ∀ n : ℕ, |∫ x, w x ∂leb - (∫ y, w y ∂ν) * ∫ x, h x ∂leb| ≤
          C * ρ ^ n * ‖w‖ := fun n ↦ by
        have hdiff : ∫ x, w x ∂leb - (∫ y, w y ∂ν) * ∫ x, h x ∂leb =
            ∫ x, ((((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w -
              (∫ y, w y ∂ν) • h) x ∂leb := by
          rw [← hleb_cons n w, ← integral_const_mul, ← integral_sub
            (integrable_boundedVariationFun ((((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w))
            ((integrable_boundedVariationFun h).const_mul _)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            simp only [BoundedVariationFun.sub_apply, BoundedVariationFun.smul_apply, smul_eq_mul])
        rw [hdiff]
        calc |∫ x, ((((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w -
              (∫ y, w y ∂ν) • h) x ∂leb|
            ≤ ∫ x, |((((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w -
                (∫ y, w y ∂ν) • h) x| ∂leb := abs_integral_le_integral_abs
          _ ≤ ∫ _, ‖(((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w -
                (∫ y, w y ∂ν) • h‖ ∂leb :=
              integral_mono
                (integrable_boundedVariationFun
                  ((((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w -
                    (∫ y, w y ∂ν) • h)).abs (integrable_const _) fun x ↦ by
                simpa only [Real.norm_eq_abs] using
                  ((((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w -
                    (∫ y, w y ∂ν) • h).norm_apply_le_norm x
          _ = ‖(((p : ℝ)⁻¹ • intervalTransferCLM hd hbv0) ^ n) w -
                (∫ y, w y ∂ν) • h‖ := by rw [integral_const, probReal_univ, one_smul]
          _ ≤ C * ρ ^ n * ‖w‖ := hgap w n
      have htend : Tendsto (fun n : ℕ ↦ C * ρ ^ n * ‖w‖) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((tendsto_const_nhds (x := C)).mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2)).mul_const ‖w‖
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound)))
    have hleb_h : ∫ x, h x ∂leb = 1 := by
      have h1 := hint_eq constOne
      have h_one_leb : ∫ x : Ico01, constOne x ∂leb = 1 := by
        simp [constOne, integral_const, probReal_univ]
      have h_one_ν : ∫ x : Ico01, constOne x ∂ν = 1 := by
        simp [constOne, integral_const, probReal_univ]
      rw [h_one_leb, h_one_ν, one_mul] at h1
      exact h1.symm
    have hν_eq : ν = leb := measure_eq_of_forall_bv_integral_eq' fun w ↦ by
      have hw := hint_eq w
      rw [hleb_h, mul_one] at hw
      exact hw.symm
    have hh_eq : h = constOne := by
      have h_one_ν : ∫ x : Ico01, constOne x ∂ν = 1 := by
        simp [constOne, integral_const, probReal_univ]
      exact (huniq constOne hCLM_one h_one_ν).symm
    have hm_eq : ν.withDensity (fun x ↦ ENNReal.ofReal (h x)) = leb := by
      rw [hν_eq, hh_eq]
      change leb.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) = leb
      rw [ENNReal.ofReal_one]
      exact withDensity_one
    exact ⟨hν_eq, hh_eq, hm_eq⟩
  obtain ⟨_, ν, h, _, _, _, _, hCLM_h, _, hνh, _, huniq, ⟨C, hC_pos, ρ, hρ_mem, hgap⟩, _⟩ :=
    hd.exists_ruellePerronFrobenius_bv (isTopologicallyExactOn_betaMap h1)
      (φ := 0) continuousOn_const hbv0 (potentialTopRate_lt_transferVolRate_betaMap_natCast_zero hp)
  rw [hvol] at hCLM_h hgap huniq
  obtain ⟨hν_eq, hh_eq, _⟩ := hid ν h hCLM_h hνh ⟨C, hC_pos, ρ, hρ_mem, hgap⟩ huniq
  refine ⟨hvol, hid, C, hC_pos, ρ, hρ_mem, fun w n ↦ ?_⟩
  simpa only [hν_eq, hh_eq] using hgap w n

/-- **Exponential $BV$-vs-$L^1$ Correlation Decay for `betaMap (p : ℝ)` on `Set.Ico (0 : ℝ) 1`**:
for every integer `p ≥ 2`, restricted Lebesgue measure `leb = restrictIcoMeasure volume` satisfies
exponential correlation decay for all `u ∈ BV([0, 1))`, all `g ∈ L¹(leb)`, and all `n : ℕ`. -/
theorem betaMap_natCast_correlation_decay_Ico {p : ℕ} (hp : 2 ≤ p) :
    let leb := restrictIcoMeasure (volume : Measure ℝ)
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (u : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (g : Set.Ico (0 : ℝ) 1 → ℝ),
        Integrable g leb → ∀ n : ℕ,
          |∫ x, u x * g ((restrictIcoMap (betaMap (p : ℝ)))^[n] x) ∂leb -
              (∫ x, u x ∂leb) * (∫ x, g x ∂leb)| ≤
            C * ρ ^ n * ‖u‖ * ∫ x, |g x| ∂leb := by
  intro leb
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
  have hd := isPiecewiseMonotoneWith_betaMap hp_pos
  have hbv0 : BoundedVariationOn (0 : ℝ → ℝ) (Ico (0 : ℝ) 1) := by
    rw [BoundedVariationOn, eVariationOn.constant_on (subsingleton_of_forall_eq 0
      (by rintro _ ⟨_, _, rfl⟩; rfl))]
    exact ENNReal.zero_ne_top
  obtain ⟨_, _, C₀, hC₀_pos, ρ, hρ_mem, hgap⟩ := ruellePerronFrobenius_betaMap_natCast_zero hp
  have _ : IsProbabilityMeasure leb := isProbabilityMeasure_restrictIcoMeasure_volume
  let constOne : BV01 := BoundedVariationFun.const 1
  have hint1 : ∫ x : Ico01, constOne x ∂leb = 1 := by
    simp [constOne, integral_const, probReal_univ]
  have hpt1 : ∀ x : Ico01,
      intervalTransferOp (betaMap (p : ℝ)) 0 (extendIco constOne) x.val =
        (p : ℝ) * constOne x := fun x ↦ by
    have heq : EqOn (extendIco (constOne : Ico01 → ℝ)) (fun _ ↦ (1 : ℝ)) (Ico (0 : ℝ) 1) :=
      fun y hy ↦ by
        rw [extendIco_of_mem (constOne : Ico01 → ℝ) hy]
        exact BoundedVariationFun.const_apply 1 (⟨y, hy⟩ : Ico01)
    rw [intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) heq x.val,
      intervalTransferOp_betaMap_natCast_one hp1 x.property]
    simp [constOne]
  obtain ⟨hC_pos, _, hdec⟩ := hd.bv_l1_correlation_decay_of_eigenpair hbv0 hp_pos
    (restrictIcoMeasure_volume_conformal hp1) (h := constOne) zero_lt_one (fun _ ↦ le_rfl)
    hint1 hpt1 hC₀_pos hρ_mem hgap
  have hwd : leb.withDensity (fun x : Ico01 ↦ ENNReal.ofReal (constOne x)) = leb := by
    change leb.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) = leb
    rw [ENNReal.ofReal_one]
    exact withDensity_one
  rw [hwd] at hdec
  exact ⟨C₀ * ‖constOne‖ * (1 : ℝ)⁻¹, hC_pos, ρ, hρ_mem, hdec⟩

/-- **Exponential $BV$-vs-$L^1$ Correlation Decay for `betaMap (p : ℝ)` on `Set.Icc (0 : ℝ) 1`**:
for every integer `p ≥ 2`, there exist `C > 0` and `ρ ∈ (0, 1)` such that for all `f : ℝ → ℝ`
of bounded variation on `[0, 1]`, all `g : ℝ → ℝ` Lebesgue integrable on `[0, 1]`, and all
`n : ℕ`,
`|(∫_{Icc 0 1} f(x) g(T_p^n x) dx) - (∫_{Icc 0 1} f(x) dx)(∫_{Icc 0 1} g(x) dx)|
  ≤ C ρ^n (sup_{[0,1]} |f| + Var_{[0,1]}(f)) ∫_{Icc 0 1} |g(x)| dx`. -/
theorem betaMap_natCast_correlation_decay_Icc {p : ℕ} (hp : 2 ≤ p) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (f : ℝ → ℝ), BoundedVariationOn f (Set.Icc (0 : ℝ) 1) →
      ∀ (g : ℝ → ℝ), IntegrableOn g (Set.Icc (0 : ℝ) 1) volume →
      ∀ n : ℕ,
        |(∫ x in Set.Icc (0 : ℝ) 1, f x * g ((betaMap (p : ℝ))^[n] x)) -
            (∫ x in Set.Icc (0 : ℝ) 1, f x) * (∫ x in Set.Icc (0 : ℝ) 1, g x)| ≤
          C * ρ ^ n *
            ((⨆ x : Set.Icc (0 : ℝ) 1, |f x|) + (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal) *
            ∫ x in Set.Icc (0 : ℝ) 1, |g x| := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨C, hC_pos, ρ, hρ_mem, hdec⟩ := betaMap_natCast_correlation_decay_Ico hp
  refine ⟨C, hC_pos, ρ, hρ_mem, fun f hf g hg n ↦ ?_⟩
  let leb := restrictIcoMeasure (volume : Measure ℝ)
  have hbv_Ico : BoundedVariationOn (fun x : Ico01 ↦ f x.val) univ := by
    rw [BoundedVariationOn, eVariationOn_subtype_eq]
    exact ne_top_of_le_ne_top hf (eVariationOn.mono f Ico_subset_Icc_self)
  let u : BV01 := ⟨fun x : Ico01 ↦ f x.val, hbv_Ico⟩
  have hnorm_u : ‖u‖ ≤ (⨆ x : Icc (0 : ℝ) 1, |f x|) + (eVariationOn f (Icc (0 : ℝ) 1)).toReal := by
    rw [u.norm_def]
    refine add_le_add ?_ ?_
    · rw [u.supNorm_def]
      obtain ⟨M, hM⟩ := hf.bddAbove_image_norm
      have hbdd : BddAbove (range fun x : Icc (0 : ℝ) 1 ↦ |f x|) := ⟨M, by
        rintro _ ⟨x, rfl⟩
        simpa [Real.norm_eq_abs] using hM ⟨x.val, x.property, rfl⟩⟩
      exact ciSup_le fun x ↦ by
        simpa [u, Real.norm_eq_abs] using le_ciSup hbdd ⟨x.val, Ico_subset_Icc_self x.property⟩
    · rw [u.variation_def]
      change (eVariationOn (fun x : Ico01 ↦ f x.val) univ).toReal ≤ _
      rw [eVariationOn_subtype_eq]
      exact ENNReal.toReal_mono hf (eVariationOn.mono f Ico_subset_Icc_self)
  have hg_Ico : Integrable g (liftIcoMeasure leb) := by
    rwa [liftIcoMeasure_restrictIcoMeasure_volume, Measure.restrict_congr_set Ico_ae_eq_Icc]
  let g_sub : Ico01 → ℝ := fun x ↦ g x.val
  have hg_sub : Integrable g_sub leb :=
    (integrable_map_measure hg_Ico.aestronglyMeasurable measurable_subtypeVal.aemeasurable).mp
      hg_Ico
  have hleb_mp : MeasurePreserving (betaMap (p : ℝ))
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
    simpa only [parryMeasure_natCast hp] using measurePreserving_betaMap_parryMeasure h1
  have hmp_n : MeasurePreserving ((betaMap (p : ℝ))^[n])
      (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := hleb_mp.iterate n
  have hf_ae : AEStronglyMeasurable f (volume.restrict (Ico (0 : ℝ) 1)) := by
    refine ⟨extendIco u, (measurable_extendIco
      (measurable_boundedVariationFun u)).stronglyMeasurable, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact (extendIco_of_mem (u : Ico01 → ℝ) hx).symm
  have hf_ae_lift : AEStronglyMeasurable f (liftIcoMeasure leb) := by
    rw [liftIcoMeasure_restrictIcoMeasure_volume]
    exact hf_ae
  have hg_Ico_aesm : AEStronglyMeasurable g (volume.restrict (Ico (0 : ℝ) 1)) := by
    rw [← liftIcoMeasure_restrictIcoMeasure_volume]
    exact hg_Ico.aestronglyMeasurable
  have hcomp_aesm : AEStronglyMeasurable (fun x ↦ f x * g ((betaMap (p : ℝ))^[n] x))
      (liftIcoMeasure leb) := by
    rw [liftIcoMeasure_restrictIcoMeasure_volume]
    exact hf_ae.mul (hg_Ico_aesm.comp_quasiMeasurePreserving hmp_n.quasiMeasurePreserving)
  have hint1 : ∫ x, u x * g_sub ((restrictIcoMap (betaMap (p : ℝ)))^[n] x) ∂leb =
      ∫ x in Icc (0 : ℝ) 1, f x * g ((betaMap (p : ℝ))^[n] x) := by
    rw [integral_Icc_eq_integral_Ico, ← liftIcoMeasure_restrictIcoMeasure_volume,
      liftIcoMeasure_def, integral_map measurable_subtypeVal.aemeasurable hcomp_aesm]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [g_sub]
      rw [BoundedVariationFun.mk_apply,
        coe_iterate_restrictIcoMap_of_mapsTo (mapsTo_betaMap_Ico (p : ℝ)) n x])
  have hint2 : ∫ x, u x ∂leb = ∫ x in Icc (0 : ℝ) 1, f x := by
    rw [integral_Icc_eq_integral_Ico, ← liftIcoMeasure_restrictIcoMeasure_volume,
      liftIcoMeasure_def, integral_map measurable_subtypeVal.aemeasurable hf_ae_lift]
    rfl
  have hint3 : ∫ x, g_sub x ∂leb = ∫ x in Icc (0 : ℝ) 1, g x := by
    rw [integral_Icc_eq_integral_Ico, ← liftIcoMeasure_restrictIcoMeasure_volume,
      liftIcoMeasure_def, integral_map measurable_subtypeVal.aemeasurable
        hg_Ico.aestronglyMeasurable]
  have hint4 : ∫ x, |g_sub x| ∂leb = ∫ x in Icc (0 : ℝ) 1, |g x| := by
    rw [integral_Icc_eq_integral_Ico, ← liftIcoMeasure_restrictIcoMeasure_volume,
      liftIcoMeasure_def, integral_map measurable_subtypeVal.aemeasurable
        hg_Ico.abs.aestronglyMeasurable]
  have hcore := hdec u g_sub hg_sub n
  rw [hint1, hint2, hint3, hint4] at hcore
  have hcoeff_nn : 0 ≤ C * ρ ^ n := mul_nonneg hC_pos.le (pow_nonneg hρ_mem.1.le n)
  have hgabs_nn : 0 ≤ ∫ x in Icc (0 : ℝ) 1, |g x| := integral_nonneg fun _ ↦ abs_nonneg _
  exact hcore.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm_u hcoeff_nn) hgabs_nn)

end BetaNatCorrelationDecay

/-! ### Section 3: Positive Doubling-Map Witness and Negative Identity-Map Witness -/

section Witnesses

open Filter Function MeasureTheory Set Topology

private lemma integral_id_Icc : ∫ x in Icc (0 : ℝ) 1, x = (1 : ℝ) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma integral_sq_Icc : ∫ x in Icc (0 : ℝ) 1, x * x = (1 : ℝ) / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hpow : (fun x : ℝ ↦ x * x) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦ (sq x).symm
  rw [hpow, integral_pow]
  norm_num

/-- Positive witness: the doubling map `betaMap 2` satisfies exponential $BV$-vs-$L^1$ decay of
correlations on `[0, 1]`, with nontrivial initial covariance `1 / 12 > 0` for `f(x) = g(x) = x`. -/
theorem doublingMap_correlation_decay_witness :
    (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (f : ℝ → ℝ), BoundedVariationOn f (Set.Icc (0 : ℝ) 1) →
      ∀ (g : ℝ → ℝ), IntegrableOn g (Set.Icc (0 : ℝ) 1) volume →
      ∀ n : ℕ,
        |(∫ x in Set.Icc (0 : ℝ) 1, f x * g ((betaMap 2)^[n] x)) -
            (∫ x in Set.Icc (0 : ℝ) 1, f x) * (∫ x in Set.Icc (0 : ℝ) 1, g x)| ≤
          C * ρ ^ n *
            ((⨆ x : Set.Icc (0 : ℝ) 1, |f x|) + (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal) *
            ∫ x in Set.Icc (0 : ℝ) 1, |g x|) ∧
    |(∫ x in Set.Icc (0 : ℝ) 1, x * ((betaMap 2)^[0] x)) -
        (∫ x in Set.Icc (0 : ℝ) 1, x) * (∫ x in Set.Icc (0 : ℝ) 1, x)| = (1 : ℝ) / 12 := by
  refine ⟨by simpa using betaMap_natCast_correlation_decay_Icc (p := 2) (by decide), ?_⟩
  simp only [Function.iterate_zero, id_eq]
  rw [integral_sq_Icc, integral_id_Icc]
  norm_num

/-- Negative sharpness witness: the identity map `id` on `[0, 1]` fails exponential $BV$-vs-$L^1$
correlation decay for every `C > 0` and `ρ ∈ (0, 1)`. -/
theorem not_correlation_decay_id_Icc :
    ¬ ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (f : ℝ → ℝ), BoundedVariationOn f (Set.Icc (0 : ℝ) 1) →
      ∀ (g : ℝ → ℝ), IntegrableOn g (Set.Icc (0 : ℝ) 1) volume →
      ∀ n : ℕ,
        |(∫ x in Set.Icc (0 : ℝ) 1, f x * g ((id : ℝ → ℝ)^[n] x)) -
            (∫ x in Set.Icc (0 : ℝ) 1, f x) * (∫ x in Set.Icc (0 : ℝ) 1, g x)| ≤
          C * ρ ^ n *
            ((⨆ x : Set.Icc (0 : ℝ) 1, |f x|) + (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal) *
            ∫ x in Set.Icc (0 : ℝ) 1, |g x| := by
  rintro ⟨C, hC, ρ, hρ, hdec⟩
  have hbv : BoundedVariationOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) :=
    (monotoneOn_id (s := Icc (0 : ℝ) 1)).boundedVariationOn (C := 1) fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hint : IntegrableOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) volume :=
    continuous_id.continuousOn.integrableOn_Icc
  let K : ℝ :=
    ((⨆ x : Icc (0 : ℝ) 1, |(id : ℝ → ℝ) x|) + (eVariationOn id (Icc (0 : ℝ) 1)).toReal) *
      ∫ x in Icc (0 : ℝ) 1, |(id : ℝ → ℝ) x|
  have hbound : ∀ n : ℕ, (1 : ℝ) / 12 ≤ C * ρ ^ n * K := fun n ↦ by
    have hn := hdec id hbv id hint n
    have heq : |(∫ x in Icc (0 : ℝ) 1, (id : ℝ → ℝ) x * (id : ℝ → ℝ) ((id : ℝ → ℝ)^[n] x)) -
        (∫ x in Icc (0 : ℝ) 1, (id : ℝ → ℝ) x) * ∫ x in Icc (0 : ℝ) 1, (id : ℝ → ℝ) x| =
        (1 : ℝ) / 12 := by
      have hiter : (fun x : ℝ ↦ (id : ℝ → ℝ) x * (id : ℝ → ℝ) ((id : ℝ → ℝ)^[n] x)) =
          fun x : ℝ ↦ x * x := by
        ext x; simp
      simp only [id_eq] at hiter ⊢
      rw [hiter, integral_sq_Icc, integral_id_Icc]
      norm_num
    rw [heq] at hn
    exact hn.trans_eq (by dsimp only [K]; ring)
  have htend : Tendsto (fun n : ℕ ↦ C * ρ ^ n * K) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2)).mul_const K
  linarith [ge_of_tendsto htend (Eventually.of_forall hbound)]

end Witnesses

end Dynamics
