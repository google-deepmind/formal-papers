module

public import PaperLib.Probability.CentralLimitTheorem.DissociatedArray
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Central Limit Theorem for Jointly Exchangeable, Jointly Dissociated Arrays

This module establishes the cubic variance scaling, eventual positivity of partial-sum variances,
and the Silverman (1976) / Eagleson–Weber (1978) central limit theorem for jointly exchangeable,
jointly dissociated $L^2$ real arrays `X : ℕ × ℕ → Ω → ℝ` under non-degenerate asymptotic variance
`0 < ProbabilityTheory.jointArrayAsympVar P X`.

## Main declarations

* `ProbabilityTheory.tendsto_variance_div_cube_jointlyExchangeable`: convergence of
  `n ↦ Var[∑ i < n, ∑ j < n, X (i, j); P] / (n : ℝ) ^ 3` to `jointArrayAsympVar P X`.
* `ProbabilityTheory.eventually_pos_variance_sum_sq_of_jointArrayAsympVar_pos`: eventual positivity
  of `Var[∑ i < n, ∑ j < n, X (i, j); P]` whenever `0 < jointArrayAsympVar P X`.
* `ProbabilityTheory.tendstoInDistribution_sum_sq_div_jointArrayAsympVar`: convergence in
  distribution of `(S n - E[S n]) / √(jointArrayAsympVar P X * n ^ 3)` to `gaussianReal 0 1`.
* `ProbabilityTheory.tendstoInDistribution_sum_sq_div_sqrt_variance`: variance-normalized central
  limit theorem `(S n - E[S n]) / √Var[S n; P] → gaussianReal 0 1` in distribution.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Daniel Gaigall, Stefan Weber, *Jointly Exchangeable Collective Risk Models: Interaction,
  Structure, and Limit Theorems*, arXiv:2504.06287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

open TauCeti.Probability
open TauCeti.Probability.AldousHoover

/-! ### 1. Cubic Variance Asymptotics and Eventual Positivity -/

section AsymptoticVariance

private lemma variance_poly_div_cube (v0 c1 tauSq : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * v0 + (n : ℝ) * ((n : ℝ) - 1) * c1 +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * tauSq) / (n : ℝ) ^ 3 =
      v0 * ((n : ℝ)⁻¹) ^ 2 + (1 - (n : ℝ)⁻¹) * (n : ℝ)⁻¹ * c1 +
        (1 - (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹) * tauSq := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- The normalized variance `Var[∑ i < n, ∑ j < n, X (i, j); P] / (n : ℝ) ^ 3` of a
square-integrable jointly exchangeable, jointly dissociated array converges to
`jointArrayAsympVar P X` as `n → ∞`. -/
theorem tendsto_variance_div_cube_jointlyExchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P) :
    Tendsto
      (fun n : ℕ ↦
        Var[fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω; P] / (n : ℝ) ^ 3)
      atTop (𝓝 (jointArrayAsympVar P X)) := by
  let v0 := Var[X (0, 0); P]
  let c1 := 2 * cov[X (0, 0), X (0, 1); P] + 2 * cov[X (0, 0), X (1, 0); P] +
    Var[X (0, 1); P] + cov[X (0, 1), X (1, 0); P]
  let tauSq := jointArrayAsympVar P X
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsum := (((tendsto_const_nhds (x := v0)).mul (hinv.pow 2)).add
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul hinv).mul_const c1)).add
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv))).mul_const tauSq)
  rw [show v0 * (0 : ℝ) ^ 2 + (1 - (0 : ℝ)) * 0 * c1 +
      (1 - (0 : ℝ)) * (1 - 2 * (0 : ℝ)) * tauSq = tauSq by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [jointlyExchangeable_variance_sum_sq_eq hexch hd hX_meas hX_Lp n]
  exact (variance_poly_div_cube v0 c1 tauSq hn).symm

/-- When `0 < jointArrayAsympVar P X`, the partial-sum variance
`Var[∑ i < n, ∑ j < n, X (i, j); P]` is eventually strictly positive. -/
theorem eventually_pos_variance_sum_sq_of_jointArrayAsympVar_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hτ : 0 < jointArrayAsympVar P X) :
    ∀ᶠ n in atTop,
      0 < Var[fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω; P] := by
  have hdiv := (tendsto_variance_div_cube_jointlyExchangeable hexch hd hX_meas hX_Lp).eventually
    (Ioi_mem_nhds hτ)
  filter_upwards [hdiv, eventually_ge_atTop 1] with n hn_div hn1
  have hcube : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  simpa only [div_mul_cancel₀ _ hcube.ne'] using mul_pos hn_div hcube

end AsymptoticVariance

/-! ### 2. Diagonal Negligibility and $L^2$ Characteristic-Function Stability -/

section DiagonalDecomposition

private def offDiagPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 < p.2)

private lemma mem_offDiagPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ offDiagPairs n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := by
  simp [offDiagPairs, and_assoc]

private lemma offDiagPairs_succ (n : ℕ) :
    offDiagPairs (n + 1) = offDiagPairs n ∪ (Finset.range n).image (fun i ↦ (i, n)) := by
  ext ⟨a, b⟩
  simp only [mem_offDiagPairs, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  refine ⟨fun ⟨_, hb, hab⟩ ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hb)).elim
    (fun h ↦ Or.inr ⟨a, h ▸ hab, rfl, h.symm⟩) (fun hb' ↦ Or.inl ⟨hab.trans hb', hb', hab⟩), ?_⟩
  rintro (⟨ha, hb, hab⟩ | ⟨i, hi, rfl, rfl⟩) <;> omega

private lemma disjoint_offDiagPairs_image (n : ℕ) :
    Disjoint (offDiagPairs n) ((Finset.range n).image (fun i ↦ (i, n))) := by
  rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
  rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
  have hmem := mem_offDiagPairs.mp h1; have hb := (Prod.mk.inj hi).2; omega

private lemma sum_sq_eq_diag_add_offDiagPairs {β : Type*} [AddCommMonoid β]
    (f : ℕ × ℕ → β) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (i, j) =
      (∑ i ∈ Finset.range n, f (i, i)) + ∑ p ∈ offDiagPairs n, (f p + f p.swap) := by
  induction n with
  | zero => simp [offDiagPairs]
  | succ n ih =>
    have hinj : Function.Injective (fun i : ℕ ↦ (i, n)) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [offDiagPairs_succ, Finset.sum_union (disjoint_offDiagPairs_image n),
      Finset.sum_image (fun a _ b _ h ↦ hinj h), Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]; simp only [Prod.swap_prod_mk]
    rw [Finset.sum_add_distrib, ih, Finset.sum_add_distrib,
      Finset.sum_add_distrib (f := fun x ↦ f (x, n)) (g := fun x ↦ f (n, x))]
    abel

private lemma sum_sq_sub_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ × ℕ → Ω → ℝ} (hexch : JointlyExchangeable P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P) (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) -
        ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P =
      (∑ i ∈ Finset.range n, (X (i, i) ω - ∫ ω', X (0, 0) ω' ∂P)) +
        ∑ p ∈ offDiagPairs n, (X p ω + X p.swap ω - 2 * ∫ ω', X (0, 1) ω' ∂P) := by
  let m00 := ∫ ω', X (0, 0) ω' ∂P
  let m01 := ∫ ω', X (0, 1) ω' ∂P
  have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
  have hint_all : ∀ p, Integrable (X p) P := fun p ↦ (hX_Lp p).integrable one_le_two
  have hmean_sum : ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P =
      (∑ _i ∈ Finset.range n, m00) + ∑ _p ∈ offDiagPairs n, (m01 + m01) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_all (i, j)]
    simp_rw [integral_finsetSum _ fun j _ ↦ hint_all (_, j)]
    rw [sum_sq_eq_diag_add_offDiagPairs (fun p ↦ ∫ ω', X p ω' ∂P) n]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ jointlyExchangeable_integral_diag hexch hAEM i
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hij : p.1 ≠ p.2 := (mem_offDiagPairs.mp hp).2.2.ne
      rw [jointlyExchangeable_integral_offDiag hexch hAEM hij,
        Prod.swap_prod_mk, jointlyExchangeable_integral_offDiag hexch hAEM hij.symm]
  rw [sum_sq_eq_diag_add_offDiagPairs (fun p ↦ X p ω) n, hmean_sum,
    show (∑ i ∈ Finset.range n, X (i, i) ω + ∑ p ∈ offDiagPairs n, (X p ω + X p.swap ω)) -
        (∑ _i ∈ Finset.range n, m00 + ∑ _p ∈ offDiagPairs n, (m01 + m01)) =
      ((∑ i ∈ Finset.range n, X (i, i) ω) - ∑ _i ∈ Finset.range n, m00) +
        ((∑ p ∈ offDiagPairs n, (X p ω + X p.swap ω)) - ∑ _p ∈ offDiagPairs n, (m01 + m01)) by
      ring, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_diag_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P) (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, (X (i, i) ω - ∫ ω', X (0, 0) ω' ∂P)) ^ 2 ∂P =
      (n : ℝ) * Var[X (0, 0); P] := by
  have hAEM : ∀ p, AEMeasurable (X p) P := fun p ↦ (hX_meas p).aemeasurable
  let D (i : ℕ) (ω : Ω) := X (i, i) ω - ∫ ω', X (0, 0) ω' ∂P
  have hint_prod : ∀ i j, Integrable (fun ω ↦ D i ω * D j ω) P :=
    fun i j ↦ ((hX_Lp (i, i)).sub (memLp_const _)).integrable_mul
      ((hX_Lp (j, j)).sub (memLp_const _))
  have hsq : (fun ω ↦ (∑ i ∈ Finset.range n, D i ω) ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, D i ω * D j ω := by
    ext ω; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  change ∫ ω, (∑ i ∈ Finset.range n, D i ω) ^ 2 ∂P = (n : ℝ) * Var[X (0, 0); P]
  rw [hsq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  have hrow : ∀ i ∈ Finset.range n,
      ∫ ω, (∑ j ∈ Finset.range n, D i ω * D j ω) ∂P = Var[X (0, 0); P] := fun i hi ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint_prod i j]
    simp_rw [show ∀ j, ∫ ω, D i ω * D j ω ∂P = cov[X (i, i), X (j, j); P] from fun j ↦ by
      rw [covariance]; congr 1; ext ω
      rw [jointlyExchangeable_integral_diag hexch hAEM i,
        jointlyExchangeable_integral_diag hexch hAEM j]]
    rw [Finset.sum_eq_single i]
    · rw [covariance_self (hAEM (i, i)), jointlyExchangeable_variance_diag hexch hAEM i]
    · intro j _ hji
      exact jointlyDissociated_covariance_eq_zero_of_disjoint hd hX_meas hji.symm hji.symm
        hji.symm hji.symm
    · exact fun hi_not ↦ absurd hi hi_not
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma tendsto_charFun_div_sqrt_cube_sub_eq_zero {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {A B : ℕ → Ω₀ → ℝ}
    (hA : ∀ n, Measurable (A n)) (hB : ∀ n, Measurable (B n))
    (hAB : ∀ n, MemLp (fun ω ↦ A n ω - B n ω) 2 μ) {tauSq K : ℝ} (hτ : 0 < tauSq)
    (hK : ∀ n : ℕ, ∫ ω, (A n ω - B n ω) ^ 2 ∂μ ≤ K * (n : ℝ) ^ 2) (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      ‖charFun (μ.map fun ω ↦ A n ω / Real.sqrt (tauSq * (n : ℝ) ^ 3)) t -
        charFun (μ.map fun ω ↦ B n ω / Real.sqrt (tauSq * (n : ℝ) ^ 3)) t‖) atTop (𝓝 0) := by
  let s (n : ℕ) := Real.sqrt (tauSq * (n : ℝ) ^ 3)
  have hbound : ∀ n,
      ‖charFun (μ.map fun ω ↦ A n ω / s n) t - charFun (μ.map fun ω ↦ B n ω / s n) t‖ ≤
        |t| * Real.sqrt (∫ ω, (A n ω / s n - B n ω / s n) ^ 2 ∂μ) := fun n ↦
    norm_charFun_map_real_sub_le_sqrt_integral_sq
      (hB n |>.div_const _).aemeasurable (hA n |>.div_const _).aemeasurable
      (by rw [show (fun ω ↦ A n ω / s n - B n ω / s n) = fun ω ↦ (s n)⁻¹ * (A n ω - B n ω) by
        ext ω; rw [← sub_div, div_eq_inv_mul]]; exact (hAB n).const_mul _) t
  have hL2_lim : Tendsto (fun n : ℕ ↦ ∫ ω, (A n ω / s n - B n ω / s n) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hinv := (tendsto_const_nhds (x := max K 0 / tauSq)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hinv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_ hinv
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden_pos : 0 < tauSq * (n : ℝ) ^ 3 := by positivity
    rw [show (fun ω ↦ (A n ω / s n - B n ω / s n) ^ 2) =
        fun ω ↦ (A n ω - B n ω) ^ 2 / (tauSq * (n : ℝ) ^ 3) by
      ext ω; dsimp only [s]; rw [← sub_div, div_pow, Real.sq_sqrt hden_pos.le], integral_div]
    exact (div_le_div_of_nonneg_right ((hK n).trans (mul_le_mul_of_nonneg_right
      (le_max_left K 0) (sq_nonneg _))) hden_pos.le).trans_eq
      (by dsimp only [Function.comp_def]; field_simp [hτ.ne', hn_pos.ne'])
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      (tendsto_const_nhds (x := |t|)).mul ((Real.continuous_sqrt.tendsto 0).comp hL2_lim))

private lemma tendsto_charFun_sum_sq_sub_offDiag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    {tauSq : ℝ} (hτ : 0 < tauSq) (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      ‖charFun (P.map fun ω ↦
          ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) -
            ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P) /
            Real.sqrt (tauSq * (n : ℝ) ^ 3)) t -
        charFun (P.map fun ω ↦
          (∑ p ∈ offDiagPairs n, (X p ω + X p.swap ω - 2 * ∫ ω', X (0, 1) ω' ∂P)) /
            Real.sqrt (tauSq * (n : ℝ) ^ 3)) t‖) atTop (𝓝 0) := by
  let m00 := ∫ ω', X (0, 0) ω' ∂P
  let m01 := ∫ ω', X (0, 1) ω' ∂P
  let A (n : ℕ) (ω : Ω) := (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) -
    ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P
  let B (n : ℕ) (ω : Ω) := ∑ p ∈ offDiagPairs n, (X p ω + X p.swap ω - 2 * m01)
  have hA : ∀ n, Measurable (A n) := fun n ↦
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hX_meas (i, j)).sub_const _
  have hB : ∀ n, Measurable (B n) := fun n ↦
    Finset.measurable_sum _ fun p _ ↦ ((hX_meas p).add (hX_meas p.swap)).sub_const _
  have hAB : ∀ n, MemLp (fun ω ↦ A n ω - B n ω) 2 P := fun n ↦ by
    rw [show (fun ω ↦ A n ω - B n ω) = ∑ i ∈ Finset.range n, (fun ω ↦ X (i, i) ω - m00) by
      ext ω; simp only [A, B, m00, m01, sum_sq_sub_integral_eq hexch hX_meas hX_Lp n ω,
        add_sub_cancel_right, Finset.sum_apply]]
    exact memLp_finsetSum' (Finset.range n) fun i _ ↦ (hX_Lp (i, i)).sub (memLp_const m00)
  have hK : ∀ n : ℕ, ∫ ω, (A n ω - B n ω) ^ 2 ∂P ≤ Var[X (0, 0); P] * (n : ℝ) ^ 2 := fun n ↦ by
    rw [show (fun ω ↦ (A n ω - B n ω) ^ 2) =
        fun ω ↦ (∑ i ∈ Finset.range n, (X (i, i) ω - m00)) ^ 2 by
      ext ω; dsimp only [A, B, m00, m01]
      rw [sum_sq_sub_integral_eq hexch hX_meas hX_Lp n ω, add_sub_cancel_right],
      integral_diag_sub_sq_eq hexch hd hX_meas hX_Lp n, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n) (variance_nonneg _ _)
  exact tendsto_charFun_div_sqrt_cube_sub_eq_zero hA hB hAB hτ hK t

end DiagonalDecomposition

/-! ### 3. Aldous–Hoover Hájek Projection CLT on the Canonical Noise Space -/

section HajekNoiseCLT

private lemma tendstoInDistribution_hajek_vertex_sum {ψ : I → ℝ} (hψ : Measurable ψ)
    (hψ_mean : ∫ a : I, ψ a ∂volume = 0) {tauSq : ℝ} (hτ : 0 < tauSq)
    (hψ_sq : ∫ a : I, ψ a ^ 2 ∂volume = tauSq) :
    TendstoInDistribution
      (fun (n : ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) ↦
        (((n : ℝ) - 1) * ∑ i ∈ Finset.range n, ψ (u (.vertex () i))) /
          Real.sqrt (tauSq * (n : ℝ) ^ 3))
      atTop (id : ℝ → ℝ) (fun _ ↦ noiseMeasure Unit (Sym2 ℕ)) (gaussianReal 0 1) := by
  let μ := noiseMeasure Unit (Sym2 ℕ)
  let φ : I → ℝ := fun a ↦ ψ a / Real.sqrt tauSq
  have hφ : Measurable φ := hψ.div_const _
  let ξ (j : ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) := φ (u (.vertex () j))
  let c (n _ : ℕ) := ((n : ℝ) - 1) / Real.sqrt ((n : ℝ) ^ 3)
  have hm0 : AEMeasurable (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ u (.vertex () 0)) μ :=
    (measurable_pi_apply _).aemeasurable
  have h0 : ∫ u, ξ 0 u ∂μ = 0 := by
    change ∫ u, φ ((fun v : NoiseIndex Unit (Sym2 ℕ) → I ↦ v (.vertex () 0)) u) ∂μ = 0
    rw [← integral_map hm0 hφ.aestronglyMeasurable, map_eval_noiseMeasure]
    dsimp only [φ]; rw [integral_div, hψ_mean, zero_div]
  have h1 : ∫ u, ξ 0 u ^ 2 ∂μ = 1 := by
    change ∫ u, (fun a : I ↦ φ a ^ 2)
      ((fun v : NoiseIndex Unit (Sym2 ℕ) → I ↦ v (.vertex () 0)) u) ∂μ = 1
    rw [← integral_map hm0 (hφ.pow_const 2).aestronglyMeasurable, map_eval_noiseMeasure,
      show (fun a : I ↦ φ a ^ 2) = fun a : I ↦ ψ a ^ 2 / tauSq by
        ext a; dsimp only [φ]; rw [div_pow, Real.sq_sqrt hτ.le],
      integral_div, hψ_sq, div_self hτ.ne']
  have hindep : iIndepFun ξ μ :=
    ((iIndepFun_eval_noiseMeasure Unit (Sym2 ℕ)).precomp
      (g := fun i : ℕ ↦ (NoiseIndex.vertex () i : NoiseIndex Unit (Sym2 ℕ)))
      fun i j h ↦ by simpa using h).comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hident : ∀ j : ℕ, IdentDistrib (ξ j) (ξ 0) μ μ := fun j ↦
    (⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable,
      (map_eval_noiseMeasure (.vertex () j)).trans (map_eval_noiseMeasure (.vertex () 0)).symm⟩ :
      IdentDistrib (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ u (.vertex () j))
        (fun u ↦ u (.vertex () 0)) μ μ).comp hφ
  have hc_sq : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop
      (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).pow 2
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [c, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)]
    field_simp [hn_pos.ne']
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < n, |c n j| ≤ ε := fun ε hε ↦ by
    have hsqrt_inv :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hsqrt_inv.eventually (gt_mem_nhds hε), eventually_ge_atTop 1]
      with n hn_lt hn1 j _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hcube_eq : Real.sqrt ((n : ℝ) ^ 3) = (n : ℝ) * Real.sqrt n := by
      rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hn_pos.le]
    have hc_nn : 0 ≤ c n j := div_nonneg
      (by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn1]) (Real.sqrt_nonneg _)
    have hc_le : c n j ≤ (Real.sqrt n)⁻¹ := by
      dsimp only [c]; rw [hcube_eq]
      exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hsqrt_pos.ne'])
    exact (abs_of_nonneg hc_nn).trans_le (hc_le.trans hn_lt.le)
  rw [show (fun (n : ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) ↦
        (((n : ℝ) - 1) * ∑ i ∈ Finset.range n, ψ (u (.vertex () i))) /
          Real.sqrt (tauSq * (n : ℝ) ^ 3)) =
      fun n u ↦ ∑ j ∈ Finset.range n, c n j * ξ j u by
    ext n u; simp only [c, ξ, φ]
    rw [← Finset.mul_sum, ← Finset.sum_div, div_mul_div_comm,
      ← Real.sqrt_mul (by positivity) tauSq, mul_comm ((n : ℝ) ^ 3) tauSq]]
  exact tendstoInDistribution_sum_mul_of_identDistrib h0 h1 hindep hident hc_sq hc_max HasLaw.id

private lemma identDistrib_of_coding {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] {X : ℕ × ℕ → Ω → ℝ} (hX : ∀ p, Measurable (X p))
    {g : I × I × I → ℝ} (hg : Measurable g)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω)) {F : (ℕ × ℕ → ℝ) → α} (hF : Measurable F) :
    IdentDistrib (fun u ↦ F fun p ↦ jointArray (fun q ↦ g q.2) p u)
      (fun ω ↦ F fun p ↦ X p ω) (noiseMeasure Unit (Sym2 ℕ)) P := by
  have hmY : Measurable (fun u p ↦ jointArray (fun q ↦ g q.2) p u) :=
    measurable_jointArray _ (hg.comp measurable_snd)
  have hmX := Measurable.of_eval hX
  refine ⟨(hF.comp hmY).aemeasurable, (hF.comp hmX).aemeasurable, ?_⟩
  change (noiseMeasure Unit (Sym2 ℕ)).map (F ∘ fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
    P.map (F ∘ fun ω p ↦ X p ω)
  rw [← Measure.map_map hF hmY, ← Measure.map_map hF hmX, hcode]

private lemma memLp_vertex_comp_noise {ψ : I → ℝ} (hψ : Measurable ψ)
    (hψ_Lp : MemLp ψ 2 (volume : Measure I)) (i : ℕ) :
    MemLp (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ ψ (u (.vertex () i))) 2
      (noiseMeasure Unit (Sym2 ℕ)) := by
  have hm : AEMeasurable (fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ u (.vertex () i))
      (noiseMeasure Unit (Sym2 ℕ)) := (measurable_pi_apply _).aemeasurable
  change MemLp (ψ ∘ fun u : NoiseIndex Unit (Sym2 ℕ) → I ↦ u (.vertex () i)) 2
    (noiseMeasure Unit (Sym2 ℕ))
  rw [← memLp_map_measure_iff hψ.aestronglyMeasurable hm, map_eval_noiseMeasure]
  exact hψ_Lp

private lemma tendsto_charFun_offDiag_noise_sub_hajek {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ × ℕ → Ω → ℝ}
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    {g : I × I × I → ℝ} (hg : Measurable g) {ψ : I → ℝ} (hψ : Measurable ψ)
    (hcode : (noiseMeasure Unit (Sym2 ℕ)).map (fun u p ↦ jointArray (fun q ↦ g q.2) p u) =
      P.map (fun ω p ↦ X p ω))
    (hψ_Lp : MemLp ψ 2 (volume : Measure I)) {tauSq : ℝ} (hτ : 0 < tauSq)
    {C : ℝ} (hC : ∀ n : ℕ,
      ∫ u, ((∑ p ∈ offDiagPairs n,
          (jointArray (fun q ↦ g q.2) p u + jointArray (fun q ↦ g q.2) p.swap u -
            2 * ∫ ω, X (0, 1) ω ∂P)) -
        ((n : ℝ) - 1) * ∑ i ∈ Finset.range n, ψ (u (.vertex () i))) ^ 2
        ∂(noiseMeasure Unit (Sym2 ℕ)) ≤ C * (n : ℝ) ^ 2)
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      ‖charFun ((noiseMeasure Unit (Sym2 ℕ)).map fun u ↦
          (∑ p ∈ offDiagPairs n,
            (jointArray (fun q ↦ g q.2) p u + jointArray (fun q ↦ g q.2) p.swap u -
              2 * ∫ ω, X (0, 1) ω ∂P)) /
            Real.sqrt (tauSq * (n : ℝ) ^ 3)) t -
        charFun ((noiseMeasure Unit (Sym2 ℕ)).map fun u ↦
          (((n : ℝ) - 1) * ∑ i ∈ Finset.range n, ψ (u (.vertex () i))) /
            Real.sqrt (tauSq * (n : ℝ) ^ 3)) t‖) atTop (𝓝 0) := by
  let μ := noiseMeasure Unit (Sym2 ℕ)
  let m01 := ∫ ω, X (0, 1) ω ∂P
  let Y (p : ℕ × ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) := jointArray (fun q ↦ g q.2) p u
  let W (n : ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) :=
    ∑ p ∈ offDiagPairs n, (Y p u + Y p.swap u - 2 * m01)
  let Z (n : ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) :=
    ((n : ℝ) - 1) * ∑ i ∈ Finset.range n, ψ (u (.vertex () i))
  have hmY := measurable_jointArray _ (hg.comp measurable_snd)
  have hY_meas : ∀ p, Measurable (Y p) := fun p ↦ (measurable_pi_apply p).comp hmY
  have hY_Lp : ∀ p, MemLp (Y p) 2 μ := fun p ↦
    (identDistrib_of_coding hX_meas hg hcode (measurable_pi_apply p)).symm.memLp_snd (hX_Lp p)
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦
    Finset.measurable_sum _ fun p _ ↦ ((hY_meas p).add (hY_meas p.swap)).sub_const _
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦
    (Finset.measurable_sum _ fun i _ ↦
      hψ.comp (measurable_pi_apply (NoiseIndex.vertex () i))).const_mul _
  have hWZ_Lp : ∀ n, MemLp (fun u ↦ W n u - Z n u) 2 μ := fun n ↦ by
    have hO : MemLp (W n) 2 μ := by
      rw [show W n = ∑ p ∈ offDiagPairs n, (fun u ↦ Y p u + Y p.swap u - 2 * m01) from by
        ext u; simp [W]]
      exact memLp_finsetSum' (offDiagPairs n) fun p _ ↦
        ((hY_Lp p).add (hY_Lp p.swap)).sub (memLp_const (2 * m01))
    have hH : MemLp (Z n) 2 μ := by
      have hsum : MemLp (∑ i ∈ Finset.range n,
          fun v : NoiseIndex Unit (Sym2 ℕ) → I ↦ ψ (v (.vertex () i))) 2 μ :=
        memLp_finsetSum' (Finset.range n) fun i _ ↦ memLp_vertex_comp_noise hψ hψ_Lp i
      simpa only [Z, Finset.sum_apply] using hsum.const_mul ((n : ℝ) - 1)
    exact hO.sub hH
  exact tendsto_charFun_div_sqrt_cube_sub_eq_zero hW_meas hZ_meas hWZ_Lp hτ hC t

end HajekNoiseCLT

/-! ### 4. Central Limit Theorems for Jointly Exchangeable Dissociated Arrays -/

section MainCLT

/-- **Silverman (1976) / Eagleson–Weber (1978) central limit theorem** (asymptotic-variance
normalization): for a square-integrable jointly exchangeable, jointly dissociated array `X` with
`0 < jointArrayAsympVar P X`, the normalized square sums
`((∑ i < n, ∑ j < n, X (i, j) ω) - E[∑ i < n, ∑ j < n, X (i, j)]) / √(jointArrayAsympVar P X * n^3)`
converge in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_sum_sq_div_jointArrayAsympVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hτ : 0 < jointArrayAsympVar P X) :
    TendstoInDistribution
      (fun n ω ↦
        ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) -
          ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P) /
          Real.sqrt (jointArrayAsympVar P X * (n : ℝ) ^ 3))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  obtain ⟨g, ψ, hg, hψ, hcode, hψ_Lp, hψ_mean, hψ_sq, C, _, hC⟩ :=
    exists_hajek_l2_approx_dissociated hexch hd hX_meas hX_Lp
  let tauSq := jointArrayAsympVar P X
  let m01 := ∫ ω, X (0, 1) ω ∂P
  let μ := noiseMeasure Unit (Sym2 ℕ)
  let s (n : ℕ) := Real.sqrt (tauSq * (n : ℝ) ^ 3)
  let U (n : ℕ) (ω : Ω) :=
    ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) -
      ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P) / s n
  let V (n : ℕ) (ω : Ω) := (∑ p ∈ offDiagPairs n, (X p ω + X p.swap ω - 2 * m01)) / s n
  let W (n : ℕ) (u : NoiseIndex Unit (Sym2 ℕ) → I) :=
    (∑ p ∈ offDiagPairs n,
      (jointArray (fun q ↦ g q.2) p u + jointArray (fun q ↦ g q.2) p.swap u - 2 * m01)) / s n
  have hU_aem : ∀ n, AEMeasurable (U n) P := fun n ↦
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hX_meas (i, j)).sub_const
      _).div_const _ |>.aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun_filter hU_aem aemeasurable_id fun t ↦ ?_
  have h_uw : Tendsto (fun n ↦ charFun (P.map (U n)) t - charFun (μ.map (W n)) t)
      atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_charFun_sum_sq_sub_offDiag hexch hd hX_meas hX_Lp hτ t)).congr fun n ↦ by
      have hF : Measurable (fun x : ℕ × ℕ → ℝ ↦
          (∑ p ∈ offDiagPairs n, (x p + x p.swap - 2 * m01)) / s n) :=
        (Finset.measurable_sum _ fun p _ ↦
          ((measurable_pi_apply p).add (measurable_pi_apply p.swap)).sub_const _).div_const _
      change charFun (P.map (U n)) t - charFun (P.map (V n)) t = _
      rw [(identDistrib_of_coding hX_meas hg hcode hF).map_eq]
  have h_wz := tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_charFun_offDiag_noise_sub_hajek hX_meas hX_Lp hg hψ hcode hψ_Lp hτ hC t)
  have hsum := (h_uw.add h_wz).add
    ((tendstoInDistribution_hajek_vertex_sum hψ hψ_mean hτ hψ_sq).tendsto_charFun_filter t)
  rw [zero_add, zero_add] at hsum
  exact hsum.congr fun n ↦ by ring

/-- **Silverman (1976) / Eagleson–Weber (1978) central limit theorem** (empirical-variance
normalization): for a square-integrable jointly exchangeable, jointly dissociated array `X` with
`0 < jointArrayAsympVar P X`, the variance-normalized square sums
`((∑ i < n, ∑ j < n, X (i, j) ω) - E[∑ i < n, ∑ j < n, X (i, j)])` divided by
`√Var[∑ i < n, ∑ j < n, X (i, j); P]` converge in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_sum_sq_div_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ × ℕ → Ω → ℝ}
    (hexch : JointlyExchangeable P X) (hd : JointlyDissociated P X)
    (hX_meas : ∀ p, Measurable (X p)) (hX_Lp : ∀ p, MemLp (X p) 2 P)
    (hτ : 0 < jointArrayAsympVar P X) :
    TendstoInDistribution
      (fun n ω ↦
        ((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) -
          ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P) /
          Real.sqrt Var[fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω; P])
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let tauSq := jointArrayAsympVar P X
  let v (n : ℕ) := Var[fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω; P]
  let num (n : ℕ) (ω : Ω) := (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω) -
    ∫ ω', (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, X (i, j) ω') ∂P
  let U (n : ℕ) (ω : Ω) := num n ω / Real.sqrt (tauSq * (n : ℝ) ^ 3)
  let T (n : ℕ) (ω : Ω) := num n ω / Real.sqrt (v n)
  let r (n : ℕ) (_ : Ω) := Real.sqrt (v n / (tauSq * (n : ℝ) ^ 3))
  have hr_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (v n / (tauSq * (n : ℝ) ^ 3))) atTop (𝓝 1) := by
    have hdiv :=
      (tendsto_variance_div_cube_jointlyExchangeable hexch hd hX_meas hX_Lp).div_const tauSq
    rw [div_self hτ.ne'] at hdiv
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (hdiv.congr fun n ↦ by dsimp only [v, tauSq]; ring)
  have hr_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |r n ω - 1|}) atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hr_lim) ε hε] with n hn
    have hempty : {ω : Ω | ε ≤ |r n ω - 1|} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hω ↦ not_le_of_gt hn hω
    rw [hempty, measureReal_empty]
  have h_div := (tendstoInDistribution_sum_sq_div_jointArrayAsympVar
    hexch hd hX_meas hX_Lp hτ).div_of_tendsto_measure_abs_sub_ge
    one_ne_zero (fun _ ↦ aemeasurable_const) hr_prob
  have hT_aem : ∀ n, AEMeasurable (T n) P := fun n ↦
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hX_meas (i, j)).sub_const
      _).div_const _ |>.aemeasurable
  have hXY_ae : ∀ᶠ n in atTop, (fun ω ↦ U n ω / r n ω) =ᵐ[P] T n := by
    have hv_ev :=
      eventually_pos_variance_sum_sq_of_jointArrayAsympVar_pos hexch hd hX_meas hX_Lp hτ
    filter_upwards [hv_ev, eventually_ge_atTop 1] with n hv_pos hn1
    refine Eventually.of_forall fun ω ↦ ?_
    have hden_pos : 0 < tauSq * (n : ℝ) ^ 3 := by positivity
    dsimp only [U, r, T, v]; rw [Real.sqrt_div hv_pos.le]
    field_simp [Real.sqrt_ne_zero'.mpr hden_pos]
  exact h_div.congr' hT_aem hXY_ae (Eventually.of_forall fun x ↦ div_one x)

end MainCLT

end ProbabilityTheory
