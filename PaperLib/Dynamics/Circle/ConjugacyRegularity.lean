module

public import PaperLib.Dynamics.Circle.SmoothExpandingMap
public import PaperLib.Dynamics.Circle.ExpandingConjugacyMME
public import PaperLib.Dynamics.Circle.ExpandingTransferOperator
public import PaperLib.Dynamics.Circle.VectorField

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift

/-!
# Shub--Sullivan Smooth Conjugacy Regularity Bootstrap for Expanding Circle Maps

Exact normalized lift characterization of $C^r$ ($r \ne 0$) conjugacy between an expanding circle
map $f : \mathbb{S} \to \mathbb{S}$ and `circleMulMap (expandingDeg f)`, weighted Ruelle
transfer operators $T_k$ on $C^1(\mathbb{S})$ with exponential $C^1$-contraction for $k \ge 1$,
and the Shub--Sullivan $C^2 \to C^r$ regularity bootstrap ($2 \le r \le \omega$) under standard
Lean axioms.

## Main declarations

- `Dynamics.isSmoothlyConjugateCircleMap_circleMulMap_iff_exact`: normalized lift characterization
  of $C^r$ conjugacy to `circleMulMap (expandingDeg f)` via $\Psi(\tilde{f}(x)) = K \Psi(x)$.
- `Dynamics.weightedTransferOp`, `Dynamics.weightedTransferOp_def`,
  `Dynamics.weightedTransferOp_apply`, `Dynamics.weightedTransferOp_of_not_isExpandingCircleMap`,
  `Dynamics.weightedTransferOp_iterate_apply`, `Dynamics.norm_weightedTransferOp_iterate_le`:
  weighted Ruelle transfer operator $T_k$ on `CircleC1VectorField` and its exponential $C^1$
  contraction estimate.
- `Dynamics.contDiff_conjLift_of_two`, `Dynamics.isSmoothlyConjugateCircleMap_of_two`: the
  Shub--Sullivan $C^2 \to C^r$ regularity bootstrap for $2 \le r \le \omega$.
- `Dynamics.isSmoothlyConjugateCircleMap_of_two_circleMulMap`,
  `Dynamics.contDiff_affineLift_of_two`,
  `Dynamics.not_isSmoothlyConjugateCircleMap_two_sinCosExpandingMap`,
  `Dynamics.weightedTransferOp_circleMulMap_sinTwoPi`,
  `Dynamics.norm_weightedTransferOp_sinCosExpandingMap_le`: linear, affine, and non-linearizable
  analytic witnesses.

## References

* Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani, *Normal
  distribution of Lyapunov exponents of periodic orbits for expanding circle maps*,
  arXiv:2511.15662 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

section SmoothLiftCharacterization

/-- For $r \ne 0$ and a $C^r$ expanding circle map $f$, $C^r$-conjugacy to
`circleMulMap (expandingDeg f)` holds iff there is a $C^r$ lift $\Psi : \mathbb{R} \to
\mathbb{R}$ satisfying $\Psi(x + 1) = \Psi(x) + 1$, $\Psi'(x) > 0$, and the exact
semiconjugacy $\Psi(\tilde{f}(x)) = \mathrm{expandingDeg}(f)\,\Psi(x)$ with no offset. -/
theorem isSmoothlyConjugateCircleMap_circleMulMap_iff_exact {r : ℕ∞ω} (hr : r ≠ 0)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f)) ↔
      ∃ Ψ : ℝ → ℝ, ContDiff ℝ r Ψ ∧ (∀ x : ℝ, Ψ (x + 1) = Ψ x + 1) ∧
        (∀ x : ℝ, 0 < deriv Ψ x) ∧
        (∀ x : ℝ, Ψ (circleMapLift f x) = (expandingDeg f : ℝ) * Ψ x) := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  refine ⟨fun hconj ↦ ?_, fun ⟨Ψ, hΨ_cd, hΨ_per, hΨ_pos, hΨ_eq⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ_conj, Ψ₀, hΨ₀_cd, hΨ₀_lift, hΨ₀_per, hΨ₀_pos⟩ :=
      (isSmoothlyConjugateCircleMap_circleMulMap_iff_pos hr f (expandingDeg f)).mp hconj
    have hL2 : IsCircleMapLift (fun x : ℝ ↦ (expandingDeg f : ℝ) * Ψ₀ x)
        (circleMulMap (expandingDeg f) ∘ ⇑φ) := ⟨continuous_const.mul hΨ₀_lift.continuous_lift,
      fun x ↦ by simp only [comp_apply, ← hΨ₀_lift.semiconj x, circleMulMap_coe]⟩
    obtain ⟨m, hm⟩ := (hφ_conj ▸ hΨ₀_lift.comp hF).exists_int_sub_eq_of_isCircleMapLift hL2
    have hK : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    have hKsub : (expandingDeg f : ℝ) - 1 ≠ 0 := by linarith
    let c : ℝ := (m : ℝ) / ((expandingDeg f : ℝ) - 1)
    refine ⟨fun x ↦ Ψ₀ x + c, hΨ₀_cd.add contDiff_const,
      fun x ↦ by dsimp only; rw [hΨ₀_per x]; ring,
      fun x ↦ by simpa only [deriv_add_const] using hΨ₀_pos x, fun x ↦ ?_⟩
    have hm' := hm x; dsimp only [comp_apply, c] at hm' ⊢; rw [hm']; field_simp [hKsub]; ring
  · rw [isSmoothlyConjugateCircleMap_iff]
    refine ⟨diffeomorphOfCircleLift r hr Ψ hΨ_cd hΨ_per hΨ_pos, funext fun z ↦ ?_⟩
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [comp_apply, comp_apply, ← hF.semiconj x, diffeomorphOfCircleLift_coe,
      diffeomorphOfCircleLift_coe, hΨ_eq x, ← circleMulMap_coe]

end SmoothLiftCharacterization

section WeightedTransferOperator

private lemma expandingBranch_zero_zero (f : UnitAddCircle → UnitAddCircle) :
    expandingBranch (circleMapLift f) 0 0 = id := funext fun u ↦ by
  simpa [expandingBranch_apply, expandingCircleLiftInv_def] using
    Function.leftInverse_invFun Function.injective_id u

private lemma contDiff_expandingBranch_two {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) :
    ContDiff ℝ (2 : ℕ∞ω) (expandingBranch (circleMapLift f) n j) :=
  contDiff_expandingBranch (by decide) hf.contDiff_circleMapLift hf.one_lt_deriv_circleMapLift n j

private lemma expandingBranch_comp_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (i : Fin (expandingDeg f))
    (k : Fin (expandingDeg f ^ n)) (x : ℝ) :
    expandingBranch (circleMapLift f) n k.val (expandingBranch (circleMapLift f) 1 i.val x) =
      expandingBranch (circleMapLift f) (n + 1) (i.val + expandingDeg f * k.val) x := by
  have hF := isCircleMapLift_circleMapLift hf.continuous; have hd := hf.one_lt_deriv_circleMapLift
  refine ((bijective_of_one_lt_deriv hd).iterate (n + 1)).1 ?_
  rw [iterate_expandingBranch hd (n + 1) _ x, Function.iterate_succ_apply',
    iterate_expandingBranch hd n k.val _, show (k.val : ℝ) = ((k.val : ℤ) : ℝ) by norm_cast,
    hF.map_add_int_eq_add_mul_degree _ (k.val : ℤ), ← hF.circleMapDegree_eq,
    ← hf.coe_expandingDeg, show circleMapLift f (expandingBranch (circleMapLift f) 1 i.val x) =
      x + (i.val : ℝ) by simpa using iterate_expandingBranch hd 1 i.val x]; push_cast; ring

private lemma deriv_expandingBranch_comp_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (i : Fin (expandingDeg f))
    (k : Fin (expandingDeg f ^ n)) (x : ℝ) :
    deriv (expandingBranch (circleMapLift f) n k.val)
        (expandingBranch (circleMapLift f) 1 i.val x) *
        deriv (expandingBranch (circleMapLift f) 1 i.val) x =
      deriv (expandingBranch (circleMapLift f) (n + 1) (i.val + expandingDeg f * k.val)) x := by
  have hc := (deriv_comp x ((contDiff_expandingBranch_two hf n k.val).differentiable (by decide) _)
    ((contDiff_expandingBranch_two hf 1 i.val).differentiable (by decide) x)).symm
  rwa [show expandingBranch (circleMapLift f) n k.val ∘ expandingBranch (circleMapLift f) 1 i.val =
    expandingBranch (circleMapLift f) (n + 1) (i.val + expandingDeg f * k.val) from
    funext (expandingBranch_comp_one hf n i k)] at hc

private lemma deriv_expandingBranch_le_pow {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) (x : ℝ) :
    deriv (expandingBranch (circleMapLift f) n j) x ≤ (circleMinExpansion f)⁻¹ ^ n := by
  rw [deriv_expandingBranch_eq_inv_circleDeriv hf n j x, circleDeriv_iterate hf n _, inv_pow]
  have hlam : 0 < circleMinExpansion f := zero_lt_one.trans (one_lt_circleMinExpansion hf)
  refine inv_anti₀ (pow_pos hlam n) ((by simp :
    circleMinExpansion f ^ n = ∏ _k ∈ Finset.range n, circleMinExpansion f).trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ hlam.le) fun k _ ↦ circleMinExpansion_le_circleDeriv hf _))

private lemma pow_deriv_expandingBranch_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k n j : ℕ) (x : ℝ) :
    (deriv (expandingBranch (circleMapLift f) n j) x) ^ k ≤
      (circleMinExpansion f)⁻¹ ^ (k * n) := by
  rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (deriv_expandingBranch_pos hf n j x).le
    (deriv_expandingBranch_le_pow hf n j x) k

private lemma abs_deriv_deriv_expandingBranch_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) (x : ℝ) :
    |deriv (deriv (expandingBranch (circleMapLift f) n j)) x| ≤
      expandingDistortionConst f * deriv (expandingBranch (circleMapLift f) n j) x := by
  let ψ := expandingBranch (circleMapLift f) n j; have hpos := deriv_expandingBranch_pos hf n j
  have hle : ‖deriv (deriv ψ) x / deriv ψ x‖ ≤ expandingDistortionConst f := by
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp (((contDiff_expandingBranch_two hf n
      j).differentiable_deriv_two x).hasDerivAt.log (hpos x).ne')).norm ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x)
    rw [slope_def_field, Real.norm_eq_abs, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ht))).mpr
      (by simpa only [mul_comm] using abs_log_deriv_iterate_expandingBranch_sub_le hf n j t x)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos x)] at hle; exact (div_le_iff₀ (hpos x)).mp hle

private noncomputable def rawWeightedSum (f : UnitAddCircle → UnitAddCircle) (k : ℕ)
    (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (expandingDeg f), (deriv (expandingBranch (circleMapLift f) 1 j.val) x) ^ (k + 1) *
    φ (expandingBranch (circleMapLift f) 1 j.val x)

private noncomputable def rawWeightedRemStep (f : UnitAddCircle → UnitAddCircle) (k : ℕ)
    (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (expandingDeg f), (k + 1 : ℝ) *
    (deriv (expandingBranch (circleMapLift f) 1 j.val) x) ^ k *
    deriv (deriv (expandingBranch (circleMapLift f) 1 j.val)) x *
    φ (expandingBranch (circleMapLift f) 1 j.val x)

private lemma rawWeightedSum_iterate_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k n : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    (rawWeightedSum f k)^[n] φ x = ∑ j : Fin (expandingDeg f ^ n),
      (deriv (expandingBranch (circleMapLift f) n j.val) x) ^ (k + 1) *
        φ (expandingBranch (circleMapLift f) n j.val x) := by
  induction n generalizing x with
  | zero => rw [Function.iterate_zero_apply, pow_zero, Fin.sum_univ_one, Fin.val_zero,
      expandingBranch_zero_zero f]; simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, rawWeightedSum]; simp_rw [ih, Finset.mul_sum]
    simp_rw [← mul_assoc, ← mul_pow, mul_comm (deriv (expandingBranch (circleMapLift f) 1 _) x),
      deriv_expandingBranch_comp_one hf n _ _ x, expandingBranch_comp_one hf n _ _ x]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans
      (finProdFinEquiv.trans (finCongr (pow_succ (expandingDeg f) n).symm))) _ _ fun _ ↦ rfl

private lemma rawWeightedSum_iterate_sub (f : UnitAddCircle → UnitAddCircle) (k : ℕ) :
    ∀ (m : ℕ) (ψ₁ ψ₂ : ℝ → ℝ), (rawWeightedSum f k)^[m] (fun y ↦ ψ₁ y - ψ₂ y) =
      fun y ↦ (rawWeightedSum f k)^[m] ψ₁ y - (rawWeightedSum f k)^[m] ψ₂ y
  | 0, _, _ => rfl
  | m + 1, ψ₁, ψ₂ => by
    have hsub (φ₁ φ₂ : ℝ → ℝ) : rawWeightedSum f k (fun z ↦ φ₁ z - φ₂ z) =
        fun u ↦ rawWeightedSum f k φ₁ u - rawWeightedSum f k φ₂ u :=
      funext fun _ ↦ by simp [rawWeightedSum, mul_sub, Finset.sum_sub_distrib]
    rw [Function.iterate_succ_apply, hsub, rawWeightedSum_iterate_sub f k m]; rfl

private lemma periodic_rawWeightedSum_of_periodic {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k : ℕ) {φ : ℝ → ℝ} (hφ : Periodic φ 1) :
    Periodic (rawWeightedSum f k φ) 1 := fun x ↦ by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  let ψc : UnitAddCircle → ℝ := fun p ↦ (circleDeriv f p)⁻¹ ^ (k + 1) * hφ.lift p
  have hrew (u : ℝ) : rawWeightedSum f k φ u = ∑ j : Fin (expandingDeg f),
      ψc ((expandingBranch (circleMapLift f) 1 j.val u : ℝ) : UnitAddCircle) :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [ψc, hφ.lift_coe,
      deriv_expandingBranch_eq_inv_circleDeriv hf 1 j.val u, Function.iterate_one]
  rw [hrew (x + 1), hrew x, ← sum_preimage_singleton_eq hf hF (x + 1) ψc,
    ← sum_preimage_singleton_eq hf hF x ψc, AddCircle.coe_add_period]

private lemma contDiff_rawWeightedSum {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k : ℕ) (η : CircleC1VectorField) :
    ContDiff ℝ 1 (rawWeightedSum f k ⇑η) := ContDiff.sum fun j _ ↦ by
  have hbr := contDiff_expandingBranch_two hf 1 j.val
  exact (((contDiff_succ_iff_deriv.mp (hbr : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞ω) _)).2.2).pow
    (k + 1)).mul (η.contDiff.comp (hbr.of_le (by decide)))

private lemma hasDerivAt_weightedTerm {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k n j : ℕ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (x : ℝ) :
    HasDerivAt (fun u ↦ (deriv (expandingBranch (circleMapLift f) n j) u) ^ (k + 1) *
        φ (expandingBranch (circleMapLift f) n j u))
      ((deriv (expandingBranch (circleMapLift f) n j) x) ^ (k + 2) *
          deriv φ (expandingBranch (circleMapLift f) n j x) +
        (k + 1 : ℝ) * (deriv (expandingBranch (circleMapLift f) n j) x) ^ k *
          deriv (deriv (expandingBranch (circleMapLift f) n j)) x *
          φ (expandingBranch (circleMapLift f) n j x)) x := by
  let ψ := expandingBranch (circleMapLift f) n j; have hψ := contDiff_expandingBranch_two hf n j
  have hpow : HasDerivAt (fun u ↦ (deriv ψ u) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (deriv ψ x) ^ k *
      deriv (deriv ψ) x) x := by
    simpa using ((hψ.differentiable_deriv_two x).hasDerivAt).fun_pow (k + 1)
  refine (hpow.fun_mul ((hφ (ψ x)).hasDerivAt.comp x
    (hψ.differentiable (by decide) x).hasDerivAt)).congr_deriv ?_
  dsimp only [ψ, Function.comp_apply]; push_cast
  rw [show k + 2 = k + 1 + 1 by omega, pow_succ']; ring

private lemma hasDerivAt_rawWeightedSum {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k : ℕ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (x : ℝ) :
    HasDerivAt (rawWeightedSum f k φ)
      (rawWeightedSum f (k + 1) (deriv φ) x + rawWeightedRemStep f k φ x) x := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    fun (j : Fin (expandingDeg f)) _ ↦ hasDerivAt_weightedTerm hf k 1 j.val hφ x
  change HasDerivAt (fun u ↦ ∑ j : Fin (expandingDeg f),
    (deriv (expandingBranch (circleMapLift f) 1 j.val) u) ^ (k + 1) *
      φ (expandingBranch (circleMapLift f) 1 j.val u)) _ x
  convert hsum using 1; simp only [rawWeightedSum, rawWeightedRemStep, Finset.sum_add_distrib]

private lemma abs_rawWeightedSum_iterate_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k n : ℕ) {φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ y : ℝ, |φ y| ≤ C) (x : ℝ) :
    |(rawWeightedSum f k)^[n] φ x| ≤
      Real.exp (expandingDistortionConst f) * (circleMinExpansion f)⁻¹ ^ (k * n) * C := by
  have hlam : 0 < circleMinExpansion f := zero_lt_one.trans (one_lt_circleMinExpansion hf)
  rw [rawWeightedSum_iterate_apply hf k n φ x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun j : Fin (expandingDeg f ^ n) ↦ (circleMinExpansion f)⁻¹ ^ (k * n) * C *
      deriv (expandingBranch (circleMapLift f) n j.val) x) fun j _ ↦ by
    have hpos := deriv_expandingBranch_pos hf n j.val x
    rw [abs_mul, abs_pow, abs_of_pos hpos, pow_succ, mul_assoc]
    exact (mul_le_mul (pow_deriv_expandingBranch_le hf k n j.val x) (mul_le_mul_of_nonneg_left
      (hφ _) hpos.le) (by positivity) (by positivity)).trans_eq (by ring)).trans ?_)
  rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left
    (sum_deriv_expandingBranch_le hf n x) (by positivity)).trans_eq (by ring)

private lemma norm_rawWeightedSum_iterate_c1_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k n : ℕ) (η : CircleC1VectorField) :
    (∀ x : ℝ, |(rawWeightedSum f k)^[n] (⇑η) x| ≤
        Real.exp (expandingDistortionConst f) * (circleMinExpansion f)⁻¹ ^ (k * n) * ‖η‖) ∧
      (∀ x : ℝ, |deriv ((rawWeightedSum f k)^[n] (⇑η)) x| ≤
        ((k + 1 : ℝ) * expandingDistortionConst f + 1) *
          Real.exp (expandingDistortionConst f) * (circleMinExpansion f)⁻¹ ^ (k * n) * ‖η‖) := by
  refine ⟨fun x ↦ abs_rawWeightedSum_iterate_le hf k n (norm_nonneg η) η.abs_apply_le_norm x,
    fun x ↦ ?_⟩
  rw [funext (rawWeightedSum_iterate_apply hf k n ⇑η), (HasDerivAt.fun_sum (u := Finset.univ)
    fun j _ ↦ hasDerivAt_weightedTerm hf k n j.val η.differentiable_coe x).deriv]
  have hlam := one_lt_circleMinExpansion hf; have hD := expandingDistortionConst_nonneg f
  have hlam_inv_le : (circleMinExpansion f)⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans hlam)).le (inv_lt_one_of_one_lt₀ hlam).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun j : Fin (expandingDeg f ^ n) ↦
      ((k + 1 : ℝ) * expandingDistortionConst f + 1) * (circleMinExpansion f)⁻¹ ^ (k * n) *
        ‖η‖ * deriv (expandingBranch (circleMapLift f) n j.val) x) fun j _ ↦ by
    set ψ := expandingBranch (circleMapLift f) n j.val
    have hpos := deriv_expandingBranch_pos hf n j.val x
    have hpow := pow_deriv_expandingBranch_le hf k n j.val x
    have hd1 : deriv ψ x ≤ 1 := (deriv_expandingBranch_le_pow hf n j.val x).trans hlam_inv_le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_pow, abs_of_pos hpos, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < k + 1), abs_of_pos hpos,
      show k + 2 = 1 + k + 1 by omega, pow_add, pow_add, pow_one]
    linarith [mul_le_mul (mul_le_mul hd1 hpow (by positivity) zero_le_one)
        (mul_le_mul_of_nonneg_left (η.abs_deriv_le_norm (ψ x)) hpos.le) (by positivity)
        (by positivity),
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ k + 1))
        (mul_le_mul (abs_deriv_deriv_expandingBranch_le hf n j.val x) (η.abs_apply_le_norm (ψ x))
          (abs_nonneg _) (by positivity)) (by positivity) (by positivity)]).trans ?_)
  rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left
    (sum_deriv_expandingBranch_le hf n x) (by positivity)).trans_eq (by ring)

private noncomputable def weightedTransferCLM {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k : ℕ) : CircleC1VectorField →L[ℝ] CircleC1VectorField :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ ⟨rawWeightedSum f k ⇑η,
        periodic_rawWeightedSum_of_periodic hf k η.periodic, contDiff_rawWeightedSum hf k η⟩
      map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by
        simp [rawWeightedSum, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by
        simp [rawWeightedSum, Finset.mul_sum, mul_left_comm] }
    (((k + 1 : ℝ) * expandingDistortionConst f + 2) *
      Real.exp (expandingDistortionConst f) * (circleMinExpansion f)⁻¹ ^ k)
    fun η ↦ by
      have hbd := norm_rawWeightedSum_iterate_c1_le hf k 1 η
      rw [Function.iterate_one, mul_one] at hbd
      exact (CircleC1VectorField.norm_le_of_bounds (fun x _ ↦ hbd.1 x)
        (fun x _ ↦ hbd.2 x)).trans_eq (by ring)

/-- Weighted Ruelle transfer operator $T_k$ on `CircleC1VectorField` defined for $C^2$ expanding
maps by $(T_k \eta)(x) = \sum_{j = 0}^{K - 1} (\psi_{1, j}'(x))^{k + 1} \eta(\psi_{1, j}(x))$,
and $0$ when $f$ is not $C^2$ expanding. -/
noncomputable def weightedTransferOp (f : UnitAddCircle → UnitAddCircle) (k : ℕ) :
    CircleC1VectorField →L[ℝ] CircleC1VectorField :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun hf ↦ weightedTransferCLM hf k) (fun _ ↦ 0)

/-- On any map that is not $C^2$ expanding, `weightedTransferOp f k = 0`. -/
theorem weightedTransferOp_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) (k : ℕ) : weightedTransferOp f k = 0 := by
  rw [weightedTransferOp, dite_eq_right_of_eq_false (eq_false hf)]

/-- Pointwise evaluation of `Dynamics.weightedTransferOp f k` on `CircleC1VectorField`. -/
theorem weightedTransferOp_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k : ℕ) (η : CircleC1VectorField) (x : ℝ) :
    weightedTransferOp f k η x = ∑ j : Fin (expandingDeg f),
      (deriv (expandingBranch (circleMapLift f) 1 j.val) x) ^ (k + 1) *
        η (expandingBranch (circleMapLift f) 1 j.val x) := by
  rw [weightedTransferOp, dite_eq_left_of_eq_true (eq_true hf)]; rfl

/-- Definitional characterization of `Dynamics.weightedTransferOp`. -/
lemma weightedTransferOp_def (f : UnitAddCircle → UnitAddCircle) (k : ℕ)
    (η : CircleC1VectorField) (x : ℝ) :
    weightedTransferOp f k η x =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun _ ↦ ∑ j : Fin (expandingDeg f),
          (deriv (expandingBranch (circleMapLift f) 1 j.val) x) ^ (k + 1) *
            η (expandingBranch (circleMapLift f) 1 j.val x))
        (fun _ ↦ 0) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [dite_eq_left_of_eq_true (eq_true hf), weightedTransferOp_apply hf]
  · rw [dite_eq_right_of_eq_false (eq_false hf),
      weightedTransferOp_of_not_isExpandingCircleMap hf, zero_apply,
      CircleC1VectorField.zero_apply]

private lemma weightedTransferOp_iterate_coe_eq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k n : ℕ) (η : CircleC1VectorField) :
    ⇑((weightedTransferOp f k)^[n] η) = (rawWeightedSum f k)^[n] ⇑η := by
  induction n with
  | zero => rfl
  | succ n ih => ext x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      weightedTransferOp_apply hf, ← ih]; rfl

/-- Iterated pointwise branch-sum formula for `(weightedTransferOp f k)^[n] η`. -/
theorem weightedTransferOp_iterate_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k n : ℕ) (η : CircleC1VectorField) (x : ℝ) :
    (weightedTransferOp f k)^[n] η x = ∑ j : Fin (expandingDeg f ^ n),
      (deriv (expandingBranch (circleMapLift f) n j.val) x) ^ (k + 1) *
        η (expandingBranch (circleMapLift f) n j.val x) := by
  rw [weightedTransferOp_iterate_coe_eq hf k n η, rawWeightedSum_iterate_apply hf k n ⇑η x]

/-- Uniform $C^1$-contraction bound for iterates of `weightedTransferOp f k`:
$\|T_k^n \eta\|_1 \le ((k + 1) D(f) + 2) e^{D(f)} \lambda_*(f)^{-k n} \|\eta\|_1$. -/
theorem norm_weightedTransferOp_iterate_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (k n : ℕ) (η : CircleC1VectorField) :
    ‖(weightedTransferOp f k)^[n] η‖ ≤
      ((k + 1 : ℝ) * expandingDistortionConst f + 2) *
        Real.exp (expandingDistortionConst f) * (circleMinExpansion f)⁻¹ ^ (k * n) * ‖η‖ := by
  have hbd := norm_rawWeightedSum_iterate_c1_le hf k n η
  rw [← weightedTransferOp_iterate_coe_eq hf k n η] at hbd
  exact (CircleC1VectorField.norm_le_of_bounds (fun x _ ↦ hbd.1 x)
    (fun x _ ↦ hbd.2 x)).trans_eq (by ring)

end WeightedTransferOperator

section FiniteBootstrap

private lemma periodic_deriv_one {Ψ : ℝ → ℝ} (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1) :
    Periodic (deriv Ψ) 1 := fun x ↦ by
  rw [← deriv_comp_add_const Ψ 1 x, show (fun u ↦ Ψ (u + 1)) = fun u ↦ Ψ u + 1 from
    funext hΨ_per, deriv_add_const]

private lemma periodic_iteratedDeriv {φ : ℝ → ℝ} (hφ : Periodic φ 1) (j : ℕ) :
    Periodic (iteratedDeriv j φ) 1 := fun u ↦ by
  rw [← congr_fun (iteratedDeriv_comp_add_const j φ 1) u]; congr 1; exact funext hφ

private lemma periodic_bounded_of_continuous {φ : ℝ → ℝ} (hper : Periodic φ 1)
    (hcont : Continuous φ) : ∃ C ≥ 0, ∀ x : ℝ, |φ x| ≤ C := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    hcont.abs.continuousOn; refine ⟨|φ x₀|, abs_nonneg _, fun x ↦ ?_⟩
  have h := (hper.int_mul ⌊x⌋ (Int.fract x)).symm; rw [mul_one, Int.fract_add_floor] at h
  exact h ▸ hx₀ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma lift_add_nat {Ψ : ℝ → ℝ} (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1) (x : ℝ) :
    ∀ j : ℕ, Ψ (x + j) = Ψ x + j
  | 0 => by simp
  | j + 1 => by push_cast; rw [← add_assoc, hΨ_per, lift_add_nat hΨ_per]; ring

private lemma semiconj_iterate {F Ψ : ℝ → ℝ} {K : ℝ} (hΨ_eq : ∀ x : ℝ, Ψ (F x) = K * Ψ x) :
    ∀ n : ℕ, ∀ x : ℝ, Ψ (F^[n] x) = K ^ n * Ψ x
  | 0, _ => by simp
  | n + 1, x => by
    rw [Function.iterate_succ_apply', hΨ_eq, semiconj_iterate hΨ_eq n, pow_succ']; ring

private lemma deriv_expandingBranch_mul_deriv_lift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {Ψ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 2 Ψ)
    (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1)
    (hΨ_eq : ∀ x : ℝ, Ψ (circleMapLift f x) = (expandingDeg f : ℝ) * Ψ x) (n j : ℕ) (x : ℝ) :
    deriv (expandingBranch (circleMapLift f) n j) x *
        deriv Ψ (expandingBranch (circleMapLift f) n j x) =
      deriv Ψ x / (expandingDeg f : ℝ) ^ n := by
  have hf1 := hf.mono_regularity le_rfl hf.one_le
  have hK : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hdL := (((hΨ_cd.differentiable (by decide) _).hasDerivAt).comp x
    ((hasDerivAt_expandingBranch hf1 n j x).congr_deriv
      (deriv_expandingBranch_eq_inv_circleDeriv hf1 n j x).symm)).const_mul
    ((expandingDeg f : ℝ) ^ n)
  rw [show (fun y : ℝ ↦ (expandingDeg f : ℝ) ^ n *
      (Ψ ∘ expandingBranch (circleMapLift f) n j) y) = fun y : ℝ ↦ Ψ y + (j : ℝ) from
    funext fun y ↦ by dsimp only [comp_apply]; rw [← semiconj_iterate hΨ_eq n,
      iterate_expandingBranch hf.one_lt_deriv_circleMapLift n j y, lift_add_nat hΨ_per]] at hdL
  have hEq := hdL.unique ((hΨ_cd.differentiable (by decide) x).hasDerivAt.add_const (j : ℝ))
  rw [eq_div_iff (pow_ne_zero n (by linarith))]; linarith

private lemma contDiff_branch_rem_decomp {m : ℕ} (hm : 2 ≤ m)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap m f)
    {Ψ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 2 Ψ) (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1)
    (hΨ_eq : ∀ x : ℝ, Ψ (circleMapLift f x) = (expandingDeg f : ℝ) * Ψ x)
    {k : ℕ} (hk2 : k + 2 ≤ m) (hg_k : ContDiff ℝ k (deriv Ψ)) (j : ℕ) (hjk : j ≤ k) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ((k + 1 - j : ℕ) : ℕ∞ω) R ∧ Periodic R 1 ∧
      ∀ x : ℝ, iteratedDeriv j (deriv Ψ) x =
        rawWeightedSum f j (iteratedDeriv j (deriv Ψ)) x + R x := by
  have hf2 : IsExpandingCircleMap 2 f := hf.mono_regularity (by decide) (by exact_mod_cast hm)
  have hf_k2 : IsExpandingCircleMap (k + 2 : ℕ) f :=
    hf.mono_regularity (by exact_mod_cast (by omega : 1 ≤ k + 2)) (by exact_mod_cast hk2)
  induction j with
  | zero =>
    refine ⟨0, contDiff_zero_fun, fun _ ↦ rfl, fun x ↦ ?_⟩
    have hK : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    rw [iteratedDeriv_zero, Pi.zero_apply, add_zero, rawWeightedSum]
    simp_rw [zero_add, pow_one,
      deriv_expandingBranch_mul_deriv_lift hf hΨ_cd hΨ_per hΨ_eq 1 _ x, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; field_simp [show (expandingDeg f : ℝ) ≠ 0 by linarith]
  | succ j ih =>
    obtain ⟨R, hR_cd, hR_per, hR_eq⟩ := ih (Nat.le_of_succ_le hjk)
    have hgj_cd : ContDiff ℝ ((k - j : ℕ) : ℕ∞ω) (iteratedDeriv j (deriv Ψ)) := by
      rw [iteratedDeriv_eq_iterate]; exact (by rwa [Nat.sub_add_cancel (Nat.le_of_lt hjk)] :
        ContDiff ℝ ((k - j + j : ℕ) : ℕ∞ω) (deriv Ψ)).iterate_deriv' (k - j) j
    have hgj_diff := hgj_cd.differentiable (by exact_mod_cast (by omega : k - j ≠ 0))
    have hR_cd' : ContDiff ℝ (((k - j : ℕ) : ℕ∞ω) + 1) R := by
      convert hR_cd using 2; norm_cast; omega
    have hR_diff := hR_cd'.differentiable (by exact_mod_cast (by omega : (k - j) + 1 ≠ 0))
    let R' : ℝ → ℝ := fun x ↦ rawWeightedRemStep f j (iteratedDeriv j (deriv Ψ)) x + deriv R x
    have hR'_eq (x : ℝ) : iteratedDeriv (j + 1) (deriv Ψ) x =
        rawWeightedSum f (j + 1) (iteratedDeriv (j + 1) (deriv Ψ)) x + R' x := by
      have hsum := (hasDerivAt_rawWeightedSum hf2 j hgj_diff x).fun_add (hR_diff x).hasDerivAt
      rw [show (fun u ↦ rawWeightedSum f j (iteratedDeriv j (deriv Ψ)) u + R u) =
          iteratedDeriv j (deriv Ψ) from funext fun u ↦ (hR_eq u).symm] at hsum
      have hU := ((hgj_diff x).hasDerivAt.congr_deriv rfl).unique hsum
      rw [iteratedDeriv_succ]; dsimp only [R']; linarith [hU]
    have hrem_cd : ContDiff ℝ ((k - j : ℕ) : ℕ∞ω)
        (rawWeightedRemStep f j (iteratedDeriv j (deriv Ψ))) := ContDiff.sum fun i _ ↦ by
      set ψ := expandingBranch (circleMapLift f) 1 i.val
      have hψ : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) ψ := contDiff_expandingBranch
        (by exact_mod_cast (by omega : k + 2 ≠ 0))
        hf_k2.contDiff_circleMapLift hf_k2.one_lt_deriv_circleMapLift 1 i.val
      have hψ1 := (contDiff_succ_iff_deriv.mp (by exact_mod_cast hψ :
        ContDiff ℝ (((k + 1 : ℕ) : ℕ∞ω) + 1) ψ)).2.2
      have hψ2 := (contDiff_succ_iff_deriv.mp (by exact_mod_cast hψ1 :
        ContDiff ℝ ((k : ℕ∞ω) + 1) (deriv ψ))).2.2
      exact ((contDiff_const.mul ((hψ1.of_le (by exact_mod_cast (by omega : k - j ≤ k + 1))).pow
        j)).mul (hψ2.of_le (by exact_mod_cast (by omega : k - j ≤ k)))).mul (hgj_cd.comp
        (hψ.of_le (by exact_mod_cast (by omega : k - j ≤ k + 2))))
    refine ⟨R', (show k + 1 - (j + 1) = k - j by omega) ▸
      hrem_cd.add (contDiff_succ_iff_deriv.mp hR_cd').2.2, fun x ↦ ?_, hR'_eq⟩
    have hid_per := periodic_iteratedDeriv (periodic_deriv_one hΨ_per) (j + 1)
    have hsub (u : ℝ) : R' u = iteratedDeriv (j + 1) (deriv Ψ) u -
        rawWeightedSum f (j + 1) (iteratedDeriv (j + 1) (deriv Ψ)) u := by linarith [hR'_eq u]
    rw [hsub (x + 1), hsub x, hid_per x, periodic_rawWeightedSum_of_periodic hf2 _ hid_per x]

private lemma contDiff_deriv_of_le_finite {m : ℕ} (hm : 2 ≤ m)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap m f)
    {Ψ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 2 Ψ) (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1)
    (hΨ_eq : ∀ x : ℝ, Ψ (circleMapLift f x) = (expandingDeg f : ℝ) * Ψ x) :
    ∀ k : ℕ, k + 1 ≤ m → ContDiff ℝ (k : ℕ∞ω) (deriv Ψ) := by
  have hf2 : IsExpandingCircleMap 2 f := hf.mono_regularity (by decide) (by exact_mod_cast hm)
  have hg1 : ContDiff ℝ 1 (deriv Ψ) :=
    (contDiff_succ_iff_deriv.mp (hΨ_cd : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞ω) Ψ)).2.2
  intro k hk; induction k with
  | zero => exact hg1.of_le bot_le
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa using hg1
    · have hg_k := ih (by omega)
      obtain ⟨Rk, hRk_cd, hRk_per, hRk_eq⟩ :=
        contDiff_branch_rem_decomp hm hf hΨ_cd hΨ_per hΨ_eq (by omega) hg_k k le_rfl
      let Rfield : CircleC1VectorField := ⟨Rk, hRk_per, by simpa using hRk_cd⟩
      let T := weightedTransferOp f k
      have hq_nn : 0 ≤ (circleMinExpansion f)⁻¹ ^ k :=
        pow_nonneg (inv_pos.mpr (zero_lt_one.trans (one_lt_circleMinExpansion hf2))).le k
      have hq_lt : (circleMinExpansion f)⁻¹ ^ k < 1 := pow_lt_one₀
        (inv_pos.mpr (zero_lt_one.trans (one_lt_circleMinExpansion hf2))).le
        (inv_lt_one_of_one_lt₀ (one_lt_circleMinExpansion hf2)) hk_pos.ne'
      let C₁ := ((k + 1 : ℝ) * expandingDistortionConst f + 2) *
        Real.exp (expandingDistortionConst f) * ‖Rfield‖
      have hsum_T : Summable (fun n : ℕ ↦ T^[n] Rfield) := (Summable.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun n ↦ (norm_weightedTransferOp_iterate_le hf2 k n
          Rfield).trans_eq (by dsimp only [C₁]; rw [mul_comm k n, pow_mul]; ring))
        ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left C₁)).of_norm
      let h_lim : CircleC1VectorField := ∑' n : ℕ, T^[n] Rfield
      have hφ_eq (x : ℝ) : iteratedDeriv k (deriv Ψ) x = h_lim x := by
        let φ : ℝ → ℝ := iteratedDeriv k (deriv Ψ)
        obtain ⟨M, hM0, hM⟩ := periodic_bounded_of_continuous (periodic_iteratedDeriv
          (periodic_deriv_one hΨ_per) k) (hg_k.continuous_iteratedDeriv' k)
        have htele (N : ℕ) : ∑ n ∈ Finset.range N, (T^[n] Rfield) x =
            φ x - (rawWeightedSum f k)^[N] φ x := by
          have hstep (n : ℕ) : (T^[n] Rfield) x =
              (rawWeightedSum f k)^[n] φ x - (rawWeightedSum f k)^[n + 1] φ x := by
            rw [weightedTransferOp_iterate_coe_eq hf2 k n Rfield, show (⇑Rfield : ℝ → ℝ) =
              fun y ↦ φ y - rawWeightedSum f k φ y from funext fun y ↦ by
                dsimp only [φ, Rfield, CircleC1VectorField.coe_mk]; linarith [hRk_eq y],
              rawWeightedSum_iterate_sub f k n φ (rawWeightedSum f k φ),
              ← Function.iterate_succ_apply (rawWeightedSum f k) n]
          simp_rw [hstep]; exact Finset.sum_range_sub' (fun n ↦ (rawWeightedSum f k)^[n] φ x) N
        have hrem_zero : Tendsto (fun N ↦ (rawWeightedSum f k)^[N] φ x) atTop (𝓝 0) :=
          squeeze_zero_norm (fun N ↦ by
            rw [Real.norm_eq_abs]; exact (abs_rawWeightedSum_iterate_le hf2 k N hM0 hM x).trans_eq
              (by rw [mul_comm k N, pow_mul]; ring))
            (by simpa only [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn
              hq_lt).mul_const (Real.exp (expandingDistortionConst f))).mul_const M :
              Tendsto (fun N : ℕ ↦ ((circleMinExpansion f)⁻¹ ^ k) ^ N *
                Real.exp (expandingDistortionConst f) * M) atTop (𝓝 0))
        have hsum_x : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (T^[n] Rfield) x) atTop
            (𝓝 (h_lim x)) := ((LinearMap.mkContinuous
          { toFun := fun η : CircleC1VectorField ↦ η x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ by
              rw [CircleC1VectorField.smul_apply, RingHom.id_apply, smul_eq_mul] } 1 fun η ↦ by
          simpa [Real.norm_eq_abs, one_mul] using η.abs_apply_le_norm x).hasSum
          hsum_T.hasSum).tendsto_sum_nat
        simp_rw [htele] at hsum_x
        exact tendsto_nhds_unique (by
          simpa only [sub_zero] using (tendsto_const_nhds (x := φ x)).sub hrem_zero) hsum_x
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞) from rfl]
      exact contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mpr
        ⟨hg_k, (funext hφ_eq : iteratedDeriv k (deriv Ψ) = ⇑h_lim) ▸ h_lim.contDiff⟩

private lemma contDiff_conjLift_finite {m : ℕ} (hm : 2 ≤ m)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap m f)
    {Ψ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 2 Ψ) (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1)
    (hΨ_eq : ∀ x : ℝ, Ψ (circleMapLift f x) = (expandingDeg f : ℝ) * Ψ x) :
    ContDiff ℝ (m : ℕ∞ω) Ψ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show ((k + 2 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast, contDiff_succ_iff_deriv]
  exact ⟨hΨ_cd.differentiable (by decide), fun h ↦ absurd h (by simp),
    contDiff_deriv_of_le_finite hm hf hΨ_cd hΨ_per hΨ_eq (k + 1) le_rfl⟩

end FiniteBootstrap

section UniformJacobianConvergence

private lemma tendstoUniformly_jacobianSum_of_two {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (hf2 : IsExpandingCircleMap 2 f) {Ψ : ℝ → ℝ}
    (hΨ_cd : ContDiff ℝ 2 Ψ) (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1)
    (hΨ_pos : ∀ x : ℝ, 0 < deriv Ψ x)
    (hΨ_eq : ∀ x : ℝ, Ψ (circleMapLift f x) = (expandingDeg f : ℝ) * Ψ x) :
    TendstoUniformly (fun n : ℕ ↦ fun x : ℝ ↦
      ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x)
      (deriv Ψ) atTop := by
  have hg_cd : ContDiff ℝ 1 (deriv Ψ) :=
    (contDiff_succ_iff_deriv.mp (hΨ_cd : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞ω) Ψ)).2.2
  let gField : CircleC1VectorField := ⟨deriv Ψ, periodic_deriv_one hΨ_per, hg_cd⟩
  let invG : CircleC1VectorField := gField.inv fun x ↦ (hΨ_pos x).ne'
  obtain ⟨Mg, hMg0, hMg⟩ := periodic_bounded_of_continuous gField.periodic gField.continuous_coe
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hK : (0 : ℝ) < expandingDeg f := by linarith
  let c : ℝ := ∫ p : UnitAddCircle, invG.toCircle p ∂(expandingCircleMME f)
  have hdecomp (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
      (∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x) -
        c * deriv Ψ x =
      deriv Ψ x * (((expandingDeg f : ℝ)⁻¹ ^ n • (expandingSpectralRem f)^[n] invG) x) := by
    have hjac : (∑ j : Fin (expandingDeg f ^ n),
          deriv (expandingBranch (circleMapLift f) n j.val) x) =
        deriv Ψ x * (((expandingDeg f : ℝ)⁻¹ ^ n • (expandingTransferOp f)^[n] invG) x) := by
      rw [CircleC1VectorField.smul_apply, expandingTransferOp_iterate_apply hf2, Finset.mul_sum,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [invG, gField, CircleC1VectorField.inv_apply, CircleC1VectorField.coe_mk, inv_pow]
      field_simp [(hΨ_pos _).ne', (pow_pos hK n).ne']; rw [mul_right_comm]
      exact (eq_div_iff (pow_pos hK n).ne').mp
        (deriv_expandingBranch_mul_deriv_lift hf hΨ_cd hΨ_per hΨ_eq n j.val x)
    rw [hjac, expandingTransferOp_iterate_eq f hn invG, smul_add, CircleC1VectorField.add_apply,
      expandingSpectralProj_apply hf2 invG, smul_smul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero n hK.ne'), one_smul, CircleC1VectorField.const_apply]
    change deriv Ψ x * (c + _) - c * deriv Ψ x = _; ring
  have hdiff_le (n : ℕ) (hn : 1 ≤ n) : |1 - c| ≤
      Mg * (2 * Real.exp (expandingDistortionConst f) * (expandingDeg f : ℝ)⁻¹ ^ n * ‖invG‖) := by
    let rem := (expandingDeg f : ℝ)⁻¹ ^ n • (expandingSpectralRem f)^[n] invG
    have hint_g : ∫ x in (0 : ℝ)..1, deriv Ψ x = 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hΨ_cd.differentiable
        (by decide) x).hasDerivAt) (hg_cd.continuous.intervalIntegrable 0 1),
        show (1 : ℝ) = 0 + 1 by norm_num, hΨ_per 0]; ring
    have hint_L : ∫ x in (0 : ℝ)..1, ((∑ j : Fin (expandingDeg f ^ n),
        deriv (expandingBranch (circleMapLift f) n j.val) x) - c * deriv Ψ x) = 1 - c := by
      rw [intervalIntegral.integral_sub ((continuous_finsetSum _ fun j _ ↦
        (contDiff_expandingBranch one_ne_zero (hf.contDiff_circleMapLift.of_le hf.one_le)
          hf.one_lt_deriv_circleMapLift n j.val).continuous_deriv_one).intervalIntegrable 0 1)
        ((hg_cd.continuous.const_mul c).intervalIntegrable 0 1),
        sum_deriv_expandingBranch_eq_one_integral hf n,
        intervalIntegral.integral_const_mul, hint_g, mul_one]
    rw [← hint_L]; simp_rw [hdecomp n hn]
    have hbd := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((hg_cd.continuous.mul rem.continuous_coe).norm.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1) fun x _ ↦ by
          change ‖deriv Ψ x * rem x‖ ≤ _; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMg x) ((rem.abs_apply_le_norm x).trans
            (norm_inv_deg_pow_smul_expandingSpectralRem_iterate_le f n invG)) (abs_nonneg _) hMg0)
    rwa [Real.norm_eq_abs, intervalIntegral.integral_const, sub_zero, one_smul] at hbd
  have ht_err : Tendsto (fun n : ℕ ↦ Mg * (2 * Real.exp (expandingDistortionConst f) *
      (expandingDeg f : ℝ)⁻¹ ^ n * ‖invG‖)) atTop (𝓝 0) := by
    simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < expandingDeg f))).const_mul
      (2 * Real.exp (expandingDistortionConst f))).mul_const ‖invG‖).const_mul Mg)
  have hc_one : c = 1 := (sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto
    (ht_err.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall fun n ↦
      hdiff_le (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))))).symm
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_err ε hε
  refine eventually_atTop.mpr ⟨max N 1, fun n hn x ↦ ?_⟩
  have h1 := hdecomp n (le_trans (le_max_right N 1) hn) x; rw [hc_one, one_mul] at h1
  rw [Real.dist_eq, abs_sub_comm, h1, abs_mul]
  have hle : Mg * |((expandingDeg f : ℝ)⁻¹ ^ n • (expandingSpectralRem f)^[n] invG) x| ≤
      Mg * (2 * Real.exp (expandingDistortionConst f) *
        (expandingDeg f : ℝ)⁻¹ ^ n * ‖invG‖) :=
    mul_le_mul_of_nonneg_left ((CircleC1VectorField.abs_apply_le_norm _ x).trans
      (norm_inv_deg_pow_smul_expandingSpectralRem_iterate_le f n invG)) hMg0
  have hN' := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
  exact (mul_le_mul_of_nonneg_right (hMg x) (abs_nonneg _)).trans_lt (hle.trans_lt hN')

end UniformJacobianConvergence

section ComplexStripExtension

private lemma isOpen_imStrip (δ : ℝ) : IsOpen {z : ℂ | |z.im| < δ} :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private lemma convex_im_le (δ : ℝ) : Convex ℝ {z : ℂ | |z.im| ≤ δ} := by
  rw [show {z : ℂ | |z.im| ≤ δ} = Complex.imCLM.toLinearMap ⁻¹' Icc (-δ) δ by ext; simp [abs_le]]
  exact (convex_Icc (-δ) δ).linear_preimage Complex.imCLM.toLinearMap

private lemma mem_thickening_ofReal_Icc {a b δ : ℝ} {z : ℂ} (ha : a ≤ z.re) (hb : z.re ≤ b)
    (him : |z.im| < δ) : z ∈ Metric.thickening δ (((↑) : ℝ → ℂ) '' Icc a b) := by
  rw [Metric.mem_thickening_iff]; refine ⟨(z.re : ℂ), ⟨z.re, ⟨ha, hb⟩, rfl⟩, ?_⟩
  rw [Complex.dist_eq, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp,
    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]; exact him

private lemma deriv_complex_ofReal_eq {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} {f : ℝ → ℝ}
    (hg : DifferentiableOn ℂ g U) (hf : Differentiable ℝ f)
    (heq : ∀ x : ℝ, g (x : ℂ) = (f x : ℂ)) (x : ℝ) (hx : (x : ℂ) ∈ U) :
    deriv g (x : ℂ) = ((deriv f x : ℝ) : ℂ) :=
  (((hg.hasDerivAt (hU.mem_nhds hx)).comp_ofReal).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (heq y).symm)).unique (hf x).hasDerivAt.ofReal_comp

private lemma exists_complex_strip_extension {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) :
    ∃ δ₀ > 0, ∃ F_ext : ℂ → ℂ, AnalyticOnNhd ℂ F_ext {z : ℂ | |z.im| < δ₀} ∧
      (∀ z : ℂ, F_ext (z + 1) = F_ext z + (expandingDeg f : ℂ)) ∧
      (∀ x : ℝ, F_ext (x : ℂ) = (circleMapLift f x : ℂ)) := by
  let F := circleMapLift f; let K := expandingDeg f
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hF_per (x : ℝ) : F (x + 1) = F x + (K : ℝ) := by
    dsimp [F, K]; rw [hF.map_add_one_eq_add_degree, ← hF.circleMapDegree_eq,
      ← hf.coe_expandingDeg]; norm_cast
  let p : ℝ → ℝ := fun x ↦ F x - (K : ℝ) * x
  obtain ⟨W, hW_open, hW_real, -, P_pi, hP_an, hP_real, -⟩ :=
    (((hf.contDiff_circleMapLift.sub (contDiff_const.mul contDiff_id) :
      ContDiff ℝ (⊤ : ℕ∞ω) p).analyticOnNhd).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticOnNhd univ) (mapsTo_univ _ _)).exists_complexification
      isOpen_univ
  let diagC : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  let W₀ : Set ℂ := diagC ⁻¹' W; let F₀ : ℂ → ℂ := fun z ↦ P_pi (diagC z) + (K : ℂ) * z
  have hF₀_an : AnalyticOnNhd ℂ F₀ W₀ := (hP_an.comp (diagC.analyticOnNhd W₀)
    (mapsTo_preimage _ _)).add (analyticOnNhd_const.mul analyticOnNhd_id)
  have hF₀_real (x : ℝ) : F₀ (x : ℂ) = (F x : ℂ) := by
    have hP := hP_real (fun _ : Fin 1 ↦ x) (mem_univ _); dsimp [F₀, p] at hP ⊢
    rw [show diagC (x : ℂ) = fun _ : Fin 1 ↦ (x : ℂ) from rfl, hP]; push_cast; ring
  obtain ⟨δ₀, hδ₀, hthick⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).image
    Complex.continuous_ofReal).exists_thickening_subset_open (hW_open.preimage diagC.continuous)
    (by rintro _ ⟨x, -, rfl⟩; change diagC (x : ℂ) ∈ W
        rw [show diagC (x : ℂ) = fun _ ↦ (x : ℂ) from rfl]; exact (hW_real _).mpr (mem_univ _))
  have hU₀ (z : ℂ) (h1 : -1 ≤ z.re) (h2 : z.re ≤ 2) (him : |z.im| < δ₀) : z ∈ W₀ :=
    hthick (mem_thickening_ofReal_Icc h1 h2 him)
  let R₀ : Set ℂ := Ioo (-1 : ℝ) 1 ×ℂ Ioo (-δ₀) δ₀
  have hR₀_conv : Convex ℝ R₀ := by
    rw [show R₀ = (Complex.reCLM.toLinearMap ⁻¹' Ioo (-1) 1) ∩ (Complex.imCLM.toLinearMap ⁻¹'
      Ioo (-δ₀) δ₀) by ext; dsimp only [R₀]; simp [Complex.mem_reProdIm]]
    exact ((convex_Ioo (-1) 1).linear_preimage _).inter ((convex_Ioo (-δ₀) δ₀).linear_preimage _)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F₀ (z + 1) = F₀ z + (K : ℂ) := by
    rw [Filter.frequently_iff]; intro U hU; obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let t := min ε 1 / 2; have ht : 0 < t := by positivity
    refine ⟨(t : ℂ), hεU ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]; dsimp only [t]; linarith [min_le_left ε 1],
      Complex.ofReal_ne_zero.mpr ht.ne'⟩, ?_⟩
    rw [show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; ring, hF₀_real, hF₀_real, hF_per]
    push_cast; ring
  have hglue := (hF₀_an.comp (analyticOnNhd_id.add analyticOnNhd_const) fun z hz ↦ by
    obtain ⟨⟨hz1, hz2⟩, hzim⟩ := Complex.mem_reProdIm.mp hz
    exact hU₀ (z + 1) (by simp; linarith) (by simp; linarith)
      (by simpa [abs_lt] using hzim)).eqOn_of_preconnected_of_frequently_eq
    ((hF₀_an.mono fun z hz ↦ by
      obtain ⟨⟨hz1, hz2⟩, hzim⟩ := Complex.mem_reProdIm.mp hz
      exact hU₀ z hz1.le (by linarith) (abs_lt.mpr hzim)).add analyticOnNhd_const)
    hR₀_conv.isPreconnected (Complex.mem_reProdIm.mpr
      ⟨⟨by norm_num, by norm_num⟩, by simpa using hδ₀⟩) hfreq
  let F_ext : ℂ → ℂ := fun z ↦ F₀ (z - (⌊z.re⌋ : ℂ)) + (K : ℂ) * (⌊z.re⌋ : ℂ)
  refine ⟨δ₀, hδ₀, F_ext, fun z₀ hz₀ ↦ ?_, fun z ↦ ?_, fun x ↦ ?_⟩
  · let m₀ : ℤ := ⌊z₀.re⌋; let G : ℂ → ℂ := fun z ↦ F₀ (z - (m₀ : ℂ)) + (K : ℂ) * (m₀ : ℂ)
    let V : Set ℂ := Ioo ((m₀ : ℝ) - 1 / 2) ((m₀ : ℝ) + 1) ×ℂ Ioo (-δ₀) δ₀
    have hz₀V : z₀ ∈ V := Complex.mem_reProdIm.mpr ⟨⟨by
      dsimp only [m₀]; linarith [Int.floor_le z₀.re], Int.lt_floor_add_one z₀.re⟩, abs_lt.mp hz₀⟩
    have hV_eq : EqOn F_ext G V := fun z hz ↦ by
      obtain ⟨⟨hz1, hz2⟩, hzim⟩ := Complex.mem_reProdIm.mp hz
      rcases le_or_gt (m₀ : ℝ) z.re with hge | hlt
      · dsimp only [F_ext, G]; rw [Int.floor_eq_iff.mpr ⟨hge, hz2⟩]
      · have hfl : ⌊z.re⌋ = m₀ - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hgl := hglue (x := z - (m₀ : ℂ)) (Complex.mem_reProdIm.mpr
          ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hzim⟩)
        dsimp only [Function.comp_apply, Pi.add_apply, F_ext, G] at hgl ⊢
        rw [hfl, show z - ((m₀ - 1 : ℤ) : ℂ) = (z - (m₀ : ℂ)) + 1 by push_cast; ring, hgl]
        push_cast; ring
    exact ((hF₀_an.comp (analyticOnNhd_id.sub analyticOnNhd_const) fun z hz ↦ by
      obtain ⟨⟨hz1, hz2⟩, hzim⟩ := Complex.mem_reProdIm.mp hz
      exact hU₀ (z - (m₀ : ℂ)) (by simp; linarith) (by simp; linarith)
        (by simpa [abs_lt] using hzim)).add analyticOnNhd_const z₀ hz₀V).congr
      (hV_eq.symm.eventuallyEq_of_mem ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz₀V))
  · dsimp only [F_ext]; rw [show ⌊(z + 1).re⌋ = ⌊z.re⌋ + 1 by
      simp [Complex.add_re, Int.floor_add_one], show z + 1 - ((⌊z.re⌋ + 1 : ℤ) : ℂ) =
      z - (⌊z.re⌋ : ℂ) by push_cast; ring]; push_cast; ring
  · dsimp only [F_ext]; rw [Complex.ofReal_re, show (x : ℂ) - (⌊x⌋ : ℂ) =
      ((Int.fract x : ℝ) : ℂ) by rw [Int.fract]; push_cast; ring, hF₀_real (Int.fract x)]
    have h1 := hF.map_add_int_eq_add_mul_degree (Int.fract x) ⌊x⌋
    rw [Int.fract_add_floor, ← hF.circleMapDegree_eq, ← hf.coe_expandingDeg] at h1
    push_cast at h1; exact_mod_cast (by dsimp only [F, K]; linarith [h1] :
      F (Int.fract x) + (K : ℝ) * (⌊x⌋ : ℝ) = F x)

private structure ComplexStripData (f : UnitAddCircle → UnitAddCircle) where
  (δ₀ δ₂ : ℝ) (hδ₀ : 0 < δ₀) (hδ₂ : 0 < δ₂) (hδ₂_lt : δ₂ < δ₀)
  (F_ext : ℂ → ℂ) (an : AnalyticOnNhd ℂ F_ext {z : ℂ | |z.im| < δ₀})
  (per : ∀ z : ℂ, F_ext (z + 1) = F_ext z + (expandingDeg f : ℂ))
  (real_eq : ∀ x : ℝ, F_ext (x : ℂ) = (circleMapLift f x : ℂ))
  (lam₁ : ℝ) (one_lt_lam₁ : 1 < lam₁) (M₁ : ℝ) (lam₁_le_M₁ : lam₁ ≤ M₁)
  (M₂ : ℝ) (M₂_nn : 0 ≤ M₂)
  (re_deriv_ge : ∀ z : ℂ, |z.im| ≤ δ₂ → lam₁ ≤ (deriv F_ext z).re)
  (norm_deriv_le : ∀ z : ℂ, |z.im| ≤ δ₂ → ‖deriv F_ext z‖ ≤ M₁)
  (norm_deriv₂_le : ∀ z : ℂ, |z.im| ≤ δ₂ → ‖deriv (deriv F_ext) z‖ ≤ M₂)

private lemma exists_complexStripData {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) : Nonempty (ComplexStripData f) := by
  obtain ⟨δ₀, hδ₀, F_ext, hF_an, hF_per, hF_real⟩ := exists_complex_strip_extension hf
  let S₀ : Set ℂ := {z : ℂ | |z.im| < δ₀}; have hd1_an := hF_an.deriv; have hd2_an := hd1_an.deriv
  have hd1_real (x : ℝ) : deriv F_ext (x : ℂ) = ((deriv (circleMapLift f) x : ℝ) : ℂ) :=
    deriv_complex_ofReal_eq (isOpen_imStrip δ₀) hF_an.differentiableOn
      (hf.contDiff_circleMapLift.differentiable hf.ne_zero) hF_real x (by simpa [S₀] using hδ₀)
  let lam₁ := (1 + circleMinExpansion f) / 2; have hlam := one_lt_circleMinExpansion hf
  have h1lam : 1 < lam₁ := by dsimp only [lam₁]; linarith
  have hU_re_open : IsOpen (S₀ ∩ {z : ℂ | lam₁ < (deriv F_ext z).re}) :=
    isOpen_iff_mem_nhds.mpr fun z hz ↦ Filter.inter_mem ((isOpen_imStrip δ₀).mem_nhds hz.1)
      ((Complex.continuous_re.continuousAt.comp (hd1_an.continuousOn.continuousAt
        ((isOpen_imStrip δ₀).mem_nhds hz.1))).eventually (isOpen_Ioi.mem_nhds hz.2))
  obtain ⟨δ₁, hδ₁, hthick⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    Complex.continuous_ofReal).exists_thickening_subset_open hU_re_open (by
      rintro _ ⟨x, -, rfl⟩; refine ⟨by simpa [S₀] using hδ₀, ?_⟩
      change lam₁ < (deriv F_ext (x : ℂ)).re; rw [hd1_real x, Complex.ofReal_re]
      exact (by dsimp only [lam₁]; linarith : lam₁ < circleMinExpansion f).trans_le
        (circleMinExpansion_le_deriv hf (isCircleMapLift_circleMapLift hf.continuous) x))
  let δ₂ := min (δ₁ / 2) (δ₀ / 2); have hδ₂ : 0 < δ₂ := by positivity
  have hδ₂_lt : δ₂ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hδ₂_lt₁ : δ₂ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  let Kbox : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-δ₂) δ₂
  have hKbox_sub : Kbox ⊆ S₀ :=
    fun z hz ↦ (abs_le.mpr (Complex.mem_reProdIm.mp hz).2).trans_lt hδ₂_lt
  have h0_mem : (0 : ℂ) ∈ Kbox :=
    Complex.mem_reProdIm.mpr ⟨⟨le_rfl, zero_le_one⟩, abs_le.mp (by simpa using hδ₂.le)⟩
  obtain ⟨z₁, -, hz₁⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn ⟨0, h0_mem⟩
    (hd1_an.continuousOn.norm.mono hKbox_sub)
  obtain ⟨z₂, -, hz₂⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn ⟨0, h0_mem⟩
    (hd2_an.continuousOn.norm.mono hKbox_sub)
  have hd1 : Periodic (deriv F_ext) 1 := fun v ↦ by
    rw [← deriv_comp_add_const F_ext 1 v, funext hF_per, deriv_add_const]
  have hd_shift (n : ℤ) (u : ℂ) : deriv F_ext (u + (n : ℂ)) = deriv F_ext u := by
    simpa using hd1.int_mul n u
  have hmem (z : ℂ) (hz : |z.im| ≤ δ₂) : z - (⌊z.re⌋ : ℂ) ∈ Kbox :=
    Complex.mem_reProdIm.mpr ⟨⟨by
      simp only [Complex.sub_re, Complex.intCast_re]; linarith [Int.floor_le z.re], by
      simp only [Complex.sub_re, Complex.intCast_re]; linarith [Int.lt_floor_add_one z.re]⟩,
      abs_le.mp (by simpa using hz)⟩
  exact ⟨⟨δ₀, δ₂, hδ₀, hδ₂, hδ₂_lt, F_ext, hF_an, hF_per, hF_real, lam₁, h1lam,
    max lam₁ ‖deriv F_ext z₁‖, le_max_left _ _, ‖deriv (deriv F_ext) z₂‖, norm_nonneg _,
    fun z hz ↦ by
      rw [← sub_add_cancel z (⌊z.re⌋ : ℂ), hd_shift]
      have hw := Complex.mem_reProdIm.mp (hmem z hz); exact (hthick (mem_thickening_ofReal_Icc
        hw.1.1 hw.1.2 ((abs_le.mpr hw.2).trans_lt hδ₂_lt₁))).2.le,
    fun z hz ↦ le_trans (by rw [← sub_add_cancel z (⌊z.re⌋ : ℂ), hd_shift]; exact hz₁ (hmem z hz))
      (le_max_right _ _),
    fun z hz ↦ by
      rw [← sub_add_cancel z (⌊z.re⌋ : ℂ), ← deriv_comp_add_const (deriv F_ext) (⌊z.re⌋ : ℂ),
        funext (hd_shift ⌊z.re⌋)]; exact hz₂ (hmem z hz)⟩⟩

private lemma complexStripData_sub_norm_le {f : UnitAddCircle → UnitAddCircle}
    (d : ComplexStripData f) {z₁ z₂ : ℂ} (hz₁ : |z₁.im| ≤ d.δ₂) (hz₂ : |z₂.im| ≤ d.δ₂) :
    ‖z₁ - z₂‖ ≤ d.lam₁⁻¹ * ‖d.F_ext z₁ - d.F_ext z₂‖ := by
  let Δ := z₁ - z₂; let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * Δ
  have hseg (t : ℝ) (ht : t ∈ Icc 0 1) : |(γ t).im| ≤ d.δ₂ := by
    have hm := (convex_im_le d.δ₂) hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rwa [show (1 - t) • z₂ + t • z₁ = γ t by
      dsimp only [γ, Δ]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring] at hm
  have hcont : ContinuousOn (fun t : ℝ ↦ deriv d.F_ext (γ t)) (Icc 0 1) :=
    d.an.deriv.continuousOn.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun t ht ↦ (hseg t ht).trans_lt d.hδ₂_lt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t : ℝ ↦ deriv d.F_ext (γ t) * Δ) (fun t ht ↦ by
      have hF_hd := d.an.differentiableOn.hasDerivAt ((isOpen_imStrip d.δ₀).mem_nhds
        ((hseg t (by simpa [uIcc_of_le zero_le_one] using ht)).trans_lt d.hδ₂_lt))
      exact (hF_hd.scomp t (by simpa [γ] using (((hasDerivAt_id t).ofReal_comp.mul_const
        Δ).const_add z₂))).congr_deriv (by rw [smul_eq_mul, mul_comm]))
    ((hcont.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  rw [Function.comp_apply, Function.comp_apply, show γ 1 = z₁ by dsimp only [γ, Δ]; simp,
    show γ 0 = z₂ by dsimp only [γ]; simp, intervalIntegral.integral_mul_const] at hftc
  let A : ℂ := ∫ t in (0 : ℝ)..1, deriv d.F_ext (γ t)
  have hAre : d.lam₁ ≤ A.re := by
    dsimp only [A]; rw [← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable_of_Icc zero_le_one)]
    simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (continuous_const.intervalIntegrable 0 1) ((Complex.continuous_re.comp_continuousOn
        hcont).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ d.re_deriv_ge (γ t) (hseg t ht)
  rw [inv_mul_eq_div, le_div_iff₀' (zero_lt_one.trans d.one_lt_lam₁), ← hftc, norm_mul]
  exact mul_le_mul_of_nonneg_right (hAre.trans (Complex.re_le_norm A)) (norm_nonneg _)

private noncomputable def stripWidth {f : UnitAddCircle → UnitAddCircle}
    (d : ComplexStripData f) : ℝ :=
  min ((1 - Real.sqrt (1 - d.lam₁ ^ 2 / d.M₁ ^ 2)) * d.δ₂ / (2 * (d.lam₁ / d.M₁ ^ 2))) (d.δ₂ / 2)

private lemma stripWidth_pos {f : UnitAddCircle → UnitAddCircle} (d : ComplexStripData f) :
    0 < stripWidth d := by
  have hM1 : 0 < d.M₁ := (zero_lt_one.trans d.one_lt_lam₁).trans_le d.lam₁_le_M₁
  have hlam : 0 < d.lam₁ := zero_lt_one.trans d.one_lt_lam₁
  have hκ : Real.sqrt (1 - d.lam₁ ^ 2 / d.M₁ ^ 2) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; positivity)
  exact lt_min (div_pos (mul_pos (sub_pos.mpr hκ) d.hδ₂) (by positivity)) (half_pos d.hδ₂)

private lemma complexBranchStep_exists {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (j : ℕ) (w : ℂ)
    (hw : |w.im| ≤ stripWidth d) :
    ∃ ζ : ℂ, |ζ.im| ≤ d.δ₂ ∧ d.F_ext ζ = w + (j : ℂ) := by
  let z₀ : ℂ := (expandingBranch (circleMapLift f) 1 j w.re : ℂ)
  let s : Set ℂ := Metric.closedBall z₀ d.δ₂; let α := d.lam₁ / d.M₁ ^ 2
  let κ := Real.sqrt (1 - d.lam₁ ^ 2 / d.M₁ ^ 2); have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hM1 : 0 < d.M₁ := (zero_lt_one.trans d.one_lt_lam₁).trans_le d.lam₁_le_M₁
  have hlam : 0 < d.lam₁ := zero_lt_one.trans d.one_lt_lam₁; have hα : 0 < α := by positivity
  have hκ_lt : κ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; positivity)
  let T : ℂ → ℂ := fun z ↦ z - (α : ℂ) * (d.F_ext z - (w + (j : ℂ)))
  have hs_im (z : ℂ) (hz : z ∈ s) : |z.im| ≤ d.δ₂ :=
    (by simpa [z₀] using Complex.abs_im_le_norm (z - z₀) : |z.im| ≤ ‖z - z₀‖).trans
      (by simpa [s, Metric.mem_closedBall, Complex.dist_eq] using hz)
  have hT_deriv (z : ℂ) (hz : z ∈ s) :
      HasDerivAt T (1 - (α : ℂ) * deriv d.F_ext z) z ∧ ‖1 - (α : ℂ) * deriv d.F_ext z‖ ≤ κ := by
    refine ⟨(hasDerivAt_id z).fun_sub (((d.an.differentiableOn.hasDerivAt ((isOpen_imStrip
      d.δ₀).mem_nhds ((hs_im z hz).trans_lt d.hδ₂_lt))).sub_const _).const_mul (α : ℂ)),
      Real.le_sqrt_of_sq_le ?_⟩
    rw [Complex.sq_norm, Complex.normSq_apply]; set u := deriv d.F_ext z
    have hre := d.re_deriv_ge z (hs_im z hz)
    have hu : u.re * u.re + u.im * u.im ≤ d.M₁ ^ 2 := by
      have hsq := Complex.normSq_eq_norm_sq u; rw [Complex.normSq_apply] at hsq
      exact hsq ▸ pow_le_pow_left₀ (norm_nonneg _) (d.norm_deriv_le z (hs_im z hz)) 2
    rw [show (1 - (α : ℂ) * u).re * (1 - (α : ℂ) * u).re + (1 - (α : ℂ) * u).im *
        (1 - (α : ℂ) * u).im = 1 - 2 * α * u.re + α ^ 2 * (u.re * u.re + u.im * u.im) by
      simp [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im]; ring]
    have hα_id : -2 * α * d.lam₁ + α ^ 2 * d.M₁ ^ 2 = -(d.lam₁ ^ 2 / d.M₁ ^ 2) := by
      dsimp only [α]; field_simp [hM1.ne']; ring
    nlinarith [sq_nonneg α, hα_id]
  have hT_lip (z₁ : ℂ) (hz₁ : z₁ ∈ s) (z₂ : ℂ) (hz₂ : z₂ ∈ s) : ‖T z₁ - T z₂‖ ≤ κ * ‖z₁ - z₂‖ :=
    (convex_closedBall z₀ d.δ₂).norm_image_sub_le_of_norm_deriv_le (fun z hz ↦
      (hT_deriv z hz).1.differentiableAt) (fun z hz ↦ by
      rw [(hT_deriv z hz).1.deriv]; exact (hT_deriv z hz).2) hz₂ hz₁
  have hz₀_mem : z₀ ∈ s := Metric.mem_closedBall_self d.hδ₂.le
  have hT_z₀ : ‖T z₀ - z₀‖ = α * |w.im| := by
    have h1 : d.F_ext z₀ = (w.re + (j : ℝ) : ℂ) := by
      simpa [z₀, d.real_eq] using congrArg ((↑) : ℝ → ℂ)
        (iterate_expandingBranch hf.one_lt_deriv_circleMapLift 1 j w.re)
    rw [show T z₀ - z₀ = (α : ℂ) * (Complex.I * (w.im : ℂ)) by
      dsimp only [T]; rw [h1]; apply Complex.ext <;> simp]
    simp [Real.norm_eq_abs, abs_of_pos hα]
  have hmaps : MapsTo T s s := fun z hz ↦ by
    have h1 := hT_lip z hz z₀ hz₀_mem; rw [Metric.mem_closedBall, Complex.dist_eq] at hz ⊢
    have htri : ‖T z - z₀‖ ≤ κ * ‖z - z₀‖ + α * |w.im| :=
      (norm_sub_le_norm_sub_add_norm_sub (T z) (T z₀) z₀).trans (add_le_add h1 hT_z₀.le)
    have him_bd : α * |w.im| ≤ (1 - κ) * d.δ₂ / 2 := (mul_le_mul_of_nonneg_left
      (hw.trans (min_le_left _ _)) hα.le).trans_eq (by
        rw [← mul_div_assoc, mul_comm α, mul_div_mul_right _ _ hα.ne'])
    nlinarith [mul_le_mul_of_nonneg_left hz hκ0, d.hδ₂, hκ_lt]
  have hcont : ContractingWith (⟨κ, hκ0⟩ : ℝ≥0) (MapsTo.restrict T s s hmaps) :=
    ⟨hκ_lt, LipschitzWith.of_dist_le_mul fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ by
      rw [Subtype.dist_eq]; change dist (T z₁) (T z₂) ≤ κ * dist z₁ z₂
      simpa only [Complex.dist_eq] using hT_lip z₁ hz₁ z₂ hz₂⟩
  obtain ⟨ζ, hζs, hζ_fp, -⟩ :=
    hcont.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hz₀_mem (by simp)
  refine ⟨ζ, hs_im ζ hζs, sub_eq_zero.mp ((mul_eq_zero.mp (by
    have h := hζ_fp.eq; dsimp only [T] at h; linear_combination -h)).resolve_left
    (Complex.ofReal_ne_zero.mpr hα.ne'))⟩

private noncomputable def branchStep {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (j : ℕ) (w : ℂ) : ℂ :=
  @dite _ (|w.im| ≤ stripWidth d) (Classical.propDecidable _)
    (fun hw ↦ Classical.choose (complexBranchStep_exists hf d j w hw)) (fun _ ↦ 0)

private lemma branchStep_spec {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (j : ℕ) {w : ℂ}
    (hw : |w.im| ≤ stripWidth d) :
    |(branchStep hf d j w).im| ≤ d.δ₂ ∧ d.F_ext (branchStep hf d j w) = w + (j : ℂ) := by
  rw [branchStep, dite_eq_left_of_eq_true (eq_true hw)]
  exact Classical.choose_spec (complexBranchStep_exists hf d j w hw)

private lemma branchStep_lipschitz {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (j : ℕ) {w₁ w₂ : ℂ}
    (hw₁ : |w₁.im| ≤ stripWidth d) (hw₂ : |w₂.im| ≤ stripWidth d) :
    ‖branchStep hf d j w₁ - branchStep hf d j w₂‖ ≤ d.lam₁⁻¹ * ‖w₁ - w₂‖ := by
  obtain ⟨h1_im, h1_eq⟩ := branchStep_spec hf d j hw₁
  obtain ⟨h2_im, h2_eq⟩ := branchStep_spec hf d j hw₂
  simpa only [h1_eq, h2_eq, add_sub_add_right_eq_sub] using
    complexStripData_sub_norm_le d h1_im h2_im

private lemma hasDerivAt_branchStep {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (j : ℕ) {w : ℂ}
    (hw : |w.im| < stripWidth d) :
    HasDerivAt (branchStep hf d j) (deriv d.F_ext (branchStep hf d j w))⁻¹ w := by
  have hcont : ContinuousAt (branchStep hf d j) w := Metric.continuousAt_iff.mpr fun ε hε ↦ by
    have hlam : 0 < d.lam₁ := zero_lt_one.trans d.one_lt_lam₁
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp (isOpen_imStrip (stripWidth d)) w hw
    refine ⟨min δ (d.lam₁ * ε / 2), lt_min hδ (by positivity), fun {u} hu ↦ ?_⟩
    have hlip := branchStep_lipschitz hf d j (hδU (hu.trans_le (min_le_left _ _))).le hw.le
    rw [Complex.dist_eq] at hu ⊢; exact hlip.trans_lt ((mul_le_mul_of_nonneg_left
      (hu.trans_le (min_le_right _ _)).le (by positivity)).trans_lt
      ((le_of_eq (by field_simp [hlam.ne'])).trans_lt (half_lt_self hε)))
  obtain ⟨hζ_im, _⟩ := branchStep_spec hf d j hw.le
  have hne : deriv d.F_ext (branchStep hf d j w) ≠ 0 := fun h0 ↦ by
    have hre := d.re_deriv_ge _ hζ_im; rw [h0, Complex.zero_re] at hre; linarith [d.one_lt_lam₁]
  refine HasDerivAt.of_local_left_inverse hcont ((d.an.differentiableOn.hasDerivAt
    ((isOpen_imStrip d.δ₀).mem_nhds (hζ_im.trans_lt d.hδ₂_lt))).sub_const (j : ℂ)) hne
    (by filter_upwards [(isOpen_imStrip (stripWidth d)).mem_nhds hw] with u hu
        rw [(branchStep_spec hf d j hu.le).2]; ring)

private lemma branchStep_real {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (j : ℕ) (x : ℝ) :
    branchStep hf d j (x : ℂ) = (expandingBranch (circleMapLift f) 1 j x : ℂ) := by
  obtain ⟨hζ_im, hζ_eq⟩ := branchStep_spec hf d j (w := (x : ℂ)) (by simp [(stripWidth_pos d).le])
  have hy_eq : d.F_ext (expandingBranch (circleMapLift f) 1 j x : ℂ) = (x : ℂ) + (j : ℂ) := by
    have h1 := iterate_expandingBranch hf.one_lt_deriv_circleMapLift 1 j x
    rw [Function.iterate_one] at h1; rw [d.real_eq, h1]; push_cast; rfl
  have h0 := complexStripData_sub_norm_le d hζ_im
    (z₂ := (expandingBranch (circleMapLift f) 1 j x : ℂ)) (by simpa using d.hδ₂.le)
  rwa [hζ_eq, hy_eq, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0

private noncomputable def complexBranch {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) : ℕ → ℕ → ℂ → ℂ
  | 0, j, w => w + (j : ℂ)
  | n + 1, j, w =>
      complexBranch hf d n (j / expandingDeg f) (branchStep hf d (j % expandingDeg f) w)

private lemma abs_im_branchStep_lt {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (j : ℕ) {w : ℂ}
    (hw : |w.im| < stripWidth d) : |(branchStep hf d j w).im| < stripWidth d := by
  have h1 : |(branchStep hf d j w).im| ≤
      ‖branchStep hf d j w - branchStep hf d j (w.re : ℂ)‖ := by
    rw [branchStep_real hf d j w.re]; simpa using Complex.abs_im_le_norm
      (branchStep hf d j w - (expandingBranch (circleMapLift f) 1 j w.re : ℂ))
  refine h1.trans_lt ((branchStep_lipschitz hf d j hw.le
    (by simp [(stripWidth_pos d).le])).trans_lt ?_)
  rw [show w - (w.re : ℂ) = (w.im : ℂ) * Complex.I by apply Complex.ext <;> simp, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ d.one_lt_lam₁.le)).trans_lt hw

private lemma differentiableOn_complexBranch {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (n j : ℕ) :
    DifferentiableOn ℂ (complexBranch hf d n j) {w : ℂ | |w.im| < stripWidth d} := by
  induction n generalizing j with
  | zero => intro w _; exact ((differentiableAt_id).add_const (j : ℂ)).differentiableWithinAt
  | succ n ih =>
    intro w hw; have hw1 := abs_im_branchStep_lt hf d (j % expandingDeg f) hw
    exact (((ih (j / expandingDeg f) _ hw1).differentiableAt ((isOpen_imStrip
      (stripWidth d)).mem_nhds hw1)).comp w (hasDerivAt_branchStep hf d
      (j % expandingDeg f) hw).differentiableAt).differentiableWithinAt

private lemma complexBranch_real {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) :
    ∀ (n j : ℕ), j < expandingDeg f ^ n → ∀ x : ℝ,
      complexBranch hf d n j (x : ℂ) = (expandingBranch (circleMapLift f) n j x : ℂ)
  | 0, j, hj, x => by
    rw [pow_zero, Nat.lt_one_iff] at hj; subst hj
    dsimp only [complexBranch]; rw [expandingBranch_zero_zero f]; simp
  | n + 1, j, hj, x => by
    let K := expandingDeg f; have hK : 0 < K := lt_of_lt_of_le (by decide) hf.two_le_expandingDeg
    have hdiv : j / K < K ^ n := Nat.div_lt_of_lt_mul (hj.trans_eq (pow_succ' K n))
    dsimp only [complexBranch]
    rw [branchStep_real hf d (j % K) x, complexBranch_real hf d n (j / K) hdiv _]
    have hcomp := expandingBranch_comp_one (hf.mono_regularity (r₁ := 2) (by decide) le_top) n
      ⟨j % K, Nat.mod_lt j hK⟩ ⟨j / K, hdiv⟩ x
    dsimp only at hcomp; rw [Nat.mod_add_div j K] at hcomp; exact congrArg ((↑) : ℝ → ℂ) hcomp

private lemma norm_inv_deriv_F_ext_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (j : ℕ) {w : ℂ}
    (hw : |w.im| < stripWidth d) (t : ℝ) :
    ‖deriv d.F_ext (branchStep hf d j w)‖⁻¹ ≤
      Real.exp ((d.M₂ / d.lam₁) * d.lam₁⁻¹ * ‖w - (t : ℂ)‖) *
        deriv (expandingBranch (circleMapLift f) 1 j) t := by
  have hlam : 0 < d.lam₁ := zero_lt_one.trans d.one_lt_lam₁
  have hf2 := hf.mono_regularity (r₁ := 2) (by decide) le_top
  set u := branchStep hf d j w; set t' := expandingBranch (circleMapLift f) 1 j t
  have hu_δ₂ : |u.im| ≤ d.δ₂ :=
    (abs_im_branchStep_lt hf d j hw).le.trans ((min_le_right _ _).trans (half_le_self d.hδ₂.le))
  have hut' : ‖u - (t' : ℂ)‖ ≤ d.lam₁⁻¹ * ‖w - (t : ℂ)‖ := by
    simpa only [u, t', branchStep_real hf d j t] using
      branchStep_lipschitz hf d j (w₂ := (t : ℂ)) hw.le (by simp [(stripWidth_pos d).le])
  have hdiff_F : ‖deriv d.F_ext (t' : ℂ) - deriv d.F_ext u‖ ≤ d.M₂ * ‖u - (t' : ℂ)‖ := by
    rw [norm_sub_rev u (t' : ℂ)]; exact (convex_im_le d.δ₂).norm_image_sub_le_of_norm_deriv_le
      (fun z (hz : |z.im| ≤ d.δ₂) ↦ (d.an.deriv.differentiableOn.hasDerivAt
        ((isOpen_imStrip d.δ₀).mem_nhds (hz.trans_lt d.hδ₂_lt))).differentiableAt)
      (fun z (hz : |z.im| ≤ d.δ₂) ↦ d.norm_deriv₂_le z hz) hu_δ₂ (by simpa using d.hδ₂.le)
  have hnorm_u : d.lam₁ ≤ ‖deriv d.F_ext u‖ :=
    (d.re_deriv_ge u hu_δ₂).trans (Complex.re_le_norm _)
  have hnorm_t' : ‖deriv d.F_ext (t' : ℂ)‖ =
      (deriv (expandingBranch (circleMapLift f) 1 j) t)⁻¹ := by
    rw [deriv_complex_ofReal_eq (isOpen_imStrip d.δ₀) d.an.differentiableOn
        (hf.contDiff_circleMapLift.differentiable hf.ne_zero) d.real_eq t' (by simpa using d.hδ₀),
      Complex.norm_real, Real.norm_eq_abs, deriv_expandingBranch_eq_inv_circleDeriv hf2 1 j t,
      Function.iterate_one, circleDeriv_coe, inv_inv,
      abs_of_pos (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift t'))]
  have hba : ‖deriv d.F_ext (t' : ℂ)‖ ≤
      Real.exp ((d.M₂ / d.lam₁) * d.lam₁⁻¹ * ‖w - (t : ℂ)‖) * ‖deriv d.F_ext u‖ := by
    have hmul : d.M₂ * (d.lam₁⁻¹ * ‖w - (t : ℂ)‖) ≤ (d.M₂ / d.lam₁) * d.lam₁⁻¹ * ‖w - (t : ℂ)‖ *
        ‖deriv d.F_ext u‖ := (le_of_eq (by field_simp [hlam.ne'])).trans
      (mul_le_mul_of_nonneg_left hnorm_u (mul_nonneg (mul_nonneg (div_nonneg d.M₂_nn hlam.le)
        (by positivity)) (norm_nonneg _)))
    nlinarith [norm_le_norm_add_norm_sub' (deriv d.F_ext (t' : ℂ)) (deriv d.F_ext u),
      hdiff_F, mul_le_mul_of_nonneg_left hut' d.M₂_nn, hlam.trans_le hnorm_u,
      Real.add_one_le_exp ((d.M₂ / d.lam₁) * d.lam₁⁻¹ * ‖w - (t : ℂ)‖)]
  have hdiv := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hlam.trans_le hnorm_u)).mpr hba)
    (deriv_expandingBranch_pos hf2 1 j t).le
  rwa [hnorm_t', div_mul_eq_mul_div, inv_mul_cancel₀ (deriv_expandingBranch_pos hf2 1 j t).ne',
    one_div] at hdiv

private lemma norm_deriv_complexBranch_le_aux {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (n : ℕ) :
    ∀ (j : ℕ), j < expandingDeg f ^ n → ∀ (w : ℂ), |w.im| < stripWidth d → ∀ (t : ℝ),
      ‖deriv (complexBranch hf d n j) w‖ ≤
        Real.exp ((d.M₂ / d.lam₁) * ((d.lam₁ - 1)⁻¹ * (1 - d.lam₁⁻¹ ^ n)) * ‖w - (t : ℂ)‖) *
          deriv (expandingBranch (circleMapLift f) n j) t := by
  have hM₂ := d.M₂_nn; induction n with
  | zero =>
    intro j hj w _ t; rw [pow_zero, Nat.lt_one_iff] at hj; subst hj
    simp [complexBranch, expandingBranch_zero_zero f]
  | succ n ih =>
    intro j hj w hw t; let K := expandingDeg f
    have hK : 0 < K := lt_of_lt_of_le (by decide) hf.two_le_expandingDeg
    have hdiv : j / K < K ^ n := Nat.div_lt_of_lt_mul (hj.trans_eq (pow_succ' K n))
    have hlam : 0 < d.lam₁ := zero_lt_one.trans d.one_lt_lam₁
    have hlam1 : 0 < d.lam₁ - 1 := sub_pos.mpr d.one_lt_lam₁
    set u := branchStep hf d (j % K) w; have hu_im := abs_im_branchStep_lt hf d (j % K) hw
    have houter := (differentiableOn_complexBranch hf d n (j / K)).hasDerivAt
      ((isOpen_imStrip (stripWidth d)).mem_nhds hu_im)
    rw [show complexBranch hf d (n + 1) j =
        complexBranch hf d n (j / K) ∘ branchStep hf d (j % K) from rfl,
      (houter.comp w (hasDerivAt_branchStep hf d (j % K) hw)).deriv, norm_mul, norm_inv]
    set t' := expandingBranch (circleMapLift f) 1 (j % K) t
    have hut' : ‖u - (t' : ℂ)‖ ≤ d.lam₁⁻¹ * ‖w - (t : ℂ)‖ := by
      simpa only [u, t', branchStep_real hf d (j % K) t] using
        branchStep_lipschitz hf d (j % K) (w₂ := (t : ℂ)) hw.le (by simp [(stripWidth_pos d).le])
    have hf2 := hf.mono_regularity (r₁ := 2) (by decide) le_top
    have hG_nn : 0 ≤ (d.lam₁ - 1)⁻¹ * (1 - d.lam₁⁻¹ ^ n) := mul_nonneg (inv_nonneg.mpr hlam1.le)
      (sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ d.one_lt_lam₁.le)))
    have hIH' := (ih (j / K) hdiv u hu_im t').trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hut' (by positivity)))
      (deriv_expandingBranch_pos hf2 _ _ _).le)
    have hderiv_comp := deriv_expandingBranch_comp_one hf2 n ⟨j % K, Nat.mod_lt j hK⟩
      ⟨j / K, hdiv⟩ t
    dsimp only at hderiv_comp; rw [Nat.mod_add_div j K] at hderiv_comp
    have hexp_sum : (d.M₂ / d.lam₁) * ((d.lam₁ - 1)⁻¹ * (1 - d.lam₁⁻¹ ^ n)) *
          (d.lam₁⁻¹ * ‖w - (t : ℂ)‖) + (d.M₂ / d.lam₁) * d.lam₁⁻¹ * ‖w - (t : ℂ)‖ =
        (d.M₂ / d.lam₁) * ((d.lam₁ - 1)⁻¹ * (1 - d.lam₁⁻¹ ^ (n + 1))) * ‖w - (t : ℂ)‖ := by
      rw [pow_succ]; set q := d.lam₁⁻¹ ^ n; field_simp [hlam.ne', hlam1.ne']; ring
    exact (mul_le_mul hIH' (norm_inv_deriv_F_ext_le hf d (j % K) hw t)
      (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg (Real.exp_pos _).le
        (deriv_expandingBranch_pos hf2 _ _ _).le)).trans_eq
      (by rw [mul_mul_mul_comm, ← Real.exp_add, hexp_sum, hderiv_comp])

private lemma norm_sum_deriv_complexBranch_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) (d : ComplexStripData f) (n : ℕ) {w : ℂ}
    (hw : |w.im| < stripWidth d) :
    ‖∑ j : Fin (expandingDeg f ^ n), deriv (complexBranch hf d n j.val) w‖ ≤
      Real.exp ((d.M₂ / d.lam₁) * (d.lam₁ - 1)⁻¹ * stripWidth d +
        expandingDistortionConst f) := by
  have hM₂ := d.M₂_nn; have hlam : 0 < d.lam₁ := zero_lt_one.trans d.one_lt_lam₁
  have hlam1 : 0 < d.lam₁ - 1 := sub_pos.mpr d.one_lt_lam₁
  have hgeom : (d.lam₁ - 1)⁻¹ * (1 - d.lam₁⁻¹ ^ n) ≤ (d.lam₁ - 1)⁻¹ := mul_le_of_le_one_right
    (inv_nonneg.mpr hlam1.le) (sub_le_self 1 (pow_nonneg (inv_nonneg.mpr hlam.le) n))
  have hnorm_w : ‖w - (w.re : ℂ)‖ ≤ stripWidth d := by
    rw [show w - (w.re : ℂ) = (w.im : ℂ) * Complex.I by apply Complex.ext <;> simp, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]; exact hw.le
  have hf2 := hf.mono_regularity (r₁ := 2) (by decide) le_top; rw [Real.exp_add]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
    (norm_deriv_complexBranch_le_aux hf d n j.val j.isLt w hw w.re).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul (mul_le_mul_of_nonneg_left
        hgeom (by positivity)) hnorm_w (norm_nonneg _) (by positivity)))
        (deriv_expandingBranch_pos hf2 n j.val w.re).le)).trans ?_)
  rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
    (sum_deriv_expandingBranch_le hf2 n w.re) (by positivity)

end ComplexStripExtension

section AnalyticBootstrap

private lemma contDiff_conjLift_omega {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap ω f) {Ψ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 2 Ψ)
    (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1) (hΨ_pos : ∀ x : ℝ, 0 < deriv Ψ x)
    (hΨ_eq : ∀ x : ℝ, Ψ (circleMapLift f x) = (expandingDeg f : ℝ) * Ψ x) :
    ContDiff ℝ ω Ψ := by
  rw [show (ω : ℕ∞ω) = (⊤ : ℕ∞ω) from rfl, contDiff_omega_iff_analyticOnNhd]; intro x₀ _
  obtain ⟨d⟩ := exists_complexStripData hf; have hsw_pos := stripWidth_pos d
  let R := stripWidth d / 2; have hR_pos : 0 < R := half_pos hsw_pos
  let r := R / 2; have hr_pos : 0 < r := half_pos hR_pos
  have hdivR (k : ℕ) (M : ℝ) : (M / R ^ k) * r ^ k = M * (1 / 2 : ℝ) ^ k := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow,
      show r / R = 1 / 2 by dsimp only [r]; field_simp [hR_pos.ne']]
  let S : Set ℂ := {z : ℂ | |z.im| < stripWidth d}
  let M : ℝ := Real.exp ((d.M₂ / d.lam₁) * (d.lam₁ - 1)⁻¹ * stripWidth d +
    expandingDistortionConst f); have hM0 : 0 < M := Real.exp_pos _
  let A : ℕ → ℂ → ℂ := fun n z ↦
    ∑ j : Fin (expandingDeg f ^ n), deriv (complexBranch hf d n j.val) z
  let aFn : ℕ → ℝ → ℝ := fun n x ↦
    ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x
  have hA_diff (n : ℕ) : DifferentiableOn ℂ (A n) S := DifferentiableOn.fun_sum fun j _ ↦
    ((differentiableOn_complexBranch hf d n j.val).analyticOnNhd
      (isOpen_imStrip (stripWidth d))).deriv.differentiableOn
  have hcb_sub : Metric.closedBall (x₀ : ℂ) R ⊆ S := fun z hz ↦
    ((by simpa using Complex.abs_im_le_norm (z - (x₀ : ℂ)) : |z.im| ≤ ‖z - (x₀ : ℂ)‖).trans
      (by simpa [Complex.dist_eq] using hz)).trans_lt (half_lt_self hsw_pos)
  have hA_real (n : ℕ) (x : ℝ) : A n (x : ℂ) = (aFn n x : ℂ) := by
    simp only [A, aFn, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ deriv_complex_ofReal_eq (isOpen_imStrip (stripWidth d))
      (differentiableOn_complexBranch hf d n j.val) ((contDiff_expandingBranch (r := 1) one_ne_zero
        (hf.contDiff_circleMapLift.of_le hf.one_le) hf.one_lt_deriv_circleMapLift n
        j.val).differentiable one_ne_zero) (complexBranch_real hf d n j.val j.isLt) x
      (by simpa [S] using hsw_pos)
  have hcauchy_An (n k : ℕ) : ‖iteratedDeriv k (A n) (x₀ : ℂ)‖ ≤ k.factorial * M / R ^ k :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos ((hA_diff n).mono
      (Metric.closure_ball_subset_closedBall.trans hcb_sub) |>.diffContOnCl) fun _ hz ↦
      norm_sum_deriv_complexBranch_le hf d n (hcb_sub (Metric.sphere_subset_closedBall hz))
  let c : ℕ → ℕ → ℝ := fun n k ↦ (k.factorial : ℝ)⁻¹ * (iteratedDeriv k (A n) (x₀ : ℂ)).re
  have hc_bd (n k : ℕ) : |c n k| ≤ M / R ^ k := by
    have hfac : (0 : ℝ) < k.factorial := by positivity
    dsimp only [c]; rw [abs_mul, abs_of_pos (inv_pos.mpr hfac)]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hcauchy_An n k))
      (by positivity)).trans_eq (by field_simp [hfac.ne'])
  have ha_series (n : ℕ) (x : ℝ) (hx : x ∈ Metric.ball x₀ R) :
      aFn n x = ∑' k : ℕ, c n k * (x - x₀) ^ k := by
    have hu_sum : Summable (fun k : ℕ ↦ ‖(k.factorial : ℂ)⁻¹ •
        ((x : ℂ) - (x₀ : ℂ)) ^ k • iteratedDeriv k (A n) (x₀ : ℂ)‖) := by
      have hq : |x - x₀| / R < 1 := (div_lt_one hR_pos).mpr (by simpa [Real.dist_eq] using hx)
      refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left M).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hfac : (0 : ℝ) < k.factorial := by positivity
      rw [norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, div_pow]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcauchy_An n k)
        (by positivity)) (by positivity)).trans_eq (by field_simp [hfac.ne'])
    have hre := Complex.reCLM.map_tsum hu_sum.of_norm
    rw [Complex.taylorSeries_eq_on_ball ((hA_diff n).mono (Metric.ball_subset_closedBall.trans
      hcb_sub)) (by simpa [Metric.mem_ball, Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub]
      using hx), Complex.reCLM_apply, hA_real n x, Complex.ofReal_re] at hre
    refine hre.trans (tsum_congr fun k ↦ ?_)
    rw [Complex.reCLM_apply, show (k.factorial : ℂ)⁻¹ • ((x : ℂ) - (x₀ : ℂ)) ^ k •
        iteratedDeriv k (A n) (x₀ : ℂ) = (((k.factorial : ℝ)⁻¹ * (x - x₀) ^ k : ℝ) : ℂ) *
        iteratedDeriv k (A n) (x₀ : ℂ) by rw [smul_eq_mul, smul_eq_mul]; push_cast; ring,
      Complex.re_ofReal_mul]; dsimp only [c]; ring
  obtain ⟨a, ha_mem, φ, hφ_mono, hφ_lim⟩ := (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc
    (a := -(M / R ^ _)) (b := M / R ^ _)).isSeqCompact.subseq_of_frequently_in
    (Frequently.of_forall fun n k _ ↦ abs_le.mp (hc_bd n k))
  have ha_bd (k : ℕ) : |a k| ≤ M / R ^ k := abs_le.mpr (ha_mem k (mem_univ k))
  have htend_unif := tendstoUniformly_jacobianSum_of_two hf
    (hf.mono_regularity (r₁ := 2) (by decide) le_top) hΨ_cd hΨ_per hΨ_pos hΨ_eq
  have hbd_pow {v t : ℝ} {k : ℕ} (hv : |v| ≤ M / R ^ k) (ht : t ∈ Metric.ball x₀ r) :
      ‖v * (t - x₀) ^ k‖ ≤ M * (1 / 2 : ℝ) ^ k := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul hv (pow_le_pow_left₀ (abs_nonneg _) (Metric.mem_ball.mp ht).le k)
      (by positivity) (by positivity)).trans_eq (hdivR k M)
  have hg_series (x : ℝ) (hx : x ∈ Metric.ball x₀ r) :
      deriv Ψ x = ∑' k : ℕ, a k * (x - x₀) ^ k := by
    have hsum_lim := tendsto_tsum_of_dominated_convergence (f := fun m k ↦ c (φ m) k *
      (x - x₀) ^ k) (g := fun k ↦ a k * (x - x₀) ^ k) ((summable_geometric_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left M) (fun k ↦
      (tendsto_pi_nhds.mp hφ_lim k).mul_const ((x - x₀) ^ k))
      (Eventually.of_forall fun m k ↦ hbd_pow (hc_bd (φ m) k) hx)
    rw [show (fun m ↦ ∑' k : ℕ, c (φ m) k * (x - x₀) ^ k) = fun m ↦ aFn (φ m) x from funext
      fun m ↦ (ha_series (φ m) x (Metric.ball_subset_ball (by dsimp only [r]; linarith) hx)).symm]
      at hsum_lim
    exact tendsto_nhds_unique ((htend_unif.tendsto_at x).comp hφ_mono.tendsto_atTop) hsum_lim
  let b : ℕ → ℝ := fun k ↦ match k with | 0 => Ψ x₀ | k + 1 => a k / (k + 1 : ℝ)
  let q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hq_rad : (r_nn : ENNReal) ≤ q.radius :=
    q.le_radius_of_bound (max |Ψ x₀| (M * r)) fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]; cases k with
      | zero => simp [b]
      | succ k =>
        have hbd1 : |b (k + 1)| ≤ M / R ^ k := by
          dsimp only [b]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
          exact (div_le_self (abs_nonneg _) (by norm_cast; omega)).trans (ha_bd k)
        exact (mul_le_mul_of_nonneg_right hbd1 (pow_nonneg hr_pos.le _)).trans
          ((le_of_eq (by rw [pow_succ, ← mul_assoc, hdivR k M]; ring)).trans
            ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num)
              (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans (le_max_right _ _)))
  have hq_pos : 0 < q.radius := (ENNReal.coe_pos.mpr hr_pos).trans_le hq_rad
  let Φ : ℝ → ℝ := fun x ↦ q.sum (x - x₀)
  have hΦ_deriv (x : ℝ) (hx : x ∈ Metric.ball x₀ r) : HasDerivAt Φ (deriv Ψ x) x := by
    let S_part : ℕ → ℝ → ℝ := fun N t ↦ ∑ k ∈ Finset.range (N + 1), b k * (t - x₀) ^ k
    exact hasDerivAt_of_tendstoUniformlyOn (f := S_part) Metric.isOpen_ball
      ((tendstoUniformlyOn_tsum_nat ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_left M) fun k t ht ↦ hbd_pow (ha_bd k) ht).congr_right
        fun t ht ↦ (hg_series t ht).symm)
      (Eventually.of_forall fun N t _ ↦ by
        rw [show S_part N = fun y ↦ b 0 + ∑ k ∈ Finset.range N, b (k + 1) * (y - x₀) ^ (k + 1)
          from funext fun y ↦ by dsimp only [S_part]; rw [Finset.sum_range_succ', pow_zero,
            mul_one, add_comm]]
        simpa only [zero_add] using (hasDerivAt_const t (b 0)).fun_add (HasDerivAt.fun_sum
          (u := Finset.range N) fun k _ ↦ ((((hasDerivAt_id' t).sub_const x₀).fun_pow
            (k + 1)).const_mul (b (k + 1))).congr_deriv (by
            dsimp only [b]; push_cast; field_simp)))
      (fun t ht ↦ ((q.hasSum (lt_of_lt_of_le (by
        rw [edist_dist, dist_zero_right, Real.norm_eq_abs,
          ENNReal.ofReal_lt_coe_iff (abs_nonneg _)]
        change |t - x₀| < r; simpa [Real.dist_eq] using ht) hq_rad)).congr_fun fun k ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]).tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)) hx
  have hΨ_eq_Φ (x : ℝ) (hx : x ∈ Metric.ball x₀ r) : Ψ x = Φ x := by
    have hconst := (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero (fun t ht ↦
      ((hΨ_cd.differentiable (by decide) t).sub
        (hΦ_deriv t ht).differentiableAt).differentiableWithinAt) (fun t ht ↦ by
        have hd0 := ((hΨ_cd.differentiable (by decide) t).hasDerivAt.fun_sub
          (hΦ_deriv t ht)).hasFDerivAt
        change fderivWithin ℝ (fun y ↦ Ψ y - Φ y) (Metric.ball x₀ r) t = 0
        rw [hd0.differentiableAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt ht),
          hd0.fderiv, sub_self]; simp)
      hx (Metric.mem_ball_self hr_pos)
    have hΦ0 : Φ x₀ = Ψ x₀ := by
      dsimp only [Φ]; rw [sub_self, FormalMultilinearSeries.sum, tsum_eq_single 0 fun k hk ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, zero_pow hk, smul_zero]]; simp [q, b]
    dsimp only [Pi.sub_apply] at hconst; linarith [hconst, hΦ0]
  exact (((q.hasFPowerSeriesOnBall hq_pos).analyticOnNhd 0
    (Metric.mem_eball_self hq_pos)).comp_of_eq (f := fun x : ℝ ↦ x - x₀)
    (analyticAt_id.sub analyticAt_const) (sub_self x₀)).congr
    (Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
      fun x hx ↦ (hΨ_eq_Φ x hx).symm)

end AnalyticBootstrap

section MainTheoremAndWitnesses

/-- Shub--Sullivan lift regularity bootstrap: if $f$ is $C^r$ expanding ($2 \le r \le \omega$)
and $\Psi : \mathbb{R} \to \mathbb{R}$ is a $C^2$ lift satisfying
$\Psi(x + 1) = \Psi(x) + 1$, $\Psi'(x) > 0$, and
$\Psi(\tilde{f}(x)) = \mathrm{expandingDeg}(f)\,\Psi(x)$, then $\Psi \in C^r$. -/
theorem contDiff_conjLift_of_two {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    {Ψ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 2 Ψ)
    (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1) (hΨ_pos : ∀ x : ℝ, 0 < deriv Ψ x)
    (hΨ_eq : ∀ x : ℝ, Ψ (circleMapLift f x) = (expandingDeg f : ℝ) * Ψ x) :
    ContDiff ℝ r Ψ := by
  rcases eq_or_ne r ω with rfl | hr_ne_ω
  · exact contDiff_conjLift_omega hf hΨ_cd hΨ_per hΨ_pos hΨ_eq
  · lift r to ℕ∞ using hr_ne_ω; rcases eq_or_ne r ⊤ with rfl | hr_ne_top
    · rw [contDiff_infty]; intro m
      exact (contDiff_conjLift_finite (le_max_right m 2) (hf.mono_regularity (by exact_mod_cast
        (by omega : 1 ≤ max m 2)) (WithTop.coe_le_coe.mpr le_top)) hΨ_cd hΨ_per hΨ_eq).of_le
        (by exact_mod_cast le_max_left m 2)
    · lift r to ℕ using hr_ne_top
      exact contDiff_conjLift_finite (by simpa using hr) hf hΨ_cd hΨ_per hΨ_eq

/-- Shub--Sullivan $C^2 \to C^r$ rigidity theorem for expanding circle maps
($2 \le r \le \omega$): any $C^r$ expanding map $f$ that is $C^2$-conjugate to
`circleMulMap (expandingDeg f)` is $C^r$-conjugate to `circleMulMap (expandingDeg f)`. -/
theorem isSmoothlyConjugateCircleMap_of_two {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hconj : IsSmoothlyConjugateCircleMap 2 f (circleMulMap (expandingDeg f))) :
    IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f)) := by
  obtain ⟨Ψ, hΨ_cd, hΨ_per, hΨ_pos, hΨ_eq⟩ :=
    (isSmoothlyConjugateCircleMap_circleMulMap_iff_exact (by decide)
      (hf.mono_regularity (by decide) hr)).mp hconj
  exact (isSmoothlyConjugateCircleMap_circleMulMap_iff_exact hf.ne_zero hf).mpr
    ⟨Ψ, contDiff_conjLift_of_two hr hf hΨ_cd hΨ_per hΨ_pos hΨ_eq, hΨ_per, hΨ_pos, hΨ_eq⟩

/-- Witness: `circleMulMap m` ($m \ge 2$) is $C^r$-conjugate to `circleMulMap (expandingDeg ...)`
for every $r \ge 2$ via `isSmoothlyConjugateCircleMap_of_two`. -/
theorem isSmoothlyConjugateCircleMap_of_two_circleMulMap (r : ℕ∞ω) (hr : (2 : ℕ∞ω) ≤ r)
    {m : ℕ} (hm : 2 ≤ m) :
    IsSmoothlyConjugateCircleMap r (circleMulMap m)
      (circleMulMap (expandingDeg (circleMulMap m))) := by
  refine isSmoothlyConjugateCircleMap_of_two hr
    (isExpandingCircleMap_circleMulMap hm r ((by decide : (1 : ℕ∞ω) ≤ 2).trans hr)) ?_
  rw [expandingDeg_circleMulMap m]; exact IsSmoothlyConjugateCircleMap.refl 2 (circleMulMap m)

/-- Witness: any $C^2$ normalized conjugacy lift of the affine expanding map
$z \mapsto K z + \alpha$ ($K \ge 2$) automatically upgrades to $C^r$ for all $r \ge 2$. -/
theorem contDiff_affineLift_of_two (r : ℕ∞ω) (hr : (2 : ℕ∞ω) ≤ r) {K : ℕ} (hK : 2 ≤ K)
    (α : ℝ) {Ψ : ℝ → ℝ} (hΨ_cd : ContDiff ℝ 2 Ψ)
    (hΨ_per : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1) (hΨ_pos : ∀ x : ℝ, 0 < deriv Ψ x)
    (hΨ_eq : ∀ x : ℝ,
      Ψ (circleMapLift (fun z ↦ circleMulMap K z + (α : UnitAddCircle)) x) = (K : ℝ) * Ψ x) :
    ContDiff ℝ r Ψ := by
  let f : UnitAddCircle → UnitAddCircle := fun z ↦ circleMulMap K z + (α : UnitAddCircle)
  have hlift : IsCircleMapLift (fun t : ℝ ↦ (K : ℝ) * t + α) f := ⟨(continuous_const.mul
    continuous_id).add continuous_const, fun t ↦ by dsimp only [f]; rw [circleMulMap_coe,
    AddCircle.coe_add]⟩
  have hcd_lift : ContDiff ℝ r (fun t : ℝ ↦ (K : ℝ) * t + α) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hf : IsExpandingCircleMap r f := (isExpandingCircleMap_iff r f).mpr
    ⟨(by decide : (1 : ℕ∞ω) ≤ 2).trans hr, AddCircle.contMDiff_of_comp_coe_eq (funext fun x ↦ by
        dsimp only [f, Function.comp_apply]; rw [circleMulMap_coe, AddCircle.coe_add]) hcd_lift,
      fun t : ℝ ↦ (K : ℝ) * t + α, hlift,
      fun _ ↦ by simpa using (by exact_mod_cast (by omega : 1 < K) : (1 : ℝ) < K)⟩
  have hdeg : expandingDeg f = K := by
    rw [expandingDeg_apply, hlift.circleMapDegree_eq,
      ← eq_circleLiftDegree_of_map_add_one (d := K) fun t ↦ by push_cast; ring,
      Int.toNat_natCast]
  exact contDiff_conjLift_of_two hr hf hΨ_cd hΨ_per hΨ_pos (fun x ↦ by rw [hdeg]; exact hΨ_eq x)

/-- Negative witness: `sinCosExpandingMap` admits no $C^2$ conjugacy to `circleMulMap 2`,
nor any $C^2$ normalized lift $\Psi$ satisfying $\Psi(\tilde{f}(x)) = 2 \Psi(x)$. -/
theorem not_isSmoothlyConjugateCircleMap_two_sinCosExpandingMap :
    ¬ IsSmoothlyConjugateCircleMap 2 sinCosExpandingMap
        (circleMulMap (expandingDeg sinCosExpandingMap)) ∧
      ¬ ∃ Ψ : ℝ → ℝ, ContDiff ℝ 2 Ψ ∧ (∀ x : ℝ, Ψ (x + 1) = Ψ x + 1) ∧
        (∀ x : ℝ, 0 < deriv Ψ x) ∧
        (∀ x : ℝ, Ψ (circleMapLift sinCosExpandingMap x) = 2 * Ψ x) := by
  have hnot := not_isSmoothlyConjugate_sinCosExpandingMap 2 (by decide)
  have hf2 := isExpandingCircleMap_sinCosExpandingMap.mono_regularity (r₁ := 2) (by decide) le_top
  refine ⟨by rw [expandingDeg_sinCosExpandingMap]; exact hnot, fun ⟨Ψ, h1, h2, h3, h4⟩ ↦ hnot ?_⟩
  rw [← expandingDeg_sinCosExpandingMap]
  exact (isSmoothlyConjugateCircleMap_circleMulMap_iff_exact (by decide) hf2).mpr
    ⟨Ψ, h1, h2, h3, fun x ↦ by rw [expandingDeg_sinCosExpandingMap]; exact h4 x⟩

/-- Kernel witness: `weightedTransferOp (circleMulMap 2) k CircleC1VectorField.sinTwoPi = 0`
for every weight $k \in \mathbb{N}$. -/
theorem weightedTransferOp_circleMulMap_sinTwoPi (k : ℕ) :
    weightedTransferOp (circleMulMap 2) k CircleC1VectorField.sinTwoPi = 0 := by
  have hf := isExpandingCircleMap_circleMulMap (m := 2) le_rfl 2 (by decide)
  refine DFunLike.ext _ _ fun x ↦ ?_; rw [weightedTransferOp_apply hf]
  have h0x := congrArg (fun η : CircleC1VectorField ↦ η x)
    expandingTransferOp_circleMulMap_sinTwoPi
  rw [expandingTransferOp_apply hf, CircleC1VectorField.zero_apply] at h0x
  simp_rw [deriv_expandingBranch_eq_inv_circleDeriv hf 1 _ x, Function.iterate_one,
    circleDeriv_circleMulMap, ← Finset.mul_sum]
  rw [h0x, mul_zero, CircleC1VectorField.zero_apply]

/-- Decay witness: $C^1$-norm contraction of iterates of `weightedTransferOp sinCosExpandingMap k`
for every $k, n \in \mathbb{N}$. -/
theorem norm_weightedTransferOp_sinCosExpandingMap_le (k n : ℕ) (η : CircleC1VectorField) :
    ‖(weightedTransferOp sinCosExpandingMap k)^[n] η‖ ≤
      ((k + 1 : ℝ) * expandingDistortionConst sinCosExpandingMap + 2) *
        Real.exp (expandingDistortionConst sinCosExpandingMap) *
        (circleMinExpansion sinCosExpandingMap)⁻¹ ^ (k * n) * ‖η‖ :=
  norm_weightedTransferOp_iterate_le
    (isExpandingCircleMap_sinCosExpandingMap.mono_regularity (r₁ := 2) (by decide) le_top) k n η

end MainTheoremAndWitnesses

end Dynamics

end
