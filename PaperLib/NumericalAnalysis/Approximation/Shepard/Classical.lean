module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical, Franke--Nielson, and Multinode Shepard Approximation

Regularity, partition-of-unity, nodal vanishing, and sharpness theory for Shepard-type
scattered-data interpolation operators on `EuclideanSpace ℝ (Fin s)`:

1. **Truncated power and radial norm regularity**: `regularityOrder μ = ⌈μ⌉₊ - 1`, `ContDiff`
   regularity and integer sharpness of `(max t 0) ^ μ`, `ContDiff` and zero-jet vanishing
   `iteratedFDeriv = 0` for `‖y‖ ^ μ`, even-integer membership in
   `RadialBasis.euclideanPolySubspace`, and off-origin `C^∞` smoothness.
2. **Classical Shepard weights and operator**: `classicalWeight`, `classicalOp`, nonnegativity,
   partition of unity, constant reproduction, nodal limits and vanishing derivatives (`1 ≤ k < μ`),
   regime regularity (`C^0`, `C^{⌊μ⌋}`, `C^{μ-1}`, `C^∞` rational), and cusp/corner
   non-differentiability for `0 < μ ≤ 1`.
3. **Franke--Nielson compact Shepard weights**: `frankeNielsonWeight`, nonnegativity, partition
   of unity on `⋃ k, Metric.ball (nodes k) (R k)`, and nodal continuity.
4. **Multinode Shepard weights and operator**: `multinodeWeight`, `multinodeOp`, nonnegativity,
   partition of unity, nodal limits, `C^{regularityOrder μ}` regularity, even-integer rational
   representation, nodal interpolation, and continuity.
5. **Non-vacuity and sharpness witnesses**: two-node witnesses on `EuclideanSpace ℝ (Fin 1)`
   contrasting `μ = 2` smoothness against `μ = 1` non-differentiability.
-/

@[expose] public section

open Filter Set Function
open scoped InnerProductSpace Topology ContDiff

namespace Shepard

/-! ### 1. Truncated Powers and Radial Norm Regularity -/

/-- Exact integer regularity order $\lceil \mu \rceil - 1$ for $(t)_+^\mu$ and $\|y\|^\mu$. -/
noncomputable def regularityOrder (μ : ℝ) : ℕ := Nat.ceil μ - 1

/-- Definitional formula for `Shepard.regularityOrder`. -/
theorem regularityOrder_def (μ : ℝ) : regularityOrder μ = Nat.ceil μ - 1 := rfl

/-- For $\mu > 0$, `(regularityOrder μ : ℝ) < μ`. -/
theorem regularityOrder_lt {μ : ℝ} (hμ : 0 < μ) : (regularityOrder μ : ℝ) < μ :=
  Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hμ) Nat.zero_lt_one)

/-- For $\mu \le 1$, `regularityOrder μ = 0`. -/
theorem regularityOrder_of_le_one {μ : ℝ} (hμ : μ ≤ 1) : regularityOrder μ = 0 := by
  have hle : Nat.ceil μ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast hμ)
  rw [regularityOrder_def]; omega

/-- When $\mu > 0$ is not a natural number, `regularityOrder μ` equals `⌊μ⌋₊`. -/
theorem regularityOrder_of_not_nat {μ : ℝ} (hμ : 0 < μ) (hnot : ∀ n : ℕ, μ ≠ n) :
    regularityOrder μ = Nat.floor μ := by
  have hfloor : (Nat.floor μ : ℝ) < μ :=
    lt_of_le_of_ne (Nat.floor_le hμ.le) (Ne.symm (hnot (Nat.floor μ)))
  have hle : Nat.ceil μ ≤ Nat.floor μ + 1 :=
    Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one μ).le)
  have hlt : Nat.floor μ < Nat.ceil μ := Nat.lt_ceil.mpr hfloor
  rw [regularityOrder_def]; omega

/-- For every natural number `n`, `regularityOrder (n : ℝ) = n - 1`. -/
theorem regularityOrder_natCast (n : ℕ) : regularityOrder (n : ℝ) = n - 1 := by
  rw [regularityOrder_def, Nat.ceil_natCast]

private lemma hasDerivAt_posPart_rpow {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ α) (α * (max t 0) ^ (α - 1)) t := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, Real.zero_rpow hα1.ne', mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs ↦ by
        dsimp; rw [max_eq_right hs.le, Real.zero_rpow hα0.ne'])
  · rw [max_self, Real.zero_rpow hα1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht0 : Tendsto (fun s : ℝ ↦ (max s 0) ^ α / s) (𝓝[≠] 0) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hlim : Tendsto (fun s : ℝ ↦ s ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hα1.ne'] using ((continuousAt_id (x := (0 : ℝ))).rpow_const
          (Or.inr hα1.le)).tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ0),
        self_mem_nhdsWithin] with s hs hne
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      rcases lt_or_gt_of_ne hne with hs0 | hs0
      · simp [max_eq_right hs0.le, Real.zero_rpow hα0.ne', hε]
      · have hlt := hδ hs0 (by simpa [abs_of_pos hs0] using hs)
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hs0 _)] at hlt
        have hdiv : (max s 0) ^ α / s = s ^ (α - 1) := by
          rw [max_eq_left hs0.le, Real.rpow_sub hs0, Real.rpow_one]
        rwa [Real.dist_eq, sub_zero, hdiv, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    exact ht0.congr' (Eventually.mono self_mem_nhdsWithin fun s _ ↦ by
      simp [Real.zero_rpow hα0.ne', div_eq_inv_mul])
  · rw [max_eq_left ht.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs ↦ by dsimp; rw [max_eq_left hs.le])

private lemma contDiff_posPart_rpow_of_lt :
    ∀ k : ℕ, ∀ α : ℝ, (k : ℝ) < α → ContDiff ℝ k (fun t : ℝ ↦ (max t 0) ^ α)
  | 0, α, hα => contDiff_zero.mpr
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by exact_mod_cast hα.le))
  | k + 1, α, hα => by
    have hα1 : 1 < α := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos k) hα
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_posPart_rpow hα1 t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t : ℝ ↦ (max t 0) ^ α) = fun t : ℝ ↦ α * (max t 0) ^ (α - 1) from
      funext fun t ↦ (hasDerivAt_posPart_rpow hα1 t).deriv]
    exact contDiff_const.mul (contDiff_posPart_rpow_of_lt k (α - 1) (by push_cast at hα; linarith))

/-- For $\mu > 0$, $t \mapsto \max(t, 0)^\mu$ is $C^{\lceil\mu\rceil - 1}$ smooth on
$\mathbb{R}$. -/
theorem contDiff_posPart_rpow {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ (regularityOrder μ : ℕ) (fun t : ℝ ↦ (max t 0) ^ μ) :=
  contDiff_posPart_rpow_of_lt (regularityOrder μ) μ (regularityOrder_lt hμ)

private lemma iter_deriv_posPart_pow :
    ∀ k n : ℕ, k ≤ n - 1 →
      deriv^[k] (fun t : ℝ ↦ (max t 0) ^ (n : ℝ)) =
        fun t : ℝ ↦ (n.descFactorial k : ℝ) * (max t 0) ^ ((n - k : ℕ) : ℝ)
  | 0, _, _ => by ext t; simp
  | k + 1, n, hkn => by
    have hm : 1 < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - k)
    rw [Function.iterate_succ_apply', iter_deriv_posPart_pow k n (Nat.le_trans (Nat.le_succ k) hkn)]
    ext t
    rw [deriv_const_mul_field, (hasDerivAt_posPart_rpow hm t).deriv,
      show ((n - k : ℕ) : ℝ) - 1 = ((n - (k + 1) : ℕ) : ℝ) from by
        rw [Nat.sub_add_eq, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_one],
      Nat.descFactorial_succ, Nat.cast_mul]; ring

private lemma contDiffAt_iter_deriv {f : ℝ → ℝ} {x : ℝ} :
    ∀ k m : ℕ, ContDiffAt ℝ ((m + k : ℕ) : ℕ∞) f x → ContDiffAt ℝ (m : ℕ∞) (deriv^[k] f) x
  | 0, _, hf => by simpa using hf
  | k + 1, m, hf => by
    rw [Function.iterate_succ_apply']
    have ihk := contDiffAt_iter_deriv k (m + 1)
      (by simpa [add_assoc, add_comm, add_left_comm] using hf)
    rw [show deriv (deriv^[k] f) = fun y ↦ fderiv ℝ (deriv^[k] f) y 1 from funext fun y ↦ by simp]
    exact (ihk.fderiv_right (by simp [Nat.cast_add])).clm_apply contDiffAt_const

/-- Sharpness of `contDiff_posPart_rpow`: for $n \ge 1$, $t \mapsto \max(t, 0)^n$ is not $C^n$
at $0$. -/
theorem not_contDiffAt_posPart_pow {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContDiffAt ℝ n (fun t : ℝ ↦ (max t 0) ^ (n : ℝ)) 0 := by
  intro hc
  have hdiff : DifferentiableAt ℝ (deriv^[n - 1] (fun t : ℝ ↦ (max t 0) ^ (n : ℝ))) 0 :=
    (contDiffAt_iter_deriv (n - 1) 1 (by simpa [Nat.add_sub_of_le hn] using hc)).differentiableAt
      one_ne_zero
  rw [iter_deriv_posPart_pow (n - 1) n le_rfl] at hdiff
  have hsimp :
      (fun t : ℝ ↦ (n.descFactorial (n - 1) : ℝ) * (max t 0) ^ ((n - (n - 1) : ℕ) : ℝ)) =
        fun t : ℝ ↦ (n.factorial : ℝ) * max t 0 := funext fun t ↦ by
    rw [Nat.sub_sub_self hn, Nat.cast_one, Real.rpow_one,
      Nat.descFactorial_eq_div (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.factorial_one,
      Nat.div_one]
  rw [hsimp] at hdiff
  have hdiff0 : DifferentiableAt ℝ (fun t : ℝ ↦ max t 0) 0 := by
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    convert hdiff.const_mul (n.factorial : ℝ)⁻¹ using 1; ext t; field_simp [hfac]
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (max t 0 - max 0 0)) (𝓝[≠] 0)
      (𝓝 (deriv (fun t : ℝ ↦ max t 0) 0)) := by
    simpa using hasDerivAt_iff_tendsto_slope_zero.mp hdiff0.hasDerivAt
  have hpos : Tendsto (fun t : ℝ ↦ t⁻¹ • (max t 0 - max 0 0)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      simp [max_eq_left ht.le, inv_mul_cancel₀ ht.ne'])
  have hneg : Tendsto (fun t : ℝ ↦ t⁻¹ • (max t 0 - max 0 0)) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun t (ht : t < 0) ↦ by
      simp [max_eq_right ht.le])
  linarith [tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)) hpos,
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)) hneg]

section RadialNormRpow

private lemma fin_succ_update {α : Type*} {m : ℕ} [DecidableEq (Fin m)]
    [DecidableEq (Fin (m + 1))] (x : Fin (m + 1) → α) (k : Fin m) (w : α) :
    (fun i : Fin m ↦ Function.update x k.succ w i.succ) = Function.update (fun i ↦ x i.succ) k w :=
  funext fun i ↦ by
    rcases eq_or_ne i k with rfl | hik
    · simp
    · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_inj.ne.mpr hik)]

private lemma fin_zero_update_succ {α : Type*} {m : ℕ} [DecidableEq (Fin (m + 1))]
    (x : Fin (m + 1) → α) (w : α) :
    (fun i : Fin m ↦ Function.update x 0 w i.succ) = fun i ↦ x i.succ :=
  funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _

private noncomputable def normRpowDerivLeft {s m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin s)) E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin s))
      (EuclideanSpace ℝ (Fin s) →L[ℝ] E) :=
  MultilinearMap.mkContinuous
    { toFun := fun x ↦ (innerSL ℝ (x 0)).smulRight (α • Q (fun i : Fin m ↦ x i.succ))
      map_update_add' := fun x j y z ↦ by
        refine Fin.cases ?_ (fun k ↦ ?_) j <;> ext v
        · simp only [add_apply, ContinuousLinearMap.smulRight_apply, Function.update_self,
            fin_zero_update_succ, innerSL_apply_apply, inner_add_left, add_smul]
        · simp only [add_apply, ContinuousLinearMap.smulRight_apply,
            Function.update_of_ne (Fin.succ_ne_zero k).symm, fin_succ_update, Q.map_update_add,
            smul_add]
      map_update_smul' := fun x j c y ↦ by
        refine Fin.cases ?_ (fun k ↦ ?_) j <;> ext v
        · simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
            Function.update_self, fin_zero_update_succ, innerSL_apply_apply, real_inner_smul_left,
            smul_smul, RingHom.id_apply]; congr 1; ring
        · simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
            Function.update_of_ne (Fin.succ_ne_zero k).symm, fin_succ_update, Q.map_update_smul,
            smul_smul, RingHom.id_apply]; congr 1; ring }
    (|α| * ‖Q‖)
    (fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖((innerSL ℝ (x 0)).smulRight (α • Q (fun i : Fin m ↦ x i.succ))) v‖ ≤ _
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs,
        norm_smul, Real.norm_eq_abs, Fin.prod_univ_succ]
      calc |⟪x 0, v⟫_ℝ| * (|α| * ‖Q (fun i ↦ x i.succ)‖)
          ≤ (‖x 0‖ * ‖v‖) * (|α| * (‖Q‖ * ∏ i : Fin m, ‖x i.succ‖)) := by
            gcongr; exacts [abs_real_inner_le_norm _ _, Q.le_opNorm _]
        _ = (|α| * ‖Q‖) * (‖x 0‖ * ∏ i : Fin m, ‖x i.succ‖) * ‖v‖ := by ring)

private noncomputable def insertCLM {s m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin s)) E)
    (i : Fin (m + 1)) (x : Fin m → EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) →L[ℝ] E :=
  have hupd : ∀ z : EuclideanSpace ℝ (Fin s),
      Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin s)) i z x =
        Function.update (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin s)) i 0 x) i z :=
    fun z ↦ funext fun j ↦
      Fin.succAboveCases i (by simp) (fun k ↦ by simp [Fin.succAbove_ne]) j
  LinearMap.mkContinuous
    { toFun := fun v ↦ Q (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin s)) i v x)
      map_add' := fun v w ↦ by rw [hupd (v + w), hupd v, hupd w, Q.map_update_add]
      map_smul' := fun c v ↦ by rw [hupd (c • v), hupd v, Q.map_update_smul, RingHom.id_apply] }
    (‖Q‖ * ∏ k : Fin m, ‖x k‖)
    (fun v ↦ (Q.le_opNorm _).trans_eq <| by
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring)

private lemma insertCLM_apply {s m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin s)) E)
    (i : Fin (m + 1)) (x : Fin m → EuclideanSpace ℝ (Fin s)) (v : EuclideanSpace ℝ (Fin s)) :
    insertCLM Q i x v = Q (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin s)) i v x) := rfl

private lemma fin_insertNth_update {α : Type*} {m : ℕ} [DecidableEq (Fin m)]
    [DecidableEq (Fin (m + 1))] (i : Fin (m + 1)) (x : Fin m → α) (k : Fin m) (v w : α) :
    Fin.insertNth (α := fun _ ↦ α) i v (Function.update x k w) =
      Function.update (Fin.insertNth (α := fun _ ↦ α) i v x) (i.succAbove k) w := by
  ext j; refine Fin.succAboveCases i (by simp [Ne.symm (Fin.succAbove_ne i k)]) (fun r ↦ ?_) j
  rcases eq_or_ne r k with rfl | hrk
  · simp
  · simp [Function.update_of_ne hrk, Function.update_of_ne (Fin.succAbove_right_injective.ne hrk)]

private noncomputable def normRpowDerivRight {s m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin s)) E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin s))
      (EuclideanSpace ℝ (Fin s) →L[ℝ] E) :=
  MultilinearMap.mkContinuous
    { toFun := fun x ↦ ∑ i : Fin (m + 1), insertCLM Q i x
      map_update_add' := fun x k y z ↦ by
        ext v; simp only [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [add_apply, insertCLM_apply, fin_insertNth_update, Q.map_update_add]
      map_update_smul' := fun x k c y ↦ by
        ext v
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [insertCLM_apply, fin_insertNth_update, Q.map_update_smul, RingHom.id_apply] }
    (((m + 1 : ℕ) : ℝ) * ‖Q‖)
    (fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖(∑ i : Fin (m + 1), insertCLM Q i x) v‖ ≤ _
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin (m + 1), ‖(insertCLM Q i x) v‖
          ≤ ∑ _ : Fin (m + 1), (‖Q‖ * ∏ k : Fin m, ‖x k‖) * ‖v‖ :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [insertCLM_apply]
              exact (Q.le_opNorm _).trans_eq (by
                rw [Fin.prod_univ_succAbove _ i]
                simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring)
        _ = (((m + 1 : ℕ) : ℝ) * ‖Q‖) * (∏ k : Fin m, ‖x k‖) * ‖v‖ := by
            simp [Finset.sum_const]; ring)

private noncomputable def normRpowDerivTail {s : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :
    ∀ {m : ℕ}, ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin s)) E →
      EuclideanSpace ℝ (Fin s) → (EuclideanSpace ℝ (Fin s) →L[ℝ] E)
  | 0, _, _ => 0
  | _ + 1, Q, y => ‖y‖ ^ α • normRpowDerivRight Q (fun _ ↦ y)

private lemma normRpowDerivTail_zero_at_zero {s m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin s)) E)
    (hm : (1 : ℝ) < α + (m : ℝ)) : normRpowDerivTail α Q (0 : EuclideanSpace ℝ (Fin s)) = 0 := by
  cases m with
  | zero => rfl
  | succ m' => cases m' with
    | zero => have hα0 : 0 < α := by push_cast at hm; linarith
              simp [normRpowDerivTail, Real.zero_rpow hα0.ne']
    | succ m'' =>
      simp [normRpowDerivTail,
        (normRpowDerivRight Q).map_coord_zero (m := fun _ ↦ 0) (0 : Fin (m'' + 1)) rfl]

private lemma norm_rpow_smul_multilinear_le {s m : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin s)) E)
    (hm : (0 : ℝ) < α + (m : ℝ)) (z : EuclideanSpace ℝ (Fin s)) :
    ‖‖z‖ ^ α • Q (fun _ ↦ z)‖ ≤ ‖Q‖ * ‖z‖ ^ (α + (m : ℝ)) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  calc ‖z‖ ^ α * ‖Q (fun _ ↦ z)‖
      ≤ ‖z‖ ^ α * (‖Q‖ * ∏ _ : Fin m, ‖z‖) :=
        mul_le_mul_of_nonneg_left (Q.le_opNorm _) (Real.rpow_nonneg (norm_nonneg z) _)
    _ = ‖Q‖ * (‖z‖ ^ α * ‖z‖ ^ m) := by simp only [Finset.prod_const, Finset.card_fin]; ring
    _ = ‖Q‖ * ‖z‖ ^ (α + (m : ℝ)) := by
        rcases eq_or_ne z 0 with rfl | hz0
        · rw [norm_zero, Real.zero_rpow hm.ne']
          cases m with
          | zero => have hα : 0 < α := by simpa using hm
                    simp [Real.zero_rpow hα.ne']
          | succ m' => simp
        · rw [← Real.rpow_natCast ‖z‖ m, ← Real.rpow_add (norm_pos_iff.mpr hz0)]

private lemma hasFDerivAt_norm_rpow_const_ne {s : ℕ} {α : ℝ}
    {y : EuclideanSpace ℝ (Fin s)} (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin s) ↦ ‖z‖ ^ α)
      ((α * ‖y‖ ^ (α - 2)) • innerSL ℝ y) y := by
  have hd := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).rpow_const (p := α / 2)
    (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)))
  convert hd using 1
  · ext z; rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; ring_nf
  · ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hpow : (‖y‖ ^ 2) ^ (α / 2 - 1) = ‖y‖ ^ (α - 2) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]; ring_nf
    rw [hpow]; ring

private lemma tendsto_norm_rpow_zero {s : ℕ} {β : ℝ} (hβ : 0 < β) (C : ℝ) :
    Tendsto (fun z : EuclideanSpace ℝ (Fin s) ↦ C * ‖z‖ ^ β)
      (𝓝 (0 : EuclideanSpace ℝ (Fin s))) (𝓝 0) := by
  have h0 : C * ‖(0 : EuclideanSpace ℝ (Fin s))‖ ^ β = 0 := by
    rw [norm_zero, Real.zero_rpow hβ.ne', mul_zero]
  rw [← h0]
  exact tendsto_const_nhds.mul
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hβ.le).tendsto (0 : EuclideanSpace ℝ (Fin s)))

private lemma hasFDerivAt_norm_rpow_smul_multilinear {s : ℕ} :
    ∀ {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin s)) E),
      (1 : ℝ) < α + (m : ℝ) → ∀ y : EuclideanSpace ℝ (Fin s),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin s) ↦ ‖z‖ ^ α • Q (fun _ ↦ z))
        (‖y‖ ^ (α - 2) • normRpowDerivLeft α Q (fun _ ↦ y) + normRpowDerivTail α Q y) y
  | m, E, _, _, α, Q, hm, y => by
    rcases eq_or_ne y 0 with rfl | hy
    · have hF0 : (‖(0 : EuclideanSpace ℝ (Fin s))‖ ^ α • Q (fun _ ↦ 0)) = 0 := by
        rw [← norm_eq_zero]
        simpa [Real.zero_rpow (lt_trans zero_lt_one hm).ne'] using
          norm_rpow_smul_multilinear_le Q (lt_trans zero_lt_one hm) 0
      have hL0 : normRpowDerivLeft α Q (fun _ ↦ (0 : EuclideanSpace ℝ (Fin s))) = 0 :=
        (normRpowDerivLeft α Q).map_coord_zero (m := fun _ ↦ 0) (0 : Fin (m + 1)) rfl
      rw [hL0, smul_zero, zero_add, normRpowDerivTail_zero_at_zero Q hm,
        hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, hF0, zero_apply, sub_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [(tendsto_norm_rpow_zero (sub_pos.mpr hm) ‖Q‖) (Metric.ball_mem_nhds 0 hc)]
        with z hz
      rw [mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg Q) (Real.rpow_nonneg (norm_nonneg z) _))] at hz
      refine (norm_rpow_smul_multilinear_le Q (lt_trans zero_lt_one hm) z).trans ?_
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [Real.zero_rpow (lt_trans zero_lt_one hm).ne']
      · calc ‖Q‖ * ‖z‖ ^ (α + (m : ℝ))
            = ‖Q‖ * (‖z‖ ^ (α + (m : ℝ) - 1) * ‖z‖ ^ (1 : ℝ)) := by
              rw [← Real.rpow_add (norm_pos_iff.mpr hz0), sub_add_cancel]
          _ = (‖Q‖ * ‖z‖ ^ (α + (m : ℝ) - 1)) * ‖z‖ := by rw [Real.rpow_one, mul_assoc]
          _ ≤ c * ‖z‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg z)
    · have hrpow := hasFDerivAt_norm_rpow_const_ne hy (α := α)
      cases m with
      | zero =>
        have heq : ∀ z : EuclideanSpace ℝ (Fin s), Q (fun _ : Fin 0 ↦ z) = Q (fun _ ↦ y) :=
          fun z ↦ congrArg Q (Subsingleton.elim _ _)
        convert hrpow.smul_const (Q (fun _ ↦ y)) using 1
        · ext z; simp [heq z]
        · ext v; simp only [FunLike.coe_smul, Pi.smul_apply, normRpowDerivLeft,
            MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, normRpowDerivTail,
            add_zero, smul_smul]; congr 1; ring
      | succ m' =>
        let diag : EuclideanSpace ℝ (Fin s) →L[ℝ] (Fin (m' + 1) → EuclideanSpace ℝ (Fin s)) :=
          ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin s))
        have hQ0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin s) ↦ Q (fun _ : Fin (m' + 1) ↦ z))
            (normRpowDerivRight Q (fun _ ↦ y)) y := by
          convert (Q.hasFDerivAt (diag y)).comp y diag.hasFDerivAt using 1
          · rfl
          · ext v; simp only [normRpowDerivRight, MultilinearMap.coe_mkContinuous,
              MultilinearMap.coe_mk, FunLike.coe_sum, Finset.sum_apply, insertCLM_apply,
              ContinuousMultilinearMap.linearDeriv_apply, ContinuousLinearMap.comp_apply, diag,
              ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]
            exact Finset.sum_congr rfl fun i _ ↦ congrArg Q <| funext fun j ↦
              Fin.succAboveCases i (by simp) (fun k ↦ by simp) j
        convert hrpow.smul hQ0 using 1; ext v
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, normRpowDerivLeft,
          MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, normRpowDerivTail,
          smul_smul, add_comm]
        congr 2; ring

private lemma contDiff_and_iteratedFDeriv_norm_rpow_aux {s : ℕ} :
    ∀ k : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) (m : ℕ)
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin s)) E),
      (k : ℝ) < α + (m : ℝ) →
        ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ α • Q (fun _ ↦ y)) ∧
          (1 ≤ k →
            iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ α • Q (fun _ ↦ y)) 0 = 0)
  | 0, E, _, _, α, m, Q, hkm => by
    refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y ↦ ?_),
      fun hk ↦ (Nat.not_succ_le_zero 0 hk).elim⟩
    rcases eq_or_ne y 0 with rfl | hy
    · have hQcont : Continuous (fun z : EuclideanSpace ℝ (Fin s) ↦ Q (fun _ ↦ z)) :=
        Q.cont.comp (continuous_pi fun _ ↦ continuous_id)
      cases m with
      | zero => exact ((continuous_norm.rpow_const fun _ ↦
          Or.inr (by simpa using hkm : 0 < α).le).smul hQcont).continuousAt
      | succ m' =>
        have hαm : 0 < α + ((m' + 1 : ℕ) : ℝ) := by simpa using hkm
        rw [ContinuousAt, Q.map_coord_zero 0 rfl, smul_zero, Metric.tendsto_nhds_nhds]
        intro ε hε
        obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_norm_rpow_zero hαm ‖Q‖) ε hε
        refine ⟨δ, hδ0, fun {z} hz ↦ ?_⟩
        have hlt := hδ hz
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg Q)
          (Real.rpow_nonneg (norm_nonneg z) _))] at hlt
        exact lt_of_le_of_lt
          (by simpa [dist_zero_right] using norm_rpow_smul_multilinear_le Q hαm z) hlt
    · exact ((continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy))).smul
        (Q.cont.comp (continuous_pi fun _ ↦ continuous_id)).continuousAt)
  | k + 1, E, _, _, α, m, Q, hkm => by
    have hm1 : (1 : ℝ) < α + (m : ℝ) := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos k) hkm
    have hfd := hasFDerivAt_norm_rpow_smul_multilinear Q hm1
    let G₁ : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] E :=
      fun y ↦ ‖y‖ ^ (α - 2) • normRpowDerivLeft α Q (fun _ ↦ y)
    have hderiv_eq : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin s) ↦ ‖z‖ ^ α • Q (fun _ ↦ z)) =
        fun y ↦ G₁ y + normRpowDerivTail α Q y := funext fun y ↦ (hfd y).fderiv
    have ih1 := contDiff_and_iteratedFDeriv_norm_rpow_aux k (EuclideanSpace ℝ (Fin s) →L[ℝ] E)
      (α - 2) (m + 1) (normRpowDerivLeft α Q) (by push_cast at hkm ⊢; linarith)
    have hcd_deriv : ContDiff ℝ k
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin s) ↦ ‖z‖ ^ α • Q (fun _ ↦ z))) := by
      rw [hderiv_eq]; cases m with
      | zero => simpa [normRpowDerivTail] using ih1.1
      | succ m' => exact ih1.1.add (contDiff_and_iteratedFDeriv_norm_rpow_aux k
          (EuclideanSpace ℝ (Fin s) →L[ℝ] E) α m' (normRpowDerivRight Q)
          (by push_cast at hkm ⊢; linarith)).1
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      exact ⟨fun y ↦ (hfd y).differentiableAt, by simp, hcd_deriv⟩
    · ext v; rw [iteratedFDeriv_succ_apply_right, hderiv_eq]
      cases k with
      | zero =>
        simp [G₁, (normRpowDerivLeft α Q).map_coord_zero (m := fun _ ↦ 0) (0 : Fin (m + 1)) rfl,
          normRpowDerivTail_zero_at_zero Q hm1]
      | succ k' =>
        have hkpos : 1 ≤ k' + 1 := Nat.succ_pos k'
        cases m with
        | zero => simp [G₁, normRpowDerivTail, ih1.2 hkpos]
        | succ m' =>
          have ih2 := contDiff_and_iteratedFDeriv_norm_rpow_aux (k' + 1)
            (EuclideanSpace ℝ (Fin s) →L[ℝ] E) α m' (normRpowDerivRight Q)
            (by push_cast at hkm ⊢; linarith)
          let G₂ : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] E :=
            fun y ↦ ‖y‖ ^ α • normRpowDerivRight Q (fun _ ↦ y)
          change iteratedFDeriv ℝ (k' + 1) (G₁ + G₂) 0 (Fin.init v) (v (Fin.last (k' + 1))) = 0
          rw [iteratedFDeriv_add_apply ih1.1.contDiffAt ih2.1.contDiffAt,
            ih1.2 hkpos, ih2.2 hkpos, add_zero]; simp

private noncomputable def constZeroMultilinear (s : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin s)) ℝ :=
  ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin s)) (1 : ℝ)

/-- For $k < \mu$, $y \mapsto \|y\|^\mu$ on `EuclideanSpace ℝ (Fin s)` is $C^k$ smooth. -/
theorem contDiff_norm_rpow {s : ℕ} {μ : ℝ} {k : ℕ} (hk : (k : ℝ) < μ) :
    ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ μ) := by
  simpa [constZeroMultilinear] using
    (contDiff_and_iteratedFDeriv_norm_rpow_aux k ℝ μ 0 (constZeroMultilinear s)
      (by simpa using hk)).1

/-- For $1 \le k < \mu$, the $k$-th Fréchet derivative of $y \mapsto \|y\|^\mu$ vanishes at $0$. -/
theorem iteratedFDeriv_norm_rpow_zero {s : ℕ} {μ : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk : (k : ℝ) < μ) :
    iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ μ) 0 = 0 := by
  simpa [constZeroMultilinear] using
    (contDiff_and_iteratedFDeriv_norm_rpow_aux k ℝ μ 0 (constZeroMultilinear s)
      (by simpa using hk)).2 hk1

end RadialNormRpow

private lemma finset_prod_mem_euclideanPolySubspace {s : ℕ} {ι : Type*} (u : Finset ι)
    {deg : ι → ℕ} {f : ι → EuclideanSpace ℝ (Fin s) → ℝ}
    (hf : ∀ i ∈ u, f i ∈ RadialBasis.euclideanPolySubspace s (deg i)) :
    (fun x ↦ ∏ i ∈ u, f i x) ∈ RadialBasis.euclideanPolySubspace s (∑ i ∈ u, deg i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using RadialBasis.const_mem_euclideanPolySubspace s 0 1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha,
      show (fun x ↦ ∏ i ∈ insert a u, f i x) = f a * fun x ↦ ∏ i ∈ u, f i x from
        funext fun x ↦ Finset.prod_insert ha]
    exact RadialBasis.mul_mem_euclideanPolySubspace (hf a (Finset.mem_insert_self a u))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every even power $y \mapsto \|y\|^{2p}$ lies in
`RadialBasis.euclideanPolySubspace s (2 * p)`. -/
theorem norm_rpow_even_mem_euclideanPolySubspace (s p : ℕ) :
    (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ ((2 * p : ℕ) : ℝ)) ∈
      RadialBasis.euclideanPolySubspace s (2 * p) := by
  have hsq : (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ 2) ∈
      RadialBasis.euclideanPolySubspace s 2 := by
    have hexpand : (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ 2) =
        ∑ j : Fin s, RadialBasis.euclideanMonomial s (Pi.single j 1) *
          RadialBasis.euclideanMonomial s (Pi.single j 1) := by
      ext y; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Finset.sum_apply, Real.norm_eq_abs, sq]
    rw [hexpand]
    refine (RadialBasis.euclideanPolySubspace s 2).sum_mem fun j _ ↦ ?_
    have hj : RadialBasis.euclideanMonomial s (Pi.single j 1) ∈
        RadialBasis.euclideanPolySubspace s 1 :=
      RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by classical simp [Pi.single_apply])
    simpa only [Nat.reduceAdd] using RadialBasis.mul_mem_euclideanPolySubspace hj hj
  rw [show (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ ((2 * p : ℕ) : ℝ)) =
      (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ 2) ^ p from
    funext fun y ↦ by rw [Real.rpow_natCast, Pi.pow_apply, pow_mul], mul_comm]
  induction p with
  | zero => rw [pow_zero, zero_mul]; exact RadialBasis.const_mem_euclideanPolySubspace s 0 1
  | succ p ih => rw [pow_succ, Nat.succ_mul]; exact RadialBasis.mul_mem_euclideanPolySubspace ih hsq

/-- Every even integer power $y \mapsto \|y\|^{2p}$ is $C^\infty$ smooth everywhere. -/
theorem contDiff_norm_rpow_even {s p : ℕ} :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ ((2 * p : ℕ) : ℝ)) :=
  RadialBasis.contDiff_of_mem_euclideanPolySubspace
    (norm_rpow_even_mem_euclideanPolySubspace s p) ∞

/-- Away from the origin, $z \mapsto \|z\|^\mu$ is $C^\infty$ smooth for $\mu \in \mathbb{R}$. -/
theorem contDiffAt_norm_rpow_of_ne_zero {s : ℕ} {μ : ℝ} {y : EuclideanSpace ℝ (Fin s)}
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin s) ↦ ‖z‖ ^ μ) y :=
  (contDiffAt_id.norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)

private lemma contDiff_prod_norm_rpow_div {s : ℕ} {α β : Type*} [Fintype α]
    (pts : β → EuclideanSpace ℝ (Fin s)) (S : α → Finset β) {μ : ℝ} {k : ℕ} (hk : (k : ℝ) < μ)
    (hden : ∀ x : EuclideanSpace ℝ (Fin s), ∑ l : α, ∏ m ∈ S l, ‖x - pts m‖ ^ μ ≠ 0)
    (A : Finset β) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin s) ↦
      (∏ m ∈ A, ‖x - pts m‖ ^ μ) / ∑ l : α, ∏ m ∈ S l, ‖x - pts m‖ ^ μ) := by
  have hprod : ∀ B : Finset β,
      ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin s) ↦ ∏ m ∈ B, ‖x - pts m‖ ^ μ) :=
    fun B ↦ contDiff_prod fun m _ ↦ (contDiff_norm_rpow hk).comp (contDiff_id.sub contDiff_const)
  exact (hprod A).div (ContDiff.sum fun l _ ↦ hprod (S l)) hden

private lemma prod_sub_norm_rpow_even_mem {s : ℕ} {β : Type*}
    (pts : β → EuclideanSpace ℝ (Fin s)) (A : Finset β) (p : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin s) ↦ ∏ m ∈ A, ‖x - pts m‖ ^ ((2 * p : ℕ) : ℝ)) ∈
      RadialBasis.euclideanPolySubspace s (2 * p * A.card) := by
  have hfac : ∀ m : β, (fun x : EuclideanSpace ℝ (Fin s) ↦ ‖x - pts m‖ ^ ((2 * p : ℕ) : ℝ)) ∈
      RadialBasis.euclideanPolySubspace s (2 * p) := fun m ↦ by
    simpa [sub_eq_add_neg] using RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace
      (norm_rpow_even_mem_euclideanPolySubspace s p) LinearMap.id (-pts m)
  rw [show 2 * p * A.card = ∑ _ ∈ A, (2 * p) by simp [Finset.sum_const, mul_comm]]
  exact finset_prod_mem_euclideanPolySubspace A fun m _ ↦ hfac m

/-! ### 2. Classical Shepard Weights and Operator -/

section ClassicalShepard

variable {s : ℕ} {ι : Type*} [Fintype ι]

/-- Classical Shepard weight $A_{\mu,i}(x)$ extended to nodes by $A_{\mu,i}(x_j) = \delta_{ij}$. -/
noncomputable def classicalWeight (nodes : ι → EuclideanSpace ℝ (Fin s)) (μ : ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  by classical
  exact if ∃ j, x = nodes j then (if x = nodes i then 1 else 0) else
    ‖x - nodes i‖ ^ (-μ) / ∑ k : ι, ‖x - nodes k‖ ^ (-μ)

/-- Definitional formula for `Shepard.classicalWeight`. -/
theorem classicalWeight_def (nodes : ι → EuclideanSpace ℝ (Fin s)) (μ : ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Fin s)) :
    classicalWeight nodes μ i x = (by classical
      exact if ∃ j, x = nodes j then (if x = nodes i then 1 else 0) else
        ‖x - nodes i‖ ^ (-μ) / ∑ k : ι, ‖x - nodes k‖ ^ (-μ)) := rfl

/-- Evaluation of `classicalWeight` at its own node $x_i$: $A_{\mu,i}(x_i) = 1$. -/
@[simp]
theorem classicalWeight_node_self (nodes : ι → EuclideanSpace ℝ (Fin s)) (μ : ℝ) (i : ι) :
    classicalWeight nodes μ i (nodes i) = 1 := by classical simp [classicalWeight_def]

/-- Evaluation of `classicalWeight` at a distinct node $x_j$ ($j \ne i$): $A_{\mu,i}(x_j) = 0$. -/
theorem classicalWeight_node_of_ne {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) (μ : ℝ) {i j : ι} (hij : j ≠ i) :
    classicalWeight nodes μ i (nodes j) = 0 := by
  classical
  have hne : nodes j ≠ nodes i := fun h ↦ hij (hnodes h)
  simp [classicalWeight_def, hne]

/-- Evaluation of `classicalWeight` at any node $x_j$ for injective nodes. -/
theorem classicalWeight_node {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) (μ : ℝ) (i j : ι) :
    classicalWeight nodes μ i (nodes j) = (by classical exact if j = i then 1 else 0) := by
  classical split_ifs with h
  · subst h; exact classicalWeight_node_self nodes μ j
  · exact classicalWeight_node_of_ne hnodes μ h

/-- Off-node formula for `classicalWeight`. -/
theorem classicalWeight_of_not_mem (nodes : ι → EuclideanSpace ℝ (Fin s)) (μ : ℝ) (i : ι)
    {x : EuclideanSpace ℝ (Fin s)} (hx : ∀ j, x ≠ nodes j) :
    classicalWeight nodes μ i x = ‖x - nodes i‖ ^ (-μ) / ∑ k : ι, ‖x - nodes k‖ ^ (-μ) := by
  classical have hne : ¬ ∃ j, x = nodes j := by rintro ⟨j, hj⟩; exact hx j hj
  simp [classicalWeight_def, hne]

/-- Classical Shepard interpolation operator $S_\mu[f](x) = \sum_i A_{\mu,i}(x) f(x_i)$. -/
noncomputable def classicalOp (nodes : ι → EuclideanSpace ℝ (Fin s)) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  ∑ i : ι, classicalWeight nodes μ i x * f (nodes i)

/-- Definitional formula for `Shepard.classicalOp`. -/
theorem classicalOp_def (nodes : ι → EuclideanSpace ℝ (Fin s)) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    classicalOp nodes μ f x = ∑ i : ι, classicalWeight nodes μ i x * f (nodes i) := rfl

/-- Nodal interpolation property of `classicalOp`: $S_\mu[f](x_j) = f(x_j)$. -/
theorem classicalOp_node {nodes : ι → EuclideanSpace ℝ (Fin s)} (hnodes : Function.Injective nodes)
    (μ : ℝ) (f : EuclideanSpace ℝ (Fin s) → ℝ) (j : ι) :
    classicalOp nodes μ f (nodes j) = f (nodes j) := by
  rw [classicalOp_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; rw [classicalWeight_node_of_ne hnodes μ hij.symm, zero_mul]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Nonnegativity of the classical Shepard weights: $A_{\mu,i}(x) \ge 0$. -/
theorem classicalWeight_nonneg (nodes : ι → EuclideanSpace ℝ (Fin s)) (μ : ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Fin s)) : 0 ≤ classicalWeight nodes μ i x := by
  classical rw [classicalWeight_def]; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- Partition of unity for classical Shepard weights: $\sum_i A_{\mu,i}(x) = 1$. -/
theorem sum_classicalWeight_eq_one [Nonempty ι] {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    ∑ i : ι, classicalWeight nodes μ i x = 1 := by
  classical by_cases hx : ∃ j, x = nodes j
  · obtain ⟨j, rfl⟩ := hx
    exact (Finset.sum_eq_single j (fun i _ hij ↦ classicalWeight_node_of_ne hnodes μ hij.symm)
      (fun h ↦ (h (Finset.mem_univ j)).elim)).trans (classicalWeight_node_self nodes μ j)
  · have hnx : ∀ j, x ≠ nodes j := fun j hj ↦ hx ⟨j, hj⟩
    simp_rw [classicalWeight_of_not_mem nodes μ _ hnx, ← Finset.sum_div]
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact div_self (lt_of_lt_of_le
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hnx j₀))) _)
      (Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (norm_nonneg (x - nodes k)) (-μ))
        (Finset.mem_univ j₀))).ne'

/-- Constant reproduction of the classical Shepard operator: $S_\mu[c](x) = c$. -/
theorem classicalOp_const [Nonempty ι] {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) (μ c : ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    classicalOp nodes μ (fun _ ↦ c) x = c := by
  rw [classicalOp_def, ← Finset.sum_mul, sum_classicalWeight_eq_one hnodes μ x, one_mul]

private lemma classicalWeight_eq_prod_div_sum_prod [DecidableEq ι]
    {nodes : ι → EuclideanSpace ℝ (Fin s)} (hnodes : Function.Injective nodes)
    {μ : ℝ} (hμ : 0 < μ) (i : ι) (x : EuclideanSpace ℝ (Fin s)) :
    classicalWeight nodes μ i x =
      (∏ k ∈ Finset.univ.erase i, ‖x - nodes k‖ ^ μ) /
        ∑ l : ι, ∏ k ∈ Finset.univ.erase l, ‖x - nodes k‖ ^ μ := by
  by_cases hx : ∃ j, x = nodes j
  · obtain ⟨j, rfl⟩ := hx
    have hzero : ∀ l : ι, l ≠ j → ∏ k ∈ Finset.univ.erase l, ‖nodes j - nodes k‖ ^ μ = 0 :=
      fun l hlj ↦ Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_univ j⟩)
        (by simp [Real.zero_rpow hμ.ne'])
    have hden : ∑ l : ι, ∏ k ∈ Finset.univ.erase l, ‖nodes j - nodes k‖ ^ μ =
        ∏ k ∈ Finset.univ.erase j, ‖nodes j - nodes k‖ ^ μ :=
      Finset.sum_eq_single j (fun l _ hlj ↦ hzero l hlj) (fun h ↦ (h (Finset.mem_univ j)).elim)
    have hjpos : 0 < ∏ k ∈ Finset.univ.erase j, ‖nodes j - nodes k‖ ^ μ :=
      Finset.prod_pos fun k hk ↦ Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 (hnodes h).symm)) μ
    rw [hden, classicalWeight_node hnodes μ i j]
    split_ifs with hij
    · subst hij; exact (div_self hjpos.ne').symm
    · rw [hzero i (Ne.symm hij), zero_div]
  · have hnx : ∀ j, x ≠ nodes j := fun j hj ↦ hx ⟨j, hj⟩
    rw [classicalWeight_of_not_mem nodes μ i hnx]
    let P : ℝ := ∏ k : ι, ‖x - nodes k‖ ^ μ
    have hPpos : 0 < P :=
      Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hnx k))) μ
    have hterm : ∀ l : ι,
        ∏ k ∈ Finset.univ.erase l, ‖x - nodes k‖ ^ μ = ‖x - nodes l‖ ^ (-μ) * P := fun l ↦ by
      have hl : 0 < ‖x - nodes l‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hnx l))
      have hmul : ‖x - nodes l‖ ^ μ * ∏ k ∈ Finset.univ.erase l, ‖x - nodes k‖ ^ μ = P :=
        Finset.mul_prod_erase Finset.univ (fun k ↦ ‖x - nodes k‖ ^ μ) (Finset.mem_univ l)
      rw [← hmul, ← mul_assoc, ← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hterm i]; simp_rw [hterm]; rw [← Finset.sum_mul, mul_div_mul_right _ _ hPpos.ne']

private lemma classicalWeight_denom_pos [DecidableEq ι] [Nonempty ι]
    {nodes : ι → EuclideanSpace ℝ (Fin s)} (hnodes : Function.Injective nodes)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    0 < ∑ l : ι, ∏ k ∈ Finset.univ.erase l, ‖x - nodes k‖ ^ μ := by
  have hsum_le : ∀ j₀ : ι, (0 < ∏ k ∈ Finset.univ.erase j₀, ‖x - nodes k‖ ^ μ) →
      0 < ∑ l : ι, ∏ k ∈ Finset.univ.erase l, ‖x - nodes k‖ ^ μ := fun j₀ hj₀ ↦
    lt_of_lt_of_le hj₀ (Finset.single_le_sum (f := fun l ↦ ∏ k ∈ Finset.univ.erase l,
      ‖x - nodes k‖ ^ μ) (fun l _ ↦ Finset.prod_nonneg fun k _ ↦
        Real.rpow_nonneg (norm_nonneg (x - nodes k)) μ) (Finset.mem_univ j₀))
  by_cases hx : ∃ j, x = nodes j
  · obtain ⟨j, rfl⟩ := hx
    exact hsum_le j (Finset.prod_pos fun k hk ↦ Real.rpow_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 (hnodes h).symm)) μ)
  · have hnx : ∀ j, x ≠ nodes j := fun j hj ↦ hx ⟨j, hj⟩
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact hsum_le j₀ (Finset.prod_pos fun k _ ↦
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hnx k))) μ)

private lemma contDiff_classicalWeight_of_lt {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : (k : ℝ) < μ)
    (i : ι) : ContDiff ℝ k (classicalWeight nodes μ i) := by
  classical
  have : Nonempty ι := ⟨i⟩
  rw [show classicalWeight nodes μ i = fun x ↦
      (∏ m ∈ Finset.univ.erase i, ‖x - nodes m‖ ^ μ) /
        ∑ l : ι, ∏ m ∈ Finset.univ.erase l, ‖x - nodes m‖ ^ μ from
    funext fun x ↦ classicalWeight_eq_prod_div_sum_prod hnodes hμ i x]
  exact contDiff_prod_norm_rpow_div nodes (fun l ↦ Finset.univ.erase l) hk
    (fun x ↦ (classicalWeight_denom_pos hnodes μ x).ne') (Finset.univ.erase i)

/-- For every $\mu > 0$, $A_{\mu,i}$ is $C^{\lceil\mu\rceil - 1}$ smooth on $\mathbb{R}^s$. -/
theorem contDiff_classicalWeight_regularityOrder {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {μ : ℝ} (hμ : 0 < μ) (i : ι) :
    ContDiff ℝ (regularityOrder μ : ℕ) (classicalWeight nodes μ i) :=
  contDiff_classicalWeight_of_lt hnodes hμ (regularityOrder_lt hμ) i

/-- Continuity of the classical Shepard weight $A_{\mu,i}$ for every $\mu > 0$. -/
theorem continuous_classicalWeight {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {μ : ℝ} (hμ : 0 < μ) (i : ι) :
    Continuous (classicalWeight nodes μ i) :=
  contDiff_zero.mp (contDiff_classicalWeight_of_lt hnodes hμ (by simpa using hμ) i)

/-- Nodal limit property: $\lim_{x \to x_j} A_{\mu,i}(x) = \delta_{ij}$ for $\mu > 0$. -/
theorem tendsto_classicalWeight_node {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {μ : ℝ} (hμ : 0 < μ) (i j : ι) :
    Tendsto (classicalWeight nodes μ i) (𝓝 (nodes j))
      (𝓝 (by classical exact if i = j then 1 else 0)) := by
  classical
  have hcont := (continuous_classicalWeight hnodes hμ i).continuousAt (x := nodes j)
  rw [ContinuousAt, classicalWeight_node hnodes μ i j] at hcont
  simpa [eq_comm] using hcont

/-- Continuity of the classical Shepard operator $S_\mu[f]$ for every $\mu > 0$ and any $f$. -/
theorem continuous_classicalOp {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {μ : ℝ} (hμ : 0 < μ)
    (f : EuclideanSpace ℝ (Fin s) → ℝ) : Continuous (classicalOp nodes μ f) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_classicalWeight hnodes hμ i).mul continuous_const

private lemma iteratedFDeriv_sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (c : E) :
    ∀ k : ℕ, ∀ x : E, iteratedFDeriv ℝ k (fun y ↦ f (y - c)) x = iteratedFDeriv ℝ k f (x - c)
  | 0, x => by ext v; simp
  | k + 1, x => by
    ext m; rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
      show iteratedFDeriv ℝ k (fun y ↦ f (y - c)) = fun y ↦ iteratedFDeriv ℝ k f (y - c) from
        funext (iteratedFDeriv_sub_const f c k),
      show (fun y : E ↦ iteratedFDeriv ℝ k f (y - c)) = fun y ↦ iteratedFDeriv ℝ k f (y + (-c))
        from funext fun y ↦ by simp [sub_eq_add_neg], fderiv_comp_add_right]
    simp [sub_eq_add_neg]

/-- Vanishing of higher Fréchet derivatives at nodes: for $\mu > 0$ and $1 \le k < \mu$,
$D^k A_{\mu,i}(x_j) = 0$. -/
theorem iteratedFDeriv_classicalWeight_node_eq_zero {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : (k : ℝ) < μ) (i j : ι) :
    iteratedFDeriv ℝ k (classicalWeight nodes μ i) (nodes j) = 0 := by
  classical
  have hvanish_ne : ∀ l : ι, l ≠ j →
      iteratedFDeriv ℝ k (classicalWeight nodes μ l) (nodes j) = 0 := fun l hlj ↦ by
    have : Nonempty ι := ⟨l⟩
    let g : EuclideanSpace ℝ (Fin s) → ℝ := fun x ↦ ‖x - nodes j‖ ^ μ
    let H : EuclideanSpace ℝ (Fin s) → ℝ := fun x ↦
      (∏ m ∈ (Finset.univ.erase l).erase j, ‖x - nodes m‖ ^ μ) /
        ∑ r : ι, ∏ m ∈ Finset.univ.erase r, ‖x - nodes m‖ ^ μ
    have hprod : classicalWeight nodes μ l = fun x ↦ g x * H x := funext fun x ↦ by
      rw [classicalWeight_eq_prod_div_sum_prod hnodes hμ l x,
        ← Finset.mul_prod_erase (Finset.univ.erase l) (fun m ↦ ‖x - nodes m‖ ^ μ)
          (Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_univ j⟩), mul_div_assoc]
    have hg_cd : ContDiff ℝ k g := (contDiff_norm_rpow hk).comp (contDiff_id.sub contDiff_const)
    have hH_cd : ContDiff ℝ k H :=
      contDiff_prod_norm_rpow_div nodes (fun r ↦ Finset.univ.erase r) hk
        (fun x ↦ (classicalWeight_denom_pos hnodes μ x).ne') ((Finset.univ.erase l).erase j)
    have hg_zero : ∀ m ≤ k, iteratedFDeriv ℝ m g (nodes j) = 0 := fun m hm ↦ by
      rcases eq_or_ne m 0 with rfl | hm1
      · ext v; simp [g, Real.zero_rpow hμ.ne']
      · rw [iteratedFDeriv_sub_const (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖ ^ μ) (nodes j) m
            (nodes j), sub_self]
        exact iteratedFDeriv_norm_rpow_zero (Nat.one_le_iff_ne_zero.mpr hm1)
          (lt_of_le_of_lt (by exact_mod_cast hm) hk)
    have hnorm := norm_iteratedFDeriv_mul_le hg_cd hH_cd (nodes j) (by exact_mod_cast le_rfl)
    have hsum0 : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) *
        ‖iteratedFDeriv ℝ m g (nodes j)‖ * ‖iteratedFDeriv ℝ (k - m) H (nodes j)‖ = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [hg_zero m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), norm_zero, mul_zero, zero_mul]
    rw [hprod]; exact norm_eq_zero.mp (le_antisymm (hnorm.trans_eq hsum0) (norm_nonneg _))
  rcases eq_or_ne i j with rfl | hij
  · have : Nonempty ι := ⟨i⟩
    let S : EuclideanSpace ℝ (Fin s) → ℝ :=
      fun x ↦ ∑ l ∈ Finset.univ.erase i, classicalWeight nodes μ l x
    have hsum1 : classicalWeight nodes μ i = (fun _ ↦ (1 : ℝ)) - S := funext fun x ↦ by
      have hs := sum_classicalWeight_eq_one hnodes μ x
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ classicalWeight nodes μ l x)
        (Finset.mem_univ i)] at hs
      simp only [Pi.sub_apply, S]; linarith
    have hcdS : ContDiff ℝ k S :=
      ContDiff.sum fun l _ ↦ contDiff_classicalWeight_of_lt hnodes hμ hk l
    have hSseq : S = ∑ l ∈ Finset.univ.erase i, classicalWeight nodes μ l := by ext x; simp [S]
    rw [hsum1, iteratedFDeriv_sub_apply contDiff_const.contDiffAt hcdS.contDiffAt,
      iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, zero_sub, hSseq,
      iteratedFDeriv_sum_apply fun l _ ↦
        (contDiff_classicalWeight_of_lt hnodes hμ hk l).contDiffAt,
      Finset.sum_eq_zero fun l hl ↦ hvanish_ne l (Finset.mem_erase.mp hl).1, neg_zero]
  · exact hvanish_ne i hij

/-- Vanishing of coordinate derivatives at nodes: for $\mu > 0$ and $1 \le |\alpha| < \mu$,
`TauCeti.coordinateDeriv α (classicalWeight nodes μ i) (nodes j) = 0`. -/
theorem coordinateDeriv_classicalWeight_node_eq_zero {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {μ : ℝ} (hμ : 0 < μ) (α : List (Fin s))
    (hα1 : 1 ≤ α.length) (hα : (α.length : ℝ) < μ) (i j : ι) :
    TauCeti.coordinateDeriv α (classicalWeight nodes μ i) (nodes j) = 0 := by
  rw [TauCeti.coordinateDeriv_eq_iteratedFDeriv α (contDiff_classicalWeight_of_lt hnodes hμ hα i),
    iteratedFDeriv_classicalWeight_node_eq_zero hnodes hμ hα1 hα i j]; simp

/-- $C^{\lfloor\mu\rfloor}$ regularity of classical Shepard weights for non-integer $\mu > 1$. -/
theorem contDiff_classicalWeight_of_not_nat {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {μ : ℝ} (hμ : 1 < μ) (hnot : ∀ n : ℕ, μ ≠ n) (i : ι) :
    ContDiff ℝ (Nat.floor μ : ℕ) (classicalWeight nodes μ i) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  rw [← regularityOrder_of_not_nat hμ0 hnot]
  exact contDiff_classicalWeight_regularityOrder hnodes hμ0 i

/-- $C^{n - 1}$ regularity of classical Shepard weights for integers $n \ge 1$ (including odd
integers $\mu = n > 1$). -/
theorem contDiff_classicalWeight_natCast {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {n : ℕ} (hn : 1 ≤ n) (i : ι) :
    ContDiff ℝ ((n - 1 : ℕ) : ℕ∞) (classicalWeight nodes (n : ℝ) i) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [← regularityOrder_natCast n]
  exact contDiff_classicalWeight_regularityOrder hnodes hn0 i

/-- For $\mu = 2p$ ($p \ge 1$) and nonempty injective nodes, $A_{2p, i} = P / Q$ with
$P, Q \in \Pi_{2p(|\iota| - 1)}(\mathbb{R}^s)$ and $Q(x) > 0$ everywhere. -/
theorem classicalWeight_even_rational {p : ℕ} (hp : 1 ≤ p) [Nonempty ι]
    {nodes : ι → EuclideanSpace ℝ (Fin s)} (hnodes : Function.Injective nodes) (i : ι) :
    ∃ P ∈ RadialBasis.euclideanPolySubspace s (2 * p * (Fintype.card ι - 1)),
      ∃ Q ∈ RadialBasis.euclideanPolySubspace s (2 * p * (Fintype.card ι - 1)),
        (∀ x, 0 < Q x) ∧ (∀ x, classicalWeight nodes ((2 * p : ℕ) : ℝ) i x = P x / Q x) := by
  classical
  have hμ : (0 : ℝ) < ((2 * p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hp
  have hprod_mem : ∀ l : ι, (fun x : EuclideanSpace ℝ (Fin s) ↦
      ∏ k ∈ Finset.univ.erase l, ‖x - nodes k‖ ^ ((2 * p : ℕ) : ℝ)) ∈
        RadialBasis.euclideanPolySubspace s (2 * p * (Fintype.card ι - 1)) := fun l ↦ by
    have hcard : (Finset.univ.erase l).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ]
    simpa [hcard] using prod_sub_norm_rpow_even_mem nodes (Finset.univ.erase l) p
  refine ⟨_, hprod_mem i, fun x ↦ ∑ l : ι, ∏ k ∈ Finset.univ.erase l,
      ‖x - nodes k‖ ^ ((2 * p : ℕ) : ℝ), ?_,
    fun x ↦ classicalWeight_denom_pos hnodes _ x,
    fun x ↦ classicalWeight_eq_prod_div_sum_prod hnodes hμ i x⟩
  rw [show (fun x ↦ ∑ l : ι, ∏ k ∈ Finset.univ.erase l, ‖x - nodes k‖ ^ ((2 * p : ℕ) : ℝ)) =
      ∑ l : ι, fun x ↦ ∏ k ∈ Finset.univ.erase l, ‖x - nodes k‖ ^ ((2 * p : ℕ) : ℝ) from
    funext fun x ↦ by simp [Finset.sum_apply]]
  exact Submodule.sum_mem _ fun l _ ↦ hprod_mem l

/-- For $\mu = 2p$ ($p \ge 1$), the classical Shepard weight $A_{2p, i}$ is $C^\infty$ smooth. -/
theorem contDiff_classicalWeight_even {p : ℕ} (hp : 1 ≤ p) {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) (i : ι) :
    ContDiff ℝ ∞ (classicalWeight nodes ((2 * p : ℕ) : ℝ) i) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨P, hP, Q, hQ, hQpos, heq⟩ := classicalWeight_even_rational hp hnodes i
  rw [show classicalWeight nodes ((2 * p : ℕ) : ℝ) i = fun x ↦ P x / Q x from funext heq]
  exact (RadialBasis.contDiff_of_mem_euclideanPolySubspace hP ∞).div
    (RadialBasis.contDiff_of_mem_euclideanPolySubspace hQ ∞) fun x ↦ (hQpos x).ne'

/-- Sharpness for $0 < \mu \le 1$: when $s \ge 1$ and $|\iota| \ge 2$, $A_{\mu,j}$ is not
differentiable at $x_j$ (cusp for $\mu < 1$, corner for $\mu = 1$). -/
theorem not_differentiableAt_classicalWeight_of_le_one (hs : 1 ≤ s) [Nontrivial ι]
    {nodes : ι → EuclideanSpace ℝ (Fin s)} (hnodes : Function.Injective nodes)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (j : ι) :
    ¬ DifferentiableAt ℝ (classicalWeight nodes μ j) (nodes j) := by
  classical
  intro hd
  let u : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single ⟨0, hs⟩ (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  let f : ℝ → ℝ := fun t ↦ classicalWeight nodes μ j (nodes j + t • u)
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ nodes j + t • u) 0 :=
    (differentiableAt_const (nodes j)).add (differentiableAt_id.smul_const u)
  have hdf : DifferentiableAt ℝ f 0 := by
    change DifferentiableAt ℝ (classicalWeight nodes μ j ∘ fun t : ℝ ↦ nodes j + t • u) 0
    exact (by simpa using hd :
      DifferentiableAt ℝ (classicalWeight nodes μ j) (nodes j + (0 : ℝ) • u)).comp (0 : ℝ) hline
  have hslope : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hdf.hasDerivAt
  have hf0 : f 0 = 1 := by simp [f]
  let g : ℝ → ℝ := fun t ↦
    (∑ l ∈ Finset.univ.erase j, ∏ k ∈ (Finset.univ.erase l).erase j,
      ‖nodes j + t • u - nodes k‖ ^ μ) /
      ∑ l : ι, ∏ k ∈ Finset.univ.erase l, ‖nodes j + t • u - nodes k‖ ^ μ
  have hrel : ∀ t : ℝ, 1 - f t = |t| ^ μ * g t := fun t ↦ by
    have hsum1 := sum_classicalWeight_eq_one hnodes μ (nodes j + t • u)
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ classicalWeight nodes μ l (nodes j + t • u))
      (Finset.mem_univ j)] at hsum1
    have hsub : 1 - f t = ∑ l ∈ Finset.univ.erase j, classicalWeight nodes μ l (nodes j + t • u) :=
      by dsimp [f]; linarith
    rw [hsub]
    simp_rw [classicalWeight_eq_prod_div_sum_prod hnodes hμ0 _ (nodes j + t • u), ← Finset.sum_div]
    have hnum : ∑ l ∈ Finset.univ.erase j,
        ∏ k ∈ Finset.univ.erase l, ‖nodes j + t • u - nodes k‖ ^ μ =
        |t| ^ μ * ∑ l ∈ Finset.univ.erase j,
          ∏ k ∈ (Finset.univ.erase l).erase j, ‖nodes j + t • u - nodes k‖ ^ μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← Finset.mul_prod_erase (Finset.univ.erase l)
        (fun k ↦ ‖nodes j + t • u - nodes k‖ ^ μ)
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1.symm, Finset.mem_univ j⟩),
        show ‖nodes j + t • u - nodes j‖ = |t| by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu, mul_one]]
    rw [hnum, mul_div_assoc]
  have hterm : ∀ k : ι, Continuous (fun t : ℝ ↦ ‖nodes j + t • u - nodes k‖ ^ μ) := fun k ↦
    ((continuous_const.add (continuous_id.smul continuous_const)).sub
      continuous_const).norm.rpow_const fun _ ↦ Or.inr hμ0.le
  have hden0 : 0 < ∑ l : ι, ∏ k ∈ Finset.univ.erase l,
      ‖nodes j + (0 : ℝ) • u - nodes k‖ ^ μ := by
    simpa using classicalWeight_denom_pos hnodes μ (nodes j)
  have hg_cont : ContinuousAt g 0 :=
    (continuous_finsetSum _ fun _ _ ↦ continuous_finsetProd _ fun k _ ↦ hterm k).continuousAt.div
      (continuous_finsetSum _ fun _ _ ↦ continuous_finsetProd _ fun k _ ↦ hterm k).continuousAt
      hden0.ne'
  have hg0 : 0 < g 0 := by
    obtain ⟨l₀, hl₀⟩ := exists_ne j
    have hl0_pos : 0 < ∏ k ∈ (Finset.univ.erase l₀).erase j, ‖nodes j - nodes k‖ ^ μ :=
      Finset.prod_pos fun k hk ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
        fun h ↦ (Finset.mem_erase.mp hk).1 (hnodes h).symm)) μ
    exact div_pos (by simpa using lt_of_lt_of_le hl0_pos (Finset.single_le_sum (f := fun l ↦
      ∏ k ∈ (Finset.univ.erase l).erase j, ‖nodes j - nodes k‖ ^ μ) (fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.mem_erase.mpr ⟨hl₀, Finset.mem_univ l₀⟩))) hden0
  rcases lt_or_eq_of_le hμ1 with hμlt | rfl
  · have hslope_pos : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) atBot := by
      have hmul := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hμlt)).atTop_mul_pos hg0
        (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)
      refine (tendsto_neg_atTop_atBot.comp hmul).congr'
        (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      have hft : f t - f 0 = -(t ^ μ * g t) := by
        have hr := hrel t; rw [abs_of_pos ht] at hr; linarith [hf0]
      simp only [Function.comp_apply, hft, neg_div]
      rw [Real.rpow_sub_one ht.ne']; ring
    exact not_tendsto_nhds_of_tendsto_atBot hslope_pos (deriv f 0)
      (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht))
  · have hpos : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 (-g 0)) :=
      (hg_cont.tendsto.neg.mono_left nhdsWithin_le_nhds).congr'
        (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
          have hr := hrel t; rw [abs_of_pos ht, Real.rpow_one] at hr
          have hft : f t - f 0 = -(t * g t) := by linarith [hf0]
          change -g t = (f t - f 0) / t; rw [hft, neg_div, mul_div_cancel_left₀ _ ht.ne'])
    have hneg : Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[<] 0) (𝓝 (g 0)) :=
      (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Eventually.mono self_mem_nhdsWithin fun t (ht : t < 0) ↦ by
          have hr := hrel t; rw [abs_of_neg ht, Real.rpow_one] at hr
          have hft : f t - f 0 = t * g t := by linarith [hf0]
          change g t = (f t - f 0) / t; rw [hft, mul_div_cancel_left₀ _ ht.ne])
    linarith [tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht))
      hpos, tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)) hneg]

/-- Continuity and non-differentiability ($C^0$ with cusp/corner) for $0 < \mu \le 1$. -/
theorem continuous_classicalWeight_of_le_one (hs : 1 ≤ s) [Nontrivial ι]
    {nodes : ι → EuclideanSpace ℝ (Fin s)} (hnodes : Function.Injective nodes)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (j : ι) :
    Continuous (classicalWeight nodes μ j) ∧
      ¬ DifferentiableAt ℝ (classicalWeight nodes μ j) (nodes j) :=
  ⟨continuous_classicalWeight hnodes hμ0 j,
    not_differentiableAt_classicalWeight_of_le_one hs hnodes hμ0 hμ1 j⟩

end ClassicalShepard

/-! ### 3. Franke--Nielson Compact Shepard Weights -/

section FrankeNielson

variable {s : ℕ} {ι : Type*} [Fintype ι]

/-- Unnormalized Franke--Nielson radial weight $\max(\|x - y\|^{-1} - R^{-1}, 0)^\mu$. -/
noncomputable def frankeNielsonUnnorm (y : EuclideanSpace ℝ (Fin s)) (R μ : ℝ)
    (x : EuclideanSpace ℝ (Fin s)) : ℝ := (max (‖x - y‖⁻¹ - R⁻¹) 0) ^ μ

/-- Definitional formula for `Shepard.frankeNielsonUnnorm`. -/
theorem frankeNielsonUnnorm_def (y : EuclideanSpace ℝ (Fin s)) (R μ : ℝ)
    (x : EuclideanSpace ℝ (Fin s)) :
    frankeNielsonUnnorm y R μ x = (max (‖x - y‖⁻¹ - R⁻¹) 0) ^ μ := rfl

/-- Franke--Nielson compactly supported Shepard weight $\widetilde{A}_{\mu,i}(x)$ extended to
nodes by $\widetilde{A}_{\mu,i}(x_j) = \delta_{ij}$. -/
noncomputable def frankeNielsonWeight (nodes : ι → EuclideanSpace ℝ (Fin s)) (R : ι → ℝ)
    (μ : ℝ) (i : ι) (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  by classical
  exact if ∃ j, x = nodes j then (if x = nodes i then 1 else 0) else
    frankeNielsonUnnorm (nodes i) (R i) μ x /
      ∑ k : ι, frankeNielsonUnnorm (nodes k) (R k) μ x

/-- Definitional formula for `Shepard.frankeNielsonWeight`. -/
theorem frankeNielsonWeight_def (nodes : ι → EuclideanSpace ℝ (Fin s)) (R : ι → ℝ) (μ : ℝ)
    (i : ι) (x : EuclideanSpace ℝ (Fin s)) :
    frankeNielsonWeight nodes R μ i x = (by classical
      exact if ∃ j, x = nodes j then (if x = nodes i then 1 else 0) else
        frankeNielsonUnnorm (nodes i) (R i) μ x /
          ∑ k : ι, frankeNielsonUnnorm (nodes k) (R k) μ x) := rfl

/-- Evaluation of `frankeNielsonWeight` at its own node $x_i$: $\widetilde{A}_{\mu,i}(x_i) = 1$. -/
@[simp]
theorem frankeNielsonWeight_node_self (nodes : ι → EuclideanSpace ℝ (Fin s)) (R : ι → ℝ)
    (μ : ℝ) (i : ι) : frankeNielsonWeight nodes R μ i (nodes i) = 1 := by
  classical simp [frankeNielsonWeight_def]

/-- Evaluation of `frankeNielsonWeight` at a distinct node $x_j$ ($j \ne i$). -/
theorem frankeNielsonWeight_node_of_ne {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) (R : ι → ℝ) (μ : ℝ) {i j : ι} (hij : j ≠ i) :
    frankeNielsonWeight nodes R μ i (nodes j) = 0 := by
  classical
  have hne : nodes j ≠ nodes i := fun h ↦ hij (hnodes h)
  simp [frankeNielsonWeight_def, hne]

/-- Off-node formula for `frankeNielsonWeight`. -/
theorem frankeNielsonWeight_of_not_mem (nodes : ι → EuclideanSpace ℝ (Fin s)) (R : ι → ℝ)
    (μ : ℝ) (i : ι) {x : EuclideanSpace ℝ (Fin s)} (hx : ∀ j, x ≠ nodes j) :
    frankeNielsonWeight nodes R μ i x =
      frankeNielsonUnnorm (nodes i) (R i) μ x /
        ∑ k : ι, frankeNielsonUnnorm (nodes k) (R k) μ x := by
  classical have hne : ¬ ∃ j, x = nodes j := by rintro ⟨j, hj⟩; exact hx j hj
  simp [frankeNielsonWeight_def, hne]

/-- Nonnegativity of Franke--Nielson compact Shepard weights: $\widetilde{A}_{\mu,i}(x) \ge 0$. -/
theorem frankeNielsonWeight_nonneg (nodes : ι → EuclideanSpace ℝ (Fin s)) (R : ι → ℝ)
    (μ : ℝ) (i : ι) (x : EuclideanSpace ℝ (Fin s)) :
    0 ≤ frankeNielsonWeight nodes R μ i x := by
  classical rw [frankeNielsonWeight_def]; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (Real.rpow_nonneg (le_max_right _ 0) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (le_max_right _ 0) _)

/-- Partition of unity for Franke--Nielson weights on $\bigcup_k B(x_k, R_k)$. -/
theorem sum_frankeNielsonWeight_eq_one {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) (R : ι → ℝ) (μ : ℝ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∈ ⋃ k : ι, Metric.ball (nodes k) (R k)) :
    ∑ i : ι, frankeNielsonWeight nodes R μ i x = 1 := by
  classical by_cases hmem : ∃ j, x = nodes j
  · obtain ⟨j, rfl⟩ := hmem
    refine (Finset.sum_eq_single j
      (fun i _ hij ↦ frankeNielsonWeight_node_of_ne hnodes R μ hij.symm)
      (fun h ↦ (h (Finset.mem_univ j)).elim)).trans (frankeNielsonWeight_node_self nodes R μ j)
  · have hnx : ∀ j, x ≠ nodes j := fun j hj ↦ hmem ⟨j, hj⟩
    simp_rw [frankeNielsonWeight_of_not_mem nodes R μ _ hnx, ← Finset.sum_div]
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx; rw [Metric.mem_ball, dist_eq_norm] at hk₀
    have hk₀_pos : 0 < frankeNielsonUnnorm (nodes k₀) (R k₀) μ x :=
      Real.rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.mpr (inv_strictAnti₀
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hnx k₀))) hk₀))) μ
    exact div_self (lt_of_lt_of_le hk₀_pos (Finset.single_le_sum (fun k _ ↦
      Real.rpow_nonneg (le_max_right (‖x - nodes k‖⁻¹ - (R k)⁻¹) 0) μ)
      (Finset.mem_univ k₀))).ne'

/-- Continuity of $\widetilde{A}_{\mu,i}$ at node $x_j$ when $R_j > 0$ and $\mu > 0$. -/
theorem tendsto_frankeNielsonWeight_node {nodes : ι → EuclideanSpace ℝ (Fin s)}
    (hnodes : Function.Injective nodes) {R : ι → ℝ} (hRj : ∀ j, 0 < R j) {μ : ℝ}
    (hμ : 0 < μ) (i j : ι) :
    Tendsto (frankeNielsonWeight nodes R μ i) (𝓝 (nodes j))
      (𝓝 (by classical exact if i = j then 1 else 0)) := by
  classical
  let g : ι → EuclideanSpace ℝ (Fin s) → ℝ := fun l x ↦
    if l = j then (1 - ‖x - nodes j‖ / R j) ^ μ else
      ‖x - nodes j‖ ^ μ * frankeNielsonUnnorm (nodes l) (R l) μ x
  have hg_lim : ∀ l : ι, Tendsto (g l) (𝓝 (nodes j)) (𝓝 (if l = j then 1 else 0)) := fun l ↦ by
    rcases eq_or_ne l j with rfl | hlj
    · have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin s) ↦
          (1 - ‖x - nodes l‖ / R l) ^ μ) (nodes l) :=
        ((continuous_const.sub ((continuous_norm.comp
          (continuous_id.sub continuous_const)).div_const (R l))).rpow_const
            fun _ ↦ Or.inr hμ.le).continuousAt
      simpa [g, Real.one_rpow] using hcont.tendsto
    · have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin s) ↦
          ‖x - nodes j‖ ^ μ * frankeNielsonUnnorm (nodes l) (R l) μ x) (nodes j) := by
        refine ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
          (fun _ ↦ Or.inr hμ.le)).continuousAt.mul ?_
        have hne : ‖nodes j - nodes l‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hlj.symm (hnodes h))
        exact ((((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.inv₀
          hne).sub continuousAt_const).max continuousAt_const).rpow_const (Or.inr hμ.le)
      simpa [g, hlj, Real.zero_rpow hμ.ne'] using hcont.tendsto
  have hden_lim : Tendsto (fun x ↦ ∑ l : ι, g l x) (𝓝 (nodes j)) (𝓝 1) := by
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
      tendsto_finsetSum Finset.univ fun l _ ↦ hg_lim l
  have hratio : Tendsto (fun x ↦ g i x / ∑ l : ι, g l x) (𝓝 (nodes j))
      (𝓝 (if i = j then 1 else 0)) := by
    convert (hg_lim i).div hden_lim one_ne_zero using 1; simp
  refine hratio.congr' ?_
  have hne_others : ∀ᶠ x in 𝓝 (nodes j), ∀ l : ι, l ≠ j → x ≠ nodes l :=
    eventually_all.mpr fun l ↦ if hlj : l = j then Eventually.of_forall fun _ h ↦ (h hlj).elim
      else Eventually.mono (isOpen_ne.mem_nhds (fun h ↦ hlj (hnodes h).symm)) fun x hx _ ↦ hx
  filter_upwards [Metric.ball_mem_nhds (nodes j) (hRj j), hne_others] with x hbx hnx
  rcases eq_or_ne x (nodes j) with rfl | hxj
  · have hval : ∀ l : ι, g l (nodes j) = if l = j then 1 else 0 := fun l ↦ by
      split_ifs with hlj <;> simp [g, hlj, Real.one_rpow, Real.zero_rpow hμ.ne']
    simp_rw [hval, Finset.sum_ite_eq', Finset.mem_univ, ite_true, div_one]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, frankeNielsonWeight_node_of_ne hnodes R μ hij.symm]
  · rw [frankeNielsonWeight_of_not_mem nodes R μ i fun l ↦
      if hlj : l = j then hlj ▸ hxj else hnx l hlj]
    have hnorm_pos : 0 < ‖x - nodes j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxj)
    have hnorm_lt : ‖x - nodes j‖ < R j := by simpa [Metric.mem_ball, dist_eq_norm] using hbx
    have hj_eq : (1 - ‖x - nodes j‖ / R j) ^ μ =
        ‖x - nodes j‖ ^ μ * frankeNielsonUnnorm (nodes j) (R j) μ x := by
      have hpos_diff : 0 < ‖x - nodes j‖⁻¹ - (R j)⁻¹ :=
        sub_pos.mpr (inv_strictAnti₀ hnorm_pos hnorm_lt)
      rw [frankeNielsonUnnorm_def, max_eq_left hpos_diff.le,
        ← Real.mul_rpow hnorm_pos.le hpos_diff.le]
      congr 1; field_simp [hnorm_pos.ne', (hRj j).ne']
    have hg_eq : ∀ l : ι, g l x = ‖x - nodes j‖ ^ μ * frankeNielsonUnnorm (nodes l) (R l) μ x :=
      fun l ↦ if hlj : l = j then by subst hlj; simpa [g] using hj_eq else by simp [g, hlj]
    simp_rw [hg_eq, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hnorm_pos μ).ne']

end FrankeNielson

/-! ### 4. Multinode Shepard Weights and Operator -/

section MultinodeShepard

variable {s : ℕ} {κ : Type*}

/-- Limiting unnormalized multinode weight at a node $x_0$: $\prod_{y \in \tau_j \setminus \{x_0\}}
\|x_0 - y\|^{-\mu}$ if $x_0 \in \tau_j$, and $0$ otherwise. -/
noncomputable def multinodeNodeLimitWeight (τ : κ → Finset (EuclideanSpace ℝ (Fin s)))
    (μ : ℝ) (j : κ) (x₀ : EuclideanSpace ℝ (Fin s)) : ℝ :=
  by classical exact if x₀ ∈ τ j then ∏ y ∈ (τ j).erase x₀, ‖x₀ - y‖ ^ (-μ) else 0

/-- Definitional formula for `Shepard.multinodeNodeLimitWeight`. -/
theorem multinodeNodeLimitWeight_def (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (μ : ℝ)
    (j : κ) (x₀ : EuclideanSpace ℝ (Fin s)) :
    multinodeNodeLimitWeight τ μ j x₀ = (by classical
      exact if x₀ ∈ τ j then ∏ y ∈ (τ j).erase x₀, ‖x₀ - y‖ ^ (-μ) else 0) := rfl

/-- Evaluation of `multinodeNodeLimitWeight` when $x_0 \notin \tau_j$. -/
@[simp]
theorem multinodeNodeLimitWeight_of_not_mem {τ : κ → Finset (EuclideanSpace ℝ (Fin s))}
    {μ : ℝ} {j : κ} {x₀ : EuclideanSpace ℝ (Fin s)} (hx : x₀ ∉ τ j) :
    multinodeNodeLimitWeight τ μ j x₀ = 0 := by
  classical simp [multinodeNodeLimitWeight_def, hx]

variable [Fintype κ]

/-- Multinode Shepard weight $W_{\mu,j}(x)$ extended continuously to $X$. -/
noncomputable def multinodeWeight (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (μ : ℝ) (j : κ)
    (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  if x ∈ X then multinodeNodeLimitWeight τ μ j x / ∑ k : κ, multinodeNodeLimitWeight τ μ k x
  else (∏ y ∈ τ j, ‖x - y‖ ^ (-μ)) / ∑ k : κ, ∏ y ∈ τ k, ‖x - y‖ ^ (-μ)

/-- Definitional formula for `Shepard.multinodeWeight`. -/
theorem multinodeWeight_def (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (μ : ℝ) (j : κ)
    (x : EuclideanSpace ℝ (Fin s)) :
    multinodeWeight X τ μ j x =
      if x ∈ X then multinodeNodeLimitWeight τ μ j x / ∑ k : κ, multinodeNodeLimitWeight τ μ k x
      else (∏ y ∈ τ j, ‖x - y‖ ^ (-μ)) / ∑ k : κ, ∏ y ∈ τ k, ‖x - y‖ ^ (-μ) := rfl

/-- Off-node formula for `multinodeWeight`. -/
theorem multinodeWeight_of_not_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (μ : ℝ) (j : κ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) :
    multinodeWeight X τ μ j x =
      (∏ y ∈ τ j, ‖x - y‖ ^ (-μ)) / ∑ k : κ, ∏ y ∈ τ k, ‖x - y‖ ^ (-μ) := by
  simp [multinodeWeight_def, hx]

/-- Nonnegativity of the multinode Shepard weights: $W_{\mu,j}(x) \ge 0$. -/
theorem multinodeWeight_nonneg (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (μ : ℝ) (j : κ)
    (x : EuclideanSpace ℝ (Fin s)) : 0 ≤ multinodeWeight X τ μ j x := by
  have hlim : ∀ k : κ, 0 ≤ multinodeNodeLimitWeight τ μ k x := fun k ↦ by
    classical rw [multinodeNodeLimitWeight_def]; split_ifs
    · exact Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  rw [multinodeWeight_def]; split_ifs
  · exact div_nonneg (hlim j) (Finset.sum_nonneg fun k _ ↦ hlim k)
  · exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

private lemma multinodeWeight_eq_prod_div_sum_prod {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X) {μ : ℝ} (hμ : 0 < μ)
    (j : κ) (x : EuclideanSpace ℝ (Fin s)) :
    multinodeWeight X τ μ j x =
      (∏ z ∈ X \ τ j, ‖x - z‖ ^ μ) / ∑ k : κ, ∏ z ∈ X \ τ k, ‖x - z‖ ^ μ := by
  have hcancel : ∀ (U V : Finset (EuclideanSpace ℝ (Fin s))), U ⊆ V → (∀ z ∈ V, z ≠ x) →
      (∏ z ∈ V, ‖x - z‖ ^ μ) * (∏ y ∈ U, ‖x - y‖ ^ (-μ)) = ∏ z ∈ V \ U, ‖x - z‖ ^ μ := by
    intro U V hUV hne
    have hsplit : (∏ y ∈ U, ‖x - y‖ ^ μ) * ∏ z ∈ V \ U, ‖x - z‖ ^ μ = ∏ z ∈ V, ‖x - z‖ ^ μ := by
      rw [mul_comm]; exact Finset.prod_sdiff hUV
    have hinv : (∏ y ∈ U, ‖x - y‖ ^ μ) * ∏ y ∈ U, ‖x - y‖ ^ (-μ) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun y hy ↦ by
        rw [← Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr (hne y (hUV hy)).symm)),
          add_neg_cancel, Real.rpow_zero]
    calc (∏ z ∈ V, ‖x - z‖ ^ μ) * ∏ y ∈ U, ‖x - y‖ ^ (-μ)
        = ((∏ y ∈ U, ‖x - y‖ ^ μ) * ∏ y ∈ U, ‖x - y‖ ^ (-μ)) * ∏ z ∈ V \ U, ‖x - z‖ ^ μ := by
          rw [← hsplit]; ring
      _ = ∏ z ∈ V \ U, ‖x - z‖ ^ μ := by rw [hinv, one_mul]
  by_cases hx : x ∈ X
  · let C : ℝ := ∏ z ∈ X.erase x, ‖x - z‖ ^ μ
    have hCpos : 0 < C := Finset.prod_pos fun z hz ↦
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm)) μ
    have hterm : ∀ k : κ, C * multinodeNodeLimitWeight τ μ k x = ∏ z ∈ X \ τ k, ‖x - z‖ ^ μ := by
      intro k; by_cases hxk : x ∈ τ k
      · rw [multinodeNodeLimitWeight_def]; simp only [hxk, ite_true]
        have hsdiff : (X.erase x) \ (τ k).erase x = X \ τ k := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
          have : z = x → z ∈ τ k := fun h ↦ h ▸ hxk; tauto
        rw [← hsdiff]
        exact hcancel ((τ k).erase x) (X.erase x) (Finset.erase_subset_erase x (hsub k))
          fun z hz ↦ (Finset.mem_erase.mp hz).1
      · rw [multinodeNodeLimitWeight_of_not_mem hxk, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hx, hxk⟩)
          (by simp [Real.zero_rpow hμ.ne'])).symm
    simp only [multinodeWeight_def, hx, ite_true]
    rw [← hterm j]; simp_rw [← hterm]; rw [← Finset.mul_sum, mul_div_mul_left _ _ hCpos.ne']
  · rw [multinodeWeight_of_not_mem τ μ j hx]
    let P : ℝ := ∏ z ∈ X, ‖x - z‖ ^ μ
    have hPpos : 0 < P := Finset.prod_pos fun z hz ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr fun h ↦ by subst h; exact hx hz)) μ
    have hterm : ∀ k : κ, P * (∏ y ∈ τ k, ‖x - y‖ ^ (-μ)) = ∏ z ∈ X \ τ k, ‖x - z‖ ^ μ :=
      fun k ↦ hcancel (τ k) X (hsub k) fun z hz hzx ↦ hx (hzx ▸ hz)
    rw [← hterm j]; simp_rw [← hterm]; rw [← Finset.mul_sum, mul_div_mul_left _ _ hPpos.ne']

private lemma multinodeWeight_denom_pos {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : ∀ x ∈ X, ∃ j, x ∈ τ j)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    0 < ∑ k : κ, ∏ z ∈ X \ τ k, ‖x - z‖ ^ μ := by
  have hsum_le : ∀ k₀ : κ, (0 < ∏ z ∈ X \ τ k₀, ‖x - z‖ ^ μ) →
      0 < ∑ k : κ, ∏ z ∈ X \ τ k, ‖x - z‖ ^ μ := fun k₀ hk₀ ↦
    lt_of_lt_of_le hk₀ (Finset.single_le_sum (f := fun k ↦ ∏ z ∈ X \ τ k, ‖x - z‖ ^ μ)
      (fun k _ ↦ Finset.prod_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg (x - z)) μ)
      (Finset.mem_univ k₀))
  by_cases hx : x ∈ X
  · obtain ⟨k₀, hk₀⟩ := hcov x hx
    exact hsum_le k₀ (Finset.prod_pos fun z hz ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr fun h ↦ by subst h; exact (Finset.mem_sdiff.mp hz).2 hk₀)) μ)
  · obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨k₀, _⟩ := hcov x₀ hx₀
    exact hsum_le k₀ (Finset.prod_pos fun z hz ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr fun h ↦ by subst h; exact hx (Finset.mem_sdiff.mp hz).1)) μ)

/-- Partition of unity for multinode Shepard weights: $\sum_{j \in \kappa} W_{\mu,j}(x) = 1$. -/
theorem sum_multinodeWeight_eq_one {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ j, x ∈ τ j) {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin s)) :
    ∑ j : κ, multinodeWeight X τ μ j x = 1 := by
  simp_rw [multinodeWeight_eq_prod_div_sum_prod hsub hμ _ x, ← Finset.sum_div]
  exact div_self (multinodeWeight_denom_pos hX hcov μ x).ne'

private lemma contDiff_multinodeWeight_of_lt {X : Finset (EuclideanSpace ℝ (Fin s))}
    (hX : X.Nonempty) {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ j, x ∈ τ j) {μ : ℝ} (hμ : 0 < μ) {m : ℕ} (hm : (m : ℝ) < μ) (j : κ) :
    ContDiff ℝ m (multinodeWeight X τ μ j) := by
  rw [show multinodeWeight X τ μ j = fun x ↦
      (∏ z ∈ X \ τ j, ‖x - z‖ ^ μ) / ∑ k : κ, ∏ z ∈ X \ τ k, ‖x - z‖ ^ μ from
    funext fun x ↦ multinodeWeight_eq_prod_div_sum_prod hsub hμ j x]
  exact contDiff_prod_norm_rpow_div id (fun k ↦ X \ τ k) hm
    (fun x ↦ (multinodeWeight_denom_pos hX hcov μ x).ne') (X \ τ j)

/-- For every $\mu > 0$, $W_{\mu,j}$ is $C^{\lceil\mu\rceil - 1}$ smooth on $\mathbb{R}^s$. -/
theorem contDiff_multinodeWeight_regularityOrder {X : Finset (EuclideanSpace ℝ (Fin s))}
    (hX : X.Nonempty) {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ j, x ∈ τ j) {μ : ℝ} (hμ : 0 < μ) (j : κ) :
    ContDiff ℝ (regularityOrder μ : ℕ) (multinodeWeight X τ μ j) :=
  contDiff_multinodeWeight_of_lt hX hsub hcov hμ (regularityOrder_lt hμ) j

/-- Continuity of the multinode Shepard weight $W_{\mu,j}$ for every $\mu > 0$. -/
theorem continuous_multinodeWeight {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ j, x ∈ τ j) {μ : ℝ} (hμ : 0 < μ) (j : κ) :
    Continuous (multinodeWeight X τ μ j) :=
  contDiff_zero.mp (contDiff_multinodeWeight_of_lt hX hsub hcov hμ (by simpa using hμ) j)

/-- Vanishing limit of $W_{\mu,j}$ at any node $x_0 \in X \setminus \tau_j$. -/
theorem tendsto_multinodeWeight_node_not_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ k, x ∈ τ k) {μ : ℝ} (hμ : 0 < μ) (j : κ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) (hxj : x₀ ∉ τ j) :
    Tendsto (multinodeWeight X τ μ j) (𝓝 x₀) (𝓝 0) := by
  have hcont := (continuous_multinodeWeight ⟨x₀, hx₀⟩ hsub hcov hμ j).continuousAt (x := x₀)
  have heq : multinodeWeight X τ μ j x₀ = 0 := by
    simp [multinodeWeight_def, hx₀, multinodeNodeLimitWeight_of_not_mem hxj]
  rwa [ContinuousAt, heq] at hcont

/-- Continuity limit of $W_{\mu,j}$ at any node $x_0 \in X$. -/
theorem tendsto_multinodeWeight_node_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ k, x ∈ τ k) {μ : ℝ} (hμ : 0 < μ) (j : κ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) :
    Tendsto (multinodeWeight X τ μ j) (𝓝 x₀) (𝓝 (multinodeWeight X τ μ j x₀)) :=
  (continuous_multinodeWeight ⟨x₀, hx₀⟩ hsub hcov hμ j).continuousAt

/-- At any node $x_0 \in X$, the multinode weights of stencils containing $x_0$ sum to $1$. -/
theorem sum_limit_multinodeWeight_node {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ k, x ∈ τ k) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) :
    ∑ k ∈ (by classical exact Finset.univ.filter fun k ↦ x₀ ∈ τ k),
      multinodeWeight X τ μ k x₀ = 1 := by
  classical have hsum := sum_multinodeWeight_eq_one ⟨x₀, hx₀⟩ hsub hcov hμ x₀
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ x₀ ∈ τ k)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ x₀ ∈ τ k), multinodeWeight X τ μ k x₀ = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [multinodeWeight_def, hx₀,
        multinodeNodeLimitWeight_of_not_mem (Finset.mem_filter.mp hk).2]
  rw [hzero, add_zero]

/-- For $\mu = 2p$ ($p \ge 1$) and nonempty covered $X$, $W_{2p, j} = P / Q$ with
$P, Q \in \Pi_{2p|X|}(\mathbb{R}^s)$ and $Q(x) > 0$ everywhere. -/
theorem multinodeWeight_even_rational {p : ℕ} (hp : 1 ≤ p)
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ j, x ∈ τ j) (j : κ) :
    ∃ P ∈ RadialBasis.euclideanPolySubspace s (2 * p * X.card),
      ∃ Q ∈ RadialBasis.euclideanPolySubspace s (2 * p * X.card),
        (∀ x, 0 < Q x) ∧ (∀ x, multinodeWeight X τ ((2 * p : ℕ) : ℝ) j x = P x / Q x) := by
  classical
  have hμ : (0 : ℝ) < ((2 * p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hp
  have hprod_mem : ∀ k : κ, (fun x : EuclideanSpace ℝ (Fin s) ↦
      ∏ z ∈ X \ τ k, ‖x - z‖ ^ ((2 * p : ℕ) : ℝ)) ∈
        RadialBasis.euclideanPolySubspace s (2 * p * X.card) := fun k ↦
    RadialBasis.monotone_euclideanPolySubspace s
      (Nat.mul_le_mul_left (2 * p) (Finset.card_le_card Finset.sdiff_subset))
      (prod_sub_norm_rpow_even_mem id (X \ τ k) p)
  refine ⟨_, hprod_mem j, fun x ↦ ∑ k : κ, ∏ z ∈ X \ τ k, ‖x - z‖ ^ ((2 * p : ℕ) : ℝ), ?_,
    fun x ↦ multinodeWeight_denom_pos hX hcov _ x,
    fun x ↦ multinodeWeight_eq_prod_div_sum_prod hsub hμ j x⟩
  rw [show (fun x ↦ ∑ k : κ, ∏ z ∈ X \ τ k, ‖x - z‖ ^ ((2 * p : ℕ) : ℝ)) =
      ∑ k : κ, fun x ↦ ∏ z ∈ X \ τ k, ‖x - z‖ ^ ((2 * p : ℕ) : ℝ) from
    funext fun x ↦ by simp [Finset.sum_apply]]
  exact Submodule.sum_mem _ fun k _ ↦ hprod_mem k

/-- For $\mu = 2p$ ($p \ge 1$), the multinode Shepard weight $W_{2p, j}$ is $C^\infty$ smooth. -/
theorem contDiff_multinodeWeight_even {p : ℕ} (hp : 1 ≤ p)
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ j, x ∈ τ j) (j : κ) :
    ContDiff ℝ ∞ (multinodeWeight X τ ((2 * p : ℕ) : ℝ) j) := by
  obtain ⟨P, hP, Q, hQ, hQpos, heq⟩ := multinodeWeight_even_rational hp hX hsub hcov j
  rw [show multinodeWeight X τ ((2 * p : ℕ) : ℝ) j = fun x ↦ P x / Q x from funext heq]
  exact (RadialBasis.contDiff_of_mem_euclideanPolySubspace hP ∞).div
    (RadialBasis.contDiff_of_mem_euclideanPolySubspace hQ ∞) fun x ↦ (hQpos x).ne'

/-- Multinode Shepard operator $M_\mu(x) = \sum_j W_{\mu,j}(x) P_j(x)$. -/
noncomputable def multinodeOp (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (P : κ → EuclideanSpace ℝ (Fin s) → ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  ∑ j : κ, multinodeWeight X τ μ j x * P j x

/-- Definitional formula for `Shepard.multinodeOp`. -/
theorem multinodeOp_def (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (P : κ → EuclideanSpace ℝ (Fin s) → ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    multinodeOp X τ P μ x = ∑ j : κ, multinodeWeight X τ μ j x * P j x := rfl

/-- Nodal interpolation property of `multinodeOp`: if $P_j(x_0) = v$ for all $\tau_j \ni x_0$,
then $M_\mu(x_0) = v$. -/
theorem multinodeOp_node {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ k, x ∈ τ k) (P : κ → EuclideanSpace ℝ (Fin s) → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) {v : ℝ}
    (hP : ∀ j, x₀ ∈ τ j → P j x₀ = v) :
    multinodeOp X τ P μ x₀ = v := by
  classical
  rw [multinodeOp_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x₀ ∈ τ j)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ x₀ ∈ τ j),
      multinodeWeight X τ μ j x₀ * P j x₀ = 0 := Finset.sum_eq_zero fun j hj ↦ by
    simp [multinodeWeight_def, hx₀, multinodeNodeLimitWeight_of_not_mem (Finset.mem_filter.mp hj).2]
  have hmem : ∑ j ∈ Finset.univ.filter (fun j ↦ x₀ ∈ τ j),
      multinodeWeight X τ μ j x₀ * P j x₀ =
      (∑ j ∈ Finset.univ.filter (fun j ↦ x₀ ∈ τ j), multinodeWeight X τ μ j x₀) * v := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hP j (Finset.mem_filter.mp hj).2]
  rw [hzero, add_zero, hmem, sum_limit_multinodeWeight_node hsub hcov hμ hx₀, one_mul]

/-- Continuity of $M_\mu$ when every local approximant $P_j$ is continuous. -/
theorem continuous_multinodeOp {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcov : ∀ x ∈ X, ∃ k, x ∈ τ k) {P : κ → EuclideanSpace ℝ (Fin s) → ℝ}
    (hP : ∀ j, Continuous (P j)) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (multinodeOp X τ P μ) :=
  continuous_finsetSum _ fun j _ ↦ (continuous_multinodeWeight hX hsub hcov hμ j).mul (hP j)

end MultinodeShepard

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Canonical two-node configuration $\{0, e_0\}$ in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def twoNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 (1 : ℝ)

/-- Injectivity of `Shepard.twoNodes`. -/
theorem twoNodes_injective : Function.Injective twoNodes := by
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij; simp [twoNodes] at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij; simp [twoNodes] at h0
  · rfl

/-- Non-vacuity witness: on `twoNodes` in `EuclideanSpace ℝ (Fin 1)`, `classicalWeight` at
$\mu = 2$ is $C^\infty$ smooth and admits a positive-denominator quadratic rational form. -/
theorem classicalWeight_twoNodes_two_contDiff :
    ContDiff ℝ ∞ (classicalWeight twoNodes 2 0) ∧
      ∃ P ∈ RadialBasis.euclideanPolySubspace 1 2,
        ∃ Q ∈ RadialBasis.euclideanPolySubspace 1 2,
          (∀ x, 0 < Q x) ∧ (∀ x, classicalWeight twoNodes 2 0 x = P x / Q x) := by
  have h2 : (2 : ℝ) = ((2 * 1 : ℕ) : ℝ) := by norm_num
  rw [h2]
  exact ⟨contDiff_classicalWeight_even le_rfl twoNodes_injective 0,
    by simpa using classicalWeight_even_rational (p := 1) le_rfl twoNodes_injective 0⟩

/-- Sharpness witness: on `twoNodes` in `EuclideanSpace ℝ (Fin 1)`, `classicalWeight` at $\mu = 1$
fails to be differentiable at node $0$. -/
theorem classicalWeight_twoNodes_one_not_differentiableAt :
    ¬ DifferentiableAt ℝ (classicalWeight twoNodes 1 0) (twoNodes 0) :=
  not_differentiableAt_classicalWeight_of_le_one le_rfl twoNodes_injective zero_lt_one le_rfl 0

end Witnesses

end Shepard
