module

public import PaperLib.Analysis.Sobolev.EuclidBoxSobolev
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear

/-!
# Multivariate $L^\infty$--$L^2$ Interpolation on Euclidean Boxes

Develops the Chen--Shen (1998) multivariate $L^\infty$--$L^2$ interpolation inequality on
bounded non-degenerate boxes in `EuclideanSpace ℝ (Fin d)`: for $m \ge 1$, $M \ge 0$, and
$g \in W^{m,\infty}_M(\prod_{i=1}^d [a_i, b_i])$,
$|g(x)| \le C \|g\|_{L^2}^{2m/(2m+d)}$ almost everywhere (and everywhere when continuous on the
box), together with non-vacuity and sharpness of the exponent $2m/(2m+d)$.

## Main declarations

* `MeasureTheory.exists_ae_le_l2_rpow_of_memSobolevBall`,
  `MeasureTheory.exists_essSup_le_l2_rpow_of_memSobolevBall`,
  `MeasureTheory.exists_sup_le_l2_rpow_of_memSobolevBall`,
  `MeasureTheory.exists_sup_le_setIntegral_sq_rpow_of_memSobolevBall`
* `MeasureTheory.exists_nonconst_memSobolevBall`,
  `MeasureTheory.not_exists_sup_le_l2_rpow_of_exponent_gt`

## References

* Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu, Ming Zheng, et al., *Neural Frailty Machine:
  Beyond proportional hazard assumption in neural survival regressions*, arXiv:2303.10358 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Pointwise Topology

private lemma eq_zero_of_sum_eq_zero {d : ℕ} {β : Fin d → ℕ} (hβ : ∑ i, β i = 0) : β = 0 :=
  funext fun j ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hβ.le)

private lemma sum_update_add_one {k : ℕ} {β : Fin k → ℕ} {j : Fin k} {b : ℕ} (hb : β j = b + 1) :
    ∑ l, Function.update β j b l + 1 = ∑ l, β l := by
  have h1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update β j b) (Finset.mem_univ j)
  simp only [Function.update_self, hb] at h1 h2
  have h3 : ∑ l ∈ Finset.univ.erase j, Function.update β j b l =
      ∑ l ∈ Finset.univ.erase j, β l :=
    Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
  omega

private lemma exists_eq_succ_of_sum_eq_succ {d k : ℕ} {β : Fin d → ℕ} (hβ : ∑ i, β i = k + 1) :
    ∃ (j : Fin d) (b : ℕ), β j = b + 1 ∧ ∑ l, Function.update β j b l = k := by
  have hex : ∃ j, β j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ j, β j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j; omega
  obtain ⟨j, hj⟩ := hex; obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact ⟨j, b, hb, by linarith [sum_update_add_one hb]⟩

/-! ### 5. Multivariate $L^\infty$--$L^2$ Interpolation on Euclidean Boxes -/

section BoxL2Interpolation

private def rayNode (m : ℕ) (r : Fin m) : ℝ :=
  ((r : ℝ) + 1) / (2 * (m : ℝ))

private def rayWeight (m : ℕ) (r : Fin m) : ℝ :=
  (Lagrange.basis Finset.univ (rayNode m) r).eval 0

private lemma rayNode_mem_Ioo {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    rayNode m r ∈ Ioo (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_lt : (r : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt r.isLt
  exact ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma rayWeight_sum_pow {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    ∑ r : Fin m, rayWeight m r * (rayNode m r) ^ k = if k = 0 then 1 else 0 := by
  have hinj : Set.InjOn (rayNode m) (Finset.univ : Finset (Fin m)) := fun i _ j _ hij ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    have h1 : ((i : ℕ) : ℝ) + 1 = ((j : ℕ) : ℝ) + 1 := (div_left_inj₀ hm_ne).mp hij
    exact Fin.ext (Nat.cast_injective (add_right_cancel h1))
  have hp : (Polynomial.X : Polynomial ℝ) ^ k =
      Lagrange.interpolate Finset.univ (rayNode m) (fun r ↦ (rayNode m r) ^ k) :=
    Lagrange.eq_interpolate_of_eval_eq _ hinj (by simp [hk]) fun r _ ↦ by simp
  have hev := congrArg (Polynomial.eval 0) hp
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq] at hev
  exact (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _).trans hev.symm

private def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  euclidBox (0 : Fin d → ℝ) (fun _ ↦ 1)

private lemma iteratedFDeriv_basisFun_eq_multiIndexDeriv {d : ℕ} :
    ∀ (n : ℕ) (v : Fin n → Fin d) {h : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ n h →
      ∀ z, iteratedFDeriv ℝ n h z (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (v j)) =
        euclidMultiIndexDeriv (fun i ↦ (Finset.univ.filter fun j ↦ v j = i).card) h z
  | 0, v, h, _, z => by
      have h0 : (fun i : Fin d ↦ (Finset.univ.filter fun j : Fin 0 ↦ v j = i).card) = 0 := by
        ext i; simp
      rw [h0]; simp
  | n + 1, v, h, hh, z => by
      let α : Fin d → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin (n + 1) ↦ v j = i).card
      let α' : Fin d → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin n ↦ v j.succ = i).card
      have hcard : ∀ i : Fin d, α i = (if v 0 = i then 1 else 0) + α' i := fun i ↦ by
        have h1 : α i = ∑ j : Fin (n + 1), (if v j = i then 1 else 0) := by
          simp [α, Finset.sum_boole]
        have h2 : α' i = ∑ j : Fin n, (if v j.succ = i then 1 else 0) := by
          simp [α', Finset.sum_boole]
        rw [h1, h2]; exact Fin.sum_univ_succ _
      have hsum : ∑ i : Fin d, α i = n + 1 := by
        rw [show ∑ i : Fin d, α i =
              ∑ i : Fin d, ∑ j : Fin (n + 1), (if v j = i then 1 else 0) from
            Finset.sum_congr rfl fun i _ ↦ by simp [α, Finset.sum_boole], Finset.sum_comm]; simp
      have hα0 : α (v 0) = α' (v 0) + 1 := by have := hcard (v 0); simp at this; omega
      have hupd : Function.update α (v 0) (α' (v 0)) = α' := by
        ext i; by_cases hi : i = v 0
        · subst hi; simp
        · rw [Function.update_of_ne hi, hcard i, ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hi,
            zero_add]
      have hh' : ContDiff ℝ (∑ i, α i : ℕ) h := by rwa [hsum]
      change (iteratedFDeriv ℝ (n + 1) h z) (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (v j)) =
        euclidMultiIndexDeriv α h z
      rw [euclidMultiIndexDeriv_peel_outer (v 0) hα0 hh', hupd, euclidCoordDeriv_apply]
      have heq' : euclidMultiIndexDeriv α' h =
          fun w ↦ iteratedFDeriv ℝ n h w (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (v j.succ)) :=
        funext fun w ↦ (iteratedFDeriv_basisFun_eq_multiIndexDeriv n (fun j ↦ v j.succ)
          (hh.of_le (by exact_mod_cast Nat.le_succ n)) w).symm
      rw [heq', iteratedFDeriv_succ_apply_left]
      have happ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ
        (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (v j.succ))).hasFDerivAt.comp z
        ((hh.differentiable_iteratedFDeriv (m := n) (by norm_cast; omega) z).hasFDerivAt)
      change _ = (fderiv ℝ (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ
        (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (v j.succ)) ∘ iteratedFDeriv ℝ n h) z)
        (EuclideanSpace.single (v 0) 1)
      rw [happ.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        EuclideanSpace.basisFun_apply]
      rfl

private lemma norm_iteratedFDeriv_unitCube_le {d m : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ m h) {B : ℝ}
    (hbnd : ∀ z ∈ unitCube d, ∀ α : Fin d → ℕ, ∑ i, α i = m → |euclidMultiIndexDeriv α h z| ≤ B)
    {z y : EuclideanSpace ℝ (Fin d)} (hz : z ∈ unitCube d) (hy : ∀ i, |y.ofLp i| ≤ 1) :
    ‖iteratedFDeriv ℝ m h z (fun _ ↦ y)‖ ≤ (d : ℝ) ^ m * B := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hy_exp : (fun _ : Fin m ↦ y) = fun _ : Fin m ↦ ∑ a : Fin d, y.ofLp a • b a := by
    funext _; have hb_eq := b.sum_repr y
    simp only [b, EuclideanSpace.basisFun_repr] at hb_eq; exact hb_eq.symm
  have hM : iteratedFDeriv ℝ m h z (fun _ ↦ y) =
      ∑ v : Fin m → Fin d, (∏ j : Fin m, y.ofLp (v j)) •
        iteratedFDeriv ℝ m h z (fun j ↦ b (v j)) := by
    conv_lhs => rw [hy_exp]
    change (iteratedFDeriv ℝ m h z).toMultilinearMap
      (fun _ : Fin m ↦ ∑ a : Fin d, y.ofLp a • b a) = _
    rw [(iteratedFDeriv ℝ m h z).toMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun v _ ↦
      (iteratedFDeriv ℝ m h z).map_smul_univ (fun j ↦ y.ofLp (v j)) (fun j ↦ b (v j))
  rw [hM]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ v : Fin m → Fin d,
      ‖(∏ j : Fin m, y.ofLp (v j)) • iteratedFDeriv ℝ m h z (fun j ↦ b (v j))‖ ≤ B := fun v ↦ by
    rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod,
      iteratedFDeriv_basisFun_eq_multiIndexDeriv m v hh z, Real.norm_eq_abs]
    have hsum : ∑ i : Fin d, (Finset.univ.filter fun j : Fin m ↦ v j = i).card = m := by
      rw [show ∑ i : Fin d, (Finset.univ.filter fun j : Fin m ↦ v j = i).card =
          ∑ i : Fin d, ∑ j : Fin m, (if v j = i then 1 else 0) from
        Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_boole], Finset.sum_comm]; simp
    have hprod : ∏ j : Fin m, |y.ofLp (v j)| ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ hy (v j)
    exact (mul_le_mul hprod (hbnd z hz _ hsum) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  exact (Finset.sum_le_sum fun v _ ↦ hterm v).trans_eq
    (by simp [Finset.sum_const, Fintype.card_fin])

private lemma smooth_eval_zero_le_unitCube {d m : ℕ} (hm : 1 ≤ m)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ m h) {B : ℝ}
    (hbnd : ∀ z ∈ unitCube d, ∀ α : Fin d → ℕ, ∑ i, α i = m → |euclidMultiIndexDeriv α h z| ≤ B) :
    |h 0| ≤ (∑ r : Fin m, |rayWeight m r| * (rayNode m r) ^ (-(d : ℝ) / 2)) *
        ProbabilityTheory.l2Norm (volume.restrict (unitCube d)) h +
      (∑ r : Fin m, |rayWeight m r|) * ((d : ℝ) ^ m * B) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hpt : ∀ u ∈ unitCube d, |h 0| ≤
      (∑ r : Fin (m' + 1), |rayWeight (m' + 1) r| * |h (rayNode (m' + 1) r • u)|) +
        (∑ r : Fin (m' + 1), |rayWeight (m' + 1) r|) * ((d : ℝ) ^ (m' + 1) * B) := by
    intro u hu
    let R_rem : Fin (m' + 1) → ℝ := fun r ↦
      (m'.factorial : ℝ)⁻¹ * ∫ t in 0..1, (1 - t) ^ m' *
        iteratedFDeriv ℝ (m' + 1) h ((t * rayNode (m' + 1) r) • u)
          (fun _ ↦ rayNode (m' + 1) r • u)
    have htaylor : ∀ r : Fin (m' + 1), h (rayNode (m' + 1) r • u) =
        (∑ k ∈ Finset.range (m' + 1),
          ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k h 0 (fun _ ↦ u)) * (rayNode (m' + 1) r) ^ k) +
          R_rem r := fun r ↦ by
      have hm_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := m') (f := h) (x := 0)
        (y := rayNode (m' + 1) r • u) fun t _ ↦ hh.contDiffAt
      rw [zero_add] at hm_eq; rw [hm_eq]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ContinuousMultilinearMap.map_smul_univ]; simp [smul_eq_mul]; ring
      · simp only [R_rem, smul_eq_mul]; congr 1
        exact intervalIntegral.integral_congr fun t _ ↦ by simp [zero_add, mul_smul]
    have hcomb : ∑ r : Fin (m' + 1), rayWeight (m' + 1) r * h (rayNode (m' + 1) r • u) =
        h 0 + ∑ r : Fin (m' + 1), rayWeight (m' + 1) r * R_rem r := by
      simp_rw [htaylor, mul_add, Finset.sum_add_distrib]; congr 1
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have h0_mem : (0 : ℕ) ∈ Finset.range (m' + 1) := Finset.mem_range.mpr (Nat.succ_pos m')
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hterm0 : (∑ x : Fin (m' + 1), rayWeight (m' + 1) x *
          (((Nat.factorial 0 : ℝ)⁻¹ * (iteratedFDeriv ℝ 0 h 0) fun _ ↦ u) *
            rayNode (m' + 1) x ^ 0)) = h 0 := by
        have hw0 := rayWeight_sum_pow hm (k := 0) (Nat.succ_pos m')
        simp only [pow_zero, mul_one, ↓reduceIte] at hw0
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, mul_one,
          iteratedFDeriv_zero_apply, ← Finset.sum_mul, hw0, one_mul]
      have hrest : ∑ k ∈ (Finset.range (m' + 1)).erase 0, ∑ x : Fin (m' + 1),
          rayWeight (m' + 1) x * (((k.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ k h 0) fun _ ↦ u) *
            rayNode (m' + 1) x ^ k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hwk := rayWeight_sum_pow hm (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk_ne] at hwk
        rw [show (∑ x : Fin (m' + 1), rayWeight (m' + 1) x *
            (((k.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ k h 0) fun _ ↦ u) *
              rayNode (m' + 1) x ^ k)) =
            ((k.factorial : ℝ)⁻¹ * (iteratedFDeriv ℝ k h 0) fun _ ↦ u) *
              ∑ x : Fin (m' + 1), rayWeight (m' + 1) x * rayNode (m' + 1) x ^ k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hwk, mul_zero]
      rw [hterm0, hrest, add_zero]
    have hR_le : ∀ r : Fin (m' + 1), |R_rem r| ≤ (d : ℝ) ^ (m' + 1) * B := fun r ↦ by
      have hr_mem := rayNode_mem_Ioo hm r
      dsimp only [R_rem]; rw [abs_mul, abs_inv, Nat.abs_cast]
      have hint_le : |∫ t in 0..1, (1 - t) ^ m' *
          iteratedFDeriv ℝ (m' + 1) h ((t * rayNode (m' + 1) r) • u)
            (fun _ ↦ rayNode (m' + 1) r • u)| ≤ (d : ℝ) ^ (m' + 1) * B := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
        have hae_le : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
            ‖(1 - t) ^ m' * iteratedFDeriv ℝ (m' + 1) h ((t * rayNode (m' + 1) r) • u)
              (fun _ ↦ rayNode (m' + 1) r • u)‖ ≤ (d : ℝ) ^ (m' + 1) * B := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Eventually.of_forall fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          have ht1 : |(1 - t) ^ m'| ≤ 1 := by
            rw [abs_pow, abs_of_nonneg (by linarith [ht.2])]
            exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
          have hz_mem : (t * rayNode (m' + 1) r) • u ∈ unitCube d := fun i ↦ by
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mem_Icc, Pi.zero_apply]
            have htr : t * rayNode (m' + 1) r ≤ 1 := by nlinarith [ht.1, ht.2, hr_mem.1, hr_mem.2]
            exact ⟨mul_nonneg (mul_nonneg ht.1.le hr_mem.1.le) (hu i).1,
              (mul_le_mul htr (hu i).2 (hu i).1 zero_le_one).trans_eq (one_mul 1)⟩
          have hy_le : ∀ i, |(rayNode (m' + 1) r • u).ofLp i| ≤ 1 := fun i ↦ by
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
              abs_of_pos hr_mem.1, abs_of_nonneg (hu i).1]
            nlinarith [hr_mem.1, hr_mem.2, (hu i).1, (hu i).2]
          have hbd := norm_iteratedFDeriv_unitCube_le hh hbnd hz_mem hy_le
          rw [Real.norm_eq_abs] at hbd
          exact (mul_le_mul ht1 hbd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (norm_integral_le_of_norm_le_const hae_le).trans_eq
          (by simp [Measure.real, Real.volume_Ioc])
      exact (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast m'.factorial_pos)) hint_le
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h0_eq : h 0 = (∑ r : Fin (m' + 1), rayWeight (m' + 1) r * h (rayNode (m' + 1) r • u)) -
        ∑ r : Fin (m' + 1), rayWeight (m' + 1) r * R_rem r := by linarith
    rw [h0_eq]
    refine (abs_sub _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ by rw [abs_mul])) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR_le r) (abs_nonneg _)
  have hvol1 : volume (unitCube d) = 1 := by
    rw [unitCube, volume_euclidBox]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  have : IsProbabilityMeasure (volume.restrict (unitCube d)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol1]⟩
  have hcpt : IsCompact (unitCube d) := isCompact_euclidBox _ _
  have hint_term : ∀ r : Fin (m' + 1),
      IntegrableOn (fun u ↦ |rayWeight (m' + 1) r| * |h (rayNode (m' + 1) r • u)|)
        (unitCube d) volume := fun r ↦ by
    have hcont : Continuous (fun u ↦ |rayWeight (m' + 1) r| * |h (rayNode (m' + 1) r • u)|) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact hcpt
  have hint_sum : IntegrableOn
      (fun u ↦ ∑ r : Fin (m' + 1), |rayWeight (m' + 1) r| * |h (rayNode (m' + 1) r • u)|)
      (unitCube d) volume := integrable_finsetSum _ fun r _ ↦ hint_term r
  have hint_c : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin d) ↦
        (∑ r : Fin (m' + 1), |rayWeight (m' + 1) r|) * ((d : ℝ) ^ (m' + 1) * B))
      (unitCube d) volume := continuousOn_const.integrableOn_compact hcpt
  rw [show |h 0| = ∫ _ in unitCube d, |h 0| by
    rw [setIntegral_const, Measure.real, hvol1, ENNReal.toReal_one, one_smul]]
  refine (setIntegral_mono_on (continuousOn_const.integrableOn_compact hcpt)
    (hint_sum.add hint_c) (measurableSet_euclidBox _ _) hpt).trans ?_
  change (∫ x in unitCube d,
    (∑ r : Fin (m' + 1), |rayWeight (m' + 1) r| * |h (rayNode (m' + 1) r • x)|) +
      (∑ r : Fin (m' + 1), |rayWeight (m' + 1) r|) * ((d : ℝ) ^ (m' + 1) * B)) ≤ _
  rw [integral_add hint_sum hint_c, setIntegral_const, Measure.real, hvol1, ENNReal.toReal_one,
    one_smul, integral_finsetSum _ fun r _ ↦ hint_term r]
  refine add_le_add ?_ le_rfl
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hr_mem := rayNode_mem_Ioo hm r
  have hint_sq : IntegrableOn (fun u ↦ (h u) ^ 2) (unitCube d) volume :=
    ((hh.continuous.pow 2) : Continuous fun u ↦ (h u) ^ 2).continuousOn.integrableOn_compact hcpt
  have hcont_r : Continuous (fun u ↦ h (rayNode (m' + 1) r • u)) :=
    hh.continuous.comp (continuous_id.const_smul (rayNode (m' + 1) r))
  have hmemLp_r : MemLp (fun u ↦ h (rayNode (m' + 1) r • u)) 2 (volume.restrict (unitCube d)) :=
    (memLp_two_iff_integrable_sq hcont_r.aestronglyMeasurable).mpr
      (((hcont_r.pow 2) : Continuous fun u ↦ (h (rayNode (m' + 1) r • u)) ^ 2)
        |>.continuousOn.integrableOn_compact hcpt)
  refine (ProbabilityTheory.integral_abs_le_l2Norm
    (μ := volume.restrict (unitCube d)) hmemLp_r).trans ?_
  have hsq_le : ProbabilityTheory.l2Norm (volume.restrict (unitCube d))
      (fun u ↦ h (rayNode (m' + 1) r • u)) ^ 2 ≤
      ((rayNode (m' + 1) r) ^ (-(d : ℝ) / 2) *
        ProbabilityTheory.l2Norm (volume.restrict (unitCube d)) h) ^ 2 := by
    rw [ProbabilityTheory.l2Norm_sq, mul_pow, ProbabilityTheory.l2Norm_sq,
      ← Real.rpow_natCast ((rayNode (m' + 1) r) ^ (-(d : ℝ) / 2)) 2,
      ← Real.rpow_mul hr_mem.1.le, show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
      Real.rpow_neg hr_mem.1.le, Real.rpow_natCast]
    have hchg := Measure.setIntegral_comp_smul_of_pos volume (fun v ↦ (h v) ^ 2) (unitCube d)
      hr_mem.1
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hchg; rw [hchg]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint_sq (Eventually.of_forall fun v ↦ sq_nonneg (h v))
        (Eventually.of_forall fun _ ⟨u, hu, hru⟩ i ↦ by
          subst hru
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mem_Icc, Pi.zero_apply]
          exact ⟨mul_nonneg hr_mem.1.le (hu i).1,
            by nlinarith [hr_mem.1, hr_mem.2, (hu i).1, (hu i).2]⟩))
      (inv_nonneg.mpr (pow_nonneg hr_mem.1.le d))
  exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (Real.rpow_nonneg hr_mem.1.le _)
    (ProbabilityTheory.l2Norm_nonneg _ _))).2

private def signFlipEquiv {d : ℕ} (σ : Fin d → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := WithLp.toLp 2 fun i ↦ σ i * u.ofLp i
  invFun u := WithLp.toLp 2 fun i ↦ σ i * u.ofLp i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c u := by ext i; simp [mul_left_comm]
  left_inv u := by ext i; simp [← mul_assoc, ← sq, hσ i]
  right_inv u := by ext i; simp [← mul_assoc, ← sq, hσ i]
  norm_map' u := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      change (σ i * u.ofLp i) ^ 2 = u.ofLp i ^ 2; rw [mul_pow, hσ i, one_mul]

private def diagScaleCLM {d : ℕ} (σ : Fin d → ℝ) (r : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ r • WithLp.toLp 2 fun i ↦ σ i * v.ofLp i
      map_add' := fun v w ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] }

private lemma euclidMultiIndexDeriv_comp_affine {d : ℕ} (σ : Fin d → ℝ) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (α : Fin d → ℕ), ∑ i, α i = k →
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ k g → ∀ u,
      euclidMultiIndexDeriv α (fun v ↦ g (x₀ + r • WithLp.toLp 2 fun i ↦ σ i * v.ofLp i)) u =
        (∏ i : Fin d, (r * σ i) ^ α i) *
          euclidMultiIndexDeriv α g (x₀ + r • WithLp.toLp 2 fun i ↦ σ i * u.ofLp i)
  | 0, α, hα, _, _, u => by rcases eq_zero_of_sum_eq_zero hα with rfl; simp
  | k + 1, α, hα, g, hg, u => by
      obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hα
      let L := diagScaleCLM σ r
      let A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v ↦ x₀ + L v
      have hA_cd : ContDiff ℝ (⊤ : ℕ∞) A := contDiff_const.add L.contDiff
      have hg' : ContDiff ℝ (∑ l, α l : ℕ) g := by rwa [hα]
      have hcomp_cd : ContDiff ℝ (∑ l, α l : ℕ) (g ∘ A) := hg'.comp (contDiff_infty.mp hA_cd _)
      have hcd1 : euclidCoordDeriv j (g ∘ A) = (r * σ j) • (euclidCoordDeriv j g ∘ A) := by
        ext v
        have hfv := ((hg.differentiable (by norm_cast) (A v)).hasFDerivAt.comp v
          ((hasFDerivAt_const x₀ v).add (L.hasFDerivAt (x := v)))).fderiv
        have hLe : L (EuclideanSpace.single j 1) = (r * σ j) • EuclideanSpace.single j 1 := by
          ext i
          change r * (σ i * (EuclideanSpace.single j (1 : ℝ)).ofLp i) =
            r * σ j * (EuclideanSpace.single j (1 : ℝ)).ofLp i
          rw [EuclideanSpace.single, PiLp.single_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        simp only [euclidCoordDeriv_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hfv,
          ContinuousLinearMap.comp_apply, zero_add, hLe, map_smul]
      change euclidMultiIndexDeriv α (g ∘ A) u = _
      have hg1 : ContDiff ℝ ((k : ℕ) + 1 : ℕ∞) g := by
        simpa [Nat.cast_add, Nat.cast_one] using hg
      have heq_main : euclidMultiIndexDeriv α (g ∘ A) u =
          (∏ i : Fin d, (r * σ i) ^ α i) *
            euclidMultiIndexDeriv α g (x₀ + r • WithLp.toLp 2 fun i ↦ σ i * u.ofLp i) := by
        rw [euclidMultiIndexDeriv_peel j hb hcomp_cd, hcd1,
          euclidMultiIndexDeriv_const_smul (Function.update α j b) (r * σ j)
            (by rw [hupd]
                exact (contDiff_euclidCoordDeriv j hg1).comp (contDiff_infty.mp hA_cd _)),
          Pi.smul_apply, smul_eq_mul,
          show euclidCoordDeriv j g ∘ A =
            fun v ↦ euclidCoordDeriv j g (x₀ + r • WithLp.toLp 2 fun i ↦ σ i * v.ofLp i) from
              rfl,
          euclidMultiIndexDeriv_comp_affine σ r x₀ k (Function.update α j b) hupd
            (contDiff_euclidCoordDeriv j hg1) u,
          euclidMultiIndexDeriv_peel j hb hg']
        have hprod : ∏ i : Fin d, (r * σ i) ^ α i =
            (r * σ j) * ∏ i : Fin d, (r * σ i) ^ Function.update α j b i := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ (r * σ i) ^ Function.update α j b i)
              (Finset.mem_univ j), Function.update_self, hb, pow_succ', mul_assoc]
          congr 2; exact Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hprod]; ring
      exact heq_main

private lemma smooth_eval_le_euclidBox {d m : ℕ} (hm : 1 ≤ m) {a b : Fin d → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ m g) {B r : ℝ} (hr : 0 < r)
    (hr_le : ∀ i, r ≤ (b i - a i) / 2)
    (hbnd : ∀ z ∈ euclidBox a b, ∀ α : Fin d → ℕ, ∑ i, α i = m →
      |euclidMultiIndexDeriv α g z| ≤ B)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ euclidBox a b) :
    |g x₀| ≤ (∑ k : Fin m, |rayWeight m k| * (rayNode m k) ^ (-(d : ℝ) / 2)) *
        (r ^ (-(d : ℝ) / 2) * ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) +
      (∑ k : Fin m, |rayWeight m k|) * ((d : ℝ) ^ m * (r ^ m * B)) := by
  let σ : Fin d → ℝ := fun i ↦ if x₀.ofLp i ≤ (a i + b i) / 2 then 1 else -1
  have hσ2 : ∀ i, σ i ^ 2 = 1 := fun i ↦ by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : ∀ i, |σ i| = 1 := fun i ↦ by dsimp [σ]; split_ifs <;> norm_num
  let S := signFlipEquiv σ hσ2
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ g (x₀ + r • S u)
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ x₀ + r • S u) :=
    contDiff_const.add ((S.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).const_smul r)
  have hh_cd : ContDiff ℝ m h := hg.comp (contDiff_infty.mp hS_cd m)
  have himg : ∀ u ∈ unitCube d, x₀ + r • S u ∈ euclidBox a b := fun u hu i ↦ by
    have hxi := hx₀ i; have hui : 0 ≤ u.ofLp i ∧ u.ofLp i ≤ 1 := hu i; have hri := hr_le i
    change a i ≤ x₀.ofLp i + r * (σ i * u.ofLp i) ∧ x₀.ofLp i + r * (σ i * u.ofLp i) ≤ b i
    dsimp only [σ]
    split_ifs with hmid
    · exact ⟨by nlinarith [hxi.1, hui.1], by nlinarith [hmid, hri, hui.2]⟩
    · push Not at hmid
      exact ⟨by nlinarith [hmid, hri, hui.2], by nlinarith [hxi.2, hui.1]⟩
  have hhbnd : ∀ z ∈ unitCube d, ∀ α : Fin d → ℕ, ∑ i, α i = m →
      |euclidMultiIndexDeriv α h z| ≤ r ^ m * B := fun z hz α hα ↦ by
    have heq := euclidMultiIndexDeriv_comp_affine σ r x₀ m α hα hg z
    change |euclidMultiIndexDeriv α
      (fun v ↦ g (x₀ + r • WithLp.toLp 2 fun i ↦ σ i * v.ofLp i)) z| ≤ _
    rw [heq, abs_mul, Finset.abs_prod]
    have hp : (∏ i : Fin d, |(r * σ i) ^ α i|) = r ^ m := by
      have h1 : ∀ i : Fin d, |(r * σ i) ^ α i| = r ^ α i := fun i ↦ by
        rw [abs_pow, abs_mul, abs_of_pos hr, hσ_abs i, mul_one]
      simp_rw [h1]
      rw [Finset.prod_pow_eq_pow_sum, hα]
    rw [hp]; exact mul_le_mul_of_nonneg_left (hbnd _ (himg z hz) α hα) (pow_nonneg hr.le m)
  have hunit := smooth_eval_zero_le_unitCube hm hh_cd hhbnd
  rw [show h 0 = g x₀ by simp [h]] at hunit
  refine hunit.trans (add_le_add ?_ le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (rayNode_mem_Ioo hm _).1.le _))
  have hsq : ProbabilityTheory.l2Norm (volume.restrict (unitCube d)) h ^ 2 ≤
      (r ^ (-(d : ℝ) / 2) *
        ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^ 2 := by
    rw [ProbabilityTheory.l2Norm_sq, mul_pow, ProbabilityTheory.l2Norm_sq,
      ← Real.rpow_natCast (r ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hr.le,
      show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by push_cast; ring, Real.rpow_neg hr.le,
      Real.rpow_natCast]
    have h1 : (∫ u in unitCube d, (h u) ^ 2) = ∫ w in S '' unitCube d, (g (x₀ + r • w)) ^ 2 := by
      rw [← S.measurePreserving.setIntegral_image_emb
        S.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun w ↦ (g (x₀ + r • w)) ^ 2) (unitCube d)]
    have h2 : (∫ w in S '' unitCube d, (g (x₀ + r • w)) ^ 2) =
        (r ^ d)⁻¹ * ∫ y in r • (S '' unitCube d), (g (x₀ + y)) ^ 2 := by
      have hc := Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ (g (x₀ + y)) ^ 2)
        (S '' unitCube d) hr
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hc; exact hc
    have h3 : (∫ y in r • (S '' unitCube d), (g (x₀ + y)) ^ 2) =
        ∫ z in (fun y ↦ x₀ + y) '' (r • (S '' unitCube d)), (g z) ^ 2 := by
      rw [← (measurePreserving_add_left volume x₀).setIntegral_image_emb
        (measurableEmbedding_addLeft x₀) (fun z ↦ (g z) ^ 2) (r • (S '' unitCube d))]
    rw [h1, h2, h3]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (((hg.continuous.pow 2) : Continuous fun z ↦ (g z) ^ 2).continuousOn
          |>.integrableOn_compact (isCompact_euclidBox a b))
        (Eventually.of_forall fun z ↦ sq_nonneg (g z)) (Eventually.of_forall ?_))
      (inv_nonneg.mpr (pow_nonneg hr.le d))
    rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩; exact himg u hu
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.rpow_nonneg hr.le _)
    (ProbabilityTheory.l2Norm_nonneg _ _))).2

private lemma euclidMultiIndexDeriv_comp_sub_left {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (α : Fin d → ℕ), ∑ i, α i = k →
      ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ k φ → ∀ y,
      euclidMultiIndexDeriv α (fun z ↦ φ (x - z)) y =
        (-1 : ℝ) ^ k * euclidMultiIndexDeriv α φ (x - y)
  | 0, α, hα, _, _, y => by rcases eq_zero_of_sum_eq_zero hα with rfl; simp
  | k + 1, α, hα, φ, hφ, y => by
      have h := euclidMultiIndexDeriv_comp_affine (fun _ : Fin d ↦ (-1 : ℝ)) 1 x (k + 1) α hα hφ y
      have heq_fn : (fun v : EuclideanSpace ℝ (Fin d) ↦
          φ (x + (1 : ℝ) • WithLp.toLp 2 fun i ↦ (-1 : ℝ) * v.ofLp i)) = fun z ↦ φ (x - z) := by
        funext v; congr 1; ext i; simp [sub_eq_add_neg]
      have hpt : x + (1 : ℝ) • WithLp.toLp 2 (fun i ↦ (-1 : ℝ) * y.ofLp i) = x - y := by
        ext i; simp [sub_eq_add_neg]
      rw [heq_fn, hpt] at h; rw [h, one_mul, Finset.prod_pow_eq_pow_sum, hα]

private lemma euclidMultiIndexDeriv_convolution_left {d : ℕ}
    {φ g : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cs : HasCompactSupport φ)
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hg : LocallyIntegrable g volume) :
    ∀ (k : ℕ) (α : Fin d → ℕ), ∑ i, α i = k →
      euclidMultiIndexDeriv α (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
        (euclidMultiIndexDeriv α φ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  | 0, α, hα => by rcases eq_zero_of_sum_eq_zero hα with rfl; simp
  | k + 1, α, hα => by
      obtain ⟨j, b, hb, hupd⟩ := exists_eq_succ_of_sum_eq_succ hα
      have hconv_cd : ContDiff ℝ (⊤ : ℕ∞) (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
        hφ_cs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd hg
      rw [euclidMultiIndexDeriv_peel_outer j hb (contDiff_infty.mp hconv_cd _),
        euclidMultiIndexDeriv_convolution_left hφ_cs hφ_cd hg k (Function.update α j b) hupd,
        euclidMultiIndexDeriv_peel_outer j hb (contDiff_infty.mp hφ_cd _)]
      ext x
      have hcs' := hasCompactSupport_euclidMultiIndexDeriv (Function.update α j b) hφ_cs
      have hcd' : ContDiff ℝ 1 (euclidMultiIndexDeriv (Function.update α j b) φ) :=
        contDiff_euclidMultiIndexDeriv (Function.update α j b) (contDiff_infty.mp hφ_cd _)
      have hflip : ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ,
          u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v =
            v ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] u := fun u v ↦
        (convolution_flip
          (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := u) (g := v) (μ := volume)).symm
      rw [euclidCoordDeriv_apply, hflip,
        hcs'.fderiv_convolution_right_apply _ hg hcd' x _, ← hflip]
      rfl

private lemma abs_euclidMultiIndexDeriv_mollify_le {d : ℕ} {a b : Fin d → ℝ}
    {g w : EuclideanSpace ℝ (Fin d) → ℝ} {α : Fin d → ℕ} {M : ℝ}
    (hwd : HasMultiIndexWeakDerivOn (openEuclidBox a b) α g w)
    (hwb : ∀ᵐ x ∂(volume.restrict (openEuclidBox a b)), |w x| ≤ M)
    (hgb : ∀ᵐ x ∂(volume.restrict (openEuclidBox a b)), |g x| ≤ M)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (openEuclidBox a b)))
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : closedBall x φ.rOut ⊆ openEuclidBox a b) :
    |euclidMultiIndexDeriv α (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((openEuclidBox a b).indicator g)) x| ≤ M := by
  let g0 : EuclideanSpace ℝ (Fin d) → ℝ := (openEuclidBox a b).indicator g
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := φ.normed volume
  have hg0_int : Integrable g0 volume := by
    rw [integrable_indicator_iff (measurableSet_openEuclidBox a b)]
    refine Integrable.mono' (integrableOn_const
      (ne_top_of_le_ne_top (isCompact_euclidBox a b).measure_lt_top.ne
        (measure_mono (openEuclidBox_subset_euclidBox a b)))) hg_meas ?_
    filter_upwards [hgb] with y hy; simpa [Real.norm_eq_abs] using hy
  have hρ_cs : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := φ.contDiff_normed
  rw [euclidMultiIndexDeriv_convolution_left hρ_cs hρ_cd hg0_int.locallyIntegrable
    (∑ i, α i) α rfl]
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ (x - y)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hψ_tsupp : tsupport ψ ⊆ closedBall x φ.rOut := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    have hmem : x - y ∈ Function.support ρ := hy
    rw [φ.support_normed_eq, mem_ball_zero_iff] at hmem
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hmem.le
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x φ.rOut)
      (subset_tsupport ψ |>.trans hψ_tsupp)
  have hconv_eq : ((euclidMultiIndexDeriv α ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0) x) =
      (-1 : ℝ) ^ (∑ i, α i) * ∫ y in openEuclidBox a b, g y * euclidMultiIndexDeriv α ψ y := by
    rw [convolution_def]
    have hstep : (∫ t,
        (ContinuousLinearMap.lsmul ℝ ℝ) (euclidMultiIndexDeriv α ρ t) (g0 (x - t))) =
        ∫ y in openEuclidBox a b, g y * euclidMultiIndexDeriv α ρ (x - y) := by
      have hsub := integral_sub_left_eq_self
        (fun y ↦ (ContinuousLinearMap.lsmul ℝ ℝ) (euclidMultiIndexDeriv α ρ (x - y)) (g0 y))
        volume x
      simp only [sub_sub_cancel] at hsub
      rw [hsub, ← integral_indicator (measurableSet_openEuclidBox a b)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ openEuclidBox a b <;> simp [g0, hy, mul_comm]
    rw [hstep, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_openEuclidBox a b) fun y _ ↦ ?_
    rw [euclidMultiIndexDeriv_comp_sub_left x (∑ i, α i) α rfl (contDiff_infty.mp hρ_cd _) y]
    have hpow2 : (-1 : ℝ) ^ (∑ i, α i) * (-1 : ℝ) ^ (∑ i, α i) = 1 := by rw [← mul_pow]; norm_num
    calc g y * euclidMultiIndexDeriv α ρ (x - y)
        = (-1 : ℝ) ^ (∑ i, α i) * (-1 : ℝ) ^ (∑ i, α i) *
            (g y * euclidMultiIndexDeriv α ρ (x - y)) := by rw [hpow2, one_mul]
      _ = (-1 : ℝ) ^ (∑ i, α i) *
            (g y * ((-1 : ℝ) ^ (∑ i, α i) * euclidMultiIndexDeriv α ρ (x - y))) := by ring
  rw [hconv_eq, (hasMultiIndexWeakDerivOn_iff.mp hwd).2.2 ψ hψ_cs hψ_cd (hψ_tsupp.trans hx),
    ← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul]
  have hint_dom : IntegrableOn (fun y ↦ M * ρ (x - y)) (openEuclidBox a b) volume :=
    ((hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs).comp_sub_left x).const_mul M
      |>.integrableOn
  have hae_dom : ∀ᵐ y ∂(volume.restrict (openEuclidBox a b)), ‖w y * ψ y‖ ≤ M * ρ (x - y) := by
    filter_upwards [hwb] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed (x - y))]
    exact mul_le_mul_of_nonneg_right hy (φ.nonneg_normed (x - y))
  refine (norm_integral_le_of_norm_le hint_dom hae_dom).trans ?_
  rw [integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := ψ) fun y hy ↦
      image_eq_zero_of_notMem_tsupport (f := ψ) fun hm ↦ hy (hx (hψ_tsupp hm))]
  change M * ∫ y, ρ (x - y) ≤ M
  rw [integral_sub_left_eq_self ρ volume x, φ.integral_normed, mul_one]

private lemma l2Norm_mollify_le {d : ℕ} {a b : Fin d → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hgb : ∀ᵐ x ∂(volume.restrict (openEuclidBox a b)), |g x| ≤ M)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (openEuclidBox a b)))
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b))
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((openEuclidBox a b).indicator g)) ≤
      ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g := by
  let g0 : EuclideanSpace ℝ (Fin d) → ℝ := (openEuclidBox a b).indicator g
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := φ.normed volume
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := φ.contDiff_normed
  have hρ_cont : Continuous ρ := hρ_cd.continuous
  have hg0_meas : AEStronglyMeasurable g0 volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_openEuclidBox a b)).mpr hg_meas
  have hg0_lp : MemLp g0 2 volume := by
    have hbnd : ∀ᵐ x ∂volume, ‖g0 x‖ ≤ (openEuclidBox a b).indicator (fun _ ↦ max M 0) x := by
      filter_upwards [(ae_restrict_iff' (measurableSet_openEuclidBox a b)).mp hgb] with x hx
      by_cases hxm : x ∈ openEuclidBox a b
      · simp [g0, hxm, Real.norm_eq_abs, (hx hxm).trans (le_max_left M 0)]
      · simp [g0, hxm]
    exact (memLp_indicator_const 2 (measurableSet_openEuclidBox a b).nullMeasurableSet (max M 0)
      (Or.inr ((measure_mono (openEuclidBox_subset_euclidBox a b)).trans_lt
        (isCompact_euclidBox a b).measure_lt_top).ne)).mono' hg0_meas hbnd
  have hyoung := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) hρ_cont.aestronglyMeasurable hg0_meas (p := 2) (by norm_num)
  have hL1 : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := ContinuousLinearMap.opENorm_lsmul_le
  have hρ1 : eLpNorm ρ 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm,
      ← ofReal_integral_norm_eq_lintegral_eNorm
        (hρ_cont.integrable_of_hasCompactSupport φ.hasCompactSupport_normed)]
    · have hnn : (∫ x, ‖ρ x‖) = ∫ x, ρ x := integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed x)])
      rw [hnn, φ.integral_normed, ENNReal.ofReal_one]
    · exact hρ_cont.aestronglyMeasurable
  have hconv_elp : eLpNorm (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0) 2 volume ≤
      eLpNorm g0 2 volume := by
    refine hyoung.trans ?_; rw [hρ1, mul_one]
    exact mul_le_of_le_one_left zero_le hL1
  have hconv_lp : MemLp (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hconv_elp.trans_lt hg0_lp.eLpNorm_lt_top)
  have hsq_eq : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp u 2 volume →
      (eLpNorm u 2 volume).toReal ^ 2 = ∫ x, (u x) ^ 2 := fun {u} hu ↦ by
    have hle_eq : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ x, (u x) ^ 2) := by
      have hnorm : (∫ x, (u x) ^ 2) = ∫ x, ‖(u x) ^ 2‖ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      rw [hnorm, ofReal_integral_norm_eq_lintegral_eNorm hu.integrable_sq]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity), Real.rpow_two, sq_abs]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (by norm_num) (by norm_num) hu.aestronglyMeasurable,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, hle_eq,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hbox_le : (∫ x in euclidBox a b,
      ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0) x) ^ 2) ≤
      ∫ x in euclidBox a b, (g x) ^ 2 := by
    calc ∫ x in euclidBox a b, ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0) x) ^ 2
        ≤ ∫ x, ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0) x) ^ 2 :=
          setIntegral_le_integral hconv_lp.integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = (eLpNorm (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0) 2 volume).toReal ^ 2 :=
          (hsq_eq hconv_lp).symm
      _ ≤ (eLpNorm g0 2 volume).toReal ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg
            (ENNReal.toReal_mono hg0_lp.eLpNorm_lt_top.ne hconv_elp) 2
      _ = ∫ x, (g0 x) ^ 2 := hsq_eq hg0_lp
      _ = ∫ x in openEuclidBox a b, (g x) ^ 2 := by
          rw [← integral_indicator (measurableSet_openEuclidBox a b)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ openEuclidBox a b <;> simp [g0, hx])
      _ = ∫ x in euclidBox a b, (g x) ^ 2 := by rw [volume_restrict_openEuclidBox_eq]
  rw [ProbabilityTheory.l2Norm_def, ProbabilityTheory.l2Norm_def]
  exact Real.sqrt_le_sqrt hbox_le

private lemma scale_opt_bound {d m : ℕ} (hm : 1 ≤ m) {A B M r0 L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 < M) (hr0 : 0 < r0) (hL : 0 ≤ L) {v : ℝ} (hvM : v ≤ M)
    (hv : ∀ r, 0 < r → r ≤ r0 → v ≤ A * (r ^ (-(d : ℝ) / 2) * L) + B * (r ^ m * M)) :
    v ≤ (A + B + r0 ^ (-(m : ℝ))) * M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
      L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
  have hden : (0 : ℝ) < 2 * (m : ℝ) + (d : ℝ) := by positivity
  have hexp_sum : (d : ℝ) / (2 * (m : ℝ) + (d : ℝ)) +
      (2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)) = 1 := by field_simp [hden.ne']; ring
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hv0 : v ≤ 0 := by
      by_contra hpos; push Not at hpos
      by_cases hB0 : B = 0
      · have := hv r0 hr0 le_rfl; rw [hB0] at this; linarith
      · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
        let r : ℝ := min r0 ((v / (2 * B * M)) ^ ((1 : ℝ) / (m : ℝ)))
        have hr_pos : 0 < r := lt_min hr0 (Real.rpow_pos_of_pos (by positivity) _)
        have h1 := hv r hr_pos (min_le_left _ _)
        have hrm : r ^ m ≤ v / (2 * B * M) := by
          calc r ^ m = r ^ (m : ℝ) := (Real.rpow_natCast r m).symm
            _ ≤ ((v / (2 * B * M)) ^ ((1 : ℝ) / (m : ℝ))) ^ (m : ℝ) :=
                Real.rpow_le_rpow hr_pos.le (min_le_right _ _) (by positivity)
            _ = v / (2 * B * M) := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
                  Real.rpow_one]
        have hBM : B * (r ^ m * M) ≤ v / 2 := by
          have : B * (v / (2 * B * M) * M) = v / 2 := by field_simp [hBpos.ne', hM.ne']
          linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrm hM.le) hB]
        linarith
    rw [Real.zero_rpow (by positivity), mul_zero]; exact hv0
  · let rstar : ℝ := (L / M) ^ ((2 : ℝ) / (2 * (m : ℝ) + (d : ℝ)))
    have hrstar_pos : 0 < rstar := Real.rpow_pos_of_pos (div_pos hL_pos hM) _
    by_cases hle : rstar ≤ r0
    · have h1 := hv rstar hrstar_pos hle
      have hterm1 : rstar ^ (-(d : ℝ) / 2) * L =
          M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
            L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
        dsimp only [rstar]
        rw [← Real.rpow_mul (div_pos hL_pos hM).le, Real.div_rpow hL_pos.le hM.le,
          show (2 : ℝ) / (2 * (m : ℝ) + (d : ℝ)) * (-(d : ℝ) / 2) =
            -((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) by field_simp [hden.ne'],
          Real.rpow_neg hL_pos.le, Real.rpow_neg hM.le, div_eq_mul_inv, inv_inv]
        have hL_eq : L * (L ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))))⁻¹ =
            L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
          rw [← Real.rpow_neg hL_pos.le,
            show L * L ^ (-((d : ℝ) / (2 * (m : ℝ) + (d : ℝ)))) =
              L ^ (1 : ℝ) * L ^ (-((d : ℝ) / (2 * (m : ℝ) + (d : ℝ)))) by rw [Real.rpow_one],
            ← Real.rpow_add hL_pos]
          congr 1; field_simp [hden.ne']; ring
        calc (L ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))))⁻¹ *
              M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) * L
            = M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
                (L * (L ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))))⁻¹) := by ring
          _ = M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
                L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by rw [hL_eq]
      have hterm2 : rstar ^ m * M =
          M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
            L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
        dsimp only [rstar]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hL_pos hM).le,
          Real.div_rpow hL_pos.le hM.le,
          show (2 : ℝ) / (2 * (m : ℝ) + (d : ℝ)) * (m : ℝ) =
            (2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)) by ring,
          div_eq_mul_inv, mul_assoc, mul_comm _ M]
        have hM_eq : M * (M ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))))⁻¹ =
            M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) := by
          rw [← Real.rpow_neg hM.le,
            show M * M ^ (-((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)))) =
              M ^ (1 : ℝ) * M ^ (-((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)))) by
                rw [Real.rpow_one],
            ← Real.rpow_add hM]
          congr 1; field_simp [hden.ne']; ring
        rw [hM_eq, mul_comm]
      rw [hterm1, hterm2] at h1
      have hnn : 0 ≤ M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
          L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by positivity
      have hr0_nn : 0 ≤ r0 ^ (-(m : ℝ)) := Real.rpow_nonneg hr0.le _
      nlinarith
    · push Not at hle
      have hM_le : M ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) ≤
          r0 ^ (-(m : ℝ)) * L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
        have hpow := Real.rpow_le_rpow hr0.le hle.le (show (0 : ℝ) ≤ m by positivity)
        dsimp only [rstar] at hpow
        rw [← Real.rpow_mul (div_pos hL_pos hM).le, Real.div_rpow hL_pos.le hM.le,
          show (2 : ℝ) / (2 * (m : ℝ) + (d : ℝ)) * (m : ℝ) =
            (2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)) by ring] at hpow
        have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hM _)).mp hpow
        have := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hr0.le (-(m : ℝ)))
        rwa [← mul_assoc, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, one_mul] at this
      have hstep : M ≤ r0 ^ (-(m : ℝ)) * M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
          L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
        calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
          _ = M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
                M ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
              rw [← Real.rpow_add hM, hexp_sum]
          _ ≤ M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
                (r0 ^ (-(m : ℝ)) * L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hM.le _)
          _ = _ := by ring
      have hnn : 0 ≤ M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
          L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by positivity
      calc v ≤ M := hvM
        _ ≤ r0 ^ (-(m : ℝ)) * (M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
              L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)))) := by linarith
        _ ≤ (A + B + r0 ^ (-(m : ℝ))) * (M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ))) *
              L ^ ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = _ := by ring

/-- **Chen--Shen (1998, Lemma 2) / Multivariate $L^\infty$--$L^2$ Interpolation (a.e. form)**:
For $m \ge 1$, $M \ge 0$, and a bounded non-degenerate box $\prod_{i=1}^d [a_i, b_i]$
($a_i < b_i$), there exists $C > 0$ depending only on $d, m, M, a, b$ such that every
$g \in W^{m,\infty}_M$ satisfies $|g(x)| \le C \|g\|_{L^2}^{2m/(2m+d)}$ for a.e. $x$. -/
theorem exists_ae_le_l2_rpow_of_memSobolevBall {d m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 0 ≤ M)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ C > 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, MemSobolevBall m M (euclidBox a b) g →
      ∀ᵐ x ∂(volume.restrict (euclidBox a b)),
        |g x| ≤ C * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^
          ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, fun {g} _ ↦ Eventually.of_forall fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hvol : volume (euclidBox a b) = 1 := by rw [volume_euclidBox]; simp
    have hl2 : ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g = |g 0| := by
      rw [ProbabilityTheory.l2Norm_def,
        show (∫ y in euclidBox a b, (g y) ^ 2) = (g 0) ^ 2 by
          rw [setIntegral_congr_fun (measurableSet_euclidBox a b) (g := fun _ ↦ (g 0) ^ 2)
              fun y _ ↦ by dsimp only; rw [Subsingleton.elim y 0],
            setIntegral_const, Measure.real, hvol, ENNReal.toReal_one, one_smul],
        Real.sqrt_sq_eq_abs]
    have hexp : (2 * (m : ℝ)) / (2 * (m : ℝ) + ((0 : ℕ) : ℝ)) = 1 := by
      have : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      simp [div_self this.ne']
    rw [hx0, hl2, hexp, Real.rpow_one, one_mul]
  · rcases hM.eq_or_lt with rfl | hM_pos
    · refine ⟨1, one_pos, fun {g} hg ↦ (memSobolevBall_iff.mp hg).2.2.1.mono fun x hx ↦ ?_⟩
      exact hx.trans (mul_nonneg zero_le_one
        (Real.rpow_nonneg (ProbabilityTheory.l2Norm_nonneg _ _) _))
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
      let r0 : ℝ := (Finset.univ.inf' hne fun i ↦ b i - a i) / 4
      have hr0_pos : 0 < r0 :=
        div_pos ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ sub_pos.mpr (hab i)) (by norm_num)
      let A : ℝ := ∑ k : Fin m, |rayWeight m k| * (rayNode m k) ^ (-(d : ℝ) / 2)
      let B : ℝ := (∑ k : Fin m, |rayWeight m k|) * (d : ℝ) ^ m
      have hA : 0 ≤ A := Finset.sum_nonneg fun k _ ↦
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (rayNode_mem_Ioo hm k).1.le _)
      have hB : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      let C : ℝ := (A + B + r0 ^ (-(m : ℝ))) * M ^ ((d : ℝ) / (2 * (m : ℝ) + (d : ℝ)))
      have hC_pos : 0 < C :=
        mul_pos (by linarith [Real.rpow_pos_of_pos hr0_pos (-(m : ℝ))])
          (Real.rpow_pos_of_pos hM_pos _)
      refine ⟨C, hC_pos, fun {g} hg ↦ ?_⟩
      let g0 : EuclideanSpace ℝ (Fin d) → ℝ := (openEuclidBox a b).indicator g
      have hgb_open : ∀ᵐ x ∂(volume.restrict (openEuclidBox a b)), |g x| ≤ M := by
        rw [volume_restrict_openEuclidBox_eq]; exact (memSobolevBall_iff.mp hg).2.2.1
      have hg_meas_open : AEStronglyMeasurable g (volume.restrict (openEuclidBox a b)) := by
        rw [volume_restrict_openEuclidBox_eq]; exact (memSobolevBall_iff.mp hg).2.1
      have hg0_int : Integrable g0 volume := by
        rw [integrable_indicator_iff (measurableSet_openEuclidBox a b)]
        refine Integrable.mono' (integrableOn_const
          (ne_top_of_le_ne_top (isCompact_euclidBox a b).measure_lt_top.ne
            (measure_mono (openEuclidBox_subset_euclidBox a b)))) hg_meas_open ?_
        filter_upwards [hgb_open] with y hy; simpa [Real.norm_eq_abs] using hy
      let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking hr0_pos
      have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        (μ := volume) (φ := φ) (K := 2) (ContDiffBump.tendsto_rOut_shrinking hr0_pos)
        (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hr0_pos n).le)
        hg0_int.locallyIntegrable
      have hae_open : ∀ᵐ x ∂(volume.restrict (openEuclidBox a b)),
          |g x| ≤ C * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^
            ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
        rw [ae_restrict_iff' (measurableSet_openEuclidBox a b)]
        filter_upwards [hae_conv] with x hx_tend hx_open
        rw [show g0 x = g x from indicator_of_mem hx_open g] at hx_tend
        have hδ_pos : 0 < Finset.univ.inf' hne fun i ↦ min (x.ofLp i - a i) (b i - x.ofLp i) :=
          (Finset.lt_inf'_iff hne).mpr fun i _ ↦ lt_min (sub_pos.mpr (hx_open i).1)
            (sub_pos.mpr (hx_open i).2)
        let δ : ℝ := min (Finset.univ.inf' hne fun i ↦ min (x.ofLp i - a i) (b i - x.ofLp i)) r0
        have hδ : 0 < δ := lt_min hδ_pos hr0_pos
        have hev_bnd : ∀ᶠ n in atTop,
            |((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0) x| ≤
              C * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^
                ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
          have hsmall : ∀ᶠ n in atTop, (φ n).rOut < δ / 4 :=
            (ContDiffBump.tendsto_rOut_shrinking hr0_pos).eventually (gt_mem_nhds (by linarith))
          filter_upwards [hsmall] with n hn
          let ε : ℝ := (φ n).rOut
          let a' : Fin d → ℝ := fun i ↦ a i + 2 * ε
          let b' : Fin d → ℝ := fun i ↦ b i - 2 * ε
          let gn : EuclideanSpace ℝ (Fin d) → ℝ :=
            (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g0
          have hgn_cd : ContDiff ℝ m gn := contDiff_infty.mp
            ((φ n).hasCompactSupport_normed.contDiff_convolution_left
              (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed hg0_int.locallyIntegrable) m
          have hball_sub : ∀ z ∈ euclidBox a' b', closedBall z ε ⊆ openEuclidBox a b := by
            intro z hz y hy i
            have hzi : a i + 2 * ε ≤ z.ofLp i ∧ z.ofLp i ≤ b i - 2 * ε := hz i
            have hdist : |y.ofLp i - z.ofLp i| ≤ ε := by
              have h1 : ‖y - z‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hy
              exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - z) i).trans h1
            rw [abs_le] at hdist
            have hε_pos : 0 < ε := (φ n).rOut_pos
            exact ⟨by linarith [hzi.1, hdist.1, hε_pos], by linarith [hzi.2, hdist.2, hε_pos]⟩
          have hx_box : x ∈ euclidBox a' b' := fun i ↦ by
            have h1 : δ ≤ min (x.ofLp i - a i) (b i - x.ofLp i) :=
              (min_le_left _ _).trans (Finset.inf'_le
                (f := fun j ↦ min (x.ofLp j - a j) (b j - x.ofLp j)) (Finset.mem_univ i))
            have hε4 : 2 * ε < δ := by dsimp only [ε]; linarith [hn, hδ]
            exact ⟨by linarith [h1.trans (min_le_left _ _), hε4],
              by linarith [h1.trans (min_le_right _ _), hε4]⟩
          have hderiv_bnd : ∀ z ∈ euclidBox a' b', ∀ α : Fin d → ℕ, ∑ i, α i ≤ m →
              |euclidMultiIndexDeriv α gn z| ≤ M := fun z hz α hα ↦ by
            obtain ⟨w, hwd, hwb⟩ := (memSobolevBall_iff.mp hg).2.2.2 α hα
            rw [interior_euclidBox] at hwd hwb
            exact abs_euclidMultiIndexDeriv_mollify_le hwd hwb hgb_open hg_meas_open (φ n)
              (hball_sub z hz)
          have hgn_xM : |gn x| ≤ M := by simpa using hderiv_bnd x hx_box 0 (by simp)
          have hsub_box : euclidBox a' b' ⊆ euclidBox a b := fun z hz i ↦
            ⟨by linarith [(hz i).1, (φ n).rOut_pos], by linarith [(hz i).2, (φ n).rOut_pos]⟩
          have hl2_gn : ProbabilityTheory.l2Norm (volume.restrict (euclidBox a' b')) gn ≤
              ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g := by
            refine le_trans ?_ (l2Norm_mollify_le hgb_open hg_meas_open (φ n))
            rw [ProbabilityTheory.l2Norm_def, ProbabilityTheory.l2Norm_def]
            exact Real.sqrt_le_sqrt (setIntegral_mono_set
              (((hgn_cd.continuous.pow 2) : Continuous fun z ↦ (gn z) ^ 2).continuousOn
                |>.integrableOn_compact (isCompact_euclidBox a b))
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun _ hz ↦ hsub_box hz))
          have hr0_half : ∀ i, r0 ≤ (b' i - a' i) / 2 := fun i ↦ by
            have hi : 4 * r0 ≤ b i - a i := by
              have hle_inf := Finset.inf'_le (s := Finset.univ) (f := fun j ↦ b j - a j)
                (Finset.mem_univ i)
              dsimp only [r0]; linarith
            have hδr0 : δ ≤ r0 := min_le_right _ _
            have hεr0 : ε < r0 / 4 := by dsimp only [ε]; linarith [hn, hδr0]
            dsimp only [a', b']; linarith
          have hopt := scale_opt_bound hm hA hB hM_pos hr0_pos
            (ProbabilityTheory.l2Norm_nonneg _ _) hgn_xM fun r hr hr_le ↦ by
              have hsm := smooth_eval_le_euclidBox hm hgn_cd hr (fun i ↦ hr_le.trans (hr0_half i))
                (fun z hz α hα ↦ hderiv_bnd z hz α hα.le) hx_box
              refine hsm.trans (add_le_add ?_ (by
                dsimp only [B]; linarith [show (∑ k : Fin m, |rayWeight m k|) *
                  ((d : ℝ) ^ m * (r ^ m * M)) = ((∑ k : Fin m, |rayWeight m k|) * (d : ℝ) ^ m) *
                    (r ^ m * M) by ring]))
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hl2_gn (Real.rpow_nonneg hr.le _)) hA
          exact hopt
        exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hx_tend) hev_bnd
      rwa [volume_restrict_openEuclidBox_eq] at hae_open

/-- Essential-supremum alias for `exists_ae_le_l2_rpow_of_memSobolevBall`. -/
theorem exists_essSup_le_l2_rpow_of_memSobolevBall {d m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 0 ≤ M)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ C > 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, MemSobolevBall m M (euclidBox a b) g →
      ∀ᵐ x ∂(volume.restrict (euclidBox a b)),
        |g x| ≤ C * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^
          ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) :=
  exists_ae_le_l2_rpow_of_memSobolevBall hm hM hab

/-- **Chen--Shen (1998, Lemma 2) / Multivariate $L^\infty$--$L^2$ Interpolation (continuous)**:
For $m \ge 1$, $M \ge 0$, and a bounded non-degenerate box $\prod_{i=1}^d [a_i, b_i]$
($a_i < b_i$), there exists $C > 0$ depending only on $d, m, M, a, b$ such that every continuous
$g \in W^{m,\infty}_M(\prod_i [a_i, b_i])$ satisfies
$|g(x)| \le C \|g\|_{L^2}^{2m/(2m+d)}$ everywhere on the closed box. -/
theorem exists_sup_le_l2_rpow_of_memSobolevBall {d m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 0 ≤ M)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ C > 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContinuousOn g (euclidBox a b) →
      MemSobolevBall m M (euclidBox a b) g → ∀ x ∈ euclidBox a b,
        |g x| ≤ C * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^
          ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) := by
  obtain ⟨C, hC, hae⟩ := exists_ae_le_l2_rpow_of_memSobolevBall hm hM hab
  refine ⟨C, hC, fun {g} hg_cont hg x hx ↦ ?_⟩
  set R : ℝ := C * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^
    ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)))
  by_contra hgt; push Not at hgt
  have hmem_nhds : {y | R < |g y|} ∈ 𝓝[euclidBox a b] x :=
    (hg_cont x hx).abs (Ioi_mem_nhds hgt)
  rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
  obtain ⟨ε, hε, hball⟩ := hmem_nhds
  have hx_cl : x ∈ closure (openEuclidBox a b) := by rwa [closure_openEuclidBox hab]
  obtain ⟨y, hy_open, hy_ball⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
  let U : Set (EuclideanSpace ℝ (Fin d)) := openEuclidBox a b ∩ ball x ε
  have hU_open : IsOpen U := (openEuclidBox_isOpen a b).inter isOpen_ball
  have hU_ne : U.Nonempty := ⟨y, hy_open, by rwa [mem_ball, dist_comm]⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_sub : U ⊆ euclidBox a b := inter_subset_left.trans (openEuclidBox_subset_euclidBox a b)
  have hU_null : volume U = 0 := by
    have hae' : ∀ᵐ z ∂volume, z ∈ euclidBox a b → |g z| ≤ R :=
      (ae_restrict_iff' (measurableSet_euclidBox a b)).mp (hae hg)
    have hsub_null : U ⊆ {z | ¬(z ∈ euclidBox a b → |g z| ≤ R)} := fun z hz hgood ↦
      (not_le.mpr (hball ⟨hz.2, hU_sub hz⟩)) (hgood (hU_sub hz))
    exact measure_mono_null hsub_null (ae_iff.mp hae')
  exact hU_pos.ne' hU_null

/-- Integral-of-square variant of `exists_sup_le_l2_rpow_of_memSobolevBall`:
$|g(x)| \le C \bigl(\int_{\prod_i [a_i, b_i]} g(y)^2\,dy\bigr)^{m/(2m+d)}$. -/
theorem exists_sup_le_setIntegral_sq_rpow_of_memSobolevBall {d m : ℕ} (hm : 1 ≤ m) {M : ℝ}
    (hM : 0 ≤ M) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ C > 0, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContinuousOn g (euclidBox a b) →
      MemSobolevBall m M (euclidBox a b) g → ∀ x ∈ euclidBox a b,
        |g x| ≤ C * (∫ y in euclidBox a b, (g y) ^ 2) ^
          ((m : ℝ) / (2 * (m : ℝ) + (d : ℝ))) := by
  obtain ⟨C, hC, hsup⟩ := exists_sup_le_l2_rpow_of_memSobolevBall hm hM hab
  refine ⟨C, hC, fun {g} hg_cont hg x hx ↦ ?_⟩
  have h1 := hsup hg_cont hg x hx
  rw [ProbabilityTheory.l2Norm_def, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    show (1 / 2 : ℝ) * ((2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ))) =
      (m : ℝ) / (2 * (m : ℝ) + (d : ℝ)) by ring] at h1
  exact h1

end BoxL2Interpolation

/-! ### 6. Non-Vacuity and Sharpness of the Interpolation Exponent -/

section NonvacuityAndSharpness

/-- Non-vacuity witness: on any bounded non-degenerate box in dimension $d \ge 1$, the Sobolev
ball $W^{m,\infty}_M(\prod_i [a_i, b_i])$ ($M > 0$) contains a smooth non-constant function. -/
theorem exists_nonconst_memSobolevBall {d m : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      MemSobolevBall m M (euclidBox a b) f ∧
      ∃ x ∈ euclidBox a b, ∃ y ∈ euclidBox a b, f x ≠ f y := by
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
  have hc_mem : c ∈ euclidBox a b := fun i ↦ by
    change a i ≤ (a i + b i) / 2 ∧ (a i + b i) / 2 ≤ b i
    exact ⟨by linarith [hab i], by linarith [hab i]⟩
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let R : ℝ := (Finset.univ.inf' hne fun i ↦ b i - a i) / 4
  have hR : 0 < R :=
    div_pos ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ sub_pos.mpr (hab i)) (by norm_num)
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R / 2, R, by linarith, by linarith⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ψ (x - c)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := ψ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hB_ex : ∃ B > 0, ∀ k ≤ m, ∀ x ∈ euclidBox a b, ‖iteratedFDeriv ℝ k g x‖ ≤ B := by
    have h1 : ∀ k : Fin (m + 1), ∃ Bk > 0, ∀ x ∈ euclidBox a b,
        ‖iteratedFDeriv ℝ (k : ℕ) g x‖ ≤ Bk := fun k ↦ by
      obtain ⟨Bk, hBk⟩ := (isCompact_euclidBox a b).exists_bound_of_continuousOn
        ((contDiff_infty.mp hg_cd (k : ℕ)).continuous_iteratedFDeriv le_rfl).continuousOn
      exact ⟨max Bk 1, by positivity, fun x hx ↦ (hBk x hx).trans (le_max_left _ _)⟩
    choose Bk hBk_pos hBk_le using h1
    exact ⟨∑ k : Fin (m + 1), Bk k, Finset.sum_pos (fun k _ ↦ hBk_pos k) ⟨0, Finset.mem_univ _⟩,
      fun k hk x hx ↦ (hBk_le ⟨k, Nat.lt_succ_of_le hk⟩ x hx).trans
        (Finset.single_le_sum (fun j _ ↦ (hBk_pos j).le) (Finset.mem_univ _))⟩
  obtain ⟨B, hB_pos, hB_le⟩ := hB_ex
  let f : EuclideanSpace ℝ (Fin d) → ℝ := (M / B) • g
  refine ⟨f, hg_cd.const_smul (M / B), ?_, c, hc_mem,
    WithLp.toLp 2 a, fun i ↦ ⟨le_rfl, (hab i).le⟩, ?_⟩
  · refine memSobolevBall_of_contDiff hM.le (measurableSet_euclidBox a b)
      (contDiff_infty.mp (hg_cd.const_smul (M / B)) m) fun x hx α hα ↦ ?_
    rw [euclidMultiIndexDeriv_const_smul α (M / B) (contDiff_infty.mp hg_cd _),
      Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos hM hB_pos)]
    have h1 := (abs_euclidMultiIndexDeriv_le_norm_iteratedFDeriv rfl
      (contDiff_infty.mp hg_cd _) x).trans (hB_le (∑ i, α i) hα x hx)
    exact (mul_le_mul_of_nonneg_left h1 (div_pos hM hB_pos).le).trans_eq
      (div_mul_cancel₀ M hB_pos.ne')
  · have hfc : f c = M / B := by
      simp [f, g, ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)]
    have hfa : f (WithLp.toLp 2 a) = 0 := by
      have hdist : R ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) - c‖ := by
        let i0 : Fin d := ⟨0, hd⟩
        have h1 : |((WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) - c).ofLp i0| ≤
            ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) - c‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 a - c) i0
        have h2 : 4 * R ≤ b i0 - a i0 := by
          have hle_inf := Finset.inf'_le (s := Finset.univ) (f := fun j ↦ b j - a j)
            (Finset.mem_univ i0)
          dsimp only [R]; linarith
        have h3 : |((WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) - c).ofLp i0| =
            (b i0 - a i0) / 2 := by
          change |a i0 - (a i0 + b i0) / 2| = (b i0 - a i0) / 2
          rw [show a i0 - (a i0 + b i0) / 2 = -((b i0 - a i0) / 2) by ring, abs_neg,
            abs_of_pos (by linarith [hab i0])]
        linarith
      simp [f, g, ψ.zero_of_le_dist (by simpa [dist_zero_right] using hdist)]
    rw [hfc, hfa]; exact (div_pos hM hB_pos).ne'

/-- Sharpness of the interpolation exponent $\frac{2m}{2m + d}$: for $d \ge 1$, $m \ge 1$,
$M > 0$, and any strictly larger exponent $s > \frac{2m}{2m + d}$, no constant $C \in \mathbb{R}$
satisfies $|g(x)| \le C \|g\|_{L^2(\prod_i [a_i, b_i])}^s$ uniformly over all smooth
$g \in W^{m,\infty}_M(\prod_i [a_i, b_i])$. -/
theorem not_exists_sup_le_l2_rpow_of_exponent_gt {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {M : ℝ} (hM : 0 < M) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {s : ℝ}
    (hs : (2 * (m : ℝ)) / (2 * (m : ℝ) + (d : ℝ)) < s) :
    ¬ ∃ C : ℝ, ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      MemSobolevBall m M (euclidBox a b) g → ∀ x ∈ euclidBox a b,
        |g x| ≤ C * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^ s := by
  rintro ⟨C, hC⟩
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
  have hc_mem : c ∈ euclidBox a b := fun i ↦ by
    change a i ≤ (a i + b i) / 2 ∧ (a i + b i) / 2 ≤ b i
    exact ⟨by linarith [hab i], by linarith [hab i]⟩
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hB_ex :
      ∃ B > 0, ∀ k ≤ m, ∀ u : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ k ψ u‖ ≤ B := by
    have h1 : ∀ k : Fin (m + 1), ∃ Bk > 0, ∀ u : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ (k : ℕ) ψ u‖ ≤ Bk := fun k ↦ by
      obtain ⟨Bk, hBk⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        |>.exists_bound_of_continuousOn
          ((contDiff_infty.mp ψ.contDiff (k : ℕ)).continuous_iteratedFDeriv le_rfl).continuousOn
      refine ⟨max Bk 1, by positivity, fun u ↦ ?_⟩
      by_cases hu : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
      · exact (hBk u hu).trans (le_max_left _ _)
      · have hzero : iteratedFDeriv ℝ (k : ℕ) ψ u = 0 := by
          have hev : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 u] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hu] with z hz
            have hlt : 1 < dist z 0 := not_le.mp (by simpa [mem_closedBall] using hz)
            exact ψ.zero_of_le_dist hlt.le
          have hiter := (hev.iteratedFDeriv (𝕜 := ℝ) (k : ℕ)).self_of_nhds
          simpa using hiter
        rw [hzero, norm_zero]; positivity
    choose Bk hBk_pos hBk_le using h1
    exact ⟨∑ k : Fin (m + 1), Bk k, Finset.sum_pos (fun k _ ↦ hBk_pos k) ⟨0, Finset.mem_univ _⟩,
      fun k hk u ↦ (hBk_le ⟨k, Nat.lt_succ_of_le hk⟩ u).trans
        (Finset.single_le_sum (fun j _ ↦ (hBk_pos j).le) (Finset.mem_univ _))⟩
  obtain ⟨B, hB_pos, hB_le⟩ := hB_ex
  let L0 : ℝ := ProbabilityTheory.l2Norm volume (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hL0_pos : 0 < L0 := by
    dsimp only [L0]; rw [ProbabilityTheory.l2Norm_def]
    refine Real.sqrt_pos.mpr ?_
    have hcs_sq : HasCompactSupport (fun u : EuclideanSpace ℝ (Fin d) ↦ (ψ u) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun u hu ↦ by
        have h1 : u ∈ Function.support ψ := fun h0 ↦ hu (by simp [h0])
        rw [ψ.support_eq, mem_ball_zero_iff] at h1
        simpa [mem_closedBall, dist_eq_norm, show ψ.rOut = 1 from rfl] using h1.le
    have hint_sq : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (ψ u) ^ 2) volume :=
      (ψ.continuous.pow 2).integrable_of_hasCompactSupport hcs_sq
    have hball_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by norm_num)⟩).ne'
        measure_ball_lt_top.ne
    calc 0 < ∫ _ in ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), (1 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]; exact hball_pos
      _ = ∫ u in ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), (ψ u) ^ 2 :=
          setIntegral_congr_fun measurableSet_ball fun u hu ↦ by
            simp [ψ.one_of_mem_closedBall (ball_subset_closedBall hu)]
      _ ≤ ∫ u, (ψ u) ^ 2 :=
          setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  let K : ℝ := M / B
  have hK_pos : 0 < K := div_pos hM hB_pos
  have hgap : 0 < s * ((m : ℝ) + (d : ℝ) / 2) - (m : ℝ) := by
    have hden : (0 : ℝ) < 2 * (m : ℝ) + (d : ℝ) := by positivity
    linarith [(div_lt_iff₀ hden).mp hs]
  let A_const : ℝ := max C 0 * (K * L0) ^ s
  let δ : ℝ := min (1 / 2) ((K / (A_const + 1)) ^ (1 / (s * ((m : ℝ) + (d : ℝ) / 2) - (m : ℝ))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ K * δ ^ m * ψ (δ⁻¹ • (x - c))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.mul (ψ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹))
  have hg_mem : MemSobolevBall m M (euclidBox a b) g := by
    refine memSobolevBall_of_contDiff hM.le (measurableSet_euclidBox a b)
      (contDiff_infty.mp hg_cd m) fun x _ α hα ↦ ?_
    have hcomp := euclidMultiIndexDeriv_comp_affine (fun _ : Fin d ↦ (1 : ℝ)) δ⁻¹ (-δ⁻¹ • c)
      (∑ i, α i) α rfl (contDiff_infty.mp ψ.contDiff _) x
    have hfn_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        ψ (-δ⁻¹ • c + δ⁻¹ • WithLp.toLp 2 fun i ↦ (1 : ℝ) * v.ofLp i)) =
        fun v ↦ ψ (δ⁻¹ • (v - c)) := by
      funext v; congr 1; ext i; simp [sub_eq_add_neg]; ring
    have hpt_eq :
        -δ⁻¹ • c + δ⁻¹ • WithLp.toLp 2 (fun i ↦ (1 : ℝ) * x.ofLp i) = δ⁻¹ • (x - c) := by
      ext i; simp [sub_eq_add_neg]; ring
    rw [hfn_eq, hpt_eq] at hcomp
    have hsub_cd : ContDiff ℝ (∑ i, α i : ℕ)
        (fun v : EuclideanSpace ℝ (Fin d) ↦ ψ (δ⁻¹ • (v - c))) :=
      (contDiff_infty.mp ψ.contDiff _).comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
    have hsm : euclidMultiIndexDeriv α g x =
        K * δ ^ m * ((δ⁻¹) ^ (∑ i, α i) * euclidMultiIndexDeriv α ψ (δ⁻¹ • (x - c))) := by
      change euclidMultiIndexDeriv α ((K * δ ^ m) • fun v ↦ ψ (δ⁻¹ • (v - c))) x = _
      rw [euclidMultiIndexDeriv_const_smul α (K * δ ^ m) hsub_cd,
        Pi.smul_apply, smul_eq_mul, hcomp, mul_one, Finset.prod_pow_eq_pow_sum]
    rw [hsm, abs_mul, abs_mul, abs_mul, abs_of_pos hK_pos, abs_of_pos (pow_pos hδ_pos m),
      abs_of_pos (pow_pos (inv_pos.mpr hδ_pos) _)]
    have hpow_le : δ ^ m * (δ⁻¹) ^ (∑ i, α i) ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hδ_pos _)]
      exact pow_le_pow_of_le_one hδ_pos.le hδ_le1 hα
    have hψ_le := (abs_euclidMultiIndexDeriv_le_norm_iteratedFDeriv rfl
      (contDiff_infty.mp ψ.contDiff _) (δ⁻¹ • (x - c))).trans (hB_le (∑ i, α i) hα _)
    calc K * δ ^ m * ((δ⁻¹) ^ (∑ i, α i) * |euclidMultiIndexDeriv α ψ (δ⁻¹ • (x - c))|)
        = K * (δ ^ m * (δ⁻¹) ^ (∑ i, α i)) *
            |euclidMultiIndexDeriv α ψ (δ⁻¹ • (x - c))| := by ring
      _ ≤ K * 1 * B := mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hK_pos.le) hψ_le
          (abs_nonneg _) (by positivity)
      _ = M := by simp [K, div_mul_cancel₀ M hB_pos.ne']
  have hl2_le : ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g ≤
      K * δ ^ ((m : ℝ) + (d : ℝ) / 2) * L0 := by
    have hsq : ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g ^ 2 ≤
        (K * δ ^ ((m : ℝ) + (d : ℝ) / 2) * L0) ^ 2 := by
      rw [ProbabilityTheory.l2Norm_sq]
      have hcs_sq : HasCompactSupport (fun x ↦ (g x) ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c δ) fun x hx ↦ by
          have hmem : δ⁻¹ • (x - c) ∈ Function.support ψ := fun h0 ↦ hx (by simp [g, h0])
          rw [ψ.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hδ_pos), inv_mul_lt_iff₀ hδ_pos] at hmem
          simpa [mem_closedBall, dist_eq_norm, show ψ.rOut = 1 from rfl] using hmem.le
      have hint_g : Integrable (fun x ↦ (g x) ^ 2) volume :=
        (hg_cd.continuous.pow 2).integrable_of_hasCompactSupport hcs_sq
      refine (setIntegral_le_integral hint_g
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq ?_
      have h1 : (∫ x, (g x) ^ 2) = (K * δ ^ m) ^ 2 * ∫ x, (ψ (δ⁻¹ • (x - c))) ^ 2 := by
        simp only [g, mul_pow, integral_const_mul]
      have h2 : (∫ x, (ψ (δ⁻¹ • (x - c))) ^ 2) = δ ^ d * ∫ u, (ψ u) ^ 2 := by
        rw [show (∫ x, (ψ (δ⁻¹ • (x - c))) ^ 2) = ∫ y, (ψ (δ⁻¹ • y)) ^ 2 from
            integral_sub_right_eq_self (fun y ↦ (ψ (δ⁻¹ • y)) ^ 2) c,
          ← setIntegral_univ, Measure.setIntegral_comp_smul_of_pos volume (fun u ↦ (ψ u) ^ 2) univ
            (inv_pos.mpr hδ_pos), finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul,
          Set.smul_set_univ₀ (inv_pos.mpr hδ_pos).ne', setIntegral_univ]
      have hd_sq : (δ ^ ((m : ℝ) + (d : ℝ) / 2)) ^ 2 = (δ ^ m) ^ 2 * δ ^ d := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ_pos.le,
          show ((m : ℝ) + (d : ℝ) / 2) * (2 : ℕ) = (2 * m + d : ℕ) by push_cast; ring,
          Real.rpow_natCast, pow_add, pow_mul]; ring
      dsimp only [L0]; rw [h1, h2, ← ProbabilityTheory.l2Norm_sq]
      calc (K * δ ^ m) ^ 2 * (δ ^ d * ProbabilityTheory.l2Norm volume ψ ^ 2)
          = K ^ 2 * ((δ ^ m) ^ 2 * δ ^ d) * ProbabilityTheory.l2Norm volume ψ ^ 2 := by ring
        _ = K ^ 2 * (δ ^ ((m : ℝ) + (d : ℝ) / 2)) ^ 2 *
              ProbabilityTheory.l2Norm volume ψ ^ 2 := by rw [hd_sq]
        _ = (K * δ ^ ((m : ℝ) + (d : ℝ) / 2) * ProbabilityTheory.l2Norm volume ψ) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hgc : |g c| = K * δ ^ m := by
    have hψ0 : ψ 0 = 1 := ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)
    rw [show g c = K * δ ^ m by simp [g, hψ0], abs_of_pos (mul_pos hK_pos (pow_pos hδ_pos m))]
  have hbound := hC hg_cd hg_mem c hc_mem
  rw [hgc] at hbound
  have hs_pos : 0 < s := lt_trans (by positivity) hs
  have hstep : K * δ ^ m ≤ A_const * δ ^ (s * ((m : ℝ) + (d : ℝ) / 2)) := by
    calc K * δ ^ m ≤ C * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^ s :=
          hbound
      _ ≤ max C 0 * (ProbabilityTheory.l2Norm (volume.restrict (euclidBox a b)) g) ^ s :=
          mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg (ProbabilityTheory.l2Norm_nonneg _ _) s)
      _ ≤ max C 0 * (K * δ ^ ((m : ℝ) + (d : ℝ) / 2) * L0) ^ s :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (ProbabilityTheory.l2Norm_nonneg _ _) hl2_le hs_pos.le)
            (le_max_right C 0)
      _ = A_const * δ ^ (s * ((m : ℝ) + (d : ℝ) / 2)) := by
          dsimp only [A_const]
          rw [show K * δ ^ ((m : ℝ) + (d : ℝ) / 2) * L0 = (K * L0) * δ ^ ((m : ℝ) + (d : ℝ) / 2)
              by ring,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ_pos.le _),
            ← Real.rpow_mul hδ_pos.le, mul_comm ((m : ℝ) + (d : ℝ) / 2) s, mul_assoc]
  have hδ_pow : δ ^ (s * ((m : ℝ) + (d : ℝ) / 2) - (m : ℝ)) ≤ K / (A_const + 1) := by
    calc δ ^ (s * ((m : ℝ) + (d : ℝ) / 2) - (m : ℝ))
        ≤ ((K / (A_const + 1)) ^ (1 / (s * ((m : ℝ) + (d : ℝ) / 2) - (m : ℝ)))) ^
            (s * ((m : ℝ) + (d : ℝ) / 2) - (m : ℝ)) :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hgap.le
      _ = K / (A_const + 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap.ne', Real.rpow_one]
  have hcontr : K ≤ A_const * (K / (A_const + 1)) := by
    have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos (m : ℝ))).mpr
      (by simpa [Real.rpow_natCast] using hstep)
    rw [mul_div_assoc, ← Real.rpow_sub hδ_pos] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left hδ_pow (by positivity))
  have hlt : A_const * (K / (A_const + 1)) < K := by
    have hA_nn : 0 ≤ A_const := by positivity
    rw [show A_const * (K / (A_const + 1)) = (A_const / (A_const + 1)) * K by ring]
    exact (mul_lt_iff_lt_one_left hK_pos).mpr ((div_lt_one (by linarith)).mpr (by linarith))
  linarith

end NonvacuityAndSharpness

end MeasureTheory
