/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Approximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.MedianNetwork

/-!
# Global Uniform ReLU Cube Approximation

This module establishes global uniform approximation of interior `C^{s, α}` functions on the unit
cube `[0, 1]^z` by deep ReLU neural networks, eliminating the Lebesgue-small trifling set via
shifted-grid median aggregation (`NeuralNetwork.ANN.medianRelu`).

## Main declarations

- `NeuralNetwork.closedCube`, `NeuralNetwork.openCube`, `NeuralNetwork.openCubeOpens`:
  symmetric closed and open cubes `[-R, R]^z` and `(-R, R)^z` in `EuclideanSpace ℝ (Fin z)`,
  together with convexity, openness, and inclusion lemmas.
- `NeuralNetwork.InInteriorCkHolderClass`, `NeuralNetwork.exists_inInteriorCkHolderClass`,
  `NeuralNetwork.exists_not_inInteriorCkHolderClass`: interior `C^{s, α}` smoothness class on
  `[0, 1]^z` with operator-norm derivative bounds and non-vacuity/negation witnesses.
- `NeuralNetwork.taylor_remainder_interiorCkHolder`: boundary-inclusive multivariate Taylor
  remainder estimate for `InInteriorCkHolderClass` up to all boundary points of `[0, 1]^z`.
- `NeuralNetwork.exists_ann_interiorCkHolder_uniform_approx`: global uniform ReLU cube
  approximation theorem on all of `[0, 1]^z` with depth `O_{z, s}(m + 1)`, parameter count
  `O_{z, s}(K ^ z + m + 1)`, global output bound `B₀`, and uniform error
  `O_{z, s}(B₀ * (K ^ (-(s + α)) + 4⁻¹ ^ m))`.

## References

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*,
  Neural Networks 94 (2017), 103–114.
- J. Lu, Z. Shen, H. Yang, S. Zhang, *Deep network approximation for smooth functions*,
  SIAM J. Math. Anal. 53 (2021), 5465–5506.
* Jifan Zhang, Miklos Racz, Suqi Liu, *Toward a Unified Statistical Theory of Multi-View
  Pretraining for Neural Knowledge Graph Learning*, arXiv:2607.26346 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix BigOperators ContDiff Topology
open MeasureTheory Filter Set

namespace NeuralNetwork

/-! ### Cubes, Interior `C^{s, α}` Functions, and Global Uniform Cube Approximation -/

/-- Closed cube `[-R, R]^z` in `EuclideanSpace ℝ (Fin z)`. -/
def closedCube (z : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin z)) :=
  {x | ∀ i : Fin z, x i ∈ Set.Icc (-R) R}

lemma closedCube_def (z : ℕ) (R : ℝ) :
    closedCube z R = {x : EuclideanSpace ℝ (Fin z) | ∀ i : Fin z, x i ∈ Set.Icc (-R) R} := by
  unfold closedCube; rfl

@[simp, grind =]
theorem mem_closedCube_iff {z : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin z)} :
    x ∈ closedCube z R ↔ ∀ i : Fin z, x i ∈ Set.Icc (-R) R := by unfold closedCube; rfl

/-- Open cube `(-R, R)^z` in `EuclideanSpace ℝ (Fin z)`. -/
def openCube (z : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin z)) :=
  {x | ∀ i : Fin z, x i ∈ Set.Ioo (-R) R}

lemma openCube_def (z : ℕ) (R : ℝ) :
    openCube z R = {x : EuclideanSpace ℝ (Fin z) | ∀ i : Fin z, x i ∈ Set.Ioo (-R) R} := by
  unfold openCube; rfl

@[simp, grind =]
theorem mem_openCube_iff {z : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin z)} :
    x ∈ openCube z R ↔ ∀ i : Fin z, x i ∈ Set.Ioo (-R) R := by unfold openCube; rfl

/-- The open cube `openCube z R` is open in `EuclideanSpace ℝ (Fin z)`. -/
theorem isOpen_openCube (z : ℕ) (R : ℝ) : IsOpen (openCube z R) := by
  rw [show openCube z R = ⋂ i : Fin z, (fun x : EuclideanSpace ℝ (Fin z) ↦ x i) ⁻¹' Set.Ioo (-R) R
    by ext x; simp [openCube_def]]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin z ↦ ℝ) i)

/-- The open cube `openCube z R` is convex. -/
theorem convex_openCube (z : ℕ) (R : ℝ) : Convex ℝ (openCube z R) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Ioo (-R) R (hx i) (hy i) ha hb hab

/-- The closed cube `closedCube z R` is convex. -/
theorem convex_closedCube (z : ℕ) (R : ℝ) : Convex ℝ (closedCube z R) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-R) R (hx i) (hy i) ha hb hab

/-- Inclusion `openCube z R ⊆ closedCube z R`. -/
theorem openCube_subset_closedCube (z : ℕ) (R : ℝ) : openCube z R ⊆ closedCube z R :=
  fun _ hx i ↦ Set.Ioo_subset_Icc_self (hx i)

/-- Bundled `TopologicalSpace.Opens` version of `openCube z R`. -/
def openCubeOpens (z : ℕ) (R : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin z)) :=
  ⟨openCube z R, isOpen_openCube z R⟩

lemma openCubeOpens_def (z : ℕ) (R : ℝ) :
    openCubeOpens z R = ⟨openCube z R, isOpen_openCube z R⟩ := by unfold openCubeOpens; rfl

@[simp, grind =]
theorem coe_openCubeOpens (z : ℕ) (R : ℝ) :
    ((openCubeOpens z R : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin z))) :
      Set (EuclideanSpace ℝ (Fin z))) = openCube z R := by unfold openCubeOpens; rfl

@[simp, grind =]
theorem mem_openCubeOpens_iff {z : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin z)} :
    x ∈ openCubeOpens z R ↔ ∀ i : Fin z, x i ∈ Set.Ioo (-R) R := by
  unfold openCubeOpens openCube; rfl

/-- Interior `C^{s, α}` smoothness class on `unitCube z`: `f` is continuous and bounded by `B₀` on
`[0, 1]^z`, `C^s` on `(0, 1)^z` with derivatives up to order `s` bounded in operator norm by `B₀`,
and its `s`-th derivative is `α`-Hölder on `(0, 1)^z` with constant `B₀`. -/
def InInteriorCkHolderClass (z s : ℕ) (α B₀ : ℝ) (f : EuclideanSpace ℝ (Fin z) → ℝ) : Prop :=
  ContinuousOn f (unitCube z) ∧ (∀ x ∈ unitCube z, |f x| ≤ B₀) ∧
  ContDiffOn ℝ s f {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} ∧
  (∀ k ≤ s, ∀ x ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1},
    ‖iteratedFDeriv ℝ k f x‖ ≤ B₀) ∧
  (∀ x ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1},
    ∀ y ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1},
      ‖iteratedFDeriv ℝ s f x - iteratedFDeriv ℝ s f y‖ ≤ B₀ * ‖x - y‖ ^ α)

@[simp, grind =]
theorem inInteriorCkHolderClass_iff (z s : ℕ) (α B₀ : ℝ) (f : EuclideanSpace ℝ (Fin z) → ℝ) :
    InInteriorCkHolderClass z s α B₀ f ↔
      ContinuousOn f (unitCube z) ∧ (∀ x ∈ unitCube z, |f x| ≤ B₀) ∧
      ContDiffOn ℝ s f {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} ∧
      (∀ k ≤ s, ∀ x ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1},
        ‖iteratedFDeriv ℝ k f x‖ ≤ B₀) ∧
      (∀ x ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1},
        ∀ y ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1},
          ‖iteratedFDeriv ℝ s f x - iteratedFDeriv ℝ s f y‖ ≤ B₀ * ‖x - y‖ ^ α) := by
  unfold InInteriorCkHolderClass; rfl

/-- Non-vacuity witness: `InInteriorCkHolderClass z s α B₀` is inhabited for all `0 ≤ B₀`. -/
theorem exists_inInteriorCkHolderClass (z s : ℕ) (α : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ f, InInteriorCkHolderClass z s α B₀ f := by
  refine ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦ by simpa using hB₀, contDiffOn_const,
    fun k _ x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · cases k with
    | zero => simpa [norm_iteratedFDeriv_zero] using hB₀
    | succ k' =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]; exact hB₀
  · have heq : iteratedFDeriv ℝ s (fun _ : EuclideanSpace ℝ (Fin z) ↦ (0 : ℝ)) x =
        iteratedFDeriv ℝ s (fun _ : EuclideanSpace ℝ (Fin z) ↦ (0 : ℝ)) y := by
      cases s with
      | zero => ext; simp
      | succ k' =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, Pi.zero_apply]
    rw [heq, sub_self, norm_zero]; exact mul_nonneg hB₀ (Real.rpow_nonneg (norm_nonneg _) _)

/-- Negative witness: a constant exceeding `B₀` fails `InInteriorCkHolderClass z s α B₀`. -/
theorem exists_not_inInteriorCkHolderClass (z s : ℕ) (α B₀ : ℝ) :
    ∃ f, ¬ InInteriorCkHolderClass z s α B₀ f := by
  refine ⟨fun _ ↦ |B₀| + 1, fun hf ↦ ?_⟩
  have hbd := hf.2.1 0 (fun _ ↦ by simp [Set.mem_Icc])
  rw [abs_of_nonneg (by positivity)] at hbd; linarith [le_abs_self B₀]

private lemma isOpen_openUnitCube (z : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin z) | ∀ i : Fin z, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [show {x : EuclideanSpace ℝ (Fin z) | ∀ i : Fin z, x i ∈ Set.Ioo (0 : ℝ) 1} =
      ⋂ i : Fin z, (fun x : EuclideanSpace ℝ (Fin z) ↦ x i) ⁻¹' Set.Ioo (0 : ℝ) 1 by ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin z ↦ ℝ) i)

private lemma radialWeight_spec :
    (∀ n : ℕ, 0 < (1 - 1 / ((n : ℝ) + 2)) ∧ (1 - 1 / ((n : ℝ) + 2)) < 1) ∧
      Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp; push_cast; ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

private lemma taylor_remainder_interior_pt {z s : ℕ} {α B₀ : ℝ} (hα : 0 < α) (hB₀ : 0 ≤ B₀)
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : InInteriorCkHolderClass z s α B₀ f)
    {c y : EuclideanSpace ℝ (Fin z)}
    (hc : c ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1})
    (hy : y ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}) :
    |∑ k ∈ Finset.range (s + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ y - c) - f y| ≤
      (s.factorial : ℝ)⁻¹ * B₀ * ‖y - c‖ ^ ((s : ℝ) + α) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c + t • (y - c) ∈ {x : EuclideanSpace ℝ (Fin z) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} :=
    fun t ht i ↦ by
      rw [show (c + t • (y - c)) i = (1 - t) * c i + t * y i by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring]
      exact convex_Ioo (0 : ℝ) 1 (hc i) (hy i) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [abs_sub_comm]
  cases s with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_mul, iteratedFDeriv_zero_apply, Nat.cast_zero]
    have hnorm0 : ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f c‖ = |f y - f c| := by
      rw [show iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f c =
          ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin z)) (f y - f c) by
          ext; simp [iteratedFDeriv_zero_apply],
        ContinuousMultilinearMap.norm_constOfIsEmpty, Real.norm_eq_abs]
    rw [← hnorm0]; exact hf.2.2.2.2 y hy c hc
  | succ s' =>
    have hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ (s' + 1 : ℕ∞) f (c + t • (y - c)) := fun t ht ↦ by
      simpa using hf.2.2.1.contDiffAt ((isOpen_openUnitCube z).mem_nhds (hseg t ht))
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := c) (y := y - c)
      (n := s') (by simpa using hcont)
    rw [add_sub_cancel] at htay
    have hint1 : ∫ t in (0 : ℝ)..1, (1 - t) ^ s' = ((s' + 1 : ℕ) : ℝ)⁻¹ := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ s') (1 : ℝ)
        (a := 0) (b := 1)
      simp only [sub_self, sub_zero] at hsub; rw [hsub, integral_pow]; norm_num
    have hfac : ((s' + 1).factorial : ℝ)⁻¹ = (s'.factorial : ℝ)⁻¹ * ((s' + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    have hint_f : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) (fun _ ↦ y - c))
        volume 0 1 := ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h2 := ContinuousAt.comp (g := fun p ↦ iteratedFDeriv ℝ (s' + 1) f p)
        (f := fun u : ℝ ↦ c + u • (y - c))
        ((hcont t ht).continuousAt_iteratedFDeriv (k := s' + 1) (by exact_mod_cast le_rfl))
        (by fun_prop)
      have h3 := (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (s' + 1) ↦ EuclideanSpace ℝ (Fin z)) ℝ (fun _ ↦ y - c)).continuous
        |>.continuousAt.comp h2
      exact ((by fun_prop : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ s') t).mul h3).continuousWithinAt
    have hint_c : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c)) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow s' |>.mul continuous_const).intervalIntegrable 0 1
    have hdiff : f y - ∑ k ∈ Finset.range (s' + 1 + 1),
          (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ y - c) =
        (s'.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ s' *
          (iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) (fun _ ↦ y - c) -
            iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c)) := by
      rw [Finset.sum_range_succ, htay]; simp only [smul_eq_mul]
      have hlast : ((s' + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c) =
          (s'.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
            (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c) := by
        rw [intervalIntegral.integral_mul_const, hint1, hfac, mul_assoc]
      have hcongr : ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) (fun _ ↦ y - c) -
              (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c)) =
          ∫ t in (0 : ℝ)..1, (1 - t) ^ s' *
            (iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) (fun _ ↦ y - c) -
              iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hlast, ← hcongr, intervalIntegral.integral_sub hint_f hint_c]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    set lam := ((s' + 1 : ℕ) : ℝ) + α
    have hlam_pos : 0 < lam := by positivity
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(1 - t) ^ s' * (iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) (fun _ ↦ y - c) -
          iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c))‖ ≤
        (1 - t) ^ s' * (B₀ * ‖y - c‖ ^ lam) := fun t ht ↦ by
      have h1mt : 0 ≤ (1 - t) ^ s' := pow_nonneg (sub_nonneg.mpr ht.2) _
      rw [norm_mul, Real.norm_of_nonneg h1mt]; refine mul_le_mul_of_nonneg_left ?_ h1mt
      have hop := (iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) -
        iteratedFDeriv ℝ (s' + 1) f c).le_opNorm (fun _ ↦ y - c)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
      have hdist : ‖(c + t • (y - c)) - c‖ ≤ ‖y - c‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hcomb : ‖y - c‖ ^ α * ‖y - c‖ ^ (s' + 1) = ‖y - c‖ ^ lam := by
        by_cases hyc : ‖y - c‖ = 0
        · rw [hyc, Real.zero_rpow hlam_pos.ne', zero_pow (Nat.succ_ne_zero s'), mul_zero]
        · rw [← Real.rpow_natCast ‖y - c‖ (s' + 1),
            ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyc)), add_comm]
      exact hop.trans ((mul_le_mul_of_nonneg_right
        ((hf.2.2.2.2 _ (hseg t ht) c hc).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hdist hα.le) hB₀))
        (pow_nonneg (norm_nonneg _) _)).trans_eq (by rw [mul_assoc, hcomb]))
    have hint_diff : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ s' *
        (iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) (fun _ ↦ y - c) -
          iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c))) volume 0 1 := by
      have hcongr : (fun t : ℝ ↦ (1 - t) ^ s' *
            (iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) (fun _ ↦ y - c) -
              iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c))) =
          fun t : ℝ ↦
            (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f (c + t • (y - c)) (fun _ ↦ y - c) -
            (1 - t) ^ s' * iteratedFDeriv ℝ (s' + 1) f c (fun _ ↦ y - c) := by ext t; ring
      rw [hcongr]; exact hint_f.sub hint_c
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ s' * (B₀ * ‖y - c‖ ^ lam)) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow s' |>.mul continuous_const).intervalIntegrable
        0 1
    have hnorm_int := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one hint_diff.norm hint_rhs hpt)
    rw [Real.norm_eq_abs] at hnorm_int
    have hmul_int : ∫ u in (0 : ℝ)..1, (1 - u) ^ s' * (B₀ * ‖y - c‖ ^ lam) =
        (∫ u in (0 : ℝ)..1, (1 - u) ^ s') * (B₀ * ‖y - c‖ ^ lam) :=
      intervalIntegral.integral_mul_const (B₀ * ‖y - c‖ ^ lam) (fun u : ℝ ↦ (1 - u) ^ s')
    rw [hmul_int, hint1] at hnorm_int
    exact (mul_le_mul_of_nonneg_left hnorm_int
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by rw [hfac]; ring)

/-- **Boundary-inclusive multivariate Taylor remainder bound for `InInteriorCkHolderClass`.**
For `0 < α`, `0 ≤ B₀`, `hf : InInteriorCkHolderClass z s α B₀ f`, any interior anchor
`c ∈ (0, 1)^z`, and ANY point `x ∈ unitCube z` (including boundary points of `[0, 1]^z`), the
degree-`s` Taylor polynomial around `c` approximates `f x` to within
`(s!)⁻¹ * B₀ * ‖x - c‖ ^ (s + α)`. -/
theorem taylor_remainder_interiorCkHolder {z s : ℕ} {α B₀ : ℝ} (hα : 0 < α) (hB₀ : 0 ≤ B₀)
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : InInteriorCkHolderClass z s α B₀ f)
    {c x : EuclideanSpace ℝ (Fin z)}
    (hc : c ∈ {p : EuclideanSpace ℝ (Fin z) | ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1})
    (hx : x ∈ unitCube z) :
    |∑ k ∈ Finset.range (s + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ x - c) - f x| ≤
      (s.factorial : ℝ)⁻¹ * B₀ * ‖x - c‖ ^ ((s : ℝ) + α) := by
  let θ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let y : ℕ → EuclideanSpace ℝ (Fin z) := fun n ↦ c + θ n • (x - c)
  obtain ⟨hθ_mem, hθ_tend⟩ := radialWeight_spec
  have hy_open : ∀ n, y n ∈ {p : EuclideanSpace ℝ (Fin z) | ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1} :=
    fun n i ↦ by
      have hci := hc i; have hxi := hx i; have hθn := hθ_mem n
      rw [show y n i = (1 - θ n) * c i + θ n * x i by
        simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring]
      exact ⟨by nlinarith [hci.1, hxi.1, hθn.1, hθn.2], by nlinarith [hci.2, hxi.2, hθn.1, hθn.2]⟩
  have hy_tend : Tendsto y atTop (𝓝 x) := by
    have h : Tendsto (fun n : ℕ ↦ c + (1 - 1 / ((n : ℝ) + 2)) • (x - c)) atTop
        (𝓝 (c + (1 : ℝ) • (x - c))) :=
      (tendsto_const_nhds (x := c)).add (hθ_tend.smul (tendsto_const_nhds (x := x - c)))
    simpa [y, θ, one_smul, add_sub_cancel] using h
  have hfy_tend : Tendsto (fun n ↦ f (y n)) atTop (𝓝 (f x)) :=
    (hf.1 x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tend
      (Eventually.of_forall fun n i ↦ Set.Ioo_subset_Icc_self (hy_open n i)))
  let P : EuclideanSpace ℝ (Fin z) → ℝ := fun u ↦
    ∑ k ∈ Finset.range (s + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c (fun _ ↦ u - c)
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  refine le_of_tendsto' (((hP_cont.tendsto x).comp hy_tend |>.sub hfy_tend).abs) fun n ↦ ?_
  have hθn := hθ_mem n
  have hnorm_le : ‖y n - c‖ ≤ ‖x - c‖ := by
    rw [show y n - c = θ n • (x - c) by simp [y], norm_smul, Real.norm_of_nonneg hθn.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hθn.2.le
  exact (taylor_remainder_interior_pt hα hB₀ hf hc (hy_open n)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by positivity)) (by positivity))

private lemma shift_good_majority {z K : ℕ} (hK : 4 ≤ K)
    {x : EuclideanSpace ℝ (Fin z)} (hx : x ∈ unitCube z) :
    let δ : ℝ := 1 / (((8 * z + 8 : ℕ) : ℝ) * K)
    let ψ : Fin (2 * z + 1) → EuclideanSpace ℝ (Fin z) := fun t ↦
      WithLp.toLp 2 (fun j ↦ (1 / 2 : ℝ) * x j +
        ((1 / 4 : ℝ) + (t.val : ℝ) / (((4 * z + 4 : ℕ) : ℝ) * K)))
    (∀ t, ψ t ∈ unitCube z) ∧
      ∃ S : Finset (Fin (2 * z + 1)), z + 1 ≤ S.card ∧ ∀ t ∈ S, ψ t ∉ triflingSet z K δ := by
  classical
  intro δ ψ
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h4z4 : (0 : ℝ) < (4 * z + 4 : ℕ) := by exact_mod_cast (by omega : 0 < 4 * z + 4)
  have h8z8 : (0 : ℝ) < (8 * z + 8 : ℕ) := by exact_mod_cast (by omega : 0 < 8 * z + 8)
  have hψ_cube : ∀ t : Fin (2 * z + 1), ψ t ∈ unitCube z := fun t j ↦ by
    have hxj := hx j
    have ht_hi : (t.val : ℝ) / (((4 * z + 4 : ℕ) : ℝ) * K) ≤ 1 / 4 := by
      rw [div_le_iff₀ (mul_pos h4z4 hKpos)]
      have ht_le : (t.val : ℝ) ≤ 2 * (z : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp t.isLt
      have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
      rw [show ((4 * z + 4 : ℕ) : ℝ) = 4 * (z : ℝ) + 4 by push_cast; ring]; nlinarith
    have ht_lo : 0 ≤ (t.val : ℝ) / (((4 * z + 4 : ℕ) : ℝ) * K) := by positivity
    exact ⟨by change 0 ≤ (1 / 2 : ℝ) * x j + _; linarith [hxj.1],
      by change (1 / 2 : ℝ) * x j + _ ≤ 1; linarith [hxj.2]⟩
  refine ⟨hψ_cube, ?_⟩
  have hpair : ∀ (j : Fin z) (t₁ t₂ : Fin (2 * z + 1)), t₁.val < t₂.val →
      ψ t₁ j ∈ triflingSet1D K δ → ψ t₂ j ∈ triflingSet1D K δ → False := by
    intro j t₁ t₂ hlt ht₁ ht₂
    rw [triflingSet1D_def] at ht₁ ht₂
    simp only [Set.mem_iUnion, Finset.mem_Ico] at ht₁ ht₂
    rcases ht₁ with ⟨r₁, _, hr₁_lo, hr₁_hi⟩; rcases ht₂ with ⟨r₂, _, hr₂_lo, hr₂_hi⟩
    have hm1_lo : (r₁ : ℝ) - K * δ < K * ψ t₁ j := by
      have := mul_lt_mul_of_pos_left hr₁_lo hKpos; field_simp [hKpos.ne'] at this ⊢; linarith
    have hm2_lo : (r₂ : ℝ) - K * δ < K * ψ t₂ j := by
      have := mul_lt_mul_of_pos_left hr₂_lo hKpos; field_simp [hKpos.ne'] at this ⊢; linarith
    have hm1_hi : K * ψ t₁ j < r₁ := mul_comm (K : ℝ) _ ▸ (lt_div_iff₀ hKpos).mp hr₁_hi
    have hm2_hi : K * ψ t₂ j < r₂ := mul_comm (K : ℝ) _ ▸ (lt_div_iff₀ hKpos).mp hr₂_hi
    have hKδ : (K : ℝ) * δ = 1 / ((8 * z + 8 : ℕ) : ℝ) := by
      dsimp [δ]; field_simp [hKpos.ne', h8z8.ne']
    have hdiff : (K : ℝ) * ψ t₂ j - (K : ℝ) * ψ t₁ j =
        ((t₂.val : ℝ) - (t₁.val : ℝ)) / ((4 * z + 4 : ℕ) : ℝ) := by
      change (K : ℝ) * ((1 / 2 : ℝ) * x j +
          (1 / 4 + (t₂.val : ℝ) / (((4 * z + 4 : ℕ) : ℝ) * K))) -
        (K : ℝ) * ((1 / 2 : ℝ) * x j +
          (1 / 4 + (t₁.val : ℝ) / (((4 * z + 4 : ℕ) : ℝ) * K))) = _
      field_simp [hKpos.ne', h4z4.ne']; ring
    have h8eq : ((8 * z + 8 : ℕ) : ℝ) = 2 * ((4 * z + 4 : ℕ) : ℝ) := by push_cast; ring
    have ht_ge1 : (1 : ℝ) ≤ (t₂.val : ℝ) - (t₁.val : ℝ) := by
      have : (t₁.val : ℝ) + 1 ≤ (t₂.val : ℝ) := by exact_mod_cast hlt
      linarith
    have ht_le2z : (t₂.val : ℝ) - (t₁.val : ℝ) ≤ 2 * (z : ℝ) := by
      have : (t₂.val : ℝ) ≤ 2 * (z : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp t₂.isLt
      linarith [Nat.cast_nonneg (α := ℝ) t₁.val]
    have hr_gt0 : (0 : ℝ) < (r₂ : ℝ) - (r₁ : ℝ) := by
      have : 1 / ((8 * z + 8 : ℕ) : ℝ) ≤
          ((t₂.val : ℝ) - (t₁.val : ℝ)) / ((4 * z + 4 : ℕ) : ℝ) - 1 / ((8 * z + 8 : ℕ) : ℝ) := by
        rw [h8eq]; field_simp [h4z4.ne']; linarith
      linarith
    have hr_ge1 : (1 : ℝ) ≤ (r₂ : ℝ) - (r₁ : ℝ) := by
      have hr_lt : r₁ < r₂ := by exact_mod_cast sub_pos.mp hr_gt0
      have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hr_lt
      linarith
    have hup : ((t₂.val : ℝ) - (t₁.val : ℝ)) / ((4 * z + 4 : ℕ) : ℝ) +
        1 / ((8 * z + 8 : ℕ) : ℝ) < 1 := by
      rw [h8eq, div_add_div _ _ h4z4.ne' (by positivity), div_lt_one (by positivity),
        show ((4 * z + 4 : ℕ) : ℝ) = 4 * (z : ℝ) + 4 by push_cast; ring]; nlinarith
    linarith
  have hcard_j : ∀ j : Fin z,
      (Finset.univ.filter fun t : Fin (2 * z + 1) ↦ ψ t j ∈ triflingSet1D K δ).card ≤ 1 := by
    intro j; rw [Finset.card_le_one_iff]; intro t₁ t₂ ht₁ ht₂; by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
    · exact hpair j t₁ t₂ hlt (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
    · exact hpair j t₂ t₁ hlt (Finset.mem_filter.mp ht₂).2 (Finset.mem_filter.mp ht₁).2
  let bad := Finset.univ.filter fun t : Fin (2 * z + 1) ↦ ψ t ∈ triflingSet z K δ
  let good := Finset.univ.filter fun t : Fin (2 * z + 1) ↦ ψ t ∉ triflingSet z K δ
  have hbad_sub : bad ⊆ Finset.univ.biUnion
      (fun j : Fin z ↦ Finset.univ.filter fun t : Fin (2 * z + 1) ↦ ψ t j ∈ triflingSet1D K δ) :=
    fun t ht ↦ by
      have htr := (Finset.mem_filter.mp ht).2; rw [triflingSet_def] at htr
      rcases Set.mem_iUnion.mp htr.2 with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hj⟩⟩
  have hbad_le : bad.card ≤ z := (Finset.card_le_card hbad_sub).trans
    (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ ↦ hcard_j j).trans_eq (by simp)))
  have htot : good.card + bad.card = 2 * z + 1 := by
    simpa [good, bad] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun t : Fin (2 * z + 1) ↦ ψ t ∉ triflingSet z K δ)
  exact ⟨good, by omega, fun t ht ↦ (Finset.mem_filter.mp ht).2⟩

private lemma clamp_anchor_error {K : ℕ} (hK : 4 ≤ K) {x ψ q τ : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hψ : ψ = (1 / 2 : ℝ) * x + τ) (hq : |ψ - q / K| ≤ 1 / K) :
    let c := max (1 / (2 * (K : ℝ))) (min (1 - 1 / (2 * (K : ℝ))) (2 * (q / K - τ)))
    c ∈ Set.Ioo (0 : ℝ) 1 ∧ |x - c| ≤ 5 / (2 * (K : ℝ)) ∧ |x - c| ≤ 1 := by
  intro c
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  set η : ℝ := 1 / (2 * (K : ℝ))
  have hη_le : η ≤ 1 / 8 := by
    dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _),
      lt_of_le_of_lt (max_le (by linarith [hη_le]) (min_le_left _ _))
        (sub_lt_self 1 (by positivity))⟩
  set u : ℝ := 2 * (q / K - τ)
  have hxu : |x - u| ≤ 2 / (K : ℝ) := by
    rw [show x - u = 2 * (ψ - q / K) by rw [hψ]; dsimp [u]; ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hq zero_le_two).trans_eq (by ring)
  set cx : ℝ := max η (min (1 - η) x)
  have hη_lt : η ≤ 1 - η := by linarith
  have hxcx : |x - cx| ≤ η := by
    dsimp [cx]; rw [abs_le]; have h0η : 0 ≤ η := by positivity
    rcases lt_or_ge x η with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1.le]; exact ⟨by linarith [hx.1], by linarith⟩
    · rcases le_or_gt x (1 - η) with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_left h2.le, max_eq_right hη_lt]; exact ⟨by linarith, by linarith [hx.2]⟩
  have hcx_c : |cx - c| ≤ |x - u| := by
    have h1 : ∀ a b d : ℝ, |min d a - min d b| ≤ |a - b| := fun a b d ↦ by
      rw [abs_le]; constructor <;>
        rcases le_total d a with ha | ha <;> rcases le_total d b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb] <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have h2 : ∀ a b d : ℝ, |max d a - max d b| ≤ |a - b| := fun a b d ↦ by
      rw [abs_le]; constructor <;>
        rcases le_total d a with ha | ha <;> rcases le_total d b with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb] <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    exact (h2 (min (1 - η) x) (min (1 - η) u) η).trans (h1 x u (1 - η))
  have h5 : |x - c| ≤ 5 / (2 * (K : ℝ)) := by
    have htri : |x - c| ≤ |x - cx| + |cx - c| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x - cx) (cx - c)
    have hsum : η + 2 / (K : ℝ) = 5 / (2 * (K : ℝ)) := by dsimp [η]; field_simp [hKpos.ne']; ring
    linarith [htri, hxcx, hcx_c.trans hxu]
  exact ⟨hc_Ioo, h5, h5.trans (by rw [div_le_one (by positivity)]; linarith)⟩

private lemma dims_concRelu_eq_of_dims_eq {d : ℕ} {Φ₁ Φ₂ Ψ₁ Ψ₂ : ANN}
    (h₁ : Φ₁.inDim = d) (h₂ : Φ₂.outDim = d) (h₁' : Ψ₁.inDim = d) (h₂' : Ψ₂.outDim = d)
    (hd₁ : Φ₁.dims = Ψ₁.dims) (hd₂ : Φ₂.dims = Ψ₂.dims) :
    (ANN.concRelu Φ₁ Φ₂ h₁ h₂).dims = (ANN.concRelu Ψ₁ Ψ₂ h₁' h₂').dims := by
  have hlen₁ : Φ₁.length = Ψ₁.length := by
    have := congrArg List.length hd₁; rw [ANN.length_dims, ANN.length_dims] at this; omega
  have hlen₂ : Φ₂.length = Ψ₂.length := by
    have := congrArg List.length hd₂; rw [ANN.length_dims, ANN.length_dims] at this; omega
  rw [ANN.dims_eq_ofFn_dimAt, ANN.dims_eq_ofFn_dimAt]
  refine List.ext_getElem (by simp [ANN.length_concRelu, hlen₁, hlen₂]) fun j hj₁ hj₂ ↦ ?_
  simp only [List.getElem_ofFn]
  have hdi : ∀ (A B : ANN) (ha : A.inDim = d) (hb : B.outDim = d) (k : ℕ),
      (ANN.concRelu A B ha hb).dimAt k =
        if k < B.length then B.dimAt k
        else if k = B.length then 2 * d
        else A.dimAt (k - B.length) := fun A B ha hb k ↦ by
    have h1 := ANN.dimAt_comp (A.comp (ANN.idRelu d) (ha.trans (ANN.outDim_idRelu d).symm)) B
      ((ANN.inDim_idRelu d).trans hb.symm) k
    change (ANN.concRelu A B ha hb).dimAt k = _ at h1
    rw [h1]; by_cases hk : k < B.length
    · simp [hk]
    · simp only [hk, ↓reduceIte]; rw [ANN.dimAt_comp, ANN.length_idRelu]
      by_cases hkeq : k = B.length
      · subst hkeq; simp [show B.length + 1 - B.length = 1 by omega, ANN.dimAt_idRelu_one]
      · simp [hkeq, show ¬ (k + 1 - B.length < 2) by omega,
          show k + 1 - B.length + 1 - 2 = k - B.length by omega]
  rw [hdi Φ₁ Φ₂ h₁ h₂ j, hdi Ψ₁ Ψ₂ h₁' h₂' j, hlen₂]
  split_ifs
  · exact ANN.dimAt_eq_of_dims_eq hd₂ j
  · rfl
  · exact ANN.dimAt_eq_of_dims_eq hd₁ (j - Ψ₂.length)

private lemma realizeAt_parallel₂ (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) (a : ℝ → ℝ)
    {m₁ n₁ m₂ n₂ : ℕ} (hin₁ : Φ₁.inDim = m₁) (hout₁ : Φ₁.outDim = n₁)
    (hin₂ : Φ₂.inDim = m₂) (hout₂ : Φ₂.outDim = n₂)
    (hin₁₂ : (Φ₁.parallel₂ Φ₂ h).inDim = m₁ + m₂)
    (hout₁₂ : (Φ₁.parallel₂ Φ₂ h).outDim = n₁ + n₂)
    (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (Φ₁.parallel₂ Φ₂ h).realizeAt a hin₁₂ hout₁₂ (Fin.append x₁ x₂) =
      Fin.append (Φ₁.realizeAt a hin₁ hout₁ x₁) (Φ₂.realizeAt a hin₂ hout₂ x₂) := by
  subst hin₁; subst hout₁; subst hin₂; subst hout₂
  exact ANN.realize_parallel₂ Φ₁ Φ₂ h a x₁ x₂

private lemma realizeAt_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (a : ℝ → ℝ) (x : Fin n → ℝ) :
    (ANN.matrixANN W).realizeAt a (ANN.inDim_matrixANN W) (ANN.outDim_matrixANN W) x =
      W.mulVec x :=
  ANN.realize_matrixANN W a x

private lemma realizeAt_idRelu (d : ℕ) (x : Fin d → ℝ) :
    (ANN.idRelu d).realizeAt relu (ANN.inDim_idRelu d) (ANN.outDim_idRelu d) x = x :=
  ANN.realize_idRelu d x

private lemma realizeAt_idReluIter (d k : ℕ) (x : Fin d → ℝ) :
    (ANN.idReluIter d k).realizeAt relu (ANN.inDim_idReluIter d k)
      (ANN.outDim_idReluIter d k) x = x :=
  ANN.realize_idReluIter d k x

/-- **Global Uniform ReLU Cube Approximation Theorem (eliminating the trifling set).**
For `z ≥ 1`, `s : ℕ`, `0 < α ≤ 1`, `B₀ > 0`, `hf : InInteriorCkHolderClass z s α B₀ f`, `K ≥ 4`,
and `m ≥ 1`, constructs a single ReLU network `Φ : ANN` (`Φ.inDim = z`, `Φ.outDim = 1`) bounded
globally by `B₀`, with depth `O_{z, s}(m + 1)`, parameter count `O_{z, s}(K ^ z + m + 1)`, and
uniform approximation error `O_{z, s}(B₀ * (K ^ (-(s + α)) + 4⁻¹ ^ m))` on ALL of `unitCube z`. -/
theorem exists_ann_interiorCkHolder_uniform_approx {z s K m : ℕ}
    (hz : 1 ≤ z) (hK : 4 ≤ K) (hm : 1 ≤ m) {α B₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hB₀ : 0 < B₀)
    {f : EuclideanSpace ℝ (Fin z) → ℝ} (hf : InInteriorCkHolderClass z s α B₀ f) :
    let M : ℕ := taylorTermCount z s
    let U : ℕ := M * (2 * s + 12) + 2
    let D : ℕ := M + 3 * z + 6
    ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
      Φ.length ≤ (z * (2 * z + 1) + 3 * s + 13) * (m + 1) ∧
      Φ.paramCount ≤
        (2 * (2 * z + 1) ^ 2 *
          (2 * (U * (M + z + 1) + 2 * (U ^ 2 + U) * (s + 1) + U + 1) + 140 * D ^ 2) +
            128 * (z + 1) ^ 4) * (K ^ z + m + 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin z), |Φ.realizeAt relu hin hout x.ofLp 0| ≤ B₀) ∧
      (∀ x ∈ unitCube z,
        |Φ.realizeAt relu hin hout x.ofLp 0 - f x| ≤
          ((3 * Real.sqrt (z : ℝ)) ^ (s + 1) + (M : ℝ) * ((s + 1 : ℕ) : ℝ)) * B₀ *
            ((K : ℝ) ^ (-((s : ℝ) + α)) + (4⁻¹ : ℝ) ^ m)) := by
  intro M U D
  have hK1 : 1 ≤ K := by omega
  have hKz_pos : 1 ≤ K ^ z := Nat.one_le_pow z K hK1
  set N : ℕ := 2 * z + 1
  set W : ℕ := Nat.sqrt (K ^ z) + 1
  have hW_pos : 1 ≤ W := Nat.succ_pos _
  have hKz_lt_Wsq : K ^ z < W ^ 2 := by simpa [W, sq] using Nat.lt_succ_sqrt (K ^ z)
  have hW_le : W ≤ 2 * K ^ z := by have := Nat.sqrt_le_self (K ^ z); dsimp [W]; omega
  have hWsq_le : W ^ 2 ≤ 4 * K ^ z := by
    have := Nat.sqrt_le (K ^ z); have := Nat.sqrt_le_self (K ^ z)
    have : W ^ 2 = Nat.sqrt (K ^ z) * Nat.sqrt (K ^ z) + 2 * Nat.sqrt (K ^ z) + 1 := by
      dsimp [W]; ring
    omega
  set δ : ℝ := 1 / (((8 * z + 8 : ℕ) : ℝ) * K)
  have hδ : 0 < δ := by positivity
  let τ : Fin N → ℝ := fun t ↦ 1 / 4 + (t.val : ℝ) / (((4 * z + 4 : ℕ) : ℝ) * K)
  let C_tab : ℝ := max B₀ 1
  let anchorCoord : Fin N → Fin W → Fin W → Fin z → ℝ := fun t a b j ↦
    let q := decodeGridIndex z K (a.val * W + b.val) j
    max (1 / (2 * (K : ℝ))) (min (1 - 1 / (2 * (K : ℝ))) (2 * ((q : ℝ) / K - τ t)))
  have hanchor_open : ∀ t a b, WithLp.toLp 2 (anchorCoord t a b) ∈
      {p : EuclideanSpace ℝ (Fin z) | ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1} := fun t a b j ↦ by
    have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have hη_le : 1 / (2 * (K : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _),
      lt_of_le_of_lt (max_le (by linarith [hη_le]) (min_le_left _ _))
        (sub_lt_self 1 (by positivity))⟩
  let T' : Fin N → Fin (M + z) → Fin W → Fin W → ℝ := fun t r a b ↦
    Fin.addCases
      (fun rM ↦ ((taylorIndexEquiv z s rM).1.val.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (taylorIndexEquiv z s rM).1.val f (WithLp.toLp 2 (anchorCoord t a b))
          (fun q ↦ EuclideanSpace.basisFun (Fin z) ℝ ((taylorIndexEquiv z s rM).2 q)))
      (fun j ↦ anchorCoord t a b j) r
  have hT'_coeff : ∀ t a b rM, |T' t (Fin.castAdd z rM) a b| ≤ B₀ := fun t a b rM ↦ by
    simp only [T', Fin.addCases_left, abs_mul]
    rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hf1 : ((taylorIndexEquiv z s rM).1.val.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
    have hb := abs_continuousMultilinear_basisFun_le
      (iteratedFDeriv ℝ (taylorIndexEquiv z s rM).1.val f (WithLp.toLp 2 (anchorCoord t a b)))
      (taylorIndexEquiv z s rM).2
    have hd := hf.2.2.2.1 _ (Nat.lt_succ_iff.mp (taylorIndexEquiv z s rM).1.isLt) _
      (hanchor_open t a b)
    exact (mul_le_mul hf1 (hb.trans hd) (abs_nonneg _) zero_le_one).trans_eq (one_mul B₀)
  have hT'_bd : ∀ t r a b, |T' t r a b| ≤ C_tab := fun t r a b ↦
    Fin.addCases (fun rM ↦ (hT'_coeff t a b rM).trans (le_max_left B₀ 1))
      (fun j ↦ by
        simp only [T', Fin.addCases_right]; have hmem := hanchor_open t a b j
        exact (abs_le.mpr ⟨by linarith [hmem.1], hmem.2.le⟩).trans (le_max_right B₀ 1)) r
  let preAff : Fin N → ANN := fun t ↦ ANN.affineANN
    (Matrix.of fun (row : Fin (z + z)) (col : Fin z) ↦ Fin.addCases
      (fun j ↦ if j = col then (1 / 2 : ℝ) else 0) (fun j ↦ if j = col then 1 else 0) row)
    (fun (row : Fin (z + z)) ↦ Fin.addCases (fun _ ↦ τ t) (fun _ ↦ 0) row)
  let projIdxMat : Matrix (Fin (1 + z)) (Fin ((z + 1) + z)) ℝ := Matrix.of fun out inp ↦
    Fin.addCases
      (fun _ ↦ Fin.addCases (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ 0) inp)
      (fun j ↦ Fin.addCases (fun _ ↦ 0) (fun j' ↦ if j' = j then 1 else 0) inp) out
  have hlen_gd : (ANN.gridDiscretizeRelu z K δ).length = (ANN.idRelu z).length := by
    rw [ANN.length_gridDiscretizeRelu, ANN.length_idRelu]
  let gdPar : ANN := (ANN.gridDiscretizeRelu z K δ).parallel₂ (ANN.idRelu z) hlen_gd
  have hgdPar_in : ∀ t, gdPar.inDim = (preAff t).outDim := fun _ ↦ by
    dsimp [gdPar, preAff]; rw [ANN.inDim_idRelu]
  have hproj_in : ∀ t, (ANN.matrixANN projIdxMat).inDim =
      (gdPar.comp (preAff t) (hgdPar_in t)).outDim := fun _ ↦ by
    dsimp [gdPar]; rw [ANN.outDim_idRelu]
  let st1 : Fin N → ANN := fun t ↦
    (ANN.matrixANN projIdxMat).comp (gdPar.comp (preAff t) (hgdPar_in t)) (hproj_in t)
  let subMat : Matrix (Fin (M + z)) (Fin ((M + z) + z)) ℝ := Matrix.of fun out inp ↦
    Fin.addCases
      (fun rM ↦ Fin.addCases
        (Fin.addCases (fun r' ↦ if r' = rM then 1 else 0) (fun _ ↦ 0)) (fun _ ↦ 0) inp)
      (fun j ↦ Fin.addCases
        (Fin.addCases (fun _ ↦ 0) (fun j' ↦ if j' = j then -1 else 0))
        (fun j' ↦ if j' = j then 1 else 0) inp) out
  have hlen_lu : ∀ t, (ANN.multiTableLookupRelu C_tab (T' t)).length =
      (ANN.idReluIter z 4).length := fun _ ↦ by
    rw [ANN.length_multiTableLookupRelu, ANN.length_idReluIter]
  have hst2_in : ∀ t, (ANN.matrixANN subMat).inDim =
      ((ANN.multiTableLookupRelu C_tab (T' t)).parallel₂
        (ANN.idReluIter z 4) (hlen_lu t)).outDim := fun t ↦ by
    rw [ANN.inDim_matrixANN, ANN.outDim_parallel₂,
      ANN.outDim_multiTableLookupRelu, ANN.outDim_idReluIter]
  let st2 : Fin N → ANN := fun t ↦ (ANN.matrixANN subMat).comp
    ((ANN.multiTableLookupRelu C_tab (T' t)).parallel₂ (ANN.idReluIter z 4) (hlen_lu t))
    (hst2_in t)
  let st3 : ANN := ANN.taylorEvalRelu z s m B₀
  have hst1_inDim : ∀ t, (st1 t).inDim = z := fun t ↦ by
    simp only [st1, preAff, ANN.inDim_comp, ANN.inDim_affineANN]
  have hst1_outDim : ∀ t, (st1 t).outDim = 1 + z := fun t ↦ by
    simp only [st1, ANN.outDim_comp, ANN.outDim_matrixANN]
  have hst2_inDim : ∀ t, (st2 t).inDim = 1 + z := fun t ↦ by
    simp only [st2, ANN.inDim_comp, ANN.inDim_parallel₂,
      ANN.inDim_multiTableLookupRelu, ANN.inDim_idReluIter]
  have hst2_outDim : ∀ t, (st2 t).outDim = M + z := fun t ↦ by
    simp only [st2, ANN.outDim_comp, ANN.outDim_matrixANN]
  let st12 : Fin N → ANN := fun t ↦
    ANN.concRelu (st2 t) (st1 t) (hst2_inDim t) (hst1_outDim t)
  have hst12_inDim : ∀ t, (st12 t).inDim = z := fun t ↦ by
    simp only [st12, ANN.inDim_concRelu, hst1_inDim t]
  have hst12_outDim : ∀ t, (st12 t).outDim = M + z := fun t ↦ by
    simp only [st12, ANN.outDim_concRelu, hst2_outDim t]
  let br : Fin N → ANN := fun t ↦
    ANN.concRelu st3 (st12 t) (ANN.inDim_taylorEvalRelu z s m B₀) (hst12_outDim t)
  have hbr_in : ∀ t, (br t).inDim = z := fun t ↦ by
    simp only [br, ANN.inDim_concRelu, hst12_inDim t]
  have hbr_out : ∀ t, (br t).outDim = 1 := fun t ↦ by
    simp only [br, st3, ANN.outDim_concRelu, ANN.outDim_taylorEvalRelu]
  set L_br : ℕ := (s + 1) * (m + 2) + 9
  have hL_pos : 1 ≤ L_br := by omega
  have h1_len : ∀ t, (st1 t).length = 2 := fun t ↦ by
    dsimp [st1, gdPar]; rw [ANN.length_comp, ANN.length_matrixANN, ANN.length_comp,
      ANN.length_parallel₂, ANN.length_gridDiscretizeRelu, ANN.length_affineANN]
  have h2_len : ∀ t, (st2 t).length = 5 := fun t ↦ by
    dsimp [st2]; rw [ANN.length_comp, ANN.length_matrixANN, ANN.length_parallel₂,
      ANN.length_multiTableLookupRelu]
  have hbr_len : ∀ t, (br t).length = L_br := fun t ↦ by
    dsimp [br, st12]
    rw [ANN.length_concRelu, ANN.length_taylorEvalRelu, ANN.length_concRelu, h2_len, h1_len]
  have hbr_dimAt : ∀ t k, (br t).dimAt k = (br 0).dimAt k := fun t k ↦ by
    have hst1_d : (st1 t).dims = (st1 0).dims := by
      dsimp [st1, gdPar, preAff]; rw [ANN.dims_matrixANN_comp, ANN.dims_matrixANN_comp,
        ANN.dims_comp, ANN.dims_comp, ANN.dims_affineANN, ANN.dims_affineANN]
    have hlu_dimAt : ∀ j, (ANN.multiTableLookupRelu C_tab (T' t)).dimAt j =
        (ANN.multiTableLookupRelu C_tab (T' 0)).dimAt j :=
      ANN.dimAt_eq_of_dims_eq (rfl :
        (ANN.multiTableLookupRelu C_tab (T' t)).dims =
        (ANN.multiTableLookupRelu C_tab (T' 0)).dims)
    have hpar2_d : ((ANN.multiTableLookupRelu C_tab (T' t)).parallel₂
          (ANN.idReluIter z 4) (hlen_lu t)).dims =
        ((ANN.multiTableLookupRelu C_tab (T' 0)).parallel₂
          (ANN.idReluIter z 4) (hlen_lu 0)).dims := by
      rw [ANN.dims_eq_ofFn_dimAt, ANN.dims_eq_ofFn_dimAt]
      exact List.ext_getElem (by simp [ANN.length_parallel₂]) fun j _ _ ↦ by
        simp [ANN.dimAt_parallel₂, hlu_dimAt]
    have hst2_d : (st2 t).dims = (st2 0).dims := by
      dsimp [st2]; rw [ANN.dims_matrixANN_comp, ANN.dims_matrixANN_comp, hpar2_d]
    exact ANN.dimAt_eq_of_dims_eq (dims_concRelu_eq_of_dims_eq _ _ _ _ rfl
      (dims_concRelu_eq_of_dims_eq _ _ _ _ hst2_d hst1_d)) k
  let B_par : ANN :=
    (ANN.parallelizeConstInOut L_br z 1 br hbr_len hbr_in hbr_out).comp
      (ANN.extensionANN z N) (by rw [ANN.inDim_parallelizeConstInOut, ANN.outDim_extensionANN])
  have hB_in : B_par.inDim = z := rfl
  have hB_out : B_par.outDim = N := by
    change (ANN.parallelizeConstInOut L_br z 1 br hbr_len hbr_in hbr_out).outDim = N
    rw [ANN.outDim_parallelizeConstInOut, Nat.mul_one]
  have hB_len : B_par.length = L_br := by
    dsimp [B_par]; rw [ANN.length_comp, ANN.length_parallelizeConstInOut hL_pos,
      ANN.length_extensionANN]; omega
  have hB_eval : ∀ (x : Fin z → ℝ) (t : Fin N),
      B_par.realizeAt relu hB_in hB_out x t =
        (br t).realizeAt relu (hbr_in t) (hbr_out t) x 0 := by
    intro x t
    have h12 : B_par.realize relu x =
        concatVec (fun k : Fin N ↦ (br k).realizeAt relu (hbr_in k) (hbr_out k) x) :=
      (ANN.realize_comp_extensionANN z N
        (ANN.parallelizeConstInOut L_br z 1 br hbr_len hbr_in hbr_out)
        (by rw [ANN.inDim_parallelizeConstInOut, ANN.outDim_extensionANN]) relu x).trans
        (ANN.realize_parallelizeConstInOut L_br z 1 br hbr_len hbr_in hbr_out relu (fun _ ↦ x))
    have hcast_in : castVec hB_in x = x := rfl
    change B_par.realize relu (castVec hB_in x) (Fin.cast hB_out.symm t) = _
    rw [hcast_in]
    exact (congrFun h12 (Fin.cast hB_out.symm t)).trans
      ((congrArg (concatVec (fun k : Fin N ↦ (br k).realizeAt relu (hbr_in k) (hbr_out k) x))
        (Fin.ext (by simp [finProdFinEquiv_apply_val]) :
          Fin.cast hB_out.symm t = finProdFinEquiv (t, (0 : Fin 1)))).trans
        (concatVec_apply _ t (0 : Fin 1)))
  let Φ : ANN := ANN.concRelu (ANN.medianRelu z) B_par (ANN.inDim_medianRelu z) hB_out
  have hin : Φ.inDim = z := by rw [ANN.inDim_concRelu]; exact hB_in
  have hout : Φ.outDim = 1 := by rw [ANN.outDim_concRelu, ANN.outDim_medianRelu]
  have hΦ_eval : ∀ x : Fin z → ℝ, Φ.realizeAt relu hin hout x 0 =
      (ANN.medianRelu z).realizeAt relu (ANN.inDim_medianRelu z) (ANN.outDim_medianRelu z)
        (B_par.realizeAt relu hB_in hB_out x) 0 := fun x ↦
    congrFun (ANN.realizeAt_concRelu _ _ _ _ _ _ x) 0
  refine ⟨Φ, hin, hout, ?_, ?_, ?_, ?_⟩
  · rw [show Φ.length = (ANN.medianRelu z).length + B_par.length from
      ANN.length_concRelu _ _ _ _, ANN.length_medianRelu, hB_len]
    have h1 : z * (2 * z + 1) + 1 ≤ (z * (2 * z + 1) + 1) * (m + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
    have h2 : (s + 1) * (m + 2) ≤ (2 * s + 2) * (m + 1) :=
      (Nat.mul_le_mul_left (s + 1) (by omega : m + 2 ≤ 2 * (m + 1))).trans_eq (by ring)
    have h3 : 9 ≤ 10 * (m + 1) := by omega
    calc z * (2 * z + 1) + 1 + L_br
        = z * (2 * z + 1) + 1 + ((s + 1) * (m + 2) + 9) := by dsimp [L_br]
      _ ≤ (z * (2 * z + 1) + 1) * (m + 1) + ((2 * s + 2) * (m + 1) + 10 * (m + 1)) := by
          linarith only [h1, h2, h3]
      _ ≤ (z * (2 * z + 1) + 3 * s + 13) * (m + 1) := by
          have : (z * (2 * z + 1) + 1) * (m + 1) + ((2 * s + 2) * (m + 1) + 10 * (m + 1)) =
              (z * (2 * z + 1) + 2 * s + 13) * (m + 1) := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega)
  · have hp_st1 : (st1 0).paramCount ≤ 12 * D ^ 2 * K ^ z := by
      have hg1 := (st1 0).paramCount_le_of_maxHiddenWidth_gen
        (by rw [ANN.hiddenLength_def, h1_len 0])
      have hw1 : (st1 0).maxHiddenWidth ≤ 2 * z * K + 2 * z := by
        dsimp [st1, gdPar]; rw [ANN.maxHiddenWidth_comp, ANN.maxHiddenWidth_matrixANN, zero_max,
          ANN.maxHiddenWidth_comp, ANN.maxHiddenWidth_affineANN, max_zero]
        exact (ANN.maxHiddenWidth_parallel₂_le _ _ _).trans
          (Nat.add_le_add (ANN.maxHiddenWidth_gridDiscretizeRelu_le hK1 δ)
            (by rw [ANN.maxHiddenWidth_le_iff]; intro k hk1 hk2; rw [ANN.length_idRelu] at hk2
                obtain rfl : k = 1 := by omega
                rw [ANN.dimAt_idRelu_one]))
      rw [show (st1 0).hiddenLength = 1 by rw [ANN.hiddenLength_def, h1_len 0],
        hst1_inDim 0, hst1_outDim 0, show (1 : ℕ) - 1 = 0 by rfl, mul_zero, add_zero] at hg1
      have hK_le : K ≤ K ^ z := (pow_one K).symm.trans_le (Nat.pow_le_pow_right hK1 hz)
      have hz1_le : (z + 1) ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (by dsimp [D]; omega) 2
      nlinarith only [hg1, hw1, hK_le, hKz_pos, hz1_le, hz]
    have hp_st2 : (st2 0).paramCount ≤ 23 * D ^ 2 * K ^ z := by
      have hg2 := (st2 0).paramCount_le_of_maxHiddenWidth_gen
        (by rw [ANN.hiddenLength_def, h2_len 0]; omega)
      have hw2 : (st2 0).maxHiddenWidth ≤ D * W := by
        dsimp [st2]; rw [ANN.maxHiddenWidth_comp, ANN.maxHiddenWidth_matrixANN, zero_max]
        have hp := ANN.maxHiddenWidth_parallel₂_le _ _ (hlen_lu 0)
        have hm2 := ANN.maxHiddenWidth_multiTableLookupRelu_le C_tab (T' 0)
        have hi2 := ANN.maxHiddenWidth_idReluIter_le z 4
        have hDW : (M + z + 4) * W + (2 * z + 2) ≤ D * W :=
          (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hW_pos) _).trans_eq (by dsimp [D]; ring)
        omega
      rw [show (st2 0).hiddenLength = 4 by rw [ANN.hiddenLength_def, h2_len 0],
        hst2_inDim 0, hst2_outDim 0] at hg2
      have hUK : (st2 0).maxHiddenWidth ≤ 2 * D * K ^ z :=
        (hw2.trans (Nat.mul_le_mul_left D hW_le)).trans_eq (by ring)
      have hUsq : (st2 0).maxHiddenWidth ^ 2 ≤ 4 * D ^ 2 * K ^ z :=
        ((Nat.pow_le_pow_left hw2 2).trans_eq (by ring)).trans
          ((Nat.mul_le_mul_left (D ^ 2) hWsq_le).trans_eq (by ring))
      have hDsq : D ≤ D ^ 2 := by rw [sq]; exact Nat.le_mul_self D
      have h1 : (st2 0).maxHiddenWidth * (1 + z + 1) ≤ 2 * D ^ 2 * K ^ z :=
        (Nat.mul_le_mul hUK (by dsimp [D]; omega : 1 + z + 1 ≤ D)).trans_eq (by ring)
      have h2 : ((st2 0).maxHiddenWidth ^ 2 + (st2 0).maxHiddenWidth) * (4 - 1) ≤
          18 * D ^ 2 * K ^ z := by
        have hUK' := hUK.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hDsq))
        nlinarith only [hUsq, hUK']
      have h3 : (M + z) * ((st2 0).maxHiddenWidth + 1) ≤ 3 * D ^ 2 * K ^ z := by
        have hD1 : 1 ≤ D := by dsimp [D]; omega
        have hDK : 1 ≤ D * K ^ z := Nat.mul_le_mul hD1 hKz_pos
        exact (Nat.mul_le_mul (by dsimp [D]; omega : M + z ≤ D)
          (by linarith only [hUK, hDK] : (st2 0).maxHiddenWidth + 1 ≤ 3 * D * K ^ z)).trans_eq
          (by ring)
      nlinarith only [hg2, h1, h2, h3]
    have hp_st3 : st3.paramCount ≤
        (U * (M + z + 1) + 2 * (U ^ 2 + U) * (s + 1) + U + 1) * (m + 1) := by
      have hp3 := ANN.paramCount_taylorEvalRelu_le z s m B₀
      change st3.paramCount ≤ U * (M + z + 1) + (U ^ 2 + U) * ((s + 1) * (m + 2)) + (U + 1) at hp3
      have hmid : (U ^ 2 + U) * ((s + 1) * (m + 2)) ≤ 2 * (U ^ 2 + U) * (s + 1) * (m + 1) :=
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : m + 2 ≤ 2 * (m + 1)))).trans_eq
          (by ring)
      have hlo : U * (M + z + 1) + (U + 1) ≤ (U * (M + z + 1) + U + 1) * (m + 1) :=
        (by omega : U * (M + z + 1) + (U + 1) ≤ U * (M + z + 1) + U + 1).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
      calc st3.paramCount
          ≤ U * (M + z + 1) + (U + 1) + (U ^ 2 + U) * ((s + 1) * (m + 2)) := by
              linarith only [hp3]
        _ ≤ (U * (M + z + 1) + U + 1) * (m + 1) + 2 * (U ^ 2 + U) * (s + 1) * (m + 1) := by
              linarith only [hmid, hlo]
        _ = (U * (M + z + 1) + 2 * (U ^ 2 + U) * (s + 1) + U + 1) * (m + 1) := by ring
    set C3 := U * (M + z + 1) + 2 * (U ^ 2 + U) * (s + 1) + U + 1
    set C_br := 2 * C3 + 140 * D ^ 2
    have hp_br0 : (br 0).paramCount ≤ C_br * (K ^ z + m + 1) := by
      have hc12 := ANN.paramCount_concRelu_le (st2 0) (st1 0) (hst2_inDim 0) (hst1_outDim 0)
      have hc123 :=
        ANN.paramCount_concRelu_le st3 (st12 0) (ANN.inDim_taylorEvalRelu z s m B₀)
          (hst12_outDim 0)
      have h12 : 4 * ((st2 0).paramCount + (st1 0).paramCount) ≤ 140 * D ^ 2 * (K ^ z + m + 1) :=
        (by linarith only [hp_st1, hp_st2] :
            4 * ((st2 0).paramCount + (st1 0).paramCount) ≤ 140 * D ^ 2 * K ^ z).trans
          (Nat.mul_le_mul_left _ (by omega))
      have h3 : 2 * st3.paramCount ≤ 2 * C3 * (K ^ z + m + 1) :=
        calc 2 * st3.paramCount
            ≤ 2 * (C3 * (m + 1)) := Nat.mul_le_mul_left 2 hp_st3
          _ = (2 * C3) * (m + 1) := by ring
          _ ≤ (2 * C3) * (K ^ z + m + 1) := Nat.mul_le_mul_left (2 * C3) (by omega)
      calc (br 0).paramCount
          ≤ 2 * st3.paramCount + 4 * ((st2 0).paramCount + (st1 0).paramCount) := by
              change (ANN.concRelu st3 (st12 0) _ _).paramCount ≤ _
              change (ANN.concRelu (st2 0) (st1 0) _ _).paramCount ≤ _ at hc12
              linarith only [hc12, hc123]
        _ ≤ C_br * (K ^ z + m + 1) := by
              have : 2 * C3 * (K ^ z + m + 1) + 140 * D ^ 2 * (K ^ z + m + 1) =
                  C_br * (K ^ z + m + 1) := by dsimp only [C_br]; ring
              linarith only [h3, h12, this]
    have hp_Bpar : B_par.paramCount ≤ N ^ 2 * (br 0).paramCount := by
      have hB_dim : ∀ j ≤ L_br, B_par.dimAt j ≤ N * (br 0).dimAt j := fun j hj ↦ by
        by_cases hj0 : j = 0
        · subst hj0; rw [ANN.dimAt_zero, hB_in, ANN.dimAt_zero, hbr_in 0]
          exact Nat.le_mul_of_pos_left z (by omega)
        · dsimp [B_par]
          rw [ANN.dimAt_comp, ANN.length_extensionANN, ite_eq_right (by omega),
            show j + 1 - 1 = j by omega,
            ANN.dimAt_parallelizeConstInOut hL_pos z 1 br hbr_len hbr_in hbr_out hj]
          simp [hbr_dimAt]
      rw [ANN.paramCount_eq_sum_dimAt, ANN.paramCount_eq_sum_dimAt, hB_len, hbr_len 0,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have h1' : B_par.dimAt (k + 1) ≤ N * (br 0).dimAt (k + 1) := hB_dim (k + 1) (by omega)
      have h2' : B_par.dimAt k + 1 ≤ N * ((br 0).dimAt k + 1) :=
        (Nat.add_le_add (hB_dim k (by omega)) (by omega : 1 ≤ N)).trans_eq
          (show N * (br 0).dimAt k + N = N * ((br 0).dimAt k + 1) by ring)
      calc B_par.dimAt (k + 1) * (B_par.dimAt k + 1)
          ≤ (N * (br 0).dimAt (k + 1)) * (N * ((br 0).dimAt k + 1)) := Nat.mul_le_mul h1' h2'
        _ = N ^ 2 * ((br 0).dimAt (k + 1) * ((br 0).dimAt k + 1)) := by ring
    have hΦ_pc := ANN.paramCount_concRelu_le (ANN.medianRelu z) B_par
      (ANN.inDim_medianRelu z) hB_out
    have hmed_pc := ANN.paramCount_medianRelu_le z
    have h128 : 128 * (z + 1) ^ 4 ≤ 128 * (z + 1) ^ 4 * (K ^ z + m + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hbp : B_par.paramCount ≤ N ^ 2 * (C_br * (K ^ z + m + 1)) :=
      hp_Bpar.trans (Nat.mul_le_mul_left (N ^ 2) hp_br0)
    calc Φ.paramCount
        ≤ 2 * ((ANN.medianRelu z).paramCount + B_par.paramCount) := hΦ_pc
      _ ≤ 2 * (64 * (z + 1) ^ 4 + N ^ 2 * (C_br * (K ^ z + m + 1))) := by
          linarith only [hmed_pc, hbp]
      _ ≤ 128 * (z + 1) ^ 4 * (K ^ z + m + 1) +
            2 * N ^ 2 * (C_br * (K ^ z + m + 1)) := by linarith only [h128]
      _ = (2 * (2 * z + 1) ^ 2 *
            (2 * (U * (M + z + 1) + 2 * (U ^ 2 + U) * (s + 1) + U + 1) + 140 * D ^ 2) +
              128 * (z + 1) ^ 4) * (K ^ z + m + 1) := by
          dsimp only [C_br, C3, N]; ring
  · intro x; rw [hΦ_eval x.ofLp]
    refine ANN.abs_realizeAt_medianRelu_le _ fun t ↦ ?_
    rw [hB_eval x.ofLp t]
    have hbr_le : (br t).realizeAt relu (hbr_in t) (hbr_out t) x.ofLp 0 =
        st3.realizeAt relu (ANN.inDim_taylorEvalRelu z s m B₀)
          (ANN.outDim_taylorEvalRelu z s m B₀)
          ((st12 t).realizeAt relu (hst12_inDim t) (hst12_outDim t) x.ofLp) 0 :=
      congrFun (ANN.realizeAt_concRelu st3 (st12 t)
        (ANN.inDim_taylorEvalRelu z s m B₀) (ANN.outDim_taylorEvalRelu z s m B₀)
        (hst12_inDim t) (hst12_outDim t) x.ofLp) 0
    rw [hbr_le]
    exact ANN.abs_realizeAt_taylorEvalRelu_le z s m hB₀.le _
  · intro x hx; rw [hΦ_eval x.ofLp]
    obtain ⟨hψ_cube, Sgood, hgood_card, hS_good⟩ := shift_good_majority hK hx
    set ψ : Fin N → EuclideanSpace ℝ (Fin z) := fun t ↦
      WithLp.toLp 2 (fun j ↦ (1 / 2 : ℝ) * x j + τ t)
    refine ANN.abs_realizeAt_medianRelu_sub_le _
      (hgood_card.trans (Finset.card_le_card fun t ht ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hB_eval x.ofLp t]
    have hgd := ANN.realizeAt_gridDiscretizeRelu hK1 hδ (ψ t) (hψ_cube t) (hS_good t ht)
    let q : Fin z → ℕ := fun j ↦ gridIdx K (ψ t j)
    let idx : ℕ := flatGridIndex K q
    have hidx_lt : idx < W ^ 2 :=
      (flatGridIndex_lt (fun j ↦ gridIdx_lt hK1 (ψ t j))).trans hKz_lt_Wsq
    let iRow : Fin W := ⟨idx / W, by rw [Nat.div_lt_iff_lt_mul hW_pos]; simpa [sq] using hidx_lt⟩
    let jCol : Fin W := ⟨idx % W, Nat.mod_lt idx hW_pos⟩
    have hij : iRow.val * W + jCol.val = idx := by
      simpa [iRow, jCol, mul_comm] using Nat.div_add_mod idx W
    have hpre_in : (preAff t).inDim = z := rfl
    have hpre_out : (preAff t).outDim = z + z := rfl
    have hpre : (preAff t).realizeAt relu hpre_in hpre_out x.ofLp =
        Fin.append (ψ t).ofLp x.ofLp := by
      dsimp only [preAff]
      change (ANN.affineANN _ _).realize relu x.ofLp = _
      rw [ANN.realize_affineANN]
      ext row
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) row
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fin.addCases_left, Fin.append_left, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rfl
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fin.addCases_right, Fin.append_right, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero]
    have hst1_val : (st1 t).realizeAt relu (hst1_inDim t) (hst1_outDim t) x.ofLp =
        Fin.append ![((iRow.val * W + jCol.val : ℕ) : ℝ)] x.ofLp := by
      have hgd_in : gdPar.inDim = z + z := by simp [gdPar]
      have hgd_out : gdPar.outDim = (z + 1) + z := by simp [gdPar]
      have hcomp1 : (gdPar.comp (preAff t) (hgdPar_in t)).realizeAt relu hpre_in hgd_out x.ofLp =
          gdPar.realizeAt relu hgd_in hgd_out (Fin.append (ψ t).ofLp x.ofLp) := by
        rw [ANN.realizeAt_comp gdPar (preAff t) (hgdPar_in t) relu hpre_in hpre_out
          hgd_in hgd_out x.ofLp, hpre]
      have hcomp2 : (st1 t).realizeAt relu (hst1_inDim t) (hst1_outDim t) x.ofLp =
          (ANN.matrixANN projIdxMat).realizeAt relu (ANN.inDim_matrixANN projIdxMat)
            (ANN.outDim_matrixANN projIdxMat)
            (gdPar.realizeAt relu hgd_in hgd_out (Fin.append (ψ t).ofLp x.ofLp)) := by
        dsimp only [st1]
        rw [ANN.realizeAt_comp (ANN.matrixANN projIdxMat) (gdPar.comp (preAff t) (hgdPar_in t))
            (hproj_in t) relu hpre_in hgd_out (ANN.inDim_matrixANN projIdxMat)
            (ANN.outDim_matrixANN projIdxMat) x.ofLp, hcomp1]
      have hgd_par : gdPar.realizeAt relu hgd_in hgd_out (Fin.append (ψ t).ofLp x.ofLp) =
          Fin.append
            ((ANN.gridDiscretizeRelu z K δ).realizeAt relu
              (ANN.inDim_gridDiscretizeRelu z K δ) (ANN.outDim_gridDiscretizeRelu z K δ)
              (ψ t).ofLp)
            ((ANN.idRelu z).realizeAt relu (ANN.inDim_idRelu z) (ANN.outDim_idRelu z) x.ofLp) :=
        realizeAt_parallel₂ (ANN.gridDiscretizeRelu z K δ) (ANN.idRelu z) hlen_gd relu
          (ANN.inDim_gridDiscretizeRelu z K δ) (ANN.outDim_gridDiscretizeRelu z K δ)
          (ANN.inDim_idRelu z) (ANN.outDim_idRelu z) hgd_in hgd_out (ψ t).ofLp x.ofLp
      rw [hcomp2, hgd_par, realizeAt_idRelu, realizeAt_matrixANN]
      ext out
      simp only [Matrix.mulVec, dotProduct, projIdxMat, Matrix.of_apply]
      refine Fin.addCases (fun a0 ↦ ?_) (fun j ↦ ?_) out
      · fin_cases a0
        simp only [Fin.addCases_left, Fin.append_left]
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul, zero_mul,
          Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hij]
        exact hgd.1
      · simp only [Fin.addCases_right, Fin.append_right]
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul, zero_mul,
          Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Fin.append_right]
    let a_vec : Fin M → ℝ := fun rM ↦ T' t (Fin.castAdd z rM) iRow jCol
    let c_vec : Fin z → ℝ := anchorCoord t iRow jCol
    have htab : (ANN.multiTableLookupRelu C_tab (T' t)).realizeAt relu
        (ANN.inDim_multiTableLookupRelu C_tab (T' t))
        (ANN.outDim_multiTableLookupRelu C_tab (T' t))
        ![((iRow.val * W + jCol.val : ℕ) : ℝ)] = Fin.append a_vec c_vec := by
      ext r
      rw [ANN.realizeAt_multiTableLookupRelu (T' t) (hT'_bd t) iRow jCol r]
      exact Fin.addCases (fun rM ↦ by simp [a_vec]) (fun j ↦ by simp [T', c_vec]) r
    have hst2_val : (st2 t).realizeAt relu (hst2_inDim t) (hst2_outDim t)
        (Fin.append ![((iRow.val * W + jCol.val : ℕ) : ℝ)] x.ofLp) =
          Fin.append a_vec (x.ofLp - c_vec) := by
      have hlu_in : ((ANN.multiTableLookupRelu C_tab (T' t)).parallel₂ (ANN.idReluIter z 4)
          (hlen_lu t)).inDim = 1 + z := by simp
      have hlu_out : ((ANN.multiTableLookupRelu C_tab (T' t)).parallel₂ (ANN.idReluIter z 4)
          (hlen_lu t)).outDim = (M + z) + z := by simp
      have hcomp2 : (st2 t).realizeAt relu (hst2_inDim t) (hst2_outDim t)
          (Fin.append ![((iRow.val * W + jCol.val : ℕ) : ℝ)] x.ofLp) =
          (ANN.matrixANN subMat).realizeAt relu (ANN.inDim_matrixANN subMat)
            (ANN.outDim_matrixANN subMat)
            (((ANN.multiTableLookupRelu C_tab (T' t)).parallel₂ (ANN.idReluIter z 4)
                (hlen_lu t)).realizeAt relu hlu_in hlu_out
              (Fin.append ![((iRow.val * W + jCol.val : ℕ) : ℝ)] x.ofLp)) := by
        dsimp only [st2]
        exact ANN.realizeAt_comp (ANN.matrixANN subMat) _ (hst2_in t) relu hlu_in hlu_out
          (ANN.inDim_matrixANN subMat) (ANN.outDim_matrixANN subMat) _
      have hpar2 : ((ANN.multiTableLookupRelu C_tab (T' t)).parallel₂ (ANN.idReluIter z 4)
          (hlen_lu t)).realizeAt relu hlu_in hlu_out
          (Fin.append ![((iRow.val * W + jCol.val : ℕ) : ℝ)] x.ofLp) =
          Fin.append
            ((ANN.multiTableLookupRelu C_tab (T' t)).realizeAt relu
              (ANN.inDim_multiTableLookupRelu C_tab (T' t))
              (ANN.outDim_multiTableLookupRelu C_tab (T' t))
              ![((iRow.val * W + jCol.val : ℕ) : ℝ)])
            ((ANN.idReluIter z 4).realizeAt relu (ANN.inDim_idReluIter z 4)
              (ANN.outDim_idReluIter z 4) x.ofLp) :=
        realizeAt_parallel₂ (ANN.multiTableLookupRelu C_tab (T' t)) (ANN.idReluIter z 4)
          (hlen_lu t) relu (ANN.inDim_multiTableLookupRelu C_tab (T' t))
          (ANN.outDim_multiTableLookupRelu C_tab (T' t)) (ANN.inDim_idReluIter z 4)
          (ANN.outDim_idReluIter z 4) hlu_in hlu_out ![((iRow.val * W + jCol.val : ℕ) : ℝ)] x.ofLp
      rw [hcomp2, hpar2, htab, realizeAt_idReluIter, realizeAt_matrixANN]
      ext out
      simp only [Matrix.mulVec, dotProduct, subMat, Matrix.of_apply]
      refine Fin.addCases (fun rM ↦ ?_) (fun j ↦ ?_) out
      · simp only [Fin.addCases_left, Fin.append_left, Fin.sum_univ_add, Fin.addCases_right,
          ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      · simp only [Fin.addCases_right, Fin.append_right, Fin.sum_univ_add, Fin.addCases_left,
          Fin.append_left, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_const_zero, zero_add,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply]
        ring
    have hbr_eval : (br t).realizeAt relu (hbr_in t) (hbr_out t) x.ofLp 0 =
        st3.realizeAt relu (ANN.inDim_taylorEvalRelu z s m B₀)
          (ANN.outDim_taylorEvalRelu z s m B₀) (Fin.append a_vec (x.ofLp - c_vec)) 0 := by
      rw [congrFun (ANN.realizeAt_concRelu st3 (st12 t) (ANN.inDim_taylorEvalRelu z s m B₀)
          (ANN.outDim_taylorEvalRelu z s m B₀) (hst12_inDim t) (hst12_outDim t) x.ofLp) 0,
        ANN.realizeAt_concRelu (st2 t) (st1 t) (hst2_inDim t) (hst2_outDim t)
          (hst1_inDim t) (hst1_outDim t) x.ofLp,
        hst1_val, hst2_val]
    rw [hbr_eval]
    have hc_spec : ∀ j : Fin z,
        |x j - c_vec j| ≤ 5 / (2 * (K : ℝ)) ∧ |x j - c_vec j| ≤ 1 := fun j ↦ by
      have hdec : decodeGridIndex z K (iRow.val * W + jCol.val) j = q j := by
        rw [hij, decodeGridIndex_flatGridIndex (fun l ↦ gridIdx_lt hK1 (ψ t l))]
      have hcl := clamp_anchor_error hK (hx j) (rfl : ψ t j = (1 / 2 : ℝ) * x j + τ t)
        (abs_sub_gridIdx_div_le hK1 (hψ_cube t j))
      dsimp only [c_vec, anchorCoord]; rw [hdec]; exact ⟨hcl.2.1, hcl.2.2⟩
    have hspec := (ANN.realizeAt_taylorEvalRelu_spec z s m hB₀ a_vec (hT'_coeff t iRow jCol)
      (x.ofLp - c_vec) (fun j ↦ (hc_spec j).2)).2 (hf.2.1 x hx)
    set c_pt : EuclideanSpace ℝ (Fin z) := WithLp.toLp 2 c_vec
    have hpoly : ∑ rM : Fin M, a_vec rM * (∏ q' : Fin (taylorIndexEquiv z s rM).1.val,
          (x.ofLp - c_vec) ((taylorIndexEquiv z s rM).2 q')) =
        ∑ k ∈ Finset.range (s + 1),
          (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c_pt (fun _ ↦ x - c_pt) := by
      rw [← Equiv.sum_comp (taylorIndexEquiv z s).symm, Fintype.sum_sigma,
        ← Fin.sum_univ_eq_sum_range
          (fun k ↦ (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c_pt (fun _ ↦ x - c_pt))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [continuousMultilinear_apply_const_eq_sum (iteratedFDeriv ℝ k.val f c_pt) (x - c_pt),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hinv := Equiv.apply_symm_apply (taylorIndexEquiv z s) ⟨k, σ⟩
      have ha_v : a_vec ((taylorIndexEquiv z s).symm ⟨k, σ⟩) =
          (k.val.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k.val f c_pt
            (fun q' ↦ EuclideanSpace.basisFun (Fin z) ℝ (σ q')) := by
        simp only [a_vec, T', c_pt, c_vec, Fin.addCases_left]
        generalize hp : (taylorIndexEquiv z s) ((taylorIndexEquiv z s).symm ⟨k, σ⟩) = p
        rw [hinv] at hp; subst hp; rfl
      have hpr : ∏ q' : Fin (taylorIndexEquiv z s ((taylorIndexEquiv z s).symm ⟨k, σ⟩)).1.val,
          (x.ofLp - c_vec) ((taylorIndexEquiv z s ((taylorIndexEquiv z s).symm ⟨k, σ⟩)).2 q') =
          ∏ q' : Fin k.val, (x - c_pt) (σ q') := by rw [hinv]; rfl
      rw [ha_v, hpr]; ring
    rw [hpoly] at hspec
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hnorm_xc : ‖x - c_pt‖ ≤ 3 * Real.sqrt (z : ℝ) / (K : ℝ) := by
      have hsq : ‖x - c_pt‖ ^ 2 ≤ (3 * Real.sqrt (z : ℝ) / (K : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin z, ‖(x - c_pt) j‖ ^ 2
            ≤ ∑ _j : Fin z, (3 / (K : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, PiLp.sub_apply]
              have h3 : |x j - c_vec j| ≤ 3 / (K : ℝ) :=
                (hc_spec j).1.trans (by rw [div_le_div_iff₀ (by positivity) hKpos]; linarith)
              exact pow_le_pow_left₀ (abs_nonneg _) h3 2
          _ = (3 * Real.sqrt (z : ℝ) / (K : ℝ)) ^ 2 := by
              simp [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg z)]; ring
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
    have h3z_ge1 : 1 ≤ 3 * Real.sqrt (z : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (z : ℝ) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hz))
      linarith
    have hrpow_xc : ‖x - c_pt‖ ^ ((s : ℝ) + α) ≤
        (3 * Real.sqrt (z : ℝ)) ^ (s + 1) * (K : ℝ) ^ (-((s : ℝ) + α)) := by
      calc ‖x - c_pt‖ ^ ((s : ℝ) + α)
          ≤ (3 * Real.sqrt (z : ℝ) / (K : ℝ)) ^ ((s : ℝ) + α) :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_xc (by positivity)
        _ = (3 * Real.sqrt (z : ℝ)) ^ ((s : ℝ) + α) * (K : ℝ) ^ (-((s : ℝ) + α)) := by
            rw [Real.div_rpow (by positivity) hKpos.le, div_eq_mul_inv, ← Real.rpow_neg hKpos.le]
        _ ≤ (3 * Real.sqrt (z : ℝ)) ^ (s + 1) * (K : ℝ) ^ (-((s : ℝ) + α)) :=
            mul_le_mul_of_nonneg_right (by
              rw [← Real.rpow_natCast _ (s + 1)]
              exact Real.rpow_le_rpow_of_exponent_le h3z_ge1 (by push_cast; linarith))
              (Real.rpow_nonneg hKpos.le _)
    have hrem' : |∑ k ∈ Finset.range (s + 1),
          (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f c_pt (fun _ ↦ x - c_pt) - f x| ≤
        (3 * Real.sqrt (z : ℝ)) ^ (s + 1) * B₀ * (K : ℝ) ^ (-((s : ℝ) + α)) :=
      ((taylor_remainder_interiorCkHolder hα₀ hB₀.le hf (hanchor_open t iRow jCol) hx).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos s)) hB₀.le) hrpow_xc
          (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))).trans_eq (by ring)
    have h4pow : 2 * (4⁻¹ : ℝ) ^ (m + 1) ≤ (4⁻¹ : ℝ) ^ m := by
      rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) m]
    have hprod_err : B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1) ≤
        (M : ℝ) * ((s + 1 : ℕ) : ℝ) * B₀ * (4⁻¹ : ℝ) ^ m :=
      (by ring : B₀ * (M : ℝ) * ((s + 1 : ℕ) : ℝ) * 2 * (4⁻¹ : ℝ) ^ (m + 1) =
        (M : ℝ) * ((s + 1 : ℕ) : ℝ) * B₀ * (2 * (4⁻¹ : ℝ) ^ (m + 1))).trans_le
        (mul_le_mul_of_nonneg_left h4pow (by positivity))
    have : 0 ≤ (3 * Real.sqrt (z : ℝ)) ^ (s + 1) * B₀ * (4⁻¹ : ℝ) ^ m := by positivity
    have : 0 ≤ (M : ℝ) * ((s + 1 : ℕ) : ℝ) * B₀ * (K : ℝ) ^ (-((s : ℝ) + α)) := by positivity
    linarith [hspec, hrem', hprod_err]

end NeuralNetwork
