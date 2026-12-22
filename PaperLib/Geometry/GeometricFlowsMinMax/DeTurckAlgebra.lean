module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckAtlas

import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

/-!
# Algebraic Lower-Order Ricci–DeTurck Operator and Derivative Helpers

Elementary algebraic, determinant, quadratic-form, coordinate partial-derivative (`pd1L`, `pd2L`),
and polymorphic lower-order Ricci–DeTurck algebra (`deTurckLowAlgRaw`, `deTurckLowAlg`) utilities
together with uniform `HolderSpace` Lipschitz bounds.
-/

public noncomputable section

open Set Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Matrix

namespace TauCeti.Manifold

section AlgebraSection

/-! ### 1. Elementary Algebraic, Determinant, and Derivative Helpers -/

theorem norm_mul_sub_mul_le {A : Type*} [NonUnitalSeminormedRing A]
    (a₁ a₂ b₁ b₂ : A) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ ‖a₁‖ * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * ‖b₂‖ := by
  have heq : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by noncomm_ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

private theorem abs_finset_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {M D : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D)
    (ha : ∀ i ∈ s, |a i| ≤ M) (hb : ∀ i ∈ s, |b i| ≤ M)
    (hd : ∀ i ∈ s, |a i - b i| ≤ D) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * M ^ s.card * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hpb : |∏ i ∈ s, b i| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |b i| ≤ ∏ _i ∈ s, M := by
            gcongr with i hi
            exact hb i (Finset.mem_insert_of_mem hi)
        _ = M ^ s.card := by simp
    have hih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
    have hstep : |a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i| ≤
        |a j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a j - b j| * |∏ i ∈ s, b i| := by
      have h1 := norm_mul_sub_mul_le (a j) (b j) (∏ i ∈ s, a i) (∏ i ∈ s, b i)
      simpa only [Real.norm_eq_abs] using h1
    have hterm1 : |a j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤
        M * ((s.card : ℝ) * M ^ s.card * D) :=
      mul_le_mul (ha j (Finset.mem_insert_self j s)) hih (abs_nonneg _) hM0
    have hterm2 : |a j - b j| * |∏ i ∈ s, b i| ≤ D * M ^ s.card :=
      mul_le_mul (hd j (Finset.mem_insert_self j s)) hpb (abs_nonneg _) hD
    have hpow : M ^ s.card ≤ M ^ (s.card + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hM0 _) hM
    calc |a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i|
        ≤ M * ((s.card : ℝ) * M ^ s.card * D) + D * M ^ s.card :=
          hstep.trans (add_le_add hterm1 hterm2)
      _ = (s.card : ℝ) * M ^ (s.card + 1) * D + M ^ s.card * D := by rw [pow_succ]; ring
      _ ≤ (s.card : ℝ) * M ^ (s.card + 1) * D + M ^ (s.card + 1) * D :=
          add_le_add_right (mul_le_mul_of_nonneg_right hpow hD) _
      _ = ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) * D := by push_cast; ring

theorem abs_det_sub_det_le {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    {B D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D)
    (h1 : ∀ i j, |M₁ i j| ≤ B) (h2 : ∀ i j, |M₂ i j| ≤ B)
    (hd : ∀ i j, |M₁ i j - M₂ i j| ≤ D) :
    |M₁.det - M₂.det| ≤ (n.factorial : ℝ) * (n : ℝ) * B ^ n * D := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc |∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) • ∏ i, M₁ (σ i) i -
          (Equiv.Perm.sign σ : ℤ) • ∏ i, M₂ (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |(Equiv.Perm.sign σ : ℤ) • ∏ i, M₁ (σ i) i -
            (Equiv.Perm.sign σ : ℤ) • ∏ i, M₂ (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * B ^ n * D := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |(Equiv.Perm.sign σ : ℤ) • ∏ i, M₁ (σ i) i -
            (Equiv.Perm.sign σ : ℤ) • ∏ i, M₂ (σ i) i| =
            |∏ i, M₁ (σ i) i - ∏ i, M₂ (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · simp [h]
          · simp only [h, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add]
            rw [show -(∏ i, M₁ (σ i) i) + ∏ i, M₂ (σ i) i =
                -(∏ i, M₁ (σ i) i - ∏ i, M₂ (σ i) i) by ring, abs_neg]
        rw [hsign]
        simpa only [Finset.card_univ, Fintype.card_fin] using
          abs_finset_prod_sub_prod_le Finset.univ (fun i ↦ M₁ (σ i) i) (fun i ↦ M₂ (σ i) i)
            hB hD (fun i _ ↦ h1 (σ i) i) (fun i _ ↦ h2 (σ i) i) (fun i _ ↦ hd (σ i) i)
    _ = (n.factorial : ℝ) * (n : ℝ) * B ^ n * D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem det_pos_of_pos_quadraticForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → 0 < M.toQuadraticForm' ξ) :
    0 < M.det := by
  let f : ℝ → ℝ := fun t ↦ ((1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • M).det
  have hf_cont : Continuous f := by
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hf_ne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht h0
    let B : Matrix (Fin n) (Fin n) ℝ := (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • M
    obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hξ0 : ξ ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
    have hq0 : B.toQuadraticForm' ξ = 0 := by
      simp only [Matrix.toQuadraticForm'_apply, ξ, B, hBv, dotProduct_zero]
    have hq_id : (1 : Matrix (Fin n) (Fin n) ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, dotProduct,
        Real.norm_eq_abs, sq, abs_mul_abs_self]
    have hq_split : B.toQuadraticForm' ξ = (1 - t) * ‖ξ‖ ^ 2 + t * M.toQuadraticForm' ξ := by
      rw [← hq_id]
      simp only [B, Matrix.toQuadraticForm'_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hpos_M : 0 < M.toQuadraticForm' ξ := hM ξ hξ0
    have hpos_n : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ0)
    have hpos_sum : 0 < (1 - t) * ‖ξ‖ ^ 2 + t * M.toQuadraticForm' ξ := by
      by_cases ht0 : t = 0
      · subst ht0; simpa using hpos_n
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1 : 0 ≤ (1 - t) * ‖ξ‖ ^ 2 := mul_nonneg (sub_nonneg.2 ht.2) hpos_n.le
        have h2 : 0 < t * M.toQuadraticForm' ξ := mul_pos ht_pos hpos_M
        linarith
    linarith
  by_contra hle
  have hle' : f 1 ≤ 0 := by
    have h1 : f 1 = M.det := by simp [f]
    rw [h1]; exact not_lt.mp hle
  have hmem : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨hle', by simp [f]⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn hmem
  exact hf_ne t ht hft

theorem abs_quadraticForm'_sub_le {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i j, |M₁ i j - M₂ i j| ≤ D)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    |M₁.toQuadraticForm' ξ - M₂.toQuadraticForm' ξ| ≤ (n : ℝ) ^ 2 * D * ‖ξ‖ ^ 2 := by
  have heq : M₁.toQuadraticForm' ξ - M₂.toQuadraticForm' ξ =
      ∑ i : Fin n, ∑ j : Fin n, (M₁ i j - M₂ i j) * (ξ i * ξ j) := by
    simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  calc |∑ i : Fin n, ∑ j : Fin n, (M₁ i j - M₂ i j) * (ξ i * ξ j)|
      ≤ ∑ i : Fin n, ∑ j : Fin n, |(M₁ i j - M₂ i j) * (ξ i * ξ j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, D * ‖ξ‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hi : |ξ i| ≤ ‖ξ‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
        have hj : |ξ j| ≤ ‖ξ‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
        calc |M₁ i j - M₂ i j| * (|ξ i| * |ξ j|)
            ≤ D * (‖ξ‖ * ‖ξ‖) :=
              mul_le_mul (hd i j) (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _))
                (by positivity) hD
          _ = D * ‖ξ‖ ^ 2 := by rw [sq]
    _ = (n : ℝ) ^ 2 * D * ‖ξ‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem norm_linearTime_le {n : ℕ} {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
    ‖ParabolicC2HolderSpace.linearTime (α := dtAlpha) (E := EuclideanSpace ℝ (Fin n)) hT‖ ≤ 2 := by
  rw [ParabolicC2HolderSpace.norm_def]
  have hval : ‖ParabolicC2HolderSpace.valueL
      (ParabolicC2HolderSpace.linearTime (α := dtAlpha) (E := EuclideanSpace ℝ (Fin n)) hT)‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).2 fun p ↦ by
      have hp := mem_slab.mp p.property
      change ‖(ParabolicC2HolderSpace.linearTime (α := dtAlpha)
        (E := EuclideanSpace ℝ (Fin n)) hT) p‖ ≤ 1
      rw [ParabolicC2HolderSpace.linearTime_apply, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg hp.1]
      exact hp.2.trans hT1
  have hconst : ‖(HolderSpace.const (α := dtAlpha)
      (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 T) (1 : ℝ))‖ ≤ 1 := by
    rw [HolderSpace.norm_def]
    have hsup : ‖(HolderSpace.const (α := dtAlpha)
        (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 T) (1 : ℝ)).toBoundedContinuousFunction‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).2 fun p ↦ by simp
    have hsemi : (nnHolderNorm dtAlpha
        ((HolderSpace.const (α := dtAlpha)
          (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 T) (1 : ℝ)).toBoundedContinuousFunction :
          _ → ℝ) : ℝ) ≤ 0 := by
      have h0 : HolderWith 0 dtAlpha
          ((HolderSpace.const (α := dtAlpha)
            (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 T) (1 : ℝ)).toBoundedContinuousFunction :
            _ → ℝ) := fun x y ↦ by simp
      exact_mod_cast h0.nnholderNorm_le
    linarith
  have hfd : ‖ParabolicC2HolderSpace.spatialFDerivL
      (ParabolicC2HolderSpace.linearTime (α := dtAlpha)
        (E := EuclideanSpace ℝ (Fin n)) hT)‖ = 0 := by
    rw [ParabolicC2HolderSpace.spatialFDerivL_linearTime, norm_zero]
  have hsd : ‖ParabolicC2HolderSpace.spatialSecondFDerivL
      (ParabolicC2HolderSpace.linearTime (α := dtAlpha)
        (E := EuclideanSpace ℝ (Fin n)) hT)‖ = 0 := by
    rw [ParabolicC2HolderSpace.spatialSecondFDerivL_linearTime, norm_zero]
  have hsd' : ‖(ParabolicC2HolderSpace.spatialSecondFDerivL
        (ParabolicC2HolderSpace.linearTime (α := dtAlpha)
          (E := EuclideanSpace ℝ (Fin n)) hT)).toBoundedContinuousFunction‖ +
      (nnHolderNorm dtAlpha
        ((ParabolicC2HolderSpace.spatialSecondFDerivL
          (ParabolicC2HolderSpace.linearTime (α := dtAlpha)
            (E := EuclideanSpace ℝ (Fin n)) hT)).toBoundedContinuousFunction : _ → _) : ℝ) = 0 := by
    rw [← HolderSpace.norm_def, hsd]
  have htd : ‖(ParabolicC2HolderSpace.timeDerivL
        (ParabolicC2HolderSpace.linearTime (α := dtAlpha)
          (E := EuclideanSpace ℝ (Fin n)) hT)).toBoundedContinuousFunction‖ +
      (nnHolderNorm dtAlpha
        ((ParabolicC2HolderSpace.timeDerivL
          (ParabolicC2HolderSpace.linearTime (α := dtAlpha)
            (E := EuclideanSpace ℝ (Fin n)) hT)).toBoundedContinuousFunction : _ → _) : ℝ) ≤ 1 := by
    rw [← HolderSpace.norm_def, ParabolicC2HolderSpace.timeDerivL_linearTime]
    exact hconst
  linarith

private theorem norm_applyCLM_single_le' {n : ℕ} (α : Fin n) :
    ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  rw [one_mul, ContinuousLinearMap.apply_apply]
  have h1 : ‖EuclideanSpace.single α (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  exact (L.le_opNorm _).trans_eq (by rw [h1, mul_one])

private theorem norm_applyCLM2_single_le {n : ℕ} (p q : Fin n) :
    ‖(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single p (1 : ℝ)))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.apply_apply]
  have hp : ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hq : ‖EuclideanSpace.single q (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  exact ((L _).le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)).trans_eq (by rw [hp, hq]; ring)

/-- First coordinate partial derivative `∂_m : ParabolicC2HolderSpace →L[ℝ] HolderSpace`. -/
def pd1L {n : ℕ} {T : ℝ} (hT : 0 < T) (m : Fin n) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin n)) ℝ hT →L[ℝ]
      HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin n)) 0 T) ℝ :=
  (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m (1 : ℝ)))).comp
    (ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one)

@[simp]
theorem pd1L_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (m : Fin n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (pt : slab (E := EuclideanSpace ℝ (Fin n)) 0 T) :
    pd1L hT m u pt = ParabolicC2HolderSpace.spatialFDerivL u pt (EuclideanSpace.single m 1) := by
  simp [pd1L]

theorem norm_pd1L_le {n : ℕ} {T : ℝ} (hT : 0 < T) (m : Fin n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin n)) ℝ hT) :
    ‖pd1L hT m u‖ ≤ ‖ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one u‖ := by
  rw [pd1L, ContinuousLinearMap.comp_apply]
  have hle := (HolderSpace.compLeftL (α := dtAlpha)
    (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 T)
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m (1 : ℝ)))).le_of_opNorm_le
    ((HolderSpace.norm_compLeftL_le _).trans (norm_applyCLM_single_le' m))
    (ParabolicC2HolderSpace.spatialFDerivHolderL dtAlpha_le_one u)
  simpa only [one_mul] using hle

/-- Second coordinate partial derivative `∂_p ∂_q : ParabolicC2HolderSpace →L[ℝ] HolderSpace`. -/
def pd2L {n : ℕ} {T : ℝ} (hT : 0 < T) (p q : Fin n) :
    ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin n)) ℝ hT →L[ℝ]
      HolderSpace dtAlpha (slab (E := EuclideanSpace ℝ (Fin n)) 0 T) ℝ :=
  (HolderSpace.compLeftL
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single p (1 : ℝ))))).comp
    ParabolicC2HolderSpace.spatialSecondFDerivL

@[simp]
theorem pd2L_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (p q : Fin n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin n)) ℝ hT)
    (pt : slab (E := EuclideanSpace ℝ (Fin n)) 0 T) :
    pd2L hT p q u pt = ParabolicC2HolderSpace.spatialSecondFDerivL u pt
      (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  simp [pd2L]

theorem norm_pd2L_le {n : ℕ} {T : ℝ} (hT : 0 < T) (p q : Fin n)
    (u : ParabolicC2HolderSpace dtAlpha (EuclideanSpace ℝ (Fin n)) ℝ hT) :
    ‖pd2L hT p q u‖ ≤ ‖u‖ := by
  rw [pd2L, ContinuousLinearMap.comp_apply]
  have hle := (HolderSpace.compLeftL (α := dtAlpha)
    (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 T)
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single p (1 : ℝ))))).le_of_opNorm_le
    ((HolderSpace.norm_compLeftL_le _).trans (norm_applyCLM2_single_le p q))
    (ParabolicC2HolderSpace.spatialSecondFDerivL u)
  rw [one_mul] at hle
  exact hle.trans (ParabolicC2HolderSpace.norm_spatialSecondFDerivL_le u)

/-! ### 2. Polymorphic Lower-Order Ricci–DeTurck Algebra `deTurckLowAlg` -/

/-- Unsymmetrized algebraic lower-order Ricci–DeTurck expression over a commutative `ℝ`-algebra. -/
def deTurckLowAlgRaw {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (G Ginv : Fin n → Fin n → R) (dG Γ₀ : Fin n → Fin n → Fin n → R)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R) (j k : Fin n) : R :=
  let Γ : Fin n → Fin n → Fin n → R := fun a c r ↦
    (2⁻¹ : ℝ) • ∑ l, Ginv r l * (dG a c l + dG c a l - dG l a c)
  let DΓlow : Fin n → Fin n → Fin n → Fin n → R := fun m a c r ↦
    ∑ l, Ginv r l * ∑ q, dG m q l * Γ a c q
  let dGinv : Fin n → Fin n → Fin n → R := fun m p q ↦
    -∑ a, ∑ c, Ginv p a * dG m a c * Ginv c q
  let Wc : Fin n → R := fun r ↦ ∑ p, ∑ q, Ginv p q * (Γ p q r - Γ₀ p q r)
  let halfLow : Fin n → Fin n → R := fun a' b' ↦
    ∑ r, G b' r *
      ((∑ p, ∑ q, dGinv a' p q * (Γ p q r - Γ₀ p q r)) -
        (∑ p, ∑ q, Ginv p q * (DΓlow a' p q r + dΓ₀ a' p q r)) +
        ∑ s, Γ a' s r * Wc s)
  (2 : ℝ) • ∑ i, (DΓlow i j k i - DΓlow j i k i) -
    (2 : ℝ) • ∑ i, ∑ m, (Γ j k m * Γ i m i - Γ i k m * Γ j m i) +
    halfLow j k + halfLow k j

theorem deTurckLowAlgRaw_def {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (G Ginv : Fin n → Fin n → R) (dG Γ₀ : Fin n → Fin n → Fin n → R)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R) (j k : Fin n) :
    deTurckLowAlgRaw G Ginv dG Γ₀ dΓ₀ j k =
      let Γ : Fin n → Fin n → Fin n → R := fun a c r ↦
        (2⁻¹ : ℝ) • ∑ l, Ginv r l * (dG a c l + dG c a l - dG l a c)
      let DΓlow : Fin n → Fin n → Fin n → Fin n → R := fun m a c r ↦
        ∑ l, Ginv r l * ∑ q, dG m q l * Γ a c q
      let dGinv : Fin n → Fin n → Fin n → R := fun m p q ↦
        -∑ a, ∑ c, Ginv p a * dG m a c * Ginv c q
      let Wc : Fin n → R := fun r ↦ ∑ p, ∑ q, Ginv p q * (Γ p q r - Γ₀ p q r)
      let halfLow : Fin n → Fin n → R := fun a' b' ↦
        ∑ r, G b' r *
          ((∑ p, ∑ q, dGinv a' p q * (Γ p q r - Γ₀ p q r)) -
            (∑ p, ∑ q, Ginv p q * (DΓlow a' p q r + dΓ₀ a' p q r)) +
            ∑ s, Γ a' s r * Wc s)
      (2 : ℝ) • ∑ i, (DΓlow i j k i - DΓlow j i k i) -
        (2 : ℝ) • ∑ i, ∑ m, (Γ j k m * Γ i m i - Γ i k m * Γ j m i) +
        halfLow j k + halfLow k j := by rfl

/-- Symmetrized algebraic lower-order Ricci–DeTurck expression over any commutative `ℝ`-algebra,
manifestly symmetric in `(j, k)` and equal to `deTurckLowerOrder` on symmetric jets. -/
def deTurckLowAlg {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (G Ginv : Fin n → Fin n → R) (dG Γ₀ : Fin n → Fin n → Fin n → R)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R) (j k : Fin n) : R :=
  (2⁻¹ : ℝ) • (deTurckLowAlgRaw G Ginv dG Γ₀ dΓ₀ j k + deTurckLowAlgRaw G Ginv dG Γ₀ dΓ₀ k j)

theorem deTurckLowAlg_symm {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (G Ginv : Fin n → Fin n → R) (dG Γ₀ : Fin n → Fin n → Fin n → R)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R) (j k : Fin n) :
    deTurckLowAlg G Ginv dG Γ₀ dΓ₀ j k = deTurckLowAlg G Ginv dG Γ₀ dΓ₀ k j := by
  simp only [deTurckLowAlg, add_comm]

theorem deTurckLowAlgRaw_map {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    {n : ℕ} (f : R →ₐ[ℝ] S) (G Ginv : Fin n → Fin n → R)
    (dG Γ₀ : Fin n → Fin n → Fin n → R) (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R)
    (j k : Fin n) :
    f (deTurckLowAlgRaw G Ginv dG Γ₀ dΓ₀ j k) =
      deTurckLowAlgRaw (fun a c ↦ f (G a c)) (fun a c ↦ f (Ginv a c))
        (fun m a c ↦ f (dG m a c)) (fun p q r ↦ f (Γ₀ p q r))
        (fun m p q r ↦ f (dΓ₀ m p q r)) j k := by
  simp only [deTurckLowAlgRaw, map_add, map_sub, map_mul, map_neg, map_sum, map_smul]

theorem deTurckLowAlg_map {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    {n : ℕ} (f : R →ₐ[ℝ] S) (G Ginv : Fin n → Fin n → R)
    (dG Γ₀ : Fin n → Fin n → Fin n → R) (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R)
    (j k : Fin n) :
    f (deTurckLowAlg G Ginv dG Γ₀ dΓ₀ j k) =
      deTurckLowAlg (fun a c ↦ f (G a c)) (fun a c ↦ f (Ginv a c))
        (fun m a c ↦ f (dG m a c)) (fun p q r ↦ f (Γ₀ p q r))
        (fun m p q r ↦ f (dΓ₀ m p q r)) j k := by
  simp only [deTurckLowAlg, map_smul, map_add, deTurckLowAlgRaw_map]

/-- Whenever `Ginv` and `dG m` are symmetric in their two metric indices, the unsymmetrized
lower-order Ricci–DeTurck expression `deTurckLowAlgRaw` is automatically symmetric in `(j, k)`. -/
theorem deTurckLowAlgRaw_symm {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (G Ginv : Fin n → Fin n → R) (dG Γ₀ : Fin n → Fin n → Fin n → R)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R)
    (hGi : ∀ a c, Ginv a c = Ginv c a) (hdG : ∀ m a c, dG m a c = dG m c a)
    (j k : Fin n) :
    deTurckLowAlgRaw G Ginv dG Γ₀ dΓ₀ j k = deTurckLowAlgRaw G Ginv dG Γ₀ dΓ₀ k j := by
  let Γ : Fin n → Fin n → Fin n → R := fun a c r ↦
    (2⁻¹ : ℝ) • ∑ l, Ginv r l * (dG a c l + dG c a l - dG l a c)
  have hΓ : ∀ a c r, Γ a c r = Γ c a r := fun a c r ↦ by
    simp only [Γ]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hdG l a c, add_comm (dG a c l)]
  let DΓlow : Fin n → Fin n → Fin n → Fin n → R := fun m a c r ↦
    ∑ l, Ginv r l * ∑ q, dG m q l * Γ a c q
  have hD1 : ∑ i, DΓlow i j k i = ∑ i, DΓlow i k j i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [hΓ j k q]
  have hD2_eq : ∀ a b : Fin n, ∑ i, DΓlow a i b i =
      (2⁻¹ : ℝ) • ∑ i, ∑ l, ∑ q, ∑ s,
        Ginv i l * dG a q l * Ginv q s * dG b i s := fun a b ↦ by
    have hexp : ∑ i, DΓlow a i b i = (2⁻¹ : ℝ) • ∑ i, ∑ l, ∑ q, ∑ s,
        Ginv i l * dG a q l * Ginv q s * (dG i b s + dG b i s - dG s i b) := by
      simp only [DΓlow, Γ, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ by
          congr 1; ring
    rw [hexp]
    congr 1
    have hsplit : ∑ i, ∑ l, ∑ q, ∑ s,
        Ginv i l * dG a q l * Ginv q s * (dG i b s + dG b i s - dG s i b) =
        (∑ i, ∑ l, ∑ q, ∑ s, Ginv i l * dG a q l * Ginv q s * dG b i s) +
        ((∑ i, ∑ l, ∑ q, ∑ s, Ginv i l * dG a q l * Ginv q s * dG i b s) -
          (∑ i, ∑ l, ∑ q, ∑ s, Ginv i l * dG a q l * Ginv q s * dG s i b)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hcancel :
        (∑ i, ∑ l, ∑ q, ∑ s, Ginv i l * dG a q l * Ginv q s * dG i b s) =
        (∑ i, ∑ l, ∑ q, ∑ s, Ginv i l * dG a q l * Ginv q s * dG s i b) := by
      have h1 : ∀ f : Fin n → Fin n → Fin n → Fin n → R,
          (∑ i, ∑ l, ∑ q, ∑ s, f i l q s) = ∑ s, ∑ q, ∑ l, ∑ i, f i l q s := fun f ↦ by
        calc ∑ i, ∑ l, ∑ q, ∑ s, f i l q s
            = ∑ i, ∑ l, ∑ s, ∑ q, f i l q s :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i, ∑ s, ∑ l, ∑ q, f i l q s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s, ∑ i, ∑ l, ∑ q, f i l q s := Finset.sum_comm
          _ = ∑ s, ∑ i, ∑ q, ∑ l, f i l q s :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s, ∑ q, ∑ i, ∑ l, f i l q s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s, ∑ q, ∑ l, ∑ i, f i l q s :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hGi s q, hGi l i, hdG a l q, hdG s b i]; ring
    rw [hsplit, hcancel, sub_self, add_zero]
  have hD2 : ∑ i, DΓlow j i k i = ∑ i, DΓlow k i j i := by
    rw [hD2_eq j k, hD2_eq k j]
    congr 1
    calc ∑ i, ∑ l, ∑ q, ∑ s, Ginv i l * dG j q l * Ginv q s * dG k i s
        = ∑ q, ∑ i, ∑ l, ∑ s, Ginv i l * dG j q l * Ginv q s * dG k i s := by
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ q, ∑ s, ∑ i, ∑ l, Ginv i l * dG j q l * Ginv q s * dG k i s := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ l, ∑ q, ∑ s, Ginv i l * dG k q l * Ginv q s * dG j i s := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
            Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hG1 : ∑ i, ∑ m, Γ j k m * Γ i m i = ∑ i, ∑ m, Γ k j m * Γ i m i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hΓ j k m]
  have hG2 : ∑ i, ∑ m, Γ i k m * Γ j m i = ∑ i, ∑ m, Γ i j m * Γ k m i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hΓ m k i, hΓ j i m, mul_comm]
  change (2 : ℝ) • ∑ i, (DΓlow i j k i - DΓlow j i k i) -
      (2 : ℝ) • ∑ i, ∑ m, (Γ j k m * Γ i m i - Γ i k m * Γ j m i) + _ + _ =
    (2 : ℝ) • ∑ i, (DΓlow i k j i - DΓlow k i j i) -
      (2 : ℝ) • ∑ i, ∑ m, (Γ k j m * Γ i m i - Γ i j m * Γ k m i) + _ + _
  simp only [Finset.sum_sub_distrib]
  rw [hD1, hD2, hG1, hG2]
  abel

theorem deTurckLowAlg_eq_raw_of_symm {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (G Ginv : Fin n → Fin n → R) (dG Γ₀ : Fin n → Fin n → Fin n → R)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R)
    (hGi : ∀ a c, Ginv a c = Ginv c a) (hdG : ∀ m a c, dG m a c = dG m c a)
    (j k : Fin n) :
    deTurckLowAlg G Ginv dG Γ₀ dΓ₀ j k = deTurckLowAlgRaw G Ginv dG Γ₀ dΓ₀ j k := by
  rw [deTurckLowAlg, ← deTurckLowAlgRaw_symm G Ginv dG Γ₀ dΓ₀ hGi hdG j k,
    ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]


private theorem norm_sum_fin_le {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    {f : Fin n → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖∑ i : Fin n, f i‖ ≤ ((n : ℝ) + 1) * C := by
  have h1 : ‖∑ i : Fin n, f i‖ ≤ ∑ _i : Fin n, C :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hf i)
  have h2 : ∑ _i : Fin n, C = (n : ℝ) * C := by simp [Finset.sum_const, nsmul_eq_mul]
  have h3 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 hC))

private def algGamma {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (Ginv : Fin n → Fin n → R) (dG : Fin n → Fin n → Fin n → R) (a c r : Fin n) : R :=
  (2⁻¹ : ℝ) • ∑ l, Ginv r l * (dG a c l + dG c a l - dG l a c)

private def algDGamma {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (Ginv : Fin n → Fin n → R) (dG : Fin n → Fin n → Fin n → R) (m a c r : Fin n) : R :=
  ∑ l, Ginv r l * ∑ q, dG m q l * algGamma Ginv dG a c q

private def algdGinv {R : Type*} [CommRing R] {n : ℕ}
    (Ginv : Fin n → Fin n → R) (dG : Fin n → Fin n → Fin n → R) (m p q : Fin n) : R :=
  -∑ a, ∑ c, Ginv p a * dG m a c * Ginv c q

private def algWc {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (Ginv : Fin n → Fin n → R) (dG Γ₀ : Fin n → Fin n → Fin n → R) (r : Fin n) : R :=
  ∑ p, ∑ q, Ginv p q * (algGamma Ginv dG p q r - Γ₀ p q r)

private def algHalfLow {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (G Ginv : Fin n → Fin n → R) (dG Γ₀ : Fin n → Fin n → Fin n → R)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → R) (a' b' : Fin n) : R :=
  ∑ r, G b' r *
    ((∑ p, ∑ q, algdGinv Ginv dG a' p q * (algGamma Ginv dG p q r - Γ₀ p q r)) -
      (∑ p, ∑ q, Ginv p q * (algDGamma Ginv dG a' p q r + dΓ₀ a' p q r)) +
      ∑ s, algGamma Ginv dG a' s r * algWc Ginv dG Γ₀ s)

private theorem norm_algGamma_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (Ginv : Fin n → Fin n → HolderSpace α X ℝ) (dG : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B : ℝ} (hB0 : 0 ≤ B) (hGi : ∀ a c, ‖Ginv a c‖ ≤ B) (hdG : ∀ m a c, ‖dG m a c‖ ≤ B)
    (a c r : Fin n) :
    ‖algGamma Ginv dG a c r‖ ≤ 2 * ((n : ℝ) + 1) * B ^ 2 := by
  dsimp only [algGamma]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hs := norm_sum_fin_le (f := fun l ↦ Ginv r l * (dG a c l + dG c a l - dG l a c))
    (C := 3 * B ^ 2) (by positivity) fun l ↦ by
    have hcomb : ‖dG a c l + dG c a l - dG l a c‖ ≤ 3 * B :=
      (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
        (by linarith [hdG a c l, hdG c a l, hdG l a c]))
    exact (norm_mul_le _ _).trans <|
      (mul_le_mul (hGi r l) hcomb (norm_nonneg _) hB0).trans_eq (by ring)
  have hN0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  nlinarith

private theorem norm_algGamma_sub_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (Ginv₁ Ginv₂ : Fin n → Fin n → HolderSpace α X ℝ)
    (dG₁ dG₂ : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B D : ℝ} (hB0 : 0 ≤ B) (hD : 0 ≤ D)
    (hGi₁ : ∀ a c, ‖Ginv₁ a c‖ ≤ B) (hdG₂ : ∀ m a c, ‖dG₂ m a c‖ ≤ B)
    (hdGi_diff : ∀ a c, ‖Ginv₁ a c - Ginv₂ a c‖ ≤ D)
    (hddG_diff : ∀ m a c, ‖dG₁ m a c - dG₂ m a c‖ ≤ D) (a c r : Fin n) :
    ‖algGamma Ginv₁ dG₁ a c r - algGamma Ginv₂ dG₂ a c r‖ ≤ 3 * ((n : ℝ) + 1) * B * D := by
  rw [show algGamma Ginv₁ dG₁ a c r - algGamma Ginv₂ dG₂ a c r = (2⁻¹ : ℝ) • ∑ l,
      (Ginv₁ r l * (dG₁ a c l + dG₁ c a l - dG₁ l a c) -
        Ginv₂ r l * (dG₂ a c l + dG₂ c a l - dG₂ l a c)) by
    simp only [algGamma, ← smul_sub, ← Finset.sum_sub_distrib]]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hs := norm_sum_fin_le
    (f := fun l ↦ Ginv₁ r l * (dG₁ a c l + dG₁ c a l - dG₁ l a c) -
      Ginv₂ r l * (dG₂ a c l + dG₂ c a l - dG₂ l a c))
    (C := 6 * B * D) (by positivity) fun l ↦ by
    have hcomb2 : ‖dG₂ a c l + dG₂ c a l - dG₂ l a c‖ ≤ 3 * B :=
      (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
        (by linarith [hdG₂ a c l, hdG₂ c a l, hdG₂ l a c]))
    have hdiff : ‖(dG₁ a c l + dG₁ c a l - dG₁ l a c) -
        (dG₂ a c l + dG₂ c a l - dG₂ l a c)‖ ≤ 3 * D := by
      have heq : (dG₁ a c l + dG₁ c a l - dG₁ l a c) - (dG₂ a c l + dG₂ c a l - dG₂ l a c) =
          (dG₁ a c l - dG₂ a c l) + (dG₁ c a l - dG₂ c a l) - (dG₁ l a c - dG₂ l a c) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
        (by linarith [hddG_diff a c l, hddG_diff c a l, hddG_diff l a c]))
    calc _ ≤ ‖Ginv₁ r l‖ * ‖(dG₁ a c l + dG₁ c a l - dG₁ l a c) -
              (dG₂ a c l + dG₂ c a l - dG₂ l a c)‖ +
            ‖Ginv₁ r l - Ginv₂ r l‖ * ‖dG₂ a c l + dG₂ c a l - dG₂ l a c‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ B * (3 * D) + D * (3 * B) :=
          add_le_add (mul_le_mul (hGi₁ r l) hdiff (norm_nonneg _) hB0)
            (mul_le_mul (hdGi_diff r l) hcomb2 (norm_nonneg _) hD)
      _ = 6 * B * D := by ring
  nlinarith

private theorem norm_algDGamma_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (Ginv : Fin n → Fin n → HolderSpace α X ℝ) (dG : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B : ℝ} (hB0 : 0 ≤ B) (hGi : ∀ a c, ‖Ginv a c‖ ≤ B) (hdG : ∀ m a c, ‖dG m a c‖ ≤ B)
    (m a c r : Fin n) :
    ‖algDGamma Ginv dG m a c r‖ ≤ 2 * ((n : ℝ) + 1) ^ 3 * B ^ 4 := by
  dsimp only [algDGamma]
  refine (norm_sum_fin_le (C := 2 * ((n : ℝ) + 1) ^ 2 * B ^ 4) (by positivity) fun l ↦ ?_).trans_eq
    (by ring)
  have hin := norm_sum_fin_le (C := 2 * ((n : ℝ) + 1) * B ^ 3) (by positivity) fun q ↦
    (norm_mul_le _ _).trans <|
      (mul_le_mul (hdG m q l) (norm_algGamma_le Ginv dG hB0 hGi hdG a c q) (norm_nonneg _)
        hB0).trans_eq (by ring)
  exact (norm_mul_le _ _).trans <|
    (mul_le_mul (hGi r l) hin (norm_nonneg _) hB0).trans_eq (by ring)

private theorem norm_algDGamma_sub_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (Ginv₁ Ginv₂ : Fin n → Fin n → HolderSpace α X ℝ)
    (dG₁ dG₂ : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B D : ℝ} (hB0 : 0 ≤ B) (hD : 0 ≤ D)
    (hGi₁ : ∀ a c, ‖Ginv₁ a c‖ ≤ B) (hGi₂ : ∀ a c, ‖Ginv₂ a c‖ ≤ B)
    (hdG₁ : ∀ m a c, ‖dG₁ m a c‖ ≤ B) (hdG₂ : ∀ m a c, ‖dG₂ m a c‖ ≤ B)
    (hdGi_diff : ∀ a c, ‖Ginv₁ a c - Ginv₂ a c‖ ≤ D)
    (hddG_diff : ∀ m a c, ‖dG₁ m a c - dG₂ m a c‖ ≤ D) (m a c r : Fin n) :
    ‖algDGamma Ginv₁ dG₁ m a c r - algDGamma Ginv₂ dG₂ m a c r‖ ≤
      7 * ((n : ℝ) + 1) ^ 3 * B ^ 3 * D := by
  let N : ℝ := (n : ℝ) + 1
  rw [show algDGamma Ginv₁ dG₁ m a c r - algDGamma Ginv₂ dG₂ m a c r =
      ∑ l, (Ginv₁ r l * (∑ q, dG₁ m q l * algGamma Ginv₁ dG₁ a c q) -
        Ginv₂ r l * (∑ q, dG₂ m q l * algGamma Ginv₂ dG₂ a c q)) by
    simp only [algDGamma, ← Finset.sum_sub_distrib]]
  refine (norm_sum_fin_le (C := 7 * N ^ 2 * B ^ 3 * D) (by positivity) fun l ↦ ?_).trans_eq
    (by ring)
  have hin2 := norm_sum_fin_le (C := 2 * N * B ^ 3) (by positivity) fun q ↦
    (norm_mul_le _ _).trans <|
      (mul_le_mul (hdG₂ m q l) (norm_algGamma_le Ginv₂ dG₂ hB0 hGi₂ hdG₂ a c q)
        (norm_nonneg _) hB0).trans_eq (by ring)
  have hind : ‖(∑ q, dG₁ m q l * algGamma Ginv₁ dG₁ a c q) -
      (∑ q, dG₂ m q l * algGamma Ginv₂ dG₂ a c q)‖ ≤ 5 * N ^ 2 * B ^ 2 * D := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_fin_le (C := 5 * N * B ^ 2 * D) (by positivity) fun q ↦ ?_).trans_eq (by ring)
    calc _ ≤ ‖dG₁ m q l‖ * ‖algGamma Ginv₁ dG₁ a c q - algGamma Ginv₂ dG₂ a c q‖ +
            ‖dG₁ m q l - dG₂ m q l‖ * ‖algGamma Ginv₂ dG₂ a c q‖ := norm_mul_sub_mul_le _ _ _ _
      _ ≤ B * (3 * N * B * D) + D * (2 * N * B ^ 2) :=
          add_le_add (mul_le_mul (hdG₁ m q l)
              (norm_algGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hdG₂ hdGi_diff hddG_diff a c q)
              (norm_nonneg _) hB0)
            (mul_le_mul (hddG_diff m q l) (norm_algGamma_le Ginv₂ dG₂ hB0 hGi₂ hdG₂ a c q)
              (norm_nonneg _) hD)
      _ = 5 * N * B ^ 2 * D := by ring
  calc _ ≤ ‖Ginv₁ r l‖ * ‖(∑ q, dG₁ m q l * algGamma Ginv₁ dG₁ a c q) -
            (∑ q, dG₂ m q l * algGamma Ginv₂ dG₂ a c q)‖ +
          ‖Ginv₁ r l - Ginv₂ r l‖ * ‖∑ q, dG₂ m q l * algGamma Ginv₂ dG₂ a c q‖ :=
        norm_mul_sub_mul_le _ _ _ _
    _ ≤ B * (5 * N ^ 2 * B ^ 2 * D) + D * (N * (2 * N * B ^ 3)) :=
        add_le_add (mul_le_mul (hGi₁ r l) hind (norm_nonneg _) hB0)
          (mul_le_mul (hdGi_diff r l) hin2 (norm_nonneg _) hD)
    _ = 7 * N ^ 2 * B ^ 3 * D := by ring

private theorem norm_algdGinv_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (Ginv : Fin n → Fin n → HolderSpace α X ℝ) (dG : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B : ℝ} (hB0 : 0 ≤ B) (hGi : ∀ a c, ‖Ginv a c‖ ≤ B) (hdG : ∀ m a c, ‖dG m a c‖ ≤ B)
    (m p q : Fin n) :
    ‖algdGinv Ginv dG m p q‖ ≤ ((n : ℝ) + 1) ^ 2 * B ^ 3 := by
  dsimp only [algdGinv]; rw [norm_neg]
  refine (norm_sum_fin_le (C := ((n : ℝ) + 1) * B ^ 3) (by positivity) fun a ↦
    norm_sum_fin_le (C := B ^ 3) (by positivity) fun c ↦ ?_).trans_eq (by ring)
  exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul (hGi p a) (hdG m a c) (norm_nonneg _) hB0)) (hGi c q)
    (norm_nonneg _) (by positivity))).trans_eq (by ring)

private theorem norm_algdGinv_sub_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (Ginv₁ Ginv₂ : Fin n → Fin n → HolderSpace α X ℝ)
    (dG₁ dG₂ : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B D : ℝ} (hB0 : 0 ≤ B) (hD : 0 ≤ D)
    (hGi₁ : ∀ a c, ‖Ginv₁ a c‖ ≤ B) (hGi₂ : ∀ a c, ‖Ginv₂ a c‖ ≤ B)
    (hdG₁ : ∀ m a c, ‖dG₁ m a c‖ ≤ B) (hdG₂ : ∀ m a c, ‖dG₂ m a c‖ ≤ B)
    (hdGi_diff : ∀ a c, ‖Ginv₁ a c - Ginv₂ a c‖ ≤ D)
    (hddG_diff : ∀ m a c, ‖dG₁ m a c - dG₂ m a c‖ ≤ D) (m p q : Fin n) :
    ‖algdGinv Ginv₁ dG₁ m p q - algdGinv Ginv₂ dG₂ m p q‖ ≤ 3 * ((n : ℝ) + 1) ^ 2 * B ^ 2 * D := by
  have heq : algdGinv Ginv₁ dG₁ m p q - algdGinv Ginv₂ dG₂ m p q = -(∑ a, ∑ c,
      (Ginv₁ p a * dG₁ m a c * Ginv₁ c q - Ginv₂ p a * dG₂ m a c * Ginv₂ c q)) := by
    simp only [algdGinv, Finset.sum_sub_distrib]; abel
  rw [heq, norm_neg]
  refine (norm_sum_fin_le (C := 3 * ((n : ℝ) + 1) * B ^ 2 * D) (by positivity) fun a ↦
    (norm_sum_fin_le (C := 3 * B ^ 2 * D) (by positivity) fun c ↦ ?_).trans_eq (by ring)).trans_eq
    (by ring)
  have h12 : ‖Ginv₁ p a * dG₁ m a c - Ginv₂ p a * dG₂ m a c‖ ≤ 2 * B * D := by
    calc _ ≤ ‖Ginv₁ p a‖ * ‖dG₁ m a c - dG₂ m a c‖ + ‖Ginv₁ p a - Ginv₂ p a‖ * ‖dG₂ m a c‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ B * D + D * B :=
          add_le_add (mul_le_mul (hGi₁ p a) (hddG_diff m a c) (norm_nonneg _) hB0)
            (mul_le_mul (hdGi_diff p a) (hdG₂ m a c) (norm_nonneg _) hD)
      _ = 2 * B * D := by ring
  have h1n : ‖Ginv₁ p a * dG₁ m a c‖ ≤ B ^ 2 :=
    (norm_mul_le _ _).trans <|
      (mul_le_mul (hGi₁ p a) (hdG₁ m a c) (norm_nonneg _) hB0).trans_eq (by ring)
  calc _ ≤ ‖Ginv₁ p a * dG₁ m a c‖ * ‖Ginv₁ c q - Ginv₂ c q‖ +
          ‖Ginv₁ p a * dG₁ m a c - Ginv₂ p a * dG₂ m a c‖ * ‖Ginv₂ c q‖ :=
        norm_mul_sub_mul_le _ _ _ _
    _ ≤ B ^ 2 * D + (2 * B * D) * B :=
        add_le_add (mul_le_mul h1n (hdGi_diff c q) (norm_nonneg _) (by positivity))
          (mul_le_mul h12 (hGi₂ c q) (norm_nonneg _) (by positivity))
    _ = 3 * B ^ 2 * D := by ring

private theorem norm_algWc_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (Ginv : Fin n → Fin n → HolderSpace α X ℝ) (dG Γ₀ : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B : ℝ} (hB : 1 ≤ B) (hGi : ∀ a c, ‖Ginv a c‖ ≤ B) (hdG : ∀ m a c, ‖dG m a c‖ ≤ B)
    (hΓ₀ : ∀ p q r, ‖Γ₀ p q r‖ ≤ B) (r : Fin n) :
    ‖algWc Ginv dG Γ₀ r‖ ≤ 3 * ((n : ℝ) + 1) ^ 3 * B ^ 3 := by
  let N : ℝ := (n : ℝ) + 1
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓsub (p q r : Fin n) : ‖algGamma Ginv dG p q r - Γ₀ p q r‖ ≤ 3 * N * B ^ 2 := by
    have h1 : B ≤ N * B ^ 2 := by nlinarith [sq_nonneg B]
    exact (norm_sub_le _ _).trans
      (by linarith [norm_algGamma_le Ginv dG hB0 hGi hdG p q r, hΓ₀ p q r])
  refine (norm_sum_fin_le (C := 3 * N ^ 2 * B ^ 3) (by positivity) fun p ↦
    (norm_sum_fin_le (C := 3 * N * B ^ 3) (by positivity) fun q ↦
      (norm_mul_le _ _).trans <|
        (mul_le_mul (hGi p q) (hΓsub p q r) (norm_nonneg _) hB0).trans_eq
          (by ring)).trans_eq (by ring)).trans_eq (by ring)

private theorem norm_algWc_sub_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (Ginv₁ Ginv₂ : Fin n → Fin n → HolderSpace α X ℝ)
    (dG₁ dG₂ Γ₀ : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hGi₁ : ∀ a c, ‖Ginv₁ a c‖ ≤ B) (hGi₂ : ∀ a c, ‖Ginv₂ a c‖ ≤ B)
    (hdG₂ : ∀ m a c, ‖dG₂ m a c‖ ≤ B) (hΓ₀ : ∀ p q r, ‖Γ₀ p q r‖ ≤ B)
    (hdGi_diff : ∀ a c, ‖Ginv₁ a c - Ginv₂ a c‖ ≤ D)
    (hddG_diff : ∀ m a c, ‖dG₁ m a c - dG₂ m a c‖ ≤ D) (r : Fin n) :
    ‖algWc Ginv₁ dG₁ Γ₀ r - algWc Ginv₂ dG₂ Γ₀ r‖ ≤ 6 * ((n : ℝ) + 1) ^ 3 * B ^ 2 * D := by
  let N : ℝ := (n : ℝ) + 1
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show algWc Ginv₁ dG₁ Γ₀ r - algWc Ginv₂ dG₂ Γ₀ r = ∑ p, ∑ q,
      (Ginv₁ p q * (algGamma Ginv₁ dG₁ p q r - Γ₀ p q r) -
        Ginv₂ p q * (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)) by
    simp only [algWc, ← Finset.sum_sub_distrib]]
  refine (norm_sum_fin_le (C := 6 * N ^ 2 * B ^ 2 * D) (by positivity) fun p ↦
    (norm_sum_fin_le (C := 6 * N * B ^ 2 * D) (by positivity) fun q ↦ ?_).trans_eq
      (by ring)).trans_eq (by ring)
  have hΓsub : ‖algGamma Ginv₂ dG₂ p q r - Γ₀ p q r‖ ≤ 3 * N * B ^ 2 := by
    have h1 : B ≤ N * B ^ 2 := by nlinarith [sq_nonneg B]
    exact (norm_sub_le _ _).trans
      (by linarith [norm_algGamma_le Ginv₂ dG₂ hB0 hGi₂ hdG₂ p q r, hΓ₀ p q r])
  have hsub : (algGamma Ginv₁ dG₁ p q r - Γ₀ p q r) - (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r) =
      algGamma Ginv₁ dG₁ p q r - algGamma Ginv₂ dG₂ p q r := by abel
  calc _ ≤ ‖Ginv₁ p q‖ * ‖(algGamma Ginv₁ dG₁ p q r - Γ₀ p q r) -
            (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)‖ +
          ‖Ginv₁ p q - Ginv₂ p q‖ * ‖algGamma Ginv₂ dG₂ p q r - Γ₀ p q r‖ :=
        norm_mul_sub_mul_le _ _ _ _
    _ ≤ B * (3 * N * B * D) + D * (3 * N * B ^ 2) := by
        rw [hsub]
        exact add_le_add
          (mul_le_mul (hGi₁ p q)
            (norm_algGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hdG₂ hdGi_diff hddG_diff p q r)
            (norm_nonneg _) hB0)
          (mul_le_mul (hdGi_diff p q) hΓsub (norm_nonneg _) hD)
    _ = 6 * N * B ^ 2 * D := by ring

private theorem norm_algHalfLow_sub_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (G₁ G₂ Ginv₁ Ginv₂ : Fin n → Fin n → HolderSpace α X ℝ)
    (dG₁ dG₂ Γ₀ : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hG₁ : ∀ a c, ‖G₁ a c‖ ≤ B)
    (hGi₁ : ∀ a c, ‖Ginv₁ a c‖ ≤ B) (hGi₂ : ∀ a c, ‖Ginv₂ a c‖ ≤ B)
    (hdG₁ : ∀ m a c, ‖dG₁ m a c‖ ≤ B) (hdG₂ : ∀ m a c, ‖dG₂ m a c‖ ≤ B)
    (hΓ₀ : ∀ p q r, ‖Γ₀ p q r‖ ≤ B) (hdΓ₀ : ∀ m p q r, ‖dΓ₀ m p q r‖ ≤ B)
    (hdG_diff : ∀ a c, ‖G₁ a c - G₂ a c‖ ≤ D)
    (hdGi_diff : ∀ a c, ‖Ginv₁ a c - Ginv₂ a c‖ ≤ D)
    (hddG_diff : ∀ m a c, ‖dG₁ m a c - dG₂ m a c‖ ≤ D) (a' b' : Fin n) :
    ‖algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ a' b' - algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ a' b'‖ ≤
      55 * ((n : ℝ) + 1) ^ 6 * B ^ 6 * D := by
  let N : ℝ := (n : ℝ) + 1
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓsub_n (p q r : Fin n) : ‖algGamma Ginv₂ dG₂ p q r - Γ₀ p q r‖ ≤ 3 * N * B ^ 2 := by
    have h1 : B ≤ N * B ^ 2 := by nlinarith [sq_nonneg B]
    exact (norm_sub_le _ _).trans
      (by linarith [norm_algGamma_le Ginv₂ dG₂ hB0 hGi₂ hdG₂ p q r, hΓ₀ p q r])
  have hDΓadd_n (p q r : Fin n) : ‖algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r‖ ≤
      3 * N ^ 3 * B ^ 4 := by
    have h1 : B ≤ N ^ 3 * B ^ 4 := by
      have h13 : 1 ≤ N ^ 3 * B ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) (one_le_pow₀ hB)
      nlinarith
    exact (norm_add_le _ _).trans
      (by linarith [norm_algDGamma_le Ginv₂ dG₂ hB0 hGi₂ hdG₂ a' p q r, hdΓ₀ a' p q r])
  rw [show algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ a' b' - algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ a' b' =
      ∑ r, (G₁ b' r *
        ((∑ p, ∑ q, algdGinv Ginv₁ dG₁ a' p q * (algGamma Ginv₁ dG₁ p q r - Γ₀ p q r)) -
          (∑ p, ∑ q, Ginv₁ p q * (algDGamma Ginv₁ dG₁ a' p q r + dΓ₀ a' p q r)) +
          ∑ s, algGamma Ginv₁ dG₁ a' s r * algWc Ginv₁ dG₁ Γ₀ s) -
      G₂ b' r *
        ((∑ p, ∑ q, algdGinv Ginv₂ dG₂ a' p q * (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)) -
          (∑ p, ∑ q, Ginv₂ p q * (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r)) +
          ∑ s, algGamma Ginv₂ dG₂ a' s r * algWc Ginv₂ dG₂ Γ₀ s)) by
    simp only [algHalfLow, ← Finset.sum_sub_distrib]]
  refine (norm_sum_fin_le (C := 55 * N ^ 5 * B ^ 6 * D) (by positivity) fun r ↦ ?_).trans_eq
    (by ring)
  have hP2_n : ‖∑ p, ∑ q, algdGinv Ginv₂ dG₂ a' p q * (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)‖ ≤
      3 * N ^ 5 * B ^ 5 :=
    (norm_sum_fin_le (C := 3 * N ^ 4 * B ^ 5) (by positivity) fun p ↦
      (norm_sum_fin_le (C := 3 * N ^ 3 * B ^ 5) (by positivity) fun q ↦
        (norm_mul_le _ _).trans <|
          (mul_le_mul (norm_algdGinv_le Ginv₂ dG₂ hB0 hGi₂ hdG₂ a' p q) (hΓsub_n p q r)
            (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans_eq (by ring)).trans_eq
      (by ring)
  have hQ2_n : ‖∑ p, ∑ q, Ginv₂ p q * (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r)‖ ≤
      3 * N ^ 5 * B ^ 5 :=
    (norm_sum_fin_le (C := 3 * N ^ 4 * B ^ 5) (by positivity) fun p ↦
      (norm_sum_fin_le (C := 3 * N ^ 3 * B ^ 5) (by positivity) fun q ↦
        (norm_mul_le _ _).trans <|
          (mul_le_mul (hGi₂ p q) (hDΓadd_n p q r) (norm_nonneg _) hB0).trans_eq
            (by ring)).trans_eq (by ring)).trans_eq (by ring)
  have hR2_n : ‖∑ s, algGamma Ginv₂ dG₂ a' s r * algWc Ginv₂ dG₂ Γ₀ s‖ ≤ 6 * N ^ 5 * B ^ 5 :=
    (norm_sum_fin_le (C := 6 * N ^ 4 * B ^ 5) (by positivity) fun s ↦
      (norm_mul_le _ _).trans <|
        (mul_le_mul (norm_algGamma_le Ginv₂ dG₂ hB0 hGi₂ hdG₂ a' s r)
          (norm_algWc_le Ginv₂ dG₂ Γ₀ hB hGi₂ hdG₂ hΓ₀ s) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)).trans_eq (by ring)
  have hbr2_n : ‖(∑ p, ∑ q, algdGinv Ginv₂ dG₂ a' p q * (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)) -
      (∑ p, ∑ q, Ginv₂ p q * (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r)) +
      ∑ s, algGamma Ginv₂ dG₂ a' s r * algWc Ginv₂ dG₂ Γ₀ s‖ ≤ 12 * N ^ 5 * B ^ 5 :=
    (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
  have hPd : ‖(∑ p, ∑ q, algdGinv Ginv₁ dG₁ a' p q * (algGamma Ginv₁ dG₁ p q r - Γ₀ p q r)) -
      (∑ p, ∑ q, algdGinv Ginv₂ dG₂ a' p q * (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r))‖ ≤
      12 * N ^ 5 * B ^ 4 * D := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_fin_le (C := 12 * N ^ 4 * B ^ 4 * D) (by positivity) fun p ↦ ?_).trans_eq
      (by ring)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_fin_le (C := 12 * N ^ 3 * B ^ 4 * D) (by positivity) fun q ↦ ?_).trans_eq
      (by ring)
    have hsub : (algGamma Ginv₁ dG₁ p q r - Γ₀ p q r) - (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r) =
        algGamma Ginv₁ dG₁ p q r - algGamma Ginv₂ dG₂ p q r := by abel
    calc _ ≤ ‖algdGinv Ginv₁ dG₁ a' p q‖ * ‖(algGamma Ginv₁ dG₁ p q r - Γ₀ p q r) -
              (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)‖ +
            ‖algdGinv Ginv₁ dG₁ a' p q - algdGinv Ginv₂ dG₂ a' p q‖ *
              ‖algGamma Ginv₂ dG₂ p q r - Γ₀ p q r‖ := norm_mul_sub_mul_le _ _ _ _
      _ ≤ (N ^ 2 * B ^ 3) * (3 * N * B * D) + (3 * N ^ 2 * B ^ 2 * D) * (3 * N * B ^ 2) := by
          rw [hsub]
          exact add_le_add
            (mul_le_mul (norm_algdGinv_le Ginv₁ dG₁ hB0 hGi₁ hdG₁ a' p q)
              (norm_algGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hdG₂ hdGi_diff hddG_diff p q r)
              (norm_nonneg _) (by positivity))
            (mul_le_mul
              (norm_algdGinv_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hGi₂ hdG₁ hdG₂ hdGi_diff
                hddG_diff a' p q)
              (hΓsub_n p q r) (norm_nonneg _) (by positivity))
      _ = 12 * N ^ 3 * B ^ 4 * D := by ring
  have hQd : ‖(∑ p, ∑ q, Ginv₁ p q * (algDGamma Ginv₁ dG₁ a' p q r + dΓ₀ a' p q r)) -
      (∑ p, ∑ q, Ginv₂ p q * (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r))‖ ≤
      10 * N ^ 5 * B ^ 4 * D := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_fin_le (C := 10 * N ^ 4 * B ^ 4 * D) (by positivity) fun p ↦ ?_).trans_eq
      (by ring)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_fin_le (C := 10 * N ^ 3 * B ^ 4 * D) (by positivity) fun q ↦ ?_).trans_eq
      (by ring)
    have hsub : (algDGamma Ginv₁ dG₁ a' p q r + dΓ₀ a' p q r) -
        (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r) =
        algDGamma Ginv₁ dG₁ a' p q r - algDGamma Ginv₂ dG₂ a' p q r := by abel
    calc _ ≤ ‖Ginv₁ p q‖ * ‖(algDGamma Ginv₁ dG₁ a' p q r + dΓ₀ a' p q r) -
              (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r)‖ +
            ‖Ginv₁ p q - Ginv₂ p q‖ * ‖algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ B * (7 * N ^ 3 * B ^ 3 * D) + D * (3 * N ^ 3 * B ^ 4) := by
          rw [hsub]
          exact add_le_add
            (mul_le_mul (hGi₁ p q)
              (norm_algDGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hGi₂ hdG₁ hdG₂ hdGi_diff
                hddG_diff a' p q r)
              (norm_nonneg _) hB0)
            (mul_le_mul (hdGi_diff p q) (hDΓadd_n p q r) (norm_nonneg _) hD)
      _ = 10 * N ^ 3 * B ^ 4 * D := by ring
  have hRd : ‖(∑ s, algGamma Ginv₁ dG₁ a' s r * algWc Ginv₁ dG₁ Γ₀ s) -
      (∑ s, algGamma Ginv₂ dG₂ a' s r * algWc Ginv₂ dG₂ Γ₀ s)‖ ≤ 21 * N ^ 5 * B ^ 4 * D := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_fin_le (C := 21 * N ^ 4 * B ^ 4 * D) (by positivity) fun s ↦ ?_).trans_eq
      (by ring)
    calc _ ≤ ‖algGamma Ginv₁ dG₁ a' s r‖ * ‖algWc Ginv₁ dG₁ Γ₀ s - algWc Ginv₂ dG₂ Γ₀ s‖ +
            ‖algGamma Ginv₁ dG₁ a' s r - algGamma Ginv₂ dG₂ a' s r‖ * ‖algWc Ginv₂ dG₂ Γ₀ s‖ :=
          norm_mul_sub_mul_le _ _ _ _
      _ ≤ (2 * N * B ^ 2) * (6 * N ^ 3 * B ^ 2 * D) + (3 * N * B * D) * (3 * N ^ 3 * B ^ 3) :=
          add_le_add
            (mul_le_mul (norm_algGamma_le Ginv₁ dG₁ hB0 hGi₁ hdG₁ a' s r)
              (norm_algWc_sub_le Ginv₁ Ginv₂ dG₁ dG₂ Γ₀ hB hD hGi₁ hGi₂ hdG₂ hΓ₀ hdGi_diff
                hddG_diff s)
              (norm_nonneg _) (by positivity))
            (mul_le_mul
              (norm_algGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hdG₂ hdGi_diff hddG_diff a' s r)
              (norm_algWc_le Ginv₂ dG₂ Γ₀ hB hGi₂ hdG₂ hΓ₀ s) (norm_nonneg _) (by positivity))
      _ = 21 * N ^ 4 * B ^ 4 * D := by ring
  have hbr_d : ‖((∑ p, ∑ q, algdGinv Ginv₁ dG₁ a' p q * (algGamma Ginv₁ dG₁ p q r - Γ₀ p q r)) -
        (∑ p, ∑ q, Ginv₁ p q * (algDGamma Ginv₁ dG₁ a' p q r + dΓ₀ a' p q r)) +
        ∑ s, algGamma Ginv₁ dG₁ a' s r * algWc Ginv₁ dG₁ Γ₀ s) -
      ((∑ p, ∑ q, algdGinv Ginv₂ dG₂ a' p q * (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)) -
        (∑ p, ∑ q, Ginv₂ p q * (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r)) +
        ∑ s, algGamma Ginv₂ dG₂ a' s r * algWc Ginv₂ dG₂ Γ₀ s)‖ ≤ 43 * N ^ 5 * B ^ 4 * D := by
    have heq : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : HolderSpace α X ℝ,
        (x₁ - y₁ + z₁) - (x₂ - y₂ + z₂) = (x₁ - x₂) - (y₁ - y₂) + (z₁ - z₂) :=
      fun _ _ _ _ _ _ ↦ by abel
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
  have hB5 : B ^ 5 ≤ B ^ 6 := by
    calc B ^ 5 = B ^ 5 * 1 := (mul_one _).symm
      _ ≤ B ^ 5 * B := mul_le_mul_of_nonneg_left hB (pow_nonneg hB0 5)
      _ = B ^ 6 := by ring
  have hprod1 : B * (43 * N ^ 5 * B ^ 4 * D) + D * (12 * N ^ 5 * B ^ 5) ≤
      55 * N ^ 5 * B ^ 6 * D := by
    have h1 : B * (43 * N ^ 5 * B ^ 4 * D) + D * (12 * N ^ 5 * B ^ 5) =
        55 * N ^ 5 * B ^ 5 * D := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB5 (by positivity)) hD
  calc _ ≤ ‖G₁ b' r‖ * ‖((∑ p, ∑ q, algdGinv Ginv₁ dG₁ a' p q *
            (algGamma Ginv₁ dG₁ p q r - Γ₀ p q r)) -
          (∑ p, ∑ q, Ginv₁ p q * (algDGamma Ginv₁ dG₁ a' p q r + dΓ₀ a' p q r)) +
          ∑ s, algGamma Ginv₁ dG₁ a' s r * algWc Ginv₁ dG₁ Γ₀ s) -
        ((∑ p, ∑ q, algdGinv Ginv₂ dG₂ a' p q * (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)) -
          (∑ p, ∑ q, Ginv₂ p q * (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r)) +
          ∑ s, algGamma Ginv₂ dG₂ a' s r * algWc Ginv₂ dG₂ Γ₀ s)‖ +
        ‖G₁ b' r - G₂ b' r‖ * ‖(∑ p, ∑ q, algdGinv Ginv₂ dG₂ a' p q *
            (algGamma Ginv₂ dG₂ p q r - Γ₀ p q r)) -
          (∑ p, ∑ q, Ginv₂ p q * (algDGamma Ginv₂ dG₂ a' p q r + dΓ₀ a' p q r)) +
          ∑ s, algGamma Ginv₂ dG₂ a' s r * algWc Ginv₂ dG₂ Γ₀ s‖ := norm_mul_sub_mul_le _ _ _ _
    _ ≤ B * (43 * N ^ 5 * B ^ 4 * D) + D * (12 * N ^ 5 * B ^ 5) :=
        add_le_add (mul_le_mul (hG₁ b' r) hbr_d (norm_nonneg _) hB0)
          (mul_le_mul (hdG_diff b' r) hbr2_n (norm_nonneg _) hD)
    _ ≤ 55 * N ^ 5 * B ^ 6 * D := hprod1

/-- Uniform Lipschitz estimate for `deTurckLowAlgRaw` in `HolderSpace α X ℝ`. -/
theorem norm_deTurckLowAlgRaw_sub_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (G₁ G₂ Ginv₁ Ginv₂ : Fin n → Fin n → HolderSpace α X ℝ)
    (dG₁ dG₂ Γ₀ : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hG₁ : ∀ a c, ‖G₁ a c‖ ≤ B) (_hG₂ : ∀ a c, ‖G₂ a c‖ ≤ B)
    (hGi₁ : ∀ a c, ‖Ginv₁ a c‖ ≤ B) (hGi₂ : ∀ a c, ‖Ginv₂ a c‖ ≤ B)
    (hdG₁ : ∀ m a c, ‖dG₁ m a c‖ ≤ B) (hdG₂ : ∀ m a c, ‖dG₂ m a c‖ ≤ B)
    (hΓ₀ : ∀ p q r, ‖Γ₀ p q r‖ ≤ B) (hdΓ₀ : ∀ m p q r, ‖dΓ₀ m p q r‖ ≤ B)
    (hdG_diff : ∀ a c, ‖G₁ a c - G₂ a c‖ ≤ D)
    (hdGi_diff : ∀ a c, ‖Ginv₁ a c - Ginv₂ a c‖ ≤ D)
    (hddG_diff : ∀ m a c, ‖dG₁ m a c - dG₂ m a c‖ ≤ D) (j k : Fin n) :
    ‖deTurckLowAlgRaw G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k - deTurckLowAlgRaw G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k‖ ≤
      200 * ((n : ℝ) + 1) ^ 6 * B ^ 6 * D := by
  let N : ℝ := (n : ℝ) + 1
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hT1 : ‖(2 : ℝ) • ∑ i, (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₁ dG₁ j i k i) -
      (2 : ℝ) • ∑ i, (algDGamma Ginv₂ dG₂ i j k i - algDGamma Ginv₂ dG₂ j i k i)‖ ≤
      28 * N ^ 4 * B ^ 3 * D := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hs := norm_sum_fin_le
      (f := fun i ↦ (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₁ dG₁ j i k i) -
        (algDGamma Ginv₂ dG₂ i j k i - algDGamma Ginv₂ dG₂ j i k i))
      (C := 14 * N ^ 3 * B ^ 3 * D) (by positivity) fun i ↦ by
      have heq : (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₁ dG₁ j i k i) -
          (algDGamma Ginv₂ dG₂ i j k i - algDGamma Ginv₂ dG₂ j i k i) =
          (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₂ dG₂ i j k i) -
          (algDGamma Ginv₁ dG₁ j i k i - algDGamma Ginv₂ dG₂ j i k i) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_algDGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hGi₂ hdG₁ hdG₂ hdGi_diff
          hddG_diff i j k i,
          norm_algDGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hGi₂ hdG₁ hdG₂ hdGi_diff
          hddG_diff j i k i])
    linarith
  have hT2 : ‖(2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
        algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i) -
      (2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i -
        algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i)‖ ≤ 48 * N ^ 4 * B ^ 3 * D := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hprod_Γ (a₁ b₁ c₁ a₂ b₂ c₂ : Fin n) :
        ‖algGamma Ginv₁ dG₁ a₁ b₁ c₁ * algGamma Ginv₁ dG₁ a₂ b₂ c₂ -
          algGamma Ginv₂ dG₂ a₁ b₁ c₁ * algGamma Ginv₂ dG₂ a₂ b₂ c₂‖ ≤ 12 * N ^ 2 * B ^ 3 * D := by
      calc _ ≤ ‖algGamma Ginv₁ dG₁ a₁ b₁ c₁‖ *
              ‖algGamma Ginv₁ dG₁ a₂ b₂ c₂ - algGamma Ginv₂ dG₂ a₂ b₂ c₂‖ +
            ‖algGamma Ginv₁ dG₁ a₁ b₁ c₁ - algGamma Ginv₂ dG₂ a₁ b₁ c₁‖ *
              ‖algGamma Ginv₂ dG₂ a₂ b₂ c₂‖ := norm_mul_sub_mul_le _ _ _ _
        _ ≤ (2 * N * B ^ 2) * (3 * N * B * D) + (3 * N * B * D) * (2 * N * B ^ 2) :=
            add_le_add
              (mul_le_mul (norm_algGamma_le Ginv₁ dG₁ hB0 hGi₁ hdG₁ a₁ b₁ c₁)
                (norm_algGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hdG₂ hdGi_diff hddG_diff
                  a₂ b₂ c₂) (norm_nonneg _) (by positivity))
              (mul_le_mul
                (norm_algGamma_sub_le Ginv₁ Ginv₂ dG₁ dG₂ hB0 hD hGi₁ hdG₂ hdGi_diff hddG_diff
                  a₁ b₁ c₁)
                (norm_algGamma_le Ginv₂ dG₂ hB0 hGi₂ hdG₂ a₂ b₂ c₂) (norm_nonneg _) (by positivity))
        _ = 12 * N ^ 2 * B ^ 3 * D := by ring
    have hs := norm_sum_fin_le
      (f := fun i ↦ (∑ m, (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
          algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i)) -
        (∑ m, (algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i -
          algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i)))
      (C := 24 * N ^ 3 * B ^ 3 * D) (by positivity) fun i ↦ by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_fin_le (C := 24 * N ^ 2 * B ^ 3 * D) (by positivity) fun m ↦ ?_).trans_eq
        (by ring)
      have heq : (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
            algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i) -
          (algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i -
            algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i) =
          (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
            algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i) -
          (algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i -
            algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [hprod_Γ j k m i m i, hprod_Γ i k m j m i])
    linarith
  have hHjk := norm_algHalfLow_sub_le G₁ G₂ Ginv₁ Ginv₂ dG₁ dG₂ Γ₀ dΓ₀ hB hD hG₁ hGi₁ hGi₂
    hdG₁ hdG₂ hΓ₀ hdΓ₀ hdG_diff hdGi_diff hddG_diff j k
  have hHkj := norm_algHalfLow_sub_le G₁ G₂ Ginv₁ Ginv₂ dG₁ dG₂ Γ₀ dΓ₀ hB hD hG₁ hGi₁ hGi₂
    hdG₁ hdG₂ hΓ₀ hdΓ₀ hdG_diff hdGi_diff hddG_diff k j
  have hNB : N ^ 4 * B ^ 3 ≤ N ^ 6 * B ^ 6 := by
    have h1 : N ^ 4 ≤ N ^ 6 := by
      have : 1 ≤ N ^ 2 := one_le_pow₀ hN1
      nlinarith [pow_nonneg hN0 4]
    have h2 : B ^ 3 ≤ B ^ 6 := by
      have : 1 ≤ B ^ 3 := one_le_pow₀ hB
      nlinarith [pow_nonneg hB0 3]
    exact mul_le_mul h1 h2 (pow_nonneg hB0 3) (pow_nonneg hN0 6)
  have hsplit : deTurckLowAlgRaw G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k -
      deTurckLowAlgRaw G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k =
      ((2 : ℝ) • ∑ i, (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₁ dG₁ j i k i) -
        (2 : ℝ) • ∑ i, (algDGamma Ginv₂ dG₂ i j k i - algDGamma Ginv₂ dG₂ j i k i)) -
      ((2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
          algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i) -
        (2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i -
          algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i)) +
      (algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k - algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k) +
      (algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ k j - algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ k j) := by
    change ((2 : ℝ) • ∑ i, (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₁ dG₁ j i k i) -
        (2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
          algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i) +
        algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k + algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ k j) -
      ((2 : ℝ) • ∑ i, (algDGamma Ginv₂ dG₂ i j k i - algDGamma Ginv₂ dG₂ j i k i) -
        (2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i -
          algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i) +
        algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k + algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ k j) = _
    abel
  rw [hsplit]
  have htri1 := norm_add_le
    (((2 : ℝ) • ∑ i, (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₁ dG₁ j i k i) -
        (2 : ℝ) • ∑ i, (algDGamma Ginv₂ dG₂ i j k i - algDGamma Ginv₂ dG₂ j i k i)) -
      ((2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
          algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i) -
        (2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i -
          algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i)) +
      (algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k - algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k))
    (algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ k j - algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ k j)
  have htri2 := norm_add_le
    (((2 : ℝ) • ∑ i, (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₁ dG₁ j i k i) -
        (2 : ℝ) • ∑ i, (algDGamma Ginv₂ dG₂ i j k i - algDGamma Ginv₂ dG₂ j i k i)) -
      ((2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
          algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i) -
        (2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i -
          algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i)))
    (algHalfLow G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k - algHalfLow G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k)
  have htri3 := norm_sub_le
    ((2 : ℝ) • ∑ i, (algDGamma Ginv₁ dG₁ i j k i - algDGamma Ginv₁ dG₁ j i k i) -
      (2 : ℝ) • ∑ i, (algDGamma Ginv₂ dG₂ i j k i - algDGamma Ginv₂ dG₂ j i k i))
    ((2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₁ dG₁ j k m * algGamma Ginv₁ dG₁ i m i -
        algGamma Ginv₁ dG₁ i k m * algGamma Ginv₁ dG₁ j m i) -
      (2 : ℝ) • ∑ i, ∑ m, (algGamma Ginv₂ dG₂ j k m * algGamma Ginv₂ dG₂ i m i -
        algGamma Ginv₂ dG₂ i k m * algGamma Ginv₂ dG₂ j m i))
  have h186 : 28 * N ^ 4 * B ^ 3 * D + 48 * N ^ 4 * B ^ 3 * D ≤ 76 * N ^ 6 * B ^ 6 * D := by
    have h1 : 28 * N ^ 4 * B ^ 3 * D + 48 * N ^ 4 * B ^ 3 * D = 76 * (N ^ 4 * B ^ 3) * D := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNB (by norm_num : (0 : ℝ) ≤ 76)) hD).trans_eq (by ring)
  have h186_200 : 186 * N ^ 6 * B ^ 6 * D ≤ 200 * N ^ 6 * B ^ 6 * D := by
    have : 0 ≤ N ^ 6 * B ^ 6 * D := by positivity
    linarith
  linarith

/-- Uniform Lipschitz estimate for the symmetrized `deTurckLowAlg` in `HolderSpace α X ℝ`. -/
theorem norm_deTurckLowAlg_sub_le {α : ℝ≥0} {X : Type*} [MetricSpace X] {n : ℕ}
    (G₁ G₂ Ginv₁ Ginv₂ : Fin n → Fin n → HolderSpace α X ℝ)
    (dG₁ dG₂ Γ₀ : Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    (dΓ₀ : Fin n → Fin n → Fin n → Fin n → HolderSpace α X ℝ)
    {B D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hG₁ : ∀ a c, ‖G₁ a c‖ ≤ B) (hG₂ : ∀ a c, ‖G₂ a c‖ ≤ B)
    (hGi₁ : ∀ a c, ‖Ginv₁ a c‖ ≤ B) (hGi₂ : ∀ a c, ‖Ginv₂ a c‖ ≤ B)
    (hdG₁ : ∀ m a c, ‖dG₁ m a c‖ ≤ B) (hdG₂ : ∀ m a c, ‖dG₂ m a c‖ ≤ B)
    (hΓ₀ : ∀ p q r, ‖Γ₀ p q r‖ ≤ B) (hdΓ₀ : ∀ m p q r, ‖dΓ₀ m p q r‖ ≤ B)
    (hdG_diff : ∀ a c, ‖G₁ a c - G₂ a c‖ ≤ D)
    (hdGi_diff : ∀ a c, ‖Ginv₁ a c - Ginv₂ a c‖ ≤ D)
    (hddG_diff : ∀ m a c, ‖dG₁ m a c - dG₂ m a c‖ ≤ D) (j k : Fin n) :
    ‖deTurckLowAlg G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k - deTurckLowAlg G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k‖ ≤
      200 * ((n : ℝ) + 1) ^ 6 * B ^ 6 * D := by
  have heq : deTurckLowAlg G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k - deTurckLowAlg G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k =
      (2⁻¹ : ℝ) • ((deTurckLowAlgRaw G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k -
          deTurckLowAlgRaw G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k) +
        (deTurckLowAlgRaw G₁ Ginv₁ dG₁ Γ₀ dΓ₀ k j -
          deTurckLowAlgRaw G₂ Ginv₂ dG₂ Γ₀ dΓ₀ k j)) := by
    simp only [deTurckLowAlg, ← smul_sub]; congr 1; abel
  rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h1 := norm_deTurckLowAlgRaw_sub_le G₁ G₂ Ginv₁ Ginv₂ dG₁ dG₂ Γ₀ dΓ₀ hB hD
    hG₁ hG₂ hGi₁ hGi₂ hdG₁ hdG₂ hΓ₀ hdΓ₀ hdG_diff hdGi_diff hddG_diff j k
  have h2 := norm_deTurckLowAlgRaw_sub_le G₁ G₂ Ginv₁ Ginv₂ dG₁ dG₂ Γ₀ dΓ₀ hB hD
    hG₁ hG₂ hGi₁ hGi₂ hdG₁ hdG₂ hΓ₀ hdΓ₀ hdG_diff hdGi_diff hddG_diff k j
  have hadd := norm_add_le
    (deTurckLowAlgRaw G₁ Ginv₁ dG₁ Γ₀ dΓ₀ j k - deTurckLowAlgRaw G₂ Ginv₂ dG₂ Γ₀ dΓ₀ j k)
    (deTurckLowAlgRaw G₁ Ginv₁ dG₁ Γ₀ dΓ₀ k j - deTurckLowAlgRaw G₂ Ginv₂ dG₂ Γ₀ dΓ₀ k j)
  linarith


end AlgebraSection

end TauCeti.Manifold
