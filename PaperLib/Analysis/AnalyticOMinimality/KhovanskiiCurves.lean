/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integral Curves on Regular 1-Manifolds

Provides the differential-topological engine for the inductive step of Khovanskii's uniform
finiteness theorem:

* `Real.euclidNormSq` and `Real.euclidNorm`: smooth Euclidean norm on `Fin m → ℝ`.
* `Real.cofactorVec`: canonical kernel vector of an `n × (n + 1)` matrix via bordered determinants.
* `Real.exists_global_unit_curve`: global unit-speed integral curves parametrizing connected
  components of a closed regular 1-manifold `g ⁻¹' {ε} ⊆ ℝ ^ (n + 1)`.
-/

@[expose] public section

namespace Real

open Filter Function Metric Set Topology
open scoped ContDiff Matrix

/-! ### Section 1: Smooth Euclidean Norm on `Fin m → ℝ` -/

/-- Squared Euclidean norm `∑ j, (v j) ^ 2` on `Fin m → ℝ`. -/
def euclidNormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (v j) ^ 2

lemma euclidNormSq_def {m : ℕ} (v : Fin m → ℝ) :
    euclidNormSq v = ∑ j : Fin m, (v j) ^ 2 := rfl

/-- Euclidean norm `√(∑ j, (v j) ^ 2)` on `Fin m → ℝ`. -/
noncomputable def euclidNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq v)

lemma euclidNorm_def {m : ℕ} (v : Fin m → ℝ) :
    euclidNorm v = Real.sqrt (euclidNormSq v) := rfl

lemma euclidNormSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ euclidNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma euclidNormSq_eq_dotProduct {m : ℕ} (v : Fin m → ℝ) :
    euclidNormSq v = dotProduct v v := by
  simp [euclidNormSq, dotProduct, sq]

lemma euclidNormSq_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} :
    euclidNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext j
    have hj : (v j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (v k)).1 h j (Finset.mem_univ j)
    exact sq_eq_zero_iff.1 hj
  · rintro rfl
    simp [euclidNormSq]

lemma euclidNormSq_pos {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < euclidNormSq v :=
  lt_of_le_of_ne (euclidNormSq_nonneg v) (Ne.symm (mt euclidNormSq_eq_zero_iff.1 hv))

lemma euclidNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

lemma euclidNorm_pos {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < euclidNorm v :=
  Real.sqrt_pos.2 (euclidNormSq_pos hv)

lemma euclidNorm_sq {m : ℕ} (v : Fin m → ℝ) : (euclidNorm v) ^ 2 = euclidNormSq v :=
  Real.sq_sqrt (euclidNormSq_nonneg v)

lemma norm_le_euclidNorm {m : ℕ} (v : Fin m → ℝ) : ‖v‖ ≤ euclidNorm v := by
  rw [pi_norm_le_iff_of_nonneg (euclidNorm_nonneg v)]
  intro j
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

lemma euclidNormSq_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    euclidNormSq (c • v) = c ^ 2 * euclidNormSq v := by
  simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma euclidNorm_smul_inv {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    euclidNorm ((euclidNorm v)⁻¹ • v) = 1 := by
  have hpos : 0 < euclidNorm v := euclidNorm_pos hv
  rw [euclidNorm, euclidNormSq_smul, ← euclidNorm_sq v, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), Real.sqrt_one]

lemma norm_smul_inv_euclidNorm_le_one {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    ‖(euclidNorm v)⁻¹ • v‖ ≤ 1 := by
  simpa [euclidNorm_smul_inv hv] using norm_le_euclidNorm ((euclidNorm v)⁻¹ • v)

theorem contDiff_euclidNormSq {m : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (euclidNormSq : (Fin m → ℝ) → ℝ) := by
  unfold euclidNormSq
  exact ContDiff.sum fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).pow 2

theorem contDiffAt_euclidNorm {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (euclidNorm : (Fin m → ℝ) → ℝ) v :=
  (Real.contDiffAt_sqrt (euclidNormSq_pos hv).ne').comp v contDiff_euclidNormSq.contDiffAt

lemma hasDerivAt_dotProduct {m : ℕ} {u v : ℝ → Fin m → ℝ} {u' v' : Fin m → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ dotProduct (u s) (v s))
      (dotProduct u' (v t) + dotProduct (u t) v') t := by
  have hsum : (fun s ↦ dotProduct (u s) (v s)) = fun s ↦ ∑ j : Fin m, u s j * v s j := rfl
  rw [hsum]
  have hd : HasDerivAt (fun s ↦ ∑ j : Fin m, u s j * v s j)
      (∑ j : Fin m, (u' j * v t j + u t j * v' j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    let pj : (Fin m → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j
    have huj : HasDerivAt (fun s ↦ u s j) (u' j) t := pj.hasFDerivAt.comp_hasDerivAt t hu
    have hvj : HasDerivAt (fun s ↦ v s j) (v' j) t := pj.hasFDerivAt.comp_hasDerivAt t hv
    exact huj.mul hvj
  simpa [dotProduct, Finset.sum_add_distrib] using hd

lemma hasDerivAt_euclidNormSq_sub {m : ℕ} {γ : ℝ → Fin m → ℝ} {γ' z₀ : Fin m → ℝ}
    {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ euclidNormSq (γ s - z₀)) (2 * dotProduct (γ t - z₀) γ') t := by
  have heq :
      (fun s ↦ euclidNormSq (γ s - z₀)) = fun s ↦ dotProduct (γ s - z₀) (γ s - z₀) :=
    funext fun s ↦ euclidNormSq_eq_dotProduct _
  rw [heq]
  have hsub : HasDerivAt (fun s ↦ γ s - z₀) γ' t := hγ.sub_const z₀
  convert hasDerivAt_dotProduct hsub hsub using 1
  rw [dotProduct_comm γ' (γ t - z₀)]
  ring

/-! ### Section 2: Cofactor Vector Field -/

/-- Border an `n × (n + 1)` matrix `A` with an extra bottom row `w`. -/
def snocRow {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ) (w : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin (n + 1) → ℝ) (fun i ↦ A i) w)

@[simp]
lemma snocRow_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ)
    (w : Fin (n + 1) → ℝ) (i : Fin n) (j : Fin (n + 1)) :
    snocRow A w i.castSucc j = A i j := by
  simp [snocRow]

@[simp]
lemma snocRow_last {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ)
    (w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    snocRow A w (Fin.last n) j = w j := by
  simp [snocRow]

/-- Canonical kernel vector of an `n × (n + 1)` matrix `A`, defined via bordered determinants
`(snocRow A (Pi.single j 1)).det`. -/
def cofactorVec {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) : ℝ :=
  (snocRow A (Pi.single j (1 : ℝ))).det

/-- Bordered determinant identity: `v ⬝ᵥ cofactorVec A = det (snocRow A v)`. -/
theorem dotProduct_cofactorVec {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) :
    dotProduct v (cofactorVec A) = (snocRow A v).det := by
  let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := snocRow A (0 : Fin (n + 1) → ℝ)
  have hupd (w : Fin (n + 1) → ℝ) :
      snocRow A w = M₀.updateRow (Fin.last n) w := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [M₀]
    · simp [M₀]
  have hv_sum : v = ∑ j : Fin (n + 1), v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ (s : Finset (Fin (n + 1))),
      (M₀.updateRow (Fin.last n) (∑ j ∈ s, v j • Pi.single j (1 : ℝ))).det =
      ∑ j ∈ s, v j * (M₀.updateRow (Fin.last n) (Pi.single j (1 : ℝ))).det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) (by simp)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ih]
  rw [hupd v]
  conv_rhs => rw [hv_sum, hlin Finset.univ]
  simp only [dotProduct, cofactorVec, hupd]

/-- `cofactorVec A` always lies in the kernel of `A`. -/
theorem mulVec_cofactorVec {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    A *ᵥ cofactorVec A = 0 := by
  ext i
  simp only [Matrix.mulVec, Pi.zero_apply, dotProduct_cofactorVec]
  refine Matrix.det_zero_of_row_eq (i := i.castSucc) (j := Fin.last n)
    (Fin.castSucc_ne_last i) ?_
  ext j
  simp

/-- `cofactorVec A` is nonzero if and only if `A.mulVecLin` is surjective. -/
theorem cofactorVec_ne_zero_iff_surjective {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    cofactorVec A ≠ 0 ↔ Surjective A.mulVecLin := by
  constructor
  · intro hne y
    have hex : ∃ j : Fin (n + 1), cofactorVec A j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨j, hj⟩ := hex
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := snocRow A (Pi.single j (1 : ℝ))
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.2 hj
    let y₀ : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) y 0
    refine ⟨B⁻¹ *ᵥ y₀, ?_⟩
    ext i
    have hmul : (B *ᵥ (B⁻¹ *ᵥ y₀)) i.castSucc = y₀ i.castSucc := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
    simpa [B, y₀, Matrix.mulVec, dotProduct] using hmul
  · intro hsurj hzero
    -- Since `A.mulVecLin` is surjective, `ker A` has dimension `1`.
    have hker_dim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hr : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.2 hsurj
      rw [hr, finrank_top] at h1
      simp only [Module.finrank_fin_fun] at h1
      omega
    have hne_bot : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_dim
      omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    -- Extend `A` by `w` as the last row: `B := snocRow A w` has trivial kernel, so `det B ≠ 0`.
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := snocRow A w
    have hB_inj : Injective B.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hAu : A *ᵥ u = 0 := by
        ext i
        have := congrFun hu i.castSucc
        simpa [B, Matrix.mulVec, dotProduct] using this
      have hwu : dotProduct w u = 0 := by
        have := congrFun hu (Fin.last n)
        simpa [B, Matrix.mulVec, dotProduct] using this
      -- Since `finrank (ker A) = 1` and `w ≠ 0` is in `ker A`, `u = c • w`.
      have hspan : Submodule.span ℝ ({w} : Set (Fin (n + 1) → ℝ)) =
          LinearMap.ker A.mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_singleton_le_iff_mem _ _ |>.2 hw_ker) ?_
        rw [finrank_span_singleton hw_ne, hker_dim]
      have hu_span : u ∈ Submodule.span ℝ ({w} : Set (Fin (n + 1) → ℝ)) := by
        rw [hspan]
        exact hAu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu_span
      have hcw : c * dotProduct w w = 0 := by
        simpa [dotProduct_smul, smul_eq_mul] using hwu
      have hww : dotProduct w w ≠ 0 := by
        rw [← euclidNormSq_eq_dotProduct]
        exact (euclidNormSq_pos hw_ne).ne'
      have hc : c = 0 := (mul_eq_zero.1 hcw).resolve_right hww
      simp [hc]
    have hBdet : B.det ≠ 0 := by
      intro hdet0
      obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      exact hu_ne (hB_inj (by simpa using hu_zero))
    have hdot : dotProduct w (cofactorVec A) = B.det := dotProduct_cofactorVec A w
    rw [hzero, dotProduct_zero] at hdot
    exact hBdet hdot.symm

/-- When `cofactorVec A ≠ 0`, `ker A` is the 1-dimensional line spanned by `cofactorVec A`. -/
theorem ker_eq_span_cofactorVec {n : ℕ} {A : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hne : cofactorVec A ≠ 0) (v : Fin (n + 1) → ℝ) :
    A *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • cofactorVec A := by
  constructor
  · intro hv
    have hsurj : Surjective A.mulVecLin := (cofactorVec_ne_zero_iff_surjective A).1 hne
    have hker_dim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
      simp only [Module.finrank_fin_fun] at h1
      omega
    have hspan : Submodule.span ℝ ({cofactorVec A} : Set (Fin (n + 1) → ℝ)) =
        LinearMap.ker A.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_singleton_le_iff_mem _ _ |>.2 (mulVec_cofactorVec A)) ?_
      rw [finrank_span_singleton hne, hker_dim]
    have hv_mem : v ∈ Submodule.span ℝ ({cofactorVec A} : Set (Fin (n + 1) → ℝ)) := by
      rw [hspan]
      exact hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv_mem
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, mulVec_cofactorVec, smul_zero]

/-- When `cofactorVec A ≠ 0`, any vector orthogonal to `cofactorVec A` lies in `range Aᵀ`. -/
theorem exists_transpose_mulVec_of_dotProduct_cofactorVec_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin (n + 1)) ℝ} (hne : cofactorVec A ≠ 0)
    {u : Fin (n + 1) → ℝ} (hu : dotProduct u (cofactorVec A) = 0) :
    ∃ μ : Fin n → ℝ, Aᵀ *ᵥ μ = u := by
  have hsurj : Surjective A.mulVecLin := (cofactorVec_ne_zero_iff_surjective A).1 hne
  have hT_inj : Injective Aᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro μ hμ
    have hμ' : Aᵀ *ᵥ μ = 0 := hμ
    ext i
    obtain ⟨v, hv⟩ := hsurj (Pi.single i (1 : ℝ))
    have hv' : A *ᵥ v = Pi.single i (1 : ℝ) := hv
    have h1 : dotProduct μ (A *ᵥ v) = dotProduct (Aᵀ *ᵥ μ) v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hμ', zero_dotProduct, hv', dotProduct_single, mul_one] at h1
    exact h1
  let φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ dotProduct w (cofactorVec A)
      map_add' := fun w₁ w₂ ↦ add_dotProduct w₁ w₂ _
      map_smul' := fun c w ↦ by simp [smul_dotProduct] }
  have hle : LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.ker φ := by
    rintro w ⟨μ, rfl⟩
    change dotProduct (Aᵀ *ᵥ μ) (cofactorVec A) = 0
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, mulVec_cofactorVec,
      dotProduct_zero]
  have hφ_surj : Surjective φ := by
    intro r
    refine ⟨(r / euclidNormSq (cofactorVec A)) • cofactorVec A, ?_⟩
    change dotProduct ((r / euclidNormSq (cofactorVec A)) • cofactorVec A) (cofactorVec A) = r
    rw [smul_dotProduct, ← euclidNormSq_eq_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ (euclidNormSq_pos hne).ne']
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hφ_surj, finrank_top] at h1
    simp only [Module.finrank_fin_fun, Module.finrank_self] at h1
    omega
  have hrange_dim : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = n := by
    rw [LinearMap.finrank_range_of_inj hT_inj, Module.finrank_fin_fun]
  have heq : LinearMap.range Aᵀ.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (hrange_dim.trans hker_dim.symm)
  have hu_mem : u ∈ LinearMap.range Aᵀ.mulVecLin := by
    rw [heq]
    exact hu
  exact hu_mem

/-- `cofactorVec` depends smoothly on a smooth matrix-valued function. -/
theorem contDiff_cofactorVec {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ A z i j) :
    ContDiff ℝ (⊤ : ℕ∞) fun z ↦ cofactorVec (A z) := by
  refine contDiff_pi.2 fun j ↦ ?_
  unfold cofactorVec
  simp only [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  refine Fin.lastCases ?_ (fun k ↦ ?_) (σ i)
  · simp only [snocRow_last]
    exact contDiff_const
  · simpa using hA k i

/-! ### Section 3: Global Unit-Speed Integral Curves on Regular 1-Manifolds -/

/-- Unit-speed tangent vector field along regular level sets of `g`. -/
noncomputable def unitCofactorField {n : ℕ}
    (J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ)
    (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  if cofactorVec (J z) = 0 then 0
  else (euclidNorm (cofactorVec (J z)))⁻¹ • cofactorVec (J z)

lemma unitCofactorField_def {n : ℕ}
    (J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ)
    (z : Fin (n + 1) → ℝ) :
    unitCofactorField J z =
      if cofactorVec (J z) = 0 then 0
      else (euclidNorm (cofactorVec (J z)))⁻¹ • cofactorVec (J z) := rfl

lemma norm_unitCofactorField_le_one {n : ℕ}
    (J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ)
    (z : Fin (n + 1) → ℝ) :
    ‖unitCofactorField J z‖ ≤ 1 := by
  unfold unitCofactorField
  split_ifs with h
  · simp
  · exact norm_smul_inv_euclidNorm_le_one h

lemma mulVec_unitCofactorField {n : ℕ}
    (J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ)
    (z : Fin (n + 1) → ℝ) :
    J z *ᵥ unitCofactorField J z = 0 := by
  unfold unitCofactorField
  split_ifs with h
  · simp
  · rw [Matrix.mulVec_smul, mulVec_cofactorVec, smul_zero]

lemma euclidNormSq_unitCofactorField {n : ℕ}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ} {z : Fin (n + 1) → ℝ}
    (hz : cofactorVec (J z) ≠ 0) :
    euclidNormSq (unitCofactorField J z) = 1 := by
  simp only [unitCofactorField, hz, ↓reduceIte, ← euclidNorm_sq,
    euclidNorm_smul_inv hz, one_pow]

lemma contDiffAt_unitCofactorField {n : ℕ}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j)
    {z : Fin (n + 1) → ℝ} (hz : cofactorVec (J z) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (unitCofactorField J) z := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun w ↦ cofactorVec (J w) :=
    contDiff_cofactorVec hJ_smooth
  have hopen : IsOpen {w : Fin (n + 1) → ℝ | cofactorVec (J w) ≠ 0} :=
    isOpen_ne.preimage hc.continuous
  have hev : unitCofactorField J =ᶠ[𝓝 z]
      fun w ↦ (euclidNorm (cofactorVec (J w)))⁻¹ • cofactorVec (J w) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp [unitCofactorField, hw]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ euclidNorm (cofactorVec (J w))) z :=
    (contDiffAt_euclidNorm hz).comp (g := euclidNorm) (f := fun w ↦ cofactorVec (J w)) z
      hc.contDiffAt
  exact (hnorm.inv (euclidNorm_pos hz).ne').smul hc.contDiffAt

/-- Uniqueness of integral curves of `unitCofactorField J` on any open interval `Ioo a b`. -/
private lemma eqOn_integral_curve_Ioo {n : ℕ}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {α β : ℝ → Fin (n + 1) → ℝ}
    (hα : ∀ t ∈ Ioo a b,
      cofactorVec (J (α t)) ≠ 0 ∧ HasDerivAt α (unitCofactorField J (α t)) t)
    (hβ : ∀ t ∈ Ioo a b,
      cofactorVec (J (β t)) ≠ 0 ∧ HasDerivAt β (unitCofactorField J (β t)) t)
    (heq : α t₀ = β t₀) :
    EqOn α β (Ioo a b) := by
  let S : Set ℝ := {t ∈ Ioo a b | α t = β t}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₁ ⟨ht₁, hEq₁⟩
    have hW1 : ContDiffAt ℝ 1 (unitCofactorField J) (α t₁) :=
      (contDiffAt_unitCofactorField hJ_smooth (hα t₁ ht₁).1).of_le (by simp)
    obtain ⟨K, U, hUmem, hLip⟩ :=
      (hW1.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
    have hα_ev :
        ∀ᶠ t in 𝓝 t₁, HasDerivAt α (unitCofactorField J (α t)) t ∧ α t ∈ U := by
      have h1 : ∀ᶠ t in 𝓝 t₁, t ∈ Ioo a b := isOpen_Ioo.mem_nhds ht₁
      have h2 : ∀ᶠ t in 𝓝 t₁, α t ∈ U :=
        (hα t₁ ht₁).2.continuousAt.eventually hUmem
      filter_upwards [h1, h2] with t ht hUt using ⟨(hα t ht).2, hUt⟩
    have hβ_ev :
        ∀ᶠ t in 𝓝 t₁, HasDerivAt β (unitCofactorField J (β t)) t ∧ β t ∈ U := by
      have h1 : ∀ᶠ t in 𝓝 t₁, t ∈ Ioo a b := isOpen_Ioo.mem_nhds ht₁
      have h2 : ∀ᶠ t in 𝓝 t₁, β t ∈ U := by
        rw [hEq₁] at hUmem
        exact (hβ t₁ ht₁).2.continuousAt.eventually hUmem
      filter_upwards [h1, h2] with t ht hUt using ⟨(hβ t ht).2, hUt⟩
    have hloc : α =ᶠ[𝓝 t₁] β :=
      ODE_solution_unique_of_eventually (v := fun _ ↦ unitCofactorField J) (s := fun _ ↦ U)
        (K := K) (Eventually.of_forall fun _ ↦ hLip) hα_ev hβ_ev hEq₁
    filter_upwards [isOpen_Ioo.mem_nhds ht₁, hloc] with t ht hteq
    exact ⟨ht, hteq⟩
  have hcompl_open : IsOpen (Ioo a b \ S) := by
    rw [isOpen_iff_mem_nhds]
    intro t₁ ⟨ht₁, hne₁⟩
    have hne : α t₁ ≠ β t₁ := fun h ↦ hne₁ ⟨ht₁, h⟩
    have hcont_sub : ContinuousAt (fun t ↦ α t - β t) t₁ :=
      (hα t₁ ht₁).2.continuousAt.sub (hβ t₁ ht₁).2.continuousAt
    have hev_ne : ∀ᶠ t in 𝓝 t₁, α t ≠ β t := by
      filter_upwards [hcont_sub.eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 hne))]
        with t ht using sub_ne_zero.1 ht
    filter_upwards [isOpen_Ioo.mem_nhds ht₁, hev_ne] with t ht hne_t
    exact ⟨ht, fun h ↦ hne_t h.2⟩
  intro t ht
  by_contra hne
  have hcov : Ioo a b ⊆ S ∪ (Ioo a b \ S) := fun s hs ↦ by
    by_cases h : s ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hs, h⟩
  obtain ⟨w, _, hwS, hwC⟩ := isPreconnected_Ioo S (Ioo a b \ S) hS_open hcompl_open hcov
    ⟨t₀, ht₀, ht₀, heq⟩ ⟨t, ht, ht, fun h ↦ hne h.2⟩
  exact hwC.2 hwS

/-- Left-endpoint derivative from a continuous limit of derivatives on `Ioo a b`. -/
private lemma hasDerivWithinAt_Iic_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {a b : ℝ} (hab : a < b) {v : E}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg_lim : Tendsto g (𝓝[<] b) (𝓝 v)) :
    HasDerivWithinAt f v (Iic b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ s in 𝓝[<] b, dist (g s) v < ε / 2 :=
    Metric.tendsto_nhds.1 hg_lim (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, hlim⟩ := hev
  let δ := min δ₁ (b - a)
  have hδ : 0 < δ := lt_min hδ₁ (sub_pos.2 hab)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht htb_mem ↦ ?_⟩
  have htb : t < b := lt_of_le_of_ne htb_mem.1 htb_mem.2
  rw [Real.dist_eq, abs_lt] at ht
  have hta : a < t := by
    have : δ ≤ b - a := min_le_right _ _
    linarith
  have hcont_sub : ContinuousOn (fun x ↦ f x - x • v) (Icc t b) :=
    (hf_cont.mono (Icc_subset_Icc hta.le le_rfl)).sub
      (continuousOn_id.smul continuousOn_const)
  have hderiv_sub : ∀ x ∈ Ico t b,
      HasDerivWithinAt (fun x ↦ f x - x • v) (g x - v) (Ici x) x := fun x hx ↦ by
    simpa using ((hf_deriv x ⟨hta.trans_le hx.1, hx.2⟩).fun_sub
      ((hasDerivAt_id x).smul_const v)).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico t b, ‖g x - v‖ ≤ ε / 2 := by
    intro x hx
    have hdx : dist x b < δ₁ := by
      have : δ ≤ δ₁ := min_le_left _ _
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx.2)]
      linarith [hx.1]
    have hlt := hlim hdx hx.2
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hcont_sub hderiv_sub hbound
    b ⟨htb.le, le_rfl⟩
  have hpos : 0 < b - t := sub_pos.2 htb
  rw [dist_eq_norm, slope_def_module]
  have heq : (t - b)⁻¹ • (f t - f b) - v =
      (b - t)⁻¹ • ((f b - b • v) - (f t - t • v)) := by
    have hne : b - t ≠ 0 := hpos.ne'
    have hneg : t - b = -(b - t) := by ring
    rw [hneg, inv_neg, neg_smul, ← smul_neg, neg_sub]
    have hv_eq : v = (b - t)⁻¹ • ((b - t) • v) := by
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    conv_lhs => rhs; rw [hv_eq]
    rw [← smul_sub, sub_smul]
    congr 1
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  calc (b - t)⁻¹ * ‖(f b - b • v) - (f t - t • v)‖
      ≤ (b - t)⁻¹ * (ε / 2 * (b - t)) :=
        mul_le_mul_of_nonneg_left hmvt (inv_pos.2 hpos).le
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := half_lt_self hε

/-- Right-endpoint derivative from a continuous limit of derivatives on `Ioo a b`. -/
private lemma hasDerivWithinAt_Ici_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {a b : ℝ} (hab : a < b) {v : E}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg_lim : Tendsto g (𝓝[>] a) (𝓝 v)) :
    HasDerivWithinAt f v (Ici a) a := by
  have h1 : HasDerivWithinAt (fun x ↦ f (-x)) (-v) (Iic (-a)) (-a) := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (g := fun x ↦ -g (-x)) (a := -b) (b := -a)
      (neg_lt_neg hab) ?_ ?_ ?_
    · refine hf_cont.comp continuousOn_neg fun x hx ↦ ?_
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro t ht
      have ht' : -t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa [Function.comp_def] using (hf_deriv (-t) ht').scomp t (hasDerivAt_neg t)
    · have hneg_tend : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] (-a)) (𝓝[>] a) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa [neg_neg] using
            (continuous_neg.continuousAt (x := -a)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          change a < -x
          linarith [Set.mem_Iio.1 hx]
      exact (hg_lim.comp hneg_tend).neg
  have hcomp := h1.scomp a (hasDerivAt_neg a).hasDerivWithinAt
    (fun x hx ↦ Set.mem_Iic.2 (neg_le_neg (Set.mem_Ici.1 hx)))
  simpa [Function.comp_def] using hcomp

/-- Clean constant-map helper on `Ioo a b` when the derivative vanishes everywhere on `Ioo a b`. -/
private lemma eq_of_hasDerivAt_zero_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) :
    f t = f t₀ := by
  have h1 : ‖f t - f t₀‖ ≤ (0 : ℝ) * ‖t - t₀‖ :=
    (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- Global existence of a unit-speed integral curve on a regular 1-manifold `g ⁻¹' {ε}`. -/
private lemma exists_global_integral_curve {n : ℕ}
    {g : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hJ : ∀ z, HasFDerivAt g ((J z).mulVecLin.toContinuousLinearMap) z)
    (hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j)
    {ε : Fin n → ℝ}
    (hreg : ∀ z, g z = ε → cofactorVec (J z) ≠ 0)
    {z₀ : Fin (n + 1) → ℝ} (hz₀ : g z₀ = ε) :
    ∃ γ : ℝ → Fin (n + 1) → ℝ,
      γ 0 = z₀ ∧
      (∀ t, g (γ t) = ε) ∧
      (∀ t, HasDerivAt γ (unitCofactorField J (γ t)) t) := by
  classical
  let M : Set (Fin (n + 1) → ℝ) := {z | g z = ε}
  have hM_closed : IsClosed M := isClosed_singleton.preimage hg.continuous
  let Good (b : ℝ) : Prop :=
    0 < b ∧ ∃ α : ℝ → Fin (n + 1) → ℝ, α 0 = z₀ ∧
      ∀ t ∈ Ioo (-b) b, g (α t) = ε ∧ HasDerivAt α (unitCofactorField J (α t)) t
  let S : Set ℝ := {b : ℝ | Good b}
  have hS_ne : S.Nonempty := by
    have hW0 : ContDiffAt ℝ 1 (unitCofactorField J) z₀ :=
      (contDiffAt_unitCofactorField hJ_smooth (hreg z₀ hz₀)).of_le (by simp)
    obtain ⟨α, hα0, δ, hδ, hαd⟩ :=
      hW0.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    refine ⟨δ, hδ, α, hα0, fun t ht ↦ ?_⟩
    have ht' : t ∈ Ioo (0 - δ) (0 + δ) := by simpa using ht
    have h0' : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := by simp [hδ]
    have hga : g (α t) = ε := by
      have hconst := eq_of_hasDerivAt_zero_Ioo h0' ht' fun s hs ↦ by
        have hd := (hJ (α s)).comp_hasDerivAt s (hαd s hs)
        have h0 :
            ((J (α s)).mulVecLin.toContinuousLinearMap) (unitCofactorField J (α s)) = 0 :=
          mulVec_unitCofactorField J (α s)
        simpa [h0] using hd
      simpa [hα0, hz₀] using hconst
    exact ⟨hga, hαd t ht'⟩
  have huniq : ∀ {b₁ b₂ : ℝ} {α₁ α₂ : ℝ → Fin (n + 1) → ℝ},
      0 < b₁ → 0 < b₂ → α₁ 0 = z₀ → α₂ 0 = z₀ →
      (∀ t ∈ Ioo (-b₁) b₁,
        g (α₁ t) = ε ∧ HasDerivAt α₁ (unitCofactorField J (α₁ t)) t) →
      (∀ t ∈ Ioo (-b₂) b₂,
        g (α₂ t) = ε ∧ HasDerivAt α₂ (unitCofactorField J (α₂ t)) t) →
      ∀ t, |t| < min b₁ b₂ → α₁ t = α₂ t := by
    intro b₁ b₂ α₁ α₂ hb₁ hb₂ h01 h02 h1 h2 t ht
    have hm : 0 < min b₁ b₂ := lt_min hb₁ hb₂
    have ht_mem : t ∈ Ioo (-min b₁ b₂) (min b₁ b₂) := abs_lt.1 ht
    have h0_mem : (0 : ℝ) ∈ Ioo (-min b₁ b₂) (min b₁ b₂) := ⟨by linarith, hm⟩
    exact eqOn_integral_curve_Ioo hJ_smooth h0_mem
      (fun s hs ↦ by
        have hs1 : s ∈ Ioo (-b₁) b₁ :=
          ⟨by linarith [hs.1, min_le_left b₁ b₂],
            lt_of_lt_of_le hs.2 (min_le_left b₁ b₂)⟩
        exact ⟨hreg _ (h1 s hs1).1, (h1 s hs1).2⟩)
      (fun s hs ↦ by
        have hs2 : s ∈ Ioo (-b₂) b₂ :=
          ⟨by linarith [hs.1, min_le_right b₁ b₂],
            lt_of_lt_of_le hs.2 (min_le_right b₁ b₂)⟩
        exact ⟨hreg _ (h2 s hs2).1, (h2 s hs2).2⟩)
      (h01.trans h02.symm) ht_mem
  have hS_unbdd : ¬ BddAbove S := by
    intro hbdd
    let B : ℝ := sSup S
    have ⟨b₀, hb₀S⟩ := hS_ne
    have hB_pos : 0 < B := lt_of_lt_of_le hb₀S.1 (le_csSup hbdd hb₀S)
    -- Glue all solutions on `Ioo (-b) b` for `b ∈ S` into `α` on `Ioo (-B) B`.
    let pick (b : S) : ℝ → Fin (n + 1) → ℝ := Classical.choose b.property.2
    have hpick0 (b : S) : pick b 0 = z₀ := (Classical.choose_spec b.property.2).1
    have hpick (b : S) : ∀ t ∈ Ioo (-b.val) b.val,
        g (pick b t) = ε ∧ HasDerivAt (pick b) (unitCofactorField J (pick b t)) t :=
      (Classical.choose_spec b.property.2).2
    have hex_b (t : ℝ) (ht : t ∈ Ioo (-B) B) : ∃ b : S, |t| < b.val := by
      have habs : |t| < B := abs_lt.2 ht
      obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hS_ne habs
      exact ⟨⟨b, hbS⟩, htb⟩
    let α : ℝ → Fin (n + 1) → ℝ := fun t ↦
      if ht : t ∈ Ioo (-B) B then pick (Classical.choose (hex_b t ht)) t else z₀
    have hα_eq (b : S) (t : ℝ) (ht : |t| < b.val) : α t = pick b t := by
      have htB : t ∈ Ioo (-B) B := by
        have hbB : b.val ≤ B := le_csSup hbdd b.property
        exact abs_lt.1 (lt_of_lt_of_le ht hbB)
      have hαt : α t = pick (Classical.choose (hex_b t htB)) t := dite_eq_left htB
      rw [hαt]
      let b' := Classical.choose (hex_b t htB)
      have htb' : |t| < b'.val := Classical.choose_spec (hex_b t htB)
      exact huniq b'.property.1 b.property.1 (hpick0 b') (hpick0 b) (hpick b')
        (hpick b) t (lt_min htb' ht)
    have hα0 : α 0 = z₀ := by
      rw [hα_eq ⟨b₀, hb₀S⟩ 0 (by simpa using hb₀S.1)]
      exact hpick0 ⟨b₀, hb₀S⟩
    have hα_on : ∀ t ∈ Ioo (-B) B,
        g (α t) = ε ∧ HasDerivAt α (unitCofactorField J (α t)) t := by
      intro t ht
      obtain ⟨b, htb⟩ := hex_b t ht
      have hmem : t ∈ Ioo (-b.val) b.val := abs_lt.1 htb
      have hev : α =ᶠ[𝓝 t] pick b := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
        exact hα_eq b s (abs_lt.2 hs)
      have hge : g (α t) = ε := by rw [hα_eq b t htb]; exact (hpick b t hmem).1
      have hd : HasDerivAt α (unitCofactorField J (α t)) t := by
        rw [hα_eq b t htb]
        exact (hpick b t hmem).2.congr_of_eventuallyEq hev
      exact ⟨hge, hd⟩
    -- `α` is 1-Lipschitz on `Ioo (-B) B`, so it has limits `zP` at `B⁻` and `zM` at `(-B)⁺`.
    have hα_lip :
        ∀ s ∈ Ioo (-B) B, ∀ t ∈ Ioo (-B) B, ‖α t - α s‖ ≤ ‖t - s‖ := by
      intro s hs t ht
      simpa using (convex_Ioo (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hα_on x hx).2.hasDerivWithinAt)
        (fun x _ ↦ norm_unitCofactorField_le_one J (α x)) hs ht
    have hlim_pos : ∃ zP : Fin (n + 1) → ℝ, Tendsto α (𝓝[<] B) (𝓝 zP) := by
      refine CompleteSpace.complete
        (Metric.cauchy_iff.2 ⟨(nhdsLT_neBot B).map α, fun r hr ↦ ?_⟩)
      refine ⟨α '' Ioo (max (-B) (B - r)) B,
        Filter.image_mem_map (Ioo_mem_nhdsLT (max_lt (by linarith) (by linarith))), ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_eq_norm]
      have hx' : x ∈ Ioo (-B) B := ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩
      have hy' : y ∈ Ioo (-B) B := ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩
      calc ‖α x - α y‖ ≤ ‖x - y‖ := hα_lip y hy' x hx'
        _ = |x - y| := Real.norm_eq_abs _
        _ < r := abs_lt.2 ⟨by linarith [(le_max_right (-B) (B - r)).trans_lt hx.1, hy.2],
            by linarith [(le_max_right (-B) (B - r)).trans_lt hy.1, hx.2]⟩
    have hlim_neg : ∃ zM : Fin (n + 1) → ℝ, Tendsto α (𝓝[>] (-B)) (𝓝 zM) := by
      refine CompleteSpace.complete
        (Metric.cauchy_iff.2 ⟨(nhdsGT_neBot (-B)).map α, fun r hr ↦ ?_⟩)
      refine ⟨α '' Ioo (-B) (min B (-B + r)),
        Filter.image_mem_map (Ioo_mem_nhdsGT (lt_min (by linarith) (by linarith))), ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_eq_norm]
      have hx' : x ∈ Ioo (-B) B := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
      have hy' : y ∈ Ioo (-B) B := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
      calc ‖α x - α y‖ ≤ ‖x - y‖ := hα_lip y hy' x hx'
        _ = |x - y| := Real.norm_eq_abs _
        _ < r := abs_lt.2 ⟨by linarith [hy.2.trans_le (min_le_right B (-B + r)), hx.1],
            by linarith [hx.2.trans_le (min_le_right B (-B + r)), hy.1]⟩
    obtain ⟨zP, hzP⟩ := hlim_pos
    obtain ⟨zM, hzM⟩ := hlim_neg
    have hzPM : g zP = ε := by
      have hmem_ev : ∀ᶠ t in 𝓝[<] B, α t ∈ M := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : -B < B)] with t ht
        exact (hα_on t ht).1
      exact hM_closed.mem_of_tendsto hzP hmem_ev
    have hzMM : g zM = ε := by
      have hmem_ev : ∀ᶠ t in 𝓝[>] (-B), α t ∈ M := by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : -B < B)] with t ht
        exact (hα_on t ht).1
      exact hM_closed.mem_of_tendsto hzM hmem_ev
    -- Extend past `B` and `-B` using local ODE existence + endpoint uniqueness.
    have hWP : ContDiffAt ℝ 1 (unitCofactorField J) zP :=
      (contDiffAt_unitCofactorField hJ_smooth (hreg zP hzPM)).of_le (by simp)
    have hWM : ContDiffAt ℝ 1 (unitCofactorField J) zM :=
      (contDiffAt_unitCofactorField hJ_smooth (hreg zM hzMM)).of_le (by simp)
    obtain ⟨αP, hαP0, δP, hδP, hαPd⟩ :=
      hWP.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ B
    obtain ⟨αM, hαM0, δM, hδM, hαMd⟩ :=
      hWM.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (-B)
    obtain ⟨KP, UP, hUPmem, hLipP⟩ :=
      (hWP.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
    obtain ⟨KM, UM, hUMmem, hLipM⟩ :=
      (hWM.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
    -- Shrink `η > 0` so curves stay inside the Lipschitz neighborhoods near `B` and `-B`.
    have hα_UP : ∀ᶠ t in 𝓝[<] B, α t ∈ UP := hzP.eventually hUPmem
    have hαP_UP : ∀ᶠ t in 𝓝 B, αP t ∈ UP := by
      have hcont : ContinuousAt αP B :=
        (hαPd B ⟨by linarith, by linarith⟩).continuousAt
      rw [← hαP0] at hUPmem
      exact hcont.eventually hUPmem
    have hα_UM : ∀ᶠ t in 𝓝[>] (-B), α t ∈ UM := hzM.eventually hUMmem
    have hαM_UM : ∀ᶠ t in 𝓝 (-B), αM t ∈ UM := by
      have hcont : ContinuousAt αM (-B) :=
        (hαMd (-B) ⟨by linarith, by linarith⟩).continuousAt
      rw [← hαM0] at hUMmem
      exact hcont.eventually hUMmem
    obtain ⟨r₁, hr₁, h1⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hα_UP)
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff.1 hαP_UP
    obtain ⟨r₃, hr₃, h3⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hα_UM)
    obtain ⟨r₄, hr₄, h4⟩ := Metric.eventually_nhds_iff.1 hαM_UM
    let η : ℝ := min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) / 2
    have hη_def : η = min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) / 2 := rfl
    have hη : 0 < η := by
      have hmin : 0 < min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) :=
        lt_min (lt_min (lt_min hδP hδM) hB_pos)
          (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄))
      linarith
    have hη_le_δP : η < δP := by
      have : min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) ≤ δP :=
        (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      linarith
    have hη_le_δM : η < δM := by
      have : min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) ≤ δM :=
        (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    have hη_le_B : η < B := by
      have : min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) ≤ B :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hη_le_r1 : η < r₁ := by
      have : min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) ≤ r₁ :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      linarith
    have hη_le_r2 : η < r₂ := by
      have : min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) ≤ r₂ :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    have hη_le_r3 : η < r₃ := by
      have : min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) ≤ r₃ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hη_le_r4 : η < r₄ := by
      have : min (min (min δP δM) B) (min (min r₁ r₂) (min r₃ r₄)) ≤ r₄ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    -- Agree on `Ioo (B - η) B` by `ODE_solution_unique_of_mem_Icc_left`.
    let α_ext_pos : ℝ → Fin (n + 1) → ℝ := fun t ↦ if t = B then zP else α t
    have hα_ext_pos_cont : ContinuousOn α_ext_pos (Icc (B - η) B) := by
      intro t ht
      by_cases htB : t = B
      · subst htB
        have hlim : Tendsto α_ext_pos (𝓝[Icc (B - η) B] B) (𝓝 zP) := by
          refine Metric.tendsto_nhds.2 fun r hr ↦ ?_
          obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.1
            (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hzP r hr))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨ρ, hρ, fun s hs hIcc ↦ ?_⟩
          by_cases hsB : s = B
          · subst hsB; simp [α_ext_pos, hr]
          · simp only [α_ext_pos, hsB, ↓reduceIte]
            exact hρ_ball hs (lt_of_le_of_ne hIcc.2 hsB)
        simpa [ContinuousWithinAt, α_ext_pos] using hlim
      · have htIoo : t ∈ Ioo (-B) B := ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 htB⟩
        have hev : α_ext_pos =ᶠ[𝓝 t] α := by
          filter_upwards [isOpen_Iio.mem_nhds htIoo.2] with s hs
          simp [α_ext_pos, ne_of_lt hs]
        exact ((hα_on t htIoo).2.continuousAt.congr hev.symm).continuousWithinAt
    have hα_ext_pos_deriv : ∀ t ∈ Ioc (B - η) B,
        HasDerivWithinAt α_ext_pos (unitCofactorField J (α_ext_pos t)) (Iic t) t := by
      intro t ht
      by_cases htB : t = B
      · subst htB
        have hWlim : Tendsto (fun s ↦ unitCofactorField J (α_ext_pos s)) (𝓝[<] B)
            (𝓝 (unitCofactorField J zP)) := by
          have h1' : Tendsto (fun s ↦ unitCofactorField J (α s)) (𝓝[<] B)
              (𝓝 (unitCofactorField J zP)) :=
            hWP.continuousAt.tendsto.comp hzP
          refine h1'.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [α_ext_pos, ne_of_lt (Set.mem_Iio.1 hs)]
        simpa [α_ext_pos] using hasDerivWithinAt_Iic_of_tendsto_deriv (a := B - η) (b := B)
          (by linarith) hα_ext_pos_cont (fun s hs ↦ by
            have hsIoo : s ∈ Ioo (-B) B := ⟨by linarith [hs.1], hs.2⟩
            have hev : α_ext_pos =ᶠ[𝓝 s] α := by
              filter_upwards [isOpen_Iio.mem_nhds hs.2] with u hu
              simp [α_ext_pos, ne_of_lt hu]
            simpa [α_ext_pos, ne_of_lt hs.2] using
              (hα_on s hsIoo).2.congr_of_eventuallyEq hev)
          hWlim
      · have htIoo : t ∈ Ioo (-B) B := ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 htB⟩
        have hev : α_ext_pos =ᶠ[𝓝 t] α := by
          filter_upwards [isOpen_Iio.mem_nhds htIoo.2] with s hs
          simp [α_ext_pos, ne_of_lt hs]
        simpa [α_ext_pos, htB] using
          ((hα_on t htIoo).2.congr_of_eventuallyEq hev).hasDerivWithinAt
    have hagree_pos : EqOn α_ext_pos αP (Icc (B - η) B) := by
      refine ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ unitCofactorField J)
        (s := fun _ ↦ UP) (K := KP) (fun _ _ ↦ hLipP) hα_ext_pos_cont hα_ext_pos_deriv
        (fun t ht ↦ ?_)
        (fun t ht ↦ (hαPd t ⟨by linarith [ht.1],
          by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hαPd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
        (fun t ht ↦ h2 (by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
          linarith [ht.1]))
        (by simp [α_ext_pos, hαP0])
      by_cases htB : t = B
      · subst htB
        simpa [α_ext_pos] using mem_of_mem_nhds hUPmem
      · simp only [α_ext_pos, htB, ↓reduceIte]
        have hlt : t < B := lt_of_le_of_ne ht.2 htB
        refine h1 ?_ hlt
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hlt)]
        linarith [ht.1]
    -- Similarly agree on `Icc (-B) (-B + η)` by `ODE_solution_unique_of_mem_Icc_right`.
    let α_ext_neg : ℝ → Fin (n + 1) → ℝ := fun t ↦ if t = -B then zM else α t
    have hα_ext_neg_cont : ContinuousOn α_ext_neg (Icc (-B) (-B + η)) := by
      intro t ht
      by_cases htB : t = -B
      · subst htB
        have hlim : Tendsto α_ext_neg (𝓝[Icc (-B) (-B + η)] (-B)) (𝓝 zM) := by
          refine Metric.tendsto_nhds.2 fun r hr ↦ ?_
          obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.1
            (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hzM r hr))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨ρ, hρ, fun s hs hIcc ↦ ?_⟩
          by_cases hsB : s = -B
          · subst hsB; simp [α_ext_neg, hr]
          · simp only [α_ext_neg, hsB, ↓reduceIte]
            exact hρ_ball hs (lt_of_le_of_ne hIcc.1 (Ne.symm hsB))
        simpa [ContinuousWithinAt, α_ext_neg] using hlim
      · have htIoo : t ∈ Ioo (-B) B :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm htB), by linarith [ht.2]⟩
        have hev : α_ext_neg =ᶠ[𝓝 t] α := by
          filter_upwards [isOpen_Ioi.mem_nhds htIoo.1] with s hs
          simp [α_ext_neg, ne_of_gt hs]
        exact ((hα_on t htIoo).2.continuousAt.congr hev.symm).continuousWithinAt
    have hα_ext_neg_deriv : ∀ t ∈ Ico (-B) (-B + η),
        HasDerivWithinAt α_ext_neg (unitCofactorField J (α_ext_neg t)) (Ici t) t := by
      intro t ht
      by_cases htB : t = -B
      · subst htB
        have hWlim : Tendsto (fun s ↦ unitCofactorField J (α_ext_neg s)) (𝓝[>] (-B))
            (𝓝 (unitCofactorField J zM)) := by
          have h1' : Tendsto (fun s ↦ unitCofactorField J (α s)) (𝓝[>] (-B))
              (𝓝 (unitCofactorField J zM)) :=
            hWM.continuousAt.tendsto.comp hzM
          refine h1'.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [α_ext_neg, ne_of_gt (Set.mem_Ioi.1 hs)]
        simpa [α_ext_neg] using hasDerivWithinAt_Ici_of_tendsto_deriv (a := -B) (b := -B + η)
          (by linarith) hα_ext_neg_cont (fun s hs ↦ by
            have hsIoo : s ∈ Ioo (-B) B := ⟨hs.1, by linarith [hs.2]⟩
            have hev : α_ext_neg =ᶠ[𝓝 s] α := by
              filter_upwards [isOpen_Ioi.mem_nhds hs.1] with u hu
              simp [α_ext_neg, ne_of_gt hu]
            simpa [α_ext_neg, ne_of_gt hs.1] using
              (hα_on s hsIoo).2.congr_of_eventuallyEq hev)
          hWlim
      · have htIoo : t ∈ Ioo (-B) B :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm htB), by linarith [ht.2]⟩
        have hev : α_ext_neg =ᶠ[𝓝 t] α := by
          filter_upwards [isOpen_Ioi.mem_nhds htIoo.1] with s hs
          simp [α_ext_neg, ne_of_gt hs]
        simpa [α_ext_neg, htB] using
          ((hα_on t htIoo).2.congr_of_eventuallyEq hev).hasDerivWithinAt
    have hagree_neg : EqOn α_ext_neg αM (Icc (-B) (-B + η)) := by
      refine ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ unitCofactorField J)
        (s := fun _ ↦ UM) (K := KM) (fun _ _ ↦ hLipM) hα_ext_neg_cont hα_ext_neg_deriv
        (fun t ht ↦ ?_)
        (fun t ht ↦ (hαMd t ⟨by linarith [ht.1],
          by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hαMd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
        (fun t ht ↦ h4 (by
          rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2]))
        (by simp [α_ext_neg, hαM0])
      by_cases htB : t = -B
      · subst htB
        simpa [α_ext_neg] using mem_of_mem_nhds hUMmem
      · simp only [α_ext_neg, htB, ↓reduceIte]
        have hgt : -B < t := lt_of_le_of_ne ht.1 (Ne.symm htB)
        refine h3 ?_ hgt
        rw [Real.dist_eq, sub_neg_eq_add, abs_of_pos (by linarith)]
        linarith [ht.2]
    -- Glue `αM`, `α`, `αP` into a solution on `Ioo (-(B + η)) (B + η)`.
    let β : ℝ → Fin (n + 1) → ℝ := fun t ↦
      if t ≤ -B then αM t else if t < B then α t else αP t
    have hβ_deriv : ∀ t ∈ Ioo (-(B + η)) (B + η),
        HasDerivAt β (unitCofactorField J (β t)) t := by
      intro t ht
      by_cases h1 : t < -B + η / 2
      · have hev : β =ᶠ[𝓝 t] αM := by
          filter_upwards [isOpen_Ioo.mem_nhds
            (show t ∈ Ioo (-(B + η)) (-B + η / 2) from ⟨ht.1, h1⟩)] with s hs
          by_cases hsB : s ≤ -B
          · simp [β, hsB]
          · have hltB : s < B := by linarith [hs.2]
            simp only [β, hsB, ↓reduceIte, hltB]
            have hmem : s ∈ Icc (-B) (-B + η) := ⟨by linarith, by linarith [hs.2]⟩
            have := hagree_neg hmem
            simpa [α_ext_neg, ne_of_gt (lt_of_not_ge hsB)] using this
        have ht_mem : t ∈ Ioo (-B - δM) (-B + δM) := ⟨by linarith [ht.1], by linarith⟩
        have hβt : β t = αM t := hev.self_of_nhds
        rw [hβt]
        exact (hαMd t ht_mem).congr_of_eventuallyEq hev
      · by_cases h2 : B - η / 2 < t
        · have hev : β =ᶠ[𝓝 t] αP := by
            filter_upwards [isOpen_Ioo.mem_nhds
              (show t ∈ Ioo (B - η / 2) (B + η) from ⟨h2, ht.2⟩)] with s hs
            have hnotle : ¬ s ≤ -B := by linarith [hs.1]
            by_cases hsB : s < B
            · simp only [β, hnotle, ↓reduceIte, hsB]
              have hmem : s ∈ Icc (B - η) B := ⟨by linarith [hs.1], hsB.le⟩
              have := hagree_pos hmem
              simpa [α_ext_pos, ne_of_lt hsB] using this
            · simp [β, hnotle, hsB]
          have ht_mem : t ∈ Ioo (B - δP) (B + δP) := ⟨by linarith, by linarith [ht.2]⟩
          have hβt : β t = αP t := hev.self_of_nhds
          rw [hβt]
          exact (hαPd t ht_mem).congr_of_eventuallyEq hev
        · have htIoo : t ∈ Ioo (-B) B := ⟨by linarith, by linarith⟩
          have hev : β =ᶠ[𝓝 t] α := by
            filter_upwards [isOpen_Ioo.mem_nhds htIoo] with s hs
            simp [β, not_le.2 hs.1, hs.2]
          have hβt : β t = α t := hev.self_of_nhds
          rw [hβt]
          exact (hα_on t htIoo).2.congr_of_eventuallyEq hev
    have hβ0 : β 0 = z₀ := by
      simp [β, not_le.2 (neg_lt_zero.2 hB_pos), hB_pos, hα0]
    have hβ_good : B + η ∈ S := by
      refine ⟨by linarith, β, hβ0, fun t ht ↦ ?_⟩
      have h0mem : (0 : ℝ) ∈ Ioo (-(B + η)) (B + η) := ⟨by linarith, by linarith⟩
      have hga : g (β t) = ε := by
        have hconst := eq_of_hasDerivAt_zero_Ioo h0mem ht fun s hs ↦ by
          have hd := (hJ (β s)).comp_hasDerivAt s (hβ_deriv s hs)
          have h0 :
              ((J (β s)).mulVecLin.toContinuousLinearMap) (unitCofactorField J (β s)) = 0 :=
            mulVec_unitCofactorField J (β s)
          simpa [h0] using hd
        simpa [hβ0, hz₀] using hconst
      exact ⟨hga, hβ_deriv t ht⟩
    have hle : B + η ≤ B := le_csSup hbdd hβ_good
    linarith
  -- Since `S` is unbounded above, glue all solutions on `Ioo (-b) b` into a global solution.
  let pick (b : S) : ℝ → Fin (n + 1) → ℝ := Classical.choose b.property.2
  have hpick0 (b : S) : pick b 0 = z₀ := (Classical.choose_spec b.property.2).1
  have hpick (b : S) : ∀ t ∈ Ioo (-b.val) b.val,
      g (pick b t) = ε ∧ HasDerivAt (pick b) (unitCofactorField J (pick b t)) t :=
    (Classical.choose_spec b.property.2).2
  have hex_all (t : ℝ) : ∃ b : S, |t| < b.val := by
    obtain ⟨b, hbS, htb⟩ := not_bddAbove_iff.1 hS_unbdd |t|
    exact ⟨⟨b, hbS⟩, htb⟩
  let γ : ℝ → Fin (n + 1) → ℝ := fun t ↦ pick (Classical.choose (hex_all t)) t
  have hγ_eq (b : S) (t : ℝ) (ht : |t| < b.val) : γ t = pick b t := by
    let b' := Classical.choose (hex_all t)
    have htb' : |t| < b'.val := Classical.choose_spec (hex_all t)
    exact huniq b'.property.1 b.property.1 (hpick0 b') (hpick0 b) (hpick b')
      (hpick b) t (lt_min htb' ht)
  obtain ⟨b₀, hb₀S⟩ := hS_ne
  refine ⟨γ, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hγ_eq ⟨b₀, hb₀S⟩ 0 (by simpa using hb₀S.1)]
    exact hpick0 ⟨b₀, hb₀S⟩
  · obtain ⟨b, htb⟩ := hex_all t
    rw [hγ_eq b t htb]
    exact (hpick b t (abs_lt.1 htb)).1
  · obtain ⟨b, htb⟩ := hex_all t
    have hmem : t ∈ Ioo (-b.val) b.val := abs_lt.1 htb
    have hev : γ =ᶠ[𝓝 t] pick b := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
      exact hγ_eq b s (abs_lt.2 hs)
    rw [hγ_eq b t htb]
    exact (hpick b t hmem).2.congr_of_eventuallyEq hev

/-- Every point `z₀` on a closed regular 1-manifold `M = g ⁻¹' {ε}` admits a global unit-speed
integral curve `γ : ℝ → M` whose image equals `connectedComponentIn M z₀`. -/
theorem exists_global_unit_curve {n : ℕ}
    {g : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    {J : (Fin (n + 1) → ℝ) → Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hJ : ∀ z, HasFDerivAt g ((J z).mulVecLin.toContinuousLinearMap) z)
    (hJ_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ J z i j)
    {ε : Fin n → ℝ}
    (hreg : ∀ z, g z = ε → cofactorVec (J z) ≠ 0)
    {z₀ : Fin (n + 1) → ℝ} (hz₀ : g z₀ = ε) :
    ∃ γ : ℝ → Fin (n + 1) → ℝ,
      γ 0 = z₀ ∧
      (∀ t, g (γ t) = ε) ∧
      (∀ t, HasDerivAt γ (unitCofactorField J (γ t)) t) ∧
      ContDiff ℝ 1 γ ∧
      Set.range γ = connectedComponentIn {z | g z = ε} z₀ := by
  let M : Set (Fin (n + 1) → ℝ) := {z | g z = ε}
  -- First show that for any global integral curve `α` on `M`, `Set.range α` is open in `M`.
  have hrange_open : ∀ (α : ℝ → Fin (n + 1) → ℝ),
      (∀ t, g (α t) = ε) →
      (∀ t, HasDerivAt α (unitCofactorField J (α t)) t) →
      ∃ U : Set (Fin (n + 1) → ℝ), IsOpen U ∧ Set.range α = U ∩ M := by
    intro α hαM hαd
    -- For each `t₁`, build an open neighborhood `V ∋ α t₁` with `V ∩ M ⊆ Set.range α`.
    have hloc : ∀ t₁ : ℝ, ∃ V : Set (Fin (n + 1) → ℝ),
        IsOpen V ∧ α t₁ ∈ V ∧ V ∩ M ⊆ Set.range α := by
      intro t₁
      let z₁ := α t₁
      have hz₁M : g z₁ = ε := hαM t₁
      have hne₁ : cofactorVec (J z₁) ≠ 0 := hreg z₁ hz₁M
      let w₁ : Fin (n + 1) → ℝ := unitCofactorField J z₁
      let Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
        fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (g z - ε) (dotProduct (z - z₁) w₁)
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := snocRow (J z₁) w₁
      have hAdet : A.det ≠ 0 := by
        rw [← dotProduct_cofactorVec (J z₁) w₁]
        simp only [w₁, unitCofactorField, hne₁, ↓reduceIte, smul_dotProduct,
          ← euclidNormSq_eq_dotProduct, smul_eq_mul]
        exact mul_ne_zero (inv_ne_zero (euclidNorm_pos hne₁).ne') (euclidNormSq_pos hne₁).ne'
      have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
        refine contDiff_pi.2 fun i ↦ Fin.lastCases ?_ (fun k ↦ ?_) i
        · have heq : (fun z ↦ Φ z (Fin.last n)) =
              fun z ↦ ∑ j : Fin (n + 1), (z j - z₁ j) * w₁ j := by
            ext z
            simp [Φ, dotProduct]
          rw [heq]
          exact ContDiff.sum fun j _ ↦
            ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) j).sub contDiff_const).mul
              contDiff_const
        · have heq : (fun z ↦ Φ z k.castSucc) = fun z ↦ g z k - ε k := by
            ext z
            simp [Φ]
          rw [heq]
          exact ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).comp hg).sub contDiff_const
      have hΦ_deriv : HasFDerivAt Φ (A.mulVecLin.toContinuousLinearMap) z₁ := by
        have hpi : A.mulVecLin.toContinuousLinearMap =
            ContinuousLinearMap.pi fun i ↦ Fin.lastCases
              (∑ j : Fin (n + 1), w₁ j •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j)
              (fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
                ((J z₁).mulVecLin.toContinuousLinearMap)) i := by
          ext v i
          refine Fin.lastCases ?_ (fun k ↦ ?_) i
          · simp [A, Matrix.mulVec, dotProduct, mul_comm]
          · simp [A, Matrix.mulVec, dotProduct]
        rw [hpi, hasFDerivAt_pi]
        intro i
        refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · have heq : (fun z ↦ Φ z (Fin.last n)) =
              fun z ↦ ∑ j : Fin (n + 1), (z j - z₁ j) * w₁ j := by
            ext z; simp [Φ, dotProduct]
          rw [heq]
          have hsum : HasFDerivAt
              (fun z : Fin (n + 1) → ℝ ↦ ∑ j : Fin (n + 1), (z j - z₁ j) * w₁ j)
              (∑ j : Fin (n + 1), w₁ j •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j)
              z₁ := by
            refine HasFDerivAt.fun_sum fun j _ ↦ ?_
            let pj : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j
            have h1 := ((pj.hasFDerivAt (x := z₁)).sub_const (z₁ j)).mul_const (w₁ j)
            simpa [pj] using h1
          simpa using hsum
        · have heq : (fun z ↦ Φ z k.castSucc) = fun z ↦ g z k - ε k := by
            ext z; simp [Φ]
          rw [heq]
          have h1 := ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt.comp z₁ (hJ z₁)).sub_const (ε k)
          simpa using h1
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hAdet
      let linEquiv : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
        LinearEquiv.ofLinearMap A.mulVecLin A⁻¹.mulVecLin
          (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit])
          (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit])
      let e : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
        linEquiv.toContinuousLinearEquiv
      have hΦ_strict : HasStrictFDerivAt Φ
          (e : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) z₁ := by
        have heq : (e : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) =
            A.mulVecLin.toContinuousLinearMap := by ext v i; rfl
        rw [heq]
        exact hΦ_smooth.contDiffAt.hasStrictFDerivAt hΦ_deriv (by simp)
      let φ := hΦ_strict.toOpenPartialHomeomorph Φ
      -- Near `t₁`, `τ t := dotProduct (α t - z₁) w₁` has derivative `1` at `t₁`.
      let τ : ℝ → ℝ := fun t ↦ dotProduct (α t - z₁) w₁
      have hτ_deriv : HasDerivAt τ 1 t₁ := by
        have h1 := hasDerivAt_dotProduct ((hαd t₁).sub_const z₁) (hasDerivAt_const t₁ w₁)
        have hww : dotProduct w₁ w₁ = 1 := by
          rw [← euclidNormSq_eq_dotProduct]
          exact euclidNormSq_unitCofactorField hne₁
        simpa [τ, w₁, z₁, hww] using h1
      have hτ0 : τ t₁ = 0 := by simp [τ, z₁]
      -- Find `δ > 0` so `α '' Icc (t₁ - δ) (t₁ + δ) ⊆ φ.source` and `τ` changes sign.
      have hα_src : ∀ᶠ t in 𝓝 t₁, α t ∈ φ.source :=
        (hαd t₁).continuousAt.eventually
          (φ.open_source.mem_nhds hΦ_strict.mem_toOpenPartialHomeomorph_source)
      obtain ⟨δ₁, hδ₁, hδ₁_src⟩ := Metric.eventually_nhds_iff.1 hα_src
      have hslope : Tendsto (slope τ t₁) (𝓝[≠] t₁) (𝓝 1) :=
        hasDerivAt_iff_tendsto_slope.1 hτ_deriv
      obtain ⟨δ₂, hδ₂, hδ₂_pos⟩ := Metric.eventually_nhds_iff.1
        (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hslope (1 / 2) (by norm_num)))
      let δ := min δ₁ δ₂ / 2
      have hδ_def : δ = min δ₁ δ₂ / 2 := rfl
      have hδ : 0 < δ := by
        have := lt_min hδ₁ hδ₂
        linarith
      have hδ_lt1 : δ < δ₁ := by
        have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
        linarith
      have hδ_lt2 : δ < δ₂ := by
        have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
        linarith
      have hτ_hi : 0 < τ (t₁ + δ) := by
        have hdist : dist (t₁ + δ) t₁ < δ₂ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
          exact hδ_lt2
        have hne : t₁ + δ ≠ t₁ := by linarith
        have h1 := hδ₂_pos hdist hne
        rw [slope_def_field, Real.dist_eq, abs_lt] at h1
        have hdiv : 1 / 2 < τ (t₁ + δ) / δ := by
          have : t₁ + δ - t₁ = δ := by ring
          rw [this, hτ0, sub_zero] at h1
          linarith
        rw [lt_div_iff₀ hδ] at hdiv
        linarith
      have hτ_lo : τ (t₁ - δ) < 0 := by
        have hdist : dist (t₁ - δ) t₁ < δ₂ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
          exact hδ_lt2
        have hne : t₁ - δ ≠ t₁ := by linarith
        have h1 := hδ₂_pos hdist hne
        rw [slope_def_field, Real.dist_eq, abs_lt] at h1
        have hdiv : 1 / 2 < τ (t₁ - δ) / (-δ) := by
          have : t₁ - δ - t₁ = -δ := by ring
          rw [this, hτ0, sub_zero] at h1
          linarith
        have hneg : τ (t₁ - δ) / (-δ) = (-τ (t₁ - δ)) / δ := by ring
        rw [hneg, lt_div_iff₀ hδ] at hdiv
        linarith
      let η : ℝ := min (τ (t₁ + δ)) (-τ (t₁ - δ))
      have hη : 0 < η := lt_min hτ_hi (neg_pos.2 hτ_lo)
      let V : Set (Fin (n + 1) → ℝ) :=
        φ.source ∩ {z | |dotProduct (z - z₁) w₁| < η}
      have hV_open : IsOpen V := by
        refine φ.open_source.inter ?_
        have hcont : Continuous fun z : Fin (n + 1) → ℝ ↦ |dotProduct (z - z₁) w₁| := by
          refine Continuous.abs ?_
          have heq : (fun z : Fin (n + 1) → ℝ ↦ dotProduct (z - z₁) w₁) =
              fun z ↦ ∑ j : Fin (n + 1), (z j - z₁ j) * w₁ j := by
            ext z; simp [dotProduct]
          rw [heq]
          exact (ContDiff.sum (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun j _ ↦
            ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) j).sub contDiff_const).mul
              contDiff_const).continuous
        exact isOpen_Iio.preimage hcont
      refine ⟨V, hV_open,
        ⟨hΦ_strict.mem_toOpenPartialHomeomorph_source, by simp [z₁, hη]⟩, ?_⟩
      rintro z ⟨⟨hz_src, hz_η⟩, hzM⟩
      have hz_η' : |dotProduct (z - z₁) w₁| < η := hz_η
      have hzM' : g z = ε := hzM
      have hs_mem : dotProduct (z - z₁) w₁ ∈ Icc (τ (t₁ - δ)) (τ (t₁ + δ)) := by
        rw [abs_lt] at hz_η'
        exact ⟨by linarith [min_le_right (τ (t₁ + δ)) (-τ (t₁ - δ))],
          by linarith [min_le_left (τ (t₁ + δ)) (-τ (t₁ - δ))]⟩
      have hτ_cont : ContinuousOn τ (Icc (t₁ - δ) (t₁ + δ)) := by
        refine Continuous.continuousOn ?_
        have hα_cont : Continuous α :=
          continuous_iff_continuousAt.2 fun s ↦ (hαd s).continuousAt
        have hdot_cont : Continuous fun z : Fin (n + 1) → ℝ ↦ dotProduct (z - z₁) w₁ := by
          have heq : (fun z : Fin (n + 1) → ℝ ↦ dotProduct (z - z₁) w₁) =
              fun z ↦ ∑ j : Fin (n + 1), (z j - z₁ j) * w₁ j := by
            ext z; simp [dotProduct]
          rw [heq]
          exact (ContDiff.sum (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun j _ ↦
            ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) j).sub contDiff_const).mul
              contDiff_const).continuous
        exact hdot_cont.comp hα_cont
      obtain ⟨t, htIcc, hτt⟩ :=
        intermediate_value_Icc (by linarith : t₁ - δ ≤ t₁ + δ) hτ_cont hs_mem
      have hαt_src : α t ∈ φ.source := by
        refine hδ₁_src ?_
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩
      have hΦ_eq : φ (α t) = φ z := by
        change Φ (α t) = Φ z
        simp only [Φ, hαM t, hzM', sub_self]
        congr 1
      exact ⟨t, φ.injOn hαt_src hz_src hΦ_eq⟩
    choose V hVopen hVmem hVsub using hloc
    refine ⟨⋃ t : ℝ, V t, isOpen_iUnion hVopen, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨t, rfl⟩
      exact ⟨Set.mem_iUnion.2 ⟨t, hVmem t⟩, hαM t⟩
    · rintro z ⟨hzU, hzM⟩
      obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hzU
      exact hVsub t ⟨hzt, hzM⟩
  -- Construct `γ` starting at `z₀`.
  obtain ⟨γ, hγ0, hγM, hγd⟩ := exists_global_integral_curve hg hJ hJ_smooth hreg hz₀
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγd t).continuousAt
  have hγ_c1 : ContDiff ℝ 1 γ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hγd t).differentiableAt, ?_⟩
    have hderiv_eq : deriv γ = fun t ↦ unitCofactorField J (γ t) :=
      funext fun t ↦ (hγd t).deriv
    rw [hderiv_eq]
    exact continuous_iff_continuousAt.2 fun t ↦
      (contDiffAt_unitCofactorField hJ_smooth (hreg (γ t) (hγM t))).continuousAt.comp
        hγ_cont.continuousAt
  refine ⟨γ, hγ0, hγM, hγd, hγ_c1, Set.Subset.antisymm ?_ ?_⟩
  · -- `Set.range γ ⊆ connectedComponentIn M z₀`.
    have hconn : IsConnected (Set.range γ) := by
      rw [← Set.image_univ]
      exact isConnected_univ.image γ hγ_cont.continuousOn
    have hsubM : Set.range γ ⊆ M := by
      rintro _ ⟨t, rfl⟩
      exact hγM t
    exact hconn.isPreconnected.subset_connectedComponentIn ⟨0, hγ0⟩ hsubM
  · -- `Set.range γ` is clopen in `M`, so `connectedComponentIn M z₀ ⊆ Set.range γ`.
    obtain ⟨U, hUopen, hUeq⟩ := hrange_open γ hγM hγd
    -- Any `w ∈ M \ Set.range γ` has its own curve `α` disjoint from `Set.range γ`.
    have hcompl_open :
        ∃ W : Set (Fin (n + 1) → ℝ), IsOpen W ∧ M \ Set.range γ = W ∩ M := by
      have hloc_c : ∀ w : {w : Fin (n + 1) → ℝ // w ∈ M \ Set.range γ},
          ∃ Ww : Set (Fin (n + 1) → ℝ),
            IsOpen Ww ∧ w.val ∈ Ww ∧ Ww ∩ M ⊆ M \ Set.range γ := by
        rintro ⟨w, hwM, hwnot⟩
        obtain ⟨α, hα0, hαM, hαd⟩ := exists_global_integral_curve hg hJ hJ_smooth hreg hwM
        obtain ⟨Ww, hWwopen, hWweq⟩ := hrange_open α hαM hαd
        refine ⟨Ww, hWwopen, ?_, ?_⟩
        · have : w ∈ Ww ∩ M := hWweq ▸ ⟨0, hα0⟩
          exact this.1
        · rw [← hWweq]
          rintro _ ⟨t, rfl⟩
          refine ⟨hαM t, ?_⟩
          rintro ⟨s, hs⟩
          -- If `γ s = α t`, uniqueness shifts `γ` to `α` so `w = α 0 = γ (s - t)`.
          let γ_shift : ℝ → Fin (n + 1) → ℝ := fun u ↦ γ (u + (s - t))
          have hshift_eq : γ_shift t = α t := by simpa [γ_shift] using hs
          have hbound : ∀ u : ℝ, γ_shift u = α u := by
            intro u
            let R : ℝ := max |u| |t| + 1
            have hu_mem : u ∈ Ioo (-R) R :=
              abs_lt.1 (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
            have ht_mem : t ∈ Ioo (-R) R :=
              abs_lt.1 (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
            exact eqOn_integral_curve_Ioo (α := γ_shift) (β := α) hJ_smooth ht_mem
              (fun v _ ↦ ⟨hreg _ (hγM _), by
                have hshift_d : HasDerivAt (fun x : ℝ ↦ x + (s - t)) 1 v :=
                  (hasDerivAt_id v).add_const (s - t)
                simpa [γ_shift, Function.comp_def] using
                  (hγd (v + (s - t))).scomp v hshift_d⟩)
              (fun v _ ↦ ⟨hreg _ (hαM v), hαd v⟩) hshift_eq hu_mem
          exact hwnot ⟨s - t, by simpa [γ_shift, hα0] using hbound 0⟩
      choose Ww hWwopen hWwmem hWwsub using hloc_c
      refine ⟨⋃ w, Ww w, isOpen_iUnion hWwopen, Set.Subset.antisymm ?_ ?_⟩
      · intro w hw
        exact ⟨Set.mem_iUnion.2 ⟨⟨w, hw⟩, hWwmem ⟨w, hw⟩⟩, hw.1⟩
      · rintro w ⟨hwU, hwM⟩
        obtain ⟨x, hwx⟩ := Set.mem_iUnion.1 hwU
        exact hWwsub x ⟨hwx, hwM⟩
    obtain ⟨W, hWopen, hWeq⟩ := hcompl_open
    intro z hz
    by_contra hzn
    have hconn := isPreconnected_connectedComponentIn (F := M) (x := z₀)
    have hsubM : connectedComponentIn M z₀ ⊆ M := connectedComponentIn_subset M z₀
    have hcov : connectedComponentIn M z₀ ⊆ U ∪ W := by
      intro x hx
      have hxM : x ∈ M := hsubM hx
      by_cases hxr : x ∈ Set.range γ
      · left
        have : x ∈ U ∩ M := hUeq ▸ hxr
        exact this.1
      · right
        have : x ∈ W ∩ M := hWeq ▸ ⟨hxM, hxr⟩
        exact this.1
    have hneU : (connectedComponentIn M z₀ ∩ U).Nonempty := by
      refine ⟨z₀, mem_connectedComponentIn hz₀, ?_⟩
      have : z₀ ∈ U ∩ M := hUeq ▸ ⟨0, hγ0⟩
      exact this.1
    have hneW : (connectedComponentIn M z₀ ∩ W).Nonempty := by
      refine ⟨z, hz, ?_⟩
      have : z ∈ W ∩ M := hWeq ▸ ⟨hsubM hz, hzn⟩
      exact this.1
    obtain ⟨w, hwC, hwU, hwW⟩ := hconn U W hUopen hWopen hcov hneU hneW
    have hwM : w ∈ M := hsubM hwC
    have hw_in : w ∈ Set.range γ := hUeq.symm ▸ ⟨hwU, hwM⟩
    have hw_out : w ∈ M \ Set.range γ := hWeq.symm ▸ ⟨hwW, hwM⟩
    exact hw_out.2 hw_in

end Real

