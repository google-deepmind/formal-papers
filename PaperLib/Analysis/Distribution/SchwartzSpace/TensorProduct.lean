/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Completed Projective Tensor Products of Schwartz Spaces and Coordinate Splitting

Product and tensor multiplication of complex Schwartz functions, the canonical completed projective
tensor product isomorphism
`𝓢(EuclideanSpace ℝ (Fin m), ℂ) ⊗̂_π 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ]`
`𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ)`
via multidimensional Hermite expansions, coordinate-splitting equivalences for hyperplane
decompositions and dimension induction, and the coordinate-slice tensor product of tempered
distributions.

## Main declarations

- `SchwartzMap.prodMul`, `SchwartzMap.prodMul_apply`, `SchwartzMap.seminorm_prodMul_le`
- `SchwartzMap.addCoordCLE`, `SchwartzMap.tensorMul`, `SchwartzMap.tensorMul_apply`,
  `SchwartzMap.seminorm_tensorMul_le`, `SchwartzMap.tensorMul_hermitePiSchwartz`
- `SchwartzMap.completedProjectiveTensorCLE`, `SchwartzMap.completedProjectiveTensorCLE_tmul`
- `SchwartzMap.splitCoordCLE`, `SchwartzMap.completedTensorSplitCLE`,
  `SchwartzMap.completedTensorSplitCLE_tmul`
- `SchwartzMap.insertCoordCLE`, `SchwartzMap.completedCoordTensorCLE`,
  `SchwartzMap.completedCoordTensorCLE_tmul`
- `TemperedDistribution.coordSliceTensor`,
  `TemperedDistribution.coordSliceTensor_completedCoordTensorCLE_tmul`
-/

public section

open Filter LocallyConvex Set Topology
open scoped BigOperators ContDiff NNReal SchwartzMap TensorProduct

/-! ### Universal bilinear lifting from `CompletedProjectiveTensor` -/

section LiftBilinear

private noncomputable def liftCompletedProjectiveTensor
    {E F G ι : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [CompleteSpace G] [T2Space G] [ContinuousConstSMul ℂ G]
    {r : SeminormFamily ℂ G ι} (hr : WithSeminorms r)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ k : ι, ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F) (C : ℝ≥0),
      Continuous p ∧ Continuous q ∧ ∀ x y, r k (B x y) ≤ (C : ℝ) * p x * q y) :
    CompletedProjectiveTensor ℂ E F →L[ℂ] G := by
  have := uniformContinuousConstSMul_of_continuousConstSMul ℂ G
  let f₀ : ProjectiveTensor ℂ E F →ₗ[ℂ] G :=
    (TensorProduct.lift B).comp (ProjectiveTensor.equiv ℂ E F).toLinearMap
  have hcont₀ : Continuous f₀ := by
    refine WithSeminorms.continuous_of_isBounded
      (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := E) (F := F)) hr f₀ fun k ↦ ?_
    obtain ⟨p, q, C, hp, hq, hbound⟩ := hB k
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, C, ?_⟩
    rw [Finset.sup_singleton]
    refine Seminorm.le_def.2 fun u ↦ ?_
    change r k (TensorProduct.lift B u.toTensorProduct) ≤
      (C : ℝ) * (p.projectiveTensor q) u.toTensorProduct
    exact Seminorm.apply_lift_le_mul_projectiveTensor p q (r k) B hbound u.toTensorProduct
  exact (ContinuousLinearMap.mk f₀ hcont₀).fromCompletion

private theorem liftCompletedProjectiveTensor_tmul
    {E F G ι : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [CompleteSpace G] [T2Space G] [ContinuousConstSMul ℂ G]
    {r : SeminormFamily ℂ G ι} (hr : WithSeminorms r)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ k : ι, ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F) (C : ℝ≥0),
      Continuous p ∧ Continuous q ∧ ∀ x y, r k (B x y) ≤ (C : ℝ) * p x * q y)
    (x : E) (y : F) :
    liftCompletedProjectiveTensor hr B hB (CompletedProjectiveTensor.tmul ℂ E F x y) = B x y := by
  have := uniformContinuousConstSMul_of_continuousConstSMul ℂ G
  simp [liftCompletedProjectiveTensor, CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]

end LiftBilinear

/-! ### Product and tensor multiplication of complex Schwartz functions -/

namespace SchwartzMap

section ProdMul

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_pow_mul_iteratedFDeriv_prodMul_le
    (f : 𝓢(D, ℂ)) (g : 𝓢(E, ℂ)) (k m : ℕ) (z : D × E) :
    ‖z‖ ^ k * ‖iteratedFDeriv ℝ m (fun w : D × E ↦ f w.1 * g w.2) z‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (SchwartzMap.seminorm ℂ k i f * SchwartzMap.seminorm ℂ 0 (m - i) g +
          SchwartzMap.seminorm ℂ 0 i f * SchwartzMap.seminorm ℂ k (m - i) g) := by
  let f₁ := ContinuousLinearMap.fst ℝ D E; let f₂ := ContinuousLinearMap.snd ℝ D E
  have hz : ‖z‖ ^ k ≤ ‖z.1‖ ^ k + ‖z.2‖ ^ k := by
    rw [Prod.norm_def]; rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le ((f.smooth ⊤).comp f₁.contDiff)
    ((g.smooth ⊤).comp f₂.contDiff) z (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have h₁ := (f₁.norm_iteratedFDeriv_comp_right_le (f.smooth ⊤) z (i := i)
    (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ D E)))
  have h₂ := (f₂.norm_iteratedFDeriv_comp_right_le (g.smooth ⊤) z (i := m - i)
    (WithTop.coe_le_coe.2 le_top)).trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ D E)))
  have a₁ := f.le_seminorm ℂ k i z.1; have a₂ := f.le_seminorm ℂ 0 i z.1
  have b₁ := g.le_seminorm ℂ 0 (m - i) z.2; have b₂ := g.le_seminorm ℂ k (m - i) z.2
  simp only [pow_zero, one_mul] at a₂ b₁
  calc ‖z‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ f₁) z‖ *
        ‖iteratedFDeriv ℝ (m - i) (g ∘ f₂) z‖)
      ≤ (‖z.1‖ ^ k + ‖z.2‖ ^ k) * ((m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f z.1‖ * ‖iteratedFDeriv ℝ (m - i) g z.2‖) := by
        gcongr ?_ * (_ * ?_ * ?_); exacts [h₁, h₂]
    _ = (m.choose i : ℝ) *
          ((‖z.1‖ ^ k * ‖iteratedFDeriv ℝ i f z.1‖) * ‖iteratedFDeriv ℝ (m - i) g z.2‖ +
            ‖iteratedFDeriv ℝ i f z.1‖ * (‖z.2‖ ^ k * ‖iteratedFDeriv ℝ (m - i) g z.2‖)) := by ring
    _ ≤ _ := by gcongr

/-- Pointwise tensor product `(x, y) ↦ f x * g y` of two complex Schwartz functions on `D` and `E`,
yielding a Schwartz function on `D × E`. -/
noncomputable def prodMul (f : 𝓢(D, ℂ)) (g : 𝓢(E, ℂ)) : 𝓢(D × E, ℂ) where
  toFun z := f z.1 * g z.2
  smooth' := ((f.smooth ⊤).comp contDiff_fst).mul ((g.smooth ⊤).comp contDiff_snd)
  decay' k m := ⟨_, norm_pow_mul_iteratedFDeriv_prodMul_le f g k m⟩

/-- Pointwise evaluation of `SchwartzMap.prodMul`. -/
@[simp, grind =]
theorem prodMul_apply (f : 𝓢(D, ℂ)) (g : 𝓢(E, ℂ)) (z : D × E) :
    prodMul f g z = f z.1 * g z.2 := by
  rfl

/-- Explicit Leibniz seminorm bound for `SchwartzMap.prodMul`. -/
theorem seminorm_prodMul_le (f : 𝓢(D, ℂ)) (g : 𝓢(E, ℂ)) (k m : ℕ) :
    SchwartzMap.seminorm ℂ k m (prodMul f g) ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (SchwartzMap.seminorm ℂ k i f * SchwartzMap.seminorm ℂ 0 (m - i) g +
          SchwartzMap.seminorm ℂ 0 i f * SchwartzMap.seminorm ℂ k (m - i) g) :=
  (prodMul f g).seminorm_le_bound ℂ k m (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (norm_pow_mul_iteratedFDeriv_prodMul_le f g k m)

end ProdMul

section TensorMul

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (m + n))` into its first `m`
and last `n` coordinates. -/
noncomputable def addCoordCLE (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  ({ toFun := fun x ↦
       (WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castAdd n i),
        WithLp.toLp 2 fun j : Fin n ↦ x (Fin.natAdd m j))
     invFun := fun p ↦ WithLp.toLp 2 (Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2))
     left_inv := fun x ↦ by ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
     right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
     map_add' := fun _ _ ↦ by ext <;> simp
     map_smul' := fun _ _ ↦ by ext <;> simp } :
    EuclideanSpace ℝ (Fin (m + n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv

/-- Bilinear tensor product of complex Schwartz functions on `EuclideanSpace ℝ (Fin m)` and
`EuclideanSpace ℝ (Fin n)`, sending `(f, g)` to `x ↦ f (head x) * g (tail x)`. -/
noncomputable def tensorMul {m n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (addCoordCLE m n) (prodMul f g)

/-- Pointwise evaluation of `SchwartzMap.tensorMul`. -/
@[simp, grind =]
theorem tensorMul_apply {m n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    tensorMul f g x =
      f (WithLp.toLp 2 fun i : Fin m ↦ x (Fin.castAdd n i)) *
        g (WithLp.toLp 2 fun j : Fin n ↦ x (Fin.natAdd m j)) := by
  rfl

/-- Tensor multiplication of multidimensional Hermite Schwartz functions is the Hermite Schwartz
function indexed by `Fin.append α β`. -/
@[simp, grind =]
theorem tensorMul_hermitePiSchwartz (m n : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ) :
    tensorMul (hermitePiSchwartz m α) (hermitePiSchwartz n β) =
      hermitePiSchwartz (m + n) (Fin.append α β) := by
  ext x
  simp [tensorMul_apply, hermitePiSchwartz_apply, Fin.prod_univ_add]

/-- Uniform bilinear seminorm bound for `SchwartzMap.tensorMul`. -/
theorem seminorm_tensorMul_le (m n k r : ℕ) :
    ∃ (s₁ s₂ : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
        SchwartzMap.seminorm ℂ k r (tensorMul f g) ≤
          C * (s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin m)) ℂ)) f *
            (s₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ)) g := by
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℂ)
    ((SchwartzMap.seminorm ℂ k r).comp
      (compCLMOfContinuousLinearEquiv ℂ (addCoordCLE m n)).toLinearMap)
    (((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ).continuous_seminorm
      (k, r)).comp (compCLMOfContinuousLinearEquiv ℂ (addCoordCLE m n)).continuous)
  let N : ℕ := s.sup fun p ↦ max p.1 p.2
  let s₁ : Finset (ℕ × ℕ) := Finset.Iic (N, N)
  let s₂ : Finset (ℕ × ℕ) := Finset.Iic (N, N)
  let C : ℝ := (D : ℝ) * (2 * ((2 : ℝ) ^ N))
  refine ⟨s₁, s₂, C, by positivity, fun f g ↦ ?_⟩
  let pf := s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin m)) ℂ)
  let pg := s₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ)
  have hmem : ∀ {a b : ℕ}, a ≤ N → b ≤ N → (a, b) ∈ Finset.Iic (N, N) := fun ha hb ↦
    Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨ha, hb⟩)
  have hsup : (s.sup (schwartzSeminormFamily ℂ
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℂ)) (prodMul f g) ≤
      (2 * ((2 : ℝ) ^ N)) * (pf f * pg g) := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun ⟨k', r'⟩ hp ↦ ?_
    have hk' : k' ≤ N :=
      (le_max_left k' r').trans (Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp)
    have hr' : r' ≤ N :=
      (le_max_right k' r').trans (Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp)
    refine (seminorm_prodMul_le f g k' r').trans ?_
    calc ∑ i ∈ Finset.range (r' + 1), (r'.choose i : ℝ) *
          (SchwartzMap.seminorm ℂ k' i f * SchwartzMap.seminorm ℂ 0 (r' - i) g +
            SchwartzMap.seminorm ℂ 0 i f * SchwartzMap.seminorm ℂ k' (r' - i) g)
        ≤ ∑ i ∈ Finset.range (r' + 1), (r'.choose i : ℝ) * (pf f * pg g + pf f * pg g) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hiN : i ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans hr'
          have hriN : r' - i ≤ N := (Nat.sub_le r' i).trans hr'
          have hf1 : SchwartzMap.seminorm ℂ k' i f ≤ pf f :=
            (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (hmem hk' hiN)) f
          have hf2 : SchwartzMap.seminorm ℂ 0 i f ≤ pf f :=
            (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (hmem (Nat.zero_le N) hiN)) f
          have hg1 : SchwartzMap.seminorm ℂ 0 (r' - i) g ≤ pg g :=
            (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (hmem (Nat.zero_le N) hriN)) g
          have hg2 : SchwartzMap.seminorm ℂ k' (r' - i) g ≤ pg g :=
            (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (hmem hk' hriN)) g
          gcongr
      _ = (∑ i ∈ Finset.range (r' + 1), (r'.choose i : ℝ)) * (2 * (pf f * pg g)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((2 : ℝ) ^ r') * (2 * (pf f * pg g)) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
      _ ≤ ((2 : ℝ) ^ N) * (2 * (pf f * pg g)) := by gcongr; norm_num
      _ = (2 * ((2 : ℝ) ^ N)) * (pf f * pg g) := by ring
  have hstep : SchwartzMap.seminorm ℂ k r (tensorMul f g) ≤
      (D : ℝ) * (s.sup (schwartzSeminormFamily ℂ
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℂ)) (prodMul f g) := hs (prodMul f g)
  calc SchwartzMap.seminorm ℂ k r (tensorMul f g)
      ≤ (D : ℝ) * ((2 * ((2 : ℝ) ^ N)) * (pf f * pg g)) :=
        hstep.trans (mul_le_mul_of_nonneg_left hsup D.coe_nonneg)
    _ = C * pf f * pg g := by dsimp only [C]; ring

end TensorMul

/-! ### Completed projective tensor isomorphism `𝓢(ℝ^m, ℂ) ⊗̂_π 𝓢(ℝ^n, ℂ) ≃L[ℂ] 𝓢(ℝ^{m+n}, ℂ)` -/

section CompletedProjectiveTensorCLE

private noncomputable def tensorMulBilin (m n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin m), ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ) where
  toFun f :=
    { toFun := fun g ↦ tensorMul f g
      map_add' := fun g₁ g₂ ↦ by ext x; simp [tensorMul_apply, mul_add]
      map_smul' := fun c g ↦ by ext x; simp [tensorMul_apply, mul_left_comm] }
  map_add' f₁ f₂ := by ext g x; simp [tensorMul_apply, add_mul]
  map_smul' c f := by ext g x; simp [tensorMul_apply, mul_assoc]

private noncomputable def completedTensorForward (m n : ℕ) :
    CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ) :=
  liftCompletedProjectiveTensor
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ) (tensorMulBilin m n)
    fun ⟨k, r⟩ ↦ by
      obtain ⟨s₁, s₂, C, hC, hbound⟩ := seminorm_tensorMul_le m n k r
      refine ⟨s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin m)) ℂ),
        s₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ),
        ⟨C, hC⟩,
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ).continuous_finsetSup_seminorm s₁,
        (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin n)) ℂ).continuous_finsetSup_seminorm s₂,
        fun f g ↦ hbound f g⟩

private theorem completedTensorForward_tmul (m n : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    completedTensorForward m n (CompletedProjectiveTensor.tmul ℂ _ _ f g) = tensorMul f g :=
  liftCompletedProjectiveTensor_tmul _ _ _ f g

private def appendEquiv (m n : ℕ) :
    (Fin m → ℕ) × (Fin n → ℕ) ≃ (Fin (m + n) → ℕ) where
  toFun p := Fin.append p.1 p.2
  invFun γ := (fun i ↦ γ (Fin.castAdd n i), fun j ↦ γ (Fin.natAdd m j))
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv γ := by ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k

private theorem exists_seminorm_hermitePiSchwartz_le_of_continuous {d : ℕ}
    {p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} (hp : Continuous p) :
    ∃ C > 0, ∃ N : ℕ, ∀ α : Fin d → ℕ,
      p (hermitePiSchwartz d α) ≤ C * (1 + ∑ i : Fin d, (α i : ℝ)) ^ N := by
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) p hp
  choose Cp hCp Np hpp using fun q : ℕ × ℕ ↦ exists_seminorm_hermitePiSchwartz_le d q.1 q.2
  let N : ℕ := s.sup Np
  have hsumC : 0 ≤ ∑ q ∈ s, Cp q := Finset.sum_nonneg fun q _ ↦ (hCp q).le
  refine ⟨(D : ℝ) * (∑ q ∈ s, Cp q) + 1, by positivity, N, fun α ↦ ?_⟩
  set W : ℝ := 1 + ∑ i : Fin d, (α i : ℝ)
  have hW1 : 1 ≤ W := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Nat.cast_nonneg (α := ℝ) (α i)]
  have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ))
      (hermitePiSchwartz d α) ≤ (∑ q ∈ s, Cp q) * W ^ N :=
    Seminorm.finset_sup_apply_le (mul_nonneg hsumC (by positivity)) fun q hq ↦
      (hpp q α).trans <| (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hq)) (hCp q).le).trans <|
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun r _ ↦ (hCp r).le) hq) (by positivity)
  have h1 := (hs (hermitePiSchwartz d α)).trans (mul_le_mul_of_nonneg_left hsup D.coe_nonneg)
  nlinarith [one_le_pow₀ hW1 (n := N)]

private theorem seminorm_hermiteTensorTerm_le (m n : ℕ)
    {p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    {q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hp : Continuous p) (hq : Continuous q)
    {C₁ C₂ C₃ : ℝ} {N₁ N₂ : ℕ} {s : Finset (ℕ × ℕ)}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (h1 : ∀ α : Fin m → ℕ, p (hermitePiSchwartz m α) ≤ C₁ * (1 + ∑ i : Fin m, (α i : ℝ)) ^ N₁)
    (h2 : ∀ β : Fin n → ℕ, q (hermitePiSchwartz n β) ≤ C₂ * (1 + ∑ j : Fin n, (β j : ℝ)) ^ N₂)
    (h3 : ∀ (h : 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ)) (γ : Fin (m + n) → ℕ),
      (1 + ∑ k : Fin (m + n), (γ k : ℝ)) ^ (N₁ + N₂ + 2 * (m + n)) *
        ‖hermiteCoeffCLM (m + n) γ h‖ ≤
          C₃ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ)) h)
    (h : 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ)) (ab : (Fin m → ℕ) × (Fin n → ℕ)) :
    CompletedProjectiveTensor.seminorm hp hq
        (hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2) h •
          CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
            𝓢(EuclideanSpace ℝ (Fin n), ℂ)
            (hermitePiSchwartz m ab.1) (hermitePiSchwartz n ab.2)) ≤
      (C₁ * C₂ * C₃ *
          (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ)) h) *
        ((1 + ∑ k : Fin (m + n), ((Fin.append ab.1 ab.2 k : ℕ) : ℝ)) ^ (2 * (m + n)))⁻¹ := by
  rcases ab with ⟨α, β⟩
  set W : ℝ := 1 + ∑ k : Fin (m + n), ((Fin.append α β k : ℕ) : ℝ)
  set Q : ℝ := C₃ * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ)) h
  have hsum_eq : ∑ k : Fin (m + n), ((Fin.append α β k : ℕ) : ℝ) =
      (∑ i : Fin m, (α i : ℝ)) + ∑ j : Fin n, (β j : ℝ) := by
    rw [Fin.sum_univ_add]; simp
  have hsum_α : 0 ≤ ∑ i : Fin m, (α i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsum_β : 0 ≤ ∑ j : Fin n, (β j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hWpos : 0 < W := by linarith
  have hα_le : 1 + ∑ i : Fin m, (α i : ℝ) ≤ W := by linarith
  have hβ_le : 1 + ∑ j : Fin n, (β j : ℝ) ≤ W := by linarith
  have hQ0 : 0 ≤ Q := mul_nonneg hC₃ (apply_nonneg _ _)
  have hc : ‖hermiteCoeffCLM (m + n) (Fin.append α β) h‖ ≤
      Q * (W ^ (N₁ + N₂ + 2 * (m + n)))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos _), mul_comm]; exact h3 h (Fin.append α β)
  have hpα : p (hermitePiSchwartz m α) ≤ C₁ * W ^ N₁ :=
    (h1 α).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hα_le N₁) hC₁)
  have hqβ : q (hermitePiSchwartz n β) ≤ C₂ * W ^ N₂ :=
    (h2 β).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hβ_le N₂) hC₂)
  rw [map_smul_eq_mul]
  calc ‖hermiteCoeffCLM (m + n) (Fin.append α β) h‖ *
        CompletedProjectiveTensor.seminorm hp hq
          (CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
            𝓢(EuclideanSpace ℝ (Fin n), ℂ)
            (hermitePiSchwartz m α) (hermitePiSchwartz n β))
      ≤ ‖hermiteCoeffCLM (m + n) (Fin.append α β) h‖ *
          (p (hermitePiSchwartz m α) * q (hermitePiSchwartz n β)) :=
        mul_le_mul_of_nonneg_left (CompletedProjectiveTensor.seminorm_tmul_le hp hq _ _)
          (norm_nonneg _)
    _ ≤ (Q * (W ^ (N₁ + N₂ + 2 * (m + n)))⁻¹) * ((C₁ * W ^ N₁) * (C₂ * W ^ N₂)) :=
        mul_le_mul hc
          (mul_le_mul hpα hqβ (apply_nonneg _ _) (mul_nonneg hC₁ (pow_nonneg hWpos.le _)))
          (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
          (mul_nonneg hQ0 (inv_nonneg.2 (pow_nonneg hWpos.le _)))
    _ = (C₁ * C₂ * Q) * (W ^ (2 * (m + n)))⁻¹ := by
        have h1' : W ^ N₁ ≠ 0 := (pow_pos hWpos N₁).ne'
        have h2' : W ^ N₂ ≠ 0 := (pow_pos hWpos N₂).ne'
        rw [pow_add, pow_add, mul_inv, mul_inv]
        calc Q * (((W ^ N₁)⁻¹ * (W ^ N₂)⁻¹) * (W ^ (2 * (m + n)))⁻¹) *
              (C₁ * W ^ N₁ * (C₂ * W ^ N₂))
            = (C₁ * C₂ * Q) * ((W ^ N₁)⁻¹ * W ^ N₁) * ((W ^ N₂)⁻¹ * W ^ N₂) *
                (W ^ (2 * (m + n)))⁻¹ := by ring
          _ = (C₁ * C₂ * Q) * (W ^ (2 * (m + n)))⁻¹ := by
                rw [inv_mul_cancel₀ h1', inv_mul_cancel₀ h2', mul_one, mul_one]
    _ = (C₁ * C₂ * C₃ *
          (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ)) h) *
        (W ^ (2 * (m + n)))⁻¹ := by dsimp only [Q]; ring

private theorem hermiteTensorSeries_summable_and_bound (m n : ℕ)
    {p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    {q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hp : Continuous p) (hq : Continuous q) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      (∀ h : 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ),
        Summable fun ab : (Fin m → ℕ) × (Fin n → ℕ) ↦
          CompletedProjectiveTensor.seminorm hp hq
            (hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2) h •
              CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
                𝓢(EuclideanSpace ℝ (Fin n), ℂ)
                (hermitePiSchwartz m ab.1) (hermitePiSchwartz n ab.2))) ∧
      (∀ h : 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ),
        ∑' ab : (Fin m → ℕ) × (Fin n → ℕ),
          CompletedProjectiveTensor.seminorm hp hq
            (hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2) h •
              CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
                𝓢(EuclideanSpace ℝ (Fin n), ℂ)
                (hermitePiSchwartz m ab.1) (hermitePiSchwartz n ab.2)) ≤
          C * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ)) h) := by
  obtain ⟨C₁, hC₁, N₁, h1⟩ := exists_seminorm_hermitePiSchwartz_le_of_continuous hp
  obtain ⟨C₂, hC₂, N₂, h2⟩ := exists_seminorm_hermitePiSchwartz_le_of_continuous hq
  obtain ⟨s, C₃, hC₃, h3⟩ := exists_pow_mul_norm_hermiteCoeffCLM_le (m + n) (N₁ + N₂ + 2 * (m + n))
  let invW : (Fin m → ℕ) × (Fin n → ℕ) → ℝ := fun ab ↦
    ((1 + ∑ k : Fin (m + n), ((Fin.append ab.1 ab.2 k : ℕ) : ℝ)) ^ (2 * (m + n)))⁻¹
  have hsumW : Summable invW :=
    (summable_inv_one_add_sum_pow (m + n)).comp_injective (appendEquiv m n).injective
  have hpt : ∀ (h : 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ)) (ab : (Fin m → ℕ) × (Fin n → ℕ)),
      CompletedProjectiveTensor.seminorm hp hq
        (hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2) h •
          CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
            𝓢(EuclideanSpace ℝ (Fin n), ℂ)
            (hermitePiSchwartz m ab.1) (hermitePiSchwartz n ab.2)) ≤
        (C₁ * C₂ * C₃ *
          (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ)) h) * invW ab :=
    seminorm_hermiteTensorTerm_le m n hp hq hC₁.le hC₂.le hC₃ h1 h2 h3
  have hS : 0 ≤ ∑' ab, invW ab := tsum_nonneg fun ab ↦
    inv_nonneg.2 (pow_nonneg
      (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) _)
  have hsum : ∀ h : 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ),
      Summable fun ab : (Fin m → ℕ) × (Fin n → ℕ) ↦
        CompletedProjectiveTensor.seminorm hp hq
          (hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2) h •
            CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
              𝓢(EuclideanSpace ℝ (Fin n), ℂ)
              (hermitePiSchwartz m ab.1) (hermitePiSchwartz n ab.2)) := fun h ↦
    (hsumW.mul_left _).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (hpt h)
  refine ⟨s, C₁ * C₂ * C₃ * (∑' ab, invW ab),
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hC₂.le) hC₃) hS, hsum, fun h ↦ ?_⟩
  have hle := (hsum h).tsum_le_tsum (hpt h) (hsumW.mul_left _)
  rw [tsum_mul_left] at hle
  exact hle.trans_eq (by ring)

private theorem summable_hermiteTensorSeries (m n : ℕ)
    (h : 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ)) :
    Summable fun ab : (Fin m → ℕ) × (Fin n → ℕ) ↦
      hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2) h •
        CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
          𝓢(EuclideanSpace ℝ (Fin n), ℂ)
          (hermitePiSchwartz m ab.1) (hermitePiSchwartz n ab.2) := by
  refine WithSeminorms.summable_of_summable_seminorm
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ)
      (E := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ))).completion
    fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
  obtain ⟨_, _, _, hsum, _⟩ := hermiteTensorSeries_summable_and_bound m n hp hq
  exact hsum h

private noncomputable def completedTensorInverse (m n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ) →L[ℂ]
      CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
        𝓢(EuclideanSpace ℝ (Fin n), ℂ) := by
  let f₀ : 𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ) →ₗ[ℂ]
      CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
        𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    { toFun := fun h ↦ ∑' ab : (Fin m → ℕ) × (Fin n → ℕ),
        hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2) h •
          CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
            𝓢(EuclideanSpace ℝ (Fin n), ℂ)
            (hermitePiSchwartz m ab.1) (hermitePiSchwartz n ab.2)
      map_add' := fun h₁ h₂ ↦ by
        have h1 := (summable_hermiteTensorSeries m n h₁).hasSum
        have h2 := (summable_hermiteTensorSeries m n h₂).hasSum
        have h12 := (summable_hermiteTensorSeries m n (h₁ + h₂)).hasSum
        exact h12.unique ((h1.add h2).congr_fun fun _ ↦ by rw [map_add, add_smul])
      map_smul' := fun c h ↦ by
        have h1 := (summable_hermiteTensorSeries m n h).hasSum
        have hc := (summable_hermiteTensorSeries m n (c • h)).hasSum
        exact hc.unique ((h1.const_smul c).congr_fun fun _ ↦ by
          rw [map_smul, smul_eq_mul, mul_smul]) }
  refine ContinuousLinearMap.mk f₀ ?_
  refine WithSeminorms.continuous_of_isBounded
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (m + n))) ℂ)
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ)
      (E := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ))).completion
    f₀ fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
  obtain ⟨s, C, hC, hsum, hbound⟩ := hermiteTensorSeries_summable_and_bound m n hp hq
  refine ⟨s, ⟨C, hC⟩, Seminorm.le_def.2 fun h ↦ ?_⟩
  change CompletedProjectiveTensor.seminorm hp hq (f₀ h) ≤ _
  exact (WithSeminorms.seminorm_le_tsum_of_hasSum
    (CompletedProjectiveTensor.continuous_seminorm hp hq)
    (summable_hermiteTensorSeries m n h).hasSum (hsum h)).trans (hbound h)

private noncomputable def tmulLeftCLM (m n : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ]
      CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
        𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ⟨(CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
      𝓢(EuclideanSpace ℝ (Fin n), ℂ)).flip g,
    (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_left g)⟩

private noncomputable def tmulRightCLM (m n : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ]
      CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
        𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ⟨CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
      𝓢(EuclideanSpace ℝ (Fin n), ℂ) f,
    (UniformSpace.Completion.continuous_coe _).comp (ProjectiveTensor.continuous_tmul_right f)⟩

private theorem completedTensorInverse_comp_forward (m n : ℕ) :
    (completedTensorInverse m n).comp (completedTensorForward m n) =
      ContinuousLinearMap.id ℂ _ := by
  let Φ := completedTensorForward m n
  let Ψ := completedTensorInverse m n
  have hΨΦ_herm : ∀ (α : Fin m → ℕ) (β : Fin n → ℕ),
      Ψ (Φ (CompletedProjectiveTensor.tmul ℂ _ _
        (hermitePiSchwartz m α) (hermitePiSchwartz n β))) =
        CompletedProjectiveTensor.tmul ℂ _ _ (hermitePiSchwartz m α) (hermitePiSchwartz n β) := by
    intro α β
    change ∑' ab : (Fin m → ℕ) × (Fin n → ℕ),
      hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2)
        (Φ (CompletedProjectiveTensor.tmul ℂ _ _
          (hermitePiSchwartz m α) (hermitePiSchwartz n β))) •
        CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
          𝓢(EuclideanSpace ℝ (Fin n), ℂ)
          (hermitePiSchwartz m ab.1) (hermitePiSchwartz n ab.2) = _
    rw [completedTensorForward_tmul, tensorMul_hermitePiSchwartz]
    rw [tsum_eq_single (α, β)]
    · rw [hermiteCoeffCLM_hermitePiSchwartz]; simp
    · intro ⟨α', β'⟩ hne
      have hne' : Fin.append α' β' ≠ Fin.append α β := fun heq ↦
        hne ((appendEquiv m n).injective heq)
      rw [hermiteCoeffCLM_hermitePiSchwartz]; simp [hne']
  refine CompletedProjectiveTensor.continuousLinearMap_ext fun f g ↦ ?_
  have hstep_f : ∀ β : Fin n → ℕ,
      (Ψ.comp Φ) (tmulLeftCLM m n (hermitePiSchwartz n β) f) =
        tmulLeftCLM m n (hermitePiSchwartz n β) f := fun β ↦ by
    have h1 := ((Ψ.comp Φ).comp (tmulLeftCLM m n (hermitePiSchwartz n β))).hasSum
      (hasSum_hermite_expansion f)
    have h2 := (tmulLeftCLM m n (hermitePiSchwartz n β)).hasSum (hasSum_hermite_expansion f)
    have h1' : HasSum (fun α ↦ (tmulLeftCLM m n (hermitePiSchwartz n β))
        (hermiteCoeffCLM m α f • hermitePiSchwartz m α))
        ((Ψ.comp Φ) (tmulLeftCLM m n (hermitePiSchwartz n β) f)) :=
      h1.congr_fun fun α ↦ by
        rw [ContinuousLinearMap.comp_apply, map_smul, map_smul]
        exact congrArg (hermiteCoeffCLM m α f • ·) (hΨΦ_herm α β).symm
    exact h1'.unique h2
  have h1 := ((Ψ.comp Φ).comp (tmulRightCLM m n f)).hasSum (hasSum_hermite_expansion g)
  have h2 := (tmulRightCLM m n f).hasSum (hasSum_hermite_expansion g)
  have h1' : HasSum (fun β ↦ (tmulRightCLM m n f)
      (hermiteCoeffCLM n β g • hermitePiSchwartz n β))
      ((Ψ.comp Φ) (tmulRightCLM m n f g)) :=
    h1.congr_fun fun β ↦ by
      rw [ContinuousLinearMap.comp_apply, map_smul, map_smul]
      exact congrArg (hermiteCoeffCLM n β g • ·) (hstep_f β).symm
  exact h1'.unique h2

/-- **Completed projective tensor isomorphism for Schwartz spaces**:
`𝓢(EuclideanSpace ℝ (Fin m), ℂ) ⊗̂_π 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ]`
`𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ)`, sending a pure tensor `tmul f g` to `tensorMul f g`. -/
noncomputable def completedProjectiveTensorCLE (m n : ℕ) :
    CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ≃L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin (m + n)), ℂ) where
  toLinearMap := (completedTensorForward m n).toLinearMap
  invFun := completedTensorInverse m n
  left_inv z := DFunLike.congr_fun (completedTensorInverse_comp_forward m n) z
  right_inv h := by
    have h1 : HasSum (fun ab : (Fin m → ℕ) × (Fin n → ℕ) ↦
        hermiteCoeffCLM (m + n) (Fin.append ab.1 ab.2) h •
          hermitePiSchwartz (m + n) (Fin.append ab.1 ab.2))
        (completedTensorForward m n (completedTensorInverse m n h)) :=
      ((completedTensorForward m n).hasSum
        (summable_hermiteTensorSeries m n h).hasSum).congr_fun fun ⟨α, β⟩ ↦ by
          rw [map_smul, completedTensorForward_tmul, tensorMul_hermitePiSchwartz]
    have h2 := ((appendEquiv m n).hasSum_iff).2 (hasSum_hermite_expansion h)
    exact h1.unique h2
  continuous_toFun := (completedTensorForward m n).continuous
  continuous_invFun := (completedTensorInverse m n).continuous

/-- `SchwartzMap.completedProjectiveTensorCLE` sends a pure tensor `tmul f g` to `tensorMul f g`. -/
@[grind =]
theorem completedProjectiveTensorCLE_tmul (m n : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    completedProjectiveTensorCLE m n (CompletedProjectiveTensor.tmul ℂ _ _ f g) =
      tensorMul f g :=
  completedTensorForward_tmul m n f g

end CompletedProjectiveTensorCLE

/-! ### Coordinate-splitting equivalences for hyperplane decomposition and induction -/

section CoordinateSplitting

private noncomputable def compCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    𝓢(F, ℂ) ≃L[ℂ] 𝓢(E, ℂ) where
  toLinearMap := (compCLMOfContinuousLinearEquiv ℂ e).toLinearMap
  invFun := compCLMOfContinuousLinearEquiv ℂ e.symm
  left_inv f := by ext x; simp [compCLMOfContinuousLinearEquiv_apply]
  right_inv g := by ext y; simp [compCLMOfContinuousLinearEquiv_apply]
  continuous_toFun := (compCLMOfContinuousLinearEquiv ℂ e).continuous
  continuous_invFun := (compCLMOfContinuousLinearEquiv ℂ e.symm).continuous

private noncomputable def castCoordCLE {a b : ℕ} (h : a = b) :
    EuclideanSpace ℝ (Fin a) ≃L[ℝ] EuclideanSpace ℝ (Fin b) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 fun i : Fin b ↦ x (Fin.cast h.symm i)
     invFun := fun y ↦ WithLp.toLp 2 fun j : Fin a ↦ y (Fin.cast h j)
     left_inv := fun x ↦ by ext j; simp
     right_inv := fun y ↦ by ext i; simp
     map_add' := fun _ _ ↦ by ext; simp
     map_smul' := fun _ _ ↦ by ext; simp } :
    EuclideanSpace ℝ (Fin a) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin b)).toContinuousLinearEquiv

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin d)` after coordinate `k` into
`EuclideanSpace ℝ (Fin (k.1 + 1)) × EuclideanSpace ℝ (Fin (d - (k.1 + 1)))`. -/
noncomputable def splitCoordCLE {d : ℕ} (k : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin (k.val + 1)) × EuclideanSpace ℝ (Fin (d - (k.val + 1)))) :=
  (castCoordCLE (Nat.add_sub_of_le k.isLt).symm).trans
    (addCoordCLE (k.val + 1) (d - (k.val + 1)))

/-- Completed projective tensor equivalence splitting `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` at
coordinate `k : Fin d`. -/
noncomputable def completedTensorSplitCLE {d : ℕ} (k : Fin d) :
    CompletedProjectiveTensor ℂ
      𝓢(EuclideanSpace ℝ (Fin (k.val + 1)), ℂ)
      𝓢(EuclideanSpace ℝ (Fin (d - (k.val + 1))), ℂ) ≃L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (completedProjectiveTensorCLE (k.val + 1) (d - (k.val + 1))).trans
    (compCLE (castCoordCLE (Nat.add_sub_of_le k.isLt).symm))

/-- Pointwise evaluation of `completedTensorSplitCLE k` on a pure tensor. -/
@[grind =]
theorem completedTensorSplitCLE_tmul {d : ℕ} (k : Fin d)
    (f : 𝓢(EuclideanSpace ℝ (Fin (k.val + 1)), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin (d - (k.val + 1))), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    completedTensorSplitCLE k (CompletedProjectiveTensor.tmul ℂ _ _ f g) x =
      f (splitCoordCLE k x).1 * g (splitCoordCLE k x).2 := by
  change (compCLMOfContinuousLinearEquiv ℂ (castCoordCLE (Nat.add_sub_of_le k.isLt).symm)
    (completedProjectiveTensorCLE (k.val + 1) (d - (k.val + 1))
      (CompletedProjectiveTensor.tmul ℂ _ _ f g))) x = _
  rw [completedProjectiveTensorCLE_tmul, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    tensorMul_apply]
  rfl

/-- Continuous linear equivalence inserting a `1`-dimensional coordinate at index `j : Fin (d + 1)`
into `EuclideanSpace ℝ (Fin d)` to obtain `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def insertCoordCLE {d : ℕ} (j : Fin (d + 1)) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + 1)) :=
  ({ toFun := fun p ↦ WithLp.toLp 2 (j.insertNth (p.1 0) (WithLp.ofLp p.2))
     invFun := fun x ↦
       (WithLp.toLp 2 fun _ : Fin 1 ↦ x j,
        WithLp.toLp 2 fun i : Fin d ↦ x (j.succAbove i))
     left_inv := fun ⟨u, v⟩ ↦ by
       ext i
       · simp [Fin.eq_zero i]
       · simp
     right_inv := fun x ↦ by
       ext i; refine j.succAboveCases (by simp) (fun k ↦ by simp) i
     map_add' := fun p q ↦ by
       ext i; refine j.succAboveCases (by simp) (fun k ↦ by simp) i
     map_smul' := fun c p ↦ by
       ext i; refine j.succAboveCases (by simp) (fun k ↦ by simp) i } :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearEquiv

/-- Completed projective tensor equivalence separating coordinate `j : Fin (d + 1)` from the
remaining `d` coordinates of `𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)`. -/
noncomputable def completedCoordTensorCLE {d : ℕ} (j : Fin (d + 1)) :
    CompletedProjectiveTensor ℂ
      𝓢(EuclideanSpace ℝ (Fin 1), ℂ) 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ≃L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
  (completedProjectiveTensorCLE 1 d).trans
    (compCLE ((insertCoordCLE j).symm.trans (addCoordCLE 1 d).symm))

/-- Pointwise evaluation of `completedCoordTensorCLE j` on a pure tensor. -/
@[grind =]
theorem completedCoordTensorCLE_tmul {d : ℕ} (j : Fin (d + 1))
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g) x =
      f (WithLp.toLp 2 fun _ : Fin 1 ↦ x j) *
        g (WithLp.toLp 2 fun i : Fin d ↦ x (j.succAbove i)) := by
  change (compCLMOfContinuousLinearEquiv ℂ ((insertCoordCLE j).symm.trans (addCoordCLE 1 d).symm)
    (completedProjectiveTensorCLE 1 d (CompletedProjectiveTensor.tmul ℂ _ _ f g))) x = _
  rw [completedProjectiveTensorCLE_tmul, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  change prodMul f g (addCoordCLE 1 d ((addCoordCLE 1 d).symm ((insertCoordCLE j).symm x))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, prodMul_apply]
  rfl

end CoordinateSplitting

end SchwartzMap

/-! ### Coordinate-slice tensor product of tempered distributions -/

namespace TemperedDistribution

private noncomputable def mulBilin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : 𝓢'(E, ℂ)) (T : 𝓢'(F, ℂ)) :
    𝓢(E, ℂ) →ₗ[ℂ] 𝓢(F, ℂ) →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g ↦ S f * T g
      map_add' := fun g₁ g₂ ↦ by rw [map_add, mul_add]
      map_smul' := fun c g ↦ by simp only [RingHom.id_apply, map_smul, smul_eq_mul]; ring }
  map_add' f₁ f₂ := by ext g; simp [add_mul]
  map_smul' c f := by ext g; simp [mul_assoc]

private noncomputable def coordSliceTensorCLM {d : ℕ}
    (S : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)
      𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
  liftCompletedProjectiveTensor (norm_withSeminorms ℂ ℂ) (mulBilin S T) fun _ ↦
    ⟨(normSeminorm ℂ ℂ).comp S.toLinearMap, (normSeminorm ℂ ℂ).comp T.toLinearMap, 1,
      continuous_norm.comp S.continuous, continuous_norm.comp T.continuous,
      fun f g ↦ by
        simp only [mulBilin, LinearMap.coe_mk, AddHom.coe_mk, Seminorm.comp_apply,
          coe_normSeminorm, NNReal.coe_one, one_mul, norm_mul]
        exact le_rfl⟩

/-- Coordinate-slice tensor product of a `1`-dimensional tempered distribution `S` at coordinate
`j : Fin (d + 1)` and a `d`-dimensional tempered distribution `T` on the remaining coordinates,
yielding a tempered distribution on `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def coordSliceTensor {d : ℕ} (j : Fin (d + 1))
    (S : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
    ((coordSliceTensorCLM S T).comp
      (SchwartzMap.completedCoordTensorCLE j).symm.toContinuousLinearMap)

/-- Evaluation of `TemperedDistribution.coordSliceTensor j S T` on a pure tensor
`completedCoordTensorCLE j (tmul f g)` equals `S f * T g`. -/
@[grind =]
theorem coordSliceTensor_completedCoordTensorCLE_tmul {d : ℕ} (j : Fin (d + 1))
    (S : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    coordSliceTensor j S T
      (SchwartzMap.completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g)) =
      S f * T g := by
  change coordSliceTensorCLM S T
    ((SchwartzMap.completedCoordTensorCLE j).symm
      (SchwartzMap.completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, coordSliceTensorCLM,
    liftCompletedProjectiveTensor_tmul]
  rfl

end TemperedDistribution
