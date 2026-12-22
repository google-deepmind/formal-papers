/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Vector-Valued Hardy Spaces over Arbitrary Multidisks

This module develops the Hilbert-space theory of the vector-valued Hardy space
`H²(𝔻^ι, E)` over an arbitrary index type `ι` (finite, countably infinite, or uncountable)
with coefficient Hilbert space `E`, modeled canonically as `lp (fun _ : (ι →₀ ℕ) ↦ E) 2`.

## Main declarations

- `HardyMultidisk.HardySpace`, `HardyMultidisk.monomialVec`, `HardyMultidisk.constVec`,
  `HardyMultidisk.constVecCLM`, `HardyMultidisk.hasSum_monomialVec`,
  `HardyMultidisk.dense_span_monomialVec`: the canonical vector-valued Hardy space
  `lp (fun _ : (ι →₀ ℕ) ↦ E) 2`, monomial vectors `z^α ⊗ e`, constant vectors, isometric
  embedding of `E`, orthogonal expansion, and density of monomials.
- `HardyMultidisk.coordShift`, `HardyMultidisk.monomialShift`,
  `HardyMultidisk.isometry_coordShift`, `HardyMultidisk.coordShift_comm`,
  `HardyMultidisk.coordShift_doublyCommuting`, `HardyMultidisk.tendsto_coordShift_adjoint_pow`,
  `HardyMultidisk.mem_iInf_ker_coordShift_adjoint_iff`: coordinate shift isometries `M_{z_i}` and
  multi-index shifts `M_{z^α}`, their adjoints, doubly commuting relations, pureness, and joint
  backward-shift kernel.
- `HardyMultidisk.hardySubspace`, `HardyMultidisk.hardySubspaceEquiv`,
  `HardyMultidisk.isJointReducing_coordShift_iff`: classification of closed joint-reducing
  subspaces of `(M_{z_i})_{i ∈ ι}`.
- `HardyMultidisk.MultidiskAmbient`, `HardyMultidisk.multidisk`, `HardyMultidisk.monomialEval`,
  `HardyMultidisk.evalAt`, `HardyMultidisk.eq_zero_of_forall_evalAt_eq_zero`,
  `HardyMultidisk.differentiableOn_evalAt`: the `ℓ²`-multidisk domain, monomial evaluation,
  bounded evaluation operators, uniqueness principle, and Fréchet holomorphicity of point
  evaluation.

## References

* Jim Agler, Zinaida A. Lykova, N. J. Young, *A Hilbert space approach to singularities of
  functions*, arXiv:2205.05012 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProduct InnerProductSpace ENNReal Topology

namespace HardyMultidisk

/-! ### Section 1: Vector-valued Hardy space and monomials -/

/-- The canonical vector-valued Hardy space `H²(𝔻^ι, E)` over an arbitrary index type `ι`,
realized as the Hilbert sum `ℓ²(ι →₀ ℕ, E)` of multi-index Taylor coefficients. -/
abbrev HardySpace (ι : Type*) (E : Type*) [NormedAddCommGroup E] :=
  lp (fun _ : (ι →₀ ℕ) ↦ E) 2

section Monomials

/-- The monomial vector `z^α ⊗ e` in `HardySpace ι E`, supported at multi-index `α`. -/
noncomputable def monomialVec (ι : Type*) {E : Type*} [NormedAddCommGroup E]
    (α : ι →₀ ℕ) (e : E) : HardySpace ι E :=
  let _ : DecidableEq (ι →₀ ℕ) := Classical.decEq _
  lp.single 2 α e

/-- The constant vector `1 ⊗ e` in `HardySpace ι E`, supported at multi-index `0`. -/
noncomputable def constVec (ι : Type*) {E : Type*} [NormedAddCommGroup E]
    (e : E) : HardySpace ι E :=
  monomialVec ι 0 e

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E]

theorem monomialVec_def [DecidableEq (ι →₀ ℕ)] (α : ι →₀ ℕ) (e : E) :
    monomialVec ι α e = lp.single 2 α e := by
  ext β
  change (let _ := Classical.decEq (ι →₀ ℕ); lp.single (E := fun _ ↦ E) 2 α e β) = _
  simp only [lp.single_apply, Pi.single_apply]; split_ifs <;> rfl

@[simp]
theorem monomialVec_apply (α β : ι →₀ ℕ) (e : E) :
    monomialVec ι α e β = @ite _ (β = α) (Classical.propDecidable _) e 0 := by
  classical rw [monomialVec_def, lp.single_apply, Pi.single_apply]; split_ifs <;> rfl

theorem monomialVec_apply_self (α : ι →₀ ℕ) (e : E) : monomialVec ι α e α = e := by simp

theorem monomialVec_apply_ne {α β : ι →₀ ℕ} (h : β ≠ α) (e : E) :
    monomialVec ι α e β = 0 := by simp [h]

@[simp]
theorem monomialVec_zero_right (α : ι →₀ ℕ) : monomialVec ι α (0 : E) = 0 := by ext β; simp

@[simp]
theorem monomialVec_add (α : ι →₀ ℕ) (e₁ e₂ : E) :
    monomialVec ι α (e₁ + e₂) = monomialVec ι α e₁ + monomialVec ι α e₂ := by
  ext β; by_cases h : β = α <;> simp [h]

@[simp]
theorem norm_monomialVec (α : ι →₀ ℕ) (e : E) : ‖monomialVec ι α e‖ = ‖e‖ := by
  classical
  rw [monomialVec_def]
  exact lp.norm_single (E := fun _ : ι →₀ ℕ ↦ E) (p := 2) (by norm_num) α e

@[simp]
theorem monomialVec_eq_zero_iff (α : ι →₀ ℕ) (e : E) :
    monomialVec ι α e = 0 ↔ e = 0 := by
  rw [← norm_eq_zero, norm_monomialVec, norm_eq_zero]

theorem constVec_def (e : E) : constVec ι e = monomialVec ι 0 e := rfl

@[simp]
theorem constVec_apply (e : E) (α : ι →₀ ℕ) :
    constVec ι e α = @ite _ (α = 0) (Classical.propDecidable _) e 0 :=
  monomialVec_apply 0 α e

@[simp]
theorem norm_constVec (e : E) : ‖constVec ι e‖ = ‖e‖ := norm_monomialVec 0 e

variable [InnerProductSpace ℂ E]

@[simp]
theorem monomialVec_smul (α : ι →₀ ℕ) (c : ℂ) (e : E) :
    monomialVec ι α (c • e) = c • monomialVec ι α e := by
  ext β; by_cases h : β = α <;> simp [h]

@[simp]
theorem inner_monomialVec_left (α : ι →₀ ℕ) (e : E) (f : HardySpace ι E) :
    ⟪monomialVec ι α e, f⟫_ℂ = ⟪e, f α⟫_ℂ := by
  classical rw [monomialVec_def]; exact lp.inner_single_left (𝕜 := ℂ) α e f

@[simp]
theorem inner_monomialVec_right (f : HardySpace ι E) (α : ι →₀ ℕ) (e : E) :
    ⟪f, monomialVec ι α e⟫_ℂ = ⟪f α, e⟫_ℂ := by
  classical rw [monomialVec_def]; exact lp.inner_single_right (𝕜 := ℂ) α e f

end Monomials

/-- Isometric embedding of the coefficient space `E` into `HardySpace ι E` as constant vectors. -/
noncomputable def constVecCLM (ι : Type*) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : E →ₗᵢ[ℂ] HardySpace ι E where
  toFun := constVec ι
  map_add' := monomialVec_add 0
  map_smul' := monomialVec_smul 0
  norm_map' := norm_constVec

section MonomialsSpan

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E]

/-- Every element of `HardySpace ι E` is the unconditional `L²`-sum of its monomial terms. -/
theorem hasSum_monomialVec (f : HardySpace ι E) :
    HasSum (fun α : ι →₀ ℕ ↦ monomialVec ι α (f α)) f := by
  classical simpa only [monomialVec_def] using lp.hasSum_single (p := 2) (by norm_num) f

variable [InnerProductSpace ℂ E]

@[simp]
theorem constVecCLM_apply (e : E) : constVecCLM ι E e = constVec ι e := rfl

/-- The linear span of all monomial vectors is dense in `HardySpace ι E`. -/
theorem dense_span_monomialVec :
    Dense (Submodule.span ℂ {f : HardySpace ι E | ∃ α e, f = monomialVec ι α e} :
      Set (HardySpace ι E)) := fun f ↦
  mem_closure_of_tendsto (hasSum_monomialVec f) <| Filter.Eventually.of_forall fun _ ↦
    SetLike.mem_coe.mpr <| Submodule.sum_mem _ fun α _ ↦ Submodule.subset_span ⟨α, f α, rfl⟩

end MonomialsSpan

/-! ### Section 2: Coordinate shifts and multi-index shifts -/

section Shifts

private theorem injOn_tsub {ι : Type*} (α : ι →₀ ℕ) :
    Set.InjOn (fun β : ι →₀ ℕ ↦ β - α) {β : ι →₀ ℕ | α ≤ β} := fun β₁ h₁ β₂ h₂ h ↦ by
  dsimp only at h
  calc β₁ = (β₁ - α) + α := (tsub_add_cancel_of_le h₁).symm
    _ = (β₂ - α) + α := by rw [h]
    _ = β₂ := tsub_add_cancel_of_le h₂

theorem memℓp_monomialShift {ι E : Type*} [NormedAddCommGroup E] (α : ι →₀ ℕ)
    (f : HardySpace ι E) :
    Memℓp (fun β : ι →₀ ℕ ↦ if α ≤ β then f (β - α) else 0) 2 := by
  convert (lp.memℓp f).indicator_comp (injOn_tsub α) using 1
  ext β; by_cases hα : α ≤ β <;> simp [Set.indicator, hα]

/-- Multi-index shift `M_{z^α}` on `HardySpace ι E`, multiplying by `z^α`. -/
noncomputable def monomialShift (ι : Type*) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (α : ι →₀ ℕ) : HardySpace ι E →L[ℂ] HardySpace ι E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun β ↦ if α ≤ β then f (β - α) else 0, memℓp_monomialShift α f⟩
      map_add' := fun f g ↦ by
        ext β; simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk]; split_ifs <;> simp
      map_smul' := fun c f ↦ by
        ext β
        simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, lp.coe_mk]
        split_ifs <;> simp }
    1 fun f ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_eq_indicator_comp (injOn_tsub α) fun β ↦ ?_
      change (if α ≤ β then f (β - α) else 0) = _
      by_cases hα : α ≤ β <;> simp [Set.indicator, hα]

/-- Coordinate shift `M_{z_i}` on `HardySpace ι E`, multiplying by the `i`-th coordinate
variable. -/
noncomputable def coordShift (ι : Type*) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (i : ι) : HardySpace ι E →L[ℂ] HardySpace ι E :=
  monomialShift ι E (Finsupp.single i 1)

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[simp]
theorem monomialShift_apply_coe (α : ι →₀ ℕ) (f : HardySpace ι E) (β : ι →₀ ℕ) :
    monomialShift ι E α f β = if α ≤ β then f (β - α) else 0 := rfl

/-- `monomialShift` is an isometry on `HardySpace ι E`. -/
theorem isometry_monomialShift (α : ι →₀ ℕ) : Isometry (monomialShift ι E α) :=
  AddMonoidHomClass.isometry_of_norm (monomialShift ι E α) fun f ↦ le_antisymm
    (lp.norm_le_of_forall_eq_indicator_comp (injOn_tsub α) fun β ↦ by
      by_cases hα : α ≤ β <;> simp [Set.indicator, hα])
    (lp.norm_le_of_forall_eq_indicator_comp (g := fun β ↦ β + α) (s := Set.univ)
      (fun _ _ _ _ h ↦ add_right_cancel h) fun β ↦ by simp [add_tsub_cancel_right])

@[simp]
theorem norm_monomialShift_apply (α : ι →₀ ℕ) (f : HardySpace ι E) :
    ‖monomialShift ι E α f‖ = ‖f‖ :=
  (isometry_monomialShift α).norm_map_of_map_zero (map_zero _) f

@[simp]
theorem monomialShift_zero :
    monomialShift ι E 0 = ContinuousLinearMap.id ℂ (HardySpace ι E) := by ext f β; simp

theorem monomialShift_add (α₁ α₂ : ι →₀ ℕ) :
    monomialShift ι E (α₁ + α₂) = monomialShift ι E α₁ ∘L monomialShift ι E α₂ := by
  ext f β
  simp only [ContinuousLinearMap.comp_apply, monomialShift_apply_coe]
  by_cases h₁ : α₁ ≤ β
  · by_cases h₂ : α₂ ≤ β - α₁
    · simp [h₁, h₂, show α₁ + α₂ ≤ β by simpa [add_comm] using (le_tsub_iff_right h₁).mp h₂,
        tsub_tsub]
    · simp [h₁, h₂, show ¬ α₁ + α₂ ≤ β from fun h ↦
        h₂ <| (le_tsub_iff_right h₁).mpr (by simpa [add_comm] using h)]
  · simp [h₁, show ¬ α₁ + α₂ ≤ β from fun h ↦ h₁ (le_trans le_self_add h)]

@[simp]
theorem monomialShift_monomialVec (α β : ι →₀ ℕ) (e : E) :
    monomialShift ι E α (monomialVec ι β e) = monomialVec ι (β + α) e := by
  ext γ; simp only [monomialShift_apply_coe, monomialVec_apply]
  by_cases hα : α ≤ γ
  · by_cases hγ : γ = β + α
    · subst hγ; simp [add_tsub_cancel_right]
    · simp [hα, hγ, show γ - α ≠ β from fun h ↦ hγ (by rw [← h, tsub_add_cancel_of_le hα])]
  · simp [hα, show γ ≠ β + α from fun h ↦ hα (h ▸ le_add_self)]

theorem coordShift_def (i : ι) :
    coordShift ι E i = monomialShift ι E (Finsupp.single i 1) := rfl

@[simp]
theorem monomialShift_single (i : ι) :
    monomialShift ι E (Finsupp.single i 1) = coordShift ι E i := rfl

@[simp]
theorem coordShift_apply_coe (i : ι) (f : HardySpace ι E) (α : ι →₀ ℕ) :
    coordShift ι E i f α = if 1 ≤ α i then f (α - Finsupp.single i 1) else 0 := by
  rw [coordShift_def, monomialShift_apply_coe]; simp only [Finsupp.single_le_iff]

@[simp]
theorem coordShift_monomialVec (i : ι) (α : ι →₀ ℕ) (e : E) :
    coordShift ι E i (monomialVec ι α e) = monomialVec ι (α + Finsupp.single i 1) e :=
  monomialShift_monomialVec (Finsupp.single i 1) α e

/-- Each coordinate shift `M_{z_i}` is an isometry. -/
theorem isometry_coordShift (i : ι) : Isometry (coordShift ι E i) :=
  isometry_monomialShift (Finsupp.single i 1)

@[simp]
theorem norm_coordShift_apply (i : ι) (f : HardySpace ι E) :
    ‖coordShift ι E i f‖ = ‖f‖ :=
  norm_monomialShift_apply (Finsupp.single i 1) f

/-- Coordinate shifts commute pairwise: `M_{z_i} M_{z_j} = M_{z_j} M_{z_i}`. -/
theorem coordShift_comm (i j : ι) :
    coordShift ι E i ∘L coordShift ι E j = coordShift ι E j ∘L coordShift ι E i := by
  simp only [coordShift_def, ← monomialShift_add, add_comm]

theorem monomialShift_single_pow (i : ι) (n : ℕ) :
    monomialShift ι E (Finsupp.single i n) = (coordShift ι E i) ^ n := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ, ← ih, ContinuousLinearMap.mul_def, coordShift_def, ← monomialShift_add,
      ← Finsupp.single_add, add_comm]

section Adjoint

variable [CompleteSpace E]

/-- Coordinate formula for the adjoint of a multi-index shift: `(M_{z^α}† f)(β) = f(β + α)`. -/
@[simp]
theorem monomialShift_adjoint_apply_coe (α : ι →₀ ℕ) (f : HardySpace ι E) (β : ι →₀ ℕ) :
    (((monomialShift ι E α)†) f) β = f (β + α) := by
  apply ext_inner_left ℂ; intro e
  rw [← inner_monomialVec_left, ContinuousLinearMap.adjoint_inner_right,
    monomialShift_monomialVec, inner_monomialVec_left]

@[simp]
theorem monomialShift_adjoint_monomialVec (α β : ι →₀ ℕ) (e : E) :
    ((monomialShift ι E α)†) (monomialVec ι β e) =
      if α ≤ β then monomialVec ι (β - α) e else 0 := by
  ext γ; rw [monomialShift_adjoint_apply_coe, monomialVec_apply]
  by_cases hα : α ≤ β
  · simp only [hα, ↓reduceIte, monomialVec_apply]
    by_cases hγ : γ + α = β
    · simp [show γ = β - α by rw [← hγ, add_tsub_cancel_right], tsub_add_cancel_of_le hα]
    · simp [hγ, show γ ≠ β - α from fun h ↦ hγ (by rw [h, tsub_add_cancel_of_le hα])]
  · simp [hα, show γ + α ≠ β from fun h ↦ hα (h ▸ le_add_self)]

/-- Coordinate formula for the adjoint of a coordinate shift: `(M_{z_i}† f)(α) = f(α + e_i)`. -/
@[simp]
theorem coordShift_adjoint_apply_coe (i : ι) (f : HardySpace ι E) (α : ι →₀ ℕ) :
    (((coordShift ι E i)†) f) α = f (α + Finsupp.single i 1) :=
  monomialShift_adjoint_apply_coe (Finsupp.single i 1) f α

@[simp]
theorem coordShift_adjoint_monomialVec (i : ι) (α : ι →₀ ℕ) (e : E) :
    ((coordShift ι E i)†) (monomialVec ι α e) =
      if 1 ≤ α i then monomialVec ι (α - Finsupp.single i 1) e else 0 := by
  simpa [Finsupp.single_le_iff] using
    monomialShift_adjoint_monomialVec (E := E) (Finsupp.single i 1) α e

theorem coordShift_adjoint_pow_apply_coe (i : ι) (n : ℕ) (f : HardySpace ι E) (α : ι →₀ ℕ) :
    (((coordShift ι E i)†) ^ n) f α = f (α + Finsupp.single i n) := by
  have hpow : ((coordShift ι E i)†) ^ n = (monomialShift ι E (Finsupp.single i n))† := by
    rw [monomialShift_single_pow, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, ← star_pow]
  rw [hpow, monomialShift_adjoint_apply_coe]

/-- Distinct coordinate shifts doubly commute: `M_{z_j}† M_{z_i} = M_{z_i} M_{z_j}†` for `i ≠ j`. -/
theorem coordShift_doublyCommuting {i j : ι} (hij : i ≠ j) :
    (coordShift ι E j)† ∘L coordShift ι E i = coordShift ι E i ∘L (coordShift ι E j)† := by
  ext f α
  simp only [ContinuousLinearMap.comp_apply, coordShift_adjoint_apply_coe, coordShift_apply_coe]
  have hval : (α + Finsupp.single j 1 : ι →₀ ℕ) i = α i := by
    rw [add_apply, Finsupp.single_eq_of_ne hij, add_zero]
  by_cases h : 1 ≤ α i
  · rw [ite_eq_left (hval.symm ▸ h), ite_eq_left h]
    refine congrArg (⇑f) (Finsupp.ext fun k ↦ ?_)
    simp only [Finsupp.tsub_apply, add_apply]
    by_cases hki : k = i
    · subst hki; simp [Finsupp.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Finsupp.single_eq_of_ne hij.symm]
      · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]
  · rw [ite_eq_right (hval.symm ▸ h), ite_eq_right h]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem hasSum_norm_sq_hardy (f : HardySpace ι E) :
    HasSum (fun α : ι →₀ ℕ ↦ ‖f α‖ ^ 2) (‖f‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) f

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem norm_sq_le_sub_finset_of_disjoint_support {f v : HardySpace ι E}
    {s : Finset (ι →₀ ℕ)} (h0 : ∀ β ∈ s, v β = 0) (hle : ∀ β, ‖v β‖ ≤ ‖f β‖) :
    ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 - ∑ β ∈ s, ‖f β‖ ^ 2 := by
  classical
  have hf := hasSum_norm_sq_hardy f
  have hv := hasSum_norm_sq_hardy v
  rw [← hv.tsum_eq, ← hf.tsum_eq]
  have hfin : ∀ u : Finset (ι →₀ ℕ),
      (∑ β ∈ s, ‖f β‖ ^ 2) + (∑ β ∈ u, ‖v β‖ ^ 2) ≤ ∑' β : ι →₀ ℕ, ‖f β‖ ^ 2 := fun u ↦ by
    calc (∑ β ∈ s, ‖f β‖ ^ 2) + (∑ β ∈ u, ‖v β‖ ^ 2)
        = (∑ β ∈ s, ‖f β‖ ^ 2) + (∑ β ∈ u \ s, ‖v β‖ ^ 2) := by
          congr 1; symm
          refine Finset.sum_subset Finset.sdiff_subset fun β hβu hβns ↦ ?_
          simp only [Finset.mem_sdiff, not_and, not_not] at hβns; rw [h0 β (hβns hβu)]; norm_num
      _ ≤ (∑ β ∈ s, ‖f β‖ ^ 2) + (∑ β ∈ u \ s, ‖f β‖ ^ 2) := by gcongr with β _; exact hle β
      _ = ∑ β ∈ s ∪ (u \ s), ‖f β‖ ^ 2 := by rw [Finset.sum_union Finset.disjoint_sdiff]
      _ ≤ ∑' β : ι →₀ ℕ, ‖f β‖ ^ 2 := hf.summable.sum_le_tsum _ fun _ _ ↦ by positivity
  linarith [le_of_tendsto (tendsto_const_nhds.add hv.summable.hasSum)
    (Filter.Eventually.of_forall hfin)]

private theorem exists_finset_tail_lt_of_hasSum {κ : Type*} {f : κ → ℝ} {a ε : ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hsum : HasSum f a) (hε : 0 < ε) :
    ∃ s : Finset κ, a - ∑ i ∈ s, f i < ε := by
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (isLUB_hasSum hf0 hsum).exists_between (sub_lt_self a hε)
  exact ⟨s, by linarith⟩

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem exists_finset_tail_lt (f : HardySpace ι E) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (ι →₀ ℕ), ‖f‖ ^ 2 - ∑ β ∈ s, ‖f β‖ ^ 2 < ε ^ 2 :=
  exists_finset_tail_lt_of_hasSum (fun _ ↦ sq_nonneg _) (hasSum_norm_sq_hardy f) (sq_pos_of_pos hε)

/-- Each coordinate shift is pure (completely non-unitary): `(M_{z_i}†)^n f → 0` as `n → ∞`. -/
theorem tendsto_coordShift_adjoint_pow (i : ι) (f : HardySpace ι E) :
    Filter.Tendsto (fun n ↦ (((coordShift ι E i)†) ^ n) f) Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := exists_finset_tail_lt f hε
  refine ⟨s.sup (fun α ↦ α i) + 1, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hsum := hasSum_norm_sq_hardy f
  have h1 := hasSum_norm_sq_hardy ((((coordShift ι E i)†) ^ n) f)
  have hinj : Function.Injective (fun α : ι →₀ ℕ ↦ α + Finsupp.single i n) :=
    fun _ _ h ↦ add_right_cancel h
  have hfin : ∀ t : Finset (ι →₀ ℕ),
      (∑ α ∈ s, ‖f α‖ ^ 2) + (∑ α ∈ t, ‖f (α + Finsupp.single i n)‖ ^ 2) ≤ ‖f‖ ^ 2 := fun t ↦ by
    have hdisj : Disjoint s (t.image (fun α ↦ α + Finsupp.single i n)) :=
      Finset.disjoint_right.mpr fun _ hmem hms ↦ by
        rcases Finset.mem_image.mp hmem with ⟨α, _, rfl⟩
        have hle := Finset.le_sup (f := fun β : ι →₀ ℕ ↦ β i) hms
        simp only [add_apply, Finsupp.single_eq_same] at hle; omega
    calc (∑ α ∈ s, ‖f α‖ ^ 2) + (∑ α ∈ t, ‖f (α + Finsupp.single i n)‖ ^ 2)
        = ∑ β ∈ s ∪ t.image (fun α ↦ α + Finsupp.single i n), ‖f β‖ ^ 2 := by
          rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      _ ≤ ∑' α : ι →₀ ℕ, ‖f α‖ ^ 2 := hsum.summable.sum_le_tsum _ fun _ _ ↦ by positivity
      _ = ‖f‖ ^ 2 := hsum.tsum_eq
  have hsum_img : Summable (fun α : ι →₀ ℕ ↦ ‖f (α + Finsupp.single i n)‖ ^ 2) :=
    hsum.summable.comp_injective hinj
  have hnorm_sq : ‖(((coordShift ι E i)†) ^ n) f‖ ^ 2 ≤ ‖f‖ ^ 2 - ∑ α ∈ s, ‖f α‖ ^ 2 := by
    rw [← h1.tsum_eq]; simp_rw [coordShift_adjoint_pow_apply_coe]
    linarith [le_of_tendsto (tendsto_const_nhds.add hsum_img.hasSum)
      (Filter.Eventually.of_forall hfin)]
  nlinarith [norm_nonneg ((((coordShift ι E i)†) ^ n) f)]

/-- The joint kernel of all backward coordinate shifts `M_{z_i}†` consists precisely of the
constant vectors `constVec ι e`. -/
theorem mem_iInf_ker_coordShift_adjoint_iff (f : HardySpace ι E) :
    (∀ i, ((coordShift ι E i)†) f = 0) ↔ ∃ e : E, f = constVec ι e := by
  constructor
  · intro hf
    refine ⟨f 0, ?_⟩
    ext α; rw [constVec_apply]; split_ifs with h0
    · subst h0; rfl
    · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (Finsupp.ext hall)
      have hstep : (((coordShift ι E i)†) f) (α - Finsupp.single i 1) = 0 := by rw [hf i]; rfl
      rwa [coordShift_adjoint_apply_coe,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at hstep
  · rintro ⟨e, rfl⟩ i; ext α; rw [coordShift_adjoint_apply_coe, constVec_apply]
    simp [show α + Finsupp.single i 1 ≠ 0 from fun h ↦ by
      have := congrArg (fun β : ι →₀ ℕ ↦ β i) h; simp at this]

end Adjoint

end Shifts

/-! ### Section 3: Joint-reducing subspaces of coordinate shifts -/

section ReducingSubspaces

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Hardy subspace `H²(𝔻^ι, E₀) ⊆ H²(𝔻^ι, E)` consisting of functions whose Taylor
coefficients all lie in `E₀`. -/
def hardySubspace (E₀ : Submodule ℂ E) : Submodule ℂ (HardySpace ι E) where
  carrier := {f | ∀ α, f α ∈ E₀}
  add_mem' hf hg α := E₀.add_mem (hf α) (hg α)
  zero_mem' _ := E₀.zero_mem
  smul_mem' c _ hf α := E₀.smul_mem c (hf α)

@[simp]
theorem mem_hardySubspace_iff (E₀ : Submodule ℂ E) (f : HardySpace ι E) :
    f ∈ hardySubspace (ι := ι) E₀ ↔ ∀ α, f α ∈ E₀ := Iff.rfl

/-- `hardySubspace E₀` is closed whenever `E₀` is closed in `E`. -/
theorem isClosed_hardySubspace {E₀ : Submodule ℂ E} (hE₀ : IsClosed (E₀ : Set E)) :
    IsClosed (hardySubspace (ι := ι) E₀ : Set (HardySpace ι E)) := by
  have heq : (hardySubspace (ι := ι) E₀ : Set (HardySpace ι E)) =
      ⋂ α : ι →₀ ℕ, (lp.evalCLM ℂ (fun _ : ι →₀ ℕ ↦ E) 2 α) ⁻¹' (E₀ : Set E) := by
    ext f; simp only [SetLike.mem_coe, mem_hardySubspace_iff, Set.mem_iInter, Set.mem_preimage]; rfl
  rw [heq]
  exact isClosed_iInter fun α ↦ hE₀.preimage (lp.evalCLM ℂ (fun _ : ι →₀ ℕ ↦ E) 2 α).continuous

/-- Canonical linear isometric equivalence between `HardySpace ι E₀` and `hardySubspace E₀`. -/
noncomputable def hardySubspaceEquiv (E₀ : Submodule ℂ E) :
    HardySpace ι E₀ ≃ₗᵢ[ℂ] hardySubspace (ι := ι) E₀ where
  toFun f :=
    ⟨⟨fun α ↦ (f α : E),
      memℓp_norm_iff.mp (by simpa only [Submodule.norm_coe] using (lp.memℓp f).norm)⟩,
      fun α ↦ (f α).property⟩
  invFun g := ⟨fun α ↦ ⟨g.val α, g.property α⟩, memℓp_norm_iff.mp ((lp.memℓp g.val).norm)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change ‖(⟨fun α ↦ (f α : E), _⟩ : HardySpace ι E)‖ = ‖f‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]; rfl

@[simp]
theorem hardySubspaceEquiv_apply_coe (E₀ : Submodule ℂ E) (f : HardySpace ι E₀) (α : ι →₀ ℕ) :
    ((hardySubspaceEquiv (ι := ι) E₀ f : HardySpace ι E) α : E) = (f α : E) := rfl

@[simp]
theorem hardySubspaceEquiv_symm_apply_coe (E₀ : Submodule ℂ E)
    (g : hardySubspace (ι := ι) E₀) (α : ι →₀ ℕ) :
    ((hardySubspaceEquiv (ι := ι) E₀).symm g α : E) = g.val α := rfl

/-- `hardySubspaceEquiv` intertwines the coordinate shifts on `HardySpace ι E₀` and
`HardySpace ι E`. -/
theorem hardySubspaceEquiv_coordShift (E₀ : Submodule ℂ E) (i : ι) (f : HardySpace ι E₀) :
    (hardySubspaceEquiv (ι := ι) E₀ (coordShift ι E₀ i f) : HardySpace ι E) =
      coordShift ι E i (hardySubspaceEquiv (ι := ι) E₀ f : HardySpace ι E) := by
  ext α; simp only [hardySubspaceEquiv_apply_coe, coordShift_apply_coe]; split_ifs <;> rfl

omit [InnerProductSpace ℂ E] in
private theorem memℓp_indicator_filter (g : HardySpace ι E) (p : (ι →₀ ℕ) → Prop)
    [DecidablePred p] : Memℓp (fun β : ι →₀ ℕ ↦ if p β then g β else 0) 2 :=
  memℓp_gen <| ((lp.memℓp g).summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun _ ↦ by split_ifs <;> simp

/-- Classification of closed joint-reducing subspaces of `(M_{z_i})_{i ∈ ι}`: a closed subspace
`L ⊆ H²(𝔻^ι, E)` reduces every coordinate shift `M_{z_i}` if and only if `L = H²(𝔻^ι, E₀)` for a
closed subspace `E₀ ⊆ E`. -/
theorem isJointReducing_coordShift_iff [CompleteSpace E]
    (L : Submodule ℂ (HardySpace ι E)) (hL : IsClosed (L : Set (HardySpace ι E))) :
    (∀ i, L.IsReducing (coordShift ι E i)) ↔
      ∃ E₀ : Submodule ℂ E, IsClosed (E₀ : Set E) ∧ L = hardySubspace E₀ := by
  have : CompleteSpace L := hL.completeSpace_coe
  constructor
  · intro hred
    have hinv : ∀ i, ∀ f ∈ L, coordShift ι E i f ∈ L := fun i _ hf ↦
      (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (hred i)).1 hf
    have hadj : ∀ i, ∀ f ∈ L, ((coordShift ι E i)†) f ∈ L := fun i _ hf ↦
      (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (hred i)).2 hf
    have hmono_inv : ∀ α : ι →₀ ℕ, ∀ f ∈ L, monomialShift ι E α f ∈ L := fun α ↦ by
      induction α using Finsupp.induction_linear with
      | zero => intro f hf; simpa using hf
      | add _ _ ih₁ ih₂ => intro f hf; rw [monomialShift_add]; exact ih₁ _ (ih₂ _ hf)
      | single i n =>
        intro f hf; rw [monomialShift_single_pow]
        induction n with
        | zero => simpa using hf
        | succ _ ihn => rw [pow_succ']; exact hinv i _ ihn
    have hmono_adj : ∀ α : ι →₀ ℕ, ∀ f ∈ L, ((monomialShift ι E α)†) f ∈ L := fun α ↦ by
      induction α using Finsupp.induction_linear with
      | zero =>
        intro f hf
        rw [monomialShift_zero, ← ContinuousLinearMap.one_def,
          ← ContinuousLinearMap.star_eq_adjoint, star_one]; exact hf
      | add _ _ ih₁ ih₂ =>
        intro f hf; rw [monomialShift_add, ContinuousLinearMap.adjoint_comp]; exact ih₂ _ (ih₁ _ hf)
      | single i n =>
        intro f hf
        rw [monomialShift_single_pow, ← ContinuousLinearMap.star_eq_adjoint, star_pow,
          ContinuousLinearMap.star_eq_adjoint]
        induction n with
        | zero => simpa using hf
        | succ _ ihn => rw [pow_succ']; exact hadj i _ ihn
    refine ⟨L.comap (constVecCLM ι E).toLinearMap, hL.preimage (constVecCLM ι E).continuous, ?_⟩
    have hconst_mem : ∀ f ∈ L, ∀ α : ι →₀ ℕ, constVec ι (f α) ∈ L := fun f hf α ↦ by
      let g : HardySpace ι E := ((monomialShift ι E α)†) f
      have hg : g ∈ L := hmono_adj α f hf
      suffices constVec ι (g 0) ∈ L by simpa [g] using this
      classical
      let trunc : Finset ι → HardySpace ι E := fun s ↦
        ⟨fun β ↦ if ∀ i ∈ s, β i = 0 then g β else 0,
          memℓp_indicator_filter g (fun β ↦ ∀ i ∈ s, β i = 0)⟩
      have hstep : ∀ s : Finset ι, trunc s ∈ L := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => convert hg; ext β; simp [trunc]
        | insert i s _ ih =>
          convert L.sub_mem ih (hinv i _ (hadj i _ ih)) using 1; ext β
          simp only [FunLike.coe_sub, Pi.sub_apply, coordShift_apply_coe,
            coordShift_adjoint_apply_coe]
          by_cases hbi : 1 ≤ β i
          · simp [trunc, hbi, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hbi),
              show β i ≠ 0 by omega]
          · simp [trunc, show β i = 0 by omega]
      refine hL.mem_of_tendsto (f := trunc) (b := Filter.atTop) (x := constVec ι (g 0)) ?_
        (Filter.Eventually.of_forall hstep)
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨t, ht⟩ := exists_finset_tail_lt g hε
      refine ⟨t.biUnion Finsupp.support, fun s hs ↦ ?_⟩
      rw [dist_eq_norm]
      set v : HardySpace ι E := trunc s - constVec ι (g 0)
      have hv_apply : ∀ β, v β = (if ∀ i ∈ s, β i = 0 then g β else 0) - constVec ι (g 0) β :=
        fun _ ↦ rfl
      have hv_zero : ∀ β ∈ t, v β = 0 := fun β hβt ↦ by
        rw [hv_apply]; by_cases h0 : β = 0
        · subst h0; simp
        · obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
            by_contra hall; push Not at hall; exact h0 (Finsupp.ext hall)
          have hnot : ¬ ∀ j ∈ s, β j = 0 := fun h ↦
            hi (h i (hs (Finset.mem_biUnion.mpr ⟨β, hβt, Finsupp.mem_support_iff.mpr hi⟩)))
          simp [h0, hnot]
      have hv_norm : ∀ β, ‖v β‖ ≤ ‖g β‖ := fun β ↦ by
        rw [hv_apply]; by_cases h0 : β = 0
        · subst h0; simp
        · simp only [constVec_apply, h0, ↓reduceIte, sub_zero]; split_ifs <;> simp
      have hnorm_v_sq := norm_sq_le_sub_finset_of_disjoint_support hv_zero hv_norm
      nlinarith [norm_nonneg v]
    ext f
    exact ⟨fun hf α ↦ hconst_mem f hf α, fun hf ↦
      hL.mem_of_tendsto (hasSum_monomialVec f) (Filter.Eventually.of_forall fun _ ↦
        Submodule.sum_mem L fun α _ ↦ by simpa [constVec_def] using hmono_inv α _ (hf α))⟩
  · rintro ⟨E₀, hE₀, rfl⟩ i
    have : CompleteSpace (hardySubspace (ι := ι) E₀) :=
      (isClosed_hardySubspace hE₀).completeSpace_coe
    rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
    refine ⟨fun f hf α ↦ ?_, fun f hf α ↦ ?_⟩
    · change coordShift ι E i f α ∈ E₀; rw [coordShift_apply_coe]
      split_ifs; exacts [hf _, E₀.zero_mem]
    · change (((coordShift ι E i)†) f) α ∈ E₀; rw [coordShift_adjoint_apply_coe]; exact hf _

end ReducingSubspaces

/-! ### Section 4: Multidisk domain and holomorphic point evaluation -/

section Multidisk

variable {ι : Type*}

/-- The ambient `ℓ²(ι, ℂ)` Hilbert space containing the `ℓ²`-multidisk `𝔻^ι`. -/
noncomputable abbrev MultidiskAmbient (ι : Type*) := lp (fun _ : ι ↦ ℂ) 2

/-- The open `ℓ²`-multidisk `𝔻^ι = {z ∈ ℓ²(ι, ℂ) | ∀ i, ‖z i‖ < 1}`. -/
def multidisk (ι : Type*) : Set (MultidiskAmbient ι) :=
  {z | ∀ i, ‖z i‖ < 1}

theorem mem_multidisk_iff {z : MultidiskAmbient ι} :
    z ∈ multidisk ι ↔ ∀ i, ‖z i‖ < 1 :=
  Iff.rfl

theorem zero_mem_multidisk : (0 : MultidiskAmbient ι) ∈ multidisk ι := fun _ ↦ by simp

/-- Monomial evaluation `z^α = ∏_{i ∈ supp α} (z i)^(α i)` at `z : MultidiskAmbient ι`. -/
noncomputable def monomialEval (z : MultidiskAmbient ι) (α : ι →₀ ℕ) : ℂ :=
  ∏ i ∈ α.support, (z i) ^ (α i)

theorem monomialEval_def (z : MultidiskAmbient ι) (α : ι →₀ ℕ) :
    monomialEval z α = ∏ i ∈ α.support, (z i) ^ (α i) :=
  rfl

@[simp]
theorem monomialEval_zero (z : MultidiskAmbient ι) : monomialEval z 0 = 1 := by
  simp [monomialEval]

@[simp]
theorem monomialEval_single (z : MultidiskAmbient ι) (i : ι) (n : ℕ) :
    monomialEval z (Finsupp.single i n) = (z i) ^ n := by
  classical
  by_cases hn : n = 0
  · subst hn; simp
  · rw [monomialEval_def, Finsupp.support_single i hn, Finset.prod_singleton,
      Finsupp.single_eq_same]

theorem monomialEval_add (z : MultidiskAmbient ι) (α β : ι →₀ ℕ) :
    monomialEval z (α + β) = monomialEval z α * monomialEval z β := by
  classical
  have hprod : ∀ (γ : ι →₀ ℕ) (s : Finset ι), γ.support ⊆ s →
      monomialEval z γ = ∏ i ∈ s, (z i) ^ (γ i) := fun γ s hs ↦ by
    rw [monomialEval_def]
    exact Finset.prod_subset hs fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  let s : Finset ι := α.support ∪ β.support
  rw [hprod (α + β) s (Finsupp.support_add), hprod α s Finset.subset_union_left,
    hprod β s Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [add_apply, pow_add]

theorem norm_monomialEval (z : MultidiskAmbient ι) (α : ι →₀ ℕ) :
    ‖monomialEval z α‖ = ∏ i ∈ α.support, ‖z i‖ ^ (α i) := by
  rw [monomialEval_def, norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ norm_pow _ _

private theorem summable_and_tsum_prod_monomial_le {a : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i < 1) (hasum : Summable a) {s₀ : Finset ι} (hs₀ : ∀ i ∉ s₀, a i ≤ 1 / 2) :
    Summable (fun α : ι →₀ ℕ ↦ ∏ i ∈ α.support, (a i) ^ (α i)) ∧
      ∑' α : ι →₀ ℕ, ∏ i ∈ α.support, (a i) ^ (α i) ≤
        (∏ i ∈ s₀, (1 - a i)⁻¹) * Real.exp (2 * ∑' i, a i) := by
  classical
  let C : ℝ := (∏ i ∈ s₀, (1 - a i)⁻¹) * Real.exp (2 * ∑' i, a i)
  have hfin : ∀ u : Finset (ι →₀ ℕ), ∑ α ∈ u, ∏ i ∈ α.support, (a i) ^ (α i) ≤ C := by
    intro u
    let S : Finset ι := s₀ ∪ u.biUnion Finsupp.support
    have hS_sub : ∀ α ∈ u, α.support ⊆ S := fun α hα ↦
      (Finset.subset_biUnion_of_mem Finsupp.support hα).trans Finset.subset_union_right
    let N : ℕ := u.sup (fun α : ι →₀ ℕ ↦ S.sup (fun i ↦ α i))
    have hgeom : ∀ i ∈ S, ∑ k ∈ Finset.range (N + 1), (a i) ^ k ≤ (1 - a i)⁻¹ := fun i _ ↦ by
      rw [← tsum_geometric_of_lt_one (ha0 i) (ha1 i)]
      exact (summable_geometric_of_lt_one (ha0 i) (ha1 i)).sum_le_tsum _
        fun k _ ↦ pow_nonneg (ha0 i) k
    have hprod_ge : ∑ α ∈ u, ∏ i ∈ α.support, (a i) ^ (α i) ≤ ∏ i ∈ S, (1 - a i)⁻¹ := by
      refine le_trans ?_
        (Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ pow_nonneg (ha0 i) k) hgeom)
      rw [Finset.prod_sum]
      let emb : (ι →₀ ℕ) → (i : ι) → i ∈ S → ℕ := fun α i _ ↦ α i
      have hinj : Set.InjOn emb u := fun α hα β hβ heq ↦ by
        ext i; by_cases hi : i ∈ S
        · exact congrFun (congrFun heq i) hi
        · rw [Finsupp.notMem_support_iff.mp fun h ↦ hi (hS_sub α hα h),
            Finsupp.notMem_support_iff.mp fun h ↦ hi (hS_sub β hβ h)]
      have himg : u.image emb ⊆ S.pi (fun _ ↦ Finset.range (N + 1)) := fun f hf ↦ by
        rcases Finset.mem_image.mp hf with ⟨α, hα, rfl⟩
        rw [Finset.mem_pi]; intro i hi; rw [Finset.mem_range]
        have h1 : emb α i hi ≤ S.sup (fun j ↦ α j) := Finset.le_sup (f := fun j ↦ α j) hi
        have h2 : S.sup (fun j ↦ α j) ≤ N :=
          Finset.le_sup (f := fun β : ι →₀ ℕ ↦ S.sup (fun j ↦ β j)) hα
        omega
      calc ∑ α ∈ u, ∏ i ∈ α.support, (a i) ^ (α i)
          = ∑ α ∈ u, ∏ i ∈ S.attach, (a i.val) ^ (emb α i.val i.property) :=
            Finset.sum_congr rfl fun α hα ↦ by
              rw [Finset.prod_attach S (fun i ↦ (a i) ^ (α i))]
              exact Finset.prod_subset (hS_sub α hα) fun i _ hi ↦ by
                rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        _ = ∑ f ∈ u.image emb, ∏ i ∈ S.attach, (a i.val) ^ (f i.val i.property) := by
            rw [Finset.sum_image (fun α hα β hβ h ↦ hinj hα hβ h)]
        _ ≤ ∑ f ∈ S.pi (fun _ ↦ Finset.range (N +
          1)), ∏ i ∈ S.attach, (a i.val) ^ (f i.val i.property) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦
              Finset.prod_nonneg fun i _ ↦ pow_nonneg (ha0 i.val) _
    refine hprod_ge.trans ?_
    rw [show ∏ i ∈ S, (1 - a i)⁻¹ = (∏ i ∈ s₀, (1 - a i)⁻¹) * (∏ i ∈ S \ s₀, (1 - a i)⁻¹) by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset Finset.subset_union_left]]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (sub_pos.mpr (ha1 i)).le)
    have hstep : ∀ i ∈ S \ s₀, (1 - a i)⁻¹ ≤ Real.exp (2 * a i) := fun i hi ↦ by
      have hle := hs₀ i (Finset.mem_sdiff.mp hi).2
      have hpos : 0 < 1 - a i := sub_pos.mpr (ha1 i)
      rw [inv_le_iff_one_le_mul₀' hpos]
      exact (by nlinarith [ha0 i] : 1 ≤ (1 - a i) * (2 * a i + 1)).trans
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * a i)) hpos.le)
    calc ∏ i ∈ S \ s₀, (1 - a i)⁻¹
        ≤ ∏ i ∈ S \ s₀, Real.exp (2 * a i) :=
          Finset.prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (sub_pos.mpr (ha1 i)).le) hstep
      _ = Real.exp (2 * ∑ i ∈ S \ s₀, a i) := by rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (2 * ∑' i, a i) := by gcongr; exact hasum.sum_le_tsum _ fun i _ ↦ ha0 i
  have hsumm := summable_of_sum_le (fun _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (ha0 i) _) hfin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin⟩

private theorem norm_monomialEval_sq (z : MultidiskAmbient ι) (α : ι →₀ ℕ) :
    ‖monomialEval z α‖ ^ 2 = ∏ i ∈ α.support, (‖z i‖ ^ 2) ^ (α i) := by
  rw [norm_monomialEval, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]

/-- For `z ∈ multidisk ι`, the squared norms `‖z^α‖²` are summable over all multi-indices `α`. -/
theorem summable_norm_monomialEval_sq {z : MultidiskAmbient ι} (hz : z ∈ multidisk ι) :
    Summable (fun α : ι →₀ ℕ ↦ ‖monomialEval z α‖ ^ 2) := by
  classical
  have hasum : Summable (fun i : ι ↦ ‖z i‖ ^ 2) := by
    simpa using (lp.memℓp z).summable (by norm_num)
  obtain ⟨s₀, hs₀⟩ :=
    exists_finset_tail_lt_of_hasSum (fun _ ↦ sq_nonneg _) hasum.hasSum (ε := 1 / 2) (by norm_num)
  have htail : ∀ i ∉ s₀, ‖z i‖ ^ 2 ≤ 1 / 2 := fun i hi ↦ by
    have hle := hasum.sum_le_tsum (insert i s₀) fun _ _ ↦ sq_nonneg _
    rw [Finset.sum_insert hi] at hle; linarith
  simp_rw [norm_monomialEval_sq]
  exact (summable_and_tsum_prod_monomial_le (fun _ ↦ sq_nonneg _)
    (fun i ↦ by nlinarith [hz i, norm_nonneg (z i)]) hasum htail).1

private theorem tsum_norm_monomialEval_sq_le {z : MultidiskAmbient ι} (hz : z ∈ multidisk ι)
    {s₀ : Finset ι} (hs₀ : ∀ i ∉ s₀, ‖z i‖ ^ 2 ≤ 1 / 2) :
    ∑' α : ι →₀ ℕ, ‖monomialEval z α‖ ^ 2 ≤
      (∏ i ∈ s₀, (1 - ‖z i‖ ^ 2)⁻¹) * Real.exp (2 * ‖z‖ ^ 2) := by
  have hsum_z : HasSum (fun i : ι ↦ ‖z i‖ ^ 2) (‖z‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) z
  simp_rw [norm_monomialEval_sq]
  simpa only [hsum_z.tsum_eq] using
    (summable_and_tsum_prod_monomial_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by nlinarith [hz i, norm_nonneg (z i)]) hsum_z.summable hs₀).2

private theorem exists_ball_uniform_szego_bound {z : MultidiskAmbient ι} (hz : z ∈ multidisk ι) :
    ∃ r > 0, (∀ i, ‖z i‖ + 2 * r < 1) ∧ Metric.closedBall z (2 * r) ⊆ multidisk ι ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Metric.closedBall z (2 * r),
        ∑' α : ι →₀ ℕ, ‖monomialEval w α‖ ^ 2 ≤ C := by
  classical
  have hsum_z : HasSum (fun i : ι ↦ ‖z i‖ ^ 2) (‖z‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) z
  obtain ⟨s₀, hs₀⟩ :=
    exists_finset_tail_lt_of_hasSum (fun _ ↦ sq_nonneg _) hsum_z (ε := 1 / 16) (by norm_num)
  have htail : ∀ i ∉ s₀, ‖z i‖ < 1 / 4 := fun i hi ↦ by
    have hle := hsum_z.summable.sum_le_tsum (insert i s₀) fun _ _ ↦ sq_nonneg _
    rw [Finset.sum_insert hi, hsum_z.tsum_eq] at hle; nlinarith [norm_nonneg (z i)]
  have hr_ex : ∀ t : Finset ι,
      ∃ r : ℝ, 0 < r ∧ 2 * r ≤ 1 / 4 ∧ ∀ i ∈ t, 2 * r ≤ (1 - ‖z i‖) / 2 := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact ⟨1 / 8, by norm_num, by norm_num, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert j t _ ih =>
      obtain ⟨r, hr0, _, hrt⟩ := ih
      refine ⟨min r ((1 - ‖z j‖) / 4), lt_min hr0 (by linarith [hz j]),
        by linarith [min_le_left r ((1 - ‖z j‖) / 4)], fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hit
      · linarith [min_le_right r ((1 - ‖z i‖) / 4)]
      · linarith [min_le_left r ((1 - ‖z j‖) / 4), hrt i hit]
  obtain ⟨r, hr0, hr1, hrs⟩ := hr_ex s₀
  have hzr : ∀ i, ‖z i‖ + 2 * r < 1 := fun i ↦ by
    by_cases hi : i ∈ s₀
    · linarith [hrs i hi, hz i]
    · linarith [htail i hi]
  have hball : ∀ w ∈ Metric.closedBall z (2 * r),
      (∀ i, ‖w i‖ < 1) ∧ (∀ i ∉ s₀, ‖w i‖ ^ 2 ≤ 1 / 2) ∧
        (∀ i ∈ s₀, ‖w i‖ ≤ (1 + ‖z i‖) / 2) ∧ ‖w‖ ≤ ‖z‖ + 2 * r := fun w hw ↦ by
    have hwz : ‖w - z‖ ≤ 2 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hcoord : ∀ i, ‖w i‖ ≤ ‖z i‖ + 2 * r := fun i ↦ by
      have h1 : ‖w i - z i‖ ≤ 2 * r := (lp.norm_apply_le_norm (by norm_num) (w - z) i).trans hwz
      have h2 := norm_add_le (w i - z i) (z i); rw [sub_add_cancel] at h2; linarith
    refine ⟨fun i ↦ (hcoord i).trans_lt (hzr i), fun i hi ↦ by
        have : ‖w i‖ ≤ 1 / 2 := by linarith [hcoord i, htail i hi]
        nlinarith [norm_nonneg (w i)],
      fun i hi ↦ by linarith [hcoord i, hrs i hi],
      by have := norm_add_le (w - z) z; rw [sub_add_cancel] at this; linarith⟩
  let C : ℝ := (∏ i ∈ s₀, (1 - ((1 + ‖z i‖) / 2) ^ 2)⁻¹) * Real.exp (2 * (‖z‖ + 2 * r) ^ 2)
  have hprod_nn : 0 ≤ ∏ i ∈ s₀, (1 - ((1 + ‖z i‖) / 2) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (by nlinarith [hz i, norm_nonneg (z i)])
  refine ⟨r, hr0, hzr, fun w hw ↦ (hball w hw).1, C, mul_nonneg hprod_nn (Real.exp_pos _).le,
    fun w hw ↦ ?_⟩
  obtain ⟨hw_md, hw_tail, hw_s0, hw_norm⟩ := hball w hw
  refine (tsum_norm_monomialEval_sq_le hw_md hw_tail).trans
    (mul_le_mul ?_ (by gcongr) (Real.exp_pos _).le hprod_nn)
  exact Finset.prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (by nlinarith [hw_md i, norm_nonneg (w i)]))
    fun i hi ↦ inv_anti₀ (by nlinarith [hz i, norm_nonneg (z i)])
      (by nlinarith [hw_s0 i hi, norm_nonneg (w i), norm_nonneg (z i)])

/-- The `ℓ²`-multidisk is open in `MultidiskAmbient ι`. -/
theorem isOpen_multidisk : IsOpen (multidisk ι) :=
  Metric.isOpen_iff.mpr fun _ hz ↦
    let ⟨r, hr0, _, hball, _⟩ := exists_ball_uniform_szego_bound hz
    ⟨2 * r, by linarith, Metric.ball_subset_closedBall.trans hball⟩

section EvalAt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem lp2_norm_sq_eq {κ : Type*} (u : lp (fun _ : κ ↦ ℝ) 2) :
    ‖u‖ = Real.sqrt (∑' k : κ, ‖u k‖ ^ 2) := by
  have heq : ∑' k : κ, ‖u k‖ ^ 2 = ‖u‖ ^ 2 := by
    simpa using (lp.hasSum_norm (p := 2) (by norm_num) u).tsum_eq
  rw [heq, Real.sqrt_sq (norm_nonneg u)]

private theorem norm_tsum_smul_le {κ : Type*} {a : κ → ℂ} {b : κ → E}
    (ha : Summable fun k ↦ ‖a k‖ ^ 2) (hb : Summable fun k ↦ ‖b k‖ ^ 2) :
    ‖∑' k, a k • b k‖ ≤ Real.sqrt (∑' k, ‖a k‖ ^ 2) * Real.sqrt (∑' k, ‖b k‖ ^ 2) := by
  have hsn : Summable fun k ↦ ‖a k • b k‖ :=
    ((ha.add hb).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_smul]; nlinarith [sq_nonneg (‖a k‖ - ‖b k‖)]
  let u : lp (fun _ : κ ↦ ℝ) 2 := ⟨fun k ↦ ‖a k‖, memℓp_gen (by simpa using ha)⟩
  let v : lp (fun _ : κ ↦ ℝ) 2 := ⟨fun k ↦ ‖b k‖, memℓp_gen (by simpa using hb)⟩
  have hholder := (lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
    (by rw [Real.holderConjugate_iff]; norm_num) u v).2
  have hu : ‖u‖ = Real.sqrt (∑' k, ‖a k‖ ^ 2) := by
    rw [lp2_norm_sq_eq]; congr 1; exact tsum_congr fun k ↦ by simp [u]
  have hv : ‖v‖ = Real.sqrt (∑' k, ‖b k‖ ^ 2) := by
    rw [lp2_norm_sq_eq]; congr 1; exact tsum_congr fun k ↦ by simp [v]
  have hprod : ∑' k, ‖u k‖ * ‖v k‖ = ∑' k, ‖a k‖ * ‖b k‖ := tsum_congr fun k ↦ by simp [u, v]
  rw [hprod, hu, hv] at hholder
  exact ((norm_tsum_le_tsum_norm hsn).trans (by simp_rw [norm_smul]; rfl)).trans hholder

theorem summable_norm_monomialEval_smul {z : MultidiskAmbient ι} (hz : z ∈ multidisk ι)
    (f : HardySpace ι E) :
    Summable (fun α : ι →₀ ℕ ↦ ‖monomialEval z α • f α‖) := by
  refine (((summable_norm_monomialEval_sq hz).add (hasSum_norm_sq_hardy f).summable).mul_left
    (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ by
    rw [norm_smul]; nlinarith [sq_nonneg (‖monomialEval z α‖ - ‖f α‖)]

variable [CompleteSpace E]

theorem summable_monomialEval_smul {z : MultidiskAmbient ι} (hz : z ∈ multidisk ι)
    (f : HardySpace ι E) :
    Summable (fun α : ι →₀ ℕ ↦ monomialEval z α • f α) :=
  Summable.of_norm (summable_norm_monomialEval_smul hz f)

/-- Continuous linear evaluation operator `f ↦ f(z) = ∑' α, z^α • f_α` at `z ∈ multidisk ι`. -/
noncomputable def evalAt (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι) :
    HardySpace ι E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' α : ι →₀ ℕ, monomialEval z α • f α
      map_add' := fun f g ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, smul_add]
        exact (summable_monomialEval_smul hz f).tsum_add (summable_monomialEval_smul hz g)
      map_smul' := fun c f ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
          smul_comm (monomialEval z _) c]
        exact (summable_monomialEval_smul hz f).tsum_const_smul c }
    (Real.sqrt (∑' α : ι →₀ ℕ, ‖monomialEval z α‖ ^ 2))
    fun f ↦ by
      change ‖∑' α : ι →₀ ℕ, monomialEval z α • f α‖ ≤ _
      have hf := (hasSum_norm_sq_hardy f).tsum_eq
      simpa only [hf, Real.sqrt_sq (norm_nonneg f)] using
        norm_tsum_smul_le (summable_norm_monomialEval_sq hz) (hasSum_norm_sq_hardy f).summable

theorem evalAt_def (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι) (f : HardySpace ι E) :
    evalAt z hz f = ∑' α : ι →₀ ℕ, monomialEval z α • f α :=
  rfl

theorem norm_evalAt_le (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι) :
    ‖evalAt (E := E) z hz‖ ≤ Real.sqrt (∑' α : ι →₀ ℕ, ‖monomialEval z α‖ ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

@[simp]
theorem evalAt_monomialVec (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι)
    (α : ι →₀ ℕ) (e : E) :
    evalAt z hz (monomialVec ι α e) = monomialEval z α • e := by
  rw [evalAt_def, tsum_eq_single α]
  · simp
  · intro β hβ; simp [hβ]

@[simp]
theorem evalAt_constVec (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι) (e : E) :
    evalAt z hz (constVec ι e) = e := by
  rw [constVec_def, evalAt_monomialVec, monomialEval_zero, one_smul]

theorem evalAt_monomialShift (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι)
    (α : ι →₀ ℕ) (f : HardySpace ι E) :
    evalAt z hz (monomialShift ι E α f) = monomialEval z α • evalAt z hz f := by
  have hclm : evalAt z hz ∘L monomialShift ι E α = monomialEval z α • evalAt z hz :=
    ContinuousLinearMap.ext_on dense_span_monomialVec <| by
      rintro _ ⟨β, e, rfl⟩; simp [monomialEval_add, mul_smul, mul_comm]
  exact congrArg (fun T : HardySpace ι E →L[ℂ] E ↦ T f) hclm

theorem evalAt_coordShift (z : MultidiskAmbient ι) (hz : z ∈ multidisk ι)
    (i : ι) (f : HardySpace ι E) :
    evalAt z hz (coordShift ι E i f) = z i • evalAt z hz f := by
  rw [coordShift_def, evalAt_monomialShift, monomialEval_single, pow_one]

private theorem coeff_eq_zero_of_tsum_pow_smul_eq_zero {c : ℕ → E} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n, ‖c n‖ ≤ M)
    (hzero : ∀ r : ℝ, 0 ≤ r → r < 1 / 2 → ∑' n : ℕ, ((r : ℂ) ^ n) • c n = 0) :
    ∀ n, c n = 0 := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdiv : ∀ r : ℝ, 0 < r → r < 1 / 2 → ‖c n‖ ≤ 2 * M * r := fun r hr0 hr1 ↦ by
      have hs_norm : Summable (fun k : ℕ ↦ ‖((r : ℂ) ^ k) • c k‖) :=
        ((summable_geometric_of_lt_one hr0.le (by linarith)).mul_right M).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun k ↦ by
            rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            exact mul_le_mul_of_nonneg_left (hbound k) (pow_nonneg hr0.le k)
      have hsplit := (Summable.of_norm hs_norm).sum_add_tsum_nat_add (n + 1)
      rw [hzero r hr0.le hr1, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        rw [ih k (Finset.mem_range.mp hk), smul_zero], zero_add] at hsplit
      have hrem : ‖((r : ℂ) ^ n) • c n‖ ≤ r ^ (n + 1) * (M * (1 - r)⁻¹) := by
        rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
        have hs_shift : Summable (fun k : ℕ ↦ ‖((r : ℂ) ^ (k + (n + 1))) • c (k + (n + 1))‖) :=
          hs_norm.comp_injective (add_left_injective (n + 1))
        refine (norm_tsum_le_tsum_norm hs_shift).trans ((hs_shift.tsum_le_tsum (fun k ↦ ?_)
          (((summable_geometric_of_lt_one hr0.le (by linarith)).mul_left M).mul_left
            (r ^ (n + 1)))).trans ?_)
        · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_add]
          have := mul_le_mul_of_nonneg_left (hbound (k + (n + 1))) (pow_nonneg hr0.le (k + (n + 1)))
          rw [pow_add] at this; linarith
        · rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0.le (by linarith)]
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_succ] at hrem
      have hinv : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      exact le_of_mul_le_mul_left (hrem.trans (by
        have h1 : M * (1 - r)⁻¹ ≤ 2 * M := by nlinarith
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r ^ n * r); linarith))
        (pow_pos hr0 n)
    by_contra hne
    have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
    let r : ℝ := min (1 / 4) (‖c n‖ / (4 * (M + 1)))
    have h1 := hdiv r (lt_min (by norm_num) (by positivity))
      ((min_le_left _ _).trans_lt (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left (min_le_right (1 / 4) (‖c n‖ / (4 * (M + 1))))
      (by positivity : 0 ≤ 2 * M)
    have h4 : 2 * M * (‖c n‖ / (4 * (M + 1))) < ‖c n‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith

/-- Uniqueness principle: if `evalAt z hz f = 0` for all `z ∈ multidisk ι`, then `f = 0`. -/
theorem eq_zero_of_forall_evalAt_eq_zero {f : HardySpace ι E}
    (hf : ∀ z (hz : z ∈ multidisk ι), evalAt z hz f = 0) : f = 0 := by
  classical
  suffices hfin : ∀ (S : Finset ι) (f : HardySpace ι E),
      (∀ z (hz : z ∈ multidisk ι), (∀ i ∉ S, z i = 0) → evalAt z hz f = 0) →
      ∀ α : ι →₀ ℕ, α.support ⊆ S → f α = 0 by
    ext α; exact hfin α.support f (fun z hz _ ↦ hf z hz) α Finset.Subset.rfl
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro f hf α hα
    have hα0 : α = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hα)
    subst hα0; have h0 := hf 0 zero_mem_multidisk (fun _ _ ↦ rfl)
    rw [evalAt_def, tsum_eq_single 0] at h0
    · simpa using h0
    · intro β hβ; obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hβ
      have hme : monomialEval (0 : MultidiskAmbient ι) β = 0 := by
        rw [monomialEval_def]
        exact Finset.prod_eq_zero hi (by simp [zero_pow (Finsupp.mem_support_iff.mp hi)])
      simp [hme]
  | insert a t ha ih =>
    intro f hf α hα
    let g : ℕ → HardySpace ι E := fun n ↦
      ⟨fun β ↦ if β a = 0 then (((coordShift ι E a)†) ^ n) f β else 0,
        memℓp_indicator_filter ((((coordShift ι E a)†) ^ n) f) (fun β ↦ β a = 0)⟩
    have hg_apply : ∀ n β, g n β = if β a = 0 then f (β + Finsupp.single a n) else 0 := fun n β ↦ by
      change (if β a = 0 then (((coordShift ι E a)†) ^ n) f β else 0) = _
      simp only [coordShift_adjoint_pow_apply_coe]
    have hg_norm : ∀ n, ‖g n‖ ≤ ‖f‖ := fun n ↦
      (lp.norm_le_of_forall_eq_indicator_comp (f := (((coordShift ι E a)†) ^ n) f)
        (g := id) (s := {β | β a = 0}) (fun _ _ _ _ h ↦ h) fun β ↦ by
          rw [hg_apply]; by_cases h0 : β a = 0 <;>
            simp [Set.indicator, h0, coordShift_adjoint_pow_apply_coe]).trans
      (lp.norm_le_of_forall_eq_indicator_comp (f := f)
        (g := fun β ↦ β + Finsupp.single a n) (s := Set.univ)
        (fun _ _ _ _ h ↦ add_right_cancel h) fun β ↦ by simp [coordShift_adjoint_pow_apply_coe])
    have hg_vanish : ∀ n, ∀ w (hw : w ∈ multidisk ι), (∀ i ∉ t, w i = 0) →
        evalAt w hw (g n) = 0 := fun n w hw hwt ↦ by
      have hwa : w a = 0 := hwt a ha
      refine coeff_eq_zero_of_tsum_pow_smul_eq_zero (M := ‖evalAt (E := E) w hw‖ * ‖f‖)
        (by positivity) (fun k ↦ ((evalAt w hw).le_opNorm (g k)).trans
          (mul_le_mul_of_nonneg_left (hg_norm k) (norm_nonneg _))) (fun r hr0 hr1 ↦ ?_) n
      let z : MultidiskAmbient ι := w + lp.single 2 a (r : ℂ)
      have hz_md : z ∈ multidisk ι := fun i ↦ by
        change ‖w i + lp.single (E := fun _ : ι ↦ ℂ) 2 a (r : ℂ) i‖ < 1
        by_cases hia : i = a
        · subst hia; simp [hwa, abs_of_nonneg hr0]; linarith
        · simp [lp.single_apply, hia, hw i]
      have hz_supp : ∀ i ∉ insert a t, z i = 0 := fun i hi ↦ by
        have hia : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a t)
        change w i + lp.single (E := fun _ : ι ↦ ℂ) 2 a (r : ℂ) i = 0
        simp [lp.single_apply, hia, hwt i (fun h ↦ hi (Finset.mem_insert_of_mem h))]
      rw [← hf z hz_md hz_supp, evalAt_def]
      let e : ℕ × {β : ι →₀ ℕ // β a = 0} ≃ (ι →₀ ℕ) :=
        { toFun := fun p ↦ p.2.val + Finsupp.single a p.1
          invFun := fun γ ↦ (γ a, ⟨γ - Finsupp.single a (γ a), by simp⟩)
          left_inv := fun ⟨k, ⟨β, hβ⟩⟩ ↦ by ext <;> simp [hβ]
          right_inv := fun γ ↦ by
            ext i; by_cases hia : i = a
            · subst hia; simp
            · simp [Finsupp.single_eq_of_ne hia] }
      have hsumm_e : Summable (fun p : ℕ × {β : ι →₀ ℕ // β a = 0} ↦
          monomialEval z (e p) • f (e p)) :=
        (summable_monomialEval_smul hz_md f).comp_injective e.injective
      rw [← Equiv.tsum_eq e (fun γ ↦ monomialEval z γ • f γ),
        hsumm_e.tsum_prod' (fun k ↦ hsumm_e.comp_injective (fun _ _ h ↦ by simpa using h))]
      refine tsum_congr fun k ↦ ?_
      rw [evalAt_def, ← (summable_monomialEval_smul hw (g k)).tsum_const_smul ((r : ℂ) ^ k),
        ← tsum_subtype_eq_of_support_subset (s := {β : ι →₀ ℕ | β a = 0}) fun β hβ ↦ by
          by_contra hne; exact (Function.mem_support.mp hβ)
            (by rw [hg_apply, ite_eq_right (show β a ≠ 0 from hne), smul_zero, smul_zero])]
      refine tsum_congr fun ⟨β, hβ⟩ ↦ ?_
      have hβ0 : β a = 0 := hβ
      have hme : monomialEval z (β + Finsupp.single a k) = (r : ℂ) ^ k * monomialEval w β := by
        rw [monomialEval_add, monomialEval_single, mul_comm]; congr 1
        · change (w a + lp.single (E := fun _ : ι ↦ ℂ) 2 a (r : ℂ) a) ^ k = (r : ℂ) ^ k; simp [hwa]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hia : i ≠ a := fun h ↦ Finsupp.mem_support_iff.mp hi (h ▸ hβ0)
          change (w i + lp.single (E := fun _ : ι ↦ ℂ) 2 a (r : ℂ) i) ^ (β i) = (w i) ^ (β i)
          simp [lp.single_apply, hia]
      rw [hg_apply, ite_eq_left hβ0]; simp only [e, Equiv.coe_fn_mk, hme, mul_smul]
    let β : ι →₀ ℕ := α - Finsupp.single a (α a)
    have hβa : β a = 0 := by simp [β]
    have hβ_supp : β.support ⊆ t := fun i hi ↦ by
      have hiα : i ∈ α.support := Finsupp.mem_support_iff.mpr fun h0 ↦
        Finsupp.mem_support_iff.mp hi (by simp [β, h0])
      rcases Finset.mem_insert.mp (hα hiα) with rfl | hit
      · exact absurd hβa (Finsupp.mem_support_iff.mp hi)
      · exact hit
    have hrec : β + Finsupp.single a (α a) = α := by
      ext i; by_cases hia : i = a
      · subst hia; simp [β]
      · simp [β, Finsupp.single_eq_of_ne hia]
    have h0 := ih (g (α a)) (hg_vanish (α a)) β hβ_supp
    rw [hg_apply] at h0; simpa [hβa, hrec] using h0

private theorem differentiable_finset_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {κ : Type*} (s : Finset κ) (f : κ → X → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableOn_evalAt_line {z h : MultidiskAmbient ι} {r : ℝ} (hr0 : 0 < r)
    (hzr : ∀ i, ‖z i‖ + 2 * r < 1) (hball : Metric.closedBall z (2 * r) ⊆ multidisk ι)
    (hh : ‖h‖ ≤ r) :
    DifferentiableOn ℂ
      (fun ζ : ℂ ↦ @dite _ (z + ζ • h ∈ multidisk ι) (Classical.propDecidable _)
        (fun hzζ ↦ evalAt (E := E) (z + ζ • h) hzζ) (fun _ ↦ 0))
      (Metric.ball (0 : ℂ) (3 / 2)) := by
  classical
  have hu_mem : Memℓp (fun i : ι ↦ ((‖z i‖ + (3 / 2 : ℝ) * ‖h i‖ : ℝ) : ℂ)) 2 :=
    memℓp_gen <| (((lp.memℓp z).norm.add (((lp.memℓp h).norm).const_smul (3 / 2 : ℝ))).summable
      (by norm_num)).congr fun i ↦ by
        change ‖‖z i‖ + (3 / 2 : ℝ) * ‖h i‖‖ ^ (2 : ℝ) =
          ‖((‖z i‖ + (3 / 2 : ℝ) * ‖h i‖ : ℝ) : ℂ)‖ ^ (2 : ℝ)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let u : MultidiskAmbient ι := ⟨fun i ↦ ((‖z i‖ + (3 / 2 : ℝ) * ‖h i‖ : ℝ) : ℂ), hu_mem⟩
  have hu_md : u ∈ multidisk ι := fun i ↦ by
    change ‖((‖z i‖ + (3 / 2 : ℝ) * ‖h i‖ : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hhi : ‖h i‖ ≤ r := (lp.norm_apply_le_norm (by norm_num) h i).trans hh
    linarith [hzr i, norm_nonneg (h i)]
  have hdom : ∀ ζ ∈ Metric.ball (0 : ℂ) (3 / 2), ∀ α : ι →₀ ℕ,
      ‖monomialEval (z + ζ • h) α‖ ≤ ‖monomialEval u α‖ := fun ζ hζ α ↦ by
    rw [norm_monomialEval, norm_monomialEval]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hζ_le : ‖ζ‖ ≤ 3 / 2 := (by simpa [Metric.mem_ball] using hζ : ‖ζ‖ < 3 / 2).le
    gcongr
    calc ‖(z + ζ • h) i‖ = ‖z i + ζ * h i‖ := rfl
      _ ≤ ‖z i‖ + ‖ζ‖ * ‖h i‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ‖z i‖ + (3 / 2 : ℝ) * ‖h i‖ := by gcongr
      _ = ‖u i‖ := by
          change _ = ‖((‖z i‖ + (3 / 2 : ℝ) * ‖h i‖ : ℝ) : ℂ)‖
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let T : (ι →₀ ℕ) → ℂ → (HardySpace ι E →L[ℂ] E) := fun α ζ ↦
    monomialEval (z + ζ • h) α • lp.evalCLM ℂ (fun _ : ι →₀ ℕ ↦ E) 2 α
  have hT_diff : ∀ α, Differentiable ℂ (T α) := fun α ↦
    (differentiable_finset_prod α.support (fun i ζ ↦ (z i + ζ * h i) ^ (α i)) fun i _ ↦
      ((differentiable_const (z i)).add (differentiable_id.mul_const (h i))).pow (α i)).smul
      (differentiable_const _)
  have htend_unif : TendstoUniformlyOn
      (fun t : Finset (ι →₀ ℕ) ↦ fun ζ ↦ ∑ α ∈ t, T α ζ)
      (fun ζ ↦ @dite _ (z + ζ • h ∈ multidisk ι) (Classical.propDecidable _)
        (fun hzζ ↦ evalAt (E := E) (z + ζ • h) hzζ) (fun _ ↦ 0))
      Filter.atTop (Metric.ball (0 : ℂ) (3 / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨t₀, ht₀⟩ := exists_finset_tail_lt_of_hasSum (fun _ ↦ sq_nonneg _)
      (summable_norm_monomialEval_sq hu_md).hasSum (sq_pos_of_pos hε)
    rw [Filter.eventually_atTop]; refine ⟨t₀, fun t ht ζ hζ ↦ ?_⟩
    have hζ_le : ‖ζ‖ ≤ 3 / 2 := (by simpa [Metric.mem_ball] using hζ : ‖ζ‖ < 3 / 2).le
    have hzζ : z + ζ • h ∈ multidisk ι := hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      nlinarith [norm_nonneg h])
    rw [dite_eq_left hzζ, dist_eq_norm]
    have htail_u : (∑' α : ι →₀ ℕ, ‖monomialEval u α‖ ^ 2) -
        ∑ α ∈ t, ‖monomialEval u α‖ ^ 2 < ε ^ 2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun α ↦ ‖monomialEval u α‖ ^ 2) ht
        fun _ _ _ ↦ sq_nonneg _
      linarith
    refine (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_).trans_lt
      ((Real.sqrt_lt' hε).mpr htail_u)
    rw [sub_apply, sum_apply, evalAt_def]
    let tc : Set (ι →₀ ℕ) := (t : Set (ι →₀ ℕ))ᶜ
    have hsub_eq : (∑' α : ι →₀ ℕ, monomialEval (z + ζ • h) α • f α) - ∑ α ∈ t, (T α ζ) f =
        ∑' α : tc, monomialEval (z + ζ • h) α.val • f α.val := by
      have hT_eq : ∑ α ∈ t, (T α ζ) f = ∑ α ∈ t, monomialEval (z + ζ • h) α • f α :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hT_eq, ← (summable_monomialEval_smul hzζ f).sum_add_tsum_compl (s := t),
        add_sub_cancel_left]
    rw [hsub_eq]
    have hz_c : Summable (fun α : tc ↦ ‖monomialEval (z + ζ • h) α.val‖ ^ 2) :=
      (summable_norm_monomialEval_sq hzζ).comp_injective Subtype.val_injective
    have hf_c : Summable (fun α : tc ↦ ‖f α.val‖ ^ 2) :=
      (hasSum_norm_sq_hardy f).summable.comp_injective Subtype.val_injective
    refine (norm_tsum_smul_le hz_c hf_c).trans
      (mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hu_c : Summable (fun α : tc ↦ ‖monomialEval u α.val‖ ^ 2) :=
        (summable_norm_monomialEval_sq hu_md).comp_injective Subtype.val_injective
      have hcomp := eq_sub_of_add_eq'
        ((summable_norm_monomialEval_sq hu_md).sum_add_tsum_compl (s := t))
      have hpt : ∀ α : tc, ‖monomialEval (z + ζ • h) α.val‖ ^ 2 ≤ ‖monomialEval u α.val‖ ^ 2 :=
        fun α ↦ pow_le_pow_left₀ (norm_nonneg _) (hdom ζ hζ α.val) 2
      exact (Summable.tsum_le_tsum hpt hz_c hu_c).trans_eq hcomp
    · rw [← Real.sqrt_sq (norm_nonneg f), ← (hasSum_norm_sq_hardy f).tsum_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [← (hasSum_norm_sq_hardy f).summable.sum_add_tsum_compl (s := t)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact htend_unif.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall fun t ↦
      (Differentiable.fun_sum fun α _ ↦ hT_diff α).differentiableOn) Metric.isOpen_ball

/-- Fréchet differentiability of the point evaluation operator `z ↦ evalAt z` on `multidisk ι`. -/
theorem differentiableOn_evalAt :
    DifferentiableOn ℂ
      (fun z : MultidiskAmbient ι ↦
        @dite _ (z ∈ multidisk ι) (Classical.propDecidable _)
          (fun h ↦ evalAt (E := E) z h) (fun _ ↦ 0))
      (multidisk ι) := by
  classical
  set F : MultidiskAmbient ι → (HardySpace ι E →L[ℂ] E) :=
    fun z ↦ @dite _ (z ∈ multidisk ι) (Classical.propDecidable _)
      (fun h ↦ evalAt (E := E) z h) (fun _ ↦ 0)
  intro z hz
  obtain ⟨r, hr0, hzr, hball, C, _, hszego⟩ := exists_ball_uniform_szego_bound hz
  have hF_bound : ∀ w ∈ Metric.closedBall z (2 * r), ‖F w‖ ≤ Real.sqrt C := fun w hw ↦ by
    have hwm := hball hw; simp only [F, dite_eq_left hwm]
    exact (norm_evalAt_le w hwm).trans (Real.sqrt_le_sqrt (hszego w hw))
  have hdiff_ball : ∀ (h : MultidiskAmbient ι) (R : ℝ), 0 < R → R * ‖h‖ ≤ r →
      DifferentiableOn ℂ (fun ζ : ℂ ↦ F (z + ζ • h)) (Metric.ball 0 (3 * R / 2)) :=
    fun h R hR0 hRh ↦ by
    have hscale := differentiableOn_evalAt_line (E := E) hr0 hzr hball (h := (R : ℂ) • h)
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR0.le]; exact hRh)
    have hcomp : (fun ζ : ℂ ↦ F (z + ζ • h)) =
        (fun ξ : ℂ ↦ F (z + ξ • ((R : ℂ) • h))) ∘ (fun ζ ↦ ((R : ℂ)⁻¹) * ζ) := by
      ext ζ; simp only [Function.comp_apply, smul_smul]; congr 2
      field_simp [Complex.ofReal_ne_zero.mpr hR0.ne']
    rw [hcomp]
    refine hscale.comp ((differentiable_const _).mul differentiable_id).differentiableOn
      fun ζ hζ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hR0.le, inv_mul_lt_iff₀ hR0]
    have hζ' : ‖ζ‖ < 3 * R / 2 := by simpa [Metric.mem_ball] using hζ
    linarith
  have hdiff_at0 : ∀ h : MultidiskAmbient ι, DifferentiableAt ℂ (fun ζ : ℂ ↦ F (z + ζ • h)) 0 :=
    fun h ↦ by
    by_cases hh0 : h = 0
    · subst hh0; simp only [smul_zero, add_zero]; exact differentiableAt_const _
    have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    exact (hdiff_ball h (r / ‖h‖) (div_pos hr0 hhn)
      (by rw [div_mul_cancel₀ _ hhn.ne'])).differentiableAt (Metric.ball_mem_nhds 0 (by positivity))
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm_2piI : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hderiv_eq_cauchy : ∀ (h : MultidiskAmbient ι) (R : ℝ), 0 < R → R * ‖h‖ ≤ r →
      deriv (fun ζ : ℂ ↦ F (z + ζ • h)) 0 =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), (ζ ^ 2)⁻¹ • F (z + ζ • h) :=
    fun h R hR0 hRh ↦ by
    have hdiff_R : DifferentiableOn ℂ (fun ζ : ℂ ↦ F (z + ζ • h)) (Metric.closedBall 0 R) :=
      (hdiff_ball h R hR0 hRh).mono (Metric.closedBall_subset_ball (by linarith))
    have hcauchy : (2 * Real.pi * Complex.I : ℂ) • deriv (fun ζ : ℂ ↦ F (z + ζ • h)) 0 =
        ∮ ζ in C(0, R), (ζ ^ 2)⁻¹ • F (z + ζ • h) := by
      simpa [sub_zero] using (hdiff_R.deriv_eq_smul_circleIntegral hR0).symm
    rw [← hcauchy, inv_smul_smul₀ h2piI_ne]
  have hrem_bound : ∀ h : MultidiskAmbient ι, ‖h‖ ≤ r / 2 →
      ‖F (z + h) - F z - deriv (fun ζ : ℂ ↦ F (z + ζ • h)) 0‖ ≤
        (2 * Real.sqrt C / r ^ 2) * ‖h‖ ^ 2 := fun h hh ↦ by
    by_cases hh0 : h = 0
    · subst hh0; simp [deriv_const]
    have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let R : ℝ := r / ‖h‖
    have hR2 : 2 ≤ R := by dsimp only [R]; rw [le_div_iff₀ hhn]; linarith
    have hR0 : 0 < R := by linarith
    have hRh : R * ‖h‖ ≤ r := by dsimp only [R]; rw [div_mul_cancel₀ _ hhn.ne']
    have hdiff_R : DifferentiableOn ℂ (fun ζ : ℂ ↦ F (z + ζ • h)) (Metric.closedBall 0 R) :=
      (hdiff_ball h R hR0 hRh).mono (Metric.closedBall_subset_ball (by linarith))
    have hF1 : F (z + h) = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ ζ in C(0, R), (ζ - 1)⁻¹ • F (z + ζ • h) := by
      have h1 : (2 * Real.pi * Complex.I : ℂ) • F (z + h) =
          ∮ ζ in C(0, R), (ζ - 1)⁻¹ • F (z + ζ • h) := by
        simpa using (hdiff_R.circleIntegral_sub_inv_smul (w := 1)
          (by rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith)).symm
      rw [← h1, inv_smul_smul₀ h2piI_ne]
    have hF0 : F z = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, R), ζ⁻¹ • F (z + ζ • h) := by
      have h0 : (2 * Real.pi * Complex.I : ℂ) • F z = ∮ ζ in C(0, R), ζ⁻¹ • F (z + ζ • h) := by
        simpa using (hdiff_R.circleIntegral_sub_inv_smul (w := 0)
          (by rw [Metric.mem_ball, dist_self]; exact hR0)).symm
      rw [← h0, inv_smul_smul₀ h2piI_ne]
    have hci : ∀ {g : ℂ → ℂ}, ContinuousOn g (Metric.sphere 0 R) →
        (∀ ζ ∈ Metric.sphere (0 : ℂ) R, g ζ ≠ 0) →
        CircleIntegrable (fun ζ : ℂ ↦ (g ζ)⁻¹ • F (z + ζ • h)) 0 R := fun hg hg0 ↦
      ContinuousOn.circleIntegrable hR0.le
        ((hg.inv₀ hg0).smul (hdiff_R.continuousOn.mono Metric.sphere_subset_closedBall))
    have hζR_eq : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖ζ‖ = R := fun _ hζ ↦ by
      simpa [Metric.mem_sphere] using hζ
    have hint1 := hci (g := fun ζ : ℂ ↦ ζ - 1) (continuousOn_id.sub continuousOn_const)
      fun ζ hζ heq ↦ by have := hζR_eq ζ hζ; rw [sub_eq_zero.mp heq, norm_one] at this; linarith
    have hint0 := hci (g := fun ζ : ℂ ↦ ζ) continuousOn_id fun ζ hζ heq ↦ by
      have := hζR_eq ζ hζ; rw [heq, norm_zero] at this; linarith
    have hintd := hci (g := fun ζ : ℂ ↦ ζ ^ 2) (continuousOn_id.pow 2) fun ζ hζ heq ↦ by
      have := hζR_eq ζ hζ; rw [sq_eq_zero_iff.mp heq, norm_zero] at this; linarith
    have hcomb : F (z + h) - F z - deriv (fun ζ : ℂ ↦ F (z + ζ • h)) 0 =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ ζ in C(0, R), (ζ ^ 2 * (ζ - 1))⁻¹ • F (z + ζ • h) := by
      have hint10 : CircleIntegrable
          (fun ζ : ℂ ↦ (ζ - 1)⁻¹ • F (z + ζ • h) - ζ⁻¹ • F (z + ζ • h)) 0 R := hint1.sub hint0
      rw [hF1, hF0, hderiv_eq_cauchy h R hR0 hRh, ← smul_sub, ← smul_sub,
        ← circleIntegral.integral_sub hint1 hint0, ← circleIntegral.integral_sub hint10 hintd]
      congr 1; refine circleIntegral.integral_congr hR0.le fun ζ hζ ↦ ?_
      have hζR := hζR_eq ζ hζ
      have hζ0 : ζ ≠ 0 := by intro heq; rw [heq, norm_zero] at hζR; linarith
      have hζ1 : ζ - 1 ≠ 0 := by intro heq; rw [sub_eq_zero.mp heq, norm_one] at hζR; linarith
      rw [← sub_smul, ← sub_smul]; congr 1; field_simp [hζ0, hζ1]; ring
    rw [hcomb, norm_smul, hnorm_2piI]
    have hbound_int : ‖∮ ζ in C(0, R), (ζ ^ 2 * (ζ - 1))⁻¹ • F (z + ζ • h)‖ ≤
        2 * Real.pi * R * ((R ^ 2 * (R - 1))⁻¹ * Real.sqrt C) :=
      circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun ζ hζ ↦ by
        have hζR := hζR_eq ζ hζ
        have hζ_sub : R - 1 ≤ ‖ζ - 1‖ := by
          have := norm_sub_norm_le ζ 1; rw [hζR, norm_one] at this; exact this
        have hw_mem : z + ζ • h ∈ Metric.closedBall z (2 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hζR]; linarith
        rw [norm_smul, norm_inv, norm_mul, norm_pow, hζR]
        exact mul_le_mul (inv_anti₀ (by nlinarith)
          (mul_le_mul_of_nonneg_left hζ_sub (sq_nonneg R)))
          (hF_bound (z + ζ • h) hw_mem) (norm_nonneg _) (inv_nonneg.mpr (by nlinarith))
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, R), (ζ ^ 2 * (ζ - 1))⁻¹ • F (z + ζ • h)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * ((R ^ 2 * (R - 1))⁻¹ * Real.sqrt C)) :=
          mul_le_mul_of_nonneg_left hbound_int (by positivity)
      _ = Real.sqrt C / (R * (R - 1)) := by field_simp [hpi, hR0.ne', (by linarith : R - 1 ≠ 0)]
      _ ≤ Real.sqrt C / (R * (R / 2)) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by nlinarith)
      _ = (2 * Real.sqrt C / r ^ 2) * ‖h‖ ^ 2 := by dsimp only [R]; field_simp [hr0.ne', hhn.ne']
  let Dfun : MultidiskAmbient ι → (HardySpace ι E →L[ℂ] E) :=
    fun h ↦ deriv (fun ζ : ℂ ↦ F (z + ζ • h)) 0
  have hD_smul : ∀ (c : ℂ) (h : MultidiskAmbient ι), Dfun (c • h) = c • Dfun h := fun c h ↦ by
    have hcomp_eq : (fun ζ : ℂ ↦ F (z + ζ • (c • h))) =
        (fun ξ : ℂ ↦ F (z + ξ • h)) ∘ (fun ζ ↦ ζ * c) := by ext ζ; simp [smul_smul]
    dsimp only [Dfun]; rw [hcomp_eq]
    have h0 : HasDerivAt (fun ξ : ℂ ↦ F (z + ξ • h)) (deriv (fun ξ : ℂ ↦ F (z + ξ • h)) 0)
        ((0 : ℂ) * c) := by simpa only [zero_mul] using (hdiff_at0 h).hasDerivAt
    simpa [smul_comm] using (h0.scomp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).mul_const c)).deriv
  have hD_bound : ∀ h : MultidiskAmbient ι, ‖Dfun h‖ ≤ (Real.sqrt C / r) * ‖h‖ := fun h ↦ by
    by_cases hh0 : h = 0
    · subst hh0; simp [Dfun, deriv_const]
    have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let R : ℝ := r / ‖h‖
    have hR0 : 0 < R := div_pos hr0 hhn
    have hRh : R * ‖h‖ ≤ r := by dsimp only [R]; rw [div_mul_cancel₀ _ hhn.ne']
    dsimp only [Dfun]; rw [hderiv_eq_cauchy h R hR0 hRh, norm_smul, hnorm_2piI]
    have hbound_int : ‖∮ ζ in C(0, R), (ζ ^ 2)⁻¹ • F (z + ζ • h)‖ ≤
        2 * Real.pi * R * ((R ^ 2)⁻¹ * Real.sqrt C) :=
      circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun ζ hζ ↦ by
        have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere] using hζ
        rw [norm_smul, norm_inv, norm_pow, hζR]
        exact mul_le_mul_of_nonneg_left (hF_bound _ (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hζR]; linarith))
          (by positivity)
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, R), (ζ ^ 2)⁻¹ • F (z + ζ • h)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * ((R ^ 2)⁻¹ * Real.sqrt C)) :=
          mul_le_mul_of_nonneg_left hbound_int (by positivity)
      _ = Real.sqrt C / R := by field_simp [hpi, hR0.ne']
      _ = (Real.sqrt C / r) * ‖h‖ := by dsimp only [R]; field_simp [hr0.ne', hhn.ne']
  have hD_apply_mono : ∀ (h : MultidiskAmbient ι) (α : ι →₀ ℕ) (e : E),
      Dfun h (monomialVec ι α e) =
        fderiv ℂ (fun w : MultidiskAmbient ι ↦ monomialEval w α) z h • e := fun h α e ↦ by
    have heval_clm : ContinuousLinearMap.apply ℂ E (monomialVec ι α e) (Dfun h) =
        deriv (fun ζ : ℂ ↦ F (z + ζ • h) (monomialVec ι α e)) 0 :=
      ((ContinuousLinearMap.apply ℂ E (monomialVec ι α e)).hasFDerivAt.comp_hasDerivAt 0
        (hdiff_at0 h).hasDerivAt).deriv.symm
    change ContinuousLinearMap.apply ℂ E (monomialVec ι α e) (Dfun h) = _
    rw [heval_clm]
    have hev : (fun ζ : ℂ ↦ F (z + ζ • h) (monomialVec ι α e)) =ᶠ[𝓝 0]
        fun ζ : ℂ ↦ monomialEval (z + ζ • h) α • e := by
      have hcont : Continuous (fun ζ : ℂ ↦ z + ζ • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [(isOpen_multidisk.preimage hcont).mem_nhds (by simpa using hz)] with ζ hζ
      dsimp only [F]; rw [dite_eq_left (show z + ζ • h ∈ multidisk ι from hζ), evalAt_monomialVec]
    rw [hev.deriv_eq]
    have hdiff_mono : DifferentiableAt ℂ (fun w : MultidiskAmbient ι ↦ monomialEval w α) z :=
      (differentiable_finset_prod α.support
        (fun i w ↦ ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i) w) ^ (α i))
        fun i _ ↦ ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i).differentiable).pow (α i)).differentiableAt
    have hline : HasDerivAt (fun ζ : ℂ ↦ z + ζ • h) h 0 := by
      have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ • h) ((1 : ℂ) • h) 0 :=
        (hasDerivAt_id (0 : ℂ)).smul_const h
      simpa only [one_smul] using h1.const_add z
    have hf0 : HasFDerivAt (fun w : MultidiskAmbient ι ↦ monomialEval w α)
        (fderiv ℂ (fun w : MultidiskAmbient ι ↦ monomialEval w α) z) (z + (0 : ℂ) • h) := by
      simpa only [zero_smul, add_zero] using hdiff_mono.hasFDerivAt
    exact ((hf0.comp_hasDerivAt 0 hline).smul_const e).deriv
  have hD_add : ∀ h₁ h₂ : MultidiskAmbient ι, Dfun (h₁ + h₂) = Dfun h₁ + Dfun h₂ := fun h₁ h₂ ↦
    ContinuousLinearMap.ext_on dense_span_monomialVec <| by
      rintro _ ⟨α, e, rfl⟩; simp [hD_apply_mono, map_add, add_smul]
  let L : MultidiskAmbient ι →L[ℂ] (HardySpace ι E →L[ℂ] E) :=
    LinearMap.mkContinuous { toFun := Dfun, map_add' := hD_add, map_smul' := hD_smul }
      (Real.sqrt C / r) hD_bound
  have hhas : HasFDerivAt F L z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : MultidiskAmbient ι)
      (lt_min (by linarith : 0 < r / 2) (by positivity : 0 < c / (2 * Real.sqrt C / r ^ 2 + 1)))]
      with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have h2 : (2 * Real.sqrt C / r ^ 2) * ‖h‖ ≤ c := by
      have hhc := (hh.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ (by positivity), mul_comm] at hhc; nlinarith [norm_nonneg h]
    calc ‖F (z + h) - F z - L h‖ ≤ (2 * Real.sqrt C / r ^ 2) * ‖h‖ ^ 2 :=
          hrem_bound h (hh.trans_le (min_le_left _ _)).le
      _ = ((2 * Real.sqrt C / r ^ 2) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
  exact hhas.differentiableAt.differentiableWithinAt

end EvalAt

/-- Concrete non-vacuity witness: the bidisk `multidisk (Fin 2)` contains an element. -/
theorem exists_mem_multidisk_witness :
    ∃ z : MultidiskAmbient (Fin 2), z ∈ multidisk (Fin 2) :=
  ⟨0, zero_mem_multidisk⟩

/-- Concrete non-vacuity witness: the bidisk `multidisk (Fin 2)` is a proper subset of
`MultidiskAmbient (Fin 2)`. -/
theorem exists_not_mem_multidisk_witness :
    ∃ z : MultidiskAmbient (Fin 2), z ∉ multidisk (Fin 2) :=
  ⟨lp.single 2 (0 : Fin 2) (1 : ℂ), fun h ↦ by simpa [lp.single_apply] using h 0⟩

end Multidisk

end HardyMultidisk
