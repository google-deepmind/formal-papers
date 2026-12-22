module

public import PaperLib.Data.Finset.KoszulSign
public import PaperLib.LinearAlgebra.Alternating.Basis
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# Covector Wedges, Basis Alternating Forms, and Gluing Smooth Differential Forms from Charts

Finite-dimensional coordinate calculus for continuous alternating forms and chart-based gluing of
differential forms on smooth manifolds:

1. **Covector wedge products (`ContinuousAlternatingMap.wedgeCovector`)**: left exterior
   multiplication of `β : E [⋀^Fin k]→L[𝕜] F` by `α : E →L[𝕜] 𝕜`, with bilinearity, pullback
   naturality, anticommutativity/nilpotency, `TauCeti.wedge` agreement over `ℝ`, and
   `extDeriv (fun y ↦ f y • φ) x = wedgeCovector (fderiv 𝕜 f x) φ`.
2. **Basis alternating forms (`ContinuousAlternatingMap.basisForm`)**: elementary continuous forms
   for a linearly ordered basis `b : Module.Basis ι 𝕜 E`, with minor-determinant evaluation,
   biorthogonality, finite basis expansion, Koszul-sign wedges, minor pullbacks, and coordinate
   `extDeriv` formulas.
3. **Chart representations and gluing (`TauCeti.RoughForm.inChart`, `ofCompatibleCharts`,
   `TauCeti.SmoothForm.ofCompatibleCharts`)**: arbitrary-chart expressions (specializing to
   `inChartAt`), transition pullbacks, `C^n` characterizations, and gluing from compatible charts.

## Main declarations

* `ContinuousAlternatingMap.wedgeCovector`, `wedgeCovector_compContinuousLinearMap`,
  `wedgeCovector_wedgeCovector_swap`, `wedgeCovector_self`, `wedgeCovector_eq_wedge_apply`,
  `extDeriv_fun_smul_const`.
* `ContinuousAlternatingMap.basisForm`, `basisForm_apply`, `eq_sum_basisForm`, `ext_basisTuple`,
  `wedgeCovector_coord_basisForm_of_notMem`, `basisForm_compContinuousLinearMap`,
  `extDeriv_eq_sum_wedgeCovector_fderiv`, `extDeriv_eq_sum_fderiv_basis_smul_wedgeCovector`.
* `TauCeti.RoughForm.inChart`, `inChart_eq_compContinuousLinearMap`,
  `TauCeti.isSmoothForm_iff_forall_inChart`, `TauCeti.isSmoothForm_iff_contDiffOn_inChart`,
  `TauCeti.RoughForm.ofCompatibleCharts`, `TauCeti.isSmoothForm_ofCompatibleCharts`,
  `TauCeti.SmoothForm.ofCompatibleCharts`, `SmoothForm.ext_inChart`.
-/

public section

noncomputable section

open Set Filter
open scoped Finset Manifold Topology

/-! ### 1. Covector Wedge Products on `ContinuousAlternatingMap` -/

namespace ContinuousAlternatingMap

section WedgeCovector

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- Left exterior multiplication of a continuous alternating `k`-form `β : E [⋀^Fin k]→L[𝕜] F` by
a continuous linear functional `α : E →L[𝕜] 𝕜`, defined as `alternatizeUncurryFin (α.smulRight β)`.
-/
def wedgeCovector (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) : E [⋀^Fin (k + 1)]→L[𝕜] F :=
  alternatizeUncurryFin (α.smulRight β)

/-- Definitional unfolding of `ContinuousAlternatingMap.wedgeCovector`. -/
theorem wedgeCovector_def (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector α β = alternatizeUncurryFin (α.smulRight β) := wedgeCovector.eq_def α β

/-- Pointwise alternating-sum evaluation of `wedgeCovector α β` on a `(k + 1)`-tuple `v`. -/
@[simp, grind =]
theorem wedgeCovector_apply (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) (v : Fin (k + 1) → E) :
    wedgeCovector α β v =
      ∑ i : Fin (k + 1), (-1 : 𝕜) ^ (i : ℕ) • α (v i) • β (i.removeNth v) := by
  rw [wedgeCovector_def, alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, smul_apply, ← Int.cast_smul_eq_zsmul 𝕜]; push_cast; rfl

@[simp] theorem wedgeCovector_zero_left (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector (0 : E →L[𝕜] 𝕜) β = 0 := by ext v; simp

@[simp] theorem wedgeCovector_zero_right (α : E →L[𝕜] 𝕜) :
    wedgeCovector α (0 : E [⋀^Fin k]→L[𝕜] F) = 0 := by ext v; simp

@[simp] theorem wedgeCovector_add_left (α α' : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector (α + α') β = wedgeCovector α β + wedgeCovector α' β := by
  ext v; simp [add_smul, smul_add, Finset.sum_add_distrib]

@[simp] theorem wedgeCovector_add_right (α : E →L[𝕜] 𝕜) (β β' : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector α (β + β') = wedgeCovector α β + wedgeCovector α β' := by
  ext v; simp [smul_add, Finset.sum_add_distrib]

@[simp] theorem wedgeCovector_smul_left (c : 𝕜) (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector (c • α) β = c • wedgeCovector α β := by
  ext v; simp [Finset.smul_sum, smul_smul, mul_left_comm]

@[simp] theorem wedgeCovector_smul_right (c : 𝕜) (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector α (c • β) = c • wedgeCovector α β := by
  ext v; simp [Finset.smul_sum, smul_smul, mul_comm, mul_left_comm]

@[simp] theorem wedgeCovector_neg_left (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector (-α) β = -wedgeCovector α β := by
  rw [← neg_one_smul 𝕜 α, wedgeCovector_smul_left, neg_one_smul]

@[simp] theorem wedgeCovector_neg_right (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector α (-β) = -wedgeCovector α β := by
  rw [← neg_one_smul 𝕜 β, wedgeCovector_smul_right, neg_one_smul]

/-- Left covector wedge distributes over finite sums in the covector argument. -/
theorem wedgeCovector_sum_left {ι : Type*} (s : Finset ι) (α : ι → E →L[𝕜] 𝕜)
    (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector (∑ i ∈ s, α i) β = ∑ i ∈ s, wedgeCovector (α i) β := by
  ext v
  simp only [wedgeCovector_apply, sum_apply, Finset.sum_smul, Finset.smul_sum]
  exact Finset.sum_comm

/-- Left covector wedge distributes over finite sums in the form argument. -/
theorem wedgeCovector_sum_right {ι : Type*} (s : Finset ι) (α : E →L[𝕜] 𝕜)
    (β : ι → E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector α (∑ i ∈ s, β i) = ∑ i ∈ s, wedgeCovector α (β i) := by
  ext v; simp only [wedgeCovector_apply, sum_apply, Finset.smul_sum]; exact Finset.sum_comm

/-- Pullback naturality of `wedgeCovector` along any continuous linear map `L : E' →L[𝕜] E`. -/
theorem wedgeCovector_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] (L : E' →L[𝕜] E) (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    (wedgeCovector α β).compContinuousLinearMap L =
      wedgeCovector (α.comp L) (β.compContinuousLinearMap L) := by
  ext v
  simp only [compContinuousLinearMap_apply, wedgeCovector_apply, ContinuousLinearMap.comp_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

private lemma val_predAbove_eq {n : ℕ} (p : Fin (n + 1)) (i : Fin (n + 2)) :
    (p.predAbove i : ℕ) = if (p : ℕ) < (i : ℕ) then (i : ℕ) - 1 else (i : ℕ) := by
  by_cases h : p.castSucc < i
  · rw [Fin.predAbove_of_castSucc_lt p i h, ite_eq_left (show (p : ℕ) < i from h)]; rfl
  · rw [Fin.predAbove_of_le_castSucc p i (not_lt.mp h),
      ite_eq_right (show ¬ (p : ℕ) < i from h)]; rfl

private lemma succAbove_predAbove_swap {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (i.succAbove j).succAbove (j.predAbove i) = i := by
  ext; rw [val_succAbove_eq, val_succAbove_eq, val_predAbove_eq]; split_ifs <;> omega

private lemma predAbove_succAbove_swap {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (j.predAbove i).predAbove (i.succAbove j) = j := by
  ext; rw [val_predAbove_eq, val_predAbove_eq, val_succAbove_eq]; split_ifs <;> omega

private def finPairSwap (n : ℕ) :
    Fin (n + 2) × Fin (n + 1) ≃ Fin (n + 2) × Fin (n + 1) where
  toFun p := (p.1.succAbove p.2, p.2.predAbove p.1)
  invFun p := (p.1.succAbove p.2, p.2.predAbove p.1)
  left_inv := fun ⟨i, j⟩ ↦ Prod.ext (succAbove_predAbove_swap i j) (predAbove_succAbove_swap i j)
  right_inv := fun ⟨i, j⟩ ↦ Prod.ext (succAbove_predAbove_swap i j) (predAbove_succAbove_swap i j)

private lemma removeNth_removeNth_succAbove {n : ℕ} {X : Type*} (v : Fin (n + 2) → X)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    j.removeNth (i.removeNth v) = (j.predAbove i).removeNth ((i.succAbove j).removeNth v) := by
  funext l; simp only [Fin.removeNth]; congr 1; ext
  simp only [val_succAbove_eq, val_predAbove_eq]; split_ifs <;> omega

private lemma parity_succAbove_predAbove {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (-1 : 𝕜) ^ ((i.succAbove j : ℕ) + (j.predAbove i : ℕ)) =
      -((-1 : 𝕜) ^ ((i : ℕ) + (j : ℕ))) := by
  rw [val_succAbove_eq, val_predAbove_eq]
  by_cases h : (j : ℕ) < (i : ℕ)
  · simp only [h, ↓reduceIte]
    have hsum : (i : ℕ) + (j : ℕ) = ((j : ℕ) + ((i : ℕ) - 1)) + 1 := by omega
    rw [hsum, pow_succ, mul_neg_one, neg_neg]
  · simp only [h, ↓reduceIte]
    have hsum : (j : ℕ) + 1 + (i : ℕ) = ((i : ℕ) + (j : ℕ)) + 1 := by omega
    rw [hsum, pow_succ, mul_neg_one]

private lemma wedgeCovector_swap_term (α α' : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F)
    (v : Fin (k + 2) → E) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    (-1 : 𝕜) ^ (i : ℕ) • α (v i) • (-1 : 𝕜) ^ (j : ℕ) • α' (i.removeNth v j) •
        β (j.removeNth (i.removeNth v)) =
      -((-1 : 𝕜) ^ (i.succAbove j : ℕ) • α' (v (i.succAbove j)) •
        (-1 : 𝕜) ^ (j.predAbove i : ℕ) • α ((i.succAbove j).removeNth v (j.predAbove i)) •
        β ((j.predAbove i).removeNth ((i.succAbove j).removeNth v))) := by
  rw [show (i.succAbove j).removeNth v (j.predAbove i) = v i by
      simp [Fin.removeNth, succAbove_predAbove_swap],
    show i.removeNth v j = v (i.succAbove j) from rfl, ← removeNth_removeNth_succAbove v i j]
  simp only [smul_smul, ← neg_smul]; congr 1
  have hp := parity_succAbove_predAbove (𝕜 := 𝕜) i j
  rw [pow_add, pow_add] at hp; linear_combination α (v i) * α' (v (i.succAbove j)) * hp

/-- Graded anticommutativity of iterated covector wedges:
`α ∧ (α' ∧ β) = -(α' ∧ (α ∧ β))`. -/
theorem wedgeCovector_wedgeCovector_swap (α α' : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector α (wedgeCovector α' β) = -wedgeCovector α' (wedgeCovector α β) := by
  ext v
  simp only [wedgeCovector_apply, neg_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finPairSwap k) _ _ fun ⟨i, j⟩ ↦ wedgeCovector_swap_term α α' β v i j

/-- Exterior nilpotency of covector wedges: `α ∧ (α ∧ β) = 0`. -/
@[simp]
theorem wedgeCovector_self (α : E →L[𝕜] 𝕜) (β : E [⋀^Fin k]→L[𝕜] F) :
    wedgeCovector α (wedgeCovector α β) = 0 := by
  ext v; simp only [wedgeCovector_apply, Finset.smul_sum]
  let P (p : Fin (k + 2) × Fin (k + 1)) : Prop := p.1 < p.1.succAbove p.2
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ P p), (-1 : 𝕜) ^ (p.1 : ℕ) • α (v p.1) •
        (-1 : 𝕜) ^ (p.2 : ℕ) • α (p.1.removeNth v p.2) • β (p.2.removeNth (p.1.removeNth v)) =
      ∑ p ∈ Finset.univ.filter P, -((-1 : 𝕜) ^ (p.1 : ℕ) • α (v p.1) • (-1 : 𝕜) ^ (p.2 : ℕ) •
        α (p.1.removeNth v p.2) • β (p.2.removeNth (p.1.removeNth v))) := by
    refine Finset.sum_nbij (finPairSwap k) ?_ (fun _ _ _ _ h ↦ (finPairSwap k).injective h) ?_
      fun ⟨i, j⟩ _ ↦ wedgeCovector_swap_term α α β v i j
    · intro ⟨i, j⟩ hp; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change i.succAbove j < (i.succAbove j).succAbove (j.predAbove i)
      rw [succAbove_predAbove_swap]
      exact lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hp).2) (Fin.succAbove_ne i j)
    · intro ⟨i, j⟩ hp
      refine ⟨finPairSwap k (i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (finPairSwap k).right_inv (i, j)⟩
      change ¬ i.succAbove j < (i.succAbove j).succAbove (j.predAbove i)
      rw [succAbove_predAbove_swap]; exact not_lt.mpr (Finset.mem_filter.mp hp).2.le
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]; rfl

/-- Within-set exterior derivative of a scalar function times a constant form `φ`. -/
theorem extDerivWithin_fun_smul_const {s : Set E} {x : E} {f : E → 𝕜}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hf : DifferentiableWithinAt 𝕜 f s x)
    (φ : E [⋀^Fin k]→L[𝕜] F) :
    extDerivWithin (fun y ↦ f y • φ) s x = wedgeCovector (fderivWithin 𝕜 f s x) φ := by
  have h := TauCeti.extDerivWithin_function_smul (c := f) (ω := fun _ ↦ φ) hs hf
    (differentiableWithinAt_const φ)
  rw [extDerivWithin_const, Pi.zero_apply, smul_zero, zero_add] at h
  exact h

/-- Exterior derivative of a scalar function times a constant form `φ`:
`extDeriv (fun y ↦ f y • φ) x = wedgeCovector (fderiv 𝕜 f x) φ`. -/
theorem extDeriv_fun_smul_const {x : E} {f : E → 𝕜} (hf : DifferentiableAt 𝕜 f x)
    (φ : E [⋀^Fin k]→L[𝕜] F) :
    extDeriv (fun y ↦ f y • φ) x = wedgeCovector (fderiv 𝕜 f x) φ := by
  simpa only [extDerivWithin_univ, fderivWithin_univ] using
    extDerivWithin_fun_smul_const uniqueDiffWithinAt_univ hf.differentiableWithinAt φ

end WedgeCovector

section WedgeReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Over `ℝ`, `wedgeCovector α β` agrees pointwise with `TauCeti`'s scalar-action `pairedWedge`
of `ofSubsingleton ℝ E ℝ 0 α` with `β` (reindexed along `1 + k = k + 1`). -/
theorem wedgeCovector_eq_pairedWedge_apply (α : E →L[ℝ] ℝ) (β : E [⋀^Fin k]→L[ℝ] F)
    (v : Fin (k + 1) → E) :
    wedgeCovector α β v =
      pairedWedge (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ).continuous₂
        (ofSubsingleton ℝ E ℝ (0 : Fin 1) α) β (v ∘ Fin.cast (Nat.add_comm 1 k)) :=
  alternatizeUncurryFin_smulRight_apply α β v

/-- Over `ℝ`, for a scalar `k`-form `β`, `wedgeCovector α β` agrees pointwise with `TauCeti`'s
real wedge product `wedge (ofSubsingleton ℝ E ℝ 0 α) β` (reindexed along `1 + k = k + 1`). -/
theorem wedgeCovector_eq_wedge_apply (α : E →L[ℝ] ℝ) (β : E [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin (k + 1) → E) :
    wedgeCovector α β v =
      wedge (ofSubsingleton ℝ E ℝ (0 : Fin 1) α) β (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  rw [wedgeCovector_eq_pairedWedge_apply, wedge_def, pairedWedge_apply, pairedWedge_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  simp [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply']

end WedgeReal

/-! ### 2. Elementary Basis Alternating Forms and Coordinate Exterior Derivative -/

section ExtBasis

variable {ι 𝕜 E : Type*} [LinearOrder ι] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {k : ℕ}

/-- Sharp extensionality on strictly increasing basis tuples for continuous alternating forms. -/
theorem ext_basisTuple (b : Module.Basis ι 𝕜 E) {φ η : E [⋀^Fin k]→L[𝕜] 𝕜} :
    φ = η ↔ ∀ I : Fin k ↪o ι, φ (fun j ↦ b (I j)) = η (fun j ↦ b (I j)) := by
  refine ⟨fun h _ ↦ by rw [h], fun h ↦ toAlternatingMap_injective <| (b.ext_alternatingTuple).mpr
    fun s ↦ ?_⟩
  have htuple : b.alternatingTuple s = fun j ↦ b (Set.powersetCard.ofFinEmbEquiv.symm s j) := rfl
  simpa only [coe_toAlternatingMap, htuple] using h (Set.powersetCard.ofFinEmbEquiv.symm s)

private lemma extDeriv_finset_sum {α : Type*} (s : Finset α)
    (φ : α → E → E [⋀^Fin k]→L[𝕜] 𝕜) {x : E} (hφ : ∀ a ∈ s, DifferentiableAt 𝕜 (φ a) x) :
    extDeriv (fun y ↦ ∑ a ∈ s, φ a y) x = ∑ a ∈ s, extDeriv (φ a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (extDeriv_const (0 : E [⋀^Fin k]→L[𝕜] 𝕜)) x
  | @insert a s ha ih =>
    have hrest : ∀ b ∈ s, DifferentiableAt 𝕜 (φ b) x :=
      fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    change extDeriv (φ a + fun y ↦ ∑ b ∈ s, φ b y) x = _
    rw [extDeriv_add (hφ a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hrest), ih hrest]

private lemma basisTuple_eq_alternatingTuple (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) :
    (fun j ↦ b (I j)) = b.alternatingTuple (Set.powersetCard.ofFinEmbEquiv I) :=
  funext fun j ↦ by simp [Module.Basis.alternatingTuple_apply]

end ExtBasis

section BasisForm

variable {ι 𝕜 E : Type*} [LinearOrder ι] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {k : ℕ}

/-- For a linearly ordered basis `b : Module.Basis ι 𝕜 E` and `I : Fin k ↪o ι`, `basisForm b I` is
the continuous elementary coordinate alternating `k`-form `dx_{I 0} ∧ ⋯ ∧ dx_{I (k - 1)}`. -/
def basisForm (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) : E [⋀^Fin k]→L[𝕜] 𝕜 :=
  AlternatingMap.toContinuousAlternatingMap (b.alternatingElem k (Set.powersetCard.ofFinEmbEquiv I))

/-- Definitional characterization of `ContinuousAlternatingMap.basisForm`. -/
theorem basisForm_def (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) :
    basisForm b I = AlternatingMap.toContinuousAlternatingMap
      (b.alternatingElem k (Set.powersetCard.ofFinEmbEquiv I)) :=
  basisForm.eq_def b I

/-- The underlying algebraic alternating map of `basisForm b I` is `b.alternatingElem`. -/
@[simp]
theorem basisForm_toAlternatingMap (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) :
    (basisForm b I).toAlternatingMap = b.alternatingElem k (Set.powersetCard.ofFinEmbEquiv I) := by
  ext v; rw [coe_toAlternatingMap, basisForm_def, AlternatingMap.coe_toContinuousAlternatingMap]

/-- Minor determinant evaluation of `basisForm b I`: `basisForm b I v = det (b.repr (v j) (I i))`.
-/
theorem basisForm_apply (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) (v : Fin k → E) :
    basisForm b I v = (Matrix.of fun i j : Fin k ↦ b.repr (v j) (I i)).det := by
  rw [basisForm_def, AlternatingMap.coe_toContinuousAlternatingMap, b.alternatingElem_apply_repr,
    Equiv.symm_apply_apply, ← Matrix.det_transpose]; rfl

/-- Diagonal biorthogonality: `basisForm b I (b ∘ I) = 1`. -/
@[simp]
theorem basisForm_apply_self (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) :
    basisForm b I (fun j ↦ b (I j)) = 1 := by
  rw [basisForm_def, AlternatingMap.coe_toContinuousAlternatingMap,
    basisTuple_eq_alternatingTuple, b.alternatingElem_self]

/-- Off-diagonal biorthogonality: `basisForm b I (b ∘ J) = 0` for `I ≠ J`. -/
@[simp]
theorem basisForm_apply_ne (b : Module.Basis ι 𝕜 E) {I J : Fin k ↪o ι} (hIJ : I ≠ J) :
    basisForm b I (fun j ↦ b (J j)) = 0 := by
  rw [basisForm_def, AlternatingMap.coe_toContinuousAlternatingMap,
    basisTuple_eq_alternatingTuple,
    b.alternatingElem_ne k (Set.powersetCard.ofFinEmbEquiv.injective.ne hIJ)]

/-- Kronecker-delta biorthogonality of `basisForm b I` on the basis tuple `b ∘ J`. -/
theorem basisForm_apply_basisTuple (b : Module.Basis ι 𝕜 E) (I J : Fin k ↪o ι) :
    basisForm b I (fun j ↦ b (J j)) = if I = J then 1 else 0 := by
  split_ifs with h
  · subst h; exact basisForm_apply_self b I
  · exact basisForm_apply_ne b h

/-- Every elementary basis alternating form `basisForm b I` is nonzero. -/
theorem basisForm_ne_zero (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) : basisForm b I ≠ 0 :=
  fun h ↦ one_ne_zero (by simpa [h] using (basisForm_apply_self b I).symm : (1 : 𝕜) = 0)

/-- Left covector wedge of `dx_s` with `basisForm b I` vanishes when `s ∈ I.rangeFinset`. -/
theorem wedgeCovector_coord_basisForm_of_mem (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) {s : ι}
    (hs : s ∈ I.rangeFinset) :
    wedgeCovector (b.coord s).toContinuousLinearMap (basisForm b I) = 0 := by
  rw [ext_basisTuple b]; intro J; rw [wedgeCovector_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show i.removeNth (fun j ↦ b (J j)) = fun l ↦ b ((J.omitIndex i) l) from rfl,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, basisForm_apply_basisTuple]
  split_ifs with h1 h2
  · subst h1 h2; exact absurd hs (J.apply_notMem_rangeFinset_omitIndex i)
  all_goals simp

/-- Left covector wedge of `dx_s` with `basisForm b I` when `σ.omitIndex p = I` and `σ p = s`:
`dx_s ∧ dx_I = (-1)^p • dx_σ`. -/
theorem wedgeCovector_coord_basisForm_of_omitIndex_eq (b : Module.Basis ι 𝕜 E)
    {σ : Fin (k + 1) ↪o ι} {p : Fin (k + 1)} {I : Fin k ↪o ι} {s : ι}
    (hI : σ.omitIndex p = I) (hs : σ p = s) :
    wedgeCovector (b.coord s).toContinuousLinearMap (basisForm b I) =
      (-1 : 𝕜) ^ (p : ℕ) • basisForm b σ := by
  rw [ext_basisTuple b]; intro J
  rw [wedgeCovector_apply, smul_apply, basisForm_apply_basisTuple]
  have hterm (i : Fin (k + 1)) :
      (-1 : 𝕜) ^ (i : ℕ) • (b.coord s).toContinuousLinearMap (b (J i)) •
        basisForm b I (i.removeNth (fun j ↦ b (J j))) =
      if J = σ ∧ i = p then (-1 : 𝕜) ^ (i : ℕ) else 0 := by
    rw [show i.removeNth (fun j ↦ b (J j)) = fun l ↦ b ((J.omitIndex i) l) from rfl,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, basisForm_apply_basisTuple]
    have hiff : J.omitIndex i = I ∧ J i = s ↔ J = σ ∧ i = p := by
      rw [← hI, ← hs]; exact OrderEmbedding.omitIndex_apply_eq_iff
    by_cases hJ : J = σ ∧ i = p
    · rcases hJ with ⟨rfl, rfl⟩; simp [hI, hs]
    · rw [ite_eq_right hJ]
      by_cases h2 : J i = s
      · simp [h2, show I ≠ J.omitIndex i from fun heq ↦ hJ (hiff.mp ⟨heq.symm, h2⟩)]
      · simp [Ne.symm h2]
  simp_rw [hterm]
  by_cases hJσ : J = σ
  · subst hJσ
    rw [ite_eq_left rfl, Finset.sum_eq_single p (fun i _ hip ↦ by simp [hip])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    simp
  · rw [ite_eq_right (Ne.symm hJσ), smul_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hJσ]

/-- Left covector wedge of `dx_s` with `basisForm b I` for `s ∉ I.rangeFinset`, weighted by the
Koszul sign `I.rangeFinset.koszulSign s`. -/
theorem wedgeCovector_coord_basisForm_of_notMem (b : Module.Basis ι 𝕜 E) (I : Fin k ↪o ι) {s : ι}
    (hs : s ∉ I.rangeFinset) :
    wedgeCovector (b.coord s).toContinuousLinearMap (basisForm b I) =
      (I.rangeFinset.koszulSign s : 𝕜) •
        basisForm b ((insert s I.rangeFinset).orderEmbOfFin
          (by rw [Finset.card_insert_of_notMem hs, OrderEmbedding.card_rangeFinset_fin])) := by
  obtain ⟨σ, p, hI, hp⟩ := OrderEmbedding.exists_omitIndex_eq_of_notMem I hs
  have hσ : σ = (insert s I.rangeFinset).orderEmbOfFin
      (by rw [Finset.card_insert_of_notMem hs, OrderEmbedding.card_rangeFinset_fin]) :=
    (OrderEmbedding.rangeFinset_eq_iff _ _).mp <| by
      rw [OrderEmbedding.rangeFinset_orderEmbOfFin,
        OrderEmbedding.rangeFinset_eq_insert_of_omitIndex_eq hI hp]
  rw [wedgeCovector_coord_basisForm_of_omitIndex_eq b hI hp,
    Finset.koszulSign_eq_neg_one_pow_of_omitIndex_eq hI hp, hσ]

section Fintype

variable [Fintype ι]

/-- Basis expansion of any scalar continuous alternating `k`-form:
`φ = ∑ I : Fin k ↪o ι, φ (fun j ↦ b (I j)) • basisForm b I`. -/
theorem eq_sum_basisForm (b : Module.Basis ι 𝕜 E) (φ : E [⋀^Fin k]→L[𝕜] 𝕜) :
    φ = ∑ I : Fin k ↪o ι, φ (fun j ↦ b (I j)) • basisForm b I := by
  ext v; rw [sum_apply]
  have halg : φ v = _ := b.alternatingMap_apply_eq_sum_alternatingElem φ.toAlternatingMap v
  rw [halg]
  refine (Fintype.sum_equiv Set.powersetCard.ofFinEmbEquiv _ _ fun I ↦ ?_).symm
  simp only [smul_apply, smul_eq_mul]
  rw [← basisTuple_eq_alternatingTuple, mul_comm, basisForm_def,
    AlternatingMap.coe_toContinuousAlternatingMap]; rfl

omit [Fintype ι] in
/-- Pullback of `basisForm b I` along `L : E' →L[𝕜] E` expands in any finite linearly ordered basis
`b'` of `E'` with `k × k` minor determinants as coefficients. -/
theorem basisForm_compContinuousLinearMap {ι' E' : Type*} [Fintype ι'] [LinearOrder ι']
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    (b : Module.Basis ι 𝕜 E) (b' : Module.Basis ι' 𝕜 E') (I : Fin k ↪o ι) (L : E' →L[𝕜] E) :
    (basisForm b I).compContinuousLinearMap L =
      ∑ J : Fin k ↪o ι',
        (Matrix.of fun a c : Fin k ↦ b.repr (L (b' (J c))) (I a)).det • basisForm b' J := by
  rw [eq_sum_basisForm b' ((basisForm b I).compContinuousLinearMap L)]
  exact Finset.sum_congr rfl fun J _ ↦ by rw [compContinuousLinearMap_apply, basisForm_apply]; rfl

/-- Coordinate formula for the flat exterior derivative of a differentiable scalar `k`-form:
`dφ = ∑_I d(φ(b ∘ I)) ∧ basisForm b I`. -/
theorem extDeriv_eq_sum_wedgeCovector_fderiv (b : Module.Basis ι 𝕜 E)
    {φ : E → E [⋀^Fin k]→L[𝕜] 𝕜} {x : E} (hφ : DifferentiableAt 𝕜 φ x) :
    extDeriv φ x =
      ∑ I : Fin k ↪o ι,
        wedgeCovector (fderiv 𝕜 (fun y ↦ φ y (fun j ↦ b (I j))) x) (basisForm b I) := by
  have hcoeff (I : Fin k ↪o ι) : DifferentiableAt 𝕜 (fun y ↦ φ y (fun j ↦ b (I j))) x :=
    (apply 𝕜 E 𝕜 (fun j ↦ b (I j))).differentiableAt.comp x hφ
  conv_lhs => rw [show φ = fun y ↦ ∑ I : Fin k ↪o ι, φ y (fun j ↦ b (I j)) • basisForm b I from
    funext fun y ↦ eq_sum_basisForm b (φ y)]
  rw [extDeriv_finset_sum Finset.univ (fun I y ↦ φ y (fun j ↦ b (I j)) • basisForm b I)
    fun I _ ↦ (hcoeff I).smul (differentiableAt_const _)]
  exact Finset.sum_congr rfl fun I _ ↦ extDeriv_fun_smul_const (hcoeff I) (basisForm b I)

/-- Partial-derivative coordinate expansion of the flat exterior derivative:
`dφ = ∑_I ∑_s (∂_{b_s} φ_I) • (dx_s ∧ dx_I)`. -/
theorem extDeriv_eq_sum_fderiv_basis_smul_wedgeCovector (b : Module.Basis ι 𝕜 E)
    {φ : E → E [⋀^Fin k]→L[𝕜] 𝕜} {x : E} (hφ : DifferentiableAt 𝕜 φ x) :
    extDeriv φ x =
      ∑ I : Fin k ↪o ι, ∑ s : ι,
        fderiv 𝕜 (fun y ↦ φ y (fun j ↦ b (I j))) x (b s) •
          wedgeCovector (b.coord s).toContinuousLinearMap (basisForm b I) := by
  rw [extDeriv_eq_sum_wedgeCovector_fderiv b hφ]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let α : E →L[𝕜] 𝕜 := fderiv 𝕜 (fun y ↦ φ y (fun j ↦ b (I j))) x
  have hα : α = ∑ s : ι, α (b s) • (b.coord s).toContinuousLinearMap := by
    ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr v]
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  change wedgeCovector α (basisForm b I) = _
  rw [hα, wedgeCovector_sum_left]
  exact Finset.sum_congr rfl fun s _ ↦ wedgeCovector_smul_left (α (b s)) _ _

end Fintype

end BasisForm

section BasisFormWitness

/-- Non-vacuity witness on `Fin 2 → ℝ`: `dx₀ ∧ dx₁ ≠ 0` while `dx₁ ∧ dx₁ = 0`. -/
theorem exists_basisForm_wedgeCovector_ne_zero :
    let b := Pi.basisFun ℝ (Fin 2)
    ∃ (I : Fin 1 ↪o Fin 2),
      wedgeCovector (b.coord 0).toContinuousLinearMap (basisForm b I) ≠ 0 ∧
      wedgeCovector (b.coord 1).toContinuousLinearMap (basisForm b I) = 0 := by
  let b := Pi.basisFun ℝ (Fin 2)
  let I : Fin 1 ↪o Fin 2 := OrderEmbedding.ofStrictMono (fun _ ↦ (1 : Fin 2))
    (fun a b' h ↦ absurd h (by omega))
  let σ : Fin 2 ↪o Fin 2 := OrderEmbedding.ofStrictMono id strictMono_id
  refine ⟨I, ?_, wedgeCovector_coord_basisForm_of_mem b I
    ((OrderEmbedding.mem_rangeFinset_iff I 1).mpr ⟨0, rfl⟩)⟩
  change wedgeCovector (b.coord 0).toContinuousLinearMap (basisForm b I) ≠ 0
  rw [wedgeCovector_coord_basisForm_of_omitIndex_eq b (σ := σ) (p := 0) (s := 0)
    (by ext j; fin_cases j; rfl) rfl]
  simpa using basisForm_ne_zero b σ

end BasisFormWitness

end ContinuousAlternatingMap

/-! ### 3. Arbitrary-Chart Representations and Gluing Smooth Differential Forms -/

namespace TauCeti

open scoped ContDiff

section InChart

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

namespace RoughForm

/-- Coordinate expression of a rough form `φ` in an arbitrary chart `e : OpenPartialHomeomorph M H`:
its pullback along `(e.extend I).symm` within `range I`, specializing to `inChartAt` on
`chartAt H x₀`. -/
def inChart (φ : RoughForm I M F k) (e : OpenPartialHomeomorph M H) : E → E [⋀^Fin k]→L[ℝ] F :=
  bundleMpullbackWithin 𝓘(ℝ, E) I (e.extend I).symm (range I) φ

/-- Definitional unfolding of `TauCeti.RoughForm.inChart`. -/
theorem inChart_def (φ : RoughForm I M F k) (e : OpenPartialHomeomorph M H) :
    φ.inChart e = bundleMpullbackWithin 𝓘(ℝ, E) I (e.extend I).symm (range I) φ :=
  inChart.eq_def φ e

/-- Pointwise evaluation of `φ.inChart e` on a chart coordinate `z` and model vectors `v`. -/
theorem inChart_apply (φ : RoughForm I M F k) (e : OpenPartialHomeomorph M H) (z : E)
    (v : Fin k → E) :
    φ.inChart e z v =
      φ ((e.extend I).symm z)
        (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (e.extend I).symm (range I) z (v i)) :=
  bundleMpullbackWithin_apply _ _ φ z v

/-- On the preferred chart `chartAt H x₀`, `RoughForm.inChart` coincides with `inChartAt`. -/
@[simp] theorem inChart_chartAt (φ : RoughForm I M F k) (x₀ : M) :
    φ.inChart (chartAt H x₀) = φ.inChartAt x₀ := by
  funext z; ext v; rw [inChart_apply, inChartAt_apply]; rfl

@[simp] theorem inChart_zero (e : OpenPartialHomeomorph M H) :
    (0 : RoughForm I M F k).inChart e = 0 := bundleMpullbackWithin_zero _ _

@[simp] theorem inChart_add (φ η : RoughForm I M F k) (e : OpenPartialHomeomorph M H) :
    (φ + η).inChart e = φ.inChart e + η.inChart e := bundleMpullbackWithin_add _ _ φ η

@[simp] theorem inChart_smul {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass ℝ S F] (c : S) (φ : RoughForm I M F k) (e : OpenPartialHomeomorph M H) :
    (c • φ).inChart e = c • φ.inChart e := bundleMpullbackWithin_smul _ _ c φ

@[simp] theorem inChart_neg (φ : RoughForm I M F k) (e : OpenPartialHomeomorph M H) :
    (-φ).inChart e = -φ.inChart e := by rw [← neg_one_smul ℝ φ, inChart_smul, neg_one_smul]

@[simp] theorem inChart_sub (φ η : RoughForm I M F k) (e : OpenPartialHomeomorph M H) :
    (φ - η).inChart e = φ.inChart e - η.inChart e := by
  rw [sub_eq_add_neg, inChart_add, inChart_neg, sub_eq_add_neg]

/-- Multiplying a form by a scalar function multiplies its chart expression by the pulled-back
scalar function. -/
theorem inChart_fun_smul (f : M → ℝ) (φ : RoughForm I M F k) (e : OpenPartialHomeomorph M H)
    (y : E) :
    inChart (I := I) (fun x ↦ f x • φ x) e y = f ((e.extend I).symm y) • φ.inChart e y := by
  ext v; simp only [inChart_apply, smul_apply]

/-- Recovering a rough form at `x ∈ e.source` from its chart expression in a `C¹` chart
`e ∈ maximalAtlas I 1 M` by pulling back along `mvfderiv I (e.extend I) x`. -/
theorem apply_eq_inChart_comp_mvfderiv (φ : RoughForm I M F k)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    {x : M} (hx : x ∈ e.source) :
    φ x = (φ.inChart e (e.extend I x)).compContinuousLinearMap (mvfderiv I (e.extend I) x) := by
  have hcomp := mfderivWithin_extend_symm_comp_mfderiv_extend' he hx
  have hleft : (e.extend I).symm (e.extend I x) = x :=
    (e.extend I).left_inv (by simpa only [e.extend_source] using hx)
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, inChart_apply, hleft]
  congr 1; funext i
  have hi := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (v i)) hcomp
  change (mfderivWithin 𝓘(ℝ, E) I (e.extend I).symm (range I) (e.extend I x)
    (mfderiv I 𝓘(ℝ, E) (e.extend I) x (v i)) : TangentSpace I x) = v i at hi
  rw [Function.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  exact hi.symm

/-- Two rough forms agree at `x ∈ e.source` (for `e ∈ maximalAtlas I 1 M`) iff their chart
expressions in `e` agree at `e.extend I x`. -/
theorem inChart_eq_iff {φ η : RoughForm I M F k}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    {x : M} (hx : x ∈ e.source) :
    φ.inChart e (e.extend I x) = η.inChart e (e.extend I x) ↔ φ x = η x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [φ.apply_eq_inChart_comp_mvfderiv he hx, η.apply_eq_inChart_comp_mvfderiv he hx, h]
  · ext v
    rw [inChart_apply, inChart_apply,
      (e.extend I).left_inv (by simpa only [e.extend_source] using hx), h]

/-- Chart extensionality for rough forms on any covering family of `C¹` charts. -/
theorem ext_inChart {ι : Type*} {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M) (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {φ η : RoughForm I M F k}
    (h : ∀ i, ∀ z ∈ ((e i).extend I).target, φ.inChart (e i) z = η.inChart (e i) z) :
    φ = η := by
  funext x; obtain ⟨i, hi⟩ := hcover x
  exact (inChart_eq_iff (he i) hi).mp <|
    h i _ (((e i).extend I).map_source (by simpa only [(e i).extend_source] using hi))

private lemma contDiffWithinAt_extendCoordChange_of_mem {n : WithTop ℕ∞}
    {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) (he' : e' ∈ IsManifold.maximalAtlas I n M)
    {z : E} (hz : z ∈ (e'.extend I).target) (hx : (e'.extend I).symm z ∈ e.source) :
    ContDiffWithinAt ℝ n ((e.extend I) ∘ (e'.extend I).symm) (range I) z :=
  I.contDiffWithinAt_extendCoordChange he' he <| by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, by change (e'.extend I).symm z ∈ (e.extend I).source; simpa [e.extend_source]⟩

/-- **Chart-transition pullback formula** for arbitrary `C¹` charts `e, e' ∈ maximalAtlas I 1 M`.
-/
theorem inChart_eq_compContinuousLinearMap (φ : RoughForm I M F k)
    {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    {z : E} (hz : z ∈ (e'.extend I).target) (hx : (e'.extend I).symm z ∈ e.source) :
    φ.inChart e' z =
      (φ.inChart e ((e.extend I) ((e'.extend I).symm z))).compContinuousLinearMap
        (fderivWithin ℝ ((e.extend I) ∘ (e'.extend I).symm) (range I) z) := by
  have hx' : (e'.extend I).symm z ∈ (e.extend I).source := by simpa only [e.extend_source] using hx
  have hleft : (e.extend I).symm ((e.extend I) ((e'.extend I).symm z)) = (e'.extend I).symm z :=
    (e.extend I).left_inv hx'
  have hpre : (e'.extend I).symm ⁻¹' e.source ∈ 𝓝[range I] z :=
    (e'.continuousAt_extend_symm' hz).continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_source.mem_nhds hx)
  have hcoord : ((e.extend I).symm ∘ ((e.extend I) ∘ (e'.extend I).symm))
      =ᶠ[𝓝[range I] z] (e'.extend I).symm := by
    filter_upwards [hpre] with a ha
    exact (e.extend I).left_inv (by simpa only [e.extend_source] using mem_preimage.mp ha)
  have hcomp :
      mfderivWithin 𝓘(ℝ, E) I ((e.extend I).symm ∘ ((e.extend I) ∘ (e'.extend I).symm))
          (range I) z =
        (mfderivWithin 𝓘(ℝ, E) I (e.extend I).symm (range I)
          ((e.extend I) ((e'.extend I).symm z))).comp
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ((e.extend I) ∘ (e'.extend I).symm) (range I) z) := by
    apply mfderivWithin_comp_of_preimage_mem_nhdsWithin_of_eq
      (I' := 𝓘(ℝ, E)) (I'' := I) (u := range I) z
    · exact mdifferentiableWithinAt_extend_symm he ((e.extend I).map_source hx')
    · exact ((contDiffWithinAt_extendCoordChange_of_mem he he' hz hx).differentiableWithinAt
        (by simp)).mdifferentiableWithinAt
    · filter_upwards [hpre] with a ha
      exact e.extend_target_subset_range
        ((e.extend I).map_source (by simpa only [e.extend_source] using mem_preimage.mp ha))
    · exact (I.uniqueDiffOn.uniqueDiffWithinAt
        (e'.extend_target_subset_range hz)).uniqueMDiffWithinAt
    · rfl
  rw [hcoord.mfderivWithin_eq hleft, mfderivWithin_eq_fderivWithin] at hcomp
  ext v
  rw [inChart_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, inChart_apply, hleft]
  congr 1; funext i; exact congrArg (fun L ↦ L (v i)) hcomp

/-- Boundaryless chart-transition pullback formula with ordinary Fréchet derivative `fderiv`. -/
theorem inChart_eq_compContinuousLinearMap_of_boundaryless [I.Boundaryless]
    (φ : RoughForm I M F k) {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    {z : E} (hz : z ∈ (e'.extend I).target) (hx : (e'.extend I).symm z ∈ e.source) :
    φ.inChart e' z =
      (φ.inChart e ((e.extend I) ((e'.extend I).symm z))).compContinuousLinearMap
        (fderiv ℝ ((e.extend I) ∘ (e'.extend I).symm) z) := by
  simpa only [I.range_eq_univ, fderivWithin_univ] using
    φ.inChart_eq_compContinuousLinearMap he he' hz hx

/-- Coordinate `C^n` regularity of a rough form transfers between overlapping charts in
`maximalAtlas I (n + 1) M`. -/
theorem contDiffWithinAt_inChart_of_contDiffWithinAt_inChart {n : WithTop ℕ∞}
    (φ : RoughForm I M F k) {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I (n + 1) M)
    (he' : e' ∈ IsManifold.maximalAtlas I (n + 1) M)
    {z : E} (hz : z ∈ (e'.extend I).target) (hx : (e'.extend I).symm z ∈ e.source)
    (h : ContDiffWithinAt ℝ n (φ.inChart e) (range I) ((e.extend I) ((e'.extend I).symm z))) :
    ContDiffWithinAt ℝ n (φ.inChart e') (range I) z := by
  have he1 := StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le le_add_self) he
  have he'1 := StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le le_add_self) he'
  let T := (e.extend I) ∘ (e'.extend I).symm
  have hzr : z ∈ range I := e'.extend_target_subset_range hz
  have hT := contDiffWithinAt_extendCoordChange_of_mem he he' hz hx
  have hcomp := h.comp z (hT.of_le le_self_add)
    (fun ζ _ ↦ Set.mem_range_self (e ((e'.extend I).symm ζ)))
  have hp := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (ι := Fin k) (G := F) n).comp_contDiffWithinAt
    (hT.fderivWithin_right I.uniqueDiffOn le_rfl hzr)).clm_apply hcomp
  have heq : φ.inChart e' =ᶠ[𝓝[range I] z] fun ζ ↦
      (φ.inChart e (T ζ)).compContinuousLinearMap (fderivWithin ℝ T (range I) ζ) := by
    have h₁ : (e'.extend I).target ∈ 𝓝[range I] z := by
      have hz' : (e'.extend I).symm z ∈ e'.source := by
        simpa only [e'.extend_source] using (e'.extend I).map_target hz
      simpa only [(e'.extend I).right_inv hz] using e'.extend_target_mem_nhdsWithin (I := I) hz'
    have h₂ : (e'.extend I).symm ⁻¹' e.source ∈ 𝓝[range I] z :=
      (e'.continuousAt_extend_symm' hz).continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_source.mem_nhds hx)
    filter_upwards [h₁, h₂] with ζ hζ hζe
    exact φ.inChart_eq_compContinuousLinearMap he1 he'1 hζ hζe
  exact hp.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hzr)

end RoughForm

/-- **Arbitrary-chart characterization of `IsSmoothForm`** on a `C^(n+1)` manifold. -/
theorem isSmoothForm_iff_forall_inChart {n : WithTop ℕ∞} [IsManifold I 1 M]
    [IsManifold I (n + 1) M] {φ : RoughForm I M F k} :
    IsSmoothForm I n φ ↔
      ∀ e ∈ IsManifold.maximalAtlas I (n + 1) M, ∀ z ∈ (e.extend I).target,
        ContDiffWithinAt ℝ n (φ.inChart e) (range I) z := by
  refine ⟨fun hφ e he z hz ↦ ?_, fun h ↦ IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦ ?_⟩
  · let x := (e.extend I).symm z
    exact φ.contDiffWithinAt_inChart_of_contDiffWithinAt_inChart
      (IsManifold.chart_mem_maximalAtlas x) he hz (mem_chart_source H x)
      (by simpa only [RoughForm.inChart_chartAt, extChartAt] using
        hφ.contDiffWithinAt_inChartAt_self x)
  · simpa only [RoughForm.inChart_chartAt] using
      h (chartAt H x) (IsManifold.chart_mem_maximalAtlas x) _ (mem_extChartAt_target x)

/-- **Boundaryless arbitrary-chart characterization of `IsSmoothForm`**: a rough form is `C^n` iff
`φ.inChart e` is `ContDiffOn ℝ n` on `(e.extend I).target` for all
`e ∈ maximalAtlas I (n + 1) M`. -/
theorem isSmoothForm_iff_contDiffOn_inChart {n : WithTop ℕ∞} [IsManifold I 1 M]
    [IsManifold I (n + 1) M] [I.Boundaryless] {φ : RoughForm I M F k} :
    IsSmoothForm I n φ ↔
      ∀ e ∈ IsManifold.maximalAtlas I (n + 1) M,
        ContDiffOn ℝ n (φ.inChart e) (e.extend I).target := by
  rw [isSmoothForm_iff_forall_inChart]
  refine forall₂_congr fun e _ ↦ ?_
  simp only [I.range_eq_univ, contDiffWithinAt_univ, ContDiffOn]
  exact forall₂_congr fun z hz ↦
    ⟨fun h ↦ h.contDiffWithinAt, fun h ↦ h.contDiffAt (e.isOpen_extend_target.mem_nhds hz)⟩

/-! ### 4. Gluing Differential Forms from Compatible Chart Representatives -/

private lemma fderivWithin_extendCoordChange_comp_mvfderiv
    {e e' : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    (fderivWithin ℝ ((e.extend I) ∘ (e'.extend I).symm) (range I) (e'.extend I x)).comp
        (mvfderiv I (e'.extend I) x) =
      mvfderiv I (e.extend I) x := by
  have hx'_ext : x ∈ (e'.extend I).source := by simpa only [e'.extend_source] using hx'
  have hT_diff : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      ((e.extend I) ∘ (e'.extend I).symm) (range I) (e'.extend I x) :=
    ((RoughForm.contDiffWithinAt_extendCoordChange_of_mem he he' ((e'.extend I).map_source hx'_ext)
      (by rwa [(e'.extend I).left_inv hx'_ext])).differentiableWithinAt
      (by simp)).mdifferentiableWithinAt
  have hpre : (e'.extend I) ⁻¹' range I ∈ 𝓝 x := by
    filter_upwards [e'.open_source.mem_nhds hx'] with y hy
    exact e'.extend_target_subset_range
      ((e'.extend I).map_source (by simpa only [e'.extend_source] using hy))
  have heq : (((e.extend I) ∘ (e'.extend I).symm) ∘ (e'.extend I)) =ᶠ[𝓝 x] (e.extend I) := by
    filter_upwards [e'.open_source.mem_nhds hx'] with y hy
    simp only [Function.comp_apply,
      (e'.extend I).left_inv (by simpa only [e'.extend_source] using hy)]
  have hchain :
      mfderiv I 𝓘(ℝ, E) (((e.extend I) ∘ (e'.extend I).symm) ∘ (e'.extend I)) x =
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ((e.extend I) ∘ (e'.extend I).symm) (range I)
          (e'.extend I x)).comp (mfderiv I 𝓘(ℝ, E) (e'.extend I) x) := by
    rw [← mfderivWithin_univ, ← mfderivWithin_univ]
    exact mfderivWithin_comp_of_preimage_mem_nhdsWithin x hT_diff
      (e'.mdifferentiableAt_extend he' hx').mdifferentiableWithinAt
      (nhdsWithin_le_nhds hpre) (uniqueMDiffWithinAt_univ I)
  have hmf := heq.mfderiv_eq.symm.trans hchain
  ext v
  have hv := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, E) (e.extend I x) ↦ L v) hmf
  change mfderiv I 𝓘(ℝ, E) (e.extend I) x v =
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ((e.extend I) ∘ (e'.extend I).symm) (range I) (e'.extend I x)
      (mfderiv I 𝓘(ℝ, E) (e'.extend I) x v) at hv
  rw [mfderivWithin_eq_fderivWithin] at hv
  rw [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  have hv' := congrArg
    (NormedSpace.fromTangentSpace ((e.extend I ∘ (e'.extend I).symm) (e'.extend I x))) hv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply] at hv'
  exact hv'.symm

namespace RoughForm

section CompatibleCharts

variable (I) {ι : Type*} (e : ι → OpenPartialHomeomorph M H)
  (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) (loc : ι → E → E [⋀^Fin k]→L[ℝ] F)

/-- **Gluing a rough differential form from chart representatives** on a covering family of charts
by pulling back the representative of a covering chart at each point along `mvfderiv`. Under the
overlap compatibility condition, this is independent of the chosen covering chart
(`ofCompatibleCharts_apply`, `inChart_ofCompatibleCharts`). -/
def ofCompatibleCharts : RoughForm I M F k := fun x ↦
  let i := (hcover x).choose
  (loc i ((e i).extend I x)).compContinuousLinearMap (mvfderiv I ((e i).extend I) x)

section Compatibility

variable (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M)
  (hcompat : ∀ i j, ∀ z ∈ ((e j).extend I).target, ((e j).extend I).symm z ∈ (e i).source →
    loc j z = (loc i (((e i).extend I) (((e j).extend I).symm z))).compContinuousLinearMap
      (fderivWithin ℝ (((e i).extend I) ∘ ((e j).extend I).symm) (range I) z))
include he hcompat

/-- At any `x ∈ (e j).source`, `ofCompatibleCharts` pulls back `loc j` along
`mvfderiv I ((e j).extend I) x`, provided the chart representatives agree on overlaps. -/
theorem ofCompatibleCharts_apply {j : ι} {x : M} (hx : x ∈ (e j).source) :
    ofCompatibleCharts I e hcover loc x =
      (loc j ((e j).extend I x)).compContinuousLinearMap (mvfderiv I ((e j).extend I) x) := by
  let i := (hcover x).choose
  have hi : x ∈ (e i).source := (hcover x).choose_spec
  change (loc i ((e i).extend I x)).compContinuousLinearMap (mvfderiv I ((e i).extend I) x) = _
  have hx_ext : x ∈ ((e j).extend I).source := by simpa only [(e j).extend_source] using hx
  have hleft : ((e j).extend I).symm ((e j).extend I x) = x := ((e j).extend I).left_inv hx_ext
  have hc := hcompat i j ((e j).extend I x) (((e j).extend I).map_source hx_ext) (by rwa [hleft])
  rw [hleft] at hc
  rw [hc, ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
    fderivWithin_extendCoordChange_comp_mvfderiv (he i) (he j) hi hx]

/-- On `((e j).extend I).target`, the chart expression of `ofCompatibleCharts` in `e j` recovers
`loc j`. -/
theorem inChart_ofCompatibleCharts {j : ι} {z : E} (hz : z ∈ ((e j).extend I).target) :
    (ofCompatibleCharts I e hcover loc).inChart (e j) z = loc j z := by
  have hx : ((e j).extend I).symm z ∈ (e j).source := by
    simpa only [(e j).extend_source] using ((e j).extend I).map_target hz
  have hcomp := mfderiv_extend_comp_mfderivWithin_extend_symm (he j) hz
  ext v
  rw [inChart_apply, ofCompatibleCharts_apply I e hcover loc he hcompat hx,
    ((e j).extend I).right_inv hz, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext a
  have ha := congrArg (fun L : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z ↦ L (v a)) hcomp
  change mfderiv I 𝓘(ℝ, E) ((e j).extend I) (((e j).extend I).symm z)
    (mfderivWithin 𝓘(ℝ, E) I ((e j).extend I).symm (range I) z (v a)) = v a at ha
  rw [Function.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  exact ha

end Compatibility

end CompatibleCharts

end RoughForm

/-- Regularity of a glued differential form: if each chart representative `loc i` is `C^r` within
`range I` on `((e i).extend I).target`, then `RoughForm.ofCompatibleCharts` is a `C^r` form. -/
theorem isSmoothForm_ofCompatibleCharts {r : WithTop ℕ∞} [IsManifold I 1 M]
    [IsManifold I (r + 1) M] {ι : Type*} (e : ι → OpenPartialHomeomorph M H)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I (r + 1) M) (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (loc : ι → E → E [⋀^Fin k]→L[ℝ] F)
    (hcompat : ∀ i j, ∀ z ∈ ((e j).extend I).target, ((e j).extend I).symm z ∈ (e i).source →
      loc j z = (loc i (((e i).extend I) (((e j).extend I).symm z))).compContinuousLinearMap
        (fderivWithin ℝ (((e i).extend I) ∘ ((e j).extend I).symm) (range I) z))
    (hsmooth : ∀ i, ∀ z ∈ ((e i).extend I).target, ContDiffWithinAt ℝ r (loc i) (range I) z) :
    IsSmoothForm I r (RoughForm.ofCompatibleCharts I e hcover loc) := by
  let he1 := fun i ↦ StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le le_add_self) (he i)
  let φ := RoughForm.ofCompatibleCharts I e hcover loc
  refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦ ?_
  obtain ⟨i, hi⟩ := hcover x
  have hz : (e i).extend I x ∈ ((e i).extend I).target :=
    ((e i).extend I).map_source (by simpa only [(e i).extend_source] using hi)
  have hloc_eq : φ.inChart (e i) =ᶠ[𝓝[range I] (e i).extend I x] loc i := by
    filter_upwards [(e i).extend_target_mem_nhdsWithin (I := I) hi] with ζ hζ
    exact RoughForm.inChart_ofCompatibleCharts I e hcover loc he1 hcompat hζ
  have hφi := (hsmooth i _ hz).congr_of_eventuallyEq hloc_eq
    (RoughForm.inChart_ofCompatibleCharts I e hcover loc he1 hcompat hz)
  have hinv : ((chartAt H x).extend I).symm (extChartAt I x x) = x := extChartAt_to_inv x
  simpa only [RoughForm.inChart_chartAt] using
    φ.contDiffWithinAt_inChart_of_contDiffWithinAt_inChart (he i)
      (IsManifold.chart_mem_maximalAtlas x) (mem_extChartAt_target x) (hinv.symm ▸ hi)
      (hinv.symm ▸ hφi)

namespace SmoothForm

section CompatibleCharts

variable (I) [IsManifold I ∞ M] [I.Boundaryless] {ι : Type*} (e : ι → OpenPartialHomeomorph M H)
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas I ∞ M) (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
  (loc : ι → E → E [⋀^Fin k]→L[ℝ] F) (hsmooth : ∀ i, ContDiffOn ℝ ∞ (loc i) ((e i).extend I).target)
  (hcompat : ∀ i j, ∀ z ∈ ((e j).extend I).target, ((e j).extend I).symm z ∈ (e i).source →
    loc j z = (loc i (((e i).extend I) (((e j).extend I).symm z))).compContinuousLinearMap
      (fderiv ℝ (((e i).extend I) ∘ ((e j).extend I).symm) z))

/-- **Gluing a smooth differential form from compatible chart representatives** on a boundaryless
`C^∞` manifold. -/
def ofCompatibleCharts : SmoothForm I M F k :=
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by simpa using ‹IsManifold I ∞ M›
  ⟨RoughForm.ofCompatibleCharts I e hcover loc,
    (isSmoothForm_ofCompatibleCharts (r := ∞) e (by simpa using he) hcover loc
      (by simpa only [I.range_eq_univ, fderivWithin_univ] using hcompat)
      fun i z hz ↦ by
        rw [I.range_eq_univ, contDiffWithinAt_univ]
        exact (hsmooth i z hz).contDiffAt
          ((e i).isOpen_extend_target.mem_nhds hz)).mem_smoothBundleForms⟩

/-- The underlying rough form of `SmoothForm.ofCompatibleCharts`. -/
@[simp]
theorem coe_ofCompatibleCharts :
    (ofCompatibleCharts I e he hcover loc hsmooth hcompat).val =
      RoughForm.ofCompatibleCharts I e hcover loc := by
  rw [ofCompatibleCharts]

/-- On `((e j).extend I).target`, reading `SmoothForm.ofCompatibleCharts` in `e j` recovers `loc j`.
-/
theorem inChart_ofCompatibleCharts {j : ι} {z : E} (hz : z ∈ ((e j).extend I).target) :
    RoughForm.inChart (I := I) (ofCompatibleCharts I e he hcover loc hsmooth hcompat).val (e j) z =
      loc j z := by
  rw [coe_ofCompatibleCharts]
  exact RoughForm.inChart_ofCompatibleCharts I e hcover loc
    (fun i ↦ StructureGroupoid.maximalAtlas_mono (contDiffGroupoid_le (by simp)) (he i))
    (by simpa only [I.range_eq_univ, fderivWithin_univ] using hcompat) hz

end CompatibleCharts

/-- Chart extensionality for smooth forms on any covering family of `C¹` charts. -/
theorem ext_inChart [IsManifold I 1 M] {ι : Type*} {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M) (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {φ η : SmoothForm I M F k}
    (h : ∀ i, ∀ z ∈ ((e i).extend I).target,
      RoughForm.inChart (I := I) φ.val (e i) z = RoughForm.inChart (I := I) η.val (e i) z) :
    φ = η :=
  Subtype.ext (RoughForm.ext_inChart he hcover h)

/-- Non-vacuity witness for `SmoothForm.ofCompatibleCharts`: gluing `dx` on `ℝ` via the identity
chart produces a nonzero smooth 1-form whose chart expression recovers `dx`. -/
theorem exists_ofCompatibleCharts_ne_zero :
    ∃ φ : SmoothForm 𝓘(ℝ) ℝ ℝ 1,
      φ ≠ 0 ∧ ∀ z : ℝ,
        RoughForm.inChart (I := 𝓘(ℝ)) φ.val (OpenPartialHomeomorph.refl ℝ) z =
          ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
            (ContinuousLinearMap.id ℝ ℝ) := by
  let e : Unit → OpenPartialHomeomorph ℝ ℝ := fun _ ↦ OpenPartialHomeomorph.refl ℝ
  let dx : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)
  have he : ∀ i : Unit, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ) ∞ ℝ := fun _ ↦
    StructureGroupoid.subset_maximalAtlas _ (chartedSpaceSelf_atlas.mpr rfl)
  have hcompat : ∀ i j : Unit, ∀ z ∈ ((e j).extend 𝓘(ℝ)).target,
      ((e j).extend 𝓘(ℝ)).symm z ∈ (e i).source →
      dx = dx.compContinuousLinearMap
        (fderiv ℝ (((e i).extend 𝓘(ℝ)) ∘ ((e j).extend 𝓘(ℝ)).symm) z) := by
    intro _ _ z _ _
    have hid : (((OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ)) ∘
        ((OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ)).symm) = fun x ↦ x := rfl
    rw [hid, fderiv_fun_id]; rfl
  let φ := ofCompatibleCharts 𝓘(ℝ) e he (fun _ ↦ ⟨(), trivial⟩) (fun _ _ ↦ dx)
    (fun _ ↦ contDiffOn_const) hcompat
  have hin : ∀ z : ℝ, RoughForm.inChart (I := 𝓘(ℝ)) φ.val (OpenPartialHomeomorph.refl ℝ) z = dx :=
    fun z ↦ inChart_ofCompatibleCharts 𝓘(ℝ) e he (fun _ ↦ ⟨(), trivial⟩) (fun _ _ ↦ dx)
      (fun _ ↦ contDiffOn_const) hcompat (j := ()) (by simp [e])
  refine ⟨φ, fun hzero ↦ ?_, hin⟩
  have h0 := hin 0; rw [hzero] at h0
  simpa [dx] using congrArg (fun f : ℝ [⋀^Fin 1]→L[ℝ] ℝ ↦ f ![1]) h0

end SmoothForm

end InChart

end TauCeti
