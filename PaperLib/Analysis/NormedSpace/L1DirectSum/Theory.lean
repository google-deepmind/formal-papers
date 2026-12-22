module

public import PaperLib.Analysis.NormedSpace.L1DirectSum.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Embeddings into `ℓ¹`, Continuous Duals, Functoriality, and Tensor Distribution

This module develops the functional-analytic theory of algebraic $\ell^1$-direct sums
`NormedSpace.L1DirectSum 𝕜 X`:

1. Dense linear isometric embedding
   `NormedSpace.L1DirectSum.toLp : L1DirectSum 𝕜 X →ₗᵢ[𝕜] lp X 1` into the completed
   $\ell^1$-direct sum, identification `NormedSpace.L1DirectSum.equivLpOfFinite` on finite index
   types, and unique norm-preserving extension `NormedSpace.L1DirectSum.extendToLp` to Banach
   spaces.
2. Isometric dual identifications `NormedSpace.L1DirectSum.dualEquiv`
   (`lp (fun i ↦ StrongDual 𝕜 (X i)) ∞ ≃ₗᵢ[𝕜] StrongDual 𝕜 (L1DirectSum 𝕜 X)`) over an arbitrary
   nontrivially normed field `𝕜`, and `NormedSpace.L1DirectSum.lpDualEquiv`
   (`≃ₗᵢ[𝕜] StrongDual 𝕜 (lp X 1)`) when `[CompleteSpace 𝕜]`.
3. Coordinatewise functoriality `NormedSpace.L1DirectSum.map`, `NormedSpace.L1DirectSum.mapLI`,
   and `NormedSpace.L1DirectSum.mapLIE`.
4. Algebraic distribution of tensor products over $\ell^1$-direct sums on the right
   (`NormedSpace.L1DirectSum.tensorRightDirectSumEquiv`,
   `NormedSpace.L1DirectSum.tensorRightEquiv`), including compatibility with left-tensor actions
   `LinearMap.rTensor` (`NormedSpace.L1DirectSum.tensorRightDirectSumEquiv_rTensor`,
   `NormedSpace.L1DirectSum.tensorRightEquiv_rTensor`).
5. Non-completeness of `L1DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)`
   (`NormedSpace.L1DirectSum.not_completeSpace_nat`) and strict properness of `toLp` on `ℕ`
   (`NormedSpace.L1DirectSum.not_surjective_toLp_nat`).

## Main declarations

- `NormedSpace.L1DirectSum.toLp`, `NormedSpace.L1DirectSum.denseRange_toLp`,
  `NormedSpace.L1DirectSum.equivLpOfFinite`, `NormedSpace.L1DirectSum.extendToLp`: dense embedding
  into `lp X 1` and Banach extension of coproducts.
- `NormedSpace.L1DirectSum.dualEquiv`, `NormedSpace.L1DirectSum.lpDualEquiv`: isometric continuous
  dual equivalences.
- `NormedSpace.L1DirectSum.map`, `NormedSpace.L1DirectSum.mapLI`,
  `NormedSpace.L1DirectSum.mapLIE`: coordinatewise operators and isometries.
- `NormedSpace.L1DirectSum.tensorRightDirectSumEquiv`, `NormedSpace.L1DirectSum.tensorRightEquiv`,
  `NormedSpace.L1DirectSum.tensorRightEquiv_rTensor`: tensor-product distribution over
  $\ell^1$-direct sums.
- `NormedSpace.L1DirectSum.not_completeSpace_nat`,
  `NormedSpace.L1DirectSum.not_surjective_toLp_nat`: non-completeness and proper density on `ℕ`.

## References

* A. Ya. Helemskii, T. Oikhberg, *Free and projective generalized multinormed spaces*,
  arXiv:2109.01786 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators DirectSum ENNReal NNReal TensorProduct

namespace NormedSpace

namespace L1DirectSum

section LpEmbedding

variable {𝕜 : Type*} {ι : Type*} {X : ι → Type*}
  [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

/-- Every element of `L1DirectSum 𝕜 X` lies in `lp X 1`. -/
theorem memℓp_one_of_l1DirectSum (x : L1DirectSum 𝕜 X) :
    Memℓp (fun i ↦ x i) 1 := by
  classical
  refine memℓp_gen ?_
  rw [ENNReal.toReal_one]
  refine summable_of_ne_finset_zero (s := x.finite_support.toFinset) fun i hi ↦ ?_
  have hxi : x i = 0 := not_not.1 fun h ↦ hi (x.finite_support.mem_toFinset.2 h)
  simp [hxi]

variable (𝕜 X) in
/-- Canonical linear isometric embedding `L1DirectSum 𝕜 X →ₗᵢ[𝕜] lp X 1` into the completed
$\ell^1$-direct sum. -/
def toLp : L1DirectSum 𝕜 X →ₗᵢ[𝕜] lp X 1 where
  toFun x := ⟨fun i ↦ x i, memℓp_one_of_l1DirectSum x⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by simp [ENNReal.toReal_one]), ENNReal.toReal_one, one_div_one]
    simp_rw [Real.rpow_one]
    exact (norm_eq_tsum x).symm

/-- Coordinate evaluation of `toLp 𝕜 X x` at index `i`. -/
@[simp, grind =]
theorem toLp_apply (x : L1DirectSum 𝕜 X) (i : ι) :
    toLp 𝕜 X x i = x i :=
  rfl

/-- Image of a coordinate vector `single i v` under `toLp 𝕜 X`. -/
@[simp, grind =]
theorem toLp_single [DecidableEq ι] (i : ι) (v : X i) :
    toLp 𝕜 X (single (𝕜 := 𝕜) i v) = lp.single 1 i v := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The image of `toLp 𝕜 X : L1DirectSum 𝕜 X →ₗᵢ[𝕜] lp X 1` is dense in `lp X 1`. -/
theorem denseRange_toLp : DenseRange (toLp 𝕜 X) := by
  let _ : DecidableEq ι := Classical.decEq ι
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro f
  have hsum : HasSum (fun i : ι ↦ lp.single 1 i (f i)) f :=
    lp.hasSum_single ENNReal.one_ne_top f
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  have ht : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, lp.single 1 i (f i)) atTop (𝓝 f) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hsum
  obtain ⟨s, hs⟩ := (ht.eventually hU).exists
  refine ⟨∑ i ∈ s, lp.single 1 i (f i), hs,
    ⟨∑ i ∈ s, single (𝕜 := 𝕜) i (f i), ?_⟩⟩
  simp only [map_sum, toLp_single]

variable (𝕜 X) in
/-- On a finite index type `ι`, `L1DirectSum 𝕜 X` is isometrically equivalent to `lp X 1`. -/
def equivLpOfFinite [Finite ι] : L1DirectSum 𝕜 X ≃ₗᵢ[𝕜] lp X 1 where
  toFun x := toLp 𝕜 X x
  invFun f :=
    let _ : Fintype ι := Fintype.ofFinite ι
    mk ⟨fun i ↦ f i, Trunc.mk ⟨Finset.univ.val, fun i ↦ Or.inl (Finset.mem_univ i)⟩⟩
  left_inv _ := by ext i; rfl
  right_inv _ := by ext i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' x := (toLp 𝕜 X).norm_map x

/-- Coordinate evaluation of `equivLpOfFinite 𝕜 X x` at `i`. -/
@[simp, grind =]
theorem equivLpOfFinite_apply [Finite ι] (x : L1DirectSum 𝕜 X) (i : ι) :
    equivLpOfFinite 𝕜 X x i = x i :=
  rfl

/-- Coordinate evaluation of `(equivLpOfFinite 𝕜 X).symm f` at `i`. -/
@[simp, grind =]
theorem equivLpOfFinite_symm_apply [Finite ι] (f : lp X 1) (i : ι) :
    (equivLpOfFinite 𝕜 X).symm f i = f i :=
  rfl

section Extend

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M] [CompleteSpace M]

/-- Unique continuous linear extension `lp X 1 →L[𝕜] M` of `coprod φ hφ` to the completed
$\ell^1$-direct sum when `M` is complete. -/
def extendToLp (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) :
    lp X 1 →L[𝕜] M :=
  ContinuousLinearMap.extend (coprod φ hφ) (toLp 𝕜 X).toContinuousLinearMap

/-- Precomposing `extendToLp φ hφ` with `toLp 𝕜 X` recovers `coprod φ hφ`. -/
@[simp, grind =]
theorem extendToLp_toLp (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    (x : L1DirectSum 𝕜 X) :
    extendToLp φ hφ (toLp 𝕜 X x) = coprod φ hφ x :=
  ContinuousLinearMap.extend_eq (f := coprod φ hφ) (e := (toLp 𝕜 X).toContinuousLinearMap)
    denseRange_toLp (toLp 𝕜 X).isometry.isUniformInducing x

/-- Evaluating `extendToLp φ hφ` on a coordinate vector `lp.single 1 i v` gives `φ i v`. -/
@[simp, grind =]
theorem extendToLp_single [DecidableEq ι] (φ : ∀ i, X i →L[𝕜] M)
    (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) (i : ι) (v : X i) :
    extendToLp φ hφ (lp.single 1 i v) = φ i v := by
  rw [← toLp_single (𝕜 := 𝕜), extendToLp_toLp, coprod_single]

/-- Upper bound on `‖extendToLp φ hφ‖` when every component satisfies `‖φ i‖ ≤ C` (`0 ≤ C`). -/
theorem norm_extendToLp_le (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖φ i‖ ≤ C) :
    ‖extendToLp φ hφ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun f ↦ ?_
  refine (denseRange_toLp (𝕜 := 𝕜) (X := X)).induction
    (P := fun g ↦ ‖extendToLp φ hφ g‖ ≤ C * ‖g‖) ?_
    (isClosed_le (extendToLp φ hφ).continuous.norm (continuous_const.mul continuous_norm)) f
  rintro _ ⟨x, rfl⟩
  rw [extendToLp_toLp φ hφ x, (toLp 𝕜 X).norm_map x]
  exact norm_coprodLM_le φ hC x

/-- On a nonempty index type, `‖extendToLp φ hφ‖ = ⨆ i, ‖φ i‖`. -/
theorem norm_extendToLp_eq_ciSup [Nonempty ι] (φ : ∀ i, X i →L[𝕜] M)
    (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) :
    ‖extendToLp φ hφ‖ = ⨆ i, ‖φ i‖ := by
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · refine norm_extendToLp_le φ hφ (le_ciSup_of_le hφ (Classical.arbitrary ι) (norm_nonneg _))
      fun i ↦ le_ciSup hφ i
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    calc ‖φ i v‖ = ‖extendToLp φ hφ (toLp 𝕜 X (single (𝕜 := 𝕜) i v))‖ := by simp
      _ ≤ ‖extendToLp φ hφ‖ * ‖toLp 𝕜 X (single (𝕜 := 𝕜) i v)‖ :=
          (extendToLp φ hφ).le_opNorm _
      _ = ‖extendToLp φ hφ‖ * ‖v‖ := by rw [LinearIsometry.norm_map, norm_single]

/-- Uniqueness of continuous linear extensions from `L1DirectSum 𝕜 X` to `lp X 1`: if
`Ψ : lp X 1 →L[𝕜] M` satisfies `Ψ (toLp 𝕜 X (single i v)) = φ i v`, then `Ψ = extendToLp φ hφ`.
-/
theorem extendToLp_unique {Ψ : lp X 1 →L[𝕜] M} (φ : ∀ i, X i →L[𝕜] M)
    (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    (hΨ : ∀ i (v : X i), Ψ (toLp 𝕜 X (single (𝕜 := 𝕜) i v)) = φ i v) :
    Ψ = extendToLp φ hφ := by
  symm
  refine ContinuousLinearMap.extend_unique (f := coprod φ hφ)
    (e := (toLp 𝕜 X).toContinuousLinearMap) denseRange_toLp
    (toLp 𝕜 X).isometry.isUniformInducing Ψ ?_
  exact continuousLinearMap_ext fun i v ↦ by simp [hΨ i v]

end Extend

end LpEmbedding

section Dual

variable {𝕜 : Type*} {ι : Type*} {X : ι → Type*}
  [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

variable (𝕜 X) in
/-- **Isometric dual of an algebraic $\ell^1$-direct sum.** Over any nontrivially normed field
`𝕜`, the pairing `(a, x) ↦ ∑' i, a i (x i)` identifies `lp (fun i ↦ StrongDual 𝕜 (X i)) ∞`
isometrically with `StrongDual 𝕜 (L1DirectSum 𝕜 X)`. -/
def dualEquiv :
    lp (fun i ↦ StrongDual 𝕜 (X i)) ∞ ≃ₗᵢ[𝕜] StrongDual 𝕜 (L1DirectSum 𝕜 X) := by
  let evalFun (a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞) : StrongDual 𝕜 (L1DirectSum 𝕜 X) :=
    coprod (fun i ↦ a i) (lp.memℓp a).bddAbove
  let P : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞ →ₗᵢ[𝕜] StrongDual 𝕜 (L1DirectSum 𝕜 X) :=
    { toFun := evalFun
      map_add' := fun a b ↦ continuousLinearMap_ext fun i v ↦ by
        simp [evalFun]
      map_smul' := fun c a ↦ continuousLinearMap_ext fun i v ↦ by
        simp [evalFun]
      norm_map' := fun a ↦ by
        refine le_antisymm ?_ ?_
        · exact norm_coprod_le (fun i ↦ a i) (lp.memℓp a).bddAbove (lp.norm_nonneg' a)
            fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a i
        · refine lp.norm_le_of_forall_le (norm_nonneg (evalFun a)) fun i ↦ ?_
          have hi : (evalFun a).comp (single (𝕜 := 𝕜) i) = a i := by
            ext v
            simp [evalFun]
          calc ‖a i‖ = ‖(evalFun a).comp (single (𝕜 := 𝕜) i)‖ := by rw [hi]
            _ ≤ ‖evalFun a‖ * ‖single (𝕜 := 𝕜) i‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖evalFun a‖ * 1 := mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
                (norm_nonneg _)
            _ = ‖evalFun a‖ := mul_one _ }
  refine LinearIsometryEquiv.ofSurjective P fun Λ ↦ ?_
  let a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞ :=
    ⟨fun i ↦ Λ.comp (single (𝕜 := 𝕜) i), memℓp_infty ⟨‖Λ‖, by
      rintro _ ⟨i, rfl⟩
      calc ‖Λ.comp (single (𝕜 := 𝕜) i)‖ ≤ ‖Λ‖ * ‖single (𝕜 := 𝕜) i‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
            (norm_nonneg _)
        _ = ‖Λ‖ := mul_one _⟩⟩
  refine ⟨a, continuousLinearMap_ext fun i v ↦ ?_⟩
  change evalFun a (single (𝕜 := 𝕜) i v) = Λ (single (𝕜 := 𝕜) i v)
  simp [evalFun, a]

/-- Evaluation of `dualEquiv 𝕜 X a` on a coordinate vector `single i v`. -/
@[simp, grind =]
theorem dualEquiv_single (a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞) (i : ι) (v : X i) :
    dualEquiv 𝕜 X a (single (𝕜 := 𝕜) i v) = a i v :=
  coprod_single (fun j ↦ a j) (lp.memℓp a).bddAbove i v

/-- Evaluation of `dualEquiv 𝕜 X a` at `x : L1DirectSum 𝕜 X` equals the finite-support sum
`∑ i ∈ s, a i (x i)` for any `s` containing the support of `x`. -/
theorem dualEquiv_apply_eq_sum_of_support_subset (a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞)
    (x : L1DirectSum 𝕜 X) {s : Finset ι} (hs : ∀ i, x i ≠ 0 → i ∈ s) :
    dualEquiv 𝕜 X a x = ∑ i ∈ s, a i (x i) :=
  coprodLM_eq_sum_of_support_subset (fun i ↦ (a i).toLinearMap) x hs

/-- Evaluation of `dualEquiv 𝕜 X a` at `x : L1DirectSum 𝕜 X` as the `tsum` `∑' i, a i (x i)`. -/
theorem dualEquiv_apply (a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞) (x : L1DirectSum 𝕜 X) :
    dualEquiv 𝕜 X a x = ∑' i, a i (x i) := by
  classical
  let s : Finset ι := x.finite_support.toFinset
  have hs : ∀ i, x i ≠ 0 → i ∈ s := fun i hi ↦ x.finite_support.mem_toFinset.2 hi
  rw [dualEquiv_apply_eq_sum_of_support_subset a x hs]
  refine (hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_).tsum_eq.symm
  have hxi : x i = 0 := not_not.1 fun h ↦ hi (hs i h)
  simp [hxi]

/-- Coordinate formula for `(dualEquiv 𝕜 X).symm Λ i` via precomposition with `single i`. -/
@[simp, grind =]
theorem dualEquiv_symm_apply (Λ : StrongDual 𝕜 (L1DirectSum 𝕜 X)) (i : ι) :
    (dualEquiv 𝕜 X).symm Λ i = Λ.comp (single (𝕜 := 𝕜) i) := by
  ext v
  have h := congrArg (fun g : StrongDual 𝕜 (L1DirectSum 𝕜 X) ↦ g (single (𝕜 := 𝕜) i v))
    ((dualEquiv 𝕜 X).apply_symm_apply Λ)
  exact (dualEquiv_single ((dualEquiv 𝕜 X).symm Λ) i v).symm.trans h

variable (𝕜 X) in
/-- **Isometric dual of the completed $\ell^1$-direct sum.** Over a complete nontrivially normed
field `𝕜`, `lp (fun i ↦ StrongDual 𝕜 (X i)) ∞` is isometrically equivalent to
`StrongDual 𝕜 (lp X 1)`. -/
def lpDualEquiv [CompleteSpace 𝕜] :
    lp (fun i ↦ StrongDual 𝕜 (X i)) ∞ ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp X 1) := by
  let evalFun (a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞) : StrongDual 𝕜 (lp X 1) :=
    extendToLp (fun i ↦ a i) (lp.memℓp a).bddAbove
  let P : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞ →ₗᵢ[𝕜] StrongDual 𝕜 (lp X 1) :=
    { toFun := evalFun
      map_add' := fun a b ↦
        (extendToLp_unique (fun i ↦ (a + b) i) (lp.memℓp (a + b)).bddAbove fun i v ↦ by
          simp [evalFun]).symm
      map_smul' := fun c a ↦
        (extendToLp_unique (fun i ↦ (c • a) i) (lp.memℓp (c • a)).bddAbove fun i v ↦ by
          simp [evalFun]).symm
      norm_map' := fun a ↦ by
        refine le_antisymm ?_ ?_
        · exact norm_extendToLp_le (fun i ↦ a i) (lp.memℓp a).bddAbove (lp.norm_nonneg' a)
            fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a i
        · refine lp.norm_le_of_forall_le (norm_nonneg (evalFun a)) fun i ↦ ?_
          have hi : (evalFun a).comp
              ((toLp 𝕜 X).toContinuousLinearMap.comp (single (𝕜 := 𝕜) i)) = a i := by
            ext v
            simp [evalFun]
          calc ‖a i‖ = ‖(evalFun a).comp
                ((toLp 𝕜 X).toContinuousLinearMap.comp (single (𝕜 := 𝕜) i))‖ := by rw [hi]
            _ ≤ ‖evalFun a‖ * ‖(toLp 𝕜 X).toContinuousLinearMap.comp (single (𝕜 := 𝕜) i)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖evalFun a‖ * 1 := mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
                (norm_nonneg _)
            _ = ‖evalFun a‖ := mul_one _ }
  refine LinearIsometryEquiv.ofSurjective P fun Λ ↦ ?_
  let a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞ :=
    ⟨fun i ↦ Λ.comp ((toLp 𝕜 X).toContinuousLinearMap.comp (single (𝕜 := 𝕜) i)),
      memℓp_infty ⟨‖Λ‖, by
        rintro _ ⟨i, rfl⟩
        calc ‖Λ.comp ((toLp 𝕜 X).toContinuousLinearMap.comp (single (𝕜 := 𝕜) i))‖
              ≤ ‖Λ‖ * ‖(toLp 𝕜 X).toContinuousLinearMap.comp (single (𝕜 := 𝕜) i)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
              (norm_nonneg _)
          _ = ‖Λ‖ := mul_one _⟩⟩
  refine ⟨a, ?_⟩
  exact (extendToLp_unique (fun i ↦ a i) (lp.memℓp a).bddAbove fun i v ↦ by
    simp [a]).symm

/-- Evaluation of `lpDualEquiv 𝕜 X a` on the dense subspace `toLp 𝕜 X x` recovers
`dualEquiv 𝕜 X a x`. -/
@[simp, grind =]
theorem lpDualEquiv_toLp [CompleteSpace 𝕜] (a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞)
    (x : L1DirectSum 𝕜 X) :
    lpDualEquiv 𝕜 X a (toLp 𝕜 X x) = dualEquiv 𝕜 X a x :=
  extendToLp_toLp (fun i ↦ a i) (lp.memℓp a).bddAbove x

/-- Evaluation of `lpDualEquiv 𝕜 X a` at `lp.single 1 i v`. -/
@[simp, grind =]
theorem lpDualEquiv_single [CompleteSpace 𝕜] [DecidableEq ι]
    (a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞) (i : ι) (v : X i) :
    lpDualEquiv 𝕜 X a (lp.single 1 i v) = a i v :=
  extendToLp_single (fun j ↦ a j) (lp.memℓp a).bddAbove i v

/-- Coordinate formula for `(lpDualEquiv 𝕜 X).symm Λ i` via `toLp 𝕜 X` and `single i`. -/
@[simp, grind =]
theorem lpDualEquiv_symm_apply [CompleteSpace 𝕜] (Λ : StrongDual 𝕜 (lp X 1)) (i : ι) :
    (lpDualEquiv 𝕜 X).symm Λ i =
      Λ.comp ((toLp 𝕜 X).toContinuousLinearMap.comp (single (𝕜 := 𝕜) i)) := by
  ext v
  have h := congrArg (fun g : StrongDual 𝕜 (lp X 1) ↦ g (toLp 𝕜 X (single (𝕜 := 𝕜) i v)))
    ((lpDualEquiv 𝕜 X).apply_symm_apply Λ)
  exact (dualEquiv_single ((lpDualEquiv 𝕜 X).symm Λ) i v).symm.trans
    ((lpDualEquiv_toLp _ _).symm.trans h)

/-- Evaluation of `lpDualEquiv 𝕜 X a` on an arbitrary `f : lp X 1` as `∑' i, a i (f i)`. -/
theorem lpDualEquiv_apply [CompleteSpace 𝕜] (a : lp (fun i ↦ StrongDual 𝕜 (X i)) ∞)
    (f : lp X 1) :
    lpDualEquiv 𝕜 X a f = ∑' i, a i (f i) := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hsum : HasSum (fun i : ι ↦ lp.single 1 i (f i)) f :=
    lp.hasSum_single ENNReal.one_ne_top f
  have hmap := (hsum.map (lpDualEquiv 𝕜 X a) (lpDualEquiv 𝕜 X a).continuous)
  simpa using hmap.tsum_eq.symm

end Dual

section Functoriality

variable {𝕜 : Type*} {ι : Type*} {X Y Z : ι → Type*}
  [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]

/-- Coordinatewise continuous linear map `L1DirectSum 𝕜 X →L[𝕜] L1DirectSum 𝕜 Y` induced by a
norm-bounded family `(φ : ∀ i, X i →L[𝕜] Y i)`. -/
def map (φ : ∀ i, X i →L[𝕜] Y i) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) :
    L1DirectSum 𝕜 X →L[𝕜] L1DirectSum 𝕜 Y :=
  coprod (fun i ↦ (single (𝕜 := 𝕜) i).comp (φ i)) (by
    obtain ⟨C, hC⟩ := hφ
    refine ⟨max 0 C, ?_⟩
    rintro _ ⟨i, rfl⟩
    calc ‖(single (𝕜 := 𝕜) i).comp (φ i)‖
          ≤ ‖single (𝕜 := 𝕜) i‖ * ‖φ i‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * max 0 C := mul_le_mul
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
          ((hC ⟨i, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one
      _ = max 0 C := one_mul _)

/-- Evaluating `map φ hφ` on a coordinate vector `single i v` gives `single i (φ i v)`. -/
@[simp, grind =]
theorem map_single (φ : ∀ i, X i →L[𝕜] Y i) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    (i : ι) (v : X i) :
    map φ hφ (single (𝕜 := 𝕜) i v) = single (𝕜 := 𝕜) i (φ i v) :=
  coprod_single _ _ i v

/-- Coordinate evaluation of `map φ hφ x` at index `i` equals `φ i (x i)`. -/
@[simp, grind =]
theorem map_apply (φ : ∀ i, X i →L[𝕜] Y i) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    (x : L1DirectSum 𝕜 X) (i : ι) :
    map φ hφ x i = φ i (x i) := by
  classical
  let s : Finset ι := insert i x.finite_support.toFinset
  have hs : ∀ j, x j ≠ 0 → j ∈ s := fun j hj ↦
    Finset.mem_insert_of_mem (x.finite_support.mem_toFinset.2 hj)
  have hx : x = ∑ j ∈ s, single (𝕜 := 𝕜) j (x j) :=
    (sum_single_eq_self_of_support_subset x hs).symm
  calc map φ hφ x i
      = map φ hφ (∑ j ∈ s, single (𝕜 := 𝕜) j (x j)) i := by rw [← hx]
    _ = ∑ j ∈ s, map φ hφ (single (𝕜 := 𝕜) j (x j)) i := by rw [map_sum, sum_apply]
    _ = map φ hφ (single (𝕜 := 𝕜) i (x i)) i := Finset.sum_eq_single i
        (fun j _ hji ↦ by simp [hji.symm])
        (fun hi ↦ (hi (Finset.mem_insert_self i _)).elim)
    _ = φ i (x i) := by simp

/-- Upper bound for `‖map φ hφ‖` when every component satisfies `‖φ i‖ ≤ C` (`0 ≤ C`). -/
theorem norm_map_le (φ : ∀ i, X i →L[𝕜] Y i) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖φ i‖ ≤ C) :
    ‖map φ hφ‖ ≤ C :=
  norm_coprod_le _ _ hC0 fun i ↦ calc
    ‖(single (𝕜 := 𝕜) i).comp (φ i)‖
      ≤ ‖single (𝕜 := 𝕜) i‖ * ‖φ i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * C := mul_le_mul
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
        (hC i) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

/-- On a nonempty index type, `‖map φ hφ‖ = ⨆ i, ‖φ i‖`. -/
theorem norm_map_eq_ciSup [Nonempty ι] (φ : ∀ i, X i →L[𝕜] Y i)
    (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) :
    ‖map φ hφ‖ = ⨆ i, ‖φ i‖ := by
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · refine norm_map_le φ hφ (le_ciSup_of_le hφ (Classical.arbitrary ι) (norm_nonneg _))
      fun i ↦ le_ciSup hφ i
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    calc ‖φ i v‖ = ‖single (𝕜 := 𝕜) i (φ i v)‖ := (norm_single i _).symm
      _ = ‖map φ hφ (single (𝕜 := 𝕜) i v)‖ := by rw [map_single]
      _ ≤ ‖map φ hφ‖ * ‖single (𝕜 := 𝕜) i v‖ := (map φ hφ).le_opNorm _
      _ = ‖map φ hφ‖ * ‖v‖ := by rw [norm_single]

/-- Functoriality: `map` preserves composition of norm-bounded operator families. -/
theorem map_comp (ψ : ∀ i, Y i →L[𝕜] Z i) (hψ : BddAbove (Set.range fun i ↦ ‖ψ i‖))
    (φ : ∀ i, X i →L[𝕜] Y i) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) :
    (map ψ hψ).comp (map φ hφ) = map (fun i ↦ (ψ i).comp (φ i)) (by
      obtain ⟨C₁, hC₁⟩ := hψ
      obtain ⟨C₂, hC₂⟩ := hφ
      refine ⟨max 0 C₁ * max 0 C₂, ?_⟩
      rintro _ ⟨i, rfl⟩
      calc ‖(ψ i).comp (φ i)‖ ≤ ‖ψ i‖ * ‖φ i‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ max 0 C₁ * max 0 C₂ := mul_le_mul ((hC₁ ⟨i, rfl⟩).trans (le_max_right _ _))
            ((hC₂ ⟨i, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)) :=
  continuousLinearMap_ext fun i v ↦ by simp

/-- The operator norms of a family of linear isometries are bounded above by `1`. -/
theorem bddAbove_opNorm_isometry (φ : ∀ i, X i →ₗᵢ[𝕜] Y i) :
    BddAbove (Set.range fun i ↦ ‖(φ i).toContinuousLinearMap‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [(φ i).norm_map v]

/-- Coordinatewise linear isometry `L1DirectSum 𝕜 X →ₗᵢ[𝕜] L1DirectSum 𝕜 Y` induced by a family of
linear isometries `(φ : ∀ i, X i →ₗᵢ[𝕜] Y i)`. -/
def mapLI (φ : ∀ i, X i →ₗᵢ[𝕜] Y i) : L1DirectSum 𝕜 X →ₗᵢ[𝕜] L1DirectSum 𝕜 Y where
  toLinearMap := (map (fun i ↦ (φ i).toContinuousLinearMap)
    (bddAbove_opNorm_isometry φ)).toLinearMap
  norm_map' x := by
    classical
    let F := map (fun i ↦ (φ i).toContinuousLinearMap) (bddAbove_opNorm_isometry φ)
    have hF_apply (i : ι) : F x i = φ i (x i) :=
      map_apply (fun j ↦ (φ j).toContinuousLinearMap) (bddAbove_opNorm_isometry φ) x i
    let s : Finset ι := x.finite_support.toFinset
    have hx : ∀ i, x i ≠ 0 → i ∈ s := fun i hi ↦ x.finite_support.mem_toFinset.2 hi
    have hFx : ∀ i, F x i ≠ 0 → i ∈ s := fun i hi ↦ hx i fun h0 ↦ by
      apply hi
      rw [hF_apply, h0, map_zero]
    change ‖F x‖ = ‖x‖
    rw [norm_eq_sum_of_support_subset (F x) hFx, norm_eq_sum_of_support_subset x hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hF_apply, (φ i).norm_map]

/-- Coordinate evaluation of `mapLI φ x` at index `i`. -/
@[simp, grind =]
theorem mapLI_apply (φ : ∀ i, X i →ₗᵢ[𝕜] Y i) (x : L1DirectSum 𝕜 X) (i : ι) :
    mapLI φ x i = φ i (x i) :=
  map_apply (fun j ↦ (φ j).toContinuousLinearMap) (bddAbove_opNorm_isometry φ) x i

/-- Evaluating `mapLI φ` on `single i v`. -/
@[simp, grind =]
theorem mapLI_single (φ : ∀ i, X i →ₗᵢ[𝕜] Y i) (i : ι) (v : X i) :
    mapLI φ (single (𝕜 := 𝕜) i v) = single (𝕜 := 𝕜) i (φ i v) :=
  map_single (fun j ↦ (φ j).toContinuousLinearMap) (bddAbove_opNorm_isometry φ) i v

/-- Coordinatewise linear isometric equivalence `L1DirectSum 𝕜 X ≃ₗᵢ[𝕜] L1DirectSum 𝕜 Y` induced
by a family of linear isometric equivalences `(e : ∀ i, X i ≃ₗᵢ[𝕜] Y i)`. -/
def mapLIE (e : ∀ i, X i ≃ₗᵢ[𝕜] Y i) : L1DirectSum 𝕜 X ≃ₗᵢ[𝕜] L1DirectSum 𝕜 Y where
  __ := mapLI fun i ↦ (e i).toLinearIsometry
  invFun := mapLI fun i ↦ (e i).symm.toLinearIsometry
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp

/-- Coordinate evaluation of `mapLIE e x` at index `i`. -/
@[simp, grind =]
theorem mapLIE_apply (e : ∀ i, X i ≃ₗᵢ[𝕜] Y i) (x : L1DirectSum 𝕜 X) (i : ι) :
    mapLIE e x i = e i (x i) :=
  mapLI_apply (fun j ↦ (e j).toLinearIsometry) x i

/-- Coordinate evaluation of `(mapLIE e).symm y` at index `i`. -/
@[simp, grind =]
theorem mapLIE_symm_apply (e : ∀ i, X i ≃ₗᵢ[𝕜] Y i) (y : L1DirectSum 𝕜 Y) (i : ι) :
    (mapLIE e).symm y i = (e i).symm (y i) :=
  mapLI_apply (fun j ↦ (e j).symm.toLinearIsometry) y i

end Functoriality

section TensorDistribution

variable {𝕜 : Type*} {E : Type*} {ι : Type*} {X : ι → Type*}
  [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

variable (𝕜 E X) in
/-- Algebraic distribution equivalence `(E ⊗[𝕜] L1DirectSum 𝕜 X) ≃ₗ[𝕜] ⨁ i, (E ⊗[𝕜] X i)`
over any `𝕜`-module `E`. -/
def tensorRightDirectSumEquiv :
    (E ⊗[𝕜] L1DirectSum 𝕜 X) ≃ₗ[𝕜] ⨁ i, (E ⊗[𝕜] X i) := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl 𝕜 E)
    (toDirectSumEquiv 𝕜 X)).trans (TensorProduct.directSumRight 𝕜 𝕜 E X)

/-- Action of `tensorRightDirectSumEquiv` on an elementary tensor `ξ ⊗ₜ[𝕜] x` at coordinate `i`.
-/
@[simp, grind =]
theorem tensorRightDirectSumEquiv_tmul (ξ : E) (x : L1DirectSum 𝕜 X) (i : ι) :
    tensorRightDirectSumEquiv 𝕜 E X (ξ ⊗ₜ[𝕜] x) i = ξ ⊗ₜ[𝕜] (x i) := by
  let _ : DecidableEq ι := Classical.decEq ι
  change (TensorProduct.directSumRight 𝕜 𝕜 E X (ξ ⊗ₜ[𝕜] x.toDirectSum)) i = ξ ⊗ₜ[𝕜] (x i)
  rw [TensorProduct.directSumRight_tmul]

/-- Action of `tensorRightDirectSumEquiv` on `ξ ⊗ₜ[𝕜] single i v`. -/
@[simp, grind =]
theorem tensorRightDirectSumEquiv_tmul_single [DecidableEq ι] (ξ : E) (i : ι) (v : X i) :
    tensorRightDirectSumEquiv 𝕜 E X (ξ ⊗ₜ[𝕜] single (𝕜 := 𝕜) i v) =
      DirectSum.lof 𝕜 ι (fun j ↦ E ⊗[𝕜] X j) i (ξ ⊗ₜ[𝕜] v) := by
  ext j
  rw [tensorRightDirectSumEquiv_tmul]
  by_cases h : j = i
  · subst h; simp [DirectSum.lof_eq_of]
  · simp [h, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ h]

/-- Inverse action of `tensorRightDirectSumEquiv` on `DirectSum.lof`. -/
@[simp, grind =]
theorem tensorRightDirectSumEquiv_symm_lof [DecidableEq ι] (i : ι) (ξ : E) (v : X i) :
    (tensorRightDirectSumEquiv 𝕜 E X).symm
        (DirectSum.lof 𝕜 ι (fun j ↦ E ⊗[𝕜] X j) i (ξ ⊗ₜ[𝕜] v)) =
      ξ ⊗ₜ[𝕜] single (𝕜 := 𝕜) i v :=
  (LinearEquiv.symm_apply_eq _).2 (tensorRightDirectSumEquiv_tmul_single ξ i v).symm

/-- `tensorRightDirectSumEquiv` intertwines `LinearMap.rTensor` coordinatewise. -/
theorem tensorRightDirectSumEquiv_rTensor {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    (f : E →ₗ[𝕜] F) (u : E ⊗[𝕜] L1DirectSum 𝕜 X) (i : ι) :
    tensorRightDirectSumEquiv 𝕜 F X (LinearMap.rTensor (L1DirectSum 𝕜 X) f u) i =
      LinearMap.rTensor (X i) f (tensorRightDirectSumEquiv 𝕜 E X u i) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => simp
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, DirectSum.add_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]

variable (𝕜 E X) in
/-- Algebraic distribution equivalence `(E ⊗[𝕜] L1DirectSum 𝕜 X) ≃ₗ[𝕜] L1DirectSum 𝕜 Z` given
componentwise linear equivalences `e : ∀ i, (E ⊗[𝕜] X i) ≃ₗ[𝕜] Z i` into normed spaces `Z i`. -/
def tensorRightEquiv {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (e : ∀ i, (E ⊗[𝕜] X i) ≃ₗ[𝕜] Z i) :
    (E ⊗[𝕜] L1DirectSum 𝕜 X) ≃ₗ[𝕜] L1DirectSum 𝕜 Z := by
  let _ : DecidableEq ι := Classical.decEq ι
  let middle : (⨁ i, E ⊗[𝕜] X i) ≃ₗ[𝕜] ⨁ i, Z i :=
    { toFun := DirectSum.lmap fun i ↦ (e i).toLinearMap
      invFun := DirectSum.lmap fun i ↦ (e i).symm.toLinearMap
      left_inv := fun y ↦ by ext i; change (e i).symm (e i (y i)) = y i; simp
      right_inv := fun z ↦ by ext i; change e i ((e i).symm (z i)) = z i; simp
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  exact ((tensorRightDirectSumEquiv 𝕜 E X).trans middle).trans (toDirectSumEquiv 𝕜 Z).symm

/-- Coordinate evaluation of `tensorRightEquiv 𝕜 E X e u` at index `i`. -/
@[simp, grind =]
theorem tensorRightEquiv_apply {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)]
    [∀ i, NormedSpace 𝕜 (Z i)] (e : ∀ i, (E ⊗[𝕜] X i) ≃ₗ[𝕜] Z i)
    (u : E ⊗[𝕜] L1DirectSum 𝕜 X) (i : ι) :
    tensorRightEquiv 𝕜 E X e u i = e i (tensorRightDirectSumEquiv 𝕜 E X u i) :=
  rfl

/-- Action of `tensorRightEquiv 𝕜 E X e` on an elementary tensor `ξ ⊗ₜ[𝕜] x`. -/
theorem tensorRightEquiv_tmul {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)]
    [∀ i, NormedSpace 𝕜 (Z i)] (e : ∀ i, (E ⊗[𝕜] X i) ≃ₗ[𝕜] Z i)
    (ξ : E) (x : L1DirectSum 𝕜 X) (i : ι) :
    tensorRightEquiv 𝕜 E X e (ξ ⊗ₜ[𝕜] x) i = e i (ξ ⊗ₜ[𝕜] (x i)) := by
  simp

/-- Action of `tensorRightEquiv 𝕜 E X e` on `(LinearMap.lTensor E (single i).toLinearMap) u`. -/
@[simp, grind =]
theorem tensorRightEquiv_lTensor_single {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)]
    [∀ i, NormedSpace 𝕜 (Z i)] (e : ∀ i, (E ⊗[𝕜] X i) ≃ₗ[𝕜] Z i)
    (i : ι) (u : E ⊗[𝕜] X i) :
    tensorRightEquiv 𝕜 E X e (LinearMap.lTensor E (single (𝕜 := 𝕜) i).toLinearMap u) =
      single (𝕜 := 𝕜) i (e i u) := by
  ext j
  rw [tensorRightEquiv_apply]
  induction u using TensorProduct.inductionOn with
  | tmul ξ v =>
      rw [LinearMap.lTensor_tmul, ContinuousLinearMap.coe_coe, tensorRightDirectSumEquiv_tmul]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, DirectSum.add_apply, add_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]

/-- Inverse image of `single i z` under `tensorRightEquiv 𝕜 E X e`. -/
@[simp, grind =]
theorem tensorRightEquiv_symm_single {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)]
    [∀ i, NormedSpace 𝕜 (Z i)] (e : ∀ i, (E ⊗[𝕜] X i) ≃ₗ[𝕜] Z i)
    (i : ι) (z : Z i) :
    (tensorRightEquiv 𝕜 E X e).symm (single (𝕜 := 𝕜) i z) =
      LinearMap.lTensor E (single (𝕜 := 𝕜) i).toLinearMap ((e i).symm z) :=
  (LinearEquiv.symm_apply_eq _).2 (by simp)

/-- Action of `tensorRightEquiv 𝕜 E X e` after `LinearMap.lTensor E (coprodLM φ)` recovers
componentwise evaluation via `coprodLM`. -/
theorem tensorRightEquiv_lTensor_coprodLM {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (e : ∀ i, (E ⊗[𝕜] X i) ≃ₗ[𝕜] Z i) (φ : ∀ i, X i →ₗ[𝕜] M)
    (u : E ⊗[𝕜] L1DirectSum 𝕜 X) :
    LinearMap.lTensor E (coprodLM φ) u =
      coprodLM (fun i ↦ (LinearMap.lTensor E (φ i)).comp (e i).symm.toLinearMap)
        (tensorRightEquiv 𝕜 E X e u) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x =>
      obtain ⟨s, hs⟩ := exists_finset_eq_sum_single x
      have hx_eq : ξ ⊗ₜ[𝕜] x = ∑ i ∈ s, ξ ⊗ₜ[𝕜] single (𝕜 := 𝕜) i (x i) := by
        nth_rw 1 [hs]
        simp [TensorProduct.tmul_sum]
      rw [hx_eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.lTensor_tmul, coprodLM_single]
      have hsingle : tensorRightEquiv 𝕜 E X e (ξ ⊗ₜ[𝕜] single (𝕜 := 𝕜) i (x i)) =
          single (𝕜 := 𝕜) i (e i (ξ ⊗ₜ[𝕜] (x i))) := by
        simpa using tensorRightEquiv_lTensor_single (𝕜 := 𝕜) e i (ξ ⊗ₜ[𝕜] (x i))
      rw [hsingle, coprodLM_single]
      simp
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]

/-- Coordinatewise `rTensor` commutation for `tensorRightEquiv`. -/
theorem tensorRightEquiv_rTensor {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    {Z₁ Z₂ : ι → Type*}
    [∀ i, NormedAddCommGroup (Z₁ i)] [∀ i, NormedSpace 𝕜 (Z₁ i)]
    [∀ i, NormedAddCommGroup (Z₂ i)] [∀ i, NormedSpace 𝕜 (Z₂ i)]
    (e₁ : ∀ i, (E ⊗[𝕜] X i) ≃ₗ[𝕜] Z₁ i) (e₂ : ∀ i, (F ⊗[𝕜] X i) ≃ₗ[𝕜] Z₂ i)
    (f : E →ₗ[𝕜] F) (u : E ⊗[𝕜] L1DirectSum 𝕜 X) (i : ι) :
    tensorRightEquiv 𝕜 F X e₂ (LinearMap.rTensor (L1DirectSum 𝕜 X) f u) i =
      e₂ i (LinearMap.rTensor (X i) f ((e₁ i).symm (tensorRightEquiv 𝕜 E X e₁ u i))) := by
  rw [tensorRightEquiv_apply, tensorRightEquiv_apply, (e₁ i).symm_apply_apply,
    tensorRightDirectSumEquiv_rTensor]

end TensorDistribution

section NonComplete

/-- The algebraic $\ell^1$-direct sum `L1DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)` is not complete over any
nontrivially normed field `𝕜`. -/
theorem not_completeSpace_nat (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ CompleteSpace (L1DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)) := by
  intro hcomp
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 : c ≠ 0 := by
    intro h0
    have : (1 : ℝ) < ‖(0 : 𝕜)‖ := h0 ▸ hc
    norm_num at this
  have hcinv_pos : 0 < ‖c‖⁻¹ := inv_pos.2 (zero_lt_one.trans hc)
  have hcinv_lt : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  let s : ℕ → L1DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) := fun N ↦
    ∑ k ∈ Finset.range N, single (𝕜 := 𝕜) k (c⁻¹ ^ k)
  have hsum_geom : Summable (fun k : ℕ ↦ ‖c‖⁻¹ ^ k) :=
    summable_geometric_of_lt_one hcinv_pos.le hcinv_lt
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have htail := Metric.cauchySeq_iff.1 hsum_geom.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N, hN⟩ := htail ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : s m - s N = ∑ k ∈ Finset.Ico N m, single (𝕜 := 𝕜) k (c⁻¹ ^ k) := by
      simp only [s]
      rw [← Finset.sum_sdiff (Finset.range_mono hm), add_sub_cancel_right]
      congr 1
      ext k
      simp [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
      tauto
    rw [hsub, norm_sum_single]
    have hsum_eq : ∑ k ∈ Finset.Ico N m, ‖c⁻¹ ^ k‖ =
        dist (∑ k ∈ Finset.range m, ‖c‖⁻¹ ^ k) (∑ k ∈ Finset.range N, ‖c‖⁻¹ ^ k) := by
      rw [Real.dist_eq, abs_of_nonneg (by
        rw [sub_nonneg]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
          fun _ _ _ ↦ by positivity)]
      have hdiff : ∑ k ∈ Finset.range m, ‖c‖⁻¹ ^ k - ∑ k ∈ Finset.range N, ‖c‖⁻¹ ^ k =
          ∑ k ∈ Finset.Ico N m, ‖c‖⁻¹ ^ k := by
        rw [← Finset.sum_sdiff (Finset.range_mono hm), add_sub_cancel_right]
        congr 1
        ext k
        simp [Finset.mem_sdiff, Finset.mem_range]
        tauto
      rw [hdiff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_pow, norm_inv]
    rw [hsum_eq]
    exact hN m hm N le_rfl
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  have hx_coord (k : ℕ) : x k = c⁻¹ ^ k := by
    have ht : Tendsto (fun N ↦ s N k) atTop (𝓝 (x k)) :=
      ((proj 𝕜 (fun _ : ℕ ↦ 𝕜) k).continuous.tendsto x).comp hx
    have hev : ∀ᶠ N in atTop, s N k = c⁻¹ ^ k := by
      rw [eventually_atTop]
      refine ⟨k + 1, fun N hN ↦ ?_⟩
      change (∑ j ∈ Finset.range N, single (𝕜 := 𝕜) j (c⁻¹ ^ j)) k = c⁻¹ ^ k
      rw [sum_apply, Finset.sum_eq_single k]
      · simp
      · exact fun j _ hjk ↦ single_eq_of_ne hjk.symm _
      · exact fun hk ↦ (hk (Finset.mem_range.2 (by omega))).elim
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hne : ∀ k : ℕ, x k ≠ 0 := fun k ↦ by
    rw [hx_coord k]
    exact pow_ne_zero k (inv_ne_zero hc0)
  exact Set.infinite_univ.not_finite (x.finite_support.subset fun k _ ↦ hne k)

/-- On `ℕ`, `toLp 𝕜 (fun _ : ℕ ↦ 𝕜)` is a dense isometric embedding that is not surjective. -/
theorem not_surjective_toLp_nat (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ Function.Surjective (toLp 𝕜 (fun _ : ℕ ↦ 𝕜)) := by
  intro hsurj
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 : c ≠ 0 := by
    intro h0
    have : (1 : ℝ) < ‖(0 : 𝕜)‖ := h0 ▸ hc
    norm_num at this
  have hcinv_lt : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hmem : Memℓp (fun k : ℕ ↦ c⁻¹ ^ k) 1 := by
    refine memℓp_gen ?_
    rw [ENNReal.toReal_one]
    simp_rw [Real.rpow_one, norm_pow, norm_inv]
    exact summable_geometric_of_lt_one (inv_nonneg.2 (norm_nonneg c)) hcinv_lt
  obtain ⟨x, hx⟩ := hsurj ⟨fun k ↦ c⁻¹ ^ k, hmem⟩
  have hx_coord (k : ℕ) : x k = c⁻¹ ^ k := by
    have := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ f k) hx
    simpa using this
  have hne : ∀ k : ℕ, x k ≠ 0 := fun k ↦ by
    rw [hx_coord k]
    exact pow_ne_zero k (inv_ne_zero hc0)
  exact Set.infinite_univ.not_finite (x.finite_support.subset fun k _ ↦ hne k)

end NonComplete

end L1DirectSum

end NormedSpace

end
