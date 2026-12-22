module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Data.Finsupp.BigOperators
public import PaperLib.Analysis.LipschitzFree.LipZero

/-!
# Lipschitz-Free Spaces and Universal Linearization

This module defines the real Banach space `LipschitzFree M o` ($\mathcal{F}(M)$) associated with a
pointed pseudometric space $(M, o)$, realized as the norm closure of the linear span of the Dirac
evaluation functionals inside the strong dual `StrongDual ℝ (LipZeroMap M o ℝ)`.

We prove that the Dirac embedding `LipschitzFree.dirac: M → LipschitzFree M o` is an isometry
mapping `o` to `0`, establish the universal linearization property producing an onto linear
isometry `LipschitzFree.liftEquiv: LipZeroMap M o X ≃ₗᵢ[ℝ] (LipschitzFree M o →L[ℝ] X)` for any
real Banach space `X`, specialize to `X = ℝ` to exhibit `LipschitzFree M o` as an isometric
predual of `LipZeroMap M o ℝ`, and prove via sharp McShane--Whitney extension that every subset
`N ⊆ M` containing `o` induces a linear isometric embedding
`LipschitzFree.mapSubtype: LipschitzFree N ⟨o, ho⟩ →ₗᵢ[ℝ] LipschitzFree M o`.

## Main declarations

* `LipschitzFree.diracInDual`, `LipschitzFree.diracSpan`, `LipschitzFree`: Dirac evaluation in
  `StrongDual ℝ (LipZeroMap M o ℝ)`, its linear span, and its norm closure $\mathcal{F}(M)$.
* `LipschitzFree.dirac`, `LipschitzFree.dirac_basepoint`, `LipschitzFree.norm_dirac`,
  `LipschitzFree.dist_dirac`, `LipschitzFree.isometry_dirac`, `LipschitzFree.dirac_injective`:
  the isometric Dirac map $\delta: M \to \mathcal{F}(M)$.
* `LipschitzFree.denseRange_finsuppDirac`, `LipschitzFree.ext_dirac`: density of finite linear
  combinations of Dirac masses and extensionality of continuous linear operators on
  `LipschitzFree M o`.
* `LipschitzFree.lift`, `LipschitzFree.lift_dirac`, `LipschitzFree.norm_lift`,
  `LipschitzFree.liftEquiv`: universal linearization `T_f: LipschitzFree M o →L[ℝ] X` and the
  surjective linear isometry `LipZeroMap M o X ≃ₗᵢ[ℝ] (LipschitzFree M o →L[ℝ] X)`.
* `LipschitzFree.dualEquiv`: canonical isometric duality
  `StrongDual ℝ (LipschitzFree M o) ≃ₗᵢ[ℝ] LipZeroMap M o ℝ`.
* `LipschitzFree.map`, `LipschitzFree.mapSubtype`: functoriality of `LipschitzFree` and isometric
  embedding $\mathcal{F}(N) \hookrightarrow \mathcal{F}(M)$ for subsets $N \subseteq M$ containing
  the basepoint.

## Source correspondence

* — `LipschitzFree`, `LipschitzFree.liftEquiv`,
  `LipschitzFree.dualEquiv`.
* — `LipschitzFree.diracInDual`, `LipschitzFree.diracSpan`,
  `LipschitzFree`, `LipschitzFree.dirac`.
* — `LipschitzFree.isometry_dirac`,
  `LipschitzFree.dirac_injective`, `LipschitzFree.lift`, `LipschitzFree.lift_dirac`,
  `LipschitzFree.norm_lift`, `LipschitzFree.liftEquiv`, `LipschitzFree.dualEquiv`,
  `LipschitzFree.mapSubtype`.
* — `LipschitzFree.lift_idReal_dirac_one`,
  `LipschitzFree.norm_lift_idReal`.

## References

* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped BigOperators NNReal

universe u v w

namespace LipschitzFree

section Definition

variable {M : Type u} [PseudoMetricSpace M]

/-- Raw Dirac evaluation functional $\langle \delta(x), f \rangle = f(x)$ in the strong dual of
`LipZeroMap M o ℝ`. -/
noncomputable def diracInDual (o x : M) : StrongDual ℝ (LipZeroMap M o ℝ) :=
  LipZeroMap.eval x

@[simp]
lemma diracInDual_apply (o x : M) (f : LipZeroMap M o ℝ) :
    diracInDual o x f = f x :=
  rfl

@[simp]
lemma diracInDual_basepoint (o : M) : diracInDual o o = 0 :=
  LipZeroMap.eval_basepoint

/-- Distance identity for raw Dirac evaluations in `StrongDual ℝ (LipZeroMap M o ℝ)`. -/
theorem dist_diracInDual (o x y : M) :
    dist (diracInDual o x) (diracInDual o y) = dist x y := by
  rw [dist_eq_norm]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun f ↦ ?_
    simpa only [sub_apply, diracInDual_apply, Real.norm_eq_abs, ← dist_eq_norm,
      mul_comm] using f.dist_apply_le x y
  · let g : LipZeroMap M o ℝ := LipZeroMap.distSubSMul y (1 : ℝ)
    have hg_le : ‖g‖ ≤ 1 := by
      simpa using LipZeroMap.norm_distSubSMul_le (o := o) y (1 : ℝ)
    have hval : (diracInDual o x - diracInDual o y) g = dist x y := by
      simp [g, LipZeroMap.distSubSMul_apply]
    calc dist x y
      _ ≤ |dist x y| := le_abs_self _
      _ = ‖(diracInDual o x - diracInDual o y) g‖ := by rw [← hval, Real.norm_eq_abs]
      _ ≤ ‖diracInDual o x - diracInDual o y‖ * ‖g‖ :=
        (diracInDual o x - diracInDual o y).le_opNorm g
      _ ≤ ‖diracInDual o x - diracInDual o y‖ * 1 :=
        mul_le_mul_of_nonneg_left hg_le (norm_nonneg _)
      _ = ‖diracInDual o x - diracInDual o y‖ := mul_one _

end Definition

/-- The uncompleted Arens--Eells subspace spanned by Dirac evaluations inside
`StrongDual ℝ (LipZeroMap M o ℝ)`. -/
noncomputable def diracSpan (M : Type u) [PseudoMetricSpace M] (o : M) :
    Submodule ℝ (StrongDual ℝ (LipZeroMap M o ℝ)) :=
  Submodule.span ℝ (range (diracInDual o))

end LipschitzFree

/-- The *Lipschitz-free space* (or *Arens--Eells space*) $\mathcal{F}(M)$ over a pointed
pseudometric space `(M, o)`, defined as the norm closure of the linear span of Dirac evaluations in
`StrongDual ℝ (LipZeroMap M o ℝ)`. Because `StrongDual ℝ (LipZeroMap M o ℝ)` is complete and
`Submodule.topologicalClosure` is closed, `LipschitzFree M o` inherits a canonical real Banach
space structure. -/
abbrev LipschitzFree (M : Type u) [PseudoMetricSpace M] (o : M) : Type u :=
  (LipschitzFree.diracSpan M o).topologicalClosure

namespace LipschitzFree

section DiracAndDensity

variable {M : Type u} [PseudoMetricSpace M] {o : M}

/-- Canonical Dirac evaluation $\delta(x) \in \mathcal{F}(M)$ at `x : M`. -/
noncomputable def dirac (o x : M) : LipschitzFree M o :=
  ⟨diracInDual o x,
    Submodule.le_topologicalClosure (diracSpan M o) (Submodule.subset_span ⟨x, rfl⟩)⟩

@[simp]
lemma coe_dirac (o x : M) :
    ((dirac o x : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) = diracInDual o x :=
  rfl

/-- Pairing a dual element `μ : LipschitzFree M o` with a scalar pointed Lipschitz function
`f : LipZeroMap M o ℝ`. -/
@[simp]
lemma coe_dirac_apply (o x : M) (f : LipZeroMap M o ℝ) :
    ((dirac o x : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)) f = f x :=
  rfl

/-- The Dirac evaluation at the basepoint `o` is `0`. -/
@[simp]
theorem dirac_basepoint (o : M) : dirac o o = 0 := by
  ext f
  simp

/-- Distance between Dirac evaluations equals distance in `M`:
`dist (dirac o x) (dirac o y) = dist x y`. -/
@[simp]
theorem dist_dirac (o x y : M) : dist (dirac o x) (dirac o y) = dist x y :=
  dist_diracInDual o x y

/-- Norm of a raw Dirac evaluation: `‖diracInDual o x‖ = dist x o`. -/
@[simp]
theorem norm_diracInDual (o x : M) : ‖diracInDual o x‖ = dist x o := by
  simpa only [diracInDual_basepoint, dist_zero_right] using dist_diracInDual o x o

/-- Norm of a single Dirac evaluation: `‖dirac o x‖ = dist x o`. -/
theorem norm_dirac (o x : M) : ‖dirac o x‖ = dist x o :=
  norm_diracInDual o x

/-- The Dirac map `dirac o : M → LipschitzFree M o` is a global isometry. -/
theorem isometry_dirac (o : M) : Isometry (dirac o) :=
  Isometry.of_dist_eq (dist_dirac o)

/-- `dirac o` is `1`-Lipschitz. -/
theorem lipschitzWith_dirac (o : M) : LipschitzWith 1 (dirac o) :=
  (isometry_dirac o).lipschitzWith

end DiracAndDensity

section MetricInjective

/-- On a separated metric space `M`, `dirac o : M → LipschitzFree M o` is injective. -/
theorem dirac_injective {M : Type u} [MetricSpace M] (o : M) :
    Function.Injective (dirac o) :=
  (isometry_dirac o).injective

end MetricInjective

section DiracDensity

variable {M : Type u} [PseudoMetricSpace M] {o : M}

/-- Linear combination map `(M →₀ ℝ) →ₗ[ℝ] LipschitzFree M o` sending `single x 1` to
`dirac o x`. -/
noncomputable def finsuppDirac (o : M) : (M →₀ ℝ) →ₗ[ℝ] LipschitzFree M o :=
  Finsupp.linearCombination ℝ (dirac o)

@[simp]
lemma finsuppDirac_single (o x : M) (c : ℝ) :
    finsuppDirac o (Finsupp.single x c) = c • dirac o x :=
  Finsupp.linearCombination_single (R := ℝ) (v := dirac o) (a := x) c

/-- Finite linear combinations of Dirac masses are norm-dense in `LipschitzFree M o`. -/
theorem denseRange_finsuppDirac (o : M) : DenseRange (finsuppDirac o) := by
  rw [DenseRange]
  refine dense_iff_closure_eq.mpr (Set.Subset.antisymm (subset_univ _) fun μ _ ↦ ?_)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono ?_ μ.property
  rintro ν hν
  rw [diracSpan, ← Finsupp.range_linearCombination] at hν
  rcases hν with ⟨c, rfl⟩
  refine ⟨finsuppDirac o c, ⟨c, rfl⟩, ?_⟩
  change ((diracSpan M o).topologicalClosure.subtype.comp (finsuppDirac o)) c = _
  congr 1
  ext x
  simp [finsuppDirac]

/-- Two continuous linear operators out of `LipschitzFree M o` into a Hausdorff space agree if and
only if they agree on `dirac o x` for every `x : M`. -/
theorem ext_dirac {X : Type v} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [T2Space X]
    {S T : LipschitzFree M o →L[ℝ] X} (h : ∀ x : M, S (dirac o x) = T (dirac o x)) :
    S = T := by
  have hfin : ∀ μ ∈ range (finsuppDirac o), S μ = T μ := by
    rintro _ ⟨c, rfl⟩
    change S.toLinearMap.comp (finsuppDirac o) c = T.toLinearMap.comp (finsuppDirac o) c
    congr 1
    ext x
    simpa [finsuppDirac] using h x
  ext μ
  exact (denseRange_finsuppDirac o).induction hfin
    (isClosed_eq S.continuous T.continuous) μ

end DiracDensity

section UniversalLinearization

variable {M : Type u} [PseudoMetricSpace M] {o : M}
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Finitely supported evaluation `(M →₀ ℝ) →ₗ[ℝ] X` associated with `f : LipZeroMap M o X`. -/
noncomputable def finsuppEval (f : LipZeroMap M o X) : (M →₀ ℝ) →ₗ[ℝ] X :=
  Finsupp.linearCombination ℝ (f : M → X)

private theorem norm_finsuppEval_le (f : LipZeroMap M o X) (c : M →₀ ℝ) :
    ‖finsuppEval f c‖ ≤ ‖f‖ * ‖finsuppDirac o c‖ := by
  obtain ⟨x', hx'norm, hx'val⟩ := exists_dual_vector'' ℝ (finsuppEval f c)
  have hcomp_norm : ‖LipZeroMap.compLeft x' f‖ ≤ ‖f‖ := by
    calc ‖LipZeroMap.compLeft x' f‖
      _ ≤ ‖LipZeroMap.compLeft (M := M) (o := o) x'‖ * ‖f‖ :=
        (LipZeroMap.compLeft x').le_opNorm f
      _ ≤ ‖x'‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_right (LipZeroMap.norm_compLeft_le x') (norm_nonneg f)
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hx'norm (norm_nonneg f)
      _ = ‖f‖ := one_mul _
  have hpair :
      x' (finsuppEval f c) =
        ((finsuppDirac o c : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ))
          (LipZeroMap.compLeft x' f) := by
    let φ₁ : (M →₀ ℝ) →ₗ[ℝ] ℝ := x'.toLinearMap.comp (finsuppEval f)
    let φ₂ : (M →₀ ℝ) →ₗ[ℝ] ℝ :=
      ((ContinuousLinearMap.apply ℝ ℝ (LipZeroMap.compLeft x' f)).toLinearMap.comp
        (diracSpan M o).topologicalClosure.subtype).comp (finsuppDirac o)
    have hφ : φ₁ = φ₂ := by
      ext x
      simp [φ₁, φ₂, finsuppEval, finsuppDirac]
    exact DFunLike.congr_fun hφ c
  calc ‖finsuppEval f c‖
    _ = x' (finsuppEval f c) := hx'val.symm
    _ ≤ |x' (finsuppEval f c)| := le_abs_self _
    _ = ‖((finsuppDirac o c : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ))
          (LipZeroMap.compLeft x' f)‖ := by
      rw [hpair, Real.norm_eq_abs]
    _ ≤ ‖((finsuppDirac o c : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ))‖ *
          ‖LipZeroMap.compLeft x' f‖ :=
      ((finsuppDirac o c : LipschitzFree M o) : StrongDual ℝ (LipZeroMap M o ℝ)).le_opNorm _
    _ = ‖finsuppDirac o c‖ * ‖LipZeroMap.compLeft x' f‖ := rfl
    _ ≤ ‖finsuppDirac o c‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_left hcomp_norm (norm_nonneg _)
    _ = ‖f‖ * ‖finsuppDirac o c‖ := mul_comm _ _

variable [CompleteSpace X]

/-- Universal linearization of a basepoint-preserving Lipschitz map `f : LipZeroMap M o X` into a
real Banach space `X`, giving the unique continuous linear operator `LipschitzFree M o →L[ℝ] X`
that sends `dirac o x` to `f x`. -/
noncomputable def lift (f : LipZeroMap M o X) : LipschitzFree M o →L[ℝ] X :=
  (finsuppEval f).extendOfNorm (finsuppDirac o)

/-- `lift f` sends `dirac o x` to `f x` for every `x : M`. -/
@[simp]
theorem lift_dirac (f : LipZeroMap M o X) (x : M) :
    lift f (dirac o x) = f x := by
  have h := LinearMap.extendOfNorm_eq (denseRange_finsuppDirac o)
    ⟨‖f‖, norm_finsuppEval_le f⟩ (Finsupp.single x 1)
  simpa [lift, finsuppDirac, finsuppEval] using h

/-- Restricting a continuous linear operator `T : LipschitzFree M o →L[ℝ] X` along `dirac o`
yields a pointed Lipschitz map `unlift T : LipZeroMap M o X` of norm at most `‖T‖`. -/
noncomputable def unlift {Y : Type v} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : LipschitzFree M o →L[ℝ] Y) : LipZeroMap M o Y :=
  LipZeroMap.mkOfIsLipschitz (fun x ↦ T (dirac o x))
    (T.lipschitzWith.isLipschitz.comp (lipschitzWith_dirac o).isLipschitz)
    (by simp)

@[simp]
lemma unlift_apply {Y : Type v} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : LipschitzFree M o →L[ℝ] Y) (x : M) :
    unlift T x = T (dirac o x) :=
  rfl

/-- `unlift T` has Lipschitz norm at most `‖T‖`. -/
theorem norm_unlift_le {Y : Type v} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : LipschitzFree M o →L[ℝ] Y) : ‖unlift T‖ ≤ ‖T‖ := by
  refine (LipZeroMap.norm_le_iff (norm_nonneg T)).mpr fun x y ↦ ?_
  calc ‖T (dirac o x) - T (dirac o y)‖
    _ = ‖T (dirac o x - dirac o y)‖ := by rw [← map_sub]
    _ ≤ ‖T‖ * ‖dirac o x - dirac o y‖ := T.le_opNorm _
    _ = ‖T‖ * dist x y := by rw [← dist_eq_norm, dist_dirac]

@[simp]
theorem unlift_lift (f : LipZeroMap M o X) : unlift (lift f) = f := by
  ext x
  simp

@[simp]
theorem lift_unlift (T : LipschitzFree M o →L[ℝ] X) : lift (unlift T) = T :=
  ext_dirac fun x ↦ by simp

/-- Uniqueness of the linearization: any continuous linear operator `T : LipschitzFree M o →L[ℝ] X`
satisfying `T (dirac o x) = f x` for all `x : M` equals `lift f`. -/
theorem eq_lift_of_forall_dirac {f : LipZeroMap M o X} {T : LipschitzFree M o →L[ℝ] X}
    (h : ∀ x : M, T (dirac o x) = f x) : T = lift f :=
  ext_dirac fun x ↦ by rw [h x, lift_dirac]

/-- Exact operator norm preservation: `‖lift f‖ = ‖f‖`. -/
@[simp]
theorem norm_lift (f : LipZeroMap M o X) : ‖lift f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [lift]
    exact LinearMap.opNorm_extendOfNorm_le (denseRange_finsuppDirac o) (norm_nonneg f)
      (norm_finsuppEval_le f)
  · simpa only [unlift_lift] using norm_unlift_le (lift f)

/-- Universal linearization equivalence: `f ↦ lift f` is a surjective linear isometry
`LipZeroMap M o X ≃ₗᵢ[ℝ] (LipschitzFree M o →L[ℝ] X)` with inverse `unlift`. -/
noncomputable def liftEquiv : LipZeroMap M o X ≃ₗᵢ[ℝ] (LipschitzFree M o →L[ℝ] X) where
  toFun := lift
  invFun := unlift
  map_add' f g := ext_dirac fun x ↦ by simp
  map_smul' c f := ext_dirac fun x ↦ by simp
  left_inv := unlift_lift
  right_inv := lift_unlift
  norm_map' := norm_lift

@[simp]
lemma liftEquiv_apply (f : LipZeroMap M o X) : liftEquiv f = lift f :=
  rfl

@[simp]
lemma liftEquiv_symm_apply (T : LipschitzFree M o →L[ℝ] X) : liftEquiv.symm T = unlift T :=
  rfl

end UniversalLinearization

section DualEquiv

/-- Canonical surjective linear isometry between the strong dual of `LipschitzFree M o` and the
pointed scalar Lipschitz space `LipZeroMap M o ℝ`, exhibiting `LipschitzFree M o` as an isometric
predual of `LipZeroMap M o ℝ`. -/
noncomputable def dualEquiv (M : Type u) [PseudoMetricSpace M] (o : M) :
    StrongDual ℝ (LipschitzFree M o) ≃ₗᵢ[ℝ] LipZeroMap M o ℝ :=
  (liftEquiv (M := M) (o := o) (X := ℝ)).symm

@[simp]
lemma dualEquiv_apply {M : Type u} [PseudoMetricSpace M] {o : M}
    (ψ : StrongDual ℝ (LipschitzFree M o)) (x : M) :
    dualEquiv M o ψ x = ψ (dirac o x) :=
  rfl

@[simp]
lemma dualEquiv_symm_dirac {M : Type u} [PseudoMetricSpace M] {o : M}
    (f : LipZeroMap M o ℝ) (x : M) :
    (dualEquiv M o).symm f (dirac o x) = f x :=
  lift_dirac f x

/-- Agreement between `dualEquiv.symm f` and the ambient dual evaluation on `LipschitzFree M o`. -/
theorem dualEquiv_symm_eq_eval {M : Type u} [PseudoMetricSpace M] {o : M}
    (f : LipZeroMap M o ℝ) (μ : LipschitzFree M o) :
    (dualEquiv M o).symm f μ = (μ : StrongDual ℝ (LipZeroMap M o ℝ)) f := by
  let S : StrongDual ℝ (LipschitzFree M o) := (dualEquiv M o).symm f
  let T : StrongDual ℝ (LipschitzFree M o) :=
    (ContinuousLinearMap.apply ℝ ℝ f).comp
      (diracSpan M o).topologicalClosure.subtypeL
  have hST : S = T := ext_dirac fun x ↦ by simp [S, T]
  exact DFunLike.congr_fun hST μ

end DualEquiv

section FunctorialityAndSubspaces

variable {M : Type u} [PseudoMetricSpace M] {o : M}
  {N : Type w} [PseudoMetricSpace N] {o' : N}

/-- Functorial pushforward `LipschitzFree.map φ : LipschitzFree N o' →L[ℝ] LipschitzFree M o`
induced by a basepoint-preserving Lipschitz map `φ : N → M` (`φ o' = o`). -/
noncomputable def map (φ : N → M) (hφ : IsLipschitz φ) (ho : φ o' = o) :
    LipschitzFree N o' →L[ℝ] LipschitzFree M o :=
  lift (LipZeroMap.mkOfIsLipschitz (dirac o ∘ φ)
    ((lipschitzWith_dirac o).isLipschitz.comp hφ)
    (by simp [Function.comp_apply, ho]))

@[simp]
theorem map_dirac (φ : N → M) (hφ : IsLipschitz φ) (ho : φ o' = o) (x : N) :
    map φ hφ ho (dirac o' x) = dirac o (φ x) :=
  lift_dirac _ x

/-- `LipschitzFree.map φ` has operator norm at most `Metric.lipschitzSeminorm φ`. -/
theorem norm_map_le (φ : N → M) (hφ : IsLipschitz φ) (ho : φ o' = o) :
    ‖map φ hφ ho‖ ≤ lipschitzSeminorm φ := by
  rw [map, norm_lift]
  refine (LipZeroMap.norm_le_iff (lipschitzSeminorm_nonneg φ)).mpr fun x y ↦ ?_
  simpa only [LipZeroMap.coe_mkOfIsLipschitz, Function.comp_apply, ← dist_eq_norm, dist_dirac]
    using dist_le_lipschitzSeminorm_mul_dist hφ x y

/-- Every subset `s : Set M` containing the basepoint `o` induces a canonical linear isometric
embedding `LipschitzFree s ⟨o, ho⟩ →ₗᵢ[ℝ] LipschitzFree M o` sending `dirac ⟨o, ho⟩ x` to
`dirac o x.1`, proved via sharp McShane--Whitney extension of real Lipschitz functions. -/
noncomputable def mapSubtype (s : Set M) (ho : o ∈ s) :
    LipschitzFree s ⟨o, ho⟩ →ₗᵢ[ℝ] LipschitzFree M o where
  toLinearMap := (map (o := o) (o' := (⟨o, ho⟩ : s)) Subtype.val
    (LipschitzWith.subtypeVal s).isLipschitz rfl).toLinearMap
  norm_map' μ := by
    let ι := map (o := o) (o' := (⟨o, ho⟩ : s)) Subtype.val
      (LipschitzWith.subtypeVal s).isLipschitz rfl
    change ‖ι μ‖ = ‖μ‖
    refine le_antisymm ?_ ?_
    · have h1 : ‖ι‖ ≤ 1 :=
        (norm_map_le _ _ _).trans (lipschitzSeminorm_le_coe (LipschitzWith.subtypeVal s))
      calc ‖ι μ‖
        _ ≤ ‖ι‖ * ‖μ‖ := ι.le_opNorm μ
        _ ≤ 1 * ‖μ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg μ)
        _ = ‖μ‖ := one_mul _
    · obtain ⟨ψ, hψ_norm, hψ_val⟩ := exists_dual_vector'' ℝ μ
      let g : LipZeroMap s ⟨o, ho⟩ ℝ := dualEquiv s ⟨o, ho⟩ ψ
      have hg_norm : ‖g‖ ≤ 1 := by simpa [g] using hψ_norm
      obtain ⟨Graw, hGlip, hGsemi, hGext⟩ := g.isLipschitz.exists_extension_lipschitzSeminorm_eq
      have hGo : Graw o = 0 := by
        simpa using hGext ⟨o, ho⟩
      let G : LipZeroMap M o ℝ := LipZeroMap.mkOfIsLipschitz Graw hGlip hGo
      have hG_norm : ‖G‖ ≤ 1 := by
        rw [LipZeroMap.norm_def, LipZeroMap.coe_mkOfIsLipschitz, hGsemi, ← LipZeroMap.norm_def]
        exact hg_norm
      let Ψ : StrongDual ℝ (LipschitzFree M o) := (dualEquiv M o).symm G
      have hΨ_norm : ‖Ψ‖ ≤ 1 := by simpa [Ψ] using hG_norm
      have hcomp : Ψ.comp ι = ψ := by
        refine ext_dirac fun x ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ι, map_dirac, Ψ, dualEquiv_symm_dirac, G,
          LipZeroMap.mkOfIsLipschitz_apply, hGext x]
        rfl
      calc ‖μ‖
        _ = ψ μ := hψ_val.symm
        _ = Ψ (ι μ) := by rw [← hcomp]; rfl
        _ ≤ |Ψ (ι μ)| := le_abs_self _
        _ = ‖Ψ (ι μ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Ψ‖ * ‖ι μ‖ := Ψ.le_opNorm (ι μ)
        _ ≤ 1 * ‖ι μ‖ := mul_le_mul_of_nonneg_right hΨ_norm (norm_nonneg _)
        _ = ‖ι μ‖ := one_mul _

@[simp]
theorem mapSubtype_dirac (s : Set M) (ho : o ∈ s) (x : s) :
    mapSubtype s ho (dirac ⟨o, ho⟩ x) = dirac o x.val :=
  map_dirac _ _ _ x

end FunctorialityAndSubspaces

section Witnesses

/-- Concrete linearization evaluation on `ℝ`: `lift LipZeroMap.idReal (dirac 0 1) = 1`. -/
theorem lift_idReal_dirac_one :
    lift LipZeroMap.idReal (dirac (0 : ℝ) (1 : ℝ)) = 1 :=
  lift_dirac LipZeroMap.idReal 1

/-- Concrete norm evaluation on `ℝ`: `‖lift LipZeroMap.idReal‖ = 1`. -/
theorem norm_lift_idReal :
    ‖lift LipZeroMap.idReal‖ = 1 := by
  rw [norm_lift, LipZeroMap.norm_idReal]

end Witnesses

end LipschitzFree
