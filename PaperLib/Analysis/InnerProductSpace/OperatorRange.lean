module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
public import TauCeti.Analysis.Normed.Operator.Extend

import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Operator Range Spaces and Contractive Inclusions

Hilbert-space structure on `OperatorRangeSpace B` (`B : E →L[𝕜] K`), de Branges–Rovnyak spaces
`OperatorRangeSpace (CFC.sqrt A)` (`0 ≤ A ≤ 1`), orthogonal projection specialization, and the
unitary characterization of contractive Hilbert-space inclusions.

## Main declarations

* `ContinuousLinearMap.OperatorRangeSpace`, `orthoKerEquiv`, `rangeMap`, `inclusion`: operator
  range space `ran B`, unitary equivalence with `(ker B)ᗮ`, `rangeMap B`, and `inclusion B`.
* `ContinuousLinearMap.OperatorRangeSpace.ofApply`, `restrictOp`, `closureRangeEquiv`,
  `existsUnique_contractiveRangeEquiv`: space `ran A^{1/2}`, restriction, and contractive converse.
* `IsStarProjection.cfcSqrt_eq_self`, `IsStarProjection.starProjection_closure_range`,
  `ContinuousLinearMap.OperatorRangeSpace.inner_eq_ambient_of_isStarProjection`: projection case.

## References

* L. de Branges, *Complementation in Krein spaces*, Trans. Amer. Math. Soc. 305 (1988), 277–291.
* M. Dritschel and J. Rovnyak, *Extension theorems for contraction operators on Krein spaces*,
  Oper. Theory Adv. Appl. 47 (1990), 221–305.
* P. A. Fillmore and J. P. Williams, *On operator ranges*, Adv. Math. 7 (1971), 254–281.
* Seppo Hassi, Henk de Snoo, *Complementation and Lebesgue type decompositions of linear
  operators and relations*, arXiv:2308.09408 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### General Operator Range Hilbert Spaces -/

section OperatorRangeDef

variable {𝕜 E K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- The operator range space `ran B` of `B : E →L[𝕜] K`, carrying `LinearMap.range B.toLinearMap`
and endowed (when `E` is complete) with the Hilbert-space structure transferred from `(ker B)ᗮ`. -/
structure OperatorRangeSpace (B : E →L[𝕜] K) : Type _ where
  /-- Construct an element of `OperatorRangeSpace B` from `LinearMap.range B.toLinearMap`. -/
  ofRange ::
  /-- The underlying vector in `LinearMap.range B.toLinearMap`. -/
  toRange : ↥(LinearMap.range B.toLinearMap)

namespace OperatorRangeSpace

variable {B : E →L[𝕜] K}

instance : CoeOut (OperatorRangeSpace B) K where coe x := x.toRange.val

/-- Construct an element of `OperatorRangeSpace B` from `y : K` and `hy : y ∈ ran B`. -/
def ofMem (B : E →L[𝕜] K) (y : K) (hy : y ∈ LinearMap.range B.toLinearMap) :
    OperatorRangeSpace B := ofRange ⟨y, hy⟩

/-- Every element of `OperatorRangeSpace B` coerces into `LinearMap.range B.toLinearMap`. -/
theorem mem_range (x : OperatorRangeSpace B) : (x : K) ∈ LinearMap.range B.toLinearMap :=
  x.toRange.property

@[simp, grind =] theorem coe_ofRange (y : ↥(LinearMap.range B.toLinearMap)) :
    ((ofRange y : OperatorRangeSpace B) : K) = (y : K) := rfl

@[simp, grind =] theorem coe_ofMem (y : K) (hy : y ∈ LinearMap.range B.toLinearMap) :
    ((ofMem B y hy : OperatorRangeSpace B) : K) = y := rfl

@[simp] theorem ofRange_toRange (x : OperatorRangeSpace B) :
    ofRange x.toRange = x := by cases x; rfl

@[simp] theorem toRange_ofRange (y : ↥(LinearMap.range B.toLinearMap)) :
    (ofRange y).toRange = y := rfl

theorem coe_injective : Function.Injective (fun x : OperatorRangeSpace B ↦ (x : K)) := by
  intro x y h; cases x; cases y; congr 1; exact Subtype.ext h

@[ext] theorem ext {x y : OperatorRangeSpace B} (h : (x : K) = (y : K)) : x = y := coe_injective h

theorem toRange_injective : Function.Injective (toRange (B := B)) := by
  intro x y h; cases x; cases y; congr 1

instance instAddCommGroup : AddCommGroup (OperatorRangeSpace B) where
  zero := ofRange 0
  add x y := ofRange (x.toRange + y.toRange)
  neg x := ofRange (-x.toRange)
  sub x y := ofRange (x.toRange - y.toRange)
  nsmul n x := ofRange (n • x.toRange)
  zsmul z x := ofRange (z • x.toRange)
  add_assoc _ _ _ := toRange_injective (add_assoc _ _ _)
  zero_add _ := toRange_injective (zero_add _)
  add_zero _ := toRange_injective (add_zero _)
  neg_add_cancel _ := toRange_injective (neg_add_cancel _)
  add_comm _ _ := toRange_injective (add_comm _ _)
  nsmul_zero _ := toRange_injective (zero_nsmul _)
  nsmul_succ _ _ := toRange_injective (succ_nsmul _ _)
  zsmul_zero' _ := toRange_injective (zero_zsmul _)
  zsmul_succ' n a := toRange_injective (by
    change ((n.succ : ℤ) • a.toRange) = (n : ℤ) • a.toRange + a.toRange
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := toRange_injective (by
    change Int.negSucc n • a.toRange = -((n.succ : ℤ) • a.toRange)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  sub_eq_add_neg _ _ := toRange_injective (sub_eq_add_neg _ _)

instance instModule : Module 𝕜 (OperatorRangeSpace B) where
  smul c x := ofRange (c • x.toRange)
  one_smul _ := toRange_injective (one_smul 𝕜 _)
  mul_smul _ _ _ := toRange_injective (mul_smul _ _ _)
  smul_zero _ := toRange_injective (smul_zero _)
  smul_add _ _ _ := toRange_injective (smul_add _ _ _)
  add_smul _ _ _ := toRange_injective (add_smul _ _ _)
  zero_smul _ := toRange_injective (zero_smul 𝕜 _)

@[simp, grind =] theorem coe_zero : ((0 : OperatorRangeSpace B) : K) = 0 := rfl

@[simp, grind =] theorem coe_add (x y : OperatorRangeSpace B) :
    ((x + y : OperatorRangeSpace B) : K) = x + y := rfl

@[simp, grind =] theorem coe_neg (x : OperatorRangeSpace B) :
    ((-x : OperatorRangeSpace B) : K) = -x := rfl

@[simp, grind =] theorem coe_sub (x y : OperatorRangeSpace B) :
    ((x - y : OperatorRangeSpace B) : K) = x - y := rfl

@[simp, grind =] theorem coe_smul (c : 𝕜) (x : OperatorRangeSpace B) :
    ((c • x : OperatorRangeSpace B) : K) = c • (x : K) := rfl

section CompleteDomain

variable [CompleteSpace E]

private lemma completeSpace_ker (B : E →L[𝕜] K) : CompleteSpace ↥(LinearMap.ker B.toLinearMap) :=
  B.isClosed_ker.completeSpace_coe

variable (B) in
/-- Algebraic linear equivalence from `(ker B)ᗮ` onto `OperatorRangeSpace B` sending `u ↦ B u`. -/
def orthoKerLinearEquiv : ↥(LinearMap.ker B.toLinearMap)ᗮ ≃ₗ[𝕜] OperatorRangeSpace B :=
  let f : ↥(LinearMap.ker B.toLinearMap)ᗮ →ₗ[𝕜] OperatorRangeSpace B :=
    { toFun := fun u ↦ ofMem B (B (u : E)) ⟨(u : E), rfl⟩
      map_add' := fun u v ↦ by
        ext; change B ((u + v : ↥(LinearMap.ker B.toLinearMap)ᗮ) : E) = B (u : E) + B (v : E)
        simp only [Submodule.coe_add, map_add]
      map_smul' := fun c u ↦ by
        ext; change B ((c • u : ↥(LinearMap.ker B.toLinearMap)ᗮ) : E) = c • B (u : E)
        simp only [Submodule.coe_smul, map_smul] }
  have : CompleteSpace ↥(LinearMap.ker B.toLinearMap) := completeSpace_ker B
  LinearEquiv.ofBijective f
    ⟨fun u v huv ↦ by
      have hdiff : (u : E) - (v : E) ∈
          LinearMap.ker B.toLinearMap ⊓ (LinearMap.ker B.toLinearMap)ᗮ :=
        ⟨by change B ((u : E) - (v : E)) = 0; rw [map_sub, sub_eq_zero]
            exact congrArg (fun x : OperatorRangeSpace B ↦ (x : K)) huv,
          Submodule.sub_mem _ u.property v.property⟩
      rw [(LinearMap.ker B.toLinearMap).orthogonal_disjoint.eq_bot, Submodule.mem_bot,
        sub_eq_zero] at hdiff; exact Subtype.ext hdiff,
     fun x ↦ by
      obtain ⟨φ, hφ⟩ := x.mem_range
      let u := (LinearMap.ker B.toLinearMap)ᗮ.orthogonalProjectionOnto φ
      refine ⟨u, ?_⟩; ext
      have hdiff : φ - (u : E) ∈ LinearMap.ker B.toLinearMap := by
        have hmem := Submodule.sub_starProjection_mem_orthogonal
          (K := (LinearMap.ker B.toLinearMap)ᗮ) φ
        rwa [(LinearMap.ker B.toLinearMap).orthogonal_orthogonal] at hmem
      have hB : B φ - B (u : E) = 0 := by
        simpa only [← map_sub, coe_coe] using LinearMap.mem_ker.mp hdiff
      change B (u : E) = (x : K); rw [← sub_eq_zero.mp hB]; exact hφ⟩

@[simp, grind =] theorem coe_orthoKerLinearEquiv (u : ↥(LinearMap.ker B.toLinearMap)ᗮ) :
    ((orthoKerLinearEquiv B u : OperatorRangeSpace B) : K) = B (u : E) := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (OperatorRangeSpace B) where
  norm x := ‖(orthoKerLinearEquiv B).symm x‖
  dist x y := dist ((orthoKerLinearEquiv B).symm x) ((orthoKerLinearEquiv B).symm y)
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  edist_dist _ _ := edist_dist _ _
  eq_of_dist_eq_zero h := (orthoKerLinearEquiv B).symm.injective (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist ((orthoKerLinearEquiv B).symm x) ((orthoKerLinearEquiv B).symm y) =
      ‖(orthoKerLinearEquiv B).symm (-x + y)‖
    rw [map_add, map_neg, dist_eq_norm_neg_add]

instance instInnerProductSpace : InnerProductSpace 𝕜 (OperatorRangeSpace B) where
  norm_smul_le c x := by
    change ‖(orthoKerLinearEquiv B).symm (c • x)‖ ≤ ‖c‖ * ‖(orthoKerLinearEquiv B).symm x‖
    rw [map_smul]; exact norm_smul_le c _
  inner x y := ⟪(orthoKerLinearEquiv B).symm x, (orthoKerLinearEquiv B).symm y⟫_𝕜
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner ((orthoKerLinearEquiv B).symm x)
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]

variable (B) in
/-- Canonical linear isometric equivalence `↥(ker B)ᗮ ≃ₗᵢ[𝕜] OperatorRangeSpace B`. -/
def orthoKerEquiv : ↥(LinearMap.ker B.toLinearMap)ᗮ ≃ₗᵢ[𝕜] OperatorRangeSpace B where
  __ := orthoKerLinearEquiv B
  norm_map' u := by
    change ‖(orthoKerLinearEquiv B).symm (orthoKerLinearEquiv B u)‖ = ‖u‖
    rw [LinearEquiv.symm_apply_apply]

theorem orthoKerEquiv_def : orthoKerEquiv B =
    { toLinearEquiv := orthoKerLinearEquiv B, norm_map' := (orthoKerEquiv B).norm_map' } := rfl

@[simp, grind =] theorem coe_orthoKerEquiv (u : ↥(LinearMap.ker B.toLinearMap)ᗮ) :
    ((orthoKerEquiv B u : OperatorRangeSpace B) : K) = B (u : E) := rfl

@[simp] theorem apply_orthoKerEquiv_symm (x : OperatorRangeSpace B) :
    B (((orthoKerEquiv B).symm x : ↥(LinearMap.ker B.toLinearMap)ᗮ) : E) = (x : K) :=
  (coe_orthoKerEquiv _).symm.trans
    (congrArg (fun z : OperatorRangeSpace B ↦ (z : K)) ((orthoKerEquiv B).apply_symm_apply x))

instance instCompleteSpace : CompleteSpace (OperatorRangeSpace B) :=
  (orthoKerEquiv B).symm.toIsometryEquiv.completeSpace

variable (B) in
/-- Canonical continuous linear map `E →L[𝕜] OperatorRangeSpace B` sending `φ ↦ B φ`. -/
def rangeMap : E →L[𝕜] OperatorRangeSpace B :=
  (orthoKerEquiv B).toLinearIsometry.toContinuousLinearMap ∘L
    (LinearMap.ker B.toLinearMap)ᗮ.orthogonalProjectionOnto

theorem rangeMap_def : rangeMap B = (orthoKerEquiv B).toLinearIsometry.toContinuousLinearMap ∘L
    (LinearMap.ker B.toLinearMap)ᗮ.orthogonalProjectionOnto := rfl

omit [CompleteSpace E] in
private lemma apply_starProjection_orthoKer {B : E →L[𝕜] K}
    [CompleteSpace ↥(LinearMap.ker B.toLinearMap)] (φ : E) :
    B ((LinearMap.ker B.toLinearMap)ᗮ.starProjection φ) = B φ := by
  have hker :
      φ - (LinearMap.ker B.toLinearMap)ᗮ.starProjection φ ∈ LinearMap.ker B.toLinearMap := by
    have hmem := Submodule.sub_starProjection_mem_orthogonal
      (K := (LinearMap.ker B.toLinearMap)ᗮ) φ
    rwa [(LinearMap.ker B.toLinearMap).orthogonal_orthogonal] at hmem
  have hB : B φ - B ((LinearMap.ker B.toLinearMap)ᗮ.starProjection φ) = 0 := by
    simpa only [← map_sub, coe_coe] using LinearMap.mem_ker.mp hker
  exact (sub_eq_zero.mp hB).symm

@[simp, grind =] theorem coe_rangeMap (φ : E) : (rangeMap B φ : K) = B φ := by
  have := completeSpace_ker B
  rw [rangeMap, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, coe_orthoKerEquiv]
  exact apply_starProjection_orthoKer φ

@[simp] theorem orthoKerEquiv_symm_rangeMap (φ : E) :
    (orthoKerEquiv B).symm (rangeMap B φ) =
      (LinearMap.ker B.toLinearMap)ᗮ.orthogonalProjectionOnto φ := by
  simp [rangeMap]

/-- Inner product of `rangeMap B φ` and `rangeMap B ψ`. -/
theorem inner_rangeMap (φ ψ : E) :
    ⟪rangeMap B φ, rangeMap B ψ⟫_𝕜 =
      ⟪(LinearMap.ker B.toLinearMap)ᗮ.starProjection φ,
        (LinearMap.ker B.toLinearMap)ᗮ.starProjection ψ⟫_𝕜 := by
  change ⟪(orthoKerEquiv B).symm (rangeMap B φ), (orthoKerEquiv B).symm (rangeMap B ψ)⟫_𝕜 = _
  rw [orthoKerEquiv_symm_rangeMap, orthoKerEquiv_symm_rangeMap]; rfl

/-- Norm of `rangeMap B φ`. -/
theorem norm_rangeMap (φ : E) :
    ‖rangeMap B φ‖ = ‖(LinearMap.ker B.toLinearMap)ᗮ.starProjection φ‖ := by
  change ‖(orthoKerEquiv B).symm (rangeMap B φ)‖ = _; rw [orthoKerEquiv_symm_rangeMap]; rfl

theorem norm_rangeMap_le (φ : E) : ‖rangeMap B φ‖ ≤ ‖φ‖ := by
  rw [norm_rangeMap]; exact Submodule.norm_starProjection_apply_le _ φ

theorem opNorm_rangeMap_le : ‖rangeMap B‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun φ ↦ by simpa only [one_mul] using norm_rangeMap_le φ

theorem surjective_rangeMap : Function.Surjective (rangeMap B) := fun x ↦ by
  refine ⟨((orthoKerEquiv B).symm x : E), ?_⟩; ext; rw [coe_rangeMap, apply_orthoKerEquiv_symm]

/-- The kernel of `rangeMap B` coincides with `ker B`. -/
theorem ker_rangeMap :
    LinearMap.ker (rangeMap B).toLinearMap = LinearMap.ker B.toLinearMap := by
  ext y; simp only [LinearMap.mem_ker, coe_coe]
  exact ⟨fun hy ↦ by change B y = 0; rw [← coe_rangeMap (B := B) y, hy, coe_zero],
    fun hy ↦ by ext; rw [coe_rangeMap, coe_zero]; exact hy⟩

/-- `rangeMap B` is a partial isometry onto `OperatorRangeSpace B`. -/
theorem isPartialIsometry_rangeMap : (rangeMap B).IsPartialIsometry := by
  have : CompleteSpace ↥(LinearMap.ker B.toLinearMap) := completeSpace_ker B
  rw [isPartialIsometry_iff_norm_map]
  intro x hx
  rw [show LinearMap.ker (rangeMap B : E →ₗ[𝕜] OperatorRangeSpace B) =
    LinearMap.ker B.toLinearMap from ker_rangeMap] at hx
  rw [norm_rangeMap, Submodule.starProjection_eq_self_iff.mpr hx]

@[simp] theorem rangeMap_comp_starProjection :
    rangeMap B ∘L (LinearMap.ker B.toLinearMap)ᗮ.starProjection = rangeMap B := by
  have := completeSpace_ker B
  ext φ; rw [comp_apply, coe_rangeMap, coe_rangeMap]; exact apply_starProjection_orthoKer φ

/-- `‖(x : K)‖ ≤ ‖B‖ * ‖x‖` for every `x : OperatorRangeSpace B`. -/
theorem norm_coe_le_opNorm_mul (x : OperatorRangeSpace B) : ‖(x : K)‖ ≤ ‖B‖ * ‖x‖ :=
  (congrArg norm (apply_orthoKerEquiv_symm x).symm).trans_le (B.le_opNorm _)

variable (B) in
/-- Canonical continuous linear inclusion `OperatorRangeSpace B →L[𝕜] K`. -/
def inclusion : OperatorRangeSpace B →L[𝕜] K := LinearMap.mkContinuous
  ({ toFun := fun x ↦ (x : K), map_add' := coe_add, map_smul' := coe_smul } :
    OperatorRangeSpace B →ₗ[𝕜] K) ‖B‖ norm_coe_le_opNorm_mul

theorem inclusion_def : inclusion B = LinearMap.mkContinuous
    ({ toFun := fun x ↦ (x : K), map_add' := coe_add, map_smul' := coe_smul } :
      OperatorRangeSpace B →ₗ[𝕜] K) ‖B‖ norm_coe_le_opNorm_mul := rfl

@[simp, grind =] theorem inclusion_apply (x : OperatorRangeSpace B) : inclusion B x = (x : K) :=
  LinearMap.mkContinuous_apply _ ‖B‖ norm_coe_le_opNorm_mul x

theorem injective_inclusion : Function.Injective (inclusion B) := coe_injective

@[simp] theorem inclusion_comp_rangeMap : inclusion B ∘L rangeMap B = B := by ext φ; simp

theorem opNorm_inclusion_le : ‖inclusion B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

theorem norm_coe_le_of_opNorm_le_one (hB : ‖B‖ ≤ 1) (x : OperatorRangeSpace B) :
    ‖(x : K)‖ ≤ ‖x‖ :=
  (norm_coe_le_opNorm_mul x).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (norm_nonneg x))

theorem opNorm_inclusion_le_one (hB : ‖B‖ ≤ 1) : ‖inclusion B‖ ≤ 1 := opNorm_inclusion_le.trans hB

section CompleteCodomain

variable [CompleteSpace K]

/-- The adjoint of `inclusion B` is `rangeMap B ∘L B.adjoint`. -/
theorem adjoint_inclusion : (inclusion B).adjoint = rangeMap B ∘L B.adjoint := by
  refine ((eq_adjoint_iff (rangeMap B ∘L B.adjoint) (inclusion B)).mpr fun ψ x ↦ ?_).symm
  rw [comp_apply, inclusion_apply]; let u := (orthoKerEquiv B).symm x
  have hx : x = rangeMap B (u : E) := by ext; rw [coe_rangeMap, apply_orthoKerEquiv_symm]
  have hBadj := ContinuousLinearMap.adjoint_apply_mem_orthogonal_ker B ψ
  calc ⟪rangeMap B (B.adjoint ψ), x⟫_𝕜
      = ⟪rangeMap B (B.adjoint ψ), rangeMap B (u : E)⟫_𝕜 := by rw [← hx]
    _ = ⟪(LinearMap.ker B.toLinearMap)ᗮ.starProjection (B.adjoint ψ),
          (LinearMap.ker B.toLinearMap)ᗮ.starProjection (u : E)⟫_𝕜 := inner_rangeMap _ _
    _ = ⟪B.adjoint ψ, (u : E)⟫_𝕜 := by
          rw [Submodule.starProjection_eq_self_iff.mpr hBadj,
            Submodule.starProjection_eq_self_iff.mpr u.property]
    _ = ⟪ψ, (x : K)⟫_𝕜 := by rw [B.adjoint_inner_left (u : E) ψ, apply_orthoKerEquiv_symm]

@[simp] theorem inclusion_comp_adjoint : inclusion B ∘L (inclusion B).adjoint = B ∘L B.adjoint := by
  rw [adjoint_inclusion, ← comp_assoc, inclusion_comp_rangeMap]

theorem inner_rangeMap_adjoint_inclusion (φ : E) (ψ : K) :
    ⟪rangeMap B φ, (inclusion B).adjoint ψ⟫_𝕜 = ⟪B φ, ψ⟫_𝕜 := by
  rw [adjoint_inner_right, inclusion_apply, coe_rangeMap]

omit [CompleteSpace E] in
/-- If `ι : M →L[𝕜] K` is injective, then `ι.adjoint` has dense range in `M`. -/
theorem denseRange_adjoint_of_injective {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [CompleteSpace M] (ι : M →L[𝕜] K) (hinj : Function.Injective ι) :
    DenseRange ι.adjoint := by
  have htop : (LinearMap.range (ι.adjoint : K →ₗ[𝕜] M)).topologicalClosure = ⊤ := by
    rw [← ContinuousLinearMap.orthogonal_ker ι, LinearMap.ker_eq_bot.mpr hinj,
      Submodule.bot_orthogonal_eq_top]
  have hcl : closure (Set.range ι.adjoint) =
      ((LinearMap.range (ι.adjoint : K →ₗ[𝕜] M)).topologicalClosure : Set M) := by
    rw [Submodule.topologicalClosure_coe]; rfl
  rw [DenseRange, dense_iff_closure_eq, hcl, htop, Submodule.top_coe]

theorem denseRange_adjoint_inclusion : DenseRange (inclusion B).adjoint :=
  denseRange_adjoint_of_injective (inclusion B) injective_inclusion

end CompleteCodomain

end CompleteDomain

end OperatorRangeSpace

end OperatorRangeDef

/-! ### Nonnegative Operator Range Spaces `ran A^{1/2}` and Contractive Characterization -/

section PositiveOperatorRange

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]

private lemma cfcSqrt_apply_cfcSqrt {A : K →L[𝕜] K} (hA : 0 ≤ A) (x : K) :
    CFC.sqrt A (CFC.sqrt A x) = A x := by
  simpa only [mul_def, comp_apply] using DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self A hA) x

/-- For `0 ≤ A`, `ker (CFC.sqrt A) = ker A`. -/
theorem ker_cfcSqrt_eq_ker {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    LinearMap.ker (CFC.sqrt A).toLinearMap = LinearMap.ker A.toLinearMap := by
  ext x; simp only [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hx ↦ by rw [← cfcSqrt_apply_cfcSqrt hA x, hx, map_zero], fun hx ↦ ?_⟩
  have hsq : ‖CFC.sqrt A x‖ ^ 2 = 0 := by
    have hsa := nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), hsa.inner_left_eq_inner_right,
      cfcSqrt_apply_cfcSqrt hA x, hx, inner_zero_right, map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For `0 ≤ A`, `(ker (CFC.sqrt A))ᗮ = (ran A)⁻`. -/
theorem orthogonal_ker_cfcSqrt {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    (LinearMap.ker (CFC.sqrt A).toLinearMap)ᗮ =
      (LinearMap.range A.toLinearMap).topologicalClosure := by
  rw [ker_cfcSqrt_eq_ker hA, ContinuousLinearMap.orthogonal_ker,
    (nonneg_iff_isPositive.mp hA).isSelfAdjoint.adjoint_eq]

/-- For `0 ≤ A`, `(ran (CFC.sqrt A))⁻ = (ran A)⁻`. -/
theorem topologicalClosure_range_cfcSqrt {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    (LinearMap.range (CFC.sqrt A).toLinearMap).topologicalClosure =
      (LinearMap.range A.toLinearMap).topologicalClosure := by
  rw [← orthogonal_ker_cfcSqrt hA, ContinuousLinearMap.orthogonal_ker,
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint.adjoint_eq]

/-- For `0 ≤ A`, `ran A ≤ ran (CFC.sqrt A)`. -/
theorem range_le_range_cfcSqrt {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    LinearMap.range A.toLinearMap ≤ LinearMap.range (CFC.sqrt A).toLinearMap :=
  fun _ ⟨x, hx⟩ ↦ ⟨CFC.sqrt A x, hx ▸ cfcSqrt_apply_cfcSqrt hA x⟩

private lemma cfcSqrt_contractive_of_le_one {A : K →L[𝕜] K} (hA : 0 ≤ A) (hA1 : A ≤ 1) :
    ‖CFC.sqrt A‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).inner_left_eq_inner_right,
    cfcSqrt_apply_cfcSqrt hA x]
  have hpos := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hA1)).re_inner_nonneg_left x
  rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq,
    sub_nonneg] at hpos
  rwa [inner_re_symm]

/-- For `0 ≤ A`, `A ≤ 1 ↔ ‖A‖ ≤ 1`. -/
theorem le_one_iff_opNorm_le_one_of_nonneg {A : K →L[𝕜] K} (hA : 0 ≤ A) : A ≤ 1 ↔ ‖A‖ ≤ 1 := by
  refine ⟨fun hA1 ↦ ?_, fun hAnorm ↦ ?_⟩
  · have h := cfcSqrt_contractive_of_le_one hA hA1
    rw [show A = CFC.sqrt A ∘L CFC.sqrt A from by rw [← mul_def, CFC.sqrt_mul_sqrt_self A hA]]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul h h (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))
  · rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_def']
    refine ⟨(IsSelfAdjoint.one _).sub (nonneg_iff_isPositive.mp hA).isSelfAdjoint, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      inner_self_eq_norm_sq, sub_nonneg]
    calc RCLike.re ⟪A x, x⟫_𝕜 ≤ ‖⟪A x, x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖A x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
      _ ≤ 1 * ‖x‖ * ‖x‖ := by gcongr
      _ = ‖x‖ ^ 2 := by ring

/-- For `0 ≤ A`, `‖CFC.sqrt A‖ ≤ 1 ↔ A ≤ 1`. -/
theorem opNorm_cfcSqrt_le_one_iff {A : K →L[𝕜] K} (hA : 0 ≤ A) : ‖CFC.sqrt A‖ ≤ 1 ↔ A ≤ 1 :=
  ⟨fun h ↦ (le_one_iff_opNorm_le_one_of_nonneg hA).mpr <| by
    rw [show A = CFC.sqrt A ∘L CFC.sqrt A from by rw [← mul_def, CFC.sqrt_mul_sqrt_self A hA]]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul h h (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)), cfcSqrt_contractive_of_le_one hA⟩

omit [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
private lemma starProjection_eq_of_eq {U V : Submodule 𝕜 K}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by subst h; rfl

namespace OperatorRangeSpace

theorem inclusion_comp_adjoint_cfcSqrt {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    inclusion (CFC.sqrt A) ∘L (inclusion (CFC.sqrt A)).adjoint = A := by
  rw [inclusion_comp_adjoint,
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint.adjoint_eq]
  exact CFC.sqrt_mul_sqrt_self A hA

theorem norm_coe_le_of_nonneg_of_le_one {A : K →L[𝕜] K} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (x : OperatorRangeSpace (CFC.sqrt A)) : ‖(x : K)‖ ≤ ‖x‖ :=
  norm_coe_le_of_opNorm_le_one ((opNorm_cfcSqrt_le_one_iff hA0).mpr hA1) x

/-- Inner-product identity on `OperatorRangeSpace (CFC.sqrt A)`. -/
theorem inner_rangeMap_cfcSqrt {A : K →L[𝕜] K} (hA : 0 ≤ A) (φ ψ : K) :
    ⟪rangeMap (CFC.sqrt A) φ, rangeMap (CFC.sqrt A) ψ⟫_𝕜 =
      ⟪(LinearMap.range A.toLinearMap).topologicalClosure.starProjection φ,
        (LinearMap.range A.toLinearMap).topologicalClosure.starProjection ψ⟫_𝕜 := by
  rw [inner_rangeMap, starProjection_eq_of_eq (orthogonal_ker_cfcSqrt hA)]

/-- Unitary equivalence from `(ran A)⁻` onto `OperatorRangeSpace (CFC.sqrt A)`. -/
def closureRangeEquiv {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    ↥(LinearMap.range A.toLinearMap).topologicalClosure ≃ₗᵢ[𝕜]
      OperatorRangeSpace (CFC.sqrt A) :=
  (LinearIsometryEquiv.ofEq _ _ (orthogonal_ker_cfcSqrt hA).symm).trans
    (orthoKerEquiv (CFC.sqrt A))

theorem closureRangeEquiv_def {A : K →L[𝕜] K} (hA : 0 ≤ A) : closureRangeEquiv hA =
    (LinearIsometryEquiv.ofEq _ _ (orthogonal_ker_cfcSqrt hA).symm).trans
      (orthoKerEquiv (CFC.sqrt A)) := rfl

@[simp, grind =] theorem coe_closureRangeEquiv {A : K →L[𝕜] K} (hA : 0 ≤ A)
    (u : ↥(LinearMap.range A.toLinearMap).topologicalClosure) :
    ((closureRangeEquiv hA u : OperatorRangeSpace (CFC.sqrt A)) : K) = CFC.sqrt A (u : K) := rfl

/-- Canonical continuous linear map `K →L[𝕜] OperatorRangeSpace (CFC.sqrt A)` sending `ψ ↦ A ψ`. -/
def ofApply {A : K →L[𝕜] K} (_hA : 0 ≤ A) : K →L[𝕜] OperatorRangeSpace (CFC.sqrt A) :=
  (inclusion (CFC.sqrt A)).adjoint

theorem ofApply_def {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    ofApply hA = (inclusion (CFC.sqrt A)).adjoint := rfl

theorem ofApply_eq_rangeMap_cfcSqrt {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    ofApply hA = rangeMap (CFC.sqrt A) ∘L CFC.sqrt A := by
  rw [ofApply, adjoint_inclusion,
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint.adjoint_eq]

@[simp, grind =] theorem coe_ofApply {A : K →L[𝕜] K} (hA : 0 ≤ A) (ψ : K) :
    (ofApply hA ψ : K) = A ψ := by
  rw [ofApply_eq_rangeMap_cfcSqrt, comp_apply, coe_rangeMap, cfcSqrt_apply_cfcSqrt hA ψ]

/-- Inner product of `rangeMap (CFC.sqrt A) φ` and `ofApply hA ψ`. -/
theorem inner_rangeMap_ofApply {A : K →L[𝕜] K} (hA : 0 ≤ A) (φ ψ : K) :
    ⟪rangeMap (CFC.sqrt A) φ, ofApply hA ψ⟫_𝕜 = ⟪CFC.sqrt A φ, ψ⟫_𝕜 := by
  rw [ofApply, inner_rangeMap_adjoint_inclusion]

theorem denseRange_ofApply {A : K →L[𝕜] K} (hA : 0 ≤ A) : DenseRange (ofApply hA) :=
  denseRange_adjoint_inclusion

/-- Inner product of `ofApply hA φ` and `ofApply hA ψ`. -/
theorem inner_ofApply_ofApply {A : K →L[𝕜] K} (hA : 0 ≤ A) (φ ψ : K) :
    ⟪ofApply hA φ, ofApply hA ψ⟫_𝕜 = ⟪A φ, ψ⟫_𝕜 := by
  rw [show ofApply hA φ = rangeMap (CFC.sqrt A) (CFC.sqrt A φ) from by
    rw [ofApply_eq_rangeMap_cfcSqrt hA, comp_apply], inner_rangeMap_ofApply hA,
    cfcSqrt_apply_cfcSqrt hA φ]

theorem norm_ofApply_sq {A : K →L[𝕜] K} (hA : 0 ≤ A) (φ : K) :
    ‖ofApply hA φ‖ ^ 2 = RCLike.re ⟪A φ, φ⟫_𝕜 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), inner_ofApply_ofApply]

/-- Restriction of `A` to `OperatorRangeSpace (CFC.sqrt A)`, defined as `ofApply hA ∘L J`. -/
def restrictOp {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    OperatorRangeSpace (CFC.sqrt A) →L[𝕜] OperatorRangeSpace (CFC.sqrt A) :=
  ofApply hA ∘L inclusion (CFC.sqrt A)

theorem restrictOp_def {A : K →L[𝕜] K} (hA : 0 ≤ A) :
    restrictOp hA = ofApply hA ∘L inclusion (CFC.sqrt A) := rfl

@[simp, grind =] theorem coe_restrictOp {A : K →L[𝕜] K} (hA : 0 ≤ A)
    (x : OperatorRangeSpace (CFC.sqrt A)) : (restrictOp hA x : K) = A (x : K) := by
  rw [restrictOp, comp_apply, coe_ofApply, inclusion_apply]

/-- Inner product identity for the restricted operator `restrictOp hA` on range elements. -/
theorem inner_rangeMap_restrictOp_rangeMap {A : K →L[𝕜] K} (hA : 0 ≤ A) (φ ψ : K) :
    ⟪rangeMap (CFC.sqrt A) φ, restrictOp hA (rangeMap (CFC.sqrt A) ψ)⟫_𝕜 =
      ⟪CFC.sqrt A φ, CFC.sqrt A ψ⟫_𝕜 := by
  rw [restrictOp, comp_apply, inclusion_apply, coe_rangeMap, inner_rangeMap_ofApply]

theorem nonneg_restrictOp {A : K →L[𝕜] K} (hA : 0 ≤ A) : 0 ≤ restrictOp hA := by
  rw [restrictOp, ofApply, nonneg_iff_isPositive]
  exact isPositive_adjoint_comp_self (inclusion (CFC.sqrt A))

theorem opNorm_restrictOp_le_one {A : K →L[𝕜] K} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    ‖restrictOp hA0‖ ≤ 1 := by
  have hJ := opNorm_inclusion_le_one ((opNorm_cfcSqrt_le_one_iff hA0).mpr hA1)
  have hJadj : ‖ofApply hA0‖ ≤ 1 := by rw [ofApply, LinearIsometryEquiv.norm_map]; exact hJ
  exact (opNorm_comp_le _ _).trans ((mul_le_mul hJadj hJ (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1))

theorem restrictOp_le_one {A : K →L[𝕜] K} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) : restrictOp hA0 ≤ 1 := by
  have hJadj : ‖(inclusion (CFC.sqrt A)).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact opNorm_inclusion_le_one ((opNorm_cfcSqrt_le_one_iff hA0).mpr hA1)
  simpa only [restrictOp, ofApply, adjoint_adjoint] using
    (self_comp_adjoint_le_one_iff (inclusion (CFC.sqrt A)).adjoint).mpr hJadj

end OperatorRangeSpace

end PositiveOperatorRange

end ContinuousLinearMap

namespace IsStarProjection

open ContinuousLinearMap

section ProjectionHelpers

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]

theorem cfcSqrt_eq_self {P : K →L[𝕜] K} (hP : IsStarProjection P) : CFC.sqrt P = P :=
  CFC.sqrt_unique hP.isIdempotentElem.eq hP.nonneg

omit [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)] in
theorem starProjection_closure_range {P : K →L[𝕜] K} (hP : IsStarProjection P) :
    (LinearMap.range P.toLinearMap).topologicalClosure.starProjection = P := by
  obtain ⟨_, hPeq⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  have hsub : P.range = LinearMap.ker (1 - P).toLinearMap := by
    ext x; simp only [LinearMap.mem_range, coe_coe, LinearMap.mem_ker, sub_apply, one_apply_eq_self,
      sub_eq_zero]
    exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, ← comp_apply, ← mul_def, hP.isIdempotentElem.eq],
      fun hx ↦ ⟨x, hx.symm⟩⟩
  have hclosed : IsClosed (P.range : Set K) := by rw [hsub]; exact (1 - P).isClosed_ker
  have heq : (LinearMap.range P.toLinearMap).topologicalClosure = LinearMap.range P.toLinearMap :=
    hclosed.submodule_topologicalClosure_eq
  have hproj : ∀ {U V : Submodule 𝕜 K} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection],
      U = V → U.starProjection = V.starProjection := by rintro U _ _ _ rfl; rfl
  rw [hproj heq]; exact hPeq.symm

end ProjectionHelpers

end IsStarProjection

namespace ContinuousLinearMap

section PositiveOperatorRange

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]

namespace OperatorRangeSpace

section ProjectionCase

/-- For an orthogonal projection `P`, the inner product on `OperatorRangeSpace (CFC.sqrt P)`
coincides with the ambient inner product on `K`. -/
theorem inner_eq_ambient_of_isStarProjection {P : K →L[𝕜] K} (hP : IsStarProjection P)
    (x y : OperatorRangeSpace (CFC.sqrt P)) : ⟪x, y⟫_𝕜 = ⟪(x : K), (y : K)⟫_𝕜 := by
  obtain ⟨φ, hφ⟩ := surjective_rangeMap x
  obtain ⟨ψ, hψ⟩ := surjective_rangeMap y
  rw [← hφ, ← hψ, inner_rangeMap_cfcSqrt hP.nonneg, hP.starProjection_closure_range,
    coe_rangeMap, coe_rangeMap, hP.cfcSqrt_eq_self]

theorem norm_eq_ambient_of_isStarProjection {P : K →L[𝕜] K} (hP : IsStarProjection P)
    (x : OperatorRangeSpace (CFC.sqrt P)) : ‖x‖ = ‖(x : K)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), inner_eq_ambient_of_isStarProjection hP]

theorem isometry_inclusion_of_isStarProjection {P : K →L[𝕜] K} (hP : IsStarProjection P) :
    Isometry (inclusion (CFC.sqrt P)) :=
  AddMonoidHomClass.isometry_of_norm (inclusion (CFC.sqrt P)) fun x ↦
    (norm_eq_ambient_of_isStarProjection hP x).symm

end ProjectionCase

section ContractiveRangeConverse

/-- Norm identity `‖(inclusion (CFC.sqrt (ι ∘L ι†))).adjoint y‖ = ‖ι.adjoint y‖`. -/
theorem norm_adjoint_inclusion_eq {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [CompleteSpace M] (ι : M →L[𝕜] K) (y : K) :
    ‖(inclusion (CFC.sqrt (ι ∘L ι.adjoint))).adjoint y‖ = ‖ι.adjoint y‖ := by
  have hA : 0 ≤ ι ∘L ι.adjoint := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint ι)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
    adjoint_inner_left (inclusion (CFC.sqrt (ι ∘L ι.adjoint))), ← comp_apply,
    inclusion_comp_adjoint_cfcSqrt hA, comp_apply, ← adjoint_inner_left ι]

private lemma linearIsometryEquiv_adjoint_eq_symm {M N : Type*}
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    [NormedAddCommGroup N] [InnerProductSpace 𝕜 N] [CompleteSpace N] (e : M ≃ₗᵢ[𝕜] N) :
    e.toLinearIsometry.toContinuousLinearMap.adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap :=
  ((eq_adjoint_iff e.symm.toLinearIsometry.toContinuousLinearMap
    e.toLinearIsometry.toContinuousLinearMap).mpr fun z x ↦ by
      change ⟪e.symm z, x⟫_𝕜 = ⟪z, e x⟫_𝕜
      rw [← e.inner_map_map (e.symm z) x, e.apply_symm_apply]).symm

/-- Canonical unitary equivalence `M ≃ₗᵢ[𝕜] OperatorRangeSpace (CFC.sqrt (ι ∘L ι.adjoint))`. -/
def contractiveRangeEquiv {M : Type*} [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
    [CompleteSpace M] (ι : M →L[𝕜] K) (hinj : Function.Injective ι) :
    M ≃ₗᵢ[𝕜] OperatorRangeSpace (CFC.sqrt (ι ∘L ι.adjoint)) :=
  let A := ι ∘L ι.adjoint
  let J := inclusion (CFC.sqrt A)
  have hb₁ (y : K) : ‖J.adjoint y‖ ≤ 1 * ‖ι.adjoint y‖ := by
    rw [one_mul, norm_adjoint_inclusion_eq ι y]
  have hb₂ (y : K) : ‖ι.adjoint y‖ ≤ 1 * ‖J.adjoint y‖ := by
    rw [one_mul, norm_adjoint_inclusion_eq ι y]
  have hd_ι := denseRange_adjoint_of_injective ι hinj
  have hd_J : DenseRange J.adjoint := denseRange_adjoint_inclusion
  let e₀ :=
    (J.adjoint : K →ₗ[𝕜] OperatorRangeSpace (CFC.sqrt A)).extendOfNorm (ι.adjoint : K →ₗ[𝕜] M)
  let f₀ :=
    (ι.adjoint : K →ₗ[𝕜] M).extendOfNorm (J.adjoint : K →ₗ[𝕜] OperatorRangeSpace (CFC.sqrt A))
  have he₀_norm : ‖e₀‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hd_ι zero_le_one hb₁
  have hf₀_norm : ‖f₀‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hd_J zero_le_one hb₂
  have he₀_apply (y : K) : e₀ (ι.adjoint y) = J.adjoint y :=
    LinearMap.extendOfNorm_eq hd_ι ⟨1, hb₁⟩ y
  have hf₀_apply (y : K) : f₀ (J.adjoint y) = ι.adjoint y :=
    LinearMap.extendOfNorm_eq hd_J ⟨1, hb₂⟩ y
  have hfe : f₀ ∘L e₀ = 1 := ContinuousLinearMap.ext fun x ↦ congrFun
    (hd_ι.equalizer (f₀ ∘L e₀).continuous continuous_id <| funext fun y ↦ by
      change f₀ (e₀ (ι.adjoint y)) = ι.adjoint y; rw [he₀_apply, hf₀_apply]) x
  have hef : e₀ ∘L f₀ = 1 := ContinuousLinearMap.ext fun z ↦ congrFun
    (hd_J.equalizer (e₀ ∘L f₀).continuous continuous_id <| funext fun y ↦ by
      change e₀ (f₀ (J.adjoint y)) = J.adjoint y; rw [hf₀_apply, he₀_apply]) z
  { toLinearEquiv :=
      { toFun := e₀, map_add' := map_add e₀, map_smul' := map_smul e₀, invFun := f₀,
        left_inv := fun x ↦ by simpa [comp_apply] using DFunLike.congr_fun hfe x
        right_inv := fun z ↦ by simpa [comp_apply] using DFunLike.congr_fun hef z }
    norm_map' := fun x ↦ le_antisymm
      ((e₀.le_opNorm x).trans ((mul_le_mul_of_nonneg_right he₀_norm (norm_nonneg x)).trans_eq
        (one_mul _)))
      (by have hx : f₀ (e₀ x) = x := by simpa [comp_apply] using DFunLike.congr_fun hfe x
          calc ‖x‖ = ‖f₀ (e₀ x)‖ := by rw [hx]
            _ ≤ ‖f₀‖ * ‖e₀ x‖ := f₀.le_opNorm _
            _ ≤ 1 * ‖e₀ x‖ := mul_le_mul_of_nonneg_right hf₀_norm (norm_nonneg _)
            _ = ‖e₀ x‖ := one_mul _) }

/-- `inclusion (CFC.sqrt (ι ∘L ι.adjoint)) ∘L contractiveRangeEquiv ι hinj = ι`. -/
@[simp] theorem inclusion_comp_contractiveRangeEquiv {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [CompleteSpace M] (ι : M →L[𝕜] K) (hinj : Function.Injective ι) :
    inclusion (CFC.sqrt (ι ∘L ι.adjoint)) ∘L
      (contractiveRangeEquiv ι hinj).toLinearIsometry.toContinuousLinearMap = ι := by
  let A := ι ∘L ι.adjoint; let J := inclusion (CFC.sqrt A); let e := contractiveRangeEquiv ι hinj
  have hcomp_adj : e.toLinearIsometry.toContinuousLinearMap ∘L ι.adjoint = J.adjoint :=
    ContinuousLinearMap.ext fun y ↦ LinearMap.extendOfNorm_eq
      (denseRange_adjoint_of_injective ι hinj)
      ⟨1, fun z ↦ by change ‖J.adjoint z‖ ≤ 1 * ‖ι.adjoint z‖
                     rw [one_mul, norm_adjoint_inclusion_eq ι z]⟩ y
  have hadj := congrArg ContinuousLinearMap.adjoint hcomp_adj
  rw [ContinuousLinearMap.adjoint_comp, adjoint_adjoint, adjoint_adjoint,
    linearIsometryEquiv_adjoint_eq_symm e] at hadj
  have hmul := congrArg (fun T : OperatorRangeSpace (CFC.sqrt A) →L[𝕜] K ↦
    T ∘L e.toLinearIsometry.toContinuousLinearMap) hadj
  have hcomp : e.symm.toLinearIsometry.toContinuousLinearMap ∘L
      e.toLinearIsometry.toContinuousLinearMap = 1 := ContinuousLinearMap.ext fun x ↦ by simp
  rw [comp_assoc, hcomp, one_def, comp_id] at hmul; exact hmul.symm

/-- **De Branges–Rovnyak characterization of contractive operator range spaces**: every Hilbert
space `M` contractively and injectively embedded into `K` via `ι : M →L[𝕜] K` is unitarily
equivalent over `K` to `OperatorRangeSpace (CFC.sqrt A)` for a unique nonnegative contraction
`A : K →L[𝕜] K` (`0 ≤ A ≤ 1`), namely `A = ι ∘L ι.adjoint`. -/
theorem existsUnique_contractiveRangeEquiv {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [CompleteSpace M] (ι : M →L[𝕜] K)
    (hinj : Function.Injective ι) (hnorm : ‖ι‖ ≤ 1) :
    ∃! A : K →L[𝕜] K, (0 ≤ A ∧ A ≤ 1) ∧
      ∃ e : M ≃ₗᵢ[𝕜] OperatorRangeSpace (CFC.sqrt A),
        inclusion (CFC.sqrt A) ∘L e.toLinearIsometry.toContinuousLinearMap = ι := by
  let A := ι ∘L ι.adjoint
  have hA0 : 0 ≤ A := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint ι)
  have hA1 : A ≤ 1 := (le_one_iff_opNorm_le_one_of_nonneg hA0).mpr <|
    (opNorm_comp_le ι ι.adjoint).trans (by
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul hnorm hnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  refine ⟨A, ⟨⟨hA0, hA1⟩, contractiveRangeEquiv ι hinj,
    inclusion_comp_contractiveRangeEquiv ι hinj⟩, fun B ⟨⟨hB0, _⟩, e, he⟩ ↦ ?_⟩
  have he_adj : e.toLinearIsometry.toContinuousLinearMap ∘L
      e.toLinearIsometry.toContinuousLinearMap.adjoint = 1 := by
    rw [linearIsometryEquiv_adjoint_eq_symm e]; exact ContinuousLinearMap.ext fun z ↦ by simp
  calc B = inclusion (CFC.sqrt B) ∘L (inclusion (CFC.sqrt B)).adjoint :=
        (inclusion_comp_adjoint_cfcSqrt hB0).symm
    _ = inclusion (CFC.sqrt B) ∘L (e.toLinearIsometry.toContinuousLinearMap ∘L
          e.toLinearIsometry.toContinuousLinearMap.adjoint) ∘L
          (inclusion (CFC.sqrt B)).adjoint := by rw [he_adj, one_def, id_comp]
    _ = (inclusion (CFC.sqrt B) ∘L e.toLinearIsometry.toContinuousLinearMap) ∘L
          (inclusion (CFC.sqrt B) ∘L e.toLinearIsometry.toContinuousLinearMap).adjoint := by
        simp only [ContinuousLinearMap.adjoint_comp, comp_assoc]
    _ = ι ∘L ι.adjoint := by rw [he]

end ContractiveRangeConverse

end OperatorRangeSpace

end PositiveOperatorRange


end ContinuousLinearMap
