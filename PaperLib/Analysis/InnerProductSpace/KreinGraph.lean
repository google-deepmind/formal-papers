module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.KreinSpace
public import PaperLib.Analysis.InnerProductSpace.RiccatiSubspace
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Integral
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Pairwise

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Krein Spaces, Maximal Nonnegative Graph Subspaces, and the Krein–Riccati Equation

Krein-space geometry on `WithLp 2 (H₁ × H₂)` over `[RCLike 𝕜]`, graph bijection for maximal
nonnegative subspaces, `J`-selfadjoint block operators, the Krein–Riccati equation, and the
Albeverio–Motovilov–Shkalikov contraction fixed-point theorem. Reuses `KreinSpace` (`kreinInner`,
`kreinPosProj`, `kreinNegProj`, `IsFundamentalSymmetry`, `kreinAdjoint`, `IsKreinNonnegSubspace`)
and `GraphSubspace` (`Submodule.graphSubspace`, `Submodule.IsAngularOperator`).

## Main declarations

* `ContinuousLinearMap.fundamentalSymmetry`, `isFundamentalSymmetry_fundamentalSymmetry`,
  `kreinPosProj_fundamentalSymmetry`, `kreinNegProj_fundamentalSymmetry`: `J = P₁ - P₂`.
* `InnerProductSpace.kreinInner_fundamentalSymmetry_apply`, `inner_fundamentalSymmetry_left`,
  `IsKreinNonnegSubspace.topologicalClosure`,
  `isKreinNonnegSubspace_fundamentalSymmetry_iff_norm_snd_le_norm_fst`: coordinate/closure API.
* `Submodule.IsKreinMaxNonneg`, `Submodule.kreinGraph`, `kreinGraph_eq_graphSubspace`,
  `isAngularOperator_kreinGraph`, `isKreinMaxNonneg_iff_exists_kreinGraph`: graph classification.
* `ContinuousLinearMap.IsJSelfAdjoint`: `kreinAdjoint J T = T` (`J ∘L T = T† ∘L J`) and blocks.
* `ContinuousLinearMap.kreinRiccati`, `existsUnique_contraction_kreinRiccati_eq_zero`,
  `existsUnique_contraction_kreinRiccati_eq_zero_of_isJSelfAdjoint`,
  `existsUnique_isKreinMaxNonneg_invtSubmodule_of_isJSelfAdjoint`: AMS Krein–Riccati theorem.
* `ContinuousLinearMap.kreinGraph_finTwo_pos_witness`, `kreinGraph_finTwo_sharpness_witness`,
  `kreinGraph_real_skew_sharpness_witness`: witnesses on `EuclideanSpace {ℂ, ℝ} (Fin 2)`.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace InnerProduct

/-! ### Fundamental symmetry and Krein indefinite inner product -/

namespace ContinuousLinearMap

section FundamentalSymmetry

variable (𝕜 H₁ H₂ : Type*) [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- The fundamental symmetry `J = P₁ - P₂ = blockOp 1 0 0 (-1)` on `WithLp 2 (H₁ × H₂)`. -/
def fundamentalSymmetry : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
  blockOp (.id 𝕜 H₁) 0 0 (-(.id 𝕜 H₂))

/-- Definitional expansion of `ContinuousLinearMap.fundamentalSymmetry`. -/
theorem fundamentalSymmetry_def :
    fundamentalSymmetry 𝕜 H₁ H₂ = blockOp (.id 𝕜 H₁) 0 0 (-(.id 𝕜 H₂)) := rfl

@[simp, grind =]
theorem fundamentalSymmetry_apply (x : WithLp 2 (H₁ × H₂)) :
    fundamentalSymmetry 𝕜 H₁ H₂ x = WithLp.toLp 2 (x.fst, -x.snd) :=
  WithLp.ofLp_injective 2 <|
    Prod.ext (by simp [fundamentalSymmetry]) (by simp [fundamentalSymmetry])

/-- `fundamentalSymmetry` equals the difference of orthogonal coordinate projections
`inlL ∘L fstL - inrL ∘L sndL`. -/
theorem fundamentalSymmetry_eq_proj_sub :
    fundamentalSymmetry 𝕜 H₁ H₂ =
      WithLp.inlL 2 𝕜 H₁ H₂ ∘L WithLp.fstL 2 𝕜 H₁ H₂ -
        WithLp.inrL 2 𝕜 H₁ H₂ ∘L WithLp.sndL 2 𝕜 H₁ H₂ := by
  ext x
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- The fundamental symmetry is an involution: `J * J = 1`. -/
@[simp, grind =]
theorem fundamentalSymmetry_mul_self :
    fundamentalSymmetry 𝕜 H₁ H₂ * fundamentalSymmetry 𝕜 H₁ H₂ = 1 := by
  ext x
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- Composition form of the involution property: `J ∘L J = 1`. -/
theorem fundamentalSymmetry_comp_self :
    fundamentalSymmetry 𝕜 H₁ H₂ ∘L fundamentalSymmetry 𝕜 H₁ H₂ = 1 :=
  fundamentalSymmetry_mul_self 𝕜 H₁ H₂

/-- `fundamentalSymmetry` preserves the `L²` norm on `WithLp 2 (H₁ × H₂)`. -/
theorem norm_fundamentalSymmetry_apply (x : WithLp 2 (H₁ × H₂)) :
    ‖fundamentalSymmetry 𝕜 H₁ H₂ x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [WithLp.prod_norm_sq_eq_of_L2]

/-- The operator norm of `fundamentalSymmetry` is at most `1`. -/
theorem opNorm_fundamentalSymmetry_le_one : ‖fundamentalSymmetry 𝕜 H₁ H₂‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (norm_fundamentalSymmetry_apply 𝕜 H₁ H₂ x).le

/-- The fundamental symmetry is a unit in the operator algebra. -/
theorem isUnit_fundamentalSymmetry : IsUnit (fundamentalSymmetry 𝕜 H₁ H₂) :=
  isUnit_iff_exists.mpr ⟨fundamentalSymmetry 𝕜 H₁ H₂,
    fundamentalSymmetry_mul_self 𝕜 H₁ H₂, fundamentalSymmetry_mul_self 𝕜 H₁ H₂⟩

/-- On complete Hilbert spaces, `fundamentalSymmetry` is self-adjoint. -/
theorem isSelfAdjoint_fundamentalSymmetry [CompleteSpace H₁] [CompleteSpace H₂] :
    IsSelfAdjoint (fundamentalSymmetry 𝕜 H₁ H₂) := by
  rw [fundamentalSymmetry_def, isSelfAdjoint_blockOp_iff]
  refine ⟨?_, ?_, by simp⟩
  · change IsSelfAdjoint (1 : H₁ →L[𝕜] H₁)
    exact IsSelfAdjoint.one _
  · change IsSelfAdjoint (-(1 : H₂ →L[𝕜] H₂))
    exact (IsSelfAdjoint.one _).neg

/-- On complete Hilbert spaces, the adjoint of `fundamentalSymmetry` is itself. -/
@[simp, grind =]
theorem adjoint_fundamentalSymmetry [CompleteSpace H₁] [CompleteSpace H₂] :
    (fundamentalSymmetry 𝕜 H₁ H₂).adjoint = fundamentalSymmetry 𝕜 H₁ H₂ :=
  (isSelfAdjoint_fundamentalSymmetry 𝕜 H₁ H₂).adjoint_eq

/-- On complete Hilbert spaces, `fundamentalSymmetry 𝕜 H₁ H₂` is a fundamental symmetry in the
sense of `InnerProductSpace.IsFundamentalSymmetry`. -/
theorem isFundamentalSymmetry_fundamentalSymmetry [CompleteSpace H₁] [CompleteSpace H₂] :
    InnerProductSpace.IsFundamentalSymmetry (fundamentalSymmetry 𝕜 H₁ H₂) :=
  ⟨isSelfAdjoint_fundamentalSymmetry 𝕜 H₁ H₂, fundamentalSymmetry_comp_self 𝕜 H₁ H₂⟩

/-- The positive fundamental projection `InnerProductSpace.kreinPosProj` associated with
`fundamentalSymmetry` equals the orthogonal projection `inlL ∘L fstL` onto `H₁`. -/
theorem kreinPosProj_fundamentalSymmetry :
    InnerProductSpace.kreinPosProj (fundamentalSymmetry 𝕜 H₁ H₂) =
      WithLp.inlL 2 𝕜 H₁ H₂ ∘L WithLp.fstL 2 𝕜 H₁ H₂ := by
  ext x
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ (by simp [InnerProductSpace.kreinPosProj_apply])
  have hfst : (InnerProductSpace.kreinPosProj (fundamentalSymmetry 𝕜 H₁ H₂) x).ofLp.1 =
      (1 / 2 : 𝕜) • (x.fst + x.fst) := by
    simp [InnerProductSpace.kreinPosProj_apply]
  have hrhs : ((WithLp.inlL 2 𝕜 H₁ H₂ ∘L WithLp.fstL 2 𝕜 H₁ H₂) x).ofLp.1 = x.fst := by simp
  rw [hfst, hrhs, ← two_smul 𝕜 x.fst, smul_smul]
  simp

/-- The negative fundamental projection `InnerProductSpace.kreinNegProj` associated with
`fundamentalSymmetry` equals the orthogonal projection `inrL ∘L sndL` onto `H₂`. -/
theorem kreinNegProj_fundamentalSymmetry :
    InnerProductSpace.kreinNegProj (fundamentalSymmetry 𝕜 H₁ H₂) =
      WithLp.inrL 2 𝕜 H₁ H₂ ∘L WithLp.sndL 2 𝕜 H₁ H₂ := by
  ext x
  refine WithLp.ofLp_injective 2 <| Prod.ext (by simp [InnerProductSpace.kreinNegProj_apply]) ?_
  have hsnd : (InnerProductSpace.kreinNegProj (fundamentalSymmetry 𝕜 H₁ H₂) x).ofLp.2 =
      (1 / 2 : 𝕜) • (x.snd - -x.snd) := by
    simp [InnerProductSpace.kreinNegProj_apply]
  have hrhs : ((WithLp.inrL 2 𝕜 H₁ H₂ ∘L WithLp.sndL 2 𝕜 H₁ H₂) x).ofLp.2 = x.snd := by simp
  rw [hsnd, hrhs, sub_neg_eq_add, ← two_smul 𝕜 x.snd, smul_smul]
  simp

end FundamentalSymmetry

end ContinuousLinearMap

namespace InnerProductSpace

section KreinInnerFundamentalSymmetry

variable (𝕜 : Type*) {H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Coordinate expansion of `InnerProductSpace.kreinInner` for `fundamentalSymmetry`:
`kreinInner J x y = ⟪J y, x⟫_𝕜 = ⟪y₁, x₁⟫_𝕜 - ⟪y₂, x₂⟫_𝕜`. -/
@[simp, grind =]
theorem kreinInner_fundamentalSymmetry_apply (x y : WithLp 2 (H₁ × H₂)) :
    kreinInner (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) x y =
      ⟪y.fst, x.fst⟫_𝕜 - ⟪y.snd, x.snd⟫_𝕜 := by
  simp [kreinInner_apply, WithLp.prod_inner_apply, sub_eq_add_neg]

/-- Evaluation bridge for left-conjugate notation:
`⟪J x, y⟫_𝕜 = InnerProductSpace.kreinInner J y x`. -/
theorem inner_fundamentalSymmetry_left (x y : WithLp 2 (H₁ × H₂)) :
    ⟪ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂ x, y⟫_𝕜 =
      kreinInner (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) y x :=
  rfl

/-- Conjugate symmetry of `kreinInner` for `fundamentalSymmetry` (without completeness). -/
theorem kreinInner_fundamentalSymmetry_conj_symm (x y : WithLp 2 (H₁ × H₂)) :
    starRingEnd 𝕜 (kreinInner (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) y x) =
      kreinInner (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) x y := by
  simp [kreinInner_fundamentalSymmetry_apply, inner_conj_symm]

/-- Evaluation bridge `⟪J x, y⟫_𝕜 = conj (kreinInner J x y)`. -/
theorem inner_fundamentalSymmetry_left_eq_star_kreinInner (x y : WithLp 2 (H₁ × H₂)) :
    ⟪ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂ x, y⟫_𝕜 =
      starRingEnd 𝕜 (kreinInner (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) x y) :=
  (kreinInner_fundamentalSymmetry_conj_symm 𝕜 y x).symm

/-- The Krein quadratic form `[x, x]_J` equals `‖x.fst‖² - ‖x.snd‖²`. -/
theorem kreinInner_fundamentalSymmetry_self_eq (x : WithLp 2 (H₁ × H₂)) :
    kreinInner (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) x x =
      ((‖x.fst‖ ^ 2 - ‖x.snd‖ ^ 2 : ℝ) : 𝕜) := by
  simp [inner_self_eq_norm_sq_to_K]

/-- Real part of the Krein quadratic form `[x, x]_J`. -/
theorem re_kreinInner_fundamentalSymmetry_self_eq (x : WithLp 2 (H₁ × H₂)) :
    RCLike.re (kreinInner (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) x x) =
      ‖x.fst‖ ^ 2 - ‖x.snd‖ ^ 2 := by
  rw [kreinInner_fundamentalSymmetry_self_eq, RCLike.ofReal_re]

end KreinInnerFundamentalSymmetry

section KreinNonnegSubspaces

/-- The topological closure of a `J`-nonnegative subspace is `J`-nonnegative. -/
theorem IsKreinNonnegSubspace.topologicalClosure {𝕜 K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] {J : K →L[𝕜] K}
    {M : Submodule 𝕜 K} (hM : IsKreinNonnegSubspace J M) :
    IsKreinNonnegSubspace J M.topologicalClosure := by
  have hcont : Continuous fun x : K ↦ RCLike.re (kreinInner J x x) :=
    RCLike.reCLM.continuous.comp (J.continuous.inner continuous_id)
  have hclosed : IsClosed {x : K | 0 ≤ RCLike.re (kreinInner J x x)} :=
    isClosed_le continuous_const hcont
  have hsub : (M.topologicalClosure : Set K) ⊆ {x : K | 0 ≤ RCLike.re (kreinInner J x x)} := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal (fun x hx ↦ hM x hx) hclosed
  exact fun x hx ↦ hsub hx

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- On `WithLp 2 (H₁ × H₂)`, a subspace `M` is `J`-nonnegative iff `‖x.snd‖ ≤ ‖x.fst‖` for
all `x ∈ M`. -/
@[simp, grind =]
theorem isKreinNonnegSubspace_fundamentalSymmetry_iff_norm_snd_le_norm_fst
    (M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))) :
    IsKreinNonnegSubspace (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) M ↔
      ∀ x ∈ M, ‖x.snd‖ ≤ ‖x.fst‖ := by
  refine forall₂_congr fun x _ ↦ ?_
  rw [re_kreinInner_fundamentalSymmetry_self_eq, sub_nonneg,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem norm_snd_le_norm_fst_of_isKreinNonnegSubspace
    {M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))}
    (hM : IsKreinNonnegSubspace (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) M)
    {x : WithLp 2 (H₁ × H₂)} (hx : x ∈ M) :
    ‖x.snd‖ ≤ ‖x.fst‖ :=
  (isKreinNonnegSubspace_fundamentalSymmetry_iff_norm_snd_le_norm_fst M).1 hM x hx

theorem eq_zero_of_fst_eq_zero_of_isKreinNonnegSubspace
    {M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))}
    (hM : IsKreinNonnegSubspace (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) M)
    {x : WithLp 2 (H₁ × H₂)} (hx : x ∈ M) (hfst : x.fst = 0) :
    x = 0 := by
  have hsnd : x.snd = 0 := norm_le_zero_iff.mp <| by
    simpa [hfst] using norm_snd_le_norm_fst_of_isKreinNonnegSubspace hM hx
  exact WithLp.ofLp_injective 2 <| Prod.ext hfst hsnd

theorem norm_le_sqrt_two_mul_norm_fst_of_isKreinNonnegSubspace
    {M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))}
    (hM : IsKreinNonnegSubspace (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) M)
    {x : WithLp 2 (H₁ × H₂)} (hx : x ∈ M) :
    ‖x‖ ≤ √2 * ‖x.fst‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, WithLp.prod_norm_sq_eq_of_L2]
  have hsnd := pow_le_pow_left₀ (norm_nonneg _)
    (norm_snd_le_norm_fst_of_isKreinNonnegSubspace hM hx) 2
  linarith

end KreinNonnegSubspaces

end InnerProductSpace

/-! ### Maximal nonnegative subspaces and Krein graphs -/

namespace Submodule

section KreinSubspaces

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- A subspace `M` of `WithLp 2 (H₁ × H₂)` is *maximal Krein-nonnegative* when it is
`J`-nonnegative (`InnerProductSpace.IsKreinNonnegSubspace`) and admits no strictly larger
`J`-nonnegative subspace. -/
def IsKreinMaxNonneg (M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))) : Prop :=
  InnerProductSpace.IsKreinNonnegSubspace (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) M ∧
    ∀ N : Submodule 𝕜 (WithLp 2 (H₁ × H₂)),
      InnerProductSpace.IsKreinNonnegSubspace (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) N →
      M ≤ N → N = M

/-- Definitional expansion of `Submodule.IsKreinMaxNonneg`. -/
theorem isKreinMaxNonneg_def (M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))) :
    M.IsKreinMaxNonneg ↔
      InnerProductSpace.IsKreinNonnegSubspace (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) M ∧
        ∀ N : Submodule 𝕜 (WithLp 2 (H₁ × H₂)),
          InnerProductSpace.IsKreinNonnegSubspace
            (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) N →
          M ≤ N → N = M := Iff.rfl

theorem IsKreinMaxNonneg.isKreinNonnegSubspace {M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))}
    (hM : M.IsKreinMaxNonneg) :
    InnerProductSpace.IsKreinNonnegSubspace (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) M :=
  hM.1

/-- Every maximal nonnegative subspace is closed in `WithLp 2 (H₁ × H₂)`. -/
theorem IsKreinMaxNonneg.isClosed {M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))}
    (hM : M.IsKreinMaxNonneg) : IsClosed (M : Set (WithLp 2 (H₁ × H₂))) := by
  have hcl : M.topologicalClosure = M :=
    hM.2 M.topologicalClosure hM.1.topologicalClosure M.le_topologicalClosure
  rw [← hcl, Submodule.topologicalClosure_coe]
  exact isClosed_closure

/-- Over complete Hilbert spaces, every maximal nonnegative subspace is complete. -/
theorem IsKreinMaxNonneg.completeSpace [CompleteSpace H₁] [CompleteSpace H₂]
    {M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))} (hM : M.IsKreinMaxNonneg) : CompleteSpace M :=
  hM.isClosed.completeSpace_coe

/-- The graph subspace `{WithLp.toLp 2 (x₁, X x₁) | x₁ : H₁}` of `X : H₁ →L[𝕜] H₂` inside
`WithLp 2 (H₁ × H₂)`. -/
def kreinGraph (X : H₁ →L[𝕜] H₂) : Submodule 𝕜 (WithLp 2 (H₁ × H₂)) :=
  LinearMap.range (WithLp.inlL 2 𝕜 H₁ H₂ + WithLp.inrL 2 𝕜 H₁ H₂ ∘L X).toLinearMap

/-- Definitional expansion of `Submodule.kreinGraph`. -/
theorem kreinGraph_def (X : H₁ →L[𝕜] H₂) :
    kreinGraph X =
      LinearMap.range (WithLp.inlL 2 𝕜 H₁ H₂ + WithLp.inrL 2 𝕜 H₁ H₂ ∘L X).toLinearMap := rfl

/-- Membership characterization of `kreinGraph X`: `x ∈ kreinGraph X ↔ x.snd = X x.fst`. -/
@[simp, grind =]
theorem mem_kreinGraph_iff {X : H₁ →L[𝕜] H₂} {x : WithLp 2 (H₁ × H₂)} :
    x ∈ kreinGraph X ↔ x.snd = X x.fst := by
  rw [kreinGraph_def, LinearMap.mem_range]
  constructor
  · rintro ⟨x₁, rfl⟩
    simp
  · intro h
    refine ⟨x.fst, WithLp.ofLp_injective 2 <| Prod.ext (by simp) ?_⟩
    simp [h]

/-- Existential graph membership characterization. -/
theorem mem_kreinGraph_iff_exists {X : H₁ →L[𝕜] H₂} {x : WithLp 2 (H₁ × H₂)} :
    x ∈ kreinGraph X ↔ ∃ x₁ : H₁, WithLp.toLp 2 (x₁, X x₁) = x := by
  rw [mem_kreinGraph_iff]
  constructor
  · intro h
    exact ⟨x.fst, WithLp.ofLp_injective 2 <| Prod.ext rfl h.symm⟩
  · rintro ⟨x₁, rfl⟩
    rfl

theorem toLp_mem_kreinGraph_iff {X : H₁ →L[𝕜] H₂} {x₁ : H₁} {x₂ : H₂} :
    WithLp.toLp 2 (x₁, x₂) ∈ kreinGraph X ↔ x₂ = X x₁ := by
  simp [mem_kreinGraph_iff]

theorem toLp_apply_mem_kreinGraph (X : H₁ →L[𝕜] H₂) (x₁ : H₁) :
    WithLp.toLp 2 (x₁, X x₁) ∈ kreinGraph X :=
  toLp_mem_kreinGraph_iff.2 rfl

/-- Every graph subspace `kreinGraph X` is closed. -/
theorem isClosed_kreinGraph (X : H₁ →L[𝕜] H₂) :
    IsClosed (kreinGraph X : Set (WithLp 2 (H₁ × H₂))) := by
  have hset : (kreinGraph X : Set (WithLp 2 (H₁ × H₂))) =
      {x : WithLp 2 (H₁ × H₂) | x.snd = X x.fst} := by
    ext x
    exact mem_kreinGraph_iff
  rw [hset]
  exact isClosed_eq (WithLp.sndL 2 𝕜 H₁ H₂).continuous
    (X.continuous.comp (WithLp.fstL 2 𝕜 H₁ H₂).continuous)

/-- Over complete Hilbert spaces, `kreinGraph X` is complete. -/
theorem completeSpace_kreinGraph [CompleteSpace H₁] [CompleteSpace H₂] (X : H₁ →L[𝕜] H₂) :
    CompleteSpace (kreinGraph X) :=
  (isClosed_kreinGraph X).completeSpace_coe

/-- The zero graph `kreinGraph 0` is the range of `WithLp.inlL 2 𝕜 H₁ H₂`. -/
theorem kreinGraph_zero :
    kreinGraph (0 : H₁ →L[𝕜] H₂) = LinearMap.range (WithLp.inlL 2 𝕜 H₁ H₂).toLinearMap := by
  ext x
  rw [mem_kreinGraph_iff, LinearMap.mem_range]
  change x.snd = 0 ↔ _
  exact ⟨fun h ↦ ⟨x.fst, WithLp.ofLp_injective 2 <| Prod.ext rfl h.symm⟩,
    fun ⟨_, hy⟩ ↦ hy ▸ rfl⟩

/-- Orthogonal complement of `kreinGraph 0`: `x ∈ (kreinGraph 0)ᗮ ↔ x.fst = 0`. -/
theorem mem_orthogonal_kreinGraph_zero_iff {x : WithLp 2 (H₁ × H₂)} :
    x ∈ (kreinGraph (0 : H₁ →L[𝕜] H₂))ᗮ ↔ x.fst = 0 := by
  constructor
  · intro hx
    have h0 := (Submodule.mem_orthogonal (kreinGraph (0 : H₁ →L[𝕜] H₂)) x).1 hx
      (WithLp.toLp 2 (x.fst, 0)) (toLp_mem_kreinGraph_iff.2 rfl)
    have h1 : ⟪x.fst, x.fst⟫_𝕜 = 0 := by
      simpa [WithLp.prod_inner_apply] using h0
    exact inner_self_eq_zero.1 h1
  · intro hfst
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [mem_kreinGraph_iff] at hu
    change u.snd = 0 at hu
    simp [WithLp.prod_inner_apply, hu, hfst]

/-- Bridge to `Submodule.graphSubspace`: `kreinGraph X` equals
`(kreinGraph 0).graphSubspace (inrL ∘L X ∘L fstL)`. -/
theorem kreinGraph_eq_graphSubspace (X : H₁ →L[𝕜] H₂) :
    kreinGraph X =
      (kreinGraph (0 : H₁ →L[𝕜] H₂)).graphSubspace
        (WithLp.inrL 2 𝕜 H₁ H₂ ∘L X ∘L WithLp.fstL 2 𝕜 H₁ H₂) := by
  ext y
  rw [mem_kreinGraph_iff, Submodule.mem_graphSubspace]
  constructor
  · intro hy
    refine ⟨WithLp.toLp 2 (y.fst, 0), toLp_mem_kreinGraph_iff.2 rfl, ?_⟩
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp [hy])
  · rintro ⟨u, hu, rfl⟩
    rw [mem_kreinGraph_iff] at hu
    change u.snd = 0 at hu
    simp [hu]

/-- Bridge to `Submodule.IsAngularOperator`: the tilted operator `inrL ∘L X ∘L fstL` is an
angular operator over `kreinGraph 0`. -/
theorem isAngularOperator_kreinGraph [CompleteSpace H₁] [CompleteSpace H₂]
    (X : H₁ →L[𝕜] H₂) :
    let _ : CompleteSpace (kreinGraph (0 : H₁ →L[𝕜] H₂)) := completeSpace_kreinGraph 0
    (kreinGraph (0 : H₁ →L[𝕜] H₂)).IsAngularOperator
      (WithLp.inrL 2 𝕜 H₁ H₂ ∘L X ∘L WithLp.fstL 2 𝕜 H₁ H₂) := by
  let _ : CompleteSpace (kreinGraph (0 : H₁ →L[𝕜] H₂)) := completeSpace_kreinGraph 0
  rw [Submodule.isAngularOperator_iff]
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [mem_orthogonal_kreinGraph_zero_iff] at hx
    simp [hx]
  · rw [mem_orthogonal_kreinGraph_zero_iff]
    simp

/-- Converse bridge: any `Submodule.graphSubspace` over `kreinGraph 0` defined by an angular
operator `Y` is `kreinGraph (sndL ∘L Y ∘L inlL)`. -/
theorem graphSubspace_eq_kreinGraph_of_isAngularOperator [CompleteSpace H₁] [CompleteSpace H₂]
    {Y : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    (hY :
      let _ : CompleteSpace (kreinGraph (0 : H₁ →L[𝕜] H₂)) := completeSpace_kreinGraph 0
      (kreinGraph (0 : H₁ →L[𝕜] H₂)).IsAngularOperator Y) :
    (kreinGraph (0 : H₁ →L[𝕜] H₂)).graphSubspace Y =
      kreinGraph (WithLp.sndL 2 𝕜 H₁ H₂ ∘L Y ∘L WithLp.inlL 2 𝕜 H₁ H₂) := by
  let _ : CompleteSpace (kreinGraph (0 : H₁ →L[𝕜] H₂)) := completeSpace_kreinGraph 0
  have hY' : (kreinGraph (0 : H₁ →L[𝕜] H₂)).IsAngularOperator Y := hY
  have hY_eq :
      Y = WithLp.inrL 2 𝕜 H₁ H₂ ∘L (WithLp.sndL 2 𝕜 H₁ H₂ ∘L Y ∘L WithLp.inlL 2 𝕜 H₁ H₂) ∘L
        WithLp.fstL 2 𝕜 H₁ H₂ := by
    ext x
    have hx_split : x = WithLp.inlL 2 𝕜 H₁ H₂ x.fst + WithLp.toLp 2 (0, x.snd) :=
      WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    have hY_snd : Y (WithLp.toLp 2 (0, x.snd)) = 0 :=
      hY'.apply_eq_zero_of_mem_orthogonal (mem_orthogonal_kreinGraph_zero_iff.2 rfl)
    have hY_fst : (Y (WithLp.inlL 2 𝕜 H₁ H₂ x.fst)).fst = 0 :=
      mem_orthogonal_kreinGraph_zero_iff.1 (hY'.apply_mem_orthogonal _)
    have hYx : Y x = Y (WithLp.inlL 2 𝕜 H₁ H₂ x.fst) := by
      conv_lhs => rw [hx_split, map_add, hY_snd, add_zero]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · simpa [hYx] using hY_fst
    · simp [hYx]
  conv_lhs => rw [hY_eq]
  rw [← kreinGraph_eq_graphSubspace]

/-- The orthogonal projection onto `kreinGraph 0` coincides with `InnerProductSpace.kreinPosProj
(fundamentalSymmetry 𝕜 H₁ H₂)`. -/
theorem starProjection_kreinGraph_zero [CompleteSpace H₁] [CompleteSpace H₂] :
    let _ : CompleteSpace (kreinGraph (0 : H₁ →L[𝕜] H₂)) := completeSpace_kreinGraph 0
    (kreinGraph (0 : H₁ →L[𝕜] H₂)).starProjection =
      InnerProductSpace.kreinPosProj (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) := by
  let _ : CompleteSpace (kreinGraph (0 : H₁ →L[𝕜] H₂)) := completeSpace_kreinGraph 0
  rw [ContinuousLinearMap.kreinPosProj_fundamentalSymmetry]
  ext x
  have hx_split : x = WithLp.toLp 2 (x.fst, 0) + WithLp.toLp 2 (0, x.snd) :=
    WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  have h1 : WithLp.toLp 2 (x.fst, (0 : H₂)) ∈ kreinGraph (0 : H₁ →L[𝕜] H₂) :=
    toLp_mem_kreinGraph_iff.2 rfl
  have h2 : WithLp.toLp 2 ((0 : H₁), x.snd) ∈ (kreinGraph (0 : H₁ →L[𝕜] H₂))ᗮ :=
    mem_orthogonal_kreinGraph_zero_iff.2 rfl
  conv_lhs => rw [hx_split, map_add]
  rw [starProjection_eq_self_iff.2 h1, (starProjection_apply_eq_zero_iff _).2 h2, add_zero]
  rfl

/-- The map `X ↦ kreinGraph X` is injective. -/
theorem kreinGraph_injective :
    Function.Injective (kreinGraph (𝕜 := 𝕜) (H₁ := H₁) (H₂ := H₂)) := by
  intro X Y hXY
  ext x₁
  have hx : WithLp.toLp 2 (x₁, X x₁) ∈ kreinGraph Y := hXY ▸ toLp_apply_mem_kreinGraph X x₁
  exact toLp_mem_kreinGraph_iff.1 hx

@[simp, grind =]
theorem kreinGraph_eq_iff {X Y : H₁ →L[𝕜] H₂} : kreinGraph X = kreinGraph Y ↔ X = Y :=
  kreinGraph_injective.eq_iff

/-- `kreinGraph X` is Krein-nonnegative if and only if `‖X‖ ≤ 1`. -/
@[grind =]
theorem isKreinNonnegSubspace_kreinGraph_iff (X : H₁ →L[𝕜] H₂) :
    InnerProductSpace.IsKreinNonnegSubspace
      (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) (kreinGraph X) ↔ ‖X‖ ≤ 1 := by
  rw [InnerProductSpace.isKreinNonnegSubspace_fundamentalSymmetry_iff_norm_snd_le_norm_fst]
  constructor
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x₁ ↦ ?_
    simpa [one_mul] using h (WithLp.toLp 2 (x₁, X x₁)) (toLp_apply_mem_kreinGraph X x₁)
  · intro hX x hx
    rw [mem_kreinGraph_iff.1 hx]
    exact (X.le_opNorm x.fst).trans (mul_le_of_le_one_left (norm_nonneg _) hX)

/-- `kreinGraph X` is maximal Krein-nonnegative if and only if `‖X‖ ≤ 1`. -/
@[simp, grind =]
theorem isKreinMaxNonneg_kreinGraph_iff (X : H₁ →L[𝕜] H₂) :
    (kreinGraph X).IsKreinMaxNonneg ↔ ‖X‖ ≤ 1 := by
  constructor
  · exact fun h ↦ (isKreinNonnegSubspace_kreinGraph_iff X).1 h.1
  · intro hX
    refine ⟨(isKreinNonnegSubspace_kreinGraph_iff X).2 hX, fun N hN hMN ↦ le_antisymm ?_ hMN⟩
    intro y hy
    rw [mem_kreinGraph_iff]
    set z : WithLp 2 (H₁ × H₂) := y - WithLp.toLp 2 (y.fst, X y.fst)
    have hzN : z ∈ N := N.sub_mem hy (hMN (toLp_apply_mem_kreinGraph X y.fst))
    have hzfst : z.fst = 0 := sub_self y.fst
    have hz0 : z = 0 :=
      InnerProductSpace.eq_zero_of_fst_eq_zero_of_isKreinNonnegSubspace hN hzN hzfst
    have hzsnd : z.snd = 0 := congrArg WithLp.snd hz0
    exact sub_eq_zero.mp hzsnd

/-- **Maximal nonnegative graph classification**: on complete Hilbert spaces, a subspace `M` of
`WithLp 2 (H₁ × H₂)` is maximal Krein-nonnegative if and only if `M = kreinGraph X` for some
contraction `X : H₁ →L[𝕜] H₂` with `‖X‖ ≤ 1`. -/
theorem isKreinMaxNonneg_iff_exists_kreinGraph [CompleteSpace H₁] [CompleteSpace H₂]
    (M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))) :
    M.IsKreinMaxNonneg ↔ ∃ X : H₁ →L[𝕜] H₂, ‖X‖ ≤ 1 ∧ M = kreinGraph X := by
  constructor
  · intro hM
    have hM_comp : CompleteSpace M := hM.completeSpace
    let fstSub : M →L[𝕜] H₁ := (WithLp.fstL 2 𝕜 H₁ H₂).comp M.subtypeL
    have hanti : AntilipschitzWith ⟨√2, Real.sqrt_nonneg 2⟩ fstSub :=
      AddMonoidHomClass.antilipschitz_of_bound fstSub fun x ↦
        InnerProductSpace.norm_le_sqrt_two_mul_norm_fst_of_isKreinNonnegSubspace hM.1 x.property
    let M₁ : Submodule 𝕜 H₁ := M.map (WithLp.fstL 2 𝕜 H₁ H₂).toLinearMap
    have hM₁_set : (M₁ : Set H₁) = Set.range fstSub := by ext y; simp [M₁, fstSub]
    have hM₁_closed : IsClosed (M₁ : Set H₁) :=
      hM₁_set ▸ (hanti.isComplete_range fstSub.uniformContinuous).isClosed
    have hM₁_comp : CompleteSpace M₁ := hM₁_closed.completeSpace_coe
    have hM₁_top : M₁ = ⊤ := by
      by_contra hne
      obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ := exists_mem_ne_zero_of_ne_bot
        fun hbot ↦ hne (M₁.orthogonal_eq_bot_iff.1 hbot)
      let u : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (u₁, 0)
      let N : Submodule 𝕜 (WithLp 2 (H₁ × H₂)) := M ⊔ Submodule.span 𝕜 {u}
      have hN_nonneg : InnerProductSpace.IsKreinNonnegSubspace
          (ContinuousLinearMap.fundamentalSymmetry 𝕜 H₁ H₂) N := by
        rw [InnerProductSpace.isKreinNonnegSubspace_fundamentalSymmetry_iff_norm_snd_le_norm_fst]
        rintro _ hz
        obtain ⟨x, hxM, _, hy, rfl⟩ := Submodule.mem_sup.1 hz
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        have hx₁_mem : x.fst ∈ M₁ := ⟨x, hxM, rfl⟩
        have horth : ⟪x.fst, c • u₁⟫_𝕜 = 0 :=
          Submodule.inner_right_of_mem_orthogonal hx₁_mem (M₁ᗮ.smul_mem c hu₁_mem)
        have hfst_sq : ‖(x + c • u).fst‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖c • u₁‖ ^ 2 := by
          have hadd : (x + c • u).fst = x.fst + c • u₁ := by simp [u]
          rw [hadd, sq, sq, sq,
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [show (x + c • u).snd = x.snd by simp [u], hfst_sq]
        have hx_le := pow_le_pow_left₀ (norm_nonneg _)
          (InnerProductSpace.norm_snd_le_norm_fst_of_isKreinNonnegSubspace hM.1 hxM) 2
        linarith [sq_nonneg ‖c • u₁‖]
      have hNM : N = M := hM.2 N hN_nonneg le_sup_left
      have huM : u ∈ M := by
        rw [← hNM]
        exact (le_sup_right : Submodule.span 𝕜 {u} ≤ N) (Submodule.subset_span rfl)
      exact hu₁_ne (Submodule.disjoint_def.1 M₁.isCompl_orthogonal.disjoint u₁
        ⟨u, huM, rfl⟩ hu₁_mem)
    have hfst_inj : Function.Injective fstSub.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      exact fun x hx ↦ Subtype.ext
        (InnerProductSpace.eq_zero_of_fst_eq_zero_of_isKreinNonnegSubspace hM.1 x.property
          (by simpa [fstSub] using hx))
    have hfst_surj : Function.Surjective fstSub.toLinearMap := fun x₁ ↦ by
      have hx₁ : x₁ ∈ M₁ := hM₁_top ▸ trivial
      obtain ⟨x, hxM, hx⟩ := hx₁
      exact ⟨⟨x, hxM⟩, hx⟩
    let e : M ≃ₗ[𝕜] H₁ := LinearEquiv.ofBijective fstSub.toLinearMap ⟨hfst_inj, hfst_surj⟩
    let X₀ : H₁ →ₗ[𝕜] H₂ :=
      (WithLp.sndL 2 𝕜 H₁ H₂).toLinearMap ∘ₗ M.subtype ∘ₗ e.symm.toLinearMap
    have hX₀_bound : ∀ x₁ : H₁, ‖X₀ x₁‖ ≤ 1 * ‖x₁‖ := fun x₁ ↦ by
      have hx₁_eq : ((e.symm x₁ : M) : WithLp 2 (H₁ × H₂)).fst = x₁ := e.apply_symm_apply x₁
      calc ‖X₀ x₁‖ = ‖((e.symm x₁ : M) : WithLp 2 (H₁ × H₂)).snd‖ := rfl
        _ ≤ ‖((e.symm x₁ : M) : WithLp 2 (H₁ × H₂)).fst‖ :=
            InnerProductSpace.norm_snd_le_norm_fst_of_isKreinNonnegSubspace hM.1
              (e.symm x₁).property
        _ = 1 * ‖x₁‖ := by rw [hx₁_eq, one_mul]
    let X : H₁ →L[𝕜] H₂ := X₀.mkContinuous 1 hX₀_bound
    have hM_eq : M = kreinGraph X := by
      ext y; rw [mem_kreinGraph_iff]
      refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · have heq : ⟨y, hy⟩ = e.symm y.fst := (e.symm_apply_apply ⟨y, hy⟩).symm
        change y.snd = ((e.symm y.fst : M) : WithLp 2 (H₁ × H₂)).snd
        rw [← heq]
      · have hy_eq : ((e.symm y.fst : M) : WithLp 2 (H₁ × H₂)) = y :=
          WithLp.ofLp_injective 2 <| Prod.ext (e.apply_symm_apply y.fst) hy.symm
        exact hy_eq ▸ (e.symm y.fst).property
    exact ⟨X, LinearMap.mkContinuous_norm_le X₀ zero_le_one hX₀_bound, hM_eq⟩
  · rintro ⟨X, hX, rfl⟩
    exact (isKreinMaxNonneg_kreinGraph_iff X).2 hX

/-- Every maximal Krein-nonnegative subspace on complete Hilbert spaces is the graph of a
*unique* contraction `X : H₁ →L[𝕜] H₂` with `‖X‖ ≤ 1`. -/
theorem existsUnique_kreinGraph_of_isKreinMaxNonneg [CompleteSpace H₁] [CompleteSpace H₂]
    {M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))} (hM : M.IsKreinMaxNonneg) :
    ∃! X : H₁ →L[𝕜] H₂, ‖X‖ ≤ 1 ∧ M = kreinGraph X := by
  obtain ⟨X, hX, rfl⟩ := (isKreinMaxNonneg_iff_exists_kreinGraph M).1 hM
  exact ⟨X, ⟨hX, rfl⟩, fun Y ⟨_, hXY⟩ ↦ (kreinGraph_injective hXY).symm⟩

end KreinSubspaces

end Submodule

/-! ### `J`-selfadjointness and the Krein–Riccati equation -/

namespace ContinuousLinearMap

section JSelfAdjoint

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- An operator `T` on `WithLp 2 (H₁ × H₂)` is *`J`-selfadjoint* when it equals its Krein adjoint
`InnerProductSpace.kreinAdjoint (fundamentalSymmetry 𝕜 H₁ H₂) T = T`. -/
def IsJSelfAdjoint (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) : Prop :=
  InnerProductSpace.kreinAdjoint (fundamentalSymmetry 𝕜 H₁ H₂) T = T

/-- Definitional expansion of `ContinuousLinearMap.IsJSelfAdjoint` via
`InnerProductSpace.kreinAdjoint`. -/
theorem isJSelfAdjoint_def (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    T.IsJSelfAdjoint ↔
      InnerProductSpace.kreinAdjoint (fundamentalSymmetry 𝕜 H₁ H₂) T = T := Iff.rfl

/-- Intertwining characterization of `J`-selfadjointness: `J ∘L T = T† ∘L J`. -/
theorem isJSelfAdjoint_iff_comp_eq_adjoint_comp
    (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    T.IsJSelfAdjoint ↔
      fundamentalSymmetry 𝕜 H₁ H₂ ∘L T = T.adjoint ∘L fundamentalSymmetry 𝕜 H₁ H₂ := by
  rw [isJSelfAdjoint_def, InnerProductSpace.kreinAdjoint_def]
  have hid : fundamentalSymmetry 𝕜 H₁ H₂ ∘L fundamentalSymmetry 𝕜 H₁ H₂ = .id 𝕜 _ :=
    fundamentalSymmetry_comp_self 𝕜 H₁ H₂
  constructor <;> intro h <;>
    simpa only [← comp_assoc, hid, id_comp] using
      (congrArg (fun S ↦ fundamentalSymmetry 𝕜 H₁ H₂ ∘L S) h).symm

/-- `T` is `J`-selfadjoint if and only if `J ∘L T` is self-adjoint. -/
theorem isJSelfAdjoint_iff_isSelfAdjoint (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    T.IsJSelfAdjoint ↔ IsSelfAdjoint (fundamentalSymmetry 𝕜 H₁ H₂ ∘L T) := by
  rw [isJSelfAdjoint_iff_comp_eq_adjoint_comp, isSelfAdjoint_iff', adjoint_comp,
    adjoint_fundamentalSymmetry, eq_comm]

/-- `T` is `J`-selfadjoint if and only if `[T x, y]_J = [x, T y]_J` for all `x, y`. -/
theorem isJSelfAdjoint_iff_kreinInner (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    T.IsJSelfAdjoint ↔
      ∀ x y, InnerProductSpace.kreinInner (fundamentalSymmetry 𝕜 H₁ H₂) (T x) y =
        InnerProductSpace.kreinInner (fundamentalSymmetry 𝕜 H₁ H₂) x (T y) := by
  have hJ := isFundamentalSymmetry_fundamentalSymmetry 𝕜 H₁ H₂
  rw [isJSelfAdjoint_def]
  constructor
  · intro h x y
    rw [hJ.kreinInner_map_left T x y, h]
  · intro h
    ext y : 1
    have hJy : fundamentalSymmetry 𝕜 H₁ H₂
        (InnerProductSpace.kreinAdjoint (fundamentalSymmetry 𝕜 H₁ H₂) T y) =
        fundamentalSymmetry 𝕜 H₁ H₂ (T y) :=
      ext_inner_right 𝕜 fun x ↦ (hJ.kreinInner_map_left T x y).symm.trans (h x y)
    simpa only [hJ.involutive] using congrArg (fundamentalSymmetry 𝕜 H₁ H₂) hJy

/-- Block characterization of `J`-selfadjointness: `blockOp T₁₁ T₁₂ T₂₁ T₂₂` is `J`-selfadjoint
if and only if `T₁₁` and `T₂₂` are self-adjoint and `T₁₂† = -T₂₁`. -/
theorem isJSelfAdjoint_blockOp_iff
    (T₁₁ : H₁ →L[𝕜] H₁) (T₁₂ : H₂ →L[𝕜] H₁) (T₂₁ : H₁ →L[𝕜] H₂) (T₂₂ : H₂ →L[𝕜] H₂) :
    (blockOp T₁₁ T₁₂ T₂₁ T₂₂).IsJSelfAdjoint ↔
      IsSelfAdjoint T₁₁ ∧ IsSelfAdjoint T₂₂ ∧ T₁₂.adjoint = -T₂₁ := by
  rw [isJSelfAdjoint_iff_comp_eq_adjoint_comp, fundamentalSymmetry_def, adjoint_blockOp,
    blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff, isSelfAdjoint_iff',
    isSelfAdjoint_iff']
  simp only [id_comp, comp_id, neg_comp, comp_neg, zero_comp, comp_zero, add_zero, zero_add]
  refine ⟨fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦ ⟨h₁₁.symm, neg_inj.mp h₂₂.symm, h₂₁.symm⟩,
    fun ⟨h₁₁, h₂₂, h₁₂⟩ ↦ ⟨h₁₁.symm, ?_, h₁₂.symm, by rw [h₂₂]⟩⟩
  have := congrArg ContinuousLinearMap.adjoint h₁₂
  simpa [adjoint_adjoint] using this

/-- Block-entry characterization of `J`-selfadjointness for any `T`. -/
theorem isJSelfAdjoint_iff_blockEntries (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    T.IsJSelfAdjoint ↔ IsSelfAdjoint T.blockEntry11 ∧ IsSelfAdjoint T.blockEntry22 ∧
      T.blockEntry12.adjoint = -T.blockEntry21 := by
  conv_lhs => rw [← blockOp_blockEntries T]
  exact isJSelfAdjoint_blockOp_iff T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22

theorem IsJSelfAdjoint.adjoint_blockEntry12 {T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    (hT : T.IsJSelfAdjoint) : T.blockEntry12.adjoint = -T.blockEntry21 :=
  ((isJSelfAdjoint_iff_blockEntries T).1 hT).2.2

/-- For a `J`-selfadjoint operator `T`, the off-diagonal blocks have equal norms:
`‖T.blockEntry21‖ = ‖T.blockEntry12‖`. -/
theorem IsJSelfAdjoint.norm_blockEntry21_eq {T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
    (hT : T.IsJSelfAdjoint) : ‖T.blockEntry21‖ = ‖T.blockEntry12‖ := by
  have h := congrArg norm hT.adjoint_blockEntry12
  simpa [norm_neg, ContinuousLinearMap.adjoint.norm_map] using h.symm

end JSelfAdjoint

section KreinRiccati

section Algebraic

variable {𝕜 H₁ H₂ : Type*} [Ring 𝕜]
  [SeminormedAddCommGroup H₁] [SeminormedAddCommGroup H₂] [Module 𝕜 H₁] [Module 𝕜 H₂]

/-- The **Krein–Riccati operator**
`kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X := X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁`. -/
def kreinRiccati (T₁₁ : H₁ →L[𝕜] H₁) (T₁₂ : H₂ →L[𝕜] H₁) (T₂₁ : H₁ →L[𝕜] H₂)
    (T₂₂ : H₂ →L[𝕜] H₂) (X : H₁ →L[𝕜] H₂) : H₁ →L[𝕜] H₂ :=
  X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁

/-- Definitional expansion of `ContinuousLinearMap.kreinRiccati`. -/
theorem kreinRiccati_def (T₁₁ : H₁ →L[𝕜] H₁) (T₁₂ : H₂ →L[𝕜] H₁) (T₂₁ : H₁ →L[𝕜] H₂)
    (T₂₂ : H₂ →L[𝕜] H₂) (X : H₁ →L[𝕜] H₂) :
    kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X =
      X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁ := rfl

@[simp, grind =]
theorem kreinRiccati_apply (T₁₁ : H₁ →L[𝕜] H₁) (T₁₂ : H₂ →L[𝕜] H₁) (T₂₁ : H₁ →L[𝕜] H₂)
    (T₂₂ : H₂ →L[𝕜] H₂) (X : H₁ →L[𝕜] H₂) (x₁ : H₁) :
    kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X x₁ =
      X (T₁₂ (X x₁)) + X (T₁₁ x₁) - T₂₂ (X x₁) - T₂₁ x₁ := rfl

end Algebraic

section HilbertRiccati

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Connection with `ContinuousLinearMap.riccatiOp`:
`kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = -riccatiOp T₂₂ T₁₁ T₁₂ X - T₂₁`. -/
theorem kreinRiccati_eq_neg_riccatiOp_sub (T₁₁ : H₁ →L[𝕜] H₁) (T₁₂ : H₂ →L[𝕜] H₁)
    (T₂₁ : H₁ →L[𝕜] H₂) (T₂₂ : H₂ →L[𝕜] H₂) (X : H₁ →L[𝕜] H₂) :
    kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = -riccatiOp T₂₂ T₁₁ T₁₂ X - T₂₁ := by
  ext x₁
  simp only [kreinRiccati_apply, sub_apply, neg_apply, riccatiOp_apply]
  abel

/-- Sylvester-operator decomposition of `kreinRiccati`:
`kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = X ∘L T₁₂ ∘L X - T₂₂.sylvester T₁₁ X - T₂₁`. -/
theorem kreinRiccati_eq_sylvester (T₁₁ : H₁ →L[𝕜] H₁) (T₁₂ : H₂ →L[𝕜] H₁)
    (T₂₁ : H₁ →L[𝕜] H₂) (T₂₂ : H₂ →L[𝕜] H₂) (X : H₁ →L[𝕜] H₂) :
    kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X =
      X ∘L T₁₂ ∘L X - T₂₂.sylvester T₁₁ X - T₂₁ := by
  ext x₁
  simp only [kreinRiccati_apply, sub_apply, comp_apply, sylvester_apply]
  abel

/-- A graph subspace `kreinGraph X` is invariant under `blockOp T₁₁ T₁₂ T₂₁ T₂₂` if and only if
`X` solves the Krein–Riccati equation `kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0`. -/
@[simp, grind =]
theorem kreinGraph_mem_invtSubmodule_blockOp_iff (T₁₁ : H₁ →L[𝕜] H₁) (T₁₂ : H₂ →L[𝕜] H₁)
    (T₂₁ : H₁ →L[𝕜] H₂) (T₂₂ : H₂ →L[𝕜] H₂) (X : H₁ →L[𝕜] H₂) :
    Submodule.kreinGraph X ∈ Module.End.invtSubmodule (blockOp T₁₁ T₁₂ T₂₁ T₂₂).toLinearMap ↔
      kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
  rw [Module.End.mem_invtSubmodule, ContinuousLinearMap.ext_iff]
  constructor
  · intro h x₁
    have hmem := h (Submodule.toLp_apply_mem_kreinGraph X x₁)
    change WithLp.toLp 2 (T₁₁ x₁ + T₁₂ (X x₁), T₂₁ x₁ + T₂₂ (X x₁)) ∈
      Submodule.kreinGraph X at hmem
    rw [Submodule.toLp_mem_kreinGraph_iff, map_add] at hmem
    rw [kreinRiccati_apply, zero_apply, sub_eq_zero, sub_eq_iff_eq_add]
    simpa [add_comm] using hmem.symm
  · intro h x hx
    rw [Submodule.mem_kreinGraph_iff] at hx
    change WithLp.toLp 2 (T₁₁ x.fst + T₁₂ x.snd, T₂₁ x.fst + T₂₂ x.snd) ∈ Submodule.kreinGraph X
    rw [Submodule.toLp_mem_kreinGraph_iff, hx, map_add]
    have hx₁ := h x.fst
    rw [kreinRiccati_apply, zero_apply, sub_eq_zero, sub_eq_iff_eq_add] at hx₁
    simpa [add_comm] using hx₁.symm

/-- Graph invariance under an arbitrary operator `T` on `WithLp 2 (H₁ × H₂)` in terms of its four
block entries. -/
theorem kreinGraph_mem_invtSubmodule_iff (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (X : H₁ →L[𝕜] H₂) :
    Submodule.kreinGraph X ∈ Module.End.invtSubmodule T.toLinearMap ↔
      kreinRiccati T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0 := by
  conv_lhs => rw [← blockOp_blockEntries T]
  exact kreinGraph_mem_invtSubmodule_blockOp_iff _ _ _ _ X

/-- **Graph–Riccati invariance bijection**: on complete Hilbert spaces, a subspace `M` of
`WithLp 2 (H₁ × H₂)` is maximal Krein-nonnegative and `T`-invariant if and only if
`M = kreinGraph X` for a contraction `X : H₁ →L[𝕜] H₂` solving the Krein–Riccati equation. -/
theorem isKreinMaxNonneg_and_mem_invtSubmodule_iff [CompleteSpace H₁] [CompleteSpace H₂]
    (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (M : Submodule 𝕜 (WithLp 2 (H₁ × H₂))) :
    M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule T.toLinearMap ↔
      ∃ X : H₁ →L[𝕜] H₂, ‖X‖ ≤ 1 ∧
        kreinRiccati T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X = 0 ∧
        M = Submodule.kreinGraph X := by
  constructor
  · rintro ⟨hM, hinv⟩
    obtain ⟨X, hX, rfl⟩ := (Submodule.isKreinMaxNonneg_iff_exists_kreinGraph M).1 hM
    exact ⟨X, hX, (kreinGraph_mem_invtSubmodule_iff T X).1 hinv, rfl⟩
  · rintro ⟨X, hX, hric, rfl⟩
    exact ⟨(Submodule.isKreinMaxNonneg_kreinGraph_iff X).2 hX,
      (kreinGraph_mem_invtSubmodule_iff T X).2 hric⟩

end HilbertRiccati

end KreinRiccati

/-! ### Albeverio–Motovilov–Shkalikov contraction fixed-point theorem -/

section FixedPoint

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma fixedPoint_eq_zero_iff_kreinRiccati_eq_zero
    {T₁₁ : H₁ →L[𝕜] H₁} {T₁₂ : H₂ →L[𝕜] H₁} {T₂₁ : H₁ →L[𝕜] H₂} {T₂₂ : H₂ →L[𝕜] H₂}
    (hR : IsUnit (T₂₂.sylvester T₁₁)) (X : H₁ →L[𝕜] H₂) :
    (↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂)) (X ∘L T₁₂ ∘L X - T₂₁) = X ↔
      kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
  let R := T₂₂.sylvester T₁₁
  let Rinv : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂) := ↑hR.unit⁻¹
  have hmul : R ∘L Rinv = 1 := hR.mul_val_inv
  have hinv : Rinv ∘L R = 1 := hR.val_inv_mul
  rw [kreinRiccati_eq_sylvester]
  constructor
  · intro h
    have h' := congrArg R h
    have hR_eq : R (Rinv (X ∘L T₁₂ ∘L X - T₂₁)) = X ∘L T₁₂ ∘L X - T₂₁ :=
      DFunLike.congr_fun hmul (X ∘L T₁₂ ∘L X - T₂₁)
    rw [hR_eq] at h'
    rw [sub_right_comm, h', sub_self]
  · intro h
    have h' : R X = X ∘L T₁₂ ∘L X - T₂₁ := by
      have hsub : X ∘L T₁₂ ∘L X - T₂₁ - R X = 0 := by
        convert h using 1
        abel
      exact (sub_eq_zero.mp hsub).symm
    rw [← h']
    exact DFunLike.congr_fun hinv X

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma opNorm_comp3_le (A : H₁ →L[𝕜] H₂) (B : H₂ →L[𝕜] H₁) (C : H₁ →L[𝕜] H₂) :
    ‖A ∘L B ∘L C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)

private lemma norm_le_of_sq_quadratic_le {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b < 1) (ht1 : t ≤ 1) (hineq : t ≤ a * t ^ 2 + b) :
    t ≤ (1 - √(1 - 4 * a * b)) / (2 * a) := by
  have hdisc : 0 < 1 - 4 * a * b := by nlinarith [sq_nonneg (a - b)]
  set d : ℝ := √(1 - 4 * a * b)
  have hd_pos : 0 < d := Real.sqrt_pos.2 hdisc
  have hd_sq : d ^ 2 = 1 - 4 * a * b := Real.sq_sqrt hdisc.le
  have hlt_plus : 2 * a * t < 1 + d := by
    have hd_gt : 2 * a - 1 < d := by
      rcases lt_or_ge (2 * a - 1) 0 with h | h
      · exact h.trans hd_pos
      · exact (pow_lt_pow_iff_left₀ h hd_pos.le two_ne_zero).mp (by rw [hd_sq]; nlinarith)
    nlinarith
  have hfact : 0 ≤ (1 - 2 * a * t - d) * (1 - 2 * a * t + d) := by
    have : d ^ 2 ≤ (1 - 2 * a * t) ^ 2 := by
      rw [hd_sq]; nlinarith [mul_le_mul_of_nonneg_left hineq ha.le]
    nlinarith
  exact (le_div_iff₀ (by positivity)).2
    (by linarith [nonneg_of_mul_nonneg_left hfact (by linarith : 0 < 1 - 2 * a * t + d)])

omit [CompleteSpace H₁] in
/-- **Albeverio–Motovilov–Shkalikov contraction fixed-point theorem**: on inner product spaces
with `H₂` complete, if the Sylvester operator `R := T₂₂.sylvester T₁₁` is invertible and
`‖R⁻¹‖ * (‖T₁₂‖ + ‖T₂₁‖) < 1`, then the Krein–Riccati equation
`X ∘L T₁₂ ∘L X + X ∘L T₁₁ - T₂₂ ∘L X - T₂₁ = 0` has a unique contractive solution `‖X‖ ≤ 1`. -/
theorem existsUnique_contraction_kreinRiccati_eq_zero
    (T₁₁ : H₁ →L[𝕜] H₁) (T₁₂ : H₂ →L[𝕜] H₁) (T₂₁ : H₁ →L[𝕜] H₂) (T₂₂ : H₂ →L[𝕜] H₂)
    (hR : IsUnit (T₂₂.sylvester T₁₁))
    (hbound :
      ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ * (‖T₁₂‖ + ‖T₂₁‖) < 1) :
    ∃! X : H₁ →L[𝕜] H₂, ‖X‖ ≤ 1 ∧ kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
  let Rinv : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂) := ↑hR.unit⁻¹
  let Φ : (H₁ →L[𝕜] H₂) → (H₁ →L[𝕜] H₂) := fun X ↦ Rinv (X ∘L T₁₂ ∘L X - T₂₁)
  set a : ℝ := ‖Rinv‖ * ‖T₁₂‖
  set b : ℝ := ‖Rinv‖ * ‖T₂₁‖
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : a + b < 1 := by
    change ‖Rinv‖ * ‖T₁₂‖ + ‖Rinv‖ * ‖T₂₁‖ < 1
    rw [← mul_add]
    exact hbound
  have hΦ_norm (X : H₁ →L[𝕜] H₂) : ‖Φ X‖ ≤ a * ‖X‖ ^ 2 + b :=
    calc ‖Φ X‖ ≤ ‖Rinv‖ * ‖X ∘L T₁₂ ∘L X - T₂₁‖ := Rinv.le_opNorm _
      _ ≤ ‖Rinv‖ * (‖X ∘L T₁₂ ∘L X‖ + ‖T₂₁‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖Rinv‖ * (‖X‖ * ‖T₁₂‖ * ‖X‖ + ‖T₂₁‖) := by gcongr; exact opNorm_comp3_le X T₁₂ X
      _ = a * ‖X‖ ^ 2 + b := by simp [a, b]; ring
  have hΦ_lip (X Y : H₁ →L[𝕜] H₂) : ‖Φ X - Φ Y‖ ≤ a * (‖X‖ + ‖Y‖) * ‖X - Y‖ := by
    have hdiff : X ∘L T₁₂ ∘L X - Y ∘L T₁₂ ∘L Y =
        (X - Y) ∘L T₁₂ ∘L X + Y ∘L T₁₂ ∘L (X - Y) := by
      simp only [sub_comp, comp_sub]; abel
    calc ‖Φ X - Φ Y‖ = ‖Rinv (X ∘L T₁₂ ∘L X - Y ∘L T₁₂ ∘L Y)‖ := by rw [← map_sub]; congr 2; abel
      _ ≤ ‖Rinv‖ * ‖X ∘L T₁₂ ∘L X - Y ∘L T₁₂ ∘L Y‖ := Rinv.le_opNorm _
      _ ≤ ‖Rinv‖ * (‖(X - Y) ∘L T₁₂ ∘L X‖ + ‖Y ∘L T₁₂ ∘L (X - Y)‖) := by
          gcongr; rw [hdiff]; exact norm_add_le _ _
      _ ≤ ‖Rinv‖ * (‖X - Y‖ * ‖T₁₂‖ * ‖X‖ + ‖Y‖ * ‖T₁₂‖ * ‖X - Y‖) := by
          gcongr <;> exact opNorm_comp3_le _ _ _
      _ = a * (‖X‖ + ‖Y‖) * ‖X - Y‖ := by simp [a]; ring
  have hball {r Kval : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hK0 : 0 ≤ Kval) (hK1 : Kval < 1)
      (hmap : a * r ^ 2 + b ≤ r) (hlip : a * (r + r) ≤ Kval)
      (huniq_norm : ∀ Y, Φ Y = Y → ‖Y‖ ≤ 1 → ‖Y‖ ≤ r) :
      ∃! X : H₁ →L[𝕜] H₂, ‖X‖ ≤ 1 ∧ kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
    let K : NNReal := ⟨Kval, hK0⟩
    let s : Set (H₁ →L[𝕜] H₂) := Metric.closedBall 0 r
    have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
    have hsf : Set.MapsTo Φ s s := fun X hX ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hX ⊢
      calc ‖Φ X‖ ≤ a * ‖X‖ ^ 2 + b := hΦ_norm X
        _ ≤ a * r ^ 2 + b := by gcongr
        _ ≤ r := hmap
    have hcon : ContractingWith K (hsf.restrict Φ s s) := by
      refine ⟨hK1, LipschitzWith.of_dist_le_mul fun ⟨X, hX⟩ ⟨Y, hY⟩ ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hX hY
      rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      dsimp only [Set.MapsTo.restrict]
      calc ‖Φ X - Φ Y‖ ≤ a * (‖X‖ + ‖Y‖) * ‖X - Y‖ := hΦ_lip X Y
        _ ≤ a * (r + r) * ‖X - Y‖ := by gcongr
        _ ≤ (K : ℝ) * ‖X - Y‖ := by gcongr; exact hlip
    have h0mem : (0 : H₁ →L[𝕜] H₂) ∈ s := by simpa [s] using hr0
    obtain ⟨X, hXs, hXfix, -, -⟩ :=
      hcon.exists_fixedPoint' hsc hsf h0mem (edist_ne_top _ _)
    have hXr : ‖X‖ ≤ r := by simpa [s] using hXs
    refine ⟨X, ⟨hXr.trans hr1, (fixedPoint_eq_zero_iff_kreinRiccati_eq_zero hR X).1 hXfix⟩,
      fun Y ⟨hYn, hYr⟩ ↦ ?_⟩
    have hYfix : Φ Y = Y := (fixedPoint_eq_zero_iff_kreinRiccati_eq_zero hR Y).2 hYr
    have hYs : Y ∈ s := by simpa [s] using huniq_norm Y hYfix hYn
    exact congrArg Subtype.val <|
      hcon.fixedPoint_unique' (x := (⟨Y, hYs⟩ : s)) (y := (⟨X, hXs⟩ : s))
        (Subtype.ext hYfix) (Subtype.ext hXfix)
  rcases ha0.eq_or_lt with ha_zero | ha_pos
  · exact hball zero_le_one le_rfl le_rfl zero_lt_one (by linarith) (by linarith) fun _ _ hY ↦ hY
  · have hdisc : 0 < 1 - 4 * a * b := by nlinarith [sq_nonneg (a - b)]
    set d : ℝ := √(1 - 4 * a * b)
    have hd_pos : 0 < d := Real.sqrt_pos.2 hdisc
    have hd_sq : d ^ 2 = 1 - 4 * a * b := Real.sq_sqrt hdisc.le
    have hd1 : d ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith⟩
    set r₀ : ℝ := (1 - d) / (2 * a)
    have hr₀_nonneg : 0 ≤ r₀ := div_nonneg (sub_nonneg.2 hd1) (by positivity)
    have hr₀_lt_one : r₀ < 1 := (div_lt_one (by positivity)).2 <| by
      have hd_gt : 1 - 2 * a < d := by
        rcases lt_or_ge (1 - 2 * a) 0 with h | h
        · exact h.trans hd_pos
        · exact (pow_lt_pow_iff_left₀ h hd_pos.le two_ne_zero).mp (by rw [hd_sq]; nlinarith)
      linarith
    have h2ar : 2 * a * r₀ = 1 - d := mul_div_cancel₀ _ (by positivity)
    have hr₀_eq : a * r₀ ^ 2 + b = r₀ := mul_left_cancel₀ (by positivity : 4 * a ≠ 0) <| by
      have h4 : 4 * a * (a * r₀ ^ 2 + b) = (2 * a * r₀) ^ 2 + 4 * a * b := by ring
      rw [h4, h2ar]; linarith
    exact hball hr₀_nonneg hr₀_lt_one.le (sub_nonneg.2 hd1) (by linarith) hr₀_eq.le
      (by linarith) fun Y hYfix hYnorm ↦
        norm_le_of_sq_quadratic_le ha_pos hb0 hab hYnorm (by simpa [hYfix] using hΦ_norm Y)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Any contractive solution of `kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0` under the AMS condition
`‖R⁻¹‖ * (‖T₁₂‖ + ‖T₂₁‖) < 1` is automatically a strict contraction (`‖X‖ < 1`). -/
theorem opNorm_lt_one_of_kreinRiccati_eq_zero
    {T₁₁ : H₁ →L[𝕜] H₁} {T₁₂ : H₂ →L[𝕜] H₁} {T₂₁ : H₁ →L[𝕜] H₂} {T₂₂ : H₂ →L[𝕜] H₂}
    (hR : IsUnit (T₂₂.sylvester T₁₁))
    (hbound :
      ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ * (‖T₁₂‖ + ‖T₂₁‖) < 1)
    {X : H₁ →L[𝕜] H₂} (hX : ‖X‖ ≤ 1) (hric : kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0) :
    ‖X‖ < 1 := by
  let Rinv : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂) := ↑hR.unit⁻¹
  have hfix : Rinv (X ∘L T₁₂ ∘L X - T₂₁) = X :=
    (fixedPoint_eq_zero_iff_kreinRiccati_eq_zero hR X).2 hric
  calc ‖X‖ = ‖Rinv (X ∘L T₁₂ ∘L X - T₂₁)‖ := by rw [hfix]
    _ ≤ ‖Rinv‖ * ‖X ∘L T₁₂ ∘L X - T₂₁‖ := Rinv.le_opNorm _
    _ ≤ ‖Rinv‖ * (‖X ∘L T₁₂ ∘L X‖ + ‖T₂₁‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖Rinv‖ * (‖X‖ * ‖T₁₂‖ * ‖X‖ + ‖T₂₁‖) := by gcongr; exact opNorm_comp3_le X T₁₂ X
    _ ≤ ‖Rinv‖ * (1 * ‖T₁₂‖ * 1 + ‖T₂₁‖) := by gcongr
    _ = ‖Rinv‖ * (‖T₁₂‖ + ‖T₂₁‖) := by ring
    _ < 1 := hbound

/-- Specialized AMS theorem for `J`-selfadjoint block operators: under `2 * ‖R⁻¹‖ * ‖T₁₂‖ < 1`,
the Krein–Riccati equation has a unique contractive solution `‖X‖ ≤ 1`. -/
theorem existsUnique_contraction_kreinRiccati_eq_zero_of_isJSelfAdjoint
    {T₁₁ : H₁ →L[𝕜] H₁} {T₁₂ : H₂ →L[𝕜] H₁} {T₂₁ : H₁ →L[𝕜] H₂} {T₂₂ : H₂ →L[𝕜] H₂}
    (hJ : (blockOp T₁₁ T₁₂ T₂₁ T₂₂).IsJSelfAdjoint)
    (hR : IsUnit (T₂₂.sylvester T₁₁))
    (hbound :
      2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ * ‖T₁₂‖ < 1) :
    ∃! X : H₁ →L[𝕜] H₂, ‖X‖ ≤ 1 ∧ kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
  have h21 : ‖T₂₁‖ = ‖T₁₂‖ := by
    simpa using hJ.norm_blockEntry21_eq
  refine existsUnique_contraction_kreinRiccati_eq_zero T₁₁ T₁₂ T₂₁ T₂₂ hR ?_
  rw [h21]
  linarith

/-- Reciprocal threshold formulation of the `J`-selfadjoint AMS theorem when `‖R⁻¹‖ ≠ 0`:
`‖T₁₂‖ < (2 * ‖R⁻¹‖)⁻¹` guarantees a unique contractive Krein–Riccati solution. -/
theorem existsUnique_contraction_kreinRiccati_eq_zero_of_norm_lt_inv
    {T₁₁ : H₁ →L[𝕜] H₁} {T₁₂ : H₂ →L[𝕜] H₁} {T₂₁ : H₁ →L[𝕜] H₂} {T₂₂ : H₂ →L[𝕜] H₂}
    (hJ : (blockOp T₁₁ T₁₂ T₂₁ T₂₂).IsJSelfAdjoint)
    (hR : IsUnit (T₂₂.sylvester T₁₁))
    (hRinv : ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ ≠ 0)
    (hbound :
      ‖T₁₂‖ < (2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖)⁻¹) :
    ∃! X : H₁ →L[𝕜] H₂, ‖X‖ ≤ 1 ∧ kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
  have hpos : 0 < 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ :=
    lt_of_le_of_ne (by positivity) (Ne.symm (mul_ne_zero two_ne_zero hRinv))
  have hmul_lt : 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ * ‖T₁₂‖ < 1 := by
    calc 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ * ‖T₁₂‖
        < (2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖) *
            (2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖)⁻¹ :=
          mul_lt_mul_of_pos_left hbound hpos
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  exact existsUnique_contraction_kreinRiccati_eq_zero_of_isJSelfAdjoint hJ hR hmul_lt

/-- **Maximal nonnegative invariant subspace existence and uniqueness**: a `J`-selfadjoint
operator `T` on `WithLp 2 (H₁ × H₂)` whose Sylvester operator `R = T₂₂.sylvester T₁₁` is
invertible with `2 * ‖R⁻¹‖ * ‖T₁₂‖ < 1` admits a unique maximal Krein-nonnegative `T`-invariant
subspace. -/
theorem existsUnique_isKreinMaxNonneg_invtSubmodule_of_isJSelfAdjoint
    (T : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))
    (hJ : T.IsJSelfAdjoint)
    (hR : IsUnit (T.blockEntry22.sylvester T.blockEntry11))
    (hbound :
      2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ * ‖T.blockEntry12‖ < 1) :
    ∃! M : Submodule 𝕜 (WithLp 2 (H₁ × H₂)),
      M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule T.toLinearMap := by
  have hJblk :
      (blockOp T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22).IsJSelfAdjoint := by
    simpa [blockOp_blockEntries] using hJ
  obtain ⟨X, ⟨hX, hric⟩, huniq⟩ :=
    existsUnique_contraction_kreinRiccati_eq_zero_of_isJSelfAdjoint hJblk hR hbound
  refine ⟨Submodule.kreinGraph X,
    (isKreinMaxNonneg_and_mem_invtSubmodule_iff T (Submodule.kreinGraph X)).2
      ⟨X, hX, hric, rfl⟩,
    fun M hM ↦ ?_⟩
  obtain ⟨Y, hY, hYric, rfl⟩ := (isKreinMaxNonneg_and_mem_invtSubmodule_iff T M).1 hM
  rw [huniq Y ⟨hY, hYric⟩]

/-- A uniform coercivity lower bound `δ * ‖Z‖ ≤ ‖D.sylvester A Z‖` (`0 < δ`) on an invertible
Sylvester operator yields the norm bound `‖(D.sylvester A)⁻¹‖ ≤ δ⁻¹`. -/
theorem opNorm_inv_sylvester_le_of_forall_mul_norm_le
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {D : F →L[𝕜] F} {A : G →L[𝕜] G} {δ : ℝ} (hδ : 0 < δ)
    (hR : IsUnit (D.sylvester A)) (hcoer : ∀ Z : G →L[𝕜] F, δ * ‖Z‖ ≤ ‖D.sylvester A Z‖) :
    ‖(↑hR.unit⁻¹ : (G →L[𝕜] F) →L[𝕜] (G →L[𝕜] F))‖ ≤ δ⁻¹ := by
  let Rinv : (G →L[𝕜] F) →L[𝕜] (G →L[𝕜] F) := ↑hR.unit⁻¹
  refine opNorm_le_bound _ (by positivity) fun W ↦ ?_
  have hmul : D.sylvester A (Rinv W) = W := by
    have h1 : (D.sylvester A) ∘L Rinv = 1 := hR.mul_val_inv
    exact DFunLike.congr_fun h1 W
  have h1 := hcoer (Rinv W)
  rw [hmul] at h1
  exact (le_inv_mul_iff₀ hδ).2 (by simpa [mul_comm] using h1)

/-- Numerical-range separated AMS corollary: if `T` is `J`-selfadjoint, `T₂₂.sylvester T₁₁` is
invertible, the quadratic forms of `T₁₁` and `T₂₂` are separated by `δ > 2 * ‖T₁₂‖`, then `T`
has a unique maximal nonnegative invariant subspace (and unique contractive Riccati solution). -/
theorem existsUnique_contraction_kreinRiccati_eq_zero_of_re_inner_sep
    {T₁₁ : H₁ →L[𝕜] H₁} {T₁₂ : H₂ →L[𝕜] H₁} {T₂₁ : H₁ →L[𝕜] H₂} {T₂₂ : H₂ →L[𝕜] H₂}
    (hJ : (blockOp T₁₁ T₁₂ T₂₁ T₂₂).IsJSelfAdjoint)
    (hR : IsUnit (T₂₂.sylvester T₁₁)) {c δ : ℝ} (hδ : 2 * ‖T₁₂‖ < δ)
    (hT₂₂ : ∀ y : H₂, RCLike.re ⟪T₂₂ y, y⟫_𝕜 ≤ c * ‖y‖ ^ 2)
    (hT₁₁ : ∀ x : H₁, (c + δ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪T₁₁ x, x⟫_𝕜) :
    ∃! X : H₁ →L[𝕜] H₂, ‖X‖ ≤ 1 ∧ kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  have hcoer : ∀ Z : H₁ →L[𝕜] H₂, δ * ‖Z‖ ≤ ‖T₂₂.sylvester T₁₁ Z‖ :=
    mul_norm_le_norm_sylvester_apply_of_re_inner_le_of_le_re_inner hT₂₂ hT₁₁
  have hnorm_inv :
      ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ ≤ δ⁻¹ :=
    opNorm_inv_sylvester_le_of_forall_mul_norm_le hδ_pos hR hcoer
  refine existsUnique_contraction_kreinRiccati_eq_zero_of_isJSelfAdjoint hJ hR ?_
  calc 2 * ‖(↑hR.unit⁻¹ : (H₁ →L[𝕜] H₂) →L[𝕜] (H₁ →L[𝕜] H₂))‖ * ‖T₁₂‖
      ≤ 2 * δ⁻¹ * ‖T₁₂‖ := by gcongr
    _ = (2 * ‖T₁₂‖) / δ := by ring
    _ < 1 := (div_lt_one hδ_pos).2 hδ

end FixedPoint

/-! ### Witnesses on `EuclideanSpace ℂ (Fin 2)` and `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma norm_smul_id_complex (c : ℂ) : ‖c • (1 : ℂ →L[ℂ] ℂ)‖ = ‖c‖ := by
  rw [norm_smul]; simp

private lemma isUnit_smul_id_complex {c : ℂ} (hc : c ≠ 0) :
    IsUnit (c • (1 : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))) := by
  refine isUnit_iff_exists.mpr ⟨c⁻¹ • 1, ?_, ?_⟩ <;>
    exact ContinuousLinearMap.ext fun Z ↦ ContinuousLinearMap.ext fun z ↦ by
      simp [smul_smul, mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]

private lemma norm_smul_id_clm_complex (c : ℂ) :
    ‖c • (1 : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))‖ = ‖c‖ := by
  let _ : Nontrivial (ℂ →L[ℂ] ℂ) := ⟨⟨1, 0, fun h ↦ one_ne_zero (DFunLike.congr_fun h 1)⟩⟩
  rw [norm_smul]; simp

private lemma clm_inv_smul_one {R : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)} {c : ℂ} (hc : c ≠ 0)
    (hR_eq : R = c • 1) (hR : IsUnit R) :
    (↑hR.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) = c⁻¹ • 1 := by
  have hmul : R * (c⁻¹ • (1 : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))) = 1 := by
    rw [hR_eq]
    refine ContinuousLinearMap.ext fun Z ↦ ContinuousLinearMap.ext fun z ↦ ?_
    change c * (c⁻¹ * Z z) = Z z
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  calc (↑hR.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))
      = ↑hR.unit⁻¹ * 1 := (mul_one _).symm
    _ = ↑hR.unit⁻¹ * (R * (c⁻¹ • 1)) := by rw [hmul]
    _ = (↑hR.unit⁻¹ * R) * (c⁻¹ • 1) := (mul_assoc _ _ _).symm
    _ = c⁻¹ • 1 := by rw [hR.val_inv_mul, one_mul]

private lemma not_isUnit_zero_clm (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ IsUnit (0 : (𝕜 →L[𝕜] 𝕜) →L[𝕜] (𝕜 →L[𝕜] 𝕜)) := by
  intro hu
  obtain ⟨g, hg, -⟩ := isUnit_iff_exists.1 hu
  have h0 : (0 : (𝕜 →L[𝕜] 𝕜) →L[𝕜] (𝕜 →L[𝕜] 𝕜)) = 1 := by rw [← zero_mul g]; exact hg
  have h1 := congrArg (fun L : (𝕜 →L[𝕜] 𝕜) →L[𝕜] (𝕜 →L[𝕜] 𝕜) ↦ L 1 1) h0
  simp at h1

private lemma unit_root_norm_and_sq (s : ℝ) (hs : s ^ 2 = 1) :
    let ω : ℂ := ⟨-1 / 2, s * √3 / 2⟩
    ‖ω‖ = 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  intro ω
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_def, ← Real.sqrt_one]
    congr 1
    simp only [Complex.normSq_apply, ω]
    nlinarith [sq_nonneg s]
  · apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, ω]
      nlinarith
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, ω]
      ring

/-- Positive witness on `EuclideanSpace ℂ (Fin 2)` splitting `WithLp 2 (ℂ × ℂ)`:
the `J`-selfadjoint Pythagorean-triple block operator `T = [[5, 4], [-4, -5]]` satisfies
`2 * ‖R⁻¹‖ * ‖T₁₂‖ = 4 / 5 < 1`, admits the unique contractive Riccati solution `X = (-1 / 2) • 1`
with `‖X‖ = 1 / 2`, and yields a nontrivial maximal nonnegative invariant subspace `M` whose
pullback `M_euc` to `EuclideanSpace ℂ (Fin 2)` is a proper `T_euc`-invariant line. -/
theorem kreinGraph_finTwo_pos_witness :
    ∃ (T_euc : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (e : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ))
      (T₁₁ T₁₂ T₂₁ T₂₂ : ℂ →L[ℂ] ℂ) (X : ℂ →L[ℂ] ℂ)
      (hR : IsUnit (T₂₂.sylvester T₁₁))
      (M_euc : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      let T := blockOp T₁₁ T₁₂ T₂₁ T₂₂
      (∀ x, e x = WithLp.toLp 2 (x 0, x 1)) ∧
      T_euc = e.symm.toContinuousLinearEquiv ∘L T ∘L e.toContinuousLinearEquiv ∧
      T₁₂ ≠ 0 ∧ T.IsJSelfAdjoint ∧
      2 * ‖(↑hR.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))‖ * ‖T₁₂‖ = 4 / 5 ∧
      ‖X‖ = 1 / 2 ∧ ‖X‖ ≤ 1 ∧ kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 ∧
      (Submodule.kreinGraph X).IsKreinMaxNonneg ∧
      Submodule.kreinGraph X ∈ Module.End.invtSubmodule T.toLinearMap ∧
      M_euc = (Submodule.kreinGraph X).map e.symm.toLinearMap ∧
      M_euc ≠ ⊥ ∧ M_euc ≠ ⊤ ∧ M_euc ∈ Module.End.invtSubmodule T_euc.toLinearMap := by
  let e : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ) := EuclideanSpace.finTwoEquivProd ℂ
  have he_spec : ∀ x : EuclideanSpace ℂ (Fin 2), e x = WithLp.toLp 2 (x 0, x 1) := fun x ↦
    WithLp.ofLp_injective 2 <| Prod.ext
      (EuclideanSpace.finTwoEquivProd_apply_fst x) (EuclideanSpace.finTwoEquivProd_apply_snd x)
  let T₁₁ : ℂ →L[ℂ] ℂ := (5 : ℂ) • 1
  let T₁₂ : ℂ →L[ℂ] ℂ := (4 : ℂ) • 1
  let T₂₁ : ℂ →L[ℂ] ℂ := (-4 : ℂ) • 1
  let T₂₂ : ℂ →L[ℂ] ℂ := (-5 : ℂ) • 1
  let T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := blockOp T₁₁ T₁₂ T₂₁ T₂₂
  let T_euc : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    e.symm.toContinuousLinearEquiv ∘L T ∘L e.toContinuousLinearEquiv
  let X : ℂ →L[ℂ] ℂ := (-1 / 2 : ℂ) • 1
  have hT₁₂_ne : T₁₂ ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h 1; simp [T₁₂] at h1
  have hJ : T.IsJSelfAdjoint := by
    rw [isJSelfAdjoint_blockOp_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isSelfAdjoint_iff', show T₁₁ = (5 : ℂ) • 1 from rfl, map_smulₛₗ, adjoint_one,
        map_ofNat]
    · rw [isSelfAdjoint_iff', show T₂₂ = (-5 : ℂ) • 1 from rfl, map_smulₛₗ, adjoint_one,
        map_neg, map_ofNat]
    · rw [show T₁₂ = (4 : ℂ) • 1 from rfl, show T₂₁ = (-4 : ℂ) • 1 from rfl, map_smulₛₗ,
        adjoint_one, map_ofNat, neg_smul, neg_neg]
  have hR_eq : T₂₂.sylvester T₁₁ = (-10 : ℂ) • (1 : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) := by
    refine ContinuousLinearMap.ext fun Z ↦ ContinuousLinearMap.ext fun z ↦ ?_
    simp only [sylvester_apply, sub_apply, comp_apply, smul_apply, one_apply_eq_self, T₁₁, T₂₂]
    rw [Z.map_smul (5 : ℂ) z, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have hR : IsUnit (T₂₂.sylvester T₁₁) := hR_eq ▸ isUnit_smul_id_complex (by norm_num)
  have hRinv_eq : (↑hR.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) = (-1 / 10 : ℂ) • 1 := by
    simpa [show ((-10 : ℂ)⁻¹ : ℂ) = -1 / 10 by norm_num] using
      clm_inv_smul_one (by norm_num) hR_eq hR
  have hRinv_norm : ‖(↑hR.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))‖ = 1 / 10 := by
    rw [hRinv_eq, norm_smul_id_clm_complex]; norm_num [Complex.norm_div]
  have hT₁₂_norm : ‖T₁₂‖ = 4 := by
    rw [show T₁₂ = (4 : ℂ) • 1 from rfl, norm_smul_id_complex]; norm_num
  have hbound : 2 * ‖(↑hR.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))‖ * ‖T₁₂‖ = 4 / 5 := by
    rw [hRinv_norm, hT₁₂_norm]; norm_num
  have hX_norm : ‖X‖ = 1 / 2 := by
    rw [show X = (-1 / 2 : ℂ) • 1 from rfl, norm_smul_id_complex]; norm_num [Complex.norm_div]
  have hX_le : ‖X‖ ≤ 1 := by linarith
  have hric : kreinRiccati T₁₁ T₁₂ T₂₁ T₂₂ X = 0 := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [kreinRiccati_apply, X, T₁₁, T₁₂, T₂₁, T₂₂, smul_apply, one_apply_eq_self,
      smul_eq_mul, zero_apply]; ring
  let M : Submodule ℂ (WithLp 2 (ℂ × ℂ)) := Submodule.kreinGraph X
  have hM_max : M.IsKreinMaxNonneg := (Submodule.isKreinMaxNonneg_kreinGraph_iff X).2 hX_le
  have hM_inv : M ∈ Module.End.invtSubmodule T.toLinearMap :=
    (kreinGraph_mem_invtSubmodule_blockOp_iff T₁₁ T₁₂ T₂₁ T₂₂ X).2 hric
  let M_euc : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := M.map e.symm.toLinearMap
  have hM_euc_ne_bot : M_euc ≠ ⊥ := fun hbot ↦ by
    have hv : e.symm (WithLp.toLp 2 (1, X 1)) ∈ M_euc :=
      ⟨WithLp.toLp 2 (1, X 1), Submodule.toLp_apply_mem_kreinGraph X 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hv
    have hv0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ (e w).fst) hv
    rw [e.apply_symm_apply, map_zero] at hv0; exact one_ne_zero hv0
  have hM_euc_ne_top : M_euc ≠ ⊤ := fun htop ↦ by
    obtain ⟨w, hwM, hw⟩ := (htop ▸ trivial : e.symm (WithLp.toLp 2 (0, 1)) ∈ M_euc)
    have hw_eq : w = WithLp.toLp 2 (0, 1) := by
      have h1 := congrArg e hw
      change e (e.symm w) = e (e.symm (WithLp.toLp 2 (0, 1))) at h1
      rwa [e.apply_symm_apply, e.apply_symm_apply] at h1
    dsimp only [M] at hwM
    rw [SetLike.mem_coe, hw_eq, Submodule.toLp_mem_kreinGraph_iff, map_zero] at hwM
    exact one_ne_zero hwM
  have hM_euc_inv : M_euc ∈ Module.End.invtSubmodule T_euc.toLinearMap := by
    rw [Module.End.mem_invtSubmodule]
    rintro _ ⟨w, hwM, rfl⟩
    refine ⟨T w, hM_inv hwM, ?_⟩
    change e.symm (T w) = T_euc (e.symm w)
    simp only [T_euc, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
  exact ⟨T_euc, e, T₁₁, T₁₂, T₂₁, T₂₂, X, hR, M_euc, he_spec, rfl, hT₁₂_ne, hJ, hbound, hX_norm,
    hX_le, hric, hM_max, hM_inv, rfl, hM_euc_ne_bot, hM_euc_ne_top, hM_euc_inv⟩

/-- Sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` splitting `WithLp 2 (ℂ × ℂ)`:
1. A non-contractive graph (`X₂ = 2 • 1`, `‖X₂‖ = 2 > 1`) is not Krein-nonnegative.
2. A non-disjoint-spectra block operator `S = [[1, 0], [1, 1]]` (`T₁₁ = T₂₂ = 1`) fails
   invertibility of the Sylvester operator and admits no Riccati solution and no maximal
   nonnegative invariant subspace.
3. A `J`-selfadjoint block operator `Q = [[1, 2], [-2, -1]]` with invertible Sylvester operator
   (`‖R⁻¹‖ = 1 / 2`, `‖T₁₂‖ = 2`) violating `2 * ‖R⁻¹‖ * ‖T₁₂‖ < 1` admits two distinct
   contractive Riccati solutions `X₁ ≠ X₂` (`‖X₁‖ = ‖X₂‖ = 1`) and hence two distinct maximal
   nonnegative invariant subspaces. -/
theorem kreinGraph_finTwo_sharpness_witness :
    (∃ (X₂ : ℂ →L[ℂ] ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      1 < ‖X₂‖ ∧
      ¬ InnerProductSpace.IsKreinNonnegSubspace
          (fundamentalSymmetry ℂ ℂ ℂ) (Submodule.kreinGraph X₂) ∧
      WithLp.toLp 2 (v 0, v 1) ∈ Submodule.kreinGraph X₂ ∧
      RCLike.re (InnerProductSpace.kreinInner (fundamentalSymmetry ℂ ℂ ℂ)
        (WithLp.toLp 2 (v 0, v 1)) (WithLp.toLp 2 (v 0, v 1))) < 0) ∧
    (∃ (S_euc : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (S : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))
      (e : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ)),
      (∀ x, e x = WithLp.toLp 2 (x 0, x 1)) ∧
      S_euc = e.symm.toContinuousLinearEquiv ∘L S ∘L e.toContinuousLinearEquiv ∧
      S.blockEntry11 = S.blockEntry22 ∧
      ¬ IsUnit (S.blockEntry22.sylvester S.blockEntry11) ∧
      (∀ X : ℂ →L[ℂ] ℂ, kreinRiccati S.blockEntry11 S.blockEntry12 S.blockEntry21
        S.blockEntry22 X ≠ 0) ∧
      ¬ ∃ M : Submodule ℂ (WithLp 2 (ℂ × ℂ)),
        M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule S.toLinearMap) ∧
    (∃ (Q : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))
      (hRQ : IsUnit (Q.blockEntry22.sylvester Q.blockEntry11)) (X₁ X₂ : ℂ →L[ℂ] ℂ),
      Q.IsJSelfAdjoint ∧
      1 ≤ 2 * ‖(↑hRQ.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))‖ * ‖Q.blockEntry12‖ ∧
      X₁ ≠ X₂ ∧ ‖X₁‖ ≤ 1 ∧ ‖X₂‖ ≤ 1 ∧
      kreinRiccati Q.blockEntry11 Q.blockEntry12 Q.blockEntry21 Q.blockEntry22 X₁ = 0 ∧
      kreinRiccati Q.blockEntry11 Q.blockEntry12 Q.blockEntry21 Q.blockEntry22 X₂ = 0 ∧
      Submodule.kreinGraph X₁ ≠ Submodule.kreinGraph X₂) := by
  let e : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ) := EuclideanSpace.finTwoEquivProd ℂ
  have he_spec : ∀ x : EuclideanSpace ℂ (Fin 2), e x = WithLp.toLp 2 (x 0, x 1) := fun x ↦
    WithLp.ofLp_injective 2 <| Prod.ext
      (EuclideanSpace.finTwoEquivProd_apply_fst x) (EuclideanSpace.finTwoEquivProd_apply_snd x)
  refine ⟨?_, ?_, ?_⟩
  · let X₂ : ℂ →L[ℂ] ℂ := (2 : ℂ) • 1
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 2]
    have hX₂_norm : 1 < ‖X₂‖ := by
      rw [show X₂ = (2 : ℂ) • 1 from rfl, norm_smul_id_complex]; norm_num
    have hnot : ¬ InnerProductSpace.IsKreinNonnegSubspace
        (fundamentalSymmetry ℂ ℂ ℂ) (Submodule.kreinGraph X₂) := by
      rw [Submodule.isKreinNonnegSubspace_kreinGraph_iff]; linarith
    have hv_mem : WithLp.toLp 2 (v 0, v 1) ∈ Submodule.kreinGraph X₂ := by
      rw [Submodule.toLp_mem_kreinGraph_iff]; change (2 : ℂ) = (2 : ℂ) • (1 : ℂ)
      simp
    have hv_neg : RCLike.re (InnerProductSpace.kreinInner (fundamentalSymmetry ℂ ℂ ℂ)
        (WithLp.toLp 2 (v 0, v 1)) (WithLp.toLp 2 (v 0, v 1))) < 0 := by
      rw [InnerProductSpace.re_kreinInner_fundamentalSymmetry_self_eq, WithLp.toLp_fst,
        WithLp.toLp_snd]; change ‖(1 : ℂ)‖ ^ 2 - ‖(2 : ℂ)‖ ^ 2 < 0; norm_num
    exact ⟨X₂, v, hX₂_norm, hnot, hv_mem, hv_neg⟩
  · let S : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := blockOp 1 0 1 1
    let S_euc : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      e.symm.toContinuousLinearEquiv ∘L S ∘L e.toContinuousLinearEquiv
    have hsylv_zero : S.blockEntry22.sylvester S.blockEntry11 = 0 :=
      ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun z ↦ by simp [S, sylvester_apply]
    have hno_ric : ∀ X : ℂ →L[ℂ] ℂ,
        kreinRiccati S.blockEntry11 S.blockEntry12 S.blockEntry21 S.blockEntry22 X ≠ 0 :=
      fun X hX ↦ by have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) hX; simp [S] at h1
    have hno_sub : ¬ ∃ M : Submodule ℂ (WithLp 2 (ℂ × ℂ)),
        M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule S.toLinearMap := by
      rintro ⟨M, hM⟩
      obtain ⟨X, -, hXric, -⟩ := (isKreinMaxNonneg_and_mem_invtSubmodule_iff S M).1 hM
      exact hno_ric X hXric
    exact ⟨S_euc, S, e, he_spec, rfl, by simp [S], hsylv_zero ▸ not_isUnit_zero_clm ℂ, hno_ric,
      hno_sub⟩
  · let Q : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
      blockOp (1 : ℂ →L[ℂ] ℂ) ((2 : ℂ) • 1) ((-2 : ℂ) • 1) ((-1 : ℂ) • 1)
    have hQJ : Q.IsJSelfAdjoint := by
      rw [isJSelfAdjoint_blockOp_iff]
      refine ⟨IsSelfAdjoint.one _, ?_, ?_⟩
      · rw [isSelfAdjoint_iff', map_smulₛₗ, adjoint_one, map_neg, map_one]
      · rw [map_smulₛₗ, adjoint_one, map_ofNat, neg_smul, neg_neg]
    have hRQ_eq : Q.blockEntry22.sylvester Q.blockEntry11 =
        (-2 : ℂ) • (1 : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) :=
      ContinuousLinearMap.ext fun Z ↦ ContinuousLinearMap.ext fun z ↦ by
        simp only [Q, blockEntry22_blockOp, blockEntry11_blockOp, sylvester_apply, sub_apply,
          comp_apply, smul_apply, one_apply_eq_self]
        ring
    have hRQ : IsUnit (Q.blockEntry22.sylvester Q.blockEntry11) :=
      hRQ_eq ▸ isUnit_smul_id_complex (by norm_num)
    have hRQ_inv : (↑hRQ.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ)) = (-1 / 2 : ℂ) • 1 := by
      simpa [show ((-2 : ℂ)⁻¹ : ℂ) = -1 / 2 by norm_num] using
        clm_inv_smul_one (by norm_num) hRQ_eq hRQ
    have hRQ_norm : ‖(↑hRQ.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))‖ = 1 / 2 := by
      rw [hRQ_inv, norm_smul_id_clm_complex]; norm_num [Complex.norm_div]
    have hQ12_norm : ‖Q.blockEntry12‖ = 2 := by
      dsimp only [Q]; rw [blockEntry12_blockOp, norm_smul_id_complex]; norm_num
    have hbound : 1 ≤ 2 * ‖(↑hRQ.unit⁻¹ : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))‖ * ‖Q.blockEntry12‖ := by
      rw [hRQ_norm, hQ12_norm]; norm_num
    let ω₁ : ℂ := ⟨-1 / 2, (1 : ℝ) * √3 / 2⟩
    let ω₂ : ℂ := ⟨-1 / 2, (-1 : ℝ) * √3 / 2⟩
    obtain ⟨hω₁_norm, hω₁_eq⟩ := unit_root_norm_and_sq 1 (by norm_num)
    obtain ⟨hω₂_norm, hω₂_eq⟩ := unit_root_norm_and_sq (-1) (by norm_num)
    let X₁ : ℂ →L[ℂ] ℂ := ω₁ • 1
    let X₂ : ℂ →L[ℂ] ℂ := ω₂ • 1
    have hX_ne : X₁ ≠ X₂ := fun h ↦ by
      have him := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ (L 1).im) h
      simp only [X₁, X₂, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, ω₁, ω₂] at him
      have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
      linarith
    have hric_of (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
        kreinRiccati Q.blockEntry11 Q.blockEntry12 Q.blockEntry21 Q.blockEntry22 (ω • 1) = 0 :=
      ContinuousLinearMap.ext fun z ↦ by
        simp only [Q, blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
          blockEntry22_blockOp, kreinRiccati_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
          zero_apply]
        linear_combination (2 * z) * hω
    exact ⟨Q, hRQ, X₁, X₂, hQJ, hbound, hX_ne,
      by rw [show X₁ = ω₁ • 1 from rfl, norm_smul_id_complex, hω₁_norm],
      by rw [show X₂ = ω₂ • 1 from rfl, norm_smul_id_complex, hω₂_norm],
      hric_of ω₁ hω₁_eq, hric_of ω₂ hω₂_eq, fun h ↦ hX_ne (Submodule.kreinGraph_injective h)⟩

/-- Real `J`-selfadjoint skew-rotation witness on `EuclideanSpace ℝ (Fin 2)` splitting
`WithLp 2 (ℝ × ℝ)`: `T = [[0, 1], [-1, 0]]` is `J`-selfadjoint with `T₁₁ = T₂₂ = 0`, fails
invertibility of the Sylvester operator, and admits no Riccati solution and no maximal
nonnegative invariant subspace over `ℝ`. -/
theorem kreinGraph_real_skew_sharpness_witness :
    ∃ (T_euc : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (T : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ))
      (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)),
      (∀ x, e x = WithLp.toLp 2 (x 0, x 1)) ∧
      T_euc = e.symm.toContinuousLinearEquiv ∘L T ∘L e.toContinuousLinearEquiv ∧
      T.IsJSelfAdjoint ∧ ¬ IsUnit (T.blockEntry22.sylvester T.blockEntry11) ∧
      (∀ X : ℝ →L[ℝ] ℝ, kreinRiccati T.blockEntry11 T.blockEntry12 T.blockEntry21
        T.blockEntry22 X ≠ 0) ∧
      ¬ ∃ M : Submodule ℝ (WithLp 2 (ℝ × ℝ)),
        M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule T.toLinearMap := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) := EuclideanSpace.finTwoEquivProd ℝ
  have he_spec : ∀ x : EuclideanSpace ℝ (Fin 2), e x = WithLp.toLp 2 (x 0, x 1) := fun x ↦
    WithLp.ofLp_injective 2 <| Prod.ext
      (EuclideanSpace.finTwoEquivProd_apply_fst x) (EuclideanSpace.finTwoEquivProd_apply_snd x)
  let T : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := blockOp 0 (1 : ℝ →L[ℝ] ℝ) (-1) 0
  let T_euc : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toContinuousLinearEquiv ∘L T ∘L e.toContinuousLinearEquiv
  have hTJ : T.IsJSelfAdjoint := by
    rw [isJSelfAdjoint_blockOp_iff]
    exact ⟨IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, by rw [adjoint_one, neg_neg]⟩
  have hsylv_zero : T.blockEntry22.sylvester T.blockEntry11 = 0 :=
    ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun z ↦ by simp [T, sylvester_apply]
  have hno_ric : ∀ X : ℝ →L[ℝ] ℝ,
      kreinRiccati T.blockEntry11 T.blockEntry12 T.blockEntry21 T.blockEntry22 X ≠ 0 := by
    intro X hX
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hX
    simp only [T, blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
      blockEntry22_blockOp, kreinRiccati_apply, one_apply_eq_self, zero_apply, map_zero, add_zero,
      sub_zero, neg_apply, sub_neg_eq_add] at h1
    have hX1 : X (X 1) = (X 1) * (X 1) := by
      have hmul : X ((X 1) • (1 : ℝ)) = X 1 • X 1 := X.map_smul (X 1) 1
      simpa [smul_eq_mul] using hmul
    nlinarith [sq_nonneg (X 1)]
  have hno_sub : ¬ ∃ M : Submodule ℝ (WithLp 2 (ℝ × ℝ)),
      M.IsKreinMaxNonneg ∧ M ∈ Module.End.invtSubmodule T.toLinearMap := by
    rintro ⟨M, hM⟩
    obtain ⟨X, -, hXric, -⟩ := (isKreinMaxNonneg_and_mem_invtSubmodule_iff T M).1 hM
    exact hno_ric X hXric
  exact ⟨T_euc, T, e, he_spec, rfl, hTJ, hsylv_zero ▸ not_isUnit_zero_clm ℝ, hno_ric, hno_sub⟩

end Witnesses

end ContinuousLinearMap
