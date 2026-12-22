module

public import PaperLib.NumericalAnalysis.FiniteElement.OptimalTest.Norm

/-!
# Optimal Test Hilbert Space and Exact Unit Inf–Sup Duality

This module constructs the optimal test inner-product space `OptimalTestSpace B`, proves topological
equivalence and completeness under transpose inf–sup stability or invertibility, and establishes
the exact `α = 1` Nečas–Babuška duality isometry `optimalTestDualEquiv`:

1. **Optimal test Hilbert space `OptimalTestSpace B`**: one-field wrapper carrier carrying the
   optimal inner product `⟪B.optimalTestRiesz x.val, B.optimalTestRiesz y.val⟫_ℝ`, isometric
   embedding `OptimalTestSpace.toUₗᵢ`, bounded map `OptimalTestSpace.fromV`, topological equivalence
   `OptimalTestSpace.equivVOfFlip` under `B.flip.SatisfiesInfSupWith α`, completeness
   (`completeSpace_optimalTestSpace_of_flip`, `completeSpace_optimalTestSpace_of_isInvertible`), and
   `isInvertible_flip_of_isInvertible`.
2. **Optimal duality pairing and exact unit Nečas–Babuška constant**: `optimalTestBilin`,
   norm preservation `‖B.optimalTestBilin u‖ = ‖u‖` whenever `B.ker = ⊥`, exact `α = 1` inf–sup
   stability (`optimalTestBilin_satisfiesInfSupWith_one`), adjoint nondegeneracy, linear isometry
   onto the dual (`optimalTestLinearIsometry`, `optimalTestDualEquiv`,
   `optimalTestDualEquivOfFlip`), and norm-preserving unique solvability
   (`existsUnique_of_optimalTestNorm`, `existsUnique_of_optimalTestNorm_of_flip`).

## Main declarations

* `ContinuousLinearMap.OptimalTestSpace`, `ContinuousLinearMap.OptimalTestSpace.of_val`,
  `ContinuousLinearMap.optimalTestCore`, `ContinuousLinearMap.OptimalTestSpace.inner_eq`,
  `ContinuousLinearMap.OptimalTestSpace.norm_eq`, `ContinuousLinearMap.OptimalTestSpace.toUₗᵢ`,
  `ContinuousLinearMap.OptimalTestSpace.fromV`,
  `ContinuousLinearMap.OptimalTestSpace.toVOfFlip`,
  `ContinuousLinearMap.OptimalTestSpace.equivVOfFlip`,
  `ContinuousLinearMap.completeSpace_optimalTestSpace_of_flip`,
  `ContinuousLinearMap.isAdjointNondegenerate_of_flip`,
  `ContinuousLinearMap.isInvertible_flip_of_isInvertible`,
  `ContinuousLinearMap.completeSpace_optimalTestSpace_of_isInvertible`.
* `ContinuousLinearMap.optimalTestBilin`, `ContinuousLinearMap.norm_optimalTestBilin_le`,
  `ContinuousLinearMap.norm_optimalTestBilin_eq`,
  `ContinuousLinearMap.optimalTestBilin_satisfiesInfSupWith_one`,
  `ContinuousLinearMap.optimalTestBilin_isAdjointNondegenerate`,
  `ContinuousLinearMap.optimalTestLinearIsometry`, `ContinuousLinearMap.optimalTestDualEquiv`,
  `ContinuousLinearMap.optimalTestDualEquivOfFlip`,
  `ContinuousLinearMap.existsUnique_of_optimalTestNorm`,
  `ContinuousLinearMap.existsUnique_of_optimalTestNorm_of_flip`.

## References

* Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster, *A Petrov-Galerkin
  method for nonlocal convection-dominated diffusion problems*, arXiv:2107.07080 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

section OptimalTestSpaceSection

section Algebraic

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Wrapper carrier equipping the test space `V` with the optimal test norm induced by a
continuous bilinear form `B : U →L[ℝ] V →L[ℝ] ℝ`. -/
@[ext]
structure OptimalTestSpace (B : U →L[ℝ] V →L[ℝ] ℝ) where
  /-- Construct an element of `OptimalTestSpace B` from a test vector in `V`. -/
  of ::
  /-- Underlying test vector in `V`. -/
  val : V

namespace OptimalTestSpace

variable {B : U →L[ℝ] V →L[ℝ] ℝ}

/-- Additive commutative group structure on `OptimalTestSpace B`. -/
instance instAddCommGroupOptimalTestSpace : AddCommGroup (OptimalTestSpace B) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  add_assoc x y z := OptimalTestSpace.ext (add_assoc x.val y.val z.val)
  zero_add x := OptimalTestSpace.ext (zero_add x.val)
  add_zero x := OptimalTestSpace.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := OptimalTestSpace.ext (zero_nsmul x.val)
  nsmul_succ n x := OptimalTestSpace.ext (succ_nsmul x.val n)
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := OptimalTestSpace.ext (zero_zsmul x.val)
  zsmul_succ' n x := OptimalTestSpace.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := OptimalTestSpace.ext (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := OptimalTestSpace.ext (neg_add_cancel x.val)
  add_comm x y := OptimalTestSpace.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := OptimalTestSpace.ext (sub_eq_add_neg x.val y.val)

/-- Real module structure on `OptimalTestSpace B`. -/
instance instModuleRealOptimalTestSpace : Module ℝ (OptimalTestSpace B) where
  smul c x := ⟨c • x.val⟩
  one_smul x := OptimalTestSpace.ext (one_smul ℝ x.val)
  mul_smul a b x := OptimalTestSpace.ext (mul_smul a b x.val)
  smul_zero a := OptimalTestSpace.ext (smul_zero a)
  smul_add a x y := OptimalTestSpace.ext (smul_add a x.val y.val)
  add_smul a b x := OptimalTestSpace.ext (add_smul a b x.val)
  zero_smul x := OptimalTestSpace.ext (zero_smul ℝ x.val)

/-- Projection of `OptimalTestSpace.of v` back to `V`. -/
lemma of_val (v : V) : (of (B := B) v).val = v := rfl

/-- Underlying `V`-component of `0 : OptimalTestSpace B`. -/
@[simp, grind =]
lemma zero_val : (0 : OptimalTestSpace B).val = 0 := by rfl

/-- Underlying `V`-component of `x + y`. -/
@[simp, grind =]
lemma add_val (x y : OptimalTestSpace B) : (x + y).val = x.val + y.val := by rfl

/-- Underlying `V`-component of `x - y`. -/
@[simp, grind =]
lemma sub_val (x y : OptimalTestSpace B) : (x - y).val = x.val - y.val := by rfl

/-- Underlying `V`-component of `-x`. -/
@[simp, grind =]
lemma neg_val (x : OptimalTestSpace B) : (-x).val = -x.val := by rfl

/-- Underlying `V`-component of `c • x`. -/
@[simp, grind =]
lemma smul_val (c : ℝ) (x : OptimalTestSpace B) : (c • x).val = c • x.val := by rfl

end OptimalTestSpace

end Algebraic

section HilbertStructure

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- `InnerProductSpace.Core` on `OptimalTestSpace B` induced by the optimal test Riesz map
whenever `B.IsAdjointNondegenerate`. -/
@[expose, instance_reducible]
def optimalTestCore (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] :
    InnerProductSpace.Core ℝ (OptimalTestSpace B) where
  inner x y := ⟪B.optimalTestRiesz x.val, B.optimalTestRiesz y.val⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial]; exact real_inner_comm _ _
  re_inner_nonneg _ := by rw [RCLike.re_to_real]; exact real_inner_self_nonneg
  add_left _ _ _ := by simp only [OptimalTestSpace.add_val, map_add, inner_add_left]
  smul_left _ _ _ := by
    simp only [OptimalTestSpace.smul_val, map_smul, inner_smul_left, conj_trivial]
  definite x hx := by
    rw [inner_self_eq_zero] at hx
    have hv : B.optimalTestNorm x.val = 0 := by
      rw [← norm_optimalTestRiesz_eq, hx, norm_zero]
    exact OptimalTestSpace.ext ((optimalTestNorm_eq_zero_iff Fact.out x.val).mp hv)

/-- Normed additive commutative group structure on `OptimalTestSpace B`. -/
instance instNormedAddCommGroupOptimalTestSpace (B : U →L[ℝ] V →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] : NormedAddCommGroup (OptimalTestSpace B) :=
  fast_instance% (optimalTestCore B).toNormedAddCommGroup

/-- Real inner product space structure on `OptimalTestSpace B`. -/
instance instInnerProductSpaceOptimalTestSpace (B : U →L[ℝ] V →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] : InnerProductSpace ℝ (OptimalTestSpace B) :=
  fast_instance% InnerProductSpace.ofCore (optimalTestCore B).toCore

namespace OptimalTestSpace

/-- Inner-product identity on `OptimalTestSpace B` in terms of `B.optimalTestRiesz`. -/
@[grind =]
theorem inner_def (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (x y : OptimalTestSpace B) :
    ⟪x, y⟫_ℝ = ⟪B.optimalTestRiesz x.val, B.optimalTestRiesz y.val⟫_ℝ := by rfl

/-- Expanded inner-product identity on `OptimalTestSpace B`. -/
@[simp, grind =]
theorem inner_eq (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (x y : OptimalTestSpace B) :
    ⟪x, y⟫_ℝ = B (B.optimalTestRiesz y.val) x.val := by
  rw [inner_def, inner_optimalTestRiesz]

/-- Exact norm identity `‖x‖ = B.optimalTestNorm x.val` on `OptimalTestSpace B`. -/
theorem norm_eq (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (x : OptimalTestSpace B) : ‖x‖ = B.optimalTestNorm x.val := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_def, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), norm_optimalTestRiesz_eq]

/-- Continuity upper bound `‖x‖ ≤ ‖B‖ * ‖x.val‖` on `OptimalTestSpace B`. -/
theorem norm_le (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (x : OptimalTestSpace B) : ‖x‖ ≤ ‖B‖ * ‖x.val‖ := by
  rw [norm_eq]
  exact optimalTestNorm_le B x.val

/-- Isometric embedding `OptimalTestSpace B →ₗᵢ[ℝ] U` sending `x` to `B.optimalTestRiesz x.val`.
-/
def toUₗᵢ (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] :
    OptimalTestSpace B →ₗᵢ[ℝ] U where
  toFun x := B.optimalTestRiesz x.val
  map_add' _ _ := by simp only [add_val, map_add]
  map_smul' _ _ := by simp only [smul_val, map_smul, RingHom.id_apply]
  norm_map' x := by
    change ‖B.optimalTestRiesz x.val‖ = ‖x‖
    rw [norm_optimalTestRiesz_eq, norm_eq]

/-- Evaluation of `OptimalTestSpace.toUₗᵢ`. -/
@[simp, grind =]
lemma toUₗᵢ_apply (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (x : OptimalTestSpace B) : toUₗᵢ B x = B.optimalTestRiesz x.val := by rfl

/-- Bounded linear inclusion `V →L[ℝ] OptimalTestSpace B` with operator norm at most `‖B‖`. -/
def fromV (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] :
    V →L[ℝ] OptimalTestSpace B :=
  LinearMap.mkContinuous
    { toFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖B‖
    fun v ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq] using optimalTestNorm_le B v

/-- Evaluation of `OptimalTestSpace.fromV`. -/
@[simp, grind =]
lemma fromV_apply (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] (v : V) :
    fromV B v = of v := by rfl

/-- Operator-norm bound `‖OptimalTestSpace.fromV B‖ ≤ ‖B‖`. -/
theorem norm_fromV_le (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] :
    ‖fromV B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

/-- Bounded linear identity `OptimalTestSpace B →L[ℝ] V` under `B.flip.SatisfiesInfSupWith α`,
with operator norm at most `α⁻¹`. -/
def toVOfFlip (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) : OptimalTestSpace B →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    α⁻¹
    fun x ↦ by
      rw [norm_eq, optimalTestNorm_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact (le_inv_mul_iff₀ hflip.pos).mpr (hflip.mul_norm_le x.val)

/-- Evaluation of `OptimalTestSpace.toVOfFlip`. -/
@[simp, grind =]
lemma toVOfFlip_apply (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) (x : OptimalTestSpace B) :
    toVOfFlip B hflip x = x.val := by rfl

/-- Operator-norm bound `‖OptimalTestSpace.toVOfFlip B hflip‖ ≤ α⁻¹`. -/
theorem norm_toVOfFlip_le (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) : ‖toVOfFlip B hflip‖ ≤ α⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hflip.pos.le) _

/-- Topological linear isomorphism `OptimalTestSpace B ≃L[ℝ] V` induced by
`B.flip.SatisfiesInfSupWith α`. -/
def equivVOfFlip (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) : OptimalTestSpace B ≃L[ℝ] V where
  toLinearEquiv :=
    { toFun := val
      invFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  continuous_toFun := (toVOfFlip B hflip).continuous
  continuous_invFun := (fromV B).continuous

/-- Forward evaluation of `OptimalTestSpace.equivVOfFlip`. -/
@[simp, grind =]
lemma equivVOfFlip_apply (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) (x : OptimalTestSpace B) :
    equivVOfFlip B hflip x = x.val := by rfl

/-- Inverse evaluation of `OptimalTestSpace.equivVOfFlip`. -/
@[simp, grind =]
lemma equivVOfFlip_symm_apply (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) (v : V) :
    (equivVOfFlip B hflip).symm v = of v := by rfl

end OptimalTestSpace

/-- Whenever `V` is complete and `B.flip.SatisfiesInfSupWith α`, `OptimalTestSpace B` is a
complete Hilbert space. -/
theorem completeSpace_optimalTestSpace_of_flip (B : U →L[ℝ] V →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] [CompleteSpace V] {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) : CompleteSpace (OptimalTestSpace B) := by
  let e : OptimalTestSpace B ≃L[ℝ] V := OptimalTestSpace.equivVOfFlip B hflip
  let u : OptimalTestSpace B ≃ᵤ V :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact u.completeSpace_iff.mpr inferInstance

end HilbertStructure

section NormedTest

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Inf–sup stability of `B.flip` yields `B.IsAdjointNondegenerate`. -/
lemma isAdjointNondegenerate_of_flip {B : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) : B.IsAdjointNondegenerate := by
  rw [isAdjointNondegenerate_iff]
  intro v hv
  have hker : v ∈ B.flip.ker := by ext u; exact hv u
  exact (Submodule.eq_bot_iff _).mp hflip.ker_eq_bot v hker

end NormedTest

section InvertibleFlip

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- If `B : U →L[ℝ] StrongDual ℝ V` is invertible, then its transposed operator
`B.flip : V →L[ℝ] StrongDual ℝ U` is also invertible. -/
theorem isInvertible_flip_of_isInvertible {B : U →L[ℝ] V →L[ℝ] ℝ} (hinv : B.IsInvertible) :
    B.flip.IsInvertible := by
  obtain ⟨e, he⟩ := hinv
  rw [isInvertible_iff_infSup_and_isAdjointNondegenerate]
  refine ⟨?_, ?_⟩
  · by_cases hzero : ‖e.symm.toContinuousLinearMap‖ = 0
    · refine ⟨1, ?_⟩
      rw [satisfiesInfSupWith_iff]
      refine ⟨zero_lt_one, fun v ↦ ?_⟩
      have hsymm0 : e.symm.toContinuousLinearMap = 0 := norm_eq_zero.mp hzero
      have hV0 : v = 0 := by
        have hdual : (InnerProductSpace.toDual ℝ V) v = 0 := by
          have h1 : e.symm ((InnerProductSpace.toDual ℝ V) v) = 0 := by
            simpa using DFunLike.congr_fun hsymm0 ((InnerProductSpace.toDual ℝ V) v)
          have h2 := congrArg e h1
          simpa using h2
        exact (InnerProductSpace.toDual ℝ V).injective (by simpa using hdual)
      simp [hV0]
    · have hpos : 0 < ‖e.symm.toContinuousLinearMap‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      refine ⟨‖e.symm.toContinuousLinearMap‖⁻¹, ?_⟩
      rw [satisfiesInfSupWith_iff]
      refine ⟨inv_pos.mpr hpos, fun v ↦ ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let ℓ : StrongDual ℝ V := (InnerProductSpace.toDual ℝ V) v
        let u : U := e.symm ℓ
        have hBu : B u = ℓ := by
          rw [← he]
          exact e.apply_symm_apply ℓ
        have hsq : ‖v‖ ^ 2 ≤ ‖e.symm.toContinuousLinearMap‖ * ‖B.flip v‖ * ‖v‖ := by
          calc ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
            _ = ℓ v := rfl
            _ = B.flip v u := by rw [← hBu]; rfl
            _ ≤ |B.flip v u| := le_abs_self _
            _ = ‖B.flip v u‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖B.flip v‖ * ‖u‖ := (B.flip v).le_opNorm u
            _ ≤ ‖B.flip v‖ * (‖e.symm.toContinuousLinearMap‖ * ‖ℓ‖) :=
                mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm ℓ)
                  (norm_nonneg _)
            _ = ‖e.symm.toContinuousLinearMap‖ * ‖B.flip v‖ * ‖v‖ := by
                rw [(InnerProductSpace.toDual ℝ V).norm_map v]; ring
        have hlin : ‖v‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖B.flip v‖ :=
          le_of_mul_le_mul_right (by simpa [sq] using hsq) hv_pos
        exact (inv_mul_le_iff₀ hpos).mpr hlin
  · rw [isAdjointNondegenerate_iff]
    intro u hu
    have hBu : B u = 0 := by ext v; exact hu v
    have heu : e u = 0 := by
      change (e : U →L[ℝ] StrongDual ℝ V) u = 0
      rwa [he]
    calc u = e.symm (e u) := (e.symm_apply_apply u).symm
      _ = e.symm 0 := by rw [heu]
      _ = 0 := map_zero _

/-- Completeness of `OptimalTestSpace B` whenever `B : U →L[ℝ] StrongDual ℝ V` is invertible. -/
theorem completeSpace_optimalTestSpace_of_isInvertible (B : U →L[ℝ] V →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] (hinv : B.IsInvertible) :
    CompleteSpace (OptimalTestSpace B) := by
  obtain ⟨⟨α, hflip⟩, -⟩ :=
    isInvertible_iff_infSup_and_isAdjointNondegenerate.mp (isInvertible_flip_of_isInvertible hinv)
  exact completeSpace_optimalTestSpace_of_flip B hflip

end InvertibleFlip

end OptimalTestSpaceSection

section OptimalTestDuality

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous bilinear pairing `B : U →L[ℝ] OptimalTestSpace B →L[ℝ] ℝ` obtained by
equipping the test space with the optimal test norm, having operator norm at most `1`. -/
def optimalTestBilin (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] :
    U →L[ℝ] OptimalTestSpace B →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ B u v.val
          map_add' := fun _ _ ↦ by simp only [OptimalTestSpace.add_val, map_add]
          map_smul' := fun _ _ ↦ by
            simp only [OptimalTestSpace.smul_val, map_smul, RingHom.id_apply] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun c u ↦ by ext v; simp }
    1
    fun u v ↦ by
      change ‖B u v.val‖ ≤ 1 * ‖u‖ * ‖v‖
      rw [one_mul, mul_comm, OptimalTestSpace.norm_eq, optimalTestNorm_apply]
      simpa only [Real.norm_eq_abs, flip_apply] using (B.flip v.val).le_opNorm u

/-- Definitional characterization of `ContinuousLinearMap.optimalTestBilin`. -/
lemma optimalTestBilin_def (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate] :
    ∀ (u : U) (v : OptimalTestSpace B), B.optimalTestBilin u v = B u v.val := by
  intro _ _; rfl

/-- Evaluation formula for `ContinuousLinearMap.optimalTestBilin`. -/
@[simp, grind =]
lemma optimalTestBilin_apply (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (u : U) (v : OptimalTestSpace B) : B.optimalTestBilin u v = B u v.val := by rfl

/-- Upper bound `‖B.optimalTestBilin u‖ ≤ ‖u‖` in the dual norm of `OptimalTestSpace B`. -/
theorem norm_optimalTestBilin_le (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (u : U) : ‖B.optimalTestBilin u‖ ≤ ‖u‖ := by
  refine (B.optimalTestBilin u).opNorm_le_bound (norm_nonneg u) fun v ↦ ?_
  rw [optimalTestBilin_apply, Real.norm_eq_abs, OptimalTestSpace.norm_eq, optimalTestNorm_apply,
    mul_comm]
  simpa only [Real.norm_eq_abs, flip_apply] using (B.flip v.val).le_opNorm u

/-- Exact dual-norm isometry `‖B.optimalTestBilin u‖ = ‖u‖` whenever `B.ker = ⊥`. -/
theorem norm_optimalTestBilin_eq (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (hker : B.ker = ⊥) (u : U) : ‖B.optimalTestBilin u‖ = ‖u‖ := by
  refine le_antisymm (B.norm_optimalTestBilin_le u) ?_
  let S : Submodule ℝ U := LinearMap.range (B.optimalTestRiesz : V →ₗ[ℝ] U)
  have hS_orth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_ker : w ∈ B.ker := by
      rw [LinearMap.mem_ker]
      ext v
      have hinner : ⟪B.optimalTestRiesz v, w⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal S w).mp hw (B.optimalTestRiesz v) ⟨v, rfl⟩
      rwa [inner_optimalTestRiesz] at hinner
    rwa [hker] at hw_ker
  have hS_clos : S.topologicalClosure = ⊤ := by
    have hclosed : IsClosed (S.topologicalClosure : Set U) := S.isClosed_topologicalClosure
    have : CompleteSpace S.topologicalClosure := hclosed.completeSpace_coe
    have horth : S.topologicalClosureᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hwS : w ∈ Sᗮ := Submodule.orthogonal_le S.le_topologicalClosure hw
      rwa [hS_orth] at hwS
    rw [← S.topologicalClosure.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]
  have hu_mem : u ∈ closure (S : Set U) := by
    change u ∈ (S.topologicalClosure : Set U)
    rw [hS_clos]
    trivial
  let K : Set U := {w : U | ⟪w, u⟫_ℝ ≤ ‖B.optimalTestBilin u‖ * ‖w‖}
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_id.inner continuous_const) (continuous_const.mul continuous_norm)
  have hS_sub : (S : Set U) ⊆ K := by
    rintro _ ⟨v, rfl⟩
    change ⟪B.optimalTestRiesz v, u⟫_ℝ ≤ ‖B.optimalTestBilin u‖ * ‖B.optimalTestRiesz v‖
    rw [inner_optimalTestRiesz, norm_optimalTestRiesz_eq, ← OptimalTestSpace.norm_eq B
      (OptimalTestSpace.of v)]
    calc B u v = B.optimalTestBilin u (OptimalTestSpace.of v) :=
          (optimalTestBilin_apply B u (OptimalTestSpace.of v)).symm
      _ ≤ |B.optimalTestBilin u (OptimalTestSpace.of v)| := le_abs_self _
      _ = ‖B.optimalTestBilin u (OptimalTestSpace.of v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B.optimalTestBilin u‖ * ‖(OptimalTestSpace.of v : OptimalTestSpace B)‖ :=
          (B.optimalTestBilin u).le_opNorm _
  have hu_in_K : u ∈ K := closure_minimal hS_sub hK_closed hu_mem
  change ⟪u, u⟫_ℝ ≤ ‖B.optimalTestBilin u‖ * ‖u‖ at hu_in_K
  have hsq : ‖u‖ ^ 2 ≤ ‖B.optimalTestBilin u‖ * ‖u‖ := by
    simpa only [real_inner_self_eq_norm_sq] using hu_in_K
  by_cases hu0 : u = 0
  · simp [hu0]
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) (norm_pos_iff.mpr hu0)

/-- Exact unit inf–sup stability `B.optimalTestBilin.SatisfiesInfSupWith 1` whenever `B.ker = ⊥`. -/
theorem optimalTestBilin_satisfiesInfSupWith_one (B : U →L[ℝ] V →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] (hker : B.ker = ⊥) :
    B.optimalTestBilin.SatisfiesInfSupWith 1 := by
  rw [satisfiesInfSupWith_iff]
  exact ⟨zero_lt_one, fun u ↦ by rw [one_mul, B.norm_optimalTestBilin_eq hker u]⟩

/-- Adjoint nondegeneracy of `B.optimalTestBilin` under `[Fact B.IsAdjointNondegenerate]`. -/
theorem optimalTestBilin_isAdjointNondegenerate (B : U →L[ℝ] V →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] : B.optimalTestBilin.IsAdjointNondegenerate := by
  rw [isAdjointNondegenerate_iff]
  intro v hv
  exact OptimalTestSpace.ext ((isAdjointNondegenerate_iff.mp Fact.out) v.val fun u ↦ by
    simpa only [optimalTestBilin_apply] using hv u)

/-- Isometric embedding `U →ₗᵢ[ℝ] StrongDual ℝ (OptimalTestSpace B)` induced by
`B.optimalTestBilin` when `B.ker = ⊥`. -/
def optimalTestLinearIsometry (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (hker : B.ker = ⊥) : U →ₗᵢ[ℝ] StrongDual ℝ (OptimalTestSpace B) where
  toLinearMap := B.optimalTestBilin.toLinearMap
  norm_map' := B.norm_optimalTestBilin_eq hker

/-- Evaluation of `ContinuousLinearMap.optimalTestLinearIsometry`. -/
@[simp, grind =]
lemma optimalTestLinearIsometry_apply (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    (hker : B.ker = ⊥) (u : U) :
    B.optimalTestLinearIsometry hker u = B.optimalTestBilin u := by rfl

section OptimalDualEquiv

/-- Isometric linear equivalence `U ≃ₗᵢ[ℝ] StrongDual ℝ (OptimalTestSpace B)` whenever
`OptimalTestSpace B` is complete and `B.ker = ⊥`. -/
def optimalTestDualEquiv (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    [CompleteSpace (OptimalTestSpace B)] (hker : B.ker = ⊥) :
    U ≃ₗᵢ[ℝ] StrongDual ℝ (OptimalTestSpace B) where
  toLinearEquiv :=
    (B.optimalTestBilin.necasBabuskaEquiv
      (B.optimalTestBilin_satisfiesInfSupWith_one hker)
      (optimalTestBilin_isAdjointNondegenerate B)).toLinearEquiv
  norm_map' u := by
    change ‖B.optimalTestBilin.necasBabuskaEquiv
      (B.optimalTestBilin_satisfiesInfSupWith_one hker)
      (optimalTestBilin_isAdjointNondegenerate B) u‖ = ‖u‖
    rw [necasBabuskaEquiv_apply, B.norm_optimalTestBilin_eq hker u]

/-- Forward evaluation of `ContinuousLinearMap.optimalTestDualEquiv`. -/
@[simp, grind =]
lemma optimalTestDualEquiv_apply (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    [CompleteSpace (OptimalTestSpace B)] (hker : B.ker = ⊥) (u : U) :
    B.optimalTestDualEquiv hker u = B.optimalTestBilin u := by
  change B.optimalTestBilin.necasBabuskaEquiv
    (B.optimalTestBilin_satisfiesInfSupWith_one hker)
    (optimalTestBilin_isAdjointNondegenerate B) u = B.optimalTestBilin u
  rw [necasBabuskaEquiv_apply]

/-- Variational equation solved by `(B.optimalTestDualEquiv hker).symm ℓ`. -/
@[simp, grind =]
theorem apply_optimalTestDualEquiv_symm (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    [CompleteSpace (OptimalTestSpace B)] (hker : B.ker = ⊥)
    (ℓ : StrongDual ℝ (OptimalTestSpace B)) (v : OptimalTestSpace B) :
    B ((B.optimalTestDualEquiv hker).symm ℓ) v.val = ℓ v := by
  have happly : B.optimalTestDualEquiv hker ((B.optimalTestDualEquiv hker).symm ℓ) = ℓ :=
    (B.optimalTestDualEquiv hker).apply_symm_apply ℓ
  have hv := congrArg (fun φ : StrongDual ℝ (OptimalTestSpace B) ↦ φ v) happly
  simpa only [optimalTestDualEquiv_apply, optimalTestBilin_apply] using hv

/-- Isometric norm equality for the inverse solution under the optimal test norm. -/
theorem norm_optimalTestDualEquiv_symm_apply (B : U →L[ℝ] V →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] [CompleteSpace (OptimalTestSpace B)] (hker : B.ker = ⊥)
    (ℓ : StrongDual ℝ (OptimalTestSpace B)) :
    ‖(B.optimalTestDualEquiv hker).symm ℓ‖ = ‖ℓ‖ :=
  (B.optimalTestDualEquiv hker).symm.norm_map ℓ

/-- Unique norm-preserving solvability under the optimal test norm. -/
theorem existsUnique_of_optimalTestNorm (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    [CompleteSpace (OptimalTestSpace B)] (hker : B.ker = ⊥)
    (ℓ : StrongDual ℝ (OptimalTestSpace B)) :
    ∃! u : U, (∀ v : OptimalTestSpace B, B u v.val = ℓ v) ∧ ‖u‖ = ‖ℓ‖ := by
  refine ⟨(B.optimalTestDualEquiv hker).symm ℓ,
    ⟨apply_optimalTestDualEquiv_symm B hker ℓ, norm_optimalTestDualEquiv_symm_apply B hker ℓ⟩,
    fun u ⟨hu, _⟩ ↦ ?_⟩
  apply (B.optimalTestDualEquiv hker).injective
  rw [(B.optimalTestDualEquiv hker).apply_symm_apply, optimalTestDualEquiv_apply]
  ext v
  exact hu v

/-- Isometric linear equivalence `U ≃ₗᵢ[ℝ] StrongDual ℝ (OptimalTestSpace B)` packaged directly
from completeness of `V`, `B.flip.SatisfiesInfSupWith α`, and `B.ker = ⊥`. -/
def optimalTestDualEquivOfFlip (B : U →L[ℝ] V →L[ℝ] ℝ) [Fact B.IsAdjointNondegenerate]
    [CompleteSpace V] {α : ℝ} (hflip : B.flip.SatisfiesInfSupWith α) (hker : B.ker = ⊥) :
    U ≃ₗᵢ[ℝ] StrongDual ℝ (OptimalTestSpace B) :=
  let _hc : CompleteSpace (OptimalTestSpace B) := completeSpace_optimalTestSpace_of_flip B hflip
  B.optimalTestDualEquiv hker

/-- Norm-preserving unique solvability packaged directly from completeness of `V`,
`B.flip.SatisfiesInfSupWith α`, and `B.ker = ⊥`. -/
theorem existsUnique_of_optimalTestNorm_of_flip (B : U →L[ℝ] V →L[ℝ] ℝ)
    [Fact B.IsAdjointNondegenerate] [CompleteSpace V] {α : ℝ}
    (hflip : B.flip.SatisfiesInfSupWith α) (hker : B.ker = ⊥)
    (ℓ : StrongDual ℝ (OptimalTestSpace B)) :
    ∃! u : U, (∀ v : OptimalTestSpace B, B u v.val = ℓ v) ∧ ‖u‖ = ‖ℓ‖ := by
  have : CompleteSpace (OptimalTestSpace B) := completeSpace_optimalTestSpace_of_flip B hflip
  exact existsUnique_of_optimalTestNorm B hker ℓ

end OptimalDualEquiv

end OptimalTestDuality

end ContinuousLinearMap

end
