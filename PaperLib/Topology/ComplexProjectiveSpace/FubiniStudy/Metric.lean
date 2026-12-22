module

public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace

import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance

/-!
# Fubini–Study and Chordal Metric Spaces, Unitary Isometries, and Operator Norm

This module equips `TauCeti.ComplexProjectiveSpace n` with its compact Fubini–Study and chordal
metric-space carriers, proves compatibility with the sphere-quotient topology and isometric action
of `U(n + 1)`, and establishes the trace, Frobenius, and operator-norm interpretations of the
chordal metric via rank-one orthogonal projections `lineProjection`:

1. **Metric carrier (`WithFubiniStudy`), topology, and unitary isometries**: compact `MetricSpace`
   homeomorphic to `ComplexProjectiveSpace n` (`withFubiniStudyHomeomorph`), open-set equivalences
   (`isOpen_iff_fubiniStudyDist`, `isOpen_iff_chordalDist`), and `U(n + 1)` isometries
   (`unitaryToFubiniStudyIsometryEquiv`).
2. **Operator-norm and trace interpretation (`WithChordal`, `norm_lineProjection_sub`)**: rank-one
   projection trace formulas `tr(P_p P_q) = κ(p, q)²` and `tr((P_p - P_q)²) = 2 d_ch(p, q)²`,
   Frobenius identity `frobenius_lineProjection_sub_sq`, operator-norm identity
   `‖lineProjection p - lineProjection q‖ = chordalDist p q`, and the isometric embedding
   `isometry_lineProjection_withChordal` of the compact chordal metric carrier `WithChordal n` into
   `EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1))`.

## Main declarations

* `TauCeti.ComplexProjectiveSpace.WithFubiniStudy`, `withFubiniStudyHomeomorph`,
  `isOpen_iff_fubiniStudyDist`, `isOpen_iff_chordalDist`, `unitaryToFubiniStudyIsometryEquiv`:
  compact metric carrier, topological compatibility, and isometric `U(n + 1)` action.
* `TauCeti.ComplexProjectiveSpace.trace_lineProjection_mul`, `trace_lineProjection_sub_sq`,
  `frobenius_lineProjection_sub_sq`, `norm_lineProjection_sub`, `dist_lineProjection`,
  `WithChordal`, `withChordalHomeomorph`, `isometry_lineProjection_withChordal`: trace, Frobenius,
  and operator-norm identities for `lineProjection` and isometric chordal embedding.
-/

public section

open Matrix Metric Set

namespace TauCeti.ComplexProjectiveSpace

noncomputable section

/-! ### 1. Metric carrier `WithFubiniStudy`, topological compatibility, and unitary isometries -/

/-- Type wrapper equipping `ComplexProjectiveSpace n` with its intrinsic Fubini–Study `MetricSpace`
structure (`dist x y = fubiniStudyDist x.proj y.proj`). -/
@[ext]
structure WithFubiniStudy (n : ℕ) where
  /-- Wrap a projective point `p : ComplexProjectiveSpace n` in the Fubini–Study metric carrier. -/
  ofProj ::
  /-- The underlying point of `ComplexProjectiveSpace n`. -/
  proj : ComplexProjectiveSpace n

/-- Wrapping in `WithFubiniStudy.ofProj` is injective. -/
@[grind =]
theorem WithFubiniStudy.ofProj_inj {n : ℕ} {p q : ComplexProjectiveSpace n} :
    WithFubiniStudy.ofProj p = WithFubiniStudy.ofProj q ↔ p = q :=
  ⟨congrArg WithFubiniStudy.proj, congrArg WithFubiniStudy.ofProj⟩

/-- `WithFubiniStudy n` is nonempty. -/
instance instNonemptyWithFubiniStudy (n : ℕ) : Nonempty (WithFubiniStudy n) :=
  ⟨WithFubiniStudy.ofProj (basePoint n)⟩

/-- `WithFubiniStudy 0` is a subsingleton. -/
instance instSubsingletonWithFubiniStudyZero : Subsingleton (WithFubiniStudy 0) where
  allEq x y := WithFubiniStudy.ext (Subsingleton.elim x.proj y.proj)

/-- `WithFubiniStudy (n + 1)` is nontrivial. -/
instance instNontrivialWithFubiniStudySucc (n : ℕ) : Nontrivial (WithFubiniStudy (n + 1)) :=
  let ⟨p, q, hpq⟩ := exists_pair_ne (ComplexProjectiveSpace (n + 1))
  ⟨⟨WithFubiniStudy.ofProj p, WithFubiniStudy.ofProj q,
    fun h ↦ hpq (WithFubiniStudy.ofProj_inj.mp h)⟩⟩

/-- Intrinsic Fubini–Study `MetricSpace` structure on `WithFubiniStudy n`. -/
instance instMetricSpaceWithFubiniStudy (n : ℕ) : MetricSpace (WithFubiniStudy n) where
  dist x y := fubiniStudyDist x.proj y.proj
  dist_self x := fubiniStudyDist_self x.proj
  dist_comm x y := fubiniStudyDist_comm x.proj y.proj
  dist_triangle x y z := fubiniStudyDist_triangle x.proj y.proj z.proj
  eq_of_dist_eq_zero h := WithFubiniStudy.ext (fubiniStudyDist_eq_zero_iff.mp h)

/-- Distance on `WithFubiniStudy n` equals `fubiniStudyDist` on underlying projective points. -/
@[simp, grind =]
theorem dist_withFubiniStudy {n : ℕ} (x y : WithFubiniStudy n) :
    dist x y = fubiniStudyDist x.proj y.proj := by rfl

/-- Distance between wrapped projective points in `WithFubiniStudy n` is `fubiniStudyDist`. -/
@[grind =]
theorem dist_ofProj {n : ℕ} (p q : ComplexProjectiveSpace n) :
    dist (WithFubiniStudy.ofProj p) (WithFubiniStudy.ofProj q) = fubiniStudyDist p q := by rfl

/-- Every open Fubini–Study ball `{q | fubiniStudyDist p q < r}` is open in the quotient topology
of `ComplexProjectiveSpace n`. -/
theorem isOpen_setOf_fubiniStudyDist_lt {n : ℕ} (p : ComplexProjectiveSpace n) (r : ℝ) :
    IsOpen {q : ComplexProjectiveSpace n | fubiniStudyDist p q < r} :=
  isOpen_Iio.preimage <|
    Continuous.comp (g := fun pq : ComplexProjectiveSpace n × ComplexProjectiveSpace n ↦
      fubiniStudyDist pq.1 pq.2) (f := fun q ↦ (p, q))
      continuous_fubiniStudyDist (Continuous.prodMk_right p)

/-- Every open chordal ball `{q | chordalDist p q < r}` is open in the quotient topology of
`ComplexProjectiveSpace n`. -/
theorem isOpen_setOf_chordalDist_lt {n : ℕ} (p : ComplexProjectiveSpace n) (r : ℝ) :
    IsOpen {q : ComplexProjectiveSpace n | chordalDist p q < r} :=
  isOpen_Iio.preimage <|
    Continuous.comp (g := fun pq : ComplexProjectiveSpace n × ComplexProjectiveSpace n ↦
      chordalDist pq.1 pq.2) (f := fun q ↦ (p, q))
      continuous_chordalDist (Continuous.prodMk_right p)

private lemma continuous_of_isOpen_dist_lt {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hball : ∀ x r, IsOpen {y : X | dist (f x) (f y) < r}) : Continuous f := by
  refine Metric.continuous_iff'.2 fun x ε hε ↦ ?_
  filter_upwards [(hball x ε).mem_nhds (by simpa using hε)] with y hy
  rwa [dist_comm]

/-- Canonical homeomorphism between `ComplexProjectiveSpace n` (with its sphere-quotient topology)
and the Fubini–Study metric space `WithFubiniStudy n`. -/
def withFubiniStudyHomeomorph (n : ℕ) : ComplexProjectiveSpace n ≃ₜ WithFubiniStudy n :=
  (continuous_of_isOpen_dist_lt (f := WithFubiniStudy.ofProj)
    isOpen_setOf_fubiniStudyDist_lt).homeoOfEquivCompactToT2 (f :=
      { toFun := WithFubiniStudy.ofProj
        invFun := WithFubiniStudy.proj
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

/-- Forward application of `withFubiniStudyHomeomorph` wraps via `WithFubiniStudy.ofProj`. -/
@[simp, grind =]
theorem withFubiniStudyHomeomorph_apply {n : ℕ} (p : ComplexProjectiveSpace n) :
    withFubiniStudyHomeomorph n p = WithFubiniStudy.ofProj p := by rfl

/-- Inverse application of `withFubiniStudyHomeomorph` unwraps via `WithFubiniStudy.proj`. -/
@[simp, grind =]
theorem withFubiniStudyHomeomorph_symm_apply {n : ℕ} (x : WithFubiniStudy n) :
    (withFubiniStudyHomeomorph n).symm x = x.proj := by rfl

/-- `WithFubiniStudy n` is a compact metric space. -/
instance instCompactSpaceWithFubiniStudy (n : ℕ) : CompactSpace (WithFubiniStudy n) :=
  (withFubiniStudyHomeomorph n).compactSpace

/-- `WithFubiniStudy n` is path-connected. -/
instance instPathConnectedSpaceWithFubiniStudy (n : ℕ) : PathConnectedSpace (WithFubiniStudy n) :=
  (withFubiniStudyHomeomorph n).surjective.pathConnectedSpace
    (withFubiniStudyHomeomorph n).continuous

/-- **Topological compatibility of `fubiniStudyDist`**: a subset `U` of
`ComplexProjectiveSpace n` is open in the quotient topology if and only if every point of `U`
contains an open `fubiniStudyDist`-ball inside `U`. -/
theorem isOpen_iff_fubiniStudyDist {n : ℕ} (U : Set (ComplexProjectiveSpace n)) :
    IsOpen U ↔ ∀ p ∈ U, ∃ ε > 0, {q | fubiniStudyDist p q < ε} ⊆ U := by
  refine ⟨fun hU p hp ↦ ?_, fun h ↦ isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_⟩
  · have hopen : IsOpen ((withFubiniStudyHomeomorph n).symm ⁻¹' U) :=
      hU.preimage (withFubiniStudyHomeomorph n).symm.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (WithFubiniStudy.ofProj p) hp
    refine ⟨ε, hε, fun q hq ↦ hball ?_⟩
    rwa [Metric.mem_ball, dist_ofProj, fubiniStudyDist_comm]
  · obtain ⟨ε, hε, hsub⟩ := h p hp
    exact ⟨{q | fubiniStudyDist p q < ε}, hsub, isOpen_setOf_fubiniStudyDist_lt p ε,
      by simpa only [mem_ofPred_eq, fubiniStudyDist_self] using hε⟩

/-- **Topological compatibility of `chordalDist`**: a subset `U` of `ComplexProjectiveSpace n` is
open in the quotient topology if and only if every point of `U` contains an open `chordalDist`-ball
inside `U`. -/
theorem isOpen_iff_chordalDist {n : ℕ} (U : Set (ComplexProjectiveSpace n)) :
    IsOpen U ↔ ∀ p ∈ U, ∃ ε > 0, {q | chordalDist p q < ε} ⊆ U := by
  rw [isOpen_iff_fubiniStudyDist]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := h p hp
    have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    refine ⟨2 / Real.pi * ε, mul_pos hpos hε, fun q hq ↦ hsub ?_⟩
    rw [mem_ofPred_eq] at hq ⊢
    exact lt_of_mul_lt_mul_left
      ((two_div_pi_mul_fubiniStudyDist_le_chordalDist p q).trans_lt hq) hpos.le
  · obtain ⟨ε, hε, hsub⟩ := h p hp
    exact ⟨ε, hε, fun q hq ↦ hsub ((chordalDist_le_fubiniStudyDist p q).trans_lt hq)⟩

/-- Left action of `U(n + 1)` on `WithFubiniStudy n` transported from `ComplexProjectiveSpace n`. -/
instance instSMulUnitaryGroupWithFubiniStudy {n : ℕ} :
    SMul (unitaryGroup (Fin (n + 1)) ℂ) (WithFubiniStudy n) where
  smul A x := WithFubiniStudy.ofProj (A • x.proj)

/-- Underlying projective point of `A • x` in `WithFubiniStudy n`. -/
@[simp, grind =]
theorem WithFubiniStudy.proj_smul {n : ℕ} (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : WithFubiniStudy n) : (A • x).proj = A • x.proj := by rfl

/-- `WithFubiniStudy.ofProj` is equivariant for the `U(n + 1)` action. -/
@[simp, grind =]
theorem WithFubiniStudy.ofProj_smul {n : ℕ} (A : unitaryGroup (Fin (n + 1)) ℂ)
    (p : ComplexProjectiveSpace n) :
    WithFubiniStudy.ofProj (A • p) = A • WithFubiniStudy.ofProj p := by rfl

/-- Multiplicative action of `U(n + 1)` on `WithFubiniStudy n`. -/
instance instMulActionUnitaryGroupWithFubiniStudy {n : ℕ} :
    MulAction (unitaryGroup (Fin (n + 1)) ℂ) (WithFubiniStudy n) where
  one_smul x := WithFubiniStudy.ext (one_smul _ x.proj)
  mul_smul A B x := WithFubiniStudy.ext (mul_smul A B x.proj)

/-- `U(n + 1)` acts on `WithFubiniStudy n` by Fubini–Study isometries. -/
instance instIsIsometricSMulUnitaryGroupWithFubiniStudy {n : ℕ} :
    IsIsometricSMul (unitaryGroup (Fin (n + 1)) ℂ) (WithFubiniStudy n) where
  isometry_smul A := Isometry.of_dist_eq fun x y ↦ fubiniStudyDist_smul A x.proj y.proj

/-- Joint continuity of the `U(n + 1)` action on `WithFubiniStudy n`. -/
instance instContinuousSMulUnitaryGroupWithFubiniStudy {n : ℕ} :
    ContinuousSMul (unitaryGroup (Fin (n + 1)) ℂ) (WithFubiniStudy n) where
  continuous_smul :=
    ((withFubiniStudyHomeomorph n).continuous.comp
      (continuous_fst.smul ((withFubiniStudyHomeomorph n).symm.continuous.comp
        continuous_snd))).congr fun _ ↦ rfl

/-- Transitivity of the `U(n + 1)` action on `WithFubiniStudy n`. -/
instance instIsPretransitiveUnitaryGroupWithFubiniStudy {n : ℕ} :
    MulAction.IsPretransitive (unitaryGroup (Fin (n + 1)) ℂ) (WithFubiniStudy n) where
  exists_smul_eq x y := by
    obtain ⟨A, hA⟩ := MulAction.exists_smul_eq (unitaryGroup (Fin (n + 1)) ℂ) x.proj y.proj
    exact ⟨A, WithFubiniStudy.ext hA⟩

/-- Group homomorphism sending each unitary matrix `A : Matrix.unitaryGroup (Fin (n + 1)) ℂ` to its
surjective Fubini–Study self-isometry `x ↦ A • x` of `WithFubiniStudy n`. -/
def unitaryToFubiniStudyIsometryEquiv (n : ℕ) :
    unitaryGroup (Fin (n + 1)) ℂ →* (WithFubiniStudy n ≃ᵢ WithFubiniStudy n) where
  toFun A := IsometryEquiv.constSMul A
  map_one' := IsometryEquiv.ext fun x ↦ by simp
  map_mul' A B := IsometryEquiv.ext fun x ↦ by simp [mul_smul]

/-- Evaluation of `unitaryToFubiniStudyIsometryEquiv` at `A` and `x` is `A • x`. -/
@[simp, grind =]
theorem unitaryToFubiniStudyIsometryEquiv_apply {n : ℕ} (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : WithFubiniStudy n) : unitaryToFubiniStudyIsometryEquiv n A x = A • x :=
  IsometryEquiv.constSMul_apply A x

/-- The inverse isometry of `unitaryToFubiniStudyIsometryEquiv n A` is the isometry of `A⁻¹`. -/
@[simp, grind =]
theorem unitaryToFubiniStudyIsometryEquiv_symm {n : ℕ} (A : unitaryGroup (Fin (n + 1)) ℂ) :
    (unitaryToFubiniStudyIsometryEquiv n A).symm = unitaryToFubiniStudyIsometryEquiv n A⁻¹ :=
  IsometryEquiv.constSMul_symm A

/-- Evaluation of `(unitaryToFubiniStudyIsometryEquiv n A).symm` at `x` is `A⁻¹ • x`. -/
theorem unitaryToFubiniStudyIsometryEquiv_symm_apply {n : ℕ} (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : WithFubiniStudy n) : (unitaryToFubiniStudyIsometryEquiv n A).symm x = A⁻¹ • x := by
  rw [unitaryToFubiniStudyIsometryEquiv_symm, unitaryToFubiniStudyIsometryEquiv_apply]

/-! ### 2. Operator-norm and trace interpretation of the chordal metric -/

section ChordalOperator

variable {n : ℕ}

/-- On a unit-sphere representative `v`, `lineProjection (mk n v)` coincides with the rank-one
operator `InnerProductSpace.rankOne ℂ v v`. -/
theorem lineProjection_mk_eq_rankOne
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    lineProjection (mk n v) =
      InnerProductSpace.rankOne ℂ
        (v : EuclideanSpace ℂ (Fin (n + 1))) (v : EuclideanSpace ℂ (Fin (n + 1))) := by
  ext x i
  simp [lineProjection_mk_apply]

/-- Trace of the product of two rank-one line projections:
`tr(P_p P_q) = κ(p, q)²`. -/
theorem trace_lineProjection_mul (p q : ComplexProjectiveSpace n) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n + 1)))
        (lineProjection p * lineProjection q).toLinearMap =
      (innerNorm p q : ℂ) ^ 2 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  rw [innerNorm_mk, lineProjection_mk_eq_rankOne, lineProjection_mk_eq_rankOne,
    ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
    ContinuousLinearMap.toLinearMap_smul, map_smul, InnerProductSpace.trace_rankOne,
    smul_eq_mul, ← inner_conj_symm (w : EuclideanSpace ℂ (Fin (n + 1)))
      (v : EuclideanSpace ℂ (Fin (n + 1))), mul_comm, RCLike.conj_mul]
  rfl

/-- Trace of the composition `P_p ∘L P_q` equals `κ(p, q)²`. -/
theorem trace_lineProjection_comp (p q : ComplexProjectiveSpace n) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n + 1)))
        (lineProjection p ∘L lineProjection q).toLinearMap =
      (innerNorm p q : ℂ) ^ 2 :=
  trace_lineProjection_mul p q

/-- Every rank-one line projection `P_p` has trace `1`. -/
@[simp, grind =]
theorem trace_lineProjection (p : ComplexProjectiveSpace n) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n + 1))) (lineProjection p).toLinearMap = 1 := by
  rw [← (isIdempotentElem_lineProjection p).eq, trace_lineProjection_mul, innerNorm_self,
    Complex.ofReal_one, one_pow]

/-- Trace of the squared projector difference in terms of `innerNorm`:
`tr((P_p - P_q)²) = 2 * (1 - κ(p, q)²)`. -/
theorem trace_lineProjection_sub_sq_eq_two_mul_one_sub_innerNorm_sq
    (p q : ComplexProjectiveSpace n) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n + 1)))
        ((lineProjection p - lineProjection q) ^ 2).toLinearMap =
      2 * (1 - (innerNorm p q : ℂ) ^ 2) := by
  have hexp :
      (lineProjection p - lineProjection q) ^ 2 =
        lineProjection p + lineProjection q -
          lineProjection p * lineProjection q - lineProjection q * lineProjection p := by
    rw [sq, sub_mul, mul_sub, mul_sub, (isIdempotentElem_lineProjection p).eq,
      (isIdempotentElem_lineProjection q).eq]
    abel
  rw [hexp, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_add, map_sub, map_sub, map_add,
    trace_lineProjection, trace_lineProjection, trace_lineProjection_mul,
    trace_lineProjection_mul, innerNorm_comm q p]
  ring

/-- Trace of the squared projector difference in terms of `chordalDist`:
`tr((P_p - P_q)²) = 2 * d_ch(p, q)²`. -/
theorem trace_lineProjection_sub_sq (p q : ComplexProjectiveSpace n) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n + 1)))
        ((lineProjection p - lineProjection q) ^ 2).toLinearMap =
      2 * (chordalDist p q : ℂ) ^ 2 := by
  rw [trace_lineProjection_sub_sq_eq_two_mul_one_sub_innerNorm_sq]
  exact_mod_cast congrArg (2 * ·) (chordalDist_sq p q).symm

/-- Frobenius squared distance between `lineProjection p` and `lineProjection q`:
`‖P_p - P_q‖_F² = 2 * d_ch(p, q)²`. -/
theorem frobenius_lineProjection_sub_sq (p q : ComplexProjectiveSpace n) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
        (EuclideanSpace ℂ (Fin (n + 1))) (EuclideanSpace ℂ (Fin (n + 1)))
        (lineProjection p - lineProjection q).toLinearMap ^ 2 =
      2 * chordalDist p q ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  have htr := LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq
    (lineProjection p - lineProjection q).toLinearMap b
  have hadj : LinearMap.adjoint (lineProjection p - lineProjection q).toLinearMap =
      (lineProjection p - lineProjection q).toLinearMap := by
    change (ContinuousLinearMap.adjoint (lineProjection p - lineProjection q)).toLinearMap = _
    rw [((isSelfAdjoint_lineProjection p).sub (isSelfAdjoint_lineProjection q)).adjoint_eq]
  rw [hadj, ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.mul_def, ← sq,
    trace_lineProjection_sub_sq] at htr
  exact Complex.ofReal_inj.mp (htr.symm.trans (by push_cast; rfl))

/-- **Operator-norm interpretation of the chordal metric**: the operator norm of `P_p - P_q` on
`EuclideanSpace ℂ (Fin (n + 1))` equals `chordalDist p q`. -/
@[simp, grind =]
theorem norm_lineProjection_sub (p q : ComplexProjectiveSpace n) :
    ‖lineProjection p - lineProjection q‖ = chordalDist p q := by
  have hgap : ‖lineProjection p - lineProjection q‖ =
      (lineSubmodule p).directedProjectionGap (lineSubmodule q) := by
    rw [lineProjection_def, lineProjection_def, ← Submodule.projectionGap_def]
    exact Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _
      (by rw [finrank_lineSubmodule, finrank_lineSubmodule])
  rw [hgap]
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  induction q using ComplexProjectiveSpace.inductionOn with | h w => ?_
  have hv_mem : (v : EuclideanSpace ℂ (Fin (n + 1))) ∈ lineSubmodule (mk n v) := by
    rw [lineSubmodule_mk]
    exact Submodule.mem_span_singleton_self _
  have hperp_norm :
      ‖(lineSubmodule (mk n w))ᗮ.starProjection (v : EuclideanSpace ℂ (Fin (n + 1)))‖ =
        chordalDist (mk n v) (mk n w) := by
    set K := lineSubmodule (mk n w)
    have hpyth :
        ‖K.starProjection (v : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 +
          ‖Kᗮ.starProjection (v : EuclideanSpace ℂ (Fin (n + 1)))‖ ^ 2 = 1 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (K.starProjection (v : EuclideanSpace ℂ (Fin (n + 1))))
        (Kᗮ.starProjection (v : EuclideanSpace ℂ (Fin (n + 1))))
        (K.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem K _)
          (Submodule.starProjection_apply_mem Kᗮ _))
      rw [Submodule.starProjection_add_starProjection_orthogonal, norm_eq_of_mem_sphere v,
        ← sq, ← sq] at h
      linarith
    have hproj : ‖K.starProjection (v : EuclideanSpace ℂ (Fin (n + 1)))‖ =
        innerNorm (mk n v) (mk n w) := by
      rw [← lineProjection_def, lineProjection_mk_apply, norm_smul, norm_eq_of_mem_sphere w,
        mul_one, innerNorm_mk, norm_inner_symm]
    rw [hproj] at hpyth
    rw [chordalDist_def, ← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    linarith
  refine le_antisymm ?_ ?_
  · rw [Submodule.directedProjectionGap_le_iff _ _ (chordalDist_nonneg _ _)]
    intro u hu
    rw [lineSubmodule_mk, Submodule.mem_span_singleton] at hu
    rcases hu with ⟨a, rfl⟩
    rw [map_smul, norm_smul, norm_smul, norm_eq_of_mem_sphere v, mul_one, hperp_norm, mul_comm]
  · have hle := (Submodule.directedProjectionGap_le_iff (lineSubmodule (mk n v))
      (lineSubmodule (mk n w)) (Submodule.directedProjectionGap_nonneg _ _)).1 le_rfl
      (v : EuclideanSpace ℂ (Fin (n + 1))) hv_mem
    rwa [hperp_norm, norm_eq_of_mem_sphere v, mul_one] at hle

/-- Operator-norm distance between `lineProjection p` and `lineProjection q` equals
`chordalDist p q`. -/
@[simp, grind =]
theorem dist_lineProjection (p q : ComplexProjectiveSpace n) :
    dist (lineProjection p) (lineProjection q) = chordalDist p q := by
  rw [dist_eq_norm, norm_lineProjection_sub]

/-- Type wrapper equipping `ComplexProjectiveSpace n` with its chordal `MetricSpace` structure
(`dist x y = chordalDist x.proj y.proj`). -/
@[ext]
structure WithChordal (n : ℕ) where
  /-- Wrap a projective point `p : ComplexProjectiveSpace n` in the chordal metric carrier. -/
  ofProj ::
  /-- The underlying point of `ComplexProjectiveSpace n`. -/
  proj : ComplexProjectiveSpace n

/-- Wrapping in `WithChordal.ofProj` is injective. -/
@[grind =]
theorem WithChordal.ofProj_inj {p q : ComplexProjectiveSpace n} :
    WithChordal.ofProj p = WithChordal.ofProj q ↔ p = q :=
  ⟨congrArg WithChordal.proj, congrArg WithChordal.ofProj⟩

/-- `WithChordal n` is nonempty. -/
instance instNonemptyWithChordal (n : ℕ) : Nonempty (WithChordal n) :=
  ⟨WithChordal.ofProj (basePoint n)⟩

/-- `WithChordal 0` is a subsingleton. -/
instance instSubsingletonWithChordalZero : Subsingleton (WithChordal 0) where
  allEq x y := WithChordal.ext (Subsingleton.elim x.proj y.proj)

/-- `WithChordal (n + 1)` is nontrivial. -/
instance instNontrivialWithChordalSucc (n : ℕ) : Nontrivial (WithChordal (n + 1)) :=
  let ⟨p, q, hpq⟩ := exists_pair_ne (ComplexProjectiveSpace (n + 1))
  ⟨⟨WithChordal.ofProj p, WithChordal.ofProj q,
    fun h ↦ hpq (WithChordal.ofProj_inj.mp h)⟩⟩

/-- Chordal `MetricSpace` structure on `WithChordal n`. -/
instance instMetricSpaceWithChordal (n : ℕ) : MetricSpace (WithChordal n) where
  dist x y := chordalDist x.proj y.proj
  dist_self x := chordalDist_self x.proj
  dist_comm x y := chordalDist_comm x.proj y.proj
  dist_triangle x y z := chordalDist_triangle x.proj y.proj z.proj
  eq_of_dist_eq_zero h := WithChordal.ext (chordalDist_eq_zero_iff.mp h)

/-- Distance on `WithChordal n` equals `chordalDist` on underlying projective points. -/
@[simp, grind =]
theorem dist_withChordal (x y : WithChordal n) :
    dist x y = chordalDist x.proj y.proj := by rfl

/-- Distance between wrapped projective points in `WithChordal n` is `chordalDist`. -/
@[grind =]
theorem dist_withChordal_ofProj (p q : ComplexProjectiveSpace n) :
    dist (WithChordal.ofProj p) (WithChordal.ofProj q) = chordalDist p q := by rfl

/-- Canonical homeomorphism between `ComplexProjectiveSpace n` and the chordal metric space
`WithChordal n`. -/
def withChordalHomeomorph (n : ℕ) : ComplexProjectiveSpace n ≃ₜ WithChordal n :=
  (continuous_of_isOpen_dist_lt (f := WithChordal.ofProj)
    isOpen_setOf_chordalDist_lt).homeoOfEquivCompactToT2 (f :=
      { toFun := WithChordal.ofProj
        invFun := WithChordal.proj
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

/-- Forward application of `withChordalHomeomorph` wraps via `WithChordal.ofProj`. -/
@[simp, grind =]
theorem withChordalHomeomorph_apply (p : ComplexProjectiveSpace n) :
    withChordalHomeomorph n p = WithChordal.ofProj p := by rfl

/-- Inverse application of `withChordalHomeomorph` unwraps via `WithChordal.proj`. -/
@[simp, grind =]
theorem withChordalHomeomorph_symm_apply (x : WithChordal n) :
    (withChordalHomeomorph n).symm x = x.proj := by rfl

/-- `WithChordal n` is a compact metric space. -/
instance instCompactSpaceWithChordal (n : ℕ) : CompactSpace (WithChordal n) :=
  (withChordalHomeomorph n).compactSpace

/-- `lineProjection` embeds `WithChordal n` isometrically into the Banach space of bounded linear
endomorphisms of `EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem isometry_lineProjection_withChordal (n : ℕ) :
    Isometry (fun x : WithChordal n ↦ lineProjection x.proj) :=
  Isometry.of_dist_eq fun x y ↦ dist_lineProjection x.proj y.proj

end ChordalOperator

end

end TauCeti.ComplexProjectiveSpace
