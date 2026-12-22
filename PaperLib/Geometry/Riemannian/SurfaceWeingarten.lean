module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
public import TauCeti.Analysis.InnerProductSpace.ShapeOperator
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Surface Weingarten Equations, Kinematic Tensors, and Polar Factors

Universe-polymorphic differential-geometric and kinematic operators on tangent subspaces of smooth
immersions `X, x : V → E` between real inner product spaces (`V` finite-dimensional), proved under
standard Lean axioms:

1. **Tangent Equivalence & Deformation Gradient**: `immersionTangentEquiv` identifying `V` with
   `(fderiv ℝ X u).range`, and `deformationGradient` pushing forward reference tangent vectors to
   deformed tangent vectors.
2. **Shape Operator & Weingarten Equation**: `surfaceShapeOperator` conjugating
   `TauCeti.shapeOperator` onto `(fderiv ℝ X u).range`, symmetry for `C²` maps,
   `mem_range_of_inner_unit_normal_eq_zero` in codimension one, and the Weingarten identity
   `surfaceShapeOperator X u (N u) = -dN`.
3. **Strain, Curvature Change, and Polar Decomposition**: `changeOfCurvature`,
   `greenLagrangeStrain`, `rightStretchTensor`, `polarRotationFactor`, and
   `ambientAdjointExtension`, together with symmetry, `E = ½ (U² - I)`, and polar decomposition
   identities `R U = F`, `F* R = U`, `R* R = I`, and `R R* = I`.
4. **Dual Frames & Biorthogonal Expansion**: `adjoint_dualFrame_eq` and
   `eq_sum_inner_smul_of_biorthogonal` over finite index types.

## References

* Alastair L Gregory, Anurag Agarwal, Joan Lasenby, *Using geometric algebra to represent
  curvature in shell theory with applications to Starling resistors*, arXiv:1710.11542 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open LinearMap Filter
open scoped RealInnerProductSpace Topology

namespace InnerProductGeometry

section TangentAndDeformation

/-- Linear isomorphism `V ≃ₗ[ℝ] (fderiv ℝ X u).range` when `X : V → E` is an immersion at `u`. -/
def immersionTangentEquiv {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (hX : Function.Injective (fderiv ℝ X u)) :
    V ≃ₗ[ℝ] (fderiv ℝ X u).range :=
  LinearEquiv.ofInjective (fderiv ℝ X u : V →ₗ[ℝ] E) hX

theorem immersionTangentEquiv_def {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (hX : Function.Injective (fderiv ℝ X u)) :
    immersionTangentEquiv X u hX = LinearEquiv.ofInjective (fderiv ℝ X u : V →ₗ[ℝ] E) hX := by
  rw [immersionTangentEquiv]

@[simp]
theorem coe_immersionTangentEquiv_apply {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (hX : Function.Injective (fderiv ℝ X u)) (v : V) :
    (immersionTangentEquiv X u hX v : E) = fderiv ℝ X u v := by
  rw [immersionTangentEquiv_def, LinearEquiv.ofInjective_apply]
  rfl

@[simp]
theorem immersionTangentEquiv_symm_fderiv {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (hX : Function.Injective (fderiv ℝ X u)) (v : V) :
    (immersionTangentEquiv X u hX).symm ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ = v :=
  (immersionTangentEquiv X u hX).symm_apply_apply v

/-- Deformation gradient `F : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ x u).range` pushing forward
reference tangents to deformed tangents (`0` if `fderiv ℝ X u` is not injective). -/
def deformationGradient {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ x u).range := by
  classical
  exact if hX : Function.Injective (fderiv ℝ X u) then
    (fderiv ℝ x u : V →ₗ[ℝ] E).rangeRestrict ∘ₗ (immersionTangentEquiv X u hX).symm.toLinearMap
  else 0

theorem deformationGradient_def {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) :
    deformationGradient X x u =
      @dite ((fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ x u).range)
        (Function.Injective (fderiv ℝ X u)) (Classical.propDecidable _)
        (fun hX ↦ (fderiv ℝ x u : V →ₗ[ℝ] E).rangeRestrict ∘ₗ
          (immersionTangentEquiv X u hX).symm.toLinearMap)
        (fun _ ↦ 0) := by
  classical
  rw [deformationGradient]

theorem deformationGradient_of_injective {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) (hX : Function.Injective (fderiv ℝ X u)) :
    deformationGradient X x u =
      (fderiv ℝ x u : V →ₗ[ℝ] E).rangeRestrict ∘ₗ
        (immersionTangentEquiv X u hX).symm.toLinearMap := by
  rw [deformationGradient_def, dite_eq_left hX]

@[simp]
theorem deformationGradient_of_not_injective {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) (hX : ¬Function.Injective (fderiv ℝ X u)) :
    deformationGradient X x u = 0 := by
  rw [deformationGradient_def, dite_eq_right hX]

@[simp]
theorem deformationGradient_apply_fderiv {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) (hX : Function.Injective (fderiv ℝ X u)) (v : V) :
    (deformationGradient X x u ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E) =
      fderiv ℝ x u v := by
  classical
  rw [deformationGradient]
  split_ifs
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, immersionTangentEquiv_symm_fderiv]
  rfl

/-- Injectivity of the deformation gradient when both `X` and `x` are immersions at `u`. -/
theorem deformationGradient_injective {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X x : V → E} {u : V}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u)) :
    Function.Injective (deformationGradient X x u) := by
  intro a b hab
  obtain ⟨va, hva⟩ := a.property
  obtain ⟨vb, hvb⟩ := b.property
  have ha : a = ⟨fderiv ℝ X u va, LinearMap.mem_range_self _ va⟩ := Subtype.ext hva.symm
  have hb : b = ⟨fderiv ℝ X u vb, LinearMap.mem_range_self _ vb⟩ := Subtype.ext hvb.symm
  have hval := congrArg Subtype.val hab
  rw [ha, hb, deformationGradient_apply_fderiv X x u hX va,
    deformationGradient_apply_fderiv X x u hX vb] at hval
  have hv : va = vb := hx hval
  rw [ha, hb, hv]

end TangentAndDeformation

section ShapeOperatorAndWeingarten

/-- Shape operator on the tangent subspace `(fderiv ℝ X u).range`, conjugating
`TauCeti.shapeOperator` along `immersionTangentEquiv` (`0` if `fderiv ℝ X u` is not injective). -/
def surfaceShapeOperator {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (N : E) : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range := by
  classical
  exact if hX : Function.Injective (fderiv ℝ X u) then
    (immersionTangentEquiv X u hX).conj (TauCeti.shapeOperator X u N)
  else 0

theorem surfaceShapeOperator_def {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (N : E) :
    surfaceShapeOperator X u N =
      @dite ((fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range)
        (Function.Injective (fderiv ℝ X u)) (Classical.propDecidable _)
        (fun hX ↦ (immersionTangentEquiv X u hX).conj (TauCeti.shapeOperator X u N))
        (fun _ ↦ 0) := by
  classical
  rw [surfaceShapeOperator]

theorem surfaceShapeOperator_of_injective {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (N : E) (hX : Function.Injective (fderiv ℝ X u)) :
    surfaceShapeOperator X u N =
      (immersionTangentEquiv X u hX).conj (TauCeti.shapeOperator X u N) := by
  rw [surfaceShapeOperator_def, dite_eq_left hX]

@[simp]
theorem surfaceShapeOperator_of_not_injective {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (N : E) (hX : ¬Function.Injective (fderiv ℝ X u)) :
    surfaceShapeOperator X u N = 0 := by
  rw [surfaceShapeOperator_def, dite_eq_right hX]

@[simp]
theorem surfaceShapeOperator_apply_fderiv {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : V → E) (u : V) (hX : Function.Injective (fderiv ℝ X u)) (N : E) (v : V) :
    (surfaceShapeOperator X u N ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E) =
      fderiv ℝ X u (TauCeti.shapeOperator X u N v) := by
  classical
  rw [surfaceShapeOperator]
  split_ifs
  simp only [LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
    immersionTangentEquiv_symm_fderiv, coe_immersionTangentEquiv_apply]

/-- In codimension one, a vector orthogonal to a unit normal of an injective linear map lies in
its range. -/
theorem mem_range_of_inner_unit_normal_eq_zero {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {L : V →L[ℝ] E} (hL : Function.Injective L) {n : E} (hn_norm : ‖n‖ = 1)
    (hn_orth : n ∈ L.rangeᗮ) {w : E} (hw : ⟪n, w⟫ = 0) : w ∈ L.range := by
  have hle : Submodule.span ℝ {n} ≤ L.rangeᗮ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_orth)
  have hne : n ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn_norm
    norm_num at hn_norm
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ {n}) = 1 := finrank_span_singleton hne
  have hfin_range : Module.finrank ℝ L.range = Module.finrank ℝ V :=
    LinearMap.finrank_range_of_inj (hL : Function.Injective (L : V →ₗ[ℝ] E))
  have hsum : Module.finrank ℝ L.range + Module.finrank ℝ L.rangeᗮ = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal L.range
  have hfin_orth : Module.finrank ℝ L.rangeᗮ = 1 := by omega
  have heq : Submodule.span ℝ {n} = L.rangeᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, hfin_orth])
  have hw_orth : w ∈ L.rangeᗮᗮ := by
    rw [← heq]
    intro z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    rw [real_inner_smul_left, hw, mul_zero]
  simpa [Submodule.orthogonal_orthogonal] using hw_orth

/-- Inner product form of the Weingarten equation in arbitrary codimension: for a `C²` immersion
`X` at `u` and a differentiable unit normal field `N`, pairing `surfaceShapeOperator X u (N u)` with
any tangent vector `fderiv ℝ X u w` equals `⟪-fderiv ℝ N u v, fderiv ℝ X u w⟫`. -/
theorem inner_surfaceShapeOperator_apply_eq_neg_fderiv_normal {V : Type*} {E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : V → E} {N : V → E} {u : V}
    (hX2 : ContDiffAt ℝ 2 X u) (hX : Function.Injective (fderiv ℝ X u))
    (hN : DifferentiableAt ℝ N u)
    (hN_orth : ∀ᶠ y in 𝓝 u, N y ∈ (fderiv ℝ X y).rangeᗮ) (v w : V) :
    ⟪(surfaceShapeOperator X u (N u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E),
        fderiv ℝ X u w⟫ =
      ⟪-fderiv ℝ N u v, fderiv ℝ X u w⟫ := by
  have hu : N u ∈ (fderiv ℝ X u).rangeᗮ := hN_orth.self_of_nhds
  have hXw_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ X y w) u :=
    (hX2.hasFDerivAt_fderiv_apply le_rfl w).differentiableAt
  have hXw_deriv : fderiv ℝ (fun y ↦ fderiv ℝ X y w) u v = fderiv ℝ (fderiv ℝ X) u v w := by
    rw [(hX2.hasFDerivAt_fderiv_apply le_rfl w).fderiv]
    rfl
  have horth_ev : (fun y ↦ ⟪fderiv ℝ X y w, N y⟫) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
    hN_orth.mono fun y hy ↦
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w) hy
  have horth_deriv : fderiv ℝ (fun y ↦ ⟪fderiv ℝ X y w, N y⟫) u v = 0 := by
    rw [horth_ev.fderiv_eq]
    simp
  rw [fderiv_inner_apply ℝ hXw_diff hN, hXw_deriv] at horth_deriv
  rw [surfaceShapeOperator_apply_fderiv X u hX (N u) v, TauCeti.inner_fderiv_shapeOperator_apply hX,
    TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hu, inner_neg_left]
  have hcomm1 : ⟪N u, fderiv ℝ (fderiv ℝ X) u v w⟫ = ⟪fderiv ℝ (fderiv ℝ X) u v w, N u⟫ :=
    real_inner_comm _ _
  have hcomm2 : ⟪fderiv ℝ X u w, fderiv ℝ N u v⟫ = ⟪fderiv ℝ N u v, fderiv ℝ X u w⟫ :=
    real_inner_comm _ _
  linarith

/-- Weingarten equation in codimension one: for a `C²` immersion `X : V → E` at `u` with
`finrank ℝ E = finrank ℝ V + 1` and a differentiable unit normal field `N`, the shape operator acts
on tangent vectors as `-fderiv ℝ N u`. -/
theorem weingarten_surfaceShapeOperator {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    {X : V → E} {N : V → E} {u : V}
    (hX2 : ContDiffAt ℝ 2 X u) (hX : Function.Injective (fderiv ℝ X u))
    (hN : DifferentiableAt ℝ N u)
    (hN_unit : ∀ᶠ y in 𝓝 u, ‖N y‖ = 1 ∧ N y ∈ (fderiv ℝ X y).rangeᗮ) (v : V) :
    (surfaceShapeOperator X u (N u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E) =
      -fderiv ℝ N u v := by
  have hu : ‖N u‖ = 1 ∧ N u ∈ (fderiv ℝ X u).rangeᗮ := hN_unit.self_of_nhds
  have hnorm_ev : (fun y ↦ ⟪N y, N y⟫) =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
    hN_unit.mono fun y hy ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hy.1, one_pow]
  have hnorm_deriv : fderiv ℝ (fun y ↦ ⟪N y, N y⟫) u v = 0 := by
    rw [hnorm_ev.fderiv_eq]
    simp
  rw [fderiv_inner_apply ℝ hN hN, real_inner_comm (fderiv ℝ N u v) (N u), ← two_mul] at hnorm_deriv
  have hinner_N : ⟪N u, fderiv ℝ N u v⟫ = 0 := by rw [real_inner_comm]; linarith
  have hmem : -fderiv ℝ N u v ∈ (fderiv ℝ X u).range :=
    mem_range_of_inner_unit_normal_eq_zero hdim hX hu.1 hu.2
      (by rw [inner_neg_right, hinner_N, neg_zero])
  have hN_orth : ∀ᶠ y in 𝓝 u, N y ∈ (fderiv ℝ X y).rangeᗮ := hN_unit.mono fun _ hy ↦ hy.2
  let z : E :=
    (surfaceShapeOperator X u (N u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E) -
      (-fderiv ℝ N u v)
  have hz_mem : z ∈ (fderiv ℝ X u).range :=
    Submodule.sub_mem _ (surfaceShapeOperator X u (N u) ⟨fderiv ℝ X u v, _⟩).property hmem
  obtain ⟨t, ht⟩ := hz_mem
  have hz_sq : ⟪z, z⟫ = 0 := by
    have hfz : ⟪fderiv ℝ X u t, z⟫ = 0 := by
      rw [inner_sub_right]
      have h1 : ⟪fderiv ℝ X u t,
          (surfaceShapeOperator X u (N u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E)⟫ =
          ⟪(surfaceShapeOperator X u (N u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E),
            fderiv ℝ X u t⟫ := real_inner_comm _ _
      have h2 : ⟪fderiv ℝ X u t, -fderiv ℝ N u v⟫ = ⟪-fderiv ℝ N u v, fderiv ℝ X u t⟫ :=
        real_inner_comm _ _
      rw [h1, h2, inner_surfaceShapeOperator_apply_eq_neg_fderiv_normal hX2 hX hN hN_orth v t,
        sub_self]
    have ht' : fderiv ℝ X u t = z := ht
    rwa [ht'] at hfz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz_sq)

/-- Symmetry of `surfaceShapeOperator` when `X` is `C²` at `u`. -/
theorem isSymmetric_surfaceShapeOperator {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : V → E} {u : V} (hX2 : ContDiffAt ℝ 2 X u) (N : E) :
    (surfaceShapeOperator X u N).IsSymmetric := by
  classical
  by_cases hX : Function.Injective (fderiv ℝ X u)
  · intro a b
    obtain ⟨va, hva⟩ := a.property
    obtain ⟨vb, hvb⟩ := b.property
    have ha : a = ⟨fderiv ℝ X u va, LinearMap.mem_range_self _ va⟩ := Subtype.ext hva.symm
    have hb : b = ⟨fderiv ℝ X u vb, LinearMap.mem_range_self _ vb⟩ := Subtype.ext hvb.symm
    rw [ha, hb]
    change ⟪(surfaceShapeOperator X u N ⟨fderiv ℝ X u va, _⟩ : E), fderiv ℝ X u vb⟫ =
      ⟪fderiv ℝ X u va, (surfaceShapeOperator X u N ⟨fderiv ℝ X u vb, _⟩ : E)⟫
    rw [surfaceShapeOperator_apply_fderiv X u hX N va,
      surfaceShapeOperator_apply_fderiv X u hX N vb]
    exact hX2.inner_fderiv_shapeOperator_apply_comm N va vb
  · rw [surfaceShapeOperator, dite_eq_right hX]
    exact LinearMap.IsSymmetric.zero

end ShapeOperatorAndWeingarten

section KinematicTensors

/-- Change-of-curvature tensor `H = F* b F - B` on `(fderiv ℝ X u).range`. -/
def changeOfCurvature {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) (N₀ N₁ : E) : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range :=
  (deformationGradient X x u).adjoint ∘ₗ surfaceShapeOperator x u N₁ ∘ₗ
      deformationGradient X x u -
    surfaceShapeOperator X u N₀

theorem changeOfCurvature_def {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) (N₀ N₁ : E) :
    changeOfCurvature X x u N₀ N₁ =
      (deformationGradient X x u).adjoint ∘ₗ surfaceShapeOperator x u N₁ ∘ₗ
          deformationGradient X x u -
        surfaceShapeOperator X u N₀ := by
  rw [changeOfCurvature]

@[simp]
theorem changeOfCurvature_apply {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) (N₀ N₁ : E) (Y : (fderiv ℝ X u).range) :
    changeOfCurvature X x u N₀ N₁ Y =
      (deformationGradient X x u).adjoint
          (surfaceShapeOperator x u N₁ (deformationGradient X x u Y)) -
        surfaceShapeOperator X u N₀ Y := by
  rw [changeOfCurvature_def]
  rfl

/-- Symmetry of the change-of-curvature tensor when `X` and `x` are `C²` at `u`. -/
theorem isSymmetric_changeOfCurvature {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X x : V → E} {u : V} (hX2 : ContDiffAt ℝ 2 X u) (hx2 : ContDiffAt ℝ 2 x u) (N₀ N₁ : E) :
    (changeOfCurvature X x u N₀ N₁).IsSymmetric := by
  rw [changeOfCurvature_def]
  have h1 :
      ((deformationGradient X x u).adjoint ∘ₗ surfaceShapeOperator x u N₁ ∘ₗ
        deformationGradient X x u).IsSymmetric :=
    (isSymmetric_surfaceShapeOperator hx2 N₁).adjoint_conj (deformationGradient X x u)
  have h2 : (surfaceShapeOperator X u N₀).IsSymmetric := isSymmetric_surfaceShapeOperator hX2 N₀
  intro a b
  simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, h1 a b, h2 a b]

/-- Green–Lagrange strain tensor `E = ½ (F* F - I)` on `(fderiv ℝ X u).range`. -/
def greenLagrangeStrain {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range :=
  (1 / 2 : ℝ) • ((deformationGradient X x u).adjoint ∘ₗ deformationGradient X x u - LinearMap.id)

theorem greenLagrangeStrain_def {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) :
    greenLagrangeStrain X x u =
      (1 / 2 : ℝ) •
        ((deformationGradient X x u).adjoint ∘ₗ deformationGradient X x u - LinearMap.id) := by
  rw [greenLagrangeStrain]

/-- Right stretch tensor `U = |F| = (F* F)^{1/2}` on `(fderiv ℝ X u).range`. -/
def rightStretchTensor {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range :=
  (deformationGradient X x u).operatorAbs

theorem rightStretchTensor_def {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) :
    rightStretchTensor X x u = (deformationGradient X x u).operatorAbs := by
  rw [rightStretchTensor]

/-- Green–Lagrange strain expressed in terms of the right stretch tensor: `E = ½ (U² - I)`. -/
theorem greenLagrangeStrain_eq_rightStretch_sq {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) :
    greenLagrangeStrain X x u =
      (1 / 2 : ℝ) • (rightStretchTensor X x u * rightStretchTensor X x u - LinearMap.id) := by
  rw [greenLagrangeStrain_def, rightStretchTensor_def, Module.End.mul_eq_comp,
    LinearMap.operatorAbs_sq]

/-- Symmetry of the Green–Lagrange strain tensor. -/
theorem isSymmetric_greenLagrangeStrain {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) :
    (greenLagrangeStrain X x u).IsSymmetric := by
  rw [greenLagrangeStrain_def]
  have h1 : ((deformationGradient X x u).adjoint ∘ₗ deformationGradient X x u).IsSymmetric :=
    LinearMap.isSymmetric_adjoint_comp_self (deformationGradient X x u)
  have h2 : (LinearMap.id : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range).IsSymmetric :=
    LinearMap.IsSymmetric.id
  intro a b
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, h1 a b, h2 a b]

/-- Symmetry (self-adjointness) of the right stretch tensor: `U* = U`. -/
theorem isSymmetric_rightStretchTensor {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) :
    (rightStretchTensor X x u).IsSymmetric := by
  rw [rightStretchTensor_def]
  exact (deformationGradient X x u).isPositive_operatorAbs.isSymmetric

/-- Polar rotation factor `R : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ x u).range` in `F = R U`. -/
def polarRotationFactor {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ x u).range :=
  (deformationGradient X x u).polarFactor

theorem polarRotationFactor_def {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) :
    polarRotationFactor X x u = (deformationGradient X x u).polarFactor := by
  rw [polarRotationFactor]

/-- Polar decomposition of the deformation gradient: `R U = F`. -/
theorem polarRotationFactor_comp_rightStretchTensor {V : Type*} {E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) :
    polarRotationFactor X x u ∘ₗ rightStretchTensor X x u = deformationGradient X x u := by
  rw [polarRotationFactor_def, rightStretchTensor_def]
  exact (deformationGradient X x u).polarFactor_comp_operatorAbs

/-- Adjoint identity for the polar factor: `F* R = U` at immersion points. -/
theorem adjoint_deformationGradient_comp_polarRotationFactor {V : Type*} {E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X x : V → E} {u : V}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u)) :
    (deformationGradient X x u).adjoint ∘ₗ polarRotationFactor X x u =
      rightStretchTensor X x u := by
  have hF : Function.Injective (deformationGradient X x u) := deformationGradient_injective hX hx
  let Riso := (deformationGradient X x u).polarIsometry hF
  have hRiso : Riso.toLinearMap = polarRotationFactor X x u := by
    rw [polarRotationFactor_def]
    exact (deformationGradient X x u).polarIsometry_toLinearMap hF
  have hF_eq : deformationGradient X x u = Riso.toLinearMap ∘ₗ rightStretchTensor X x u := by
    rw [hRiso]
    exact (polarRotationFactor_comp_rightStretchTensor X x u).symm
  rw [hF_eq, LinearMap.adjoint_comp, rightStretchTensor_def,
    (deformationGradient X x u).isPositive_operatorAbs.adjoint_eq, ← rightStretchTensor_def,
    LinearMap.comp_assoc, hRiso.symm, Riso.adjoint_comp_self', LinearMap.comp_id]

/-- Left orthogonality of the polar rotation factor at immersion points: `R* R = id`. -/
theorem polarRotationFactor_adjoint_comp_self {V : Type*} {E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X x : V → E} {u : V}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u)) :
    (polarRotationFactor X x u).adjoint ∘ₗ polarRotationFactor X x u = LinearMap.id := by
  have hF : Function.Injective (deformationGradient X x u) := deformationGradient_injective hX hx
  let Riso := (deformationGradient X x u).polarIsometry hF
  rw [polarRotationFactor_def, ← (deformationGradient X x u).polarIsometry_toLinearMap hF]
  exact Riso.adjoint_comp_self'

/-- Right orthogonality of the polar rotation factor at immersion points: `R R* = id`. -/
theorem polarRotationFactor_comp_adjoint {V : Type*} {E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X x : V → E} {u : V}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u)) :
    polarRotationFactor X x u ∘ₗ (polarRotationFactor X x u).adjoint = LinearMap.id := by
  have hF : Function.Injective (deformationGradient X x u) := deformationGradient_injective hX hx
  let Riso := (deformationGradient X x u).polarIsometry hF
  have hRiso : Riso.toLinearMap = polarRotationFactor X x u := by
    rw [polarRotationFactor_def]
    exact (deformationGradient X x u).polarIsometry_toLinearMap hF
  have hdim_eq :
      Module.finrank ℝ (fderiv ℝ X u).range = Module.finrank ℝ (fderiv ℝ x u).range := by
    have hX' : Function.Injective (fderiv ℝ X u : V →ₗ[ℝ] E) := hX
    have hx' : Function.Injective (fderiv ℝ x u : V →ₗ[ℝ] E) := hx
    rw [LinearMap.finrank_range_of_inj hX', LinearMap.finrank_range_of_inj hx']
  have hinj : Function.Injective (polarRotationFactor X x u) := by
    rw [← hRiso]
    exact Riso.injective
  have hsurj : Function.Surjective (polarRotationFactor X x u) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨y, rfl⟩ := hsurj z
  have h := LinearMap.congr_fun (polarRotationFactor_adjoint_comp_self hX hx) y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h ⊢
  rw [h]

/-- Ambient extension of the adjoint deformation gradient via orthogonal projection onto
`(fderiv ℝ x u).range`. -/
def ambientAdjointExtension {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) (v : E) : (fderiv ℝ X u).range :=
  (deformationGradient X x u).adjoint ((fderiv ℝ x u).range.orthogonalProjectionOnto v)

theorem ambientAdjointExtension_def {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) (v : E) :
    ambientAdjointExtension X x u v =
      (deformationGradient X x u).adjoint ((fderiv ℝ x u).range.orthogonalProjectionOnto v) := by
  rw [ambientAdjointExtension]

@[simp]
theorem ambientAdjointExtension_apply_mem {V : Type*} {E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X x : V → E) (u : V) {v : E} (hv : v ∈ (fderiv ℝ x u).range) :
    ambientAdjointExtension X x u v = (deformationGradient X x u).adjoint ⟨v, hv⟩ := by
  rw [ambientAdjointExtension_def]
  congr 1
  exact Subtype.ext (by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr hv])

end KinematicTensors

section DualFrames

/-- For a convected frame `e_j = F (E_j)` and reciprocal frames `⟪E^i, E_j⟫ = ⟪e^i, e_j⟫ = δ^i_j`,
the adjoint `F*` maps the spatial dual frame to the reference dual frame: `F* (e^i) = E^i`. -/
theorem adjoint_dualFrame_eq {TB : Type*} {TS : Type*} {ι : Type*} [DecidableEq ι]
    [NormedAddCommGroup TB] [InnerProductSpace ℝ TB] [FiniteDimensional ℝ TB]
    [NormedAddCommGroup TS] [InnerProductSpace ℝ TS] [FiniteDimensional ℝ TS]
    (E_sub : Module.Basis ι ℝ TB) (E_sup : ι → TB)
    (hE : ∀ i j, ⟪E_sup i, E_sub j⟫ = if i = j then 1 else 0)
    (F : TB →ₗ[ℝ] TS) (e_sup : ι → TS)
    (he : ∀ i j, ⟪e_sup i, F (E_sub j)⟫ = if i = j then 1 else 0) :
    ∀ i, F.adjoint (e_sup i) = E_sup i := by
  intro i
  apply ext_inner_right ℝ
  intro v
  have hv : v = (E_sub.repr v).sum (fun j c ↦ c • E_sub j) := by
    rw [← Finsupp.linearCombination_apply, E_sub.linearCombination_repr]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [Finsupp.sum, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right, LinearMap.adjoint_inner_left, he i j, hE i j]

/-- Any biorthogonal pair of indexed families `(e_sub, e_sup)` spanning a finite-dimensional real
inner product space gives the dual-frame expansion `v = ∑ k, ⟪e_k, v⟫ • e^k`. -/
theorem eq_sum_inner_smul_of_biorthogonal {TB : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup TB] [InnerProductSpace ℝ TB] [FiniteDimensional ℝ TB]
    (hdim : Module.finrank ℝ TB = Fintype.card ι) (e_sub e_sup : ι → TB)
    (hdual : ∀ a b, ⟪e_sup a, e_sub b⟫ = if a = b then 1 else 0) (v : TB) :
    v = ∑ k : ι, ⟪e_sub k, v⟫ • e_sup k := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : Module.finrank ℝ TB = 0 := by simpa [Fintype.card_eq_zero] using hdim
    have hsub : Subsingleton TB := Module.finrank_zero_iff.mp h0
    simp [Subsingleton.elim v 0]
  · have hli : LinearIndependent ℝ e_sup := by
      rw [Fintype.linearIndependent_iff]
      intro c hc b
      have h0 : ⟪∑ a : ι, c a • e_sup a, e_sub b⟫ = 0 := by rw [hc, inner_zero_left]
      rw [sum_inner] at h0
      have hsum : ∑ a : ι, ⟪c a • e_sup a, e_sub b⟫ = c b := by
        simp_rw [real_inner_smul_left, hdual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      linarith
    let b_sup : Module.Basis ι ℝ TB := basisOfLinearIndependentOfCardEqFinrank hli hdim.symm
    have hv : v = ∑ k : ι, b_sup.repr v k • e_sup k := by
      simpa [b_sup, coe_basisOfLinearIndependentOfCardEqFinrank] using (b_sup.sum_repr v).symm
    have hcoeff : ∀ k : ι, ⟪e_sub k, v⟫ = b_sup.repr v k := fun k ↦ by
      conv_lhs => rw [hv]
      rw [inner_sum]
      simp only [real_inner_smul_right, real_inner_comm (e_sup _) (e_sub k), hdual, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    conv_lhs => rw [hv]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]

end DualFrames

end InnerProductGeometry
