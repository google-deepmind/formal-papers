module

public import PaperLib.Geometry.Contact.Sasakian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Almost Kenmotsu Manifolds, Kenmotsu Characterization, and Dileo–Pastore Identities

Exterior-differential and covariant-derivative theory of smooth almost Kenmotsu manifolds
(`dη = 0`, `dΦ = 2 η ∧ Φ`), Kenmotsu manifolds (`IsAlmostKenmotsu ∧ IsNormal`), Blair's Koszul
identity and the `1`-Kenmotsu characterization, the canonical operators `h = (1/2) 𝓛_ξ φ`,
`h' = h ∘ φ`, and `l = R(·, ξ) ξ`, Dileo–Pastore's curvature and Jacobi identities, and
non-overlap results separating almost Kenmotsu geometry from contact metric, cosymplectic, and
`α`-Sasakian (`α ≠ 0`) manifolds in dimension `> 1`.

## Main declarations
- `TauCeti.Manifold.covDerivEndo`: pointwise Levi-Civita covariant derivative `(∇_w T) u` of an
  endomorphism field on `TM`.
- `TauCeti.Manifold.AlmostContactMetricStructure.extDerivPhi`, `etaWedgePhi`, `IsAlmostKenmotsu`,
  `IsKenmotsu`, `two_mul_inner_covDerivPhi`, and `isKenmotsu_iff_isBetaKenmotsu_one`.
- `TauCeti.Manifold.AlmostContactMetricStructure.hOp`, `hPrime`, `jacobiOp`, and the Dileo–Pastore
  identities `IsAlmostKenmotsu.covDeriv_ξ_eq`, `curvatureTensor_ξ`, `φ_jacobiOp_φ_sub_jacobiOp`,
  and `ricciTensor_ξ_ξ`.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsContactMetric.not_isAlmostKenmotsu`,
  `IsTransSasakian.eq_zero_one_of_isAlmostKenmotsu`, `IsCosymplectic.not_isAlmostKenmotsu`,
  `IsAlphaSasakian.not_isAlmostKenmotsu`, and negative witnesses on `ℝ³`, `S²ⁿ⁺³`, and `Nil`.

## References

* Dibakar Dey, *Almost Kenmotsu metric as Ricci-Yamabe soliton*, arXiv:2005.02322 (2020) (source
  licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.Manifold

/-! ### Covariant Derivative of Smooth Endomorphism Fields -/

section EndomorphismDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise Levi-Civita covariant derivative `w ↦ ∇_w T` of a tangent-bundle endomorphism field
`T`, defined via the induced Hom-bundle connection `(∇).hom ∇`. -/
@[expose] def covDerivEndo (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (w : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
    (fun y ↦ (T y).toContinuousLinearMap) x w).toLinearMap

/-- Unfolding lemma for `covDerivEndo`. -/
theorem covDerivEndo_def (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (w : TangentSpace I x) :
    covDerivEndo T x w =
      ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
        (fun y ↦ (T y).toContinuousLinearMap) x w).toLinearMap := rfl

variable [T2Space M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_clm_of_apply
    {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ T x (X x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x
        (T x).toContinuousLinearMap) :=
  (contMDiff_hom_iff (fun x ↦ (T x).toContinuousLinearMap)).mpr fun s hs ↦ by
    simpa using hT hs

/-- Evaluation formula `(∇_w T)(Y x) = ∇_w (T Y) - T(∇_w Y)` for an endomorphism field `T`
preserving smooth vector fields and any section `Y` differentiable at `x`. -/
theorem covDerivEndo_apply {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ T x (X x)))
    {x : M} {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) (w : TangentSpace I x) :
    covDerivEndo T x w (Y x) =
      leviCivitaConnection I M (fun y ↦ T y (Y y)) x w - T x (leviCivitaConnection I M Y x w) := by
  have hTclm : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y).toContinuousLinearMap) x :=
    (contMDiff_clm_of_apply hT).mdifferentiableAt (by simp)
  simpa only [covDerivEndo_def, ContinuousLinearMap.coe_coe,
    LinearMap.coe_toContinuousLinearMap'] using
    hom_apply (leviCivitaConnection I M) (leviCivitaConnection I M) hTclm hY w

/-- Smoothness of `x ↦ (∇_{X x} T)(Y x)` for smooth vector fields `X, Y` and a smooth
endomorphism field `T`. -/
theorem contMDiff_covDerivEndo_apply {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ T x (X x)))
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun x ↦ covDerivEndo T x (X x) (Y x)) := by
  have hhom := contMDiff_hom (leviCivitaConnection I M) (leviCivitaConnection I M)
    (contMDiff_clm_of_apply hT)
  exact (hhom.clm_bundle_apply hX).clm_bundle_apply hY

/-- Linearity in the endomorphism slot: `(∇_w (A + B)) u = (∇_w A) u + (∇_w B) u`. -/
theorem covDerivEndo_add {A B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hA : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ A x (X x)))
    (hB : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ B x (X x)))
    (x : M) (w u : TangentSpace I x) :
    covDerivEndo (fun y ↦ A y + B y) x w u = covDerivEndo A x w u + covDerivEndo B x w u := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hAB : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ (A z + B z) (X z)) := fun X hX ↦ by
    simpa [LinearMap.add_apply] using (hA hX).add_section (hB hX)
  rw [covDerivEndo_apply hAB hYd, covDerivEndo_apply hA hYd, covDerivEndo_apply hB hYd]
  have hsum : (fun y ↦ (A y + B y) (Y y)) = (fun y ↦ A y (Y y)) + fun y ↦ B y (Y y) := rfl
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [hsum, hcov.add ((hA hY).contMDiffAt.mdifferentiableAt (by simp))
    ((hB hY).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply, LinearMap.add_apply]
  abel

/-- Negation in the endomorphism slot: `(∇_w (-T)) u = -(∇_w T) u`. -/
theorem covDerivEndo_neg {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ T x (X x)))
    (x : M) (w u : TangentSpace I x) :
    covDerivEndo (fun y ↦ -T y) x w u = -covDerivEndo T x w u := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hnT : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ (-T z) (X z)) := fun X hX ↦ by
    simpa [LinearMap.neg_apply] using (hT hX).neg_section
  rw [covDerivEndo_apply hnT hYd, covDerivEndo_apply hT hYd]
  have hneg : (fun y ↦ (-T y) (Y y)) = -fun y ↦ T y (Y y) := rfl
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [hneg, hcov.neg ((hT hY).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    neg_apply, LinearMap.neg_apply]
  abel

/-- Product rule for composition of smooth endomorphisms:
`(∇_w (A ∘ B)) u = (∇_w A)(B u) + A((∇_w B) u)`. -/
theorem covDerivEndo_comp {A B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hA : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ A x (X x)))
    (hB : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ B x (X x)))
    (x : M) (w u : TangentSpace I x) :
    covDerivEndo (fun y ↦ (A y).comp (B y)) x w u =
      covDerivEndo A x w (B x u) + A x (covDerivEndo B x w u) := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hBY : CMDiff ∞ (T% fun y ↦ B y (Y y)) := hB hY
  have hAB : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ ((A z).comp (B z)) (X z)) := fun X hX ↦ by
    simpa [LinearMap.comp_apply] using hA (hB hX)
  rw [covDerivEndo_apply hAB hYd,
    covDerivEndo_apply hA (hBY.contMDiffAt.mdifferentiableAt (by simp)),
    covDerivEndo_apply hB hYd]
  simp only [LinearMap.comp_apply, map_sub]
  abel

/-- If a smooth endomorphism `T` annihilates a smooth vector field `Y` everywhere, then
`(∇_w T)(Y x) = -T(∇_w Y)`. -/
theorem covDerivEndo_of_apply_eq_zero {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ T x (X x)))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (h0 : ∀ y, T y (Y y) = 0) (x : M) (w : TangentSpace I x) :
    covDerivEndo T x w (Y x) = -T x (leviCivitaConnection I M Y x w) := by
  rw [covDerivEndo_apply hT (hY.contMDiffAt.mdifferentiableAt (by simp)) w]
  have hfun : (fun y ↦ T y (Y y)) = 0 := funext h0
  rw [hfun, ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
    (Set.mem_univ x), zero_apply, zero_sub]

/-- Covariant differentiation preserves self-adjointness of endomorphism fields: if `T` is
symmetric for the Riemannian metric, then so is `∇_w T`. -/
theorem inner_covDerivEndo_symm {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ T x (X x)))
    (hsym : ∀ z u v, inner ℝ (T z u) v = inner ℝ u (T z v))
    (x : M) (w u v : TangentSpace I x) :
    inner ℝ (covDerivEndo T x w u) v = inner ℝ u (covDerivEndo T x w v) := by
  obtain ⟨X, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := hU.contMDiffAt.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
  have hTUd : MDiffAt (T% fun y ↦ T y (U y)) x := (hT hU).contMDiffAt.mdifferentiableAt (by simp)
  have hTVd : MDiffAt (T% fun y ↦ T y (V y)) x := (hT hV).contMDiffAt.mdifferentiableAt (by simp)
  rw [covDerivEndo_apply hT hUd, covDerivEndo_apply hT hVd]
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h1 := hmc.mvfderiv_inner_eq X hTUd hVd
  have h2 := hmc.mvfderiv_inner_eq X hUd hTVd
  have hfun : (fun y ↦ inner ℝ (T y (U y)) (V y)) = fun y ↦ inner ℝ (U y) (T y (V y)) :=
    funext fun y ↦ hsym y (U y) (V y)
  rw [hfun, h2] at h1
  dsimp only at h1
  rw [inner_sub_left, inner_sub_right]
  linarith [h1, hsym x (leviCivitaConnection I M U x (X x)) (V x),
    hsym x (U x) (leviCivitaConnection I M V x (X x))]

end EndomorphismDerivative

namespace AlmostContactMetricStructure

/-! ### Exterior Derivative `dΦ`, Wedge Form `η ∧ Φ`, Almost Kenmotsu, and Kenmotsu -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Exterior derivative `dΦ(X, Y, Z)` of the fundamental `2`-form `Φ(u, v) = ⟪u, φ v⟫` on smooth
vector fields, normalized by `(1 / 3)` to match the standard alternating `3`-form convention. -/
@[expose] def extDerivPhi (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (1 / 3 : ℝ) *
    (mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
      mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
      mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
      S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
      S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
      S.fundamentalForm x (mlieBracket I Z X x) (Y x))

/-- Unfolding lemma for `AlmostContactMetricStructure.extDerivPhi`. -/
theorem extDerivPhi_def (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    S.extDerivPhi X Y Z x =
      (1 / 3 : ℝ) *
        (mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
          mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
          mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
          S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
          S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
          S.fundamentalForm x (mlieBracket I Z X x) (Y x)) := rfl

/-- Cyclic permutation invariance of `extDerivPhi`. -/
theorem extDerivPhi_cycle (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    S.extDerivPhi X Y Z x = S.extDerivPhi Y Z X x := by
  rw [extDerivPhi_def, extDerivPhi_def]; ring

/-- Skew-symmetry of `extDerivPhi` in its first two vector-field slots. -/
theorem extDerivPhi_swap_fst_snd (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    S.extDerivPhi X Y Z x = -S.extDerivPhi Y X Z x := by
  rw [extDerivPhi_def, extDerivPhi_def]
  have h1 : (fun y ↦ S.fundamentalForm y (Y y) (Z y)) =
      -(fun y ↦ S.fundamentalForm y (Z y) (Y y)) :=
    funext fun y ↦ S.fundamentalForm_swap y (Y y) (Z y)
  have h2 : (fun y ↦ S.fundamentalForm y (Z y) (X y)) =
      -(fun y ↦ S.fundamentalForm y (X y) (Z y)) :=
    funext fun y ↦ S.fundamentalForm_swap y (Z y) (X y)
  have h3 : (fun y ↦ S.fundamentalForm y (X y) (Y y)) =
      -(fun y ↦ S.fundamentalForm y (Y y) (X y)) :=
    funext fun y ↦ S.fundamentalForm_swap y (X y) (Y y)
  rw [h1, h2, h3, mvfderiv_neg, mvfderiv_neg, mvfderiv_neg, neg_apply, neg_apply, neg_apply,
    mlieBracket_swap_apply (V := X) (W := Y), mlieBracket_swap_apply (V := Y) (W := Z),
    mlieBracket_swap_apply (V := Z) (W := X)]
  simp only [fundamentalForm_def, inner_neg_left]
  rw [S.inner_φ_right x (mlieBracket I Y X x) (Z x),
    S.inner_φ_right x (mlieBracket I Z Y x) (X x),
    S.inner_φ_right x (mlieBracket I X Z x) (Y x)]
  ring

/-- The wedge `3`-form `(η ∧ Φ)(u, v, w) = (1 / 3) * (η(u) Φ(v, w) + η(v) Φ(w, u) + η(w) Φ(u, v))`
at a point `x`. -/
@[expose] def etaWedgePhi (S : AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : ℝ :=
  (1 / 3 : ℝ) *
    (S.η x u * S.fundamentalForm x v w + S.η x v * S.fundamentalForm x w u +
      S.η x w * S.fundamentalForm x u v)

/-- Unfolding lemma for `AlmostContactMetricStructure.etaWedgePhi`. -/
theorem etaWedgePhi_def (S : AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    S.etaWedgePhi x u v w =
      (1 / 3 : ℝ) *
        (S.η x u * S.fundamentalForm x v w + S.η x v * S.fundamentalForm x w u +
          S.η x w * S.fundamentalForm x u v) := rfl

/-- Cyclic permutation invariance of `etaWedgePhi`. -/
theorem etaWedgePhi_cycle (S : AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    S.etaWedgePhi x u v w = S.etaWedgePhi x v w u := by
  rw [etaWedgePhi_def, etaWedgePhi_def]; ring

/-- Skew-symmetry of `etaWedgePhi` in its first two slots. -/
theorem etaWedgePhi_swap_fst_snd (S : AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    S.etaWedgePhi x u v w = -S.etaWedgePhi x v u w := by
  rw [etaWedgePhi_def, etaWedgePhi_def, S.fundamentalForm_swap x v w,
    S.fundamentalForm_swap x w u, S.fundamentalForm_swap x u v]
  ring

/-- Evaluation of `η ∧ Φ` with `ξ` in the first slot: `(η ∧ Φ)(ξ, v, w) = (1 / 3) * Φ(v, w)`. -/
@[simp, grind =]
theorem etaWedgePhi_ξ_fst (S : AlmostContactMetricStructure I M) (x : M)
    (v w : TangentSpace I x) :
    S.etaWedgePhi x (S.ξ x) v w = (1 / 3 : ℝ) * S.fundamentalForm x v w := by
  rw [etaWedgePhi_def, S.η_ξ, S.fundamentalForm_ξ_left, S.fundamentalForm_ξ_right]
  ring

/-- An almost contact metric manifold is *almost Kenmotsu* if `dη = 0` and `dΦ = 2 η ∧ Φ` on all
smooth vector fields. -/
@[expose] def IsAlmostKenmotsu (S : AlmostContactMetricStructure I M) : Prop :=
  (∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
    S.extDerivEta X Y x = 0) ∧
  (∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
    S.extDerivPhi X Y Z x = 2 * S.etaWedgePhi x (X x) (Y x) (Z x))

/-- Unfolding lemma for `AlmostContactMetricStructure.IsAlmostKenmotsu`. -/
theorem isAlmostKenmotsu_def (S : AlmostContactMetricStructure I M) :
    S.IsAlmostKenmotsu ↔
      (∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.extDerivEta X Y x = 0) ∧
      (∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
        S.extDerivPhi X Y Z x = 2 * S.etaWedgePhi x (X x) (Y x) (Z x)) := Iff.rfl

/-- Characterization of `IsAlmostKenmotsu`. -/
@[grind =]
theorem isAlmostKenmotsu_iff (S : AlmostContactMetricStructure I M) :
    S.IsAlmostKenmotsu ↔
      (∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.extDerivEta X Y x = 0) ∧
      (∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
        S.extDerivPhi X Y Z x = 2 * S.etaWedgePhi x (X x) (Y x) (Z x)) := Iff.rfl

/-- A *Kenmotsu manifold* is a normal almost Kenmotsu manifold. -/
@[expose] def IsKenmotsu (S : AlmostContactMetricStructure I M) : Prop :=
  S.IsAlmostKenmotsu ∧ S.IsNormal

/-- Unfolding lemma for `AlmostContactMetricStructure.IsKenmotsu`. -/
theorem isKenmotsu_def (S : AlmostContactMetricStructure I M) :
    S.IsKenmotsu ↔ S.IsAlmostKenmotsu ∧ S.IsNormal := Iff.rfl

/-- Characterization of `IsKenmotsu` as normal almost Kenmotsu structures. -/
@[grind =]
theorem isKenmotsu_iff (S : AlmostContactMetricStructure I M) :
    S.IsKenmotsu ↔ S.IsAlmostKenmotsu ∧ S.IsNormal := Iff.rfl

end Definitions

/-! ### Covariant-Derivative Formulas for `dΦ` and Blair's Koszul Identity -/

section KoszulAndKenmotsu

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem leviCivita_torsion_free {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    leviCivitaConnection I M V y (U y) - leviCivitaConnection I M U y (V y) =
      mlieBracket I U V y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hU hV

/-- Torsion-free covariant-derivative expression for `dΦ(X, Y, Z)`:
`dΦ(X, Y, Z) = (1 / 3) * (⟪Y, (∇_X φ) Z⟫ + ⟪Z, (∇_Y φ) X⟫ + ⟪X, (∇_Z φ) Y⟫)`. -/
theorem extDerivPhi_eq_covDerivPhi (S : AlmostContactMetricStructure I M)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.extDerivPhi X Y Z x =
      (1 / 3 : ℝ) *
        (inner ℝ (Y x) (S.covDerivPhi X Z x) +
          inner ℝ (Z x) (S.covDerivPhi Y X x) +
          inner ℝ (X x) (S.covDerivPhi Z Y x)) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hφXd := S.mdifferentiableAt_φ_apply hX x
  have hφYd := S.mdifferentiableAt_φ_apply hY x
  have hφZd := S.mdifferentiableAt_φ_apply hZ x
  have h1 := hmc.mvfderiv_inner_eq X hYd hφZd
  have h2 := hmc.mvfderiv_inner_eq Y hZd hφXd
  have h3 := hmc.mvfderiv_inner_eq Z hXd hφYd
  rw [extDerivPhi_def]
  simp only [fundamentalForm_def] at h1 h2 h3 ⊢
  rw [h1, h2, h3, ← leviCivita_torsion_free hXd hYd, ← leviCivita_torsion_free hYd hZd,
    ← leviCivita_torsion_free hZd hXd, covDerivPhi_def, covDerivPhi_def, covDerivPhi_def]
  simp only [inner_sub_left, inner_sub_right]
  rw [S.inner_φ_right x (leviCivitaConnection I M X x (Y x)) (Z x),
    S.inner_φ_right x (leviCivitaConnection I M Y x (Z x)) (X x),
    S.inner_φ_right x (leviCivitaConnection I M Z x (X x)) (Y x),
    real_inner_comm (S.φ x (leviCivitaConnection I M X x (Y x))) (Z x),
    real_inner_comm (S.φ x (leviCivitaConnection I M Y x (Z x))) (X x),
    real_inner_comm (S.φ x (leviCivitaConnection I M Z x (X x))) (Y x)]
  ring

/-- Blair's Koszul identity expressing `2 ⟪(∇_X φ) Y, Z⟫` in terms of `dΦ`, `N^(1)`, `N^(2)`,
and `2 dη`. -/
theorem two_mul_inner_covDerivPhi (S : AlmostContactMetricStructure I M)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * inner ℝ (S.covDerivPhi X Y x) (Z x) =
      3 * S.extDerivPhi X (fun y ↦ S.φ y (Y y)) (fun y ↦ S.φ y (Z y)) x -
        3 * S.extDerivPhi X Y Z x +
        inner ℝ (S.normalityTensor Y Z x) (S.φ x (X x)) +
        S.nijenhuisTwo Y Z x * S.η x (X x) +
        S.twoDEta (fun y ↦ S.φ y (Y y)) X x * S.η x (Z x) -
        S.twoDEta (fun y ↦ S.φ y (Z y)) X x * S.η x (Y x) := by
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hηXd := S.mdifferentiableAt_η_apply hX x
  have hηYd := S.mdifferentiableAt_η_apply hY x
  have hηZd := S.mdifferentiableAt_η_apply hZ x
  have hcov_lhs : 2 * inner ℝ (S.covDerivPhi X Y x) (Z x) =
      TauCeti.Manifold.koszul I X (fun y ↦ S.φ y (Y y)) Z x +
        TauCeti.Manifold.koszul I X Y (fun y ↦ S.φ y (Z y)) x := by
    rw [covDerivPhi_def, inner_sub_left, S.inner_φ_left, sub_neg_eq_add, mul_add,
      two_inner_leviCivitaConnection_eq_koszul (hmd hX) (S.mdifferentiableAt_φ_apply hY x) (hmd hZ),
      two_inner_leviCivitaConnection_eq_koszul (hmd hX) (hmd hY) (S.mdifferentiableAt_φ_apply hZ x)]
  have hΦ_φY_φZ : (fun y ↦ S.fundamentalForm y (S.φ y (Y y)) (S.φ y (Z y))) =
      fun y ↦ S.fundamentalForm y (Y y) (Z y) :=
    funext fun y ↦ S.fundamentalForm_φ_φ y (Y y) (Z y)
  have hΦ_φZ_X : (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) =
      (fun y ↦ inner ℝ (Z y) (X y)) - (fun y ↦ S.η y (Z y)) * (fun y ↦ S.η y (X y)) :=
    funext fun y ↦ by rw [fundamentalForm_def, S.inner_φ_φ']; rfl
  have hΦ_X_φY : (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) =
      -(fun y ↦ inner ℝ (X y) (Y y)) + (fun y ↦ S.η y (X y)) * (fun y ↦ S.η y (Y y)) :=
    funext fun y ↦ by
      rw [fundamentalForm_def, S.φ_apply_φ, inner_add_right, inner_neg_right,
        real_inner_smul_right, S.inner_ξ_right]
      simp [mul_comm]
  have hd_φZ_X : mvfderiv I (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) x (S.φ x (Y x)) =
      mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (S.φ x (Y x)) -
        S.η x (Z x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Y x)) -
        S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Z y)) x (S.φ x (Y x)) := by
    have hiZX := MDifferentiableAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) (hmd hZ) (hmd hX)
    rw [hΦ_φZ_X, mvfderiv_sub hiZX (hηZd.mul hηXd), mvfderiv_mul hηZd hηXd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have hd_X_φY : mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) x (S.φ x (Z x)) =
      -mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (S.φ x (Z x)) +
        S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (S.φ x (Z x)) +
        S.η x (Y x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Z x)) := by
    have hiXY := MDifferentiableAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) (hmd hX) (hmd hY)
    rw [hΦ_X_φY, mvfderiv_add hiXY.neg (hηXd.mul hηYd), mvfderiv_neg, mvfderiv_mul hηXd hηYd]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  have hK : ∀ (U V : Π y : M, TangentSpace I y),
      (fun y ↦ inner ℝ (S.φ y (U y)) (V y)) = -(fun y ↦ S.fundamentalForm y (U y) (V y)) :=
    fun U V ↦ funext fun y ↦ by rw [Pi.neg_apply, fundamentalForm_def, S.inner_φ_left]
  have hdecomp : ∀ w : TangentSpace I x,
      inner ℝ w (X x) = inner ℝ (S.φ x w) (S.φ x (X x)) + S.η x w * S.η x (X x) := fun w ↦ by
    rw [S.inner_φ_φ']; ring
  have hηφ0 : ∀ (U : Π y : M, TangentSpace I y),
      (fun y ↦ S.η y (S.φ y (U y))) = fun _ ↦ (0 : ℝ) := fun U ↦ funext fun y ↦ S.η_φ y (U y)
  rw [hcov_lhs, TauCeti.Manifold.koszul_apply, TauCeti.Manifold.koszul_apply,
    hK Y Z, hK Z X, mvfderiv_neg, mvfderiv_neg, extDerivPhi_def, extDerivPhi_def, hΦ_φY_φZ,
    hd_φZ_X, hd_X_φY, normalityTensor_def, nijenhuisTorsion_def, nijenhuisTwo_def, twoDEta_def,
    twoDEta_def, twoDEta_def, hηφ0 Y, hηφ0 Z, mvfderiv_const, zero_apply]
  simp only [neg_apply, fundamentalForm_def, S.φ_apply_φ, inner_add_right, inner_neg_right,
    real_inner_smul_right, inner_add_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_right,
    S.inner_ξ_left, S.η_φ, hdecomp (mlieBracket I (fun y ↦ S.φ y (Y y)) Z x),
    hdecomp (mlieBracket I Y (fun y ↦ S.φ y (Z y)) x)]
  rw [mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := Y),
    S.inner_φ_right x (mlieBracket I X Z x) (Y x),
    S.inner_φ_right x (-mlieBracket I X Z x) (Y x)]
  simp only [inner_neg_left, map_neg, neg_neg]; ring

namespace IsAlmostKenmotsu

variable {S : AlmostContactMetricStructure I M}

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an almost Kenmotsu manifold, `dη = 0` on smooth vector fields. -/
theorem extDerivEta_eq_zero (h : S.IsAlmostKenmotsu) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.extDerivEta X Y x = 0 := h.1 hX hY x

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an almost Kenmotsu manifold, `2 dη = 0` on smooth vector fields. -/
theorem twoDEta_eq_zero (h : S.IsAlmostKenmotsu) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.twoDEta X Y x = 0 := by
  rw [← S.two_mul_extDerivEta, h.extDerivEta_eq_zero hX hY x, mul_zero]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an almost Kenmotsu manifold, `dΦ = 2 η ∧ Φ` on smooth vector fields. -/
theorem extDerivPhi_eq (h : S.IsAlmostKenmotsu) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.extDerivPhi X Y Z x = 2 * S.etaWedgePhi x (X x) (Y x) (Z x) := h.2 hX hY hZ x

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an almost Kenmotsu manifold, the Nijenhuis tensor `N^(2)` vanishes identically because
`dη = 0`. -/
theorem nijenhuisTwo_eq_zero (h : S.IsAlmostKenmotsu) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.nijenhuisTwo X Y x = 0 := by
  have h1 := h.twoDEta_eq_zero (S.contMDiff_φ_apply hX) hY x
  have h2 := h.twoDEta_eq_zero (S.contMDiff_φ_apply hY) hX x
  have hηφ : ∀ U : Π y : M, TangentSpace I y,
      (fun y ↦ S.η y ((S.toAlmostContact y).φ (U y))) = fun _ ↦ (0 : ℝ) :=
    fun U ↦ funext fun y ↦ S.η_φ y (U y)
  rw [twoDEta_def, hηφ X, mvfderiv_const, zero_apply, sub_zero] at h1
  rw [twoDEta_def, hηφ Y, mvfderiv_const, zero_apply, sub_zero] at h2
  have h1' : (d% fun y ↦ S.η y (Y y)) x (S.φ x (X x)) -
      S.η x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) = 0 := h1
  have h2' : (d% fun y ↦ S.η y (X y)) x (S.φ x (Y x)) -
      S.η x (mlieBracket I (fun y ↦ S.φ y (Y y)) X x) = 0 := h2
  rw [nijenhuisTwo_def]
  linarith

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an almost Kenmotsu manifold, the Nijenhuis tensor `N^(4)` vanishes identically because
`dη = 0`. -/
theorem nijenhuisFour_eq_zero (h : S.IsAlmostKenmotsu) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (x : M) :
    S.nijenhuisFour X x = 0 := by
  have h1 := h.twoDEta_eq_zero S.contMDiff_ξ hX x
  have hηξ : (fun y ↦ S.η y (S.toAlmostContact y).ξ) = fun _ ↦ (1 : ℝ) := funext S.η_ξ
  rw [twoDEta_def, hηξ, mvfderiv_const, zero_apply, sub_zero] at h1
  have h1' : (d% fun y ↦ S.η y (X y)) x (S.ξ x) - S.η x (mlieBracket I S.ξ X x) = 0 := h1
  rw [nijenhuisFour_def]
  exact h1'

/-- Dileo–Pastore's covariant-derivative identity on an almost Kenmotsu manifold:
`2 ⟪(∇_X φ) Y, Z⟫ = 2 (⟪φ X, Y⟫ η(Z) - η(Y) ⟪φ X, Z⟫) + ⟪N^(1)(Y, Z), φ X⟫`. -/
theorem two_mul_inner_covDerivPhi_eq (h : S.IsAlmostKenmotsu)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * inner ℝ (S.covDerivPhi X Y x) (Z x) =
      2 * (inner ℝ (S.φ x (X x)) (Y x) * S.η x (Z x) -
        S.η x (Y x) * inner ℝ (S.φ x (X x)) (Z x)) +
        inner ℝ (S.normalityTensor Y Z x) (S.φ x (X x)) := by
  have hφY := S.contMDiff_φ_apply hY
  have hφZ := S.contMDiff_φ_apply hZ
  have h1 : S.extDerivPhi X (fun y ↦ S.φ y (Y y)) (fun y ↦ S.φ y (Z y)) x =
      2 * S.etaWedgePhi x (X x) (S.φ x (Y x)) (S.φ x (Z x)) := h.extDerivPhi_eq hX hφY hφZ x
  have h2 := h.extDerivPhi_eq hX hY hZ x
  have h3 := h.nijenhuisTwo_eq_zero hY hZ x
  have h4 : S.twoDEta (fun y ↦ S.φ y (Y y)) X x = 0 := h.twoDEta_eq_zero hφY hX x
  have h5 : S.twoDEta (fun y ↦ S.φ y (Z y)) X x = 0 := h.twoDEta_eq_zero hφZ hX x
  rw [S.two_mul_inner_covDerivPhi hX hY hZ x, h1, h2, h3, h4, h5,
    etaWedgePhi_def, etaWedgePhi_def, S.η_φ, S.η_φ, S.fundamentalForm_φ_φ]
  simp only [fundamentalForm_def, S.inner_φ_right]
  rw [S.inner_φ_left x (Z x) (X x), real_inner_comm (Z x) (S.φ x (X x))]
  ring

/-- On an almost Kenmotsu manifold, `(∇_ξ φ) Y = 0` for every smooth vector field `Y`. -/
theorem covDerivPhi_ξ_left [T2Space M] (h : S.IsAlmostKenmotsu)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi S.ξ Y x = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have h2 := h.two_mul_inner_covDerivPhi_eq S.contMDiff_ξ hY hZ x
  change 2 * inner ℝ (S.covDerivPhi S.ξ Y x) (Z x) =
    2 * (inner ℝ (S.φ x (S.ξ x)) (Y x) * S.η x (Z x) -
      S.η x (Y x) * inner ℝ (S.φ x (S.ξ x)) (Z x)) +
      inner ℝ (S.normalityTensor Y Z x) (S.φ x (S.ξ x)) at h2
  simp only [S.φ_ξ, inner_zero_left, inner_zero_right, zero_mul, mul_zero, sub_self, add_zero] at h2
  rw [inner_zero_left]
  linarith

/-- On an almost Kenmotsu manifold, `∇ξ` is self-adjoint: `⟪∇_u ξ, v⟫ = ⟪u, ∇_v ξ⟫`. -/
theorem covDeriv_ξ_symm [T2Space M] (h : S.IsAlmostKenmotsu) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M S.ξ x u) v =
      inner ℝ u (leviCivitaConnection I M S.ξ x v) := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have h0 := h.twoDEta_eq_zero hU hV x
  rw [S.twoDEta_eq_covDerivEta hU hV x, S.covDerivEta_eq_inner_covDeriv_ξ U hV x,
    S.covDerivEta_eq_inner_covDeriv_ξ V hU x] at h0
  linarith [h0, real_inner_comm (V x) (leviCivitaConnection I M S.ξ x (U x)),
    real_inner_comm (U x) (leviCivitaConnection I M S.ξ x (V x))]

/-- On an almost Kenmotsu manifold, `∇_ξ ξ = 0`. -/
@[simp, grind =]
theorem covDeriv_ξ_ξ [T2Space M] (h : S.IsAlmostKenmotsu) (x : M) :
    leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [h.covDeriv_ξ_symm x (S.ξ x) v, S.inner_ξ_left, S.η_covDeriv_ξ, inner_zero_left]

/-- On an almost Kenmotsu manifold, `(∇_ξ η)(v) = 0` for all `v`. -/
theorem covDerivEta_ξ_left [T2Space M] (h : S.IsAlmostKenmotsu)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta S.ξ Y x = 0 := by
  rw [S.covDerivEta_eq_inner_covDeriv_ξ S.ξ hY x, h.covDeriv_ξ_ξ, inner_zero_left]

/-- On an almost Kenmotsu manifold, `∇η` is symmetric on smooth vector fields. -/
theorem covDerivEta_symm (h : S.IsAlmostKenmotsu)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = S.covDerivEta Y X x := by
  have h0 := h.twoDEta_eq_zero hX hY x
  rw [S.twoDEta_eq_covDerivEta hX hY x] at h0
  linarith

end IsAlmostKenmotsu

/-- **Kenmotsu characterization (`β`-Kenmotsu form)**: a smooth almost contact metric structure on
a Hausdorff finite-dimensional manifold is Kenmotsu (`dη = 0`, `dΦ = 2 η ∧ Φ`, `N^(1) = 0`) if and
only if it is `1`-Kenmotsu (`(∇_X φ) Y = ⟪φ X, Y⟫ ξ - η(Y) φ X`). -/
theorem isKenmotsu_iff_isBetaKenmotsu_one [T2Space M] (S : AlmostContactMetricStructure I M) :
    S.IsKenmotsu ↔ S.IsBetaKenmotsu (fun _ ↦ 1) := by
  constructor
  · rintro ⟨hAK, hN⟩
    rw [isBetaKenmotsu_iff]
    refine ⟨contMDiff_const, fun X Y hX hY x ↦ ext_inner_right ℝ fun z ↦ ?_⟩
    obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    have h2 := hAK.two_mul_inner_covDerivPhi_eq hX hY hZ x
    rw [hN hY hZ x, inner_zero_left, add_zero] at h2
    rw [one_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left, S.inner_ξ_left]
    linarith
  · intro hBK
    refine ⟨⟨fun X Y hX hY x ↦ ?_, fun X Y Z hX hY hZ x ↦ ?_⟩, hBK.isNormal⟩
    · rw [S.extDerivEta_eq_covDerivEta hX hY x, hBK.covDerivEta_eq X hY x,
        hBK.covDerivEta_eq Y hX x]
      simp only [Pi.zero_apply, neg_zero, zero_mul, zero_add, one_mul]
      rw [real_inner_comm (S.φ x (X x))]
      ring
    · rw [S.extDerivPhi_eq_covDerivPhi hX hY hZ x, hBK.covDerivPhi_eq hX hZ x,
        hBK.covDerivPhi_eq hY hX x, hBK.covDerivPhi_eq hZ hY x, etaWedgePhi_def]
      simp only [Pi.zero_apply, zero_smul, zero_add, one_smul, inner_sub_right,
        real_inner_smul_right, S.inner_ξ_right, S.inner_φ_left]
      rw [← S.fundamentalForm_def x (X x) (Z x), ← S.fundamentalForm_def x (Y x) (X x),
        ← S.fundamentalForm_def x (Z x) (Y x), S.fundamentalForm_swap x (X x) (Z x),
        S.fundamentalForm_swap x (Y x) (X x), S.fundamentalForm_swap x (Z x) (Y x)]
      ring

namespace IsKenmotsu

variable [T2Space M] {S : AlmostContactMetricStructure I M}

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] in
/-- Every Kenmotsu manifold is almost Kenmotsu. -/
theorem isAlmostKenmotsu (h : S.IsKenmotsu) : S.IsAlmostKenmotsu := h.1

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] in
/-- Every Kenmotsu manifold is normal. -/
theorem isNormal (h : S.IsKenmotsu) : S.IsNormal := h.2

/-- Every Kenmotsu manifold is `1`-Kenmotsu (`IsBetaKenmotsu 1`). -/
theorem isBetaKenmotsu_one (h : S.IsKenmotsu) : S.IsBetaKenmotsu (fun _ ↦ 1) :=
  S.isKenmotsu_iff_isBetaKenmotsu_one.mp h

/-- On a Kenmotsu manifold, `(∇_X φ) Y = ⟪φ X, Y⟫ ξ - η(Y) φ X`. -/
theorem covDerivPhi_eq (h : S.IsKenmotsu) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi X Y x =
      inner ℝ (S.φ x (X x)) (Y x) • S.ξ x - S.η x (Y x) • S.φ x (X x) := by
  simpa using h.isBetaKenmotsu_one.covDerivPhi_eq hX hY x

/-- On a Kenmotsu manifold, `∇_u ξ = u - η(u) ξ`. -/
theorem covDeriv_ξ (h : S.IsKenmotsu) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x := by
  simpa using h.isBetaKenmotsu_one.covDeriv_ξ x u

/-- On a Kenmotsu manifold, `(∇_X η)(Y) = ⟪φ X, φ Y⟫ = ⟪X, Y⟫ - η(X) η(Y)`. -/
theorem covDerivEta_eq (h : S.IsKenmotsu) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = inner ℝ (X x) (Y x) - S.η x (X x) * S.η x (Y x) := by
  rw [S.covDerivEta_eq_inner_covDeriv_ξ X hY x, h.covDeriv_ξ, inner_sub_left, real_inner_smul_left,
    S.inner_ξ_left]

end IsKenmotsu

end KoszulAndKenmotsu

/-! ### The Operators `h`, `h'`, and `l = R(·, ξ) ξ` on Almost Kenmotsu Manifolds -/

section AlmostKenmotsuOperators

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_φ_section (S : AlmostContactMetricStructure I M) :
    ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ S.φ x (X x)) :=
  fun _ hX ↦ S.contMDiff_φ_apply hX

/-- The canonical symmetric `(1, 1)`-tensor operator `h = (1 / 2) 𝓛_ξ φ` on an almost contact
metric manifold, defined pointwise by
`h(u) = (1 / 2) ((∇_ξ φ) u - ∇_{φ u} ξ + φ(∇_u ξ))`. -/
@[expose] def hOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) •
    (covDerivEndo S.φ x (S.ξ x) -
      (leviCivitaConnection I M S.ξ x).toLinearMap.comp (S.φ x) +
      (S.φ x).comp (leviCivitaConnection I M S.ξ x).toLinearMap)

omit [T2Space M] in
/-- Unfolding lemma for `AlmostContactMetricStructure.hOp`. -/
theorem hOp_def (S : AlmostContactMetricStructure I M) (x : M) :
    S.hOp x =
      (1 / 2 : ℝ) •
        (covDerivEndo S.φ x (S.ξ x) -
          (leviCivitaConnection I M S.ξ x).toLinearMap.comp (S.φ x) +
          (S.φ x).comp (leviCivitaConnection I M S.ξ x).toLinearMap) := rfl

omit [T2Space M] in
/-- Evaluation of `hOp` at a tangent vector `u`. -/
theorem hOp_apply (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.hOp x u =
      (1 / 2 : ℝ) •
        (covDerivEndo S.φ x (S.ξ x) u -
          leviCivitaConnection I M S.ξ x (S.φ x u) +
          S.φ x (leviCivitaConnection I M S.ξ x u)) := rfl

/-- Bridge to `nijenhuisThree`: on any smooth vector field `X`,
`hOp X = (1 / 2) • N^(3)(X) = (1 / 2) • (𝓛_ξ φ)(X)`. -/
theorem hOp_apply_eq_one_half_nijenhuisThree (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.hOp x (X x) = (1 / 2 : ℝ) • S.nijenhuisThree X x := by
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hφXd : MDiffAt (T% fun y ↦ S.φ y (X y)) x := S.mdifferentiableAt_φ_apply hX x
  rw [hOp_apply, covDerivEndo_apply (contMDiff_φ_section S) hXd, nijenhuisThree_def,
    ← leviCivita_torsion_free hξd hφXd, ← leviCivita_torsion_free hξd hXd]
  simp only [map_sub]
  abel

/-- Smoothness of `x ↦ S.hOp x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_hOp_apply (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.hOp x (X x)) := by
  have h1 := contMDiff_covDerivEndo_apply (contMDiff_φ_section S) S.contMDiff_ξ hX
  have h2 := (leviCivitaConnection I M).contMDiff_apply (S.contMDiff_φ_apply hX) S.contMDiff_ξ
  have h3 := S.contMDiff_φ_apply ((leviCivitaConnection I M).contMDiff_apply hX S.contMDiff_ξ)
  have h1' : CMDiff ∞ (T% fun y ↦ covDerivEndo S.φ y (S.ξ y) (X y)) := h1
  have h2' : CMDiff ∞ (T% fun y ↦ leviCivitaConnection I M S.ξ y (S.φ y (X y))) := h2
  have h3' : CMDiff ∞ (T% fun y ↦ S.φ y (leviCivitaConnection I M S.ξ y (X y))) := h3
  exact (contMDiff_const.smul_section ((h1'.sub_section h2').add_section h3')).congr fun x ↦
    congrArg (TotalSpace.mk' E x) rfl

/-- The conjugate operator `h' = h ∘ φ` (`= -φ ∘ h` on almost Kenmotsu manifolds). -/
@[expose] def hPrime (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.hOp x).comp (S.φ x)

omit [T2Space M] in
/-- Unfolding lemma for `AlmostContactMetricStructure.hPrime`. -/
theorem hPrime_def (S : AlmostContactMetricStructure I M) (x : M) :
    S.hPrime x = (S.hOp x).comp (S.φ x) := rfl

omit [T2Space M] in
/-- Evaluation of `hPrime` at a tangent vector `u`: `h'(u) = h(φ u)`. -/
theorem hPrime_apply (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.hPrime x u = S.hOp x (S.φ x u) := rfl

omit [T2Space M] in
/-- The operator `h'` always annihilates `ξ`: `h'(ξ) = 0`. -/
@[simp, grind =]
theorem hPrime_ξ (S : AlmostContactMetricStructure I M) (x : M) : S.hPrime x (S.ξ x) = 0 := by
  rw [hPrime_apply, S.φ_ξ, map_zero]

/-- Smoothness of `x ↦ S.hPrime x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_hPrime_apply (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.hPrime x (X x)) :=
  S.contMDiff_hOp_apply (S.contMDiff_φ_apply hX)

/-- The Jacobi curvature operator `l(u) = R(u, ξ) ξ` along the Reeb vector field `ξ`. -/
@[expose] def jacobiOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (((leviCivitaConnection I M).curvatureTensor x).flip (S.ξ x)).flip (S.ξ x)

/-- Unfolding lemma for `AlmostContactMetricStructure.jacobiOp`. -/
theorem jacobiOp_def (S : AlmostContactMetricStructure I M) (x : M) :
    S.jacobiOp x =
      (((leviCivitaConnection I M).curvatureTensor x).flip (S.ξ x)).flip (S.ξ x) :=
  rfl

/-- Evaluation of `jacobiOp` at a tangent vector `u`: `l(u) = R(u, ξ) ξ`. -/
theorem jacobiOp_apply (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.jacobiOp x u = (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) := rfl

/-- The Jacobi operator annihilates the Reeb field: `l(ξ) = 0`. -/
@[simp, grind =]
theorem jacobiOp_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    S.jacobiOp x (S.ξ x) = 0 := by
  rw [jacobiOp_apply, (leviCivitaConnection I M).curvatureTensor_self]
  simp

namespace IsAlmostKenmotsu

variable {S : AlmostContactMetricStructure I M}

/-- On an almost Kenmotsu manifold, `∇_ξ φ = 0` as a pointwise endomorphism derivative. -/
theorem covDerivEndo_φ_ξ (h : S.IsAlmostKenmotsu) (x : M) :
    covDerivEndo S.φ x (S.ξ x) = 0 := by
  ext u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  rw [covDerivEndo_apply (contMDiff_φ_section S) (hY.contMDiffAt.mdifferentiableAt (by simp)),
    ← covDerivPhi_def, h.covDerivPhi_ξ_left hY x]
  simp

/-- On an almost Kenmotsu manifold, `h(u) = (1 / 2) (-∇_{φ u} ξ + φ(∇_u ξ))`. -/
theorem hOp_apply_eq (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.hOp x u =
      (1 / 2 : ℝ) •
        (-leviCivitaConnection I M S.ξ x (S.φ x u) + S.φ x (leviCivitaConnection I M S.ξ x u)) := by
  rw [hOp_apply, h.covDerivEndo_φ_ξ x, LinearMap.zero_apply, zero_sub]

/-- On an almost Kenmotsu manifold, `h` annihilates `ξ`: `h(ξ) = 0`. -/
@[simp, grind =]
theorem hOp_ξ (h : S.IsAlmostKenmotsu) (x : M) : S.hOp x (S.ξ x) = 0 := by
  rw [h.hOp_apply_eq, S.φ_ξ, map_zero, h.covDeriv_ξ_ξ, map_zero, neg_zero, add_zero, smul_zero]

/-- On an almost Kenmotsu manifold, `h` is symmetric for the metric: `⟪h u, v⟫ = ⟪u, h v⟫`. -/
theorem inner_hOp_left (h : S.IsAlmostKenmotsu) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.hOp x u) v = inner ℝ u (S.hOp x v) := by
  rw [h.hOp_apply_eq x u, h.hOp_apply_eq x v, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    S.inner_φ_left x (leviCivitaConnection I M S.ξ x u) v,
    S.inner_φ_right x u (leviCivitaConnection I M S.ξ x v),
    h.covDeriv_ξ_symm x (S.φ x u) v, h.covDeriv_ξ_symm x u (S.φ x v)]
  ring

/-- Symmetry of `h` in the right slot: `⟪u, h v⟫ = ⟪h u, v⟫`. -/
theorem inner_hOp_right (h : S.IsAlmostKenmotsu) (x : M) (u v : TangentSpace I x) :
    inner ℝ u (S.hOp x v) = inner ℝ (S.hOp x u) v :=
  (h.inner_hOp_left x u v).symm

/-- On an almost Kenmotsu manifold, `η(h u) = 0`. -/
@[simp, grind =]
theorem η_hOp (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.η x (S.hOp x u) = 0 := by
  rw [← S.inner_ξ_left, h.inner_hOp_right, h.hOp_ξ, inner_zero_left]

/-- On an almost Kenmotsu manifold, `h` anticommutes with `φ`: `h(φ u) = -φ(h u)`. -/
theorem hOp_φ (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.hOp x (S.φ x u) = -S.φ x (S.hOp x u) := by
  have h1 := h.hOp_apply_eq x (S.φ x u)
  have h2 := congrArg (S.φ x) (h.hOp_apply_eq x u)
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, h.covDeriv_ξ_ξ, smul_zero, add_zero] at h1
  simp only [map_smul, map_add, map_neg, S.φ_apply_φ, S.η_covDeriv_ξ, zero_smul, add_zero] at h2
  rw [h1, h2, ← smul_neg]
  congr 1
  abel

/-- On an almost Kenmotsu manifold, `h'(u) = -φ(h u)`. -/
theorem hPrime_eq_neg_φ_hOp (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.hPrime x u = -S.φ x (S.hOp x u) := by
  rw [hPrime_apply, h.hOp_φ]

/-- On an almost Kenmotsu manifold, `φ(h u) = -h'(u)`. -/
theorem φ_hOp (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.φ x (S.hOp x u) = -S.hPrime x u := by
  rw [h.hPrime_eq_neg_φ_hOp, neg_neg]

/-- On an almost Kenmotsu manifold, `φ(h' u) = h u`. -/
theorem φ_hPrime (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.φ x (S.hPrime x u) = S.hOp x u := by
  rw [h.hPrime_eq_neg_φ_hOp, map_neg, S.φ_apply_φ, h.η_hOp, zero_smul, add_zero, neg_neg]

/-- On an almost Kenmotsu manifold, `η(h' u) = 0`. -/
@[simp, grind =]
theorem η_hPrime (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.η x (S.hPrime x u) = 0 := by
  rw [h.hPrime_eq_neg_φ_hOp, map_neg, S.η_φ, neg_zero]

/-- On an almost Kenmotsu manifold, `h'` is symmetric for the metric: `⟪h' u, v⟫ = ⟪u, h' v⟫`. -/
theorem inner_hPrime_left (h : S.IsAlmostKenmotsu) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.hPrime x u) v = inner ℝ u (S.hPrime x v) := by
  rw [h.hPrime_eq_neg_φ_hOp, inner_neg_left, S.inner_φ_left, h.inner_hOp_left, hPrime_apply,
    neg_neg]

/-- Symmetry of `h'` in the right slot. -/
theorem inner_hPrime_right (h : S.IsAlmostKenmotsu) (x : M) (u v : TangentSpace I x) :
    inner ℝ u (S.hPrime x v) = inner ℝ (S.hPrime x u) v :=
  (h.inner_hPrime_left x u v).symm

/-- On an almost Kenmotsu manifold, `h'(φ u) = -h u`. -/
theorem hPrime_φ (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.hPrime x (S.φ x u) = -S.hOp x u := by
  rw [hPrime_apply, S.φ_apply_φ, map_add, map_neg, map_smul, h.hOp_ξ, smul_zero, add_zero]

/-- On an almost Kenmotsu manifold, `h'` anticommutes with `φ`: `h'(φ u) = -φ(h' u)`. -/
theorem hPrime_φ_eq_neg_φ_hPrime (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.hPrime x (S.φ x u) = -S.φ x (S.hPrime x u) := by
  rw [h.hPrime_φ, h.φ_hPrime]

/-- On an almost Kenmotsu manifold, `(h')² = h²`. -/
theorem hPrime_sq_eq_hOp_sq (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.hPrime x (S.hPrime x u) = S.hOp x (S.hOp x u) := by
  rw [hPrime_apply, h.φ_hPrime]

/-- On an almost Kenmotsu manifold, `tr h = 0`. -/
theorem trace_hOp (h : S.IsAlmostKenmotsu) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (S.hOp x) = 0 := by
  have hcomp1 : (S.φ x).comp ((S.hOp x).comp (S.φ x)) = S.hOp x := by
    ext u
    change S.φ x (S.hOp x (S.φ x u)) = S.hOp x u
    rw [← hPrime_apply, h.φ_hPrime]
  have hcomp2 : (S.hOp x).comp ((S.φ x).comp (S.φ x)) = -S.hOp x := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
      h.hOp_ξ, smul_zero, add_zero]
  have htr : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp ((S.hOp x).comp (S.φ x))) =
      LinearMap.trace ℝ (TangentSpace I x) ((S.hOp x).comp ((S.φ x).comp (S.φ x))) := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  rw [hcomp1, hcomp2, map_neg] at htr
  linarith

/-- On an almost Kenmotsu manifold, `tr h' = 0`. -/
theorem trace_hPrime (h : S.IsAlmostKenmotsu) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (S.hPrime x) = 0 := by
  have hcomp1 : (S.φ x).comp ((S.hPrime x).comp (S.φ x)) = S.hPrime x := by
    ext u
    change S.φ x (S.hPrime x (S.φ x u)) = S.hPrime x u
    rw [h.hPrime_φ, map_neg, h.φ_hOp, neg_neg]
  have hcomp2 : (S.hPrime x).comp ((S.φ x).comp (S.φ x)) = -S.hPrime x := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
      S.hPrime_ξ, smul_zero, add_zero]
  have htr : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp ((S.hPrime x).comp (S.φ x))) =
      LinearMap.trace ℝ (TangentSpace I x) ((S.hPrime x).comp ((S.φ x).comp (S.φ x))) := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  rw [hcomp1, hcomp2, map_neg] at htr
  linarith

/-- On an almost Kenmotsu manifold, `h = 0` at `x` if and only if `h' = 0` at `x`. -/
theorem hOp_eq_zero_iff_hPrime_eq_zero (h : S.IsAlmostKenmotsu) (x : M) :
    S.hOp x = 0 ↔ S.hPrime x = 0 := by
  constructor
  · intro hz; ext u; simp [hPrime_apply, hz]
  · intro hz; ext u; rw [← h.φ_hPrime]; simp [hz]

/-- **Dileo–Pastore formula for `∇_u ξ`**: on an almost Kenmotsu manifold,
`∇_u ξ = u - η(u) ξ - φ(h u)`. -/
theorem covDeriv_ξ_eq (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x - S.φ x (S.hOp x u) := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  refine ext_inner_right ℝ fun w ↦ ?_
  have hφw_diff : ∀ v : TangentSpace I x,
      inner ℝ (leviCivitaConnection I M S.ξ x (U x)) (S.φ x v) =
        inner ℝ (U x) (S.φ x v) - inner ℝ (S.hOp x (U x)) v := by
    intro v
    obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hdPhi := h.extDerivPhi_eq S.contMDiff_ξ hU hV x
    have hξφ := h.covDerivPhi_ξ_left hV x
    change S.covDerivPhi (fun y ↦ (S.toAlmostContact y).ξ) V x = 0 at hξφ
    rw [S.extDerivPhi_eq_covDerivPhi S.contMDiff_ξ hU hV x, hξφ, inner_zero_right, zero_add]
      at hdPhi
    change (1 / 3 : ℝ) *
        (inner ℝ (V x) (S.covDerivPhi U S.ξ x) + inner ℝ (S.ξ x) (S.covDerivPhi V U x)) =
      2 * S.etaWedgePhi x (S.ξ x) (U x) (V x) at hdPhi
    rw [etaWedgePhi_ξ_fst, fundamentalForm_def] at hdPhi
    have hc1 : S.covDerivPhi U S.ξ x = -S.φ x (leviCivitaConnection I M S.ξ x (U x)) := by
      rw [covDerivPhi_def]
      have hzero : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
      rw [hzero, ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
        (Set.mem_univ x), zero_apply, zero_sub]
    have hc2 : inner ℝ (S.ξ x) (S.covDerivPhi V U x) =
        -inner ℝ (leviCivitaConnection I M S.ξ x (S.φ x (U x))) (V x) := by
      have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
      have hm := hmc.mvfderiv_inner_eq V (S.mdifferentiableAt_ξ x)
        (S.mdifferentiableAt_φ_apply hU x)
      have hzero_d : mvfderiv I (fun y ↦ inner ℝ (S.ξ y) (S.φ y (U y))) x (V x) = 0 := by
        have heq : (fun y ↦ inner ℝ (S.ξ y) (S.φ y (U y))) = fun _ ↦ (0 : ℝ) := by
          funext y; rw [S.inner_ξ_left, S.η_φ]
        rw [heq, mvfderiv_const, zero_apply]
      rw [hzero_d] at hm
      dsimp only at hm
      rw [h.covDeriv_ξ_symm x (V x) (S.φ x (U x))] at hm
      rw [covDerivPhi_def, inner_sub_right,
        S.inner_ξ_left (x := x) (u := S.φ x (leviCivitaConnection I M U x (V x))),
        S.η_φ, sub_zero]
      linarith [hm, real_inner_comm (V x) (leviCivitaConnection I M S.ξ x (S.φ x (U x)))]
    simp only [hc1, hc2, inner_neg_right, S.inner_φ_right x (V x), neg_neg] at hdPhi
    have heq_hop : inner ℝ (S.hOp x (U x)) (V x) =
        (1 / 2 : ℝ) * (-inner ℝ (leviCivitaConnection I M S.ξ x (S.φ x (U x))) (V x) +
          inner ℝ (S.φ x (leviCivitaConnection I M S.ξ x (U x))) (V x)) := by
      rw [h.hOp_apply_eq, real_inner_smul_left, inner_add_left, inner_neg_left]
    rw [S.inner_φ_left] at heq_hop
    linarith [hdPhi, heq_hop,
      real_inner_comm (S.φ x (V x)) (leviCivitaConnection I M S.ξ x (U x))]
  have hspec := hφw_diff (S.φ x w)
  rw [S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right, S.inner_ξ_right,
    S.η_covDeriv_ξ, mul_zero, add_zero, inner_add_right, inner_neg_right, real_inner_smul_right,
    S.inner_ξ_right, S.inner_φ_right x (S.hOp x (U x)) w] at hspec
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left]
  linarith

/-- On an almost Kenmotsu manifold, `∇_u ξ = u - η(u) ξ + h' u`. -/
theorem covDeriv_ξ_eq_hPrime (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x + S.hPrime x u := by
  rw [h.covDeriv_ξ_eq, h.φ_hOp]; abel

/-- On an almost Kenmotsu manifold, `(∇_X η)(Y) = ⟪X, Y⟫ - η(X) η(Y) + ⟪h' X, Y⟫`. -/
theorem covDerivEta_eq (h : S.IsAlmostKenmotsu) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x =
      inner ℝ (X x) (Y x) - S.η x (X x) * S.η x (Y x) + inner ℝ (S.hPrime x (X x)) (Y x) := by
  rw [S.covDerivEta_eq_inner_covDeriv_ξ X hY x, h.covDeriv_ξ_eq_hPrime, inner_add_left,
    inner_sub_left, real_inner_smul_left, S.inner_ξ_left]

/-- On an almost Kenmotsu manifold, `∇_u ξ = u - η(u) ξ` at `x` if and only if `h = 0` at `x`. -/
theorem covDeriv_ξ_eq_iff_hOp_eq_zero (h : S.IsAlmostKenmotsu) (x : M) :
    (∀ u : TangentSpace I x, leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x) ↔
      S.hOp x = 0 := by
  constructor
  · intro hcov
    rw [h.hOp_eq_zero_iff_hPrime_eq_zero]
    ext u
    have hu := hcov u
    rw [h.covDeriv_ξ_eq_hPrime] at hu
    change S.hPrime x u = 0
    calc
      S.hPrime x u = (u - S.η x u • S.ξ x + S.hPrime x u) - (u - S.η x u • S.ξ x) := by abel
      _ = 0 := by rw [hu, sub_self]
  · intro hz u
    rw [h.covDeriv_ξ_eq, hz, LinearMap.zero_apply, map_zero, sub_zero]

/-! ### Curvature Identities (Dileo–Pastore) on Almost Kenmotsu Manifolds -/

private theorem contMDiff_hPrime_section (S : AlmostContactMetricStructure I M) :
    ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ S.hPrime x (X x)) :=
  fun _ hX ↦ S.contMDiff_hPrime_apply hX

private theorem contMDiff_φ_comp_hOp_section (S : AlmostContactMetricStructure I M) :
    ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ ((S.φ x).comp (S.hOp x)) (X x)) :=
  fun _ hX ↦ S.contMDiff_φ_apply (S.contMDiff_hOp_apply hX)

/-- **Dileo–Pastore curvature identity (`h'` form)**: on an almost Kenmotsu manifold,
`R(u, v) ξ = η(u)(v + h' v) - η(v)(u + h' u) + (∇_u h') v - (∇_v h') u`. -/
theorem curvatureTensor_ξ_hPrime (h : S.IsAlmostKenmotsu) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x u • (v + S.hPrime x v) - S.η x v • (u + S.hPrime x u) +
        covDerivEndo S.hPrime x u v - covDerivEndo S.hPrime x v u := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hcov_cov : ∀ {U V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      cov (fun y ↦ cov S.ξ y (V y)) x (U x) =
        cov V x (U x) -
          (inner ℝ (U x) (V x) - S.η x (U x) * S.η x (V x) + inner ℝ (S.hPrime x (U x)) (V x) +
            S.η x (cov V x (U x))) • S.ξ x -
          S.η x (V x) • (U x - S.η x (U x) • S.ξ x + S.hPrime x (U x)) +
          covDerivEndo S.hPrime x (U x) (V x) +
          S.hPrime x (cov V x (U x)) := by
    intro U V hU hV
    have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
    have hηV : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (V y)) := S.contMDiff_η_apply hV
    have hηVd : MDiffAt (fun y ↦ S.η y (V y)) x := hηV.contMDiffAt.mdifferentiableAt (by simp)
    have hh'V : CMDiff ∞ (T% fun y ↦ S.hPrime y (V y)) := S.contMDiff_hPrime_apply hV
    have hh'Vd : MDiffAt (T% fun y ↦ S.hPrime y (V y)) x :=
      hh'V.contMDiffAt.mdifferentiableAt (by simp)
    have hVsub : CMDiff ∞ (T% (V - ((fun y ↦ S.η y (V y)) • S.ξ))) :=
      hV.sub_section (hηV.smul_section hξ)
    have hVsubd : MDiffAt (T% (V - ((fun y ↦ S.η y (V y)) • S.ξ))) x :=
      hVsub.contMDiffAt.mdifferentiableAt (by simp)
    have hηVξd : MDiffAt (T% ((fun y ↦ S.η y (V y)) • S.ξ)) x :=
      (hηV.smul_section hξ).contMDiffAt.mdifferentiableAt (by simp)
    have hfun : (fun y ↦ cov S.ξ y (V y)) =
        (V - ((fun y ↦ S.η y (V y)) • S.ξ)) + (fun y ↦ S.hPrime y (V y)) := by
      funext y
      exact h.covDeriv_ξ_eq_hPrime y (V y)
    have hpos : mvfderiv I (fun y ↦ S.η y (V y)) x (U x) =
        S.covDerivEta U V x + S.η x (cov V x (U x)) := by
      rw [covDerivEta_def]; ring
    rw [hfun, hcov.add hVsubd hh'Vd (Set.mem_univ x), add_apply,
      hcov.sub hVd hηVξd (Set.mem_univ x), sub_apply,
      hcov.leibniz hξd hηVd (Set.mem_univ x), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hpos, h.covDeriv_ξ_eq_hPrime x (U x),
      h.covDerivEta_eq U hV x, covDerivEndo_apply (contMDiff_hPrime_section S) hVd (U x)]
    abel
  have hbr : cov S.ξ x (mlieBracket I X Y x) =
      cov Y x (X x) - cov X x (Y x) -
        (S.η x (cov Y x (X x)) - S.η x (cov X x (Y x))) • S.ξ x +
        (S.hPrime x (cov Y x (X x)) - S.hPrime x (cov X x (Y x))) := by
    rw [h.covDeriv_ξ_eq_hPrime, ← leviCivita_torsion_free hXd hYd, map_sub, map_sub]
  rw [cov.curvatureTensor_apply x hX hY hξ, cov.curvatureOperator_apply, hcov_cov hX hY,
    hcov_cov hY hX, hbr, real_inner_comm (Y x) (X x), h.inner_hPrime_left x (Y x) (X x),
    real_inner_comm (S.hPrime x (X x)) (Y x)]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- **Dileo–Pastore curvature identity (`φ ∘ h` form)**: on an almost Kenmotsu manifold,
`R(u, v) ξ = η(u)(v - φ(h v)) - η(v)(u - φ(h u)) + (∇_v (φ ∘ h)) u - (∇_u (φ ∘ h)) v`. -/
theorem curvatureTensor_ξ (h : S.IsAlmostKenmotsu) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x u • (v - S.φ x (S.hOp x v)) - S.η x v • (u - S.φ x (S.hOp x u)) +
        covDerivEndo (fun y ↦ (S.φ y).comp (S.hOp y)) x v u -
        covDerivEndo (fun y ↦ (S.φ y).comp (S.hOp y)) x u v := by
  have heq : (fun y ↦ S.hPrime y) = fun y ↦ -((S.φ y).comp (S.hOp y)) := by
    funext y; ext w; simp [LinearMap.comp_apply, h.hPrime_eq_neg_φ_hOp]
  rw [h.curvatureTensor_ξ_hPrime x u v]
  have h1 : covDerivEndo S.hPrime x u v =
      -covDerivEndo (fun y ↦ (S.φ y).comp (S.hOp y)) x u v := by
    rw [show covDerivEndo S.hPrime x u v =
        covDerivEndo (fun y ↦ -((S.φ y).comp (S.hOp y))) x u v by simp [heq]]
    exact covDerivEndo_neg (contMDiff_φ_comp_hOp_section S) x u v
  have h2 : covDerivEndo S.hPrime x v u =
      -covDerivEndo (fun y ↦ (S.φ y).comp (S.hOp y)) x v u := by
    rw [show covDerivEndo S.hPrime x v u =
        covDerivEndo (fun y ↦ -((S.φ y).comp (S.hOp y))) x v u by simp [heq]]
    exact covDerivEndo_neg (contMDiff_φ_comp_hOp_section S) x v u
  rw [h1, h2, h.hPrime_eq_neg_φ_hOp, h.hPrime_eq_neg_φ_hOp]
  abel

/-- On an almost Kenmotsu manifold, `(∇_u h') ξ = -h' u - h'(h' u)`. -/
theorem covDerivEndo_hPrime_ξ_right (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    covDerivEndo S.hPrime x u (S.ξ x) = -S.hPrime x u - S.hPrime x (S.hPrime x u) := by
  have h0 := covDerivEndo_of_apply_eq_zero (contMDiff_hPrime_section S) S.contMDiff_ξ
    (fun y ↦ S.hPrime_ξ y) x u
  change covDerivEndo S.hPrime x u (S.ξ x) = -S.hPrime x (leviCivitaConnection I M S.ξ x u) at h0
  rw [h0, h.covDeriv_ξ_eq_hPrime, map_add, map_sub, map_smul, S.hPrime_ξ, smul_zero, sub_zero]
  abel

/-- **Jacobi operator formula (`h'` form)**: on an almost Kenmotsu manifold,
`l u = φ(φ u) - h'(h' u) - 2 • h' u - (∇_ξ h') u`. -/
theorem jacobiOp_eq_hPrime (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.jacobiOp x u =
      S.φ x (S.φ x u) - S.hPrime x (S.hPrime x u) - (2 : ℝ) • S.hPrime x u -
        covDerivEndo S.hPrime x (S.ξ x) u := by
  rw [jacobiOp_apply, h.curvatureTensor_ξ_hPrime x u (S.ξ x), S.hPrime_ξ, add_zero, S.η_ξ,
    one_smul, h.covDerivEndo_hPrime_ξ_right x u, S.φ_apply_φ]
  module

/-- **Jacobi operator formula (`h` form)**: on an almost Kenmotsu manifold,
`l u = φ(φ u) - h(h u) + 2 • φ(h u) + (∇_ξ (φ ∘ h)) u`. -/
theorem jacobiOp_eq (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.jacobiOp x u =
      S.φ x (S.φ x u) - S.hOp x (S.hOp x u) + (2 : ℝ) • S.φ x (S.hOp x u) +
        covDerivEndo (fun y ↦ (S.φ y).comp (S.hOp y)) x (S.ξ x) u := by
  have heq : (fun y ↦ S.hPrime y) = fun y ↦ -((S.φ y).comp (S.hOp y)) := by
    funext y; ext w; simp [LinearMap.comp_apply, h.hPrime_eq_neg_φ_hOp]
  have hn : covDerivEndo S.hPrime x (S.ξ x) u =
      -covDerivEndo (fun y ↦ (S.φ y).comp (S.hOp y)) x (S.ξ x) u := by
    rw [show covDerivEndo S.hPrime x (S.ξ x) u =
        covDerivEndo (fun y ↦ -((S.φ y).comp (S.hOp y))) x (S.ξ x) u by simp [heq]]
    exact covDerivEndo_neg (contMDiff_φ_comp_hOp_section S) x (S.ξ x) u
  rw [h.jacobiOp_eq_hPrime, h.hPrime_sq_eq_hOp_sq, h.hPrime_eq_neg_φ_hOp, hn]
  module

/-- On an almost Kenmotsu manifold, `∇_ξ h'` anticommutes with `φ`:
`(∇_ξ h')(φ u) = -φ((∇_ξ h') u)`. -/
theorem covDerivEndo_hPrime_ξ_φ (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    covDerivEndo S.hPrime x (S.ξ x) (S.φ x u) = -S.φ x (covDerivEndo S.hPrime x (S.ξ x) u) := by
  have hcomp : covDerivEndo (fun y ↦ (S.hPrime y).comp (S.φ y)) x (S.ξ x) u =
      covDerivEndo S.hPrime x (S.ξ x) (S.φ x u) +
        S.hPrime x (covDerivEndo S.φ x (S.ξ x) u) :=
    covDerivEndo_comp (contMDiff_hPrime_section S) (contMDiff_φ_section S) x (S.ξ x) u
  have hφh' : ∀ ⦃X : Π z : M, TangentSpace I z⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ ((S.φ z).comp (S.hPrime z)) (X z)) :=
    fun X hX ↦ (S.contMDiff_φ_apply (S.contMDiff_hPrime_apply hX)).congr fun z ↦
      congrArg (TotalSpace.mk' E z) rfl
  have hcomp2 : covDerivEndo (fun y ↦ -((S.φ y).comp (S.hPrime y))) x (S.ξ x) u =
      -(covDerivEndo S.φ x (S.ξ x) (S.hPrime x u) +
        S.φ x (covDerivEndo S.hPrime x (S.ξ x) u)) := by
    rw [covDerivEndo_neg hφh',
      covDerivEndo_comp (contMDiff_φ_section S) (contMDiff_hPrime_section S)]
  have heq : (fun y ↦ (S.hPrime y).comp (S.φ y)) = fun y ↦ -((S.φ y).comp (S.hPrime y)) := by
    funext y; ext w; simp [LinearMap.comp_apply, h.hPrime_φ_eq_neg_φ_hPrime]
  rw [heq] at hcomp
  rw [hcomp2, h.covDerivEndo_φ_ξ x, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
    zero_add, add_zero] at hcomp
  simpa [neg_eq_iff_eq_neg] using hcomp.symm

/-- On an almost Kenmotsu manifold, `η((∇_ξ h') u) = 0`. -/
@[simp, grind =]
theorem η_covDerivEndo_hPrime_ξ (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.η x (covDerivEndo S.hPrime x (S.ξ x) u) = 0 := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  rw [covDerivEndo_apply (contMDiff_hPrime_section S) (hU.contMDiffAt.mdifferentiableAt (by simp)),
    map_sub, h.η_hPrime, sub_zero]
  have hηh' : (fun y ↦ S.η y (S.hPrime y (U y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ h.η_hPrime y (U y)
  have hd : mvfderiv I (fun y ↦ S.η y (S.hPrime y (U y))) x (S.ξ x) = 0 := by
    rw [hηh', mvfderiv_const, zero_apply]
  have hce := h.covDerivEta_ξ_left (S.contMDiff_hPrime_apply hU) x
  rw [covDerivEta_def, hd, zero_sub, neg_eq_zero] at hce
  change S.η x (leviCivitaConnection I M (fun y ↦ S.hPrime y (U y)) x (S.ξ x)) = 0 at hce
  exact hce

/-- **Dileo–Pastore symmetry (`h'` form)**: on an almost Kenmotsu manifold,
`φ(l(φ u)) - l u = 2 • (h'(h' u) - φ(φ u))`. -/
theorem φ_jacobiOp_φ_sub_jacobiOp_hPrime (h : S.IsAlmostKenmotsu) (x : M)
    (u : TangentSpace I x) :
    S.φ x (S.jacobiOp x (S.φ x u)) - S.jacobiOp x u =
      (2 : ℝ) • (S.hPrime x (S.hPrime x u) - S.φ x (S.φ x u)) := by
  rw [h.jacobiOp_eq_hPrime x (S.φ x u), h.jacobiOp_eq_hPrime x u]
  simp only [map_sub, map_smul]
  have h1 : S.φ x (S.φ x (S.φ x (S.φ x u))) = -S.φ x (S.φ x u) := by
    rw [S.φ_apply_φ x (S.φ x (S.φ x u)), S.η_φ, zero_smul, add_zero]
  have h2 : S.φ x (S.hPrime x (S.hPrime x (S.φ x u))) = -S.hPrime x (S.hPrime x u) := by
    rw [h.hPrime_φ_eq_neg_φ_hPrime, map_neg, h.hPrime_φ_eq_neg_φ_hPrime, map_neg, map_neg,
      neg_neg, S.φ_apply_φ, h.η_hPrime, zero_smul, add_zero]
  have h3 : S.φ x (S.hPrime x (S.φ x u)) = S.hPrime x u := by
    rw [h.hPrime_φ_eq_neg_φ_hPrime, map_neg, S.φ_apply_φ, h.η_hPrime, zero_smul, add_zero, neg_neg]
  have h4 : S.φ x (covDerivEndo S.hPrime x (S.ξ x) (S.φ x u)) =
      covDerivEndo S.hPrime x (S.ξ x) u := by
    rw [h.covDerivEndo_hPrime_ξ_φ, map_neg, S.φ_apply_φ, h.η_covDerivEndo_hPrime_ξ,
      zero_smul, add_zero, neg_neg]
  rw [h1, h2, h3, h4]
  module

/-- **Dileo–Pastore symmetry (`h` form)**: on an almost Kenmotsu manifold,
`φ(l(φ u)) - l u = 2 • (h(h u) - φ(φ u))`. -/
theorem φ_jacobiOp_φ_sub_jacobiOp (h : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.φ x (S.jacobiOp x (S.φ x u)) - S.jacobiOp x u =
      (2 : ℝ) • (S.hOp x (S.hOp x u) - S.φ x (S.φ x u)) := by
  rw [h.φ_jacobiOp_φ_sub_jacobiOp_hPrime, h.hPrime_sq_eq_hOp_sq]

/-- On an almost Kenmotsu manifold, `Ric(ξ, ξ) = -((dim M - 1) + tr(h²))`. -/
theorem ricciTensor_ξ_ξ (h : S.IsAlmostKenmotsu) (x : M) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) =
      -((Module.finrank ℝ E : ℝ) - 1 +
        LinearMap.trace ℝ (TangentSpace I x) ((S.hOp x).comp (S.hOp x))) := by
  have hlin : (S.φ x).comp ((S.jacobiOp x).comp (S.φ x)) - S.jacobiOp x =
      (2 : ℝ) • ((S.hOp x).comp (S.hOp x) - (S.φ x).comp (S.φ x)) := by
    ext u
    exact h.φ_jacobiOp_φ_sub_jacobiOp x u
  have htr_eq := congrArg (LinearMap.trace ℝ (TangentSpace I x)) hlin
  have hφlφ : (S.jacobiOp x).comp ((S.φ x).comp (S.φ x)) = -S.jacobiOp x := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
      S.jacobiOp_ξ, smul_zero, add_zero]
  have htr1 : LinearMap.trace ℝ (TangentSpace I x)
      ((S.φ x).comp ((S.jacobiOp x).comp (S.φ x))) =
      -LinearMap.trace ℝ (TangentSpace I x) (S.jacobiOp x) := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hφlφ, map_neg]
  have hφsq : (S.φ x).comp (S.φ x) =
      -LinearMap.id + (S.η x).smulRight (S.ξ x) := by
    ext u; simp [S.φ_apply_φ]
  have htr_φsq : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (S.φ x)) =
      -((Module.finrank ℝ E : ℝ) - 1) := by
    rw [hφsq, map_add, map_neg, LinearMap.trace_id, LinearMap.trace_smulRight, S.η_ξ]
    change -(Module.finrank ℝ E : ℝ) + 1 = _
    ring
  have hric : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) =
      LinearMap.trace ℝ (TangentSpace I x) (S.jacobiOp x) := by
    rw [CovariantDerivative.ricciTensor_apply, jacobiOp_def]
  rw [map_sub, htr1, map_smul, map_sub, htr_φsq, smul_eq_mul] at htr_eq
  linarith

end IsAlmostKenmotsu

end AlmostKenmotsuOperators

end AlmostContactMetricStructure

/-! ### Non-Overlap with Contact Metric, Cosymplectic, and Trans-Sasakian Structures -/

section NonOverlapAndWitnesses

section WithoutSmoothMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem exists_nonzero_ker_η (S : AlmostContactMetricStructure I M) (x : M)
    (hdim : 1 < Module.finrank ℝ E) :
    ∃ u : TangentSpace I x, u ≠ 0 ∧ S.η x u = 0 := by
  have hrank : 1 < Module.finrank ℝ (TangentSpace I x) := hdim
  have hsum := LinearMap.finrank_range_add_finrank_ker (S.η x)
  have hrange : Module.finrank ℝ (LinearMap.range (S.η x)) ≤ 1 := by
    simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (S.η x))
  have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by omega
  have hnt : Nontrivial (LinearMap.ker (S.η x)) := Module.finrank_pos_iff.mp hker
  obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  exact ⟨u, fun h0 ↦ hne (Subtype.ext h0), LinearMap.mem_ker.mp hu⟩

/-- In dimension `> 1`, no contact metric manifold (`dη = Φ`) can be almost Kenmotsu (`dη = 0`)
at any point `x`. -/
theorem AlmostContactMetricStructure.IsContactMetric.not_isAlmostKenmotsu_at [T2Space M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : 1 < Module.finrank ℝ E) (x : M) : ¬ S.IsAlmostKenmotsu := by
  intro hAK
  obtain ⟨u, hu0, huη⟩ := exists_nonzero_ker_η S x hdim
  obtain ⟨U, hU, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h1 := hc (S.contMDiff_φ_apply hU) hU x
  have h2 := hAK.extDerivEta_eq_zero (S.contMDiff_φ_apply hU) hU x
  rw [h2, AlmostContactMetricStructure.fundamentalForm_def] at h1
  have hφφ := S.inner_φ_φ x (U x) (U x)
  change inner ℝ (S.φ x (U x)) (S.φ x (U x)) = inner ℝ (U x) (U x) - S.η x (U x) * S.η x (U x)
    at hφφ
  change 0 = inner ℝ (S.φ x (U x)) (S.φ x (U x)) at h1
  rw [hφφ, hUx, huη, mul_zero, sub_zero] at h1
  exact hu0 (inner_self_eq_zero.mp h1.symm)

/-- In dimension `> 1`, no contact metric manifold (`dη = Φ`) can be almost Kenmotsu (`dη = 0`). -/
theorem AlmostContactMetricStructure.IsContactMetric.not_isAlmostKenmotsu [Nonempty M] [T2Space M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : 1 < Module.finrank ℝ E) : ¬ S.IsAlmostKenmotsu :=
  hc.not_isAlmostKenmotsu_at hdim (Classical.arbitrary M)

end WithoutSmoothMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In dimension `> 1`, every trans-Sasakian almost Kenmotsu manifold has structure functions
`α = 0` and `β = 1` (and is therefore Kenmotsu). -/
theorem AlmostContactMetricStructure.IsTransSasakian.eq_zero_one_of_isAlmostKenmotsu
    [T2Space M] {S : AlmostContactMetricStructure I M} {α β : M → ℝ}
    (hTS : S.IsTransSasakian α β) (hAK : S.IsAlmostKenmotsu) (hdim : 1 < Module.finrank ℝ E)
    (x : M) : α x = 0 ∧ β x = 1 := by
  obtain ⟨u, hu0, huη⟩ := exists_nonzero_ker_η S x hdim
  obtain ⟨U, hU, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hφU : CMDiff ∞ (T% fun y ↦ S.φ y (U y)) := S.contMDiff_φ_apply hU
  have hskew_φ : inner ℝ u (S.φ x u) = 0 := by
    have h1 : inner ℝ (S.φ x u) u = -inner ℝ u (S.φ x u) := S.inner_φ_left x u u
    rw [real_inner_comm] at h1
    linarith
  have hskew_φ' : inner ℝ (S.φ x u) u = 0 := by
    rw [real_inner_comm]
    exact hskew_φ
  have hφφ : inner ℝ (S.φ x u) (S.φ x u) = inner ℝ u u := by
    have h1 := S.inner_φ_φ x u u
    change inner ℝ (S.φ x u) (S.φ x u) = inner ℝ u u - S.η x u * S.η x u at h1
    rw [h1, huη, mul_zero, sub_zero]
  have h2d := hAK.twoDEta_eq_zero hU hφU x
  rw [S.twoDEta_eq_covDerivEta hU hφU x, hTS.covDerivEta_eq U hφU x,
    hTS.covDerivEta_eq (fun y ↦ S.φ y (U y)) hU x, S.φ_apply_φ, hUx, huη, zero_smul,
    add_zero] at h2d
  simp only [inner_neg_left, inner_neg_right, hskew_φ, hskew_φ', neg_zero, hφφ, mul_zero,
    add_zero] at h2d
  have hu2 : inner ℝ u u ≠ 0 := fun hz ↦ hu0 (inner_self_eq_zero.mp hz)
  have hα : α x = 0 := by
    have hmul : α x * inner ℝ u u = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hu2
  have hBK1 : S.IsBetaKenmotsu (fun _ ↦ 1) :=
    (S.isKenmotsu_iff_isBetaKenmotsu_one).mp ⟨hAK, hTS.isNormal⟩
  have h1 := hTS.covDeriv_ξ x u
  have h2 := hBK1.covDeriv_ξ x u
  rw [hα, neg_zero, zero_smul, zero_add, huη, zero_smul, sub_zero] at h1
  rw [Pi.zero_apply, neg_zero, zero_smul, zero_add, huη, zero_smul, sub_zero, one_smul] at h2
  have hsm : (β x - 1) • u = 0 := by
    have hu_eq : β x • u = u := h1.symm.trans h2
    rw [sub_smul, one_smul, hu_eq, sub_self]
  have hβ : β x = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_right hu0)
  exact ⟨hα, hβ⟩

/-- In dimension `> 1`, no cosymplectic manifold (`∇φ = 0`) can be almost Kenmotsu. -/
theorem AlmostContactMetricStructure.IsCosymplectic.not_isAlmostKenmotsu [Nonempty M] [T2Space M]
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    (hdim : 1 < Module.finrank ℝ E) : ¬ S.IsAlmostKenmotsu := by
  intro hAK
  obtain ⟨x⟩ := ‹Nonempty M›
  have hβ := (hcos.eq_zero_one_of_isAlmostKenmotsu hAK hdim x).2
  change (0 : ℝ) = 1 at hβ
  norm_num at hβ

/-- In dimension `> 1`, no `α`-Sasakian manifold with `α ≠ 0` can be almost Kenmotsu. -/
theorem AlmostContactMetricStructure.IsAlphaSasakian.not_isAlmostKenmotsu [T2Space M]
    {S : AlmostContactMetricStructure I M} {α : M → ℝ} (hαS : S.IsAlphaSasakian α)
    (hdim : 1 < Module.finrank ℝ E) (hne : ∃ x : M, α x ≠ 0) : ¬ S.IsAlmostKenmotsu := by
  intro hAK
  obtain ⟨x, hx⟩ := hne
  exact hx (hαS.eq_zero_one_of_isAlmostKenmotsu hAK hdim x).1

/-- Negative witness: the flat cosymplectic structure on `ℝ³` is not almost Kenmotsu. -/
theorem not_isAlmostKenmotsu_standardCosymplecticR3 :
    ¬ standardCosymplecticR3.IsAlmostKenmotsu :=
  isCosymplectic_standardCosymplecticR3.not_isAlmostKenmotsu (by simp)

/-- Negative witness: the standard Sasakian structure on every sphere `S²ⁿ⁺³` (`n ≥ 0`, dimension
`≥ 3`) is not almost Kenmotsu. -/
theorem not_isAlmostKenmotsu_stdSphereSasakianStructure (n : ℕ) :
    ¬ (stdSphereSasakianStructure (n + 1)).IsAlmostKenmotsu :=
  (isContactMetric_stdSphereSasakianStructure (n + 1)).not_isAlmostKenmotsu_at (by
    change 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (n + 1) + 1)))
    simp) ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Negative witness: the left-invariant `(1/2)`-Sasakian structure on Thurston's Heisenberg group
`Nil` (`dim = 3`) is not almost Kenmotsu. -/
theorem not_isAlmostKenmotsu_nilSasakianStructure :
    ¬ nilSasakianStructure.IsAlmostKenmotsu :=
  isAlphaSasakian_nilSasakianStructure.not_isAlmostKenmotsu
    (by simp) ⟨1, by norm_num⟩

end NonOverlapAndWitnesses

end TauCeti.Manifold
