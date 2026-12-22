module

public import PaperLib.Geometry.Contact.CompatibleMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Riemannian.Nil.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth Almost Contact Metric and Trans-Sasakian Structures

Smooth almost contact metric structures `(φ, ξ, η, g)` on Riemannian manifolds, adapted
`φ`-orthonormal frames in dimension `3`, the cone almost complex structure `J` on `M × ℝ`, the
normality tensor `N^(1) = [φ, φ] + 2 dη ⊗ ξ`, trans-Sasakian manifolds of type `(α, β)` with
their cosymplectic, `α`-Sasakian, and `β`-Kenmotsu subclasses, and witnesses on `ℝ³` and `Nil`.

## Main declarations
- `TauCeti.Manifold.AlmostContactMetricStructure`: smooth metric-compatible `(φ, ξ, η)`.
- `TauCeti.Manifold.AlmostContactMetricStructure.exists_phiOrthonormalBasis`: adapted `3D` frame.
- `TauCeti.Manifold.AlmostContactMetricStructure.coneEndo`, `coneAlmostComplex`,
  `nijenhuisTorsion`, `twoDEta`, `normalityTensor`, `IsNormal`: cone structure and normality.
- `TauCeti.Manifold.AlmostContactMetricStructure.covDerivPhi`, `covDerivEta`, `IsTransSasakian`,
  `IsTransSasakian.covDeriv_ξ`, `IsTransSasakian.covDerivEta_eq`, `IsTransSasakian.isNormal`,
  `IsCosymplectic`, `IsAlphaSasakian`, `IsBetaKenmotsu`: trans-Sasakian theory and subclasses.
- `TauCeti.Manifold.standardCosymplecticR3`, `TauCeti.Manifold.nilSasakianStructure`: smooth
  witnesses on `EuclideanSpace ℝ (Fin 3)` and `TauCeti.Nil`.

## References

* Sumanjit Sarkar, Santu Dey, Arindam Bhattacharyya, *Ricci solitons and certain related metrics
  on 3-dimensional trans-Sasakian manifold*, arXiv:2106.10722 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

/-! ### Smooth Almost Contact Metric Structures -/

section Definition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth almost contact metric structure `(φ, ξ, η, g)` on a Riemannian manifold `M` assigns
to each `x : M` a pointwise `TauCeti.AlmostContactStructure (TangentSpace I x)` such that `ξ` is
smooth, `φ` preserves smooth vector fields, and `⟪φ u, φ v⟫ = ⟪u, v⟫ - η u * η v`. -/
structure AlmostContactMetricStructure where
  /-- The underlying pointwise almost contact structure at each point. -/
  toAlmostContact : ∀ x : M, TauCeti.AlmostContactStructure (TangentSpace I x)
  /-- Smoothness of the characteristic (Reeb) vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toAlmostContact x).ξ)
  /-- Smoothness of the `(1, 1)`-tensor field `φ`, acting on smooth vector fields. -/
  contMDiff_φ_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ (toAlmostContact x).φ (X x))
  /-- Metric compatibility `⟪φ u, φ v⟫ = ⟪u, v⟫ - η u * η v`. -/
  inner_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    inner ℝ ((toAlmostContact x).φ u) ((toAlmostContact x).φ v) =
      inner ℝ u v - (toAlmostContact x).η u * (toAlmostContact x).η v

end Definition

namespace AlmostContactMetricStructure

section Pointwise

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The `(1, 1)`-tensor field `φ` of an almost contact metric structure at `x : M`. -/
@[expose] def φ (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toAlmostContact x).φ

/-- The characteristic (Reeb) vector field `ξ` of an almost contact metric structure. -/
@[expose] def ξ (S : AlmostContactMetricStructure I M) (x : M) : TangentSpace I x :=
  (S.toAlmostContact x).ξ

/-- The contact `1`-form `η` of an almost contact metric structure at `x : M`. -/
@[expose] def η (S : AlmostContactMetricStructure I M) (x : M) : Module.Dual ℝ (TangentSpace I x) :=
  (S.toAlmostContact x).η

/-- Unfolding lemma for `AlmostContactMetricStructure.φ`. -/
theorem φ_def (S : AlmostContactMetricStructure I M) (x : M) :
    S.φ x = (S.toAlmostContact x).φ := rfl

/-- Unfolding lemma for `AlmostContactMetricStructure.ξ`. -/
theorem ξ_def (S : AlmostContactMetricStructure I M) (x : M) :
    S.ξ x = (S.toAlmostContact x).ξ := rfl

/-- Unfolding lemma for `AlmostContactMetricStructure.η`. -/
theorem η_def (S : AlmostContactMetricStructure I M) (x : M) :
    S.η x = (S.toAlmostContact x).η := rfl

/-- Two almost contact metric structures with the same pointwise `(φ, ξ, η)` are equal. -/
@[ext]
theorem ext {S₁ S₂ : AlmostContactMetricStructure I M}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  funext x; exact TauCeti.AlmostContactStructure.ext (hφ x) (hξ x) (hη x)

/-- Defining almost contact identity `φ (φ u) = -u + η u • ξ`. -/
@[simp, grind =]
theorem φ_apply_φ (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + S.η x u • S.ξ x := (S.toAlmostContact x).φ_apply_φ u

/-- Normalization `η ξ = 1`. -/
@[simp, grind =]
theorem η_ξ (S : AlmostContactMetricStructure I M) (x : M) : S.η x (S.ξ x) = 1 :=
  (S.toAlmostContact x).η_ξ

/-- Metric compatibility `⟪φ u, φ v⟫ = ⟪u, v⟫ - η u * η v`. -/
theorem inner_φ_φ' (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) (S.φ x v) = inner ℝ u v - S.η x u * S.η x v := S.inner_φ_φ x u v

/-- The endomorphism `φ` annihilates the characteristic vector `ξ`. -/
@[simp, grind =]
theorem φ_ξ (S : AlmostContactMetricStructure I M) (x : M) : S.φ x (S.ξ x) = 0 :=
  (S.toAlmostContact x).φ_ξ

/-- The `1`-form `η` annihilates the image of `φ`. -/
@[simp, grind =]
theorem η_φ (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.η x (S.φ x u) = 0 := (S.toAlmostContact x).η_φ u

/-- Metric duality `⟪u, ξ⟫ = η u`. -/
@[simp, grind =]
theorem inner_ξ_right (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    inner ℝ u (S.ξ x) = S.η x u := by
  have h := S.inner_φ_φ' x u (S.ξ x)
  rw [S.φ_ξ, inner_zero_right, S.η_ξ, mul_one] at h; linarith

/-- Metric duality `⟪ξ, u⟫ = η u`. -/
@[simp, grind =]
theorem inner_ξ_left (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    inner ℝ (S.ξ x) u = S.η x u := by rw [real_inner_comm, S.inner_ξ_right]

/-- The characteristic vector `ξ` has unit squared length `⟪ξ, ξ⟫ = 1`. -/
@[grind =]
theorem inner_ξ_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    inner ℝ (S.ξ x) (S.ξ x) = 1 := by rw [S.inner_ξ_right, S.η_ξ]

/-- The characteristic vector `ξ` is a unit vector `‖ξ‖ = 1`. -/
@[simp, grind =]
theorem norm_ξ (S : AlmostContactMetricStructure I M) (x : M) : ‖S.ξ x‖ = 1 := by
  have h : ‖S.ξ x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, S.inner_ξ_ξ]
  nlinarith [norm_nonneg (S.ξ x)]

/-- Skew-adjointness of `φ`: `⟪φ u, v⟫ = -⟪u, φ v⟫`. -/
theorem inner_φ_left (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) v = -inner ℝ u (S.φ x v) := by
  have h := S.inner_φ_φ' x u (S.φ x v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, sub_zero, inner_add_right, inner_neg_right,
    inner_smul_right, S.inner_ξ_right, S.η_φ, mul_zero, add_zero] at h
  linarith

/-- Skew-adjointness of `φ` in the right slot: `⟪u, φ v⟫ = -⟪φ u, v⟫`. -/
theorem inner_φ_right (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    inner ℝ u (S.φ x v) = -inner ℝ (S.φ x u) v := by rw [S.inner_φ_left, neg_neg]

/-- Every vector `u` is orthogonal to `φ u`. -/
@[simp, grind =]
theorem inner_φ_self (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    inner ℝ (S.φ x u) u = 0 := by
  have h := S.inner_φ_left x u u; rw [real_inner_comm] at h ⊢; linarith

/-- Smoothness of `x ↦ η_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_η_apply [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := by
  have hfun : (fun x ↦ S.η x (X x)) = fun x ↦ inner ℝ (X x) (S.ξ x) :=
    funext fun x ↦ (S.inner_ξ_right x (X x)).symm
  rw [hfun]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX
    S.contMDiff_ξ

/-- Differentiability at `x` of the vector field `y ↦ φ_y (X y)`. -/
theorem mdifferentiableAt_φ_apply (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDifferentiableAt I I.tangent (T% fun y ↦ S.φ y (X y)) x :=
  (S.contMDiff_φ_apply hX).contMDiffAt.mdifferentiableAt (by simp)

/-- Differentiability at `x` of the scalar function `y ↦ η_y (X y)`. -/
theorem mdifferentiableAt_η_apply
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S.η y (X y)) x :=
  (S.contMDiff_η_apply hX).contMDiffAt.mdifferentiableAt (by simp)

/-- Differentiability at `x` of the Reeb vector field `ξ`. -/
theorem mdifferentiableAt_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    MDifferentiableAt I I.tangent (T% S.ξ) x :=
  S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)

/-- On a `3`-dimensional almost contact metric manifold, every tangent space admits an adapted
`φ`-orthonormal basis `{e₀, e₁, e₂}` with `e₂ = ξ`, `φ e₀ = e₁`, `φ e₁ = -e₀`, and `φ e₂ = 0`. -/
theorem exists_phiOrthonormalBasis [FiniteDimensional ℝ E]
    (S : AlmostContactMetricStructure I M) (hdim : Module.finrank ℝ E = 3) (x : M) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x),
      b 2 = S.ξ x ∧ S.φ x (b 0) = b 1 ∧ S.φ x (b 1) = -b 0 ∧ S.φ x (b 2) = 0 := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker (S.η x)) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hrange : LinearMap.range (S.η x) = ⊤ := eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩
    rw [hrange, finrank_top, Module.finrank_self, show Module.finrank ℝ (TangentSpace I x) = 3 from
      hdim] at h
    omega
  have : Nontrivial (LinearMap.ker (S.η x)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  let e₀ : TangentSpace I x := ‖u‖⁻¹ • u
  have he₀_norm : ‖e₀‖ = 1 := norm_smul_inv_norm fun h ↦ hu0 (Subtype.ext h)
  have he₀_η : S.η x e₀ = 0 := by simp [e₀, LinearMap.mem_ker.mp hu]
  let e₁ : TangentSpace I x := S.φ x e₀
  have he₁_norm : ‖e₁‖ = 1 := by
    have h : ‖e₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, S.inner_φ_φ', he₀_η, mul_zero, sub_zero,
        real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    nlinarith [norm_nonneg e₁]
  let v : Fin 3 → TangentSpace I x := ![e₀, e₁, S.ξ x]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [v, e₁, he₀_norm, he₁_norm, he₀_η, S.inner_φ_right]
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  let bas : Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
  have hbas : (bas : Fin 3 → TangentSpace I x) = v := by ext i; simp [bas]
  refine ⟨bas.toOrthonormalBasis (hbas.symm ▸ horth), ?_, ?_, ?_, ?_⟩ <;>
    simp [hbas, v, e₁, he₀_η]

/-! ### Cone Almost Complex Structure and Normality Tensor -/

/-- The cone endomorphism `J(u, t) = (φ u - t • ξ, η u)` on `T_p(M × ℝ) = T_{p.1} M × ℝ`. -/
@[expose] def coneEndo (S : AlmostContactMetricStructure I M) (p : M × ℝ) :
    (TangentSpace I p.1 × ℝ) →ₗ[ℝ] (TangentSpace I p.1 × ℝ) where
  toFun v := (S.φ p.1 v.1 - v.2 • S.ξ p.1, S.η p.1 v.1)
  map_add' v w := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel)
    (by simp)
  map_smul' c v := by ext <;> simp [smul_sub, smul_smul]

/-- Explicit formula for `AlmostContactMetricStructure.coneEndo`. -/
@[simp, grind =]
theorem coneEndo_apply (S : AlmostContactMetricStructure I M) (p : M × ℝ)
    (u : TangentSpace I p.1) (t : ℝ) :
    S.coneEndo p (u, t) = (S.φ p.1 u - t • S.ξ p.1, S.η p.1 u) := rfl

/-- The cone endomorphism squares to `-id`: `J (J v) = -v`. -/
@[simp, grind =]
theorem coneEndo_sq (S : AlmostContactMetricStructure I M) (p : M × ℝ)
    (v : TangentSpace I p.1 × ℝ) : S.coneEndo p (S.coneEndo p v) = -v := by
  rcases v with ⟨u, t⟩; ext <;> simp

/-- The pointwise almost complex structure on `T_p(M × ℝ) = T_{p.1} M × ℝ` induced by `S`. -/
@[expose] def coneAlmostComplex (S : AlmostContactMetricStructure I M) (p : M × ℝ) :
    TauCeti.AlmostComplexStructure (TangentSpace I p.1 × ℝ) where
  toLinearMap := S.coneEndo p
  square_neg := by
    ext v
    · exact congrArg Prod.fst (S.coneEndo_sq p (v, 0))
    · exact congrArg Prod.snd (S.coneEndo_sq p (v, 0))
    · exact congrArg Prod.fst (S.coneEndo_sq p (0, 1))
    · exact congrArg Prod.snd (S.coneEndo_sq p (0, 1))

/-- Unfolding lemma for `AlmostContactMetricStructure.coneAlmostComplex`. -/
theorem coneAlmostComplex_def (S : AlmostContactMetricStructure I M) (p : M × ℝ) :
    (S.coneAlmostComplex p).toLinearMap = S.coneEndo p := rfl

/-- The Nijenhuis torsion `[φ, φ](X, Y)` of the `(1, 1)`-tensor field `φ`. -/
@[expose] def nijenhuisTorsion (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
    S.φ x (S.φ x (mlieBracket I X Y x)) -
    S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
    S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x)

/-- Unfolding lemma for `AlmostContactMetricStructure.nijenhuisTorsion`. -/
theorem nijenhuisTorsion_def (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.nijenhuisTorsion X Y x =
      mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
        S.φ x (S.φ x (mlieBracket I X Y x)) -
        S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
        S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x) := rfl

/-- Twice the exterior derivative `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])`. -/
@[expose] def twoDEta (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
    mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x)

/-- Unfolding lemma for `AlmostContactMetricStructure.twoDEta`. -/
theorem twoDEta_def (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.twoDEta X Y x = mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x) := rfl

/-- The normality tensor `N^(1)(X, Y) = [φ, φ](X, Y) + 2 dη(X, Y) • ξ`. -/
@[expose] def normalityTensor (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  S.nijenhuisTorsion X Y x + S.twoDEta X Y x • S.ξ x

/-- Unfolding lemma for `AlmostContactMetricStructure.normalityTensor`. -/
theorem normalityTensor_def (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.normalityTensor X Y x = S.nijenhuisTorsion X Y x + S.twoDEta X Y x • S.ξ x := rfl

/-- An almost contact metric structure is *normal* if its normality tensor `N^(1)` vanishes on all
pairs of smooth vector fields. -/
@[expose] def IsNormal (S : AlmostContactMetricStructure I M) : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.normalityTensor X Y x = 0

/-- Unfolding lemma for `AlmostContactMetricStructure.IsNormal`. -/
theorem isNormal_def (S : AlmostContactMetricStructure I M) :
    S.IsNormal ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.normalityTensor X Y x = 0 := Iff.rfl

/-- Characterization of normality in terms of `nijenhuisTorsion` and `twoDEta`. -/
theorem isNormal_iff (S : AlmostContactMetricStructure I M) :
    S.IsNormal ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.nijenhuisTorsion X Y x + S.twoDEta X Y x • S.ξ x = 0 := Iff.rfl

end Pointwise

/-! ### Covariant Derivatives and Trans-Sasakian Structures -/

section TransSasakian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The covariant derivative `(∇_X φ)(Y) = ∇_X (φ Y) - φ (∇_X Y)` under the Levi-Civita
connection `∇`. -/
@[expose] def covDerivPhi (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) -
    S.φ x (leviCivitaConnection I M Y x (X x))

/-- Unfolding lemma for `AlmostContactMetricStructure.covDerivPhi`. -/
theorem covDerivPhi_def (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivPhi X Y x = leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) -
      S.φ x (leviCivitaConnection I M Y x (X x)) := rfl

/-- The covariant derivative `(∇_X η)(Y) = X(η Y) - η(∇_X Y)` under the Levi-Civita
connection `∇`. -/
@[expose] def covDerivEta (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - S.η x (leviCivitaConnection I M Y x (X x))

/-- Unfolding lemma for `AlmostContactMetricStructure.covDerivEta`. -/
theorem covDerivEta_def (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivEta X Y x = mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      S.η x (leviCivitaConnection I M Y x (X x)) := rfl

/-- For smooth `Y`, `(∇_X η)(Y) = ⟪∇_X ξ, Y⟫` by metric compatibility of `∇`. -/
theorem covDerivEta_eq_inner_covDeriv_ξ (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = inner ℝ (leviCivitaConnection I M S.ξ x (X x)) (Y x) := by
  have hmetric := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    X (hY.contMDiffAt.mdifferentiableAt (by simp)) (S.mdifferentiableAt_ξ x)
  dsimp only at hmetric
  have hfun : (fun y ↦ S.η y (Y y)) = fun y ↦ inner ℝ (Y y) (S.ξ y) :=
    funext fun y ↦ (S.inner_ξ_right y (Y y)).symm
  rw [covDerivEta_def, hfun, hmetric, S.inner_ξ_right, add_sub_cancel_left, real_inner_comm]

/-- Since `‖ξ‖ = 1`, `∇_u ξ` is orthogonal to `ξ`: `η(∇_u ξ) = 0`. -/
@[simp, grind =]
theorem η_covDeriv_ξ [T2Space M] (S : AlmostContactMetricStructure I M)
    (x : M) (u : TangentSpace I x) : S.η x (leviCivitaConnection I M S.ξ x u) = 0 := by
  obtain ⟨X, -, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hmetric := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    X (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_ξ x)
  dsimp only at hmetric
  have hconst : (fun y ↦ inner ℝ (S.ξ y) (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.inner_ξ_ξ
  rw [hconst, mvfderiv_const, zero_apply, hXu, S.inner_ξ_right, S.inner_ξ_left] at hmetric
  linarith

/-- Tensoriality of `covDerivPhi` under addition of smooth fields in the second argument. -/
theorem covDerivPhi_add_right (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.covDerivPhi X (Y + Z) x = S.covDerivPhi X Y x + S.covDerivPhi X Z x := by
  have hφ : (fun y ↦ S.φ y ((Y + Z) y)) = (fun y ↦ S.φ y (Y y)) + (fun y ↦ S.φ y (Z y)) :=
    funext fun y ↦ map_add (S.φ y) (Y y) (Z y)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivPhi_def, hφ,
    hcov.add (S.mdifferentiableAt_φ_apply hY x) (S.mdifferentiableAt_φ_apply hZ x) (Set.mem_univ x),
    hcov.add (hY.contMDiffAt.mdifferentiableAt (by simp))
      (hZ.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply, add_apply, map_add, covDerivPhi_def, covDerivPhi_def]
  abel

/-- Tensoriality of `covDerivPhi` under `C^∞`-function scalar multiplication in the second
argument. -/
theorem covDerivPhi_smul_right (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {f : M → ℝ} {Y : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi X (f • Y) x = f x • S.covDerivPhi X Y x := by
  have hφ : (fun y ↦ S.φ y ((f • Y) y)) = f • (fun y ↦ S.φ y (Y y)) :=
    funext fun y ↦ map_smul (S.φ y) (f y) (Y y)
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivPhi_def, hφ,
    hcov.leibniz (S.mdifferentiableAt_φ_apply hY x) hfd (Set.mem_univ x),
    hcov.leibniz (hY.contMDiffAt.mdifferentiableAt (by simp)) hfd (Set.mem_univ x),
    add_apply, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, map_smul, covDerivPhi_def, smul_sub]
  abel

private theorem leviCivita_torsion_free {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    leviCivitaConnection I M V y (U y) - leviCivitaConnection I M U y (V y) =
      mlieBracket I U V y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hU hV

/-- Torsion-free expression for the Nijenhuis torsion `[φ, φ]` in terms of `covDerivPhi`. -/
theorem nijenhuisTorsion_eq_covDerivPhi (S : AlmostContactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.nijenhuisTorsion X Y x =
      S.covDerivPhi (fun y ↦ S.φ y (X y)) Y x - S.covDerivPhi (fun y ↦ S.φ y (Y y)) X x +
        S.φ x (S.covDerivPhi Y X x) - S.φ x (S.covDerivPhi X Y x) := by
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  rw [nijenhuisTorsion_def,
    ← leviCivita_torsion_free (S.mdifferentiableAt_φ_apply hX x) (S.mdifferentiableAt_φ_apply hY x),
    ← leviCivita_torsion_free hXd hYd,
    ← leviCivita_torsion_free (S.mdifferentiableAt_φ_apply hX x) hYd,
    ← leviCivita_torsion_free hXd (S.mdifferentiableAt_φ_apply hY x),
    covDerivPhi_def, covDerivPhi_def, covDerivPhi_def, covDerivPhi_def]
  simp only [map_sub]; abel

/-- Torsion-free expression for `2 dη(X, Y)` in terms of `covDerivEta`. -/
theorem twoDEta_eq_covDerivEta (S : AlmostContactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.twoDEta X Y x = S.covDerivEta X Y x - S.covDerivEta Y X x := by
  rw [twoDEta_def, ← leviCivita_torsion_free (hX.contMDiffAt.mdifferentiableAt (by simp))
    (hY.contMDiffAt.mdifferentiableAt (by simp)), map_sub, covDerivEta_def, covDerivEta_def]
  ring

/-- A smooth almost contact metric structure `S` is *trans-Sasakian of type `(α, β)`* (Oubiña)
if `α, β : M → ℝ` are smooth and for all smooth vector fields `X, Y`,
`(∇_X φ)(Y) = α (⟪X, Y⟫ ξ - η(Y) X) + β (⟪φ X, Y⟫ ξ - η(Y) φ X)`. -/
structure IsTransSasakian (S : AlmostContactMetricStructure I M) (α β : M → ℝ) : Prop where
  /-- Smoothness of the first structure function `α`. -/
  contMDiff_α : ContMDiff I 𝓘(ℝ) ∞ α
  /-- Smoothness of the second structure function `β`. -/
  contMDiff_β : ContMDiff I 𝓘(ℝ) ∞ β
  /-- Defining covariant derivative identity for `φ`. -/
  covDerivPhi_eq : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.covDerivPhi X Y x =
        α x • (inner ℝ (X x) (Y x) • S.ξ x - S.η x (Y x) • X x) +
          β x • (inner ℝ (S.φ x (X x)) (Y x) • S.ξ x - S.η x (Y x) • S.φ x (X x))

/-- Unpacked characterization of `IsTransSasakian`: smooth structure functions `α, β` together with
the Oubiña covariant derivative identity for `φ`. -/
@[simp, grind =]
theorem isTransSasakian_iff {S : AlmostContactMetricStructure I M} {α β : M → ℝ} :
    S.IsTransSasakian α β ↔
      ContMDiff I 𝓘(ℝ) ∞ α ∧ ContMDiff I 𝓘(ℝ) ∞ β ∧
        ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
            S.covDerivPhi X Y x =
              α x • (inner ℝ (X x) (Y x) • S.ξ x - S.η x (Y x) • X x) +
                β x • (inner ℝ (S.φ x (X x)) (Y x) • S.ξ x - S.η x (Y x) • S.φ x (X x)) :=
  ⟨fun h ↦ ⟨h.contMDiff_α, h.contMDiff_β, h.covDerivPhi_eq⟩,
    fun ⟨hα, hβ, hφ⟩ ↦ ⟨hα, hβ, hφ⟩⟩

namespace IsTransSasakian

/-- On a trans-Sasakian manifold of type `(α, β)`, `∇_u ξ = -α φ u + β (u - η(u) ξ)`. -/
theorem covDeriv_ξ [T2Space M] {S : AlmostContactMetricStructure I M} {α β : M → ℝ}
    (h : S.IsTransSasakian α β) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = -α x • S.φ x u + β x • (u - S.η x u • S.ξ x) := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hφ := h.covDerivPhi_eq hX hξ x
  have hzero : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  rw [covDerivPhi_def, hzero,
    ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero (Set.mem_univ x),
    zero_apply, zero_sub, hXu, S.inner_ξ_right, S.η_ξ, one_smul, S.inner_ξ_right, S.η_φ,
    zero_smul, zero_sub] at hφ
  have hφ' : S.φ x (leviCivitaConnection I M S.ξ x u) =
      α x • (u - S.η x u • S.ξ x) + β x • S.φ x u := by
    simpa [neg_add, smul_sub, sub_eq_add_neg, add_comm] using congrArg Neg.neg hφ
  have hφ2 := congrArg (S.φ x) hφ'
  rw [S.φ_apply_φ, S.η_covDeriv_ξ, zero_smul, add_zero, map_add, map_smul, map_smul,
    map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero, S.φ_apply_φ] at hφ2
  have := congrArg Neg.neg hφ2
  rw [neg_neg] at this; rw [this]; module

/-- Inner product formula `⟪∇_u ξ, v⟫ = -α ⟪φ u, v⟫ + β ⟪φ u, φ v⟫` on a trans-Sasakian
manifold. -/
theorem inner_covDeriv_ξ [T2Space M] {S : AlmostContactMetricStructure I M} {α β : M → ℝ}
    (h : S.IsTransSasakian α β) (x : M) (u v : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M S.ξ x u) v =
      -α x * inner ℝ (S.φ x u) v + β x * inner ℝ (S.φ x u) (S.φ x v) := by
  rw [h.covDeriv_ξ x u, inner_add_left, inner_smul_left, inner_smul_left,
    inner_sub_left, inner_smul_left, S.inner_ξ_left, S.inner_φ_φ']
  simp

/-- Covariant derivative of `η` on a trans-Sasakian manifold:
`(∇_X η)(Y) = -α ⟪φ X, Y⟫ + β ⟪φ X, φ Y⟫`. -/
theorem covDerivEta_eq [T2Space M] {S : AlmostContactMetricStructure I M} {α β : M → ℝ}
    (h : S.IsTransSasakian α β) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x =
      -α x * inner ℝ (S.φ x (X x)) (Y x) + β x * inner ℝ (S.φ x (X x)) (S.φ x (Y x)) := by
  rw [S.covDerivEta_eq_inner_covDeriv_ξ X hY x, h.inner_covDeriv_ξ]

/-- Every trans-Sasakian manifold is normal (`N^(1) = 0`). -/
theorem isNormal [T2Space M] {S : AlmostContactMetricStructure I M} {α β : M → ℝ}
    (h : S.IsTransSasakian α β) : S.IsNormal := by
  intro X Y hX hY x
  have hφX : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  rw [normalityTensor_def, S.nijenhuisTorsion_eq_covDerivPhi hX hY x,
    S.twoDEta_eq_covDerivEta hX hY x, h.covDerivPhi_eq hφX hY x, h.covDerivPhi_eq hφY hX x,
    h.covDerivPhi_eq hY hX x, h.covDerivPhi_eq hX hY x,
    h.covDerivEta_eq X hY x, h.covDerivEta_eq Y hX x]
  simp only [map_add, map_smul, map_sub, S.φ_ξ, smul_zero, zero_sub]
  have hskew : inner ℝ (S.φ x (Y x)) (X x) = -inner ℝ (S.φ x (X x)) (Y x) := by
    rw [S.inner_φ_left, real_inner_comm]
  have hφ2 : inner ℝ (S.φ x (S.φ x (X x))) (Y x) = inner ℝ (S.φ x (S.φ x (Y x))) (X x) := by
    rw [S.φ_apply_φ, S.φ_apply_φ, inner_add_left, inner_neg_left, inner_smul_left,
      inner_add_left, inner_neg_left, inner_smul_left, S.inner_ξ_left, S.inner_ξ_left,
      real_inner_comm (Y x) (X x)]
    simp [mul_comm]
  rw [hskew, hφ2, real_inner_comm (S.φ x (Y x)) (S.φ x (X x))]
  module

end IsTransSasakian

/-- A *cosymplectic* manifold is a trans-Sasakian manifold of type `(0, 0)` (i.e. `∇ φ = 0`). -/
@[expose] def IsCosymplectic (S : AlmostContactMetricStructure I M) : Prop := S.IsTransSasakian 0 0

/-- Unfolding lemma for `AlmostContactMetricStructure.IsCosymplectic`. -/
theorem isCosymplectic_def (S : AlmostContactMetricStructure I M) :
    S.IsCosymplectic ↔ S.IsTransSasakian 0 0 := Iff.rfl

/-- A structure is cosymplectic iff `(∇_X φ)(Y) = 0` for all smooth vector fields `X, Y`. -/
theorem isCosymplectic_iff (S : AlmostContactMetricStructure I M) :
    S.IsCosymplectic ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.covDerivPhi X Y x = 0 :=
  ⟨fun h _ _ hX hY x ↦ by simpa using h.covDerivPhi_eq hX hY x,
   fun h ↦ ⟨contMDiff_const, contMDiff_const, fun _ _ hX hY x ↦ by simpa using h hX hY x⟩⟩

/-- An *`α`-Sasakian* manifold is a trans-Sasakian manifold of type `(α, 0)`. -/
@[expose] def IsAlphaSasakian (S : AlmostContactMetricStructure I M) (α : M → ℝ) : Prop :=
  S.IsTransSasakian α 0

/-- Unfolding lemma for `AlmostContactMetricStructure.IsAlphaSasakian`. -/
theorem isAlphaSasakian_def (S : AlmostContactMetricStructure I M) (α : M → ℝ) :
    S.IsAlphaSasakian α ↔ S.IsTransSasakian α 0 := Iff.rfl

/-- Characterization of `α`-Sasakian structures. -/
theorem isAlphaSasakian_iff (S : AlmostContactMetricStructure I M) (α : M → ℝ) :
    S.IsAlphaSasakian α ↔ ContMDiff I 𝓘(ℝ) ∞ α ∧
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x = α x • (inner ℝ (X x) (Y x) • S.ξ x - S.η x (Y x) • X x) :=
  ⟨fun h ↦ ⟨h.contMDiff_α, fun _ _ hX hY x ↦ by simpa using h.covDerivPhi_eq hX hY x⟩,
   fun ⟨hα, hφ⟩ ↦ ⟨hα, contMDiff_const, fun _ _ hX hY x ↦ by simpa using hφ hX hY x⟩⟩

/-- A *`β`-Kenmotsu* manifold is a trans-Sasakian manifold of type `(0, β)`. -/
@[expose] def IsBetaKenmotsu (S : AlmostContactMetricStructure I M) (β : M → ℝ) : Prop :=
  S.IsTransSasakian 0 β

/-- Unfolding lemma for `AlmostContactMetricStructure.IsBetaKenmotsu`. -/
theorem isBetaKenmotsu_def (S : AlmostContactMetricStructure I M) (β : M → ℝ) :
    S.IsBetaKenmotsu β ↔ S.IsTransSasakian 0 β := Iff.rfl

/-- Characterization of `β`-Kenmotsu structures. -/
theorem isBetaKenmotsu_iff (S : AlmostContactMetricStructure I M) (β : M → ℝ) :
    S.IsBetaKenmotsu β ↔ ContMDiff I 𝓘(ℝ) ∞ β ∧
      ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x =
          β x • (inner ℝ (S.φ x (X x)) (Y x) • S.ξ x - S.η x (Y x) • S.φ x (X x)) :=
  ⟨fun h ↦ ⟨h.contMDiff_β, fun _ _ hX hY x ↦ by simpa using h.covDerivPhi_eq hX hY x⟩,
   fun ⟨hβ, hφ⟩ ↦ ⟨contMDiff_const, hβ, fun _ _ hX hY x ↦ by simpa using hφ hX hY x⟩⟩

end TransSasakian

end AlmostContactMetricStructure

/-! ### Smooth-Manifold Witnesses: Flat `ℝ³` and Thurston's `Nil` -/

section FlatWitness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def flatPhiCLM : E3 →L[ℝ] E3 :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr ℝ
    ![EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1, 0]).toContinuousLinearMap

private theorem flatPhiCLM_apply (v : E3) (i : Fin 3) :
    flatPhiCLM v i = match i with | 0 => -v 1 | 1 => v 0 | 2 => 0 := by
  have hv : v = v 0 • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis 0 +
      v 1 • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis 1 +
      v 2 • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis 2 := by
    ext j; fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, flatPhiCLM, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.constr_basis]
  fin_cases i <;> simp

private theorem flatPhiCLM_sq (v : E3) :
    flatPhiCLM (flatPhiCLM v) = -v + v 2 • EuclideanSpace.single (2 : Fin 3) 1 := by
  ext i; fin_cases i <;> simp [flatPhiCLM_apply]

private theorem inner_flatPhiCLM (u v : E3) :
    inner ℝ (flatPhiCLM u) (flatPhiCLM v) = inner ℝ u v - u 2 * v 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    flatPhiCLM_apply, star_trivial]
  ring

/-- The standard flat cosymplectic almost contact metric structure on `EuclideanSpace ℝ (Fin 3)`,
with `ξ = e₂`, `η(v) = v₂`, and `φ(v₀, v₁, v₂) = (-v₁, v₀, 0)`. -/
def standardCosymplecticR3 :
    AlmostContactMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toAlmostContact _ :=
    { φ := flatPhiCLM.toLinearMap
      ξ := EuclideanSpace.single (2 : Fin 3) 1
      η := (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
      η_ξ := by change (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1; simp
      φ_apply_φ := flatPhiCLM_sq }
  contMDiff_ξ :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun _ : E3 ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).2 contDiff_const
  contMDiff_φ_apply X hX :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun x : E3 ↦ flatPhiCLM (X x))).2
      (flatPhiCLM.contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X)).1 hX))
  inner_φ_φ _ := inner_flatPhiCLM

/-- The standard flat structure on `ℝ³` is cosymplectic. -/
theorem isCosymplectic_standardCosymplecticR3 : standardCosymplecticR3.IsCosymplectic := by
  rw [AlmostContactMetricStructure.isCosymplectic_iff]
  intro X Y _ hY x
  let Y' : E3 → E3 := fun y ↦ Y y
  let u : E3 := X x
  have hY' : DifferentiableAt ℝ Y' x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := Y)).1 hY).differentiable (by simp) x
  have h1 := leviCivitaConnection_eq_fderiv_model_space (F := E3)
    (V := fun y : E3 ↦ flatPhiCLM (Y y)) (flatPhiCLM.differentiableAt.comp x hY') u
  have h2 := leviCivitaConnection_eq_fderiv_model_space (F := E3) (V := Y) hY' u
  apply (tangentSpaceCastModel 𝓘(ℝ, E3) x).injective
  rw [AlmostContactMetricStructure.covDerivPhi_def, map_sub, map_zero]
  change tangentSpaceCastModel 𝓘(ℝ, E3) x (leviCivitaConnection 𝓘(ℝ, E3) E3
      (fun y : E3 ↦ flatPhiCLM (Y y)) x ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u)) -
    flatPhiCLM (tangentSpaceCastModel 𝓘(ℝ, E3) x
      (leviCivitaConnection 𝓘(ℝ, E3) E3 Y x ((tangentSpaceCastModel 𝓘(ℝ, E3) x).symm u))) = 0
  rw [h1, h2]
  change (fderiv ℝ (flatPhiCLM ∘ Y') x) u - flatPhiCLM ((fderiv ℝ Y' x) u) = 0
  rw [fderiv_comp x flatPhiCLM.differentiableAt hY', flatPhiCLM.fderiv,
    ContinuousLinearMap.comp_apply, sub_self]

/-- The standard flat cosymplectic structure on `ℝ³` is normal. -/
theorem isNormal_standardCosymplecticR3 : standardCosymplecticR3.IsNormal :=
  isCosymplectic_standardCosymplecticR3.isNormal

/-- Negative witness: the flat cosymplectic structure on `ℝ³` is not `1`-Sasakian. -/
theorem not_isAlphaSasakian_one_standardCosymplecticR3 :
    ¬ standardCosymplecticR3.IsAlphaSasakian (fun _ ↦ 1) := by
  intro h
  have h1 := h.covDeriv_ξ (0 : E3) (EuclideanSpace.single 0 1)
  rw [isCosymplectic_standardCosymplecticR3.covDeriv_ξ (0 : E3) (EuclideanSpace.single 0 1)] at h1
  simp only [Pi.zero_apply, neg_zero, zero_smul, add_zero] at h1
  have h1' : (0 : E3) 1 = ((-1 : ℝ) • flatPhiCLM (EuclideanSpace.single 0 1)) 1 :=
    congrArg (fun v : E3 ↦ v 1) h1
  simp [flatPhiCLM_apply] at h1'

end FlatWitness

section NilWitness

private abbrev R3 := ℝ × ℝ × ℝ

private abbrev nilFrame (a : R3) : Π p : Nil, TangentSpace 𝓘(ℝ, R3) p :=
  mulInvariantVectorField (I := 𝓘(ℝ, R3)) (G := Nil) a

private theorem contMDiff_nilFrame (a : R3) :
    ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% (nilFrame a)) := by
  have : ContMDiffMul 𝓘(ℝ, R3) ∞ Nil := ⟨by
    have hpoly : ContDiff ℝ ∞ (fun r : R3 × R3 ↦
        (r.1.1 + r.2.1, r.1.2.1 + r.2.2.1, r.1.2.2 + r.2.2.2 + r.1.1 * r.2.2.1)) := by fun_prop
    have hp := (Nil.toProdDiffeomorph.contMDiff.comp contMDiff_fst).prodMk_space
      (Nil.toProdDiffeomorph.contMDiff.comp contMDiff_snd)
    have heq : (fun p : Nil × Nil ↦ p.1 * p.2) = Nil.toProdDiffeomorph.symm ∘
        (fun r : R3 × R3 ↦
          (r.1.1 + r.2.1, r.1.2.1 + r.2.2.1, r.1.2.2 + r.2.2.2 + r.1.1 * r.2.2.1)) ∘
        (fun x : Nil × Nil ↦ (Nil.toProdDiffeomorph x.1, Nil.toProdDiffeomorph x.2)) :=
      funext fun ⟨p, q⟩ ↦ by apply Nil.ext <;> simp
    rw [heq]; exact Nil.toProdDiffeomorph.symm.contMDiff.comp (hpoly.contMDiff.comp hp)⟩
  have hinv : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3) ∞ (fun p : Nil ↦ p⁻¹) := by
    have hpoly : ContDiff ℝ ∞ (fun r : R3 ↦ (-r.1, -r.2.1, -r.2.2 + r.1 * r.2.1)) := by fun_prop
    have heq : (fun p : Nil ↦ p⁻¹) = Nil.toProdDiffeomorph.symm ∘
        (fun r : R3 ↦ (-r.1, -r.2.1, -r.2.2 + r.1 * r.2.1)) ∘ Nil.toProdDiffeomorph :=
      funext fun p ↦ by apply Nil.ext <;> simp
    rw [heq]
    exact Nil.toProdDiffeomorph.symm.contMDiff.comp
      (hpoly.contMDiff.comp Nil.toProdDiffeomorph.contMDiff)
  have : LieGroup 𝓘(ℝ, R3) ∞ Nil := { contMDiff_inv := hinv }
  exact contMDiff_mulInvariantVectorField_infty (I := 𝓘(ℝ, R3)) (G := Nil) a

private theorem contMDiff_nil_inner {V : Π p : Nil, TangentSpace 𝓘(ℝ, R3) p}
    (hV : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3).tangent ∞ (T% V)) (a : R3) :
    ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ) ∞ (fun p : Nil ↦ inner ℝ (V p) (nilFrame a p)) :=
  ContMDiff.inner_bundle (IB := 𝓘(ℝ, R3)) (F := R3) (E := fun q : Nil ↦ TangentSpace 𝓘(ℝ, R3) q)
    hV (contMDiff_nilFrame a)

private def nilPhi (p : Nil) : TangentSpace 𝓘(ℝ, R3) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, R3) p where
  toFun v :=
    let u := tangentSpaceCastModel 𝓘(ℝ, R3) p v
    (tangentSpaceCastModel 𝓘(ℝ, R3) p).symm (-u.2.1, u.1, p.x * u.1)
  map_add' v w := by
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add,
      Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, trivial, by ring⟩
  map_smul' c v := by
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd,
      Prod.smul_mk, smul_eq_mul, RingHom.id_apply, Prod.mk.injEq]
    exact ⟨by ring, trivial, by ring⟩

private def nilEta (p : Nil) : Module.Dual ℝ (TangentSpace 𝓘(ℝ, R3) p) where
  toFun v :=
    (tangentSpaceCastModel 𝓘(ℝ, R3) p v).2.2 - p.x * (tangentSpaceCastModel 𝓘(ℝ, R3) p v).2.1
  map_add' v w := by simp only [map_add, Prod.snd_add, Prod.fst_add]; ring
  map_smul' c v := by
    simp only [map_smul, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring

private theorem nilPhi_frame (a : R3) (p : Nil) :
    nilPhi p (nilFrame a p) = nilFrame (-a.2.1, a.1, 0) p := by
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
  simp only [nilPhi, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply,
    nilFrame, Nil.tangentSpaceCastModel_mulInvariantVectorField, Prod.mk.injEq]
  exact ⟨trivial, trivial, by ring⟩

private theorem nilEta_frame (a : R3) (p : Nil) : nilEta p (nilFrame a p) = a.2.2 := by
  simp only [nilEta, LinearMap.coe_mk, AddHom.coe_mk, nilFrame,
    Nil.tangentSpaceCastModel_mulInvariantVectorField]; ring

private theorem nilInner_frame (a b : R3) (p : Nil) :
    inner ℝ (nilFrame a p) (nilFrame b p) = a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 := by
  rw [Nil.inner_def, Nil.tangentSpaceCastModel_mulInvariantVectorField,
    Nil.tangentSpaceCastModel_mulInvariantVectorField]; ring

private theorem nil_decomp (p : Nil) (v : TangentSpace 𝓘(ℝ, R3) p) :
    v = inner ℝ v (nilFrame (1, 0, 0) p) • nilFrame (1, 0, 0) p +
      (inner ℝ v (nilFrame (0, 1, 0) p) • nilFrame (0, 1, 0) p +
        inner ℝ v (nilFrame (0, 0, 1) p) • nilFrame (0, 0, 1) p) := by
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
  simp only [map_add, map_smul, Nil.inner_def, nilFrame,
    Nil.tangentSpaceCastModel_mulInvariantVectorField, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  exact Prod.ext (by simp) (Prod.ext (by simp) (by simp; ring))

private theorem nilPhi_eq_frame (p : Nil) (v : TangentSpace 𝓘(ℝ, R3) p) :
    nilPhi p v = (-inner ℝ v (nilFrame (0, 1, 0) p)) • nilFrame (1, 0, 0) p +
      inner ℝ v (nilFrame (1, 0, 0) p) • nilFrame (0, 1, 0) p := by
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
  simp only [nilPhi, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply,
    map_add, map_smul, Nil.inner_def, nilFrame,
    Nil.tangentSpaceCastModel_mulInvariantVectorField, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The standard left-invariant `(1/2)`-Sasakian almost contact metric structure on Thurston's
model geometry `TauCeti.Nil`, with `ξ = E₃`, `η = dz - x dy`, and `φ(E₁) = E₂`, `φ(E₂) = -E₁`,
`φ(E₃) = 0`. -/
def nilSasakianStructure : AlmostContactMetricStructure 𝓘(ℝ, ℝ × ℝ × ℝ) Nil where
  toAlmostContact p :=
    { φ := nilPhi p
      ξ := nilFrame (0, 0, 1) p
      η := nilEta p
      η_ξ := nilEta_frame (0, 0, 1) p
      φ_apply_φ v := by
        apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
        simp only [nilPhi, nilEta, nilFrame, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_neg,
          map_smul, ContinuousLinearEquiv.apply_symm_apply,
          Nil.tangentSpaceCastModel_mulInvariantVectorField, Prod.smul_mk, smul_eq_mul]
        exact Prod.ext (by simp) (Prod.ext (by simp) (by simp; ring)) }
  contMDiff_ξ := contMDiff_nilFrame (0, 0, 1)
  contMDiff_φ_apply X hX := by
    convert ((contMDiff_nil_inner hX (0, 1, 0)).neg.smul_section
      (contMDiff_nilFrame (1, 0, 0))).add_section
      ((contMDiff_nil_inner hX (1, 0, 0)).smul_section (contMDiff_nilFrame (0, 1, 0))) using 1
    exact funext fun p ↦ congrArg (TotalSpace.mk' R3 p) (nilPhi_eq_frame p (X p))
  inner_φ_φ p u v := by
    rw [Nil.inner_def, Nil.inner_def]
    simp only [nilPhi, nilEta, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearEquiv.apply_symm_apply]
    ring

private theorem nil_covDerivPhi_frame (a b : R3) (p : Nil) :
    nilSasakianStructure.covDerivPhi (nilFrame a) (nilFrame b) p =
      (1 / 2 : ℝ) •
        (inner ℝ (nilFrame a p) (nilFrame b p) • nilSasakianStructure.ξ p -
          nilSasakianStructure.η p (nilFrame b p) • nilFrame a p) := by
  have hφb : (fun q ↦ nilSasakianStructure.φ q (nilFrame b q)) = nilFrame (-b.2.1, b.1, 0) :=
    funext fun q ↦ nilPhi_frame b q
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφb,
    Nil.leviCivitaConnection_mulInvariantVectorField,
    Nil.leviCivitaConnection_mulInvariantVectorField]
  change nilFrame _ p - nilPhi p (nilFrame _ p) =
    (1 / 2 : ℝ) • (_ • nilFrame (0, 0, 1) p - nilEta p (nilFrame b p) • nilFrame a p)
  rw [nilPhi_frame, nilInner_frame, nilEta_frame]
  apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
  simp only [nilFrame, map_sub, map_smul, Nil.tangentSpaceCastModel_mulInvariantVectorField,
    Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- Thurston's model geometry `Nil` with its standard left-invariant almost contact metric
structure is trans-Sasakian of type `(1/2, 0)`. -/
theorem isTransSasakian_nilSasakianStructure :
    nilSasakianStructure.IsTransSasakian (fun _ ↦ 1 / 2) 0 := by
  refine ⟨contMDiff_const, contMDiff_const, fun X Y _ hY p ↦ ?_⟩
  let f₁ : Nil → ℝ := fun q ↦ inner ℝ (Y q) (nilFrame (1, 0, 0) q)
  let f₂ : Nil → ℝ := fun q ↦ inner ℝ (Y q) (nilFrame (0, 1, 0) q)
  let f₃ : Nil → ℝ := fun q ↦ inner ℝ (Y q) (nilFrame (0, 0, 1) q)
  have hf₁ := contMDiff_nil_inner hY (1, 0, 0)
  have hf₂ := contMDiff_nil_inner hY (0, 1, 0)
  have hf₃ := contMDiff_nil_inner hY (0, 0, 1)
  have hY_eq : Y = f₁ • nilFrame (1, 0, 0) + (f₂ • nilFrame (0, 1, 0) + f₃ • nilFrame (0, 0, 1)) :=
    funext fun q ↦ nil_decomp q (Y q)
  let a : R3 := (inner ℝ (X p) (nilFrame (1, 0, 0) p), inner ℝ (X p) (nilFrame (0, 1, 0) p),
    inner ℝ (X p) (nilFrame (0, 0, 1) p))
  have hXp : X p = nilFrame a p := by
    apply (tangentSpaceCastModel 𝓘(ℝ, R3) p).injective
    simp only [nilFrame, Nil.tangentSpaceCastModel_mulInvariantVectorField, Nil.inner_def, a]
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hcov_eq : ∀ Z : Π q : Nil, TangentSpace 𝓘(ℝ, R3) q,
      nilSasakianStructure.covDerivPhi X Z p = nilSasakianStructure.covDerivPhi (nilFrame a) Z p :=
    fun Z ↦ by simp only [AlmostContactMetricStructure.covDerivPhi_def, hXp]
  have hsmul : ∀ (f : Nil → ℝ) (V : Π q : Nil, TangentSpace 𝓘(ℝ, R3) q),
      (f • V) p = f p • V p := fun _ _ ↦ rfl
  rw [hcov_eq Y, hY_eq,
    nilSasakianStructure.covDerivPhi_add_right _ (hf₁.smul_section (contMDiff_nilFrame (1, 0, 0)))
      ((hf₂.smul_section (contMDiff_nilFrame (0, 1, 0))).add_section
        (hf₃.smul_section (contMDiff_nilFrame (0, 0, 1)))) p,
    nilSasakianStructure.covDerivPhi_add_right _ (hf₂.smul_section (contMDiff_nilFrame (0, 1, 0)))
      (hf₃.smul_section (contMDiff_nilFrame (0, 0, 1))) p,
    nilSasakianStructure.covDerivPhi_smul_right _ hf₁ (contMDiff_nilFrame (1, 0, 0)) p,
    nilSasakianStructure.covDerivPhi_smul_right _ hf₂ (contMDiff_nilFrame (0, 1, 0)) p,
    nilSasakianStructure.covDerivPhi_smul_right _ hf₃ (contMDiff_nilFrame (0, 0, 1)) p,
    nil_covDerivPhi_frame a (1, 0, 0) p, nil_covDerivPhi_frame a (0, 1, 0) p,
    nil_covDerivPhi_frame a (0, 0, 1) p]
  simp only [Pi.zero_apply, zero_smul, add_zero, hXp, Pi.add_apply, hsmul,
    inner_add_right, inner_smul_right, map_add, map_smul]
  module

/-- Thurston's model geometry `Nil` with its standard structure is `(1/2)`-Sasakian. -/
theorem isAlphaSasakian_nilSasakianStructure :
    nilSasakianStructure.IsAlphaSasakian (fun _ ↦ 1 / 2) :=
  isTransSasakian_nilSasakianStructure

end NilWitness

end TauCeti.Manifold
