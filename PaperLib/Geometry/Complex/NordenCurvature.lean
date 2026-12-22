module

public import PaperLib.Geometry.Complex.Norden.Curvature
public import PaperLib.Geometry.Complex.NordenMetric

/-!
# Compatibility Shims for Curvature Tensors and Weyl/Bochner Tensors on `NordenMetric`

Compatibility module re-exporting the canonical pointwise curvature-like tensor,
Kulkarni–Nomizu (`ψ₁`, `ψ₂`, `π₁`, `π₂`, `π₃`), Ricci/scalar, Weyl, and Bochner tensor
infrastructure from `PaperLib.Geometry.Complex.Norden.Curvature`, together with thin bridge
theorems for the `Norden.IsNordenMetric`, `Norden.associatedNordenMetric`, and
`Norden.AlmostComplexNordenStructure` carriers in `PaperLib.Geometry.Complex.NordenMetric`.

## Main declarations

- **Compatibility lemmas for `Norden.IsNordenMetric` and `Norden.associatedNordenMetric`**:
  `Norden.IsNordenMetric.isHybridBilin`,
  `Norden.IsNordenMetric.isHybridBilin_associatedNordenMetric`,
  `Norden.pi3_def`, `Norden.pi3_eq_neg_psi1`, `Norden.psi1_sub_psi2_associated`,
  `Norden.isCurvatureLikeTensor_psi2`, `Norden.isKahlerCurvatureLikeTensor_psi1_sub_psi2`,
  `Norden.isCurvatureLikeTensor_pi2`, `Norden.isKahlerCurvatureLikeTensor_pi1_sub_pi2`,
  `Norden.isKahlerCurvatureLikeTensor_pi3`, `Norden.IsKahlerCurvatureLikeTensor.curvRicci_isHybrid`,
  `Norden.curvRicci_psi2`, `Norden.curvRicci_psi1_sub_psi2`, `Norden.curvScalar_psi1_sub_psi2`,
  `Norden.curvScalarStar_psi1_sub_psi2`, `Norden.bochnerTensor_psi1_sub_psi2_eq_zero`,
  `Norden.bochnerTensor_pi1_sub_pi2_eq_zero`, `Norden.bochnerTensor_pi3_eq_zero`.
- **Smooth curvature tensors on `Norden.AlmostComplexNordenStructure`**:
  `AlmostComplexNordenStructure.curvTensor4`, `curvTensor4_eq_riemannTensor`,
  `isCurvatureLikeTensor_curvTensor4`, `weylTensor4`, `weylTensor4_eq_weylTensor`,
  `bochnerTensor4`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function LinearMap Manifold Module Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Norden

/-! ### 1. Compatibility Bridges for `Norden.IsNordenMetric` -/

section Pointwise
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem toTauCeti {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) : J.IsNordenMetric g :=
  (TauCeti.AlmostComplexStructure.isNordenMetric_iff J g).mpr
    ⟨hg.isSymm, hg.nondegenerate, hg.apply_J_J⟩

private theorem associatedNordenMetric_eq_tauceti (J : AlmostComplexStructure V)
    (g : LinearMap.BilinForm ℝ V) :
    associatedNordenMetric J g = J.associatedNordenMetric g := by
  ext u v; simp [associatedNordenMetric_apply]

theorem IsNordenMetric.isHybridBilin {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) : IsHybridBilin J g :=
  (toTauCeti hg).isHybridBilin

theorem IsNordenMetric.isHybridBilin_associatedNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) :
    IsHybridBilin J (associatedNordenMetric J g) := by
  rw [associatedNordenMetric_eq_tauceti]
  exact (toTauCeti hg).isHybridBilin_associatedNordenMetric

theorem pi3_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    pi3 J g = psi2 J g (associatedNordenMetric J g) := by
  rw [pi3_eq_associated, associatedNordenMetric_eq_tauceti]

/-- On an almost complex space `(V, J)`, `π₃(J, g) = -ψ₁(g, g̃)`. -/
theorem pi3_eq_neg_psi1 (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    pi3 J g = -psi1 g (associatedNordenMetric J g) := by
  rw [associatedNordenMetric_eq_tauceti]
  exact pi3_eq_neg_psi1_associated J g

theorem psi1_sub_psi2_associated (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    psi1 g (associatedNordenMetric J g) - psi2 J g (associatedNordenMetric J g) =
      (-2 : ℝ) • pi3 J g := by
  rw [associatedNordenMetric_eq_tauceti]
  exact psi1_sub_psi2_associated' J g

/-- When `(V, J, g)` is a Norden space and `S` is hybrid, `ψ₂(J, g, S)` is curvature-like. -/
theorem isCurvatureLikeTensor_psi2 {J : AlmostComplexStructure V} {g S : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) (hSh : IsHybridBilin J S) :
    IsCurvatureLikeTensor (psi2 J g S) :=
  isCurvatureLikeTensor_psi2_of_isNordenMetric (toTauCeti hg) hSh

/-- When `(V, J, g)` is a Norden space and `S` is symmetric and hybrid, `ψ₁(g, S) - ψ₂(J, g, S)` is
Kähler curvature-like. -/
theorem isKahlerCurvatureLikeTensor_psi1_sub_psi2 {J : AlmostComplexStructure V}
    {g S : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) : IsKahlerCurvatureLikeTensor J (psi1 g S - psi2 J g S) :=
  isKahlerCurvatureLikeTensor_psi1_sub_psi2_of_isNordenMetric (toTauCeti hg) hS hSh

theorem isCurvatureLikeTensor_pi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) : IsCurvatureLikeTensor (pi2 J g) :=
  isCurvatureLikeTensor_pi2_of_isNordenMetric (toTauCeti hg)

theorem isKahlerCurvatureLikeTensor_pi1_sub_pi2 {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) :
    IsKahlerCurvatureLikeTensor J (pi1 g - pi2 J g) :=
  isKahlerCurvatureLikeTensor_pi1_sub_pi2_of_isNordenMetric (toTauCeti hg)

theorem isKahlerCurvatureLikeTensor_pi3 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) : IsKahlerCurvatureLikeTensor J (pi3 J g) :=
  isKahlerCurvatureLikeTensor_pi3_of_isNordenMetric (toTauCeti hg)

section FiniteDim
variable [FiniteDimensional ℝ V]

/-- The Ricci tensor `ρ_g(L)` of a Kähler curvature-like tensor `L` on a Norden space `(V, J, g)`
is hybrid with respect to `J`. -/
theorem IsKahlerCurvatureLikeTensor.curvRicci_isHybrid {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g)
    {L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hL : IsKahlerCurvatureLikeTensor J L) :
    IsHybridBilin J (curvRicci g hg.nondegenerate L) :=
  hL.curvRicci_isHybrid_of_isNordenMetric (toTauCeti hg)

/-- Ricci trace of `ψ₂(J, g, S)` on a Norden space when `S` is symmetric and hybrid:
`ρ_g(ψ₂(J, g, S)) = 2 S + tr_g(S(·, J·)) g̃`. -/
theorem curvRicci_psi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) :
    curvRicci g hg.nondegenerate (psi2 J g S) =
      (2 : ℝ) • S +
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) •
          associatedNordenMetric J g := by
  rw [associatedNordenMetric_eq_tauceti]
  exact curvRicci_psi2_of_isNordenMetric (toTauCeti hg) hS hSh

/-- Ricci trace of `(ψ₁ - ψ₂)(S)` on a Norden space when `S` is symmetric and hybrid. -/
theorem curvRicci_psi1_sub_psi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) :
    curvRicci g hg.nondegenerate (psi1 g S - psi2 J g S) =
      ((Module.finrank ℝ V : ℝ) - 4) • S + g.metricTrace hg.nondegenerate S • g -
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) •
          associatedNordenMetric J g := by
  rw [associatedNordenMetric_eq_tauceti]
  exact curvRicci_psi1_sub_psi2_of_isNordenMetric (toTauCeti hg) hS hSh

/-- Scalar curvature `τ_g` of `(ψ₁ - ψ₂)(S)`:
`τ_g((ψ₁ - ψ₂)(S)) = 4 (n - 1) tr_g(S)` where `2n = dim_ℝ V`. -/
theorem curvScalar_psi1_sub_psi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) :
    curvScalar g hg.nondegenerate (psi1 g S - psi2 J g S) =
      4 * ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) * g.metricTrace hg.nondegenerate S :=
  curvScalar_psi1_sub_psi2_of_isNordenMetric (toTauCeti hg) hS hSh

/-- Associated scalar curvature `τ*_{J, g}` of `(ψ₁ - ψ₂)(S)`:
`τ*_{J, g}((ψ₁ - ψ₂)(S)) = 4 (n - 1) tr_g(S(·, J·))` where `2n = dim_ℝ V`. -/
theorem curvScalarStar_psi1_sub_psi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) :
    curvScalarStar J g hg.nondegenerate (psi1 g S - psi2 J g S) =
      4 * ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) *
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) :=
  curvScalarStar_psi1_sub_psi2_of_isNordenMetric (toTauCeti hg) hS hSh

/-- Vanishing of the Bochner tensor on `(ψ₁ - ψ₂)(S)` for `dim_ℝ V ≥ 6` (`n ≥ 3`). -/
theorem bochnerTensor_psi1_sub_psi2_eq_zero {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) (hdim : 6 ≤ Module.finrank ℝ V)
    {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm) (hSh : IsHybridBilin J S) :
    bochnerTensor J g hg.nondegenerate (psi1 g S - psi2 J g S) = 0 :=
  bochnerTensor_psi1_sub_psi2_eq_zero_of_isNordenMetric (toTauCeti hg) hdim hS hSh

/-- Vanishing of the Bochner tensor on `π₁ - π₂` for `dim_ℝ V ≥ 6`. -/
theorem bochnerTensor_pi1_sub_pi2_eq_zero {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) (hdim : 6 ≤ Module.finrank ℝ V) :
    bochnerTensor J g hg.nondegenerate (pi1 g - pi2 J g) = 0 :=
  bochnerTensor_pi1_sub_pi2_eq_zero_of_isNordenMetric (toTauCeti hg) hdim

/-- Vanishing of the Bochner tensor on `π₃` for `dim_ℝ V ≥ 6`. -/
theorem bochnerTensor_pi3_eq_zero {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) (hdim : 6 ≤ Module.finrank ℝ V) :
    bochnerTensor J g hg.nondegenerate (pi3 J g) = 0 :=
  bochnerTensor_pi3_eq_zero_of_isNordenMetric (toTauCeti hg) hdim

end FiniteDim
end Pointwise

/-! ### 2. Smooth Curvature Tensors on `AlmostComplexNordenStructure` -/

section SmoothCurvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private def toNordenStructure (S : AlmostComplexNordenStructure I M) :
    Manifold.NordenStructure I M where
  toAlmostComplex := S.toAlmostComplex
  metric := S.metric
  metric_apply_J_J := S.norden

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffCovariantDerivative_subsingleton
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    Subsingleton (cov'.ContMDiffCovariantDerivative ∞) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ by cases h₁; cases h₂; rfl⟩

private theorem riemannTensor_congr_cov (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov₁ cov₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h₁ : cov₁.ContMDiffCovariantDerivative ∞) (h₂ : cov₂.ContMDiffCovariantDerivative ∞)
    (hcov : cov₁ = cov₂) (x : M) :
    @ContMDiffNondegenerateMetric.riemannTensor E _ _ _ H _ I M _ _ _ _ g cov₁ h₁ x =
      @ContMDiffNondegenerateMetric.riemannTensor E _ _ _ H _ I M _ _ _ _ g cov₂ h₂ x := by
  subst hcov
  have heq : h₁ = h₂ := (contMDiffCovariantDerivative_subsingleton cov₁).elim h₁ h₂
  subst heq; rfl

namespace AlmostComplexNordenStructure
variable (S : AlmostComplexNordenStructure I M)

/-- The Riemann `(0, 4)`-curvature tensor `R(u, v, w, z) = g(R(u, v) w, z)` of `(M, J, g)`,
defined via `ContMDiffNondegenerateMetric.riemannTensor`. -/
@[expose] def curvTensor4 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  S.metric.riemannTensor S.cov x

theorem curvTensor4_def (x : M) :
    S.curvTensor4 x = S.metric.riemannTensor S.cov x := rfl

theorem curvTensor4_eq_riemannTensor (x : M) :
    S.curvTensor4 x = S.metric.riemannTensor S.metric.leviCivitaConnection x :=
  riemannTensor_congr_cov S.metric S.instContMDiffCovariantDerivative
    (ContMDiffNondegenerateMetric.instContMDiffCovariantDerivativeLeviCivita S.metric)
    S.cov_def x

@[simp, grind =] theorem curvTensor4_apply (x : M) (u v w z : TangentSpace I x) :
    S.curvTensor4 x u v w z = S.metric x (S.cov.curvatureTensor x u v w) z := by
  rw [curvTensor4_def, S.metric.riemannTensor_apply]

theorem isCurvatureLikeTensor_curvTensor4 (x : M) :
    IsCurvatureLikeTensor (S.curvTensor4 x) := by
  have h : S.curvTensor4 x = (toNordenStructure S).curv x := by
    rw [curvTensor4_def, Manifold.NordenStructure.curv_eq_riemannTensor]
    exact riemannTensor_congr_cov S.metric S.instContMDiffCovariantDerivative
      (toNordenStructure S).instContMDiffCovariantDerivative
      (S.cov_def.trans (toNordenStructure S).cov_def.symm) x
  rw [h]
  exact (toNordenStructure S).isCurvatureLikeTensor_curv x

/-- The Weyl conformal curvature tensor `W(R)` of `(M, J, g)` at `x : M`, defined directly via
`ContMDiffNondegenerateMetric.weylTensor`. -/
@[expose] def weylTensor4 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  S.metric.weylTensor S.cov x

theorem weylTensor4_def (x : M) :
    S.weylTensor4 x = S.metric.weylTensor S.cov x := rfl

theorem weylTensor4_eq_weylTensor (x : M) :
    S.weylTensor4 x =
      weylTensor (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curvTensor4 x) :=
  (weylTensor_riemannTensor S.metric S.cov x).symm

/-- The Bochner curvature tensor `B(R)` of `(M, J, g)` at `x : M`. -/
@[expose] def bochnerTensor4 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  bochnerTensor (S.toAlmostComplex.almostComplexStructureAt x)
    (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curvTensor4 x)

theorem bochnerTensor4_def (x : M) :
    S.bochnerTensor4 x =
      bochnerTensor (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curvTensor4 x) := rfl

end AlmostComplexNordenStructure
end SmoothCurvature

end Norden
