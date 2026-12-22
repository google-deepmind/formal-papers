module

public import PaperLib.Geometry.Contact.BMetric

import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Sasaki-Like, Torse-Forming, Einstein-Like, and Ricci-Like Soliton Theory on B-Metric Manifolds

Smooth differential-geometric theory of Sasaki-like structures, torse-forming vector fields and
torse-forming Reeb fields, Einstein-like / `η`-Einstein / Einstein manifolds, Ricci parallelism
and divergences, and Ricci-like solitons directly on `AlmostContactBMetricStructure` and
`PaperLib.Geometry.PseudoRiemannian.Curvature`.

## Main declarations

- **Sasaki-like structures (`AlmostContactBMetricStructure.IsSasakiLike`)**:
  `IsSasakiLike`, `isSasakiLike_iff_alt`, `isSasakiLike_iff_tensorF`, `cov_ξ`, `covDerivEta_eq`,
  `cov_ξ_ξ`, `covDerivPhi_ξ`, `covDerivEta_ξ`, `extDerivEta_eq_zero`, `leeFormTheta_eq`
  (`θ = -2n η`), `leeFormThetaFull_eq`, `leeFormThetaStar_eq_zero`, `leeFormOmega_eq_zero`,
  `curvatureTensor_ξ`, `curvatureTensor_ξ_left_ξ`, `ricciTensor_ξ_right`, `ricciTensor_ξ_ξ`,
  `curvatureTensor_ξ_left`, `η_curvatureTensor`, `curvatureTensor_φ_φ_ξ`, `ricciTensor_φ_ξ`,
  `sectionalCurvature_ξ`.
- **Torse-forming fields & Reeb fields (`AlmostContactBMetricStructure`)**:
  `IsTorseFormingField`, `IsTorseFormingReeb`, `isTorseFormingField_ξ_iff`,
  `isTorseFormingReeb_iff_covDerivEta`, `IsTorseFormingReeb.cov_ξ_ξ`, `leeFormOmega_eq_zero`,
  `leeFormTheta_ξ_eq_zero`, `leeFormThetaStar_ξ_eq`, `IsSasakiLike.not_isTorseFormingReeb`,
  `IsSasakiLike.not_isTorseFormingField_ξ`, `IsTorseFormingReeb.curvatureTensor_ξ_const`,
  `ricciTensor_ξ_right_const`, `ricciTensor_ξ_ξ_const`, `sectionalCurvature_ξ_const`.
- **Einstein-like manifolds, Ricci parallelism, and divergences**:
  `ricciCLM`, `ricciOp`, `ricciOpCLM`, `scalarCurvature`, `IsEinsteinLike`, `IsEtaEinstein`,
  `IsEinstein`, `IsRicciSymmetric`, `IsReebParallelRicci`, `IsEtaParallelRicci`,
  `derivBilinearTensor_associatedMetric`, `derivBilinearTensor_etaTensor`,
  `IsEinsteinLike.scalarCurvature_eq`, `ricciOp_ξ`, `ricciTensor_φ_φ`, `ricciTensor_φ_comm`,
  `ricciTensor_φ_ξ`, `ricciTensor_ξ_right`, `ricciTensor_ξ_ξ`, `derivBilinearTensor_ricci`,
  `mdifferentiableAt_ricciOpCLM`, Sasaki-like/Einstein-like divergence & parallelism theorems, and
  torse-forming Ricci-symmetry characterization.
- **Ricci-like solitons**:
  `IsRicciLikeSoliton`, `IsRicciLikeSolitonReeb`, `IsEtaRicciSoliton`, `IsRicciSoliton`,
  `IsShrinkingRicciLikeSoliton`, `IsSteadyRicciLikeSoliton`, `IsExpandingRicciLikeSoliton`,
  `IsRicciLikeSolitonReeb.scalarCurvature_eq`,
  `IsRicciLikeSoliton.isEinstein_iff_of_isKillingField`,
  `lieDerivMetric_ξ_of_isEinsteinLike_of_soliton`,
  `add_consts_eq_zero_of_isEinsteinLike_of_soliton`, `cov_ξ_ξ_of_isEinsteinLike_of_soliton`,
  `covDerivPhi_ξ_ξ_of_isEinsteinLike_of_soliton`, `covDerivEta_ξ_of_isEinsteinLike_of_soliton`,
  `leeFormOmega_eq_zero_of_isEinsteinLike_of_soliton`,
  `derivBilinearTensor_ricci_ξ_of_isEinsteinLike_of_soliton`,
  `IsSasakiLike.isRicciLikeSolitonReeb_iff_isEinsteinLike`,
  `IsTorseFormingReeb.isRicciLikeSolitonReeb_iff_isEinsteinLike_const`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.AlmostContactBMetricStructure

/-! ### 1. Covariant Derivative Helpers and Tensor Derivatives -/

section CovHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

private lemma cov_smul_fun {f : M → ℝ} {Z : Π y : M, TangentSpace I y} {x : M}
    (hf : MDiffAt f x) (hZ : MDiffAt (T% Z) x) (w : TangentSpace I x) :
    S.cov (fun y ↦ f y • Z y) x w = mvfderiv I f x w • Z x + f x • S.cov Z x w := by
  have h := S.cov.isCovariantDerivativeOnUniv.leibniz hZ hf (Set.mem_univ x)
  have hfun : (fun y ↦ f y • Z y) = f • Z := rfl
  rw [hfun, h, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]

private lemma cov_const_smul {c : ℝ} {Z : Π y : M, TangentSpace I y} {x : M}
    (hZ : MDiffAt (T% Z) x) (w : TangentSpace I x) :
    S.cov (fun y ↦ c • Z y) x w = c • S.cov Z x w := by
  rw [S.cov_smul_fun (mdifferentiableAt_const (c := c)) hZ w, mvfderiv_const, zero_apply,
    zero_smul, zero_add]

private lemma cov_neg {Z : Π y : M, TangentSpace I y} {x : M}
    (hZ : MDiffAt (T% Z) x) (w : TangentSpace I x) :
    S.cov (fun y ↦ -Z y) x w = -S.cov Z x w := by
  have heq : (fun y ↦ -Z y) = fun y ↦ (-1 : ℝ) • Z y := funext fun y ↦ by simp
  rw [heq, S.cov_const_smul hZ w, neg_one_smul]

private lemma cov_add {Z₁ Z₂ : Π y : M, TangentSpace I y} {x : M}
    (h₁ : MDiffAt (T% Z₁) x) (h₂ : MDiffAt (T% Z₂) x) (w : TangentSpace I x) :
    S.cov (fun y ↦ Z₁ y + Z₂ y) x w = S.cov Z₁ x w + S.cov Z₂ x w := by
  have hfun : (fun y ↦ Z₁ y + Z₂ y) = Z₁ + Z₂ := rfl
  rw [hfun, S.cov.isCovariantDerivativeOnUniv.add h₁ h₂ (Set.mem_univ x), add_apply]

private lemma cov_sub {Z₁ Z₂ : Π y : M, TangentSpace I y} {x : M}
    (h₁ : MDiffAt (T% Z₁) x) (h₂ : MDiffAt (T% Z₂) x) (w : TangentSpace I x) :
    S.cov (fun y ↦ Z₁ y - Z₂ y) x w = S.cov Z₁ x w - S.cov Z₂ x w := by
  have hneg : MDiffAt (T% fun y ↦ -Z₂ y) x := by
    have heq : (T% fun y ↦ -Z₂ y) = (T% ((fun _ : M ↦ (-1 : ℝ)) • Z₂)) :=
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (by simp)
    rw [heq]; exact (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section h₂
  have hfun : (fun y ↦ Z₁ y - Z₂ y) = fun y ↦ Z₁ y + -Z₂ y := funext fun y ↦ sub_eq_add_neg _ _
  rw [hfun, S.cov_add h₁ hneg w, S.cov_neg h₂ w, ← sub_eq_add_neg]

private lemma finrank_tangent_eq [Nonempty M] (x : M) :
    Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 := S.finrank_eq_two_mul_halfDim_add_one

private lemma exists_nonzero_mem_ker_η [Nonempty M] (hn : 1 ≤ S.halfDim) (x : M) :
    ∃ u : TangentSpace I x, S.η x u = 0 ∧ u ≠ 0 := by
  have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    rw [S.η_def, (S.toAlmostContact x).finrank_ker_η, S.finrank_tangent_eq x]; omega
  have : Nontrivial (LinearMap.ker (S.η x)) := Module.nontrivial_of_finrank_pos (R := ℝ) hker
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  exact ⟨u, LinearMap.mem_ker.mp hu, fun h0 ↦ hu0 (Subtype.ext h0)⟩

/-- Covariant derivative of the rank-one tensor `η ⊗ η`:
`(∇_u (η ⊗ η))(v, w) = g(∇_u ξ, v) η(w) + g(∇_u ξ, w) η(v)`. -/
theorem derivBilinearTensor_etaTensor (x : M) (u v w : TangentSpace I x) :
    S.cov.derivBilinearTensor S.etaTensor x v w u =
      S.metric x (S.cov S.ξ x u) v * S.η x w + S.metric x (S.cov S.ξ x u) w * S.η x v := by
  have hBdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ S.etaTensor y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    have hfun : (fun y ↦ S.etaTensor y (σ y) (τ y)) = fun y ↦ S.η y (σ y) * S.η y (τ y) :=
      funext fun y ↦ S.etaTensor_apply y (σ y) (τ y)
    rw [hfun]; exact (S.mdifferentiableAt_η_apply hσ).mul (S.mdifferentiableAt_η_apply hτ)
  let Y := extend E v; let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hpair : (fun y ↦ S.etaTensor y (Y y) (Z y)) = fun y ↦ S.η y (Y y) * S.η y (Z y) :=
    funext fun y ↦ S.etaTensor_apply y (Y y) (Z y)
  have hηY := S.covDerivEta_eq hY u; have hηZ := S.covDerivEta_eq hZ u
  have hv : Y x = v := extend_apply_self ..; have hw : Z x = w := extend_apply_self ..
  rw [hv] at hηY; rw [hw] at hηZ
  rw [S.cov.derivBilinearTensor_apply_eq_extend hBdiff v w u]
  change mvfderiv I (fun y ↦ S.etaTensor y (Y y) (Z y)) x u -
      S.etaTensor x (S.cov Y x u) w - S.etaTensor x v (S.cov Z x u) = _
  rw [hpair, mvfderiv_fun_mul (S.mdifferentiableAt_η_apply hY) (S.mdifferentiableAt_η_apply hZ),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, S.etaTensor_apply,
    S.etaTensor_apply, hv, hw, eq_add_of_sub_eq hηY, eq_add_of_sub_eq hηZ]
  ring

/-- Covariant derivative of the associated (twin) B-metric `g̃`:
`(∇_u g̃)(v, w) = F(u, v, w) + g(∇_u ξ, v) η(w) + g(∇_u ξ, w) η(v)`. -/
theorem derivBilinearTensor_associatedMetric (x : M) (u v w : TangentSpace I x) :
    S.cov.derivBilinearTensor S.associatedMetric x v w u =
      S.tensorF x u v w +
        S.metric x (S.cov S.ξ x u) v * S.η x w + S.metric x (S.cov S.ξ x u) w * S.η x v := by
  have hBdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ S.associatedMetric y (σ y) (τ y)) x := fun _ _ hσ hτ ↦
    S.associatedMetric.mdifferentiableAt_apply (by simp) hσ hτ
  let Y := extend E v; let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have h1 : MDiffAt (fun y ↦ S.metric y (Y y) (S.φ y (Z y))) x :=
    S.metric.mdifferentiableAt_apply (by simp) hY (S.mdifferentiableAt_φ_apply hZ)
  have h2 : MDiffAt (fun y ↦ S.η y (Y y) * S.η y (Z y)) x :=
    (S.mdifferentiableAt_η_apply hY).mul (S.mdifferentiableAt_η_apply hZ)
  have hpair : (fun y ↦ S.associatedMetric y (Y y) (Z y)) =
      fun y ↦ S.metric y (Y y) (S.φ y (Z y)) + S.η y (Y y) * S.η y (Z y) :=
    funext fun y ↦ S.associatedMetric_apply y (Y y) (Z y)
  have hηY := S.covDerivEta_eq hY u; have hηZ := S.covDerivEta_eq hZ u
  have hφZ := S.covDerivPhi_apply hZ u
  have hv : Y x = v := extend_apply_self ..; have hw : Z x = w := extend_apply_self ..
  rw [hv] at hηY; rw [hw] at hηZ hφZ
  rw [S.cov.derivBilinearTensor_apply_eq_extend hBdiff v w u]
  change mvfderiv I (fun y ↦ S.associatedMetric y (Y y) (Z y)) x u -
      S.associatedMetric x (S.cov Y x u) w - S.associatedMetric x v (S.cov Z x u) = _
  rw [hpair, mvfderiv_fun_add h1 h2, add_apply,
    S.isMetricCompatible.mvfderiv_eq hY (S.mdifferentiableAt_φ_apply hZ) u,
    mvfderiv_fun_mul (S.mdifferentiableAt_η_apply hY) (S.mdifferentiableAt_η_apply hZ),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    S.associatedMetric_apply, S.associatedMetric_apply, hv, hw,
    eq_add_of_sub_eq hηY, eq_add_of_sub_eq hηZ]
  have hF : S.tensorF x u v w = S.metric x v (S.cov (fun y ↦ S.φ y (Z y)) x u) -
      S.metric x v (S.φ x (S.cov Z x u)) := by
    rw [S.tensorF_comm_right, S.tensorF_apply_eq, hφZ, S.metric.apply_comm, map_sub]
  linarith

end CovHelpers

/-! ### 2. Sasaki-Like Almost Contact B-Metric Manifolds -/

section SasakiLike
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- An almost contact B-metric manifold is **Sasaki-like** if
`(∇_u φ) v = -g(u, v) • ξ - η(v) • u + (2 η(u) η(v)) • ξ` everywhere. -/
def IsSasakiLike : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    S.covDerivPhi x u v =
      -S.metric x u v • S.ξ x - S.η x v • u + (2 * S.η x u * S.η x v) • S.ξ x

theorem isSasakiLike_def :
    S.IsSasakiLike ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.covDerivPhi x u v =
          -S.metric x u v • S.ξ x - S.η x v • u + (2 * S.η x u * S.η x v) • S.ξ x := Iff.rfl

@[simp, grind =] theorem isSasakiLike_iff :
    S.IsSasakiLike ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.covDerivPhi x u v =
          -S.metric x u v • S.ξ x - S.η x v • u + (2 * S.η x u * S.η x v) • S.ξ x := Iff.rfl

/-- Equivalent `φ`-form of the Sasaki-like condition:
`(∇_u φ) v = g(φ u, φ v) • ξ + η(v) • φ² u`. -/
theorem isSasakiLike_iff_alt :
    S.IsSasakiLike ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.covDerivPhi x u v =
          S.metric x (S.φ x u) (S.φ x v) • S.ξ x + S.η x v • S.φ x (S.φ x u) := by
  refine forall₃_congr fun x u v ↦ ?_
  rw [S.metric_φ_φ', S.φ_apply_φ]
  have hrhs : (-S.metric x u v + S.η x u * S.η x v) • S.ξ x +
      S.η x v • (-u + S.η x u • S.ξ x) =
      -S.metric x u v • S.ξ x - S.η x v • u + (2 * S.η x u * S.η x v) • S.ξ x := by module
  rw [hrhs]

/-- Equivalent fundamental-tensor characterization of the Sasaki-like condition:
`F(u, v, w) = g(φ u, φ v) η(w) + g(φ u, φ w) η(v)`. -/
theorem isSasakiLike_iff_tensorF :
    S.IsSasakiLike ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.tensorF x u v w =
          S.metric x (S.φ x u) (S.φ x v) * S.η x w +
            S.metric x (S.φ x u) (S.φ x w) * S.η x v := by
  rw [S.isSasakiLike_iff_alt]
  refine ⟨fun h x u v w ↦ ?_, fun h x u v ↦ ?_⟩
  · have hφ : S.metric x (S.φ x (S.φ x u)) w = S.metric x (S.φ x u) (S.φ x w) :=
      S.metric_φ_apply x (S.φ x u) w
    rw [S.tensorF_apply_eq, h x u v, map_add, map_smul, map_smul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, S.metric_ξ_apply, hφ]
    ring
  · refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
    have hφ : S.metric x (S.φ x (S.φ x u)) w = S.metric x (S.φ x u) (S.φ x w) :=
      S.metric_φ_apply x (S.φ x u) w
    have hF := h x u v w; rw [S.tensorF_apply_eq] at hF
    change S.metric x (S.covDerivPhi x u v -
      (S.metric x (S.φ x u) (S.φ x v) • S.ξ x + S.η x v • S.φ x (S.φ x u))) w = 0
    rw [map_sub, sub_apply, map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, S.metric_ξ_apply, hφ, hF]
    ring

/-- On any nonempty almost contact B-metric manifold with `halfDim ≥ 1`, cosymplectic structures
are never Sasaki-like. -/
theorem IsCosymplectic.not_isSasakiLike {S : AlmostContactBMetricStructure I M} [Nonempty M]
    (hcos : S.IsCosymplectic) (hn : 1 ≤ S.halfDim) : ¬ S.IsSasakiLike := by
  intro hsas; obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨u, huη, hu0⟩ := S.exists_nonzero_mem_ker_η hn x
  have h1 := (S.isCosymplectic_iff_covDerivPhi_eq_zero.1 hcos) x u (S.ξ x)
  have h2 := (S.isSasakiLike_iff_alt.1 hsas) x u (S.ξ x)
  rw [h1, S.φ_ξ, map_zero, zero_smul, zero_add, S.η_ξ, one_smul, S.φ_apply_φ, huη, zero_smul,
    add_zero] at h2
  exact hu0 (by simpa using h2.symm)

namespace IsSasakiLike
variable {S}

/-- On a Sasaki-like manifold, `∇_u ξ = -φ u`. -/
theorem cov_ξ (h : S.IsSasakiLike) (x : M) (u : TangentSpace I x) :
    S.cov S.ξ x u = -S.φ x u := by
  have h1 := (S.isSasakiLike_iff_alt.1 h) x u (S.ξ x)
  rw [S.covDerivPhi_ξ, S.φ_ξ, map_zero, zero_smul, zero_add, S.η_ξ, one_smul] at h1
  have h2 := congrArg (S.φ x) h1
  simp only [map_neg, S.φ_apply_φ, S.η_cov_ξ, zero_smul, add_zero, neg_neg, map_add, map_smul,
    S.φ_ξ, smul_zero] at h2
  exact h2

/-- Covariant derivative of `η` on a Sasaki-like manifold: `(∇_u η)(Y) = -g(u, φ Y)`. -/
theorem covDerivEta_eq (h : S.IsSasakiLike) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u) = -S.metric x u (S.φ x (Y x)) := by
  rw [S.covDerivEta_eq hY u, h.cov_ξ, map_neg, neg_apply, S.metric_φ_apply]

/-- The Reeb vector field of a Sasaki-like manifold is geodesic: `∇_ξ ξ = 0`. -/
theorem cov_ξ_ξ (h : S.IsSasakiLike) (x : M) : S.cov S.ξ x (S.ξ x) = 0 := by
  rw [h.cov_ξ, S.φ_ξ, neg_zero]

/-- On a Sasaki-like manifold, `∇_ξ φ = 0`. -/
theorem covDerivPhi_ξ (h : S.IsSasakiLike) (x : M) (v : TangentSpace I x) :
    S.covDerivPhi x (S.ξ x) v = 0 := by
  rw [(S.isSasakiLike_iff_alt.1 h) x (S.ξ x) v, S.φ_ξ, map_zero, zero_apply, zero_smul, zero_add,
    map_zero, smul_zero]

/-- On a Sasaki-like manifold, `∇_ξ η = 0`. -/
theorem covDerivEta_ξ (h : S.IsSasakiLike) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (S.ξ x) - S.η x (S.cov Y x (S.ξ x)) = 0 := by
  rw [h.covDerivEta_eq hY (S.ξ x), S.metric_ξ_apply, S.η_φ, neg_zero]

/-- The contact `1`-form `η` of every Sasaki-like manifold is closed: `dη = 0`. -/
theorem extDerivEta_eq_zero (h : S.IsSasakiLike) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) -
      S.η x (mlieBracket I X Y x) = 0 := by
  have h1 := h.covDerivEta_eq hY (X x); have h2 := h.covDerivEta_eq hX (Y x)
  have ht := (torsion_eq_zero_iff S.cov).1 S.isLeviCivitaConnection.torsion hX hY
  have hηbr : S.η x (mlieBracket I X Y x) = S.η x (S.cov Y x (X x)) - S.η x (S.cov X x (Y x)) := by
    rw [← ht, map_sub]
  have hsym : S.metric x (X x) (S.φ x (Y x)) = S.metric x (Y x) (S.φ x (X x)) := by
    rw [S.metric.apply_comm, S.metric_φ_apply]
  linarith

/-- On a Sasaki-like manifold of dimension `2n + 1`, the horizontal Lee form is `θ = -2n η`. -/
theorem leeFormTheta_eq (h : S.IsSasakiLike) (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = -(2 * (S.halfDim : ℝ)) * S.η x z := by
  have : Nonempty M := ⟨x⟩
  rw [S.leeFormTheta_def]
  have hbil : LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.horizProj x) =
      S.η x z • (-(S.metric x).toBilinForm + (S.η x).smulRight (S.η x)) := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.mk₂_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.neg_apply, ContinuousLinearMap.toBilinForm_apply,
      LinearMap.smulRight_apply, smul_eq_mul, (S.isSasakiLike_iff_tensorF.1 h),
      S.η_horizProj, mul_zero, add_zero]
    rw [S.φ_horizProj, S.φ_horizProj, S.metric_φ_φ']; ring
  rw [hbil, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_neg, LinearMap.BilinForm.metricTrace_self, S.η_def,
    (S.isBMetric x).metricTrace_etaMulEta, S.finrank_tangent_eq x]
  push_cast; ring

/-- On every Sasaki-like manifold, the Lee form `ω` vanishes: `ω = 0`. -/
theorem leeFormOmega_eq_zero (h : S.IsSasakiLike) (x : M) : S.leeFormOmega x = 0 := by
  ext z; rw [S.leeFormOmega_eq, h.cov_ξ_ξ, map_zero, zero_apply, neg_zero, LinearMap.zero_apply]

/-- On a Sasaki-like manifold of dimension `2n + 1`, the full-trace Lee form is `θ_full = -2n η`. -/
theorem leeFormThetaFull_eq (h : S.IsSasakiLike) (x : M) (z : TangentSpace I x) :
    S.leeFormThetaFull x z = -(2 * (S.halfDim : ℝ)) * S.η x z := by
  rw [S.leeFormThetaFull_apply, h.leeFormTheta_eq, h.leeFormOmega_eq_zero, LinearMap.zero_apply,
    add_zero]

/-- On every Sasaki-like manifold, the associated Lee form vanishes: `θ^* = 0`. -/
theorem leeFormThetaStar_eq_zero (h : S.IsSasakiLike) (x : M) : S.leeFormThetaStar x = 0 := by
  ext z
  rw [S.leeFormThetaStar_def, LinearMap.zero_apply]
  have hbil : LinearMap.BilinForm.compRight (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x) =
      (-S.η x z) • (S.metric x).toBilinForm.compRight (S.φ x) := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply, LinearMap.mk₂_apply, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, (S.isSasakiLike_iff_tensorF.1 h),
      S.η_φ, mul_zero, add_zero, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
      S.metric_apply_ξ, S.metric_φ_apply]
    ring
  rw [hbil, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero, mul_zero]

/-- Lie derivative of `g` along `ξ` on a Sasaki-like manifold:
`(𝓛_ξ g)(u, v) = -2 (g̃(u, v) - η(u) η(v))`. -/
theorem lieDerivMetric_ξ (h : S.IsSasakiLike) (x : M) (u v : TangentSpace I x) :
    S.metric.lieDerivMetric S.cov S.ξ x u v =
      -2 * (S.associatedMetric x u v - S.η x u * S.η x v) := by
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, h.cov_ξ, h.cov_ξ, map_neg, neg_apply,
    map_neg, S.metric_φ_apply, S.associatedMetric_apply]; ring

/-- The Reeb vector field of a Sasaki-like manifold is divergence-free: `div ξ = 0`. -/
theorem divVec_ξ (h : S.IsSasakiLike) (x : M) : divVec S.cov S.ξ x = 0 := by
  rw [divVec_def]
  have heq : (S.cov S.ξ x).toLinearMap = -S.φ x := LinearMap.ext fun u ↦ h.cov_ξ x u
  rw [heq, map_neg, S.φ_def, (S.toAlmostContact x).trace_φ_eq_zero, neg_zero]

section Curvature
variable [T2Space M]

/-- Fundamental curvature identity on a Sasaki-like manifold:
`R(u, v) ξ = η(v) • u - η(u) • v`. -/
theorem curvatureTensor_ξ (h : S.IsSasakiLike) (x : M) (u v : TangentSpace I x) :
    S.cov.curvatureTensor x u v (S.ξ x) = S.η x v • u - S.η x u • v := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hXm : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYm : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [S.cov.curvatureTensor_apply x hX hY hξ, curvatureOperator_apply]
  have hξY : (fun y ↦ S.cov S.ξ y (Y y)) = fun y ↦ -S.φ y (Y y) := funext fun y ↦ h.cov_ξ y (Y y)
  have hξX : (fun y ↦ S.cov S.ξ y (X y)) = fun y ↦ -S.φ y (X y) := funext fun y ↦ h.cov_ξ y (X y)
  rw [hξY, hξX, S.cov_neg (S.mdifferentiableAt_φ_apply hYm),
    S.cov_neg (S.mdifferentiableAt_φ_apply hXm), h.cov_ξ]
  have ht := (torsion_eq_zero_iff S.cov).1 S.isLeviCivitaConnection.torsion hXm hYm
  have hφbr : S.φ x (mlieBracket I X Y x) =
      S.φ x (S.cov Y x (X x)) - S.φ x (S.cov X x (Y x)) := by rw [← ht, map_sub]
  have hφY : S.cov (fun y ↦ S.φ y (Y y)) x (X x) =
      S.covDerivPhi x (X x) (Y x) + S.φ x (S.cov Y x (X x)) :=
    eq_add_of_sub_eq (S.covDerivPhi_apply hYm (X x)).symm
  have hφX : S.cov (fun y ↦ S.φ y (X y)) x (Y x) =
      S.covDerivPhi x (Y x) (X x) + S.φ x (S.cov X x (Y x)) :=
    eq_add_of_sub_eq (S.covDerivPhi_apply hXm (Y x)).symm
  rw [hφY, hφX, hφbr, h x (X x) (Y x), h x (Y x) (X x), S.metric.apply_comm x (Y x) (X x)]
  module

theorem curvatureTensor_ξ_left_ξ (h : S.IsSasakiLike) (x : M) (v : TangentSpace I x) :
    S.cov.curvatureTensor x (S.ξ x) v (S.ξ x) = S.φ x (S.φ x v) := by
  rw [h.curvatureTensor_ξ, S.η_ξ, one_smul, S.φ_apply_φ]; abel

theorem curvatureTensor_φ_φ_ξ (h : S.IsSasakiLike) (x : M) (u v : TangentSpace I x) :
    S.cov.curvatureTensor x (S.φ x u) (S.φ x v) (S.ξ x) = 0 := by
  rw [h.curvatureTensor_ξ, S.η_φ, S.η_φ, zero_smul, zero_smul, sub_self]

/-- Curvature with `ξ` in the first slot on a Sasaki-like manifold:
`R(ξ, v) w = g(v, w) • ξ - η(w) • v`. -/
theorem curvatureTensor_ξ_left (h : S.IsSasakiLike) (x : M) (v w : TangentSpace I x) :
    S.cov.curvatureTensor x (S.ξ x) v w = S.metric x v w • S.ξ x - S.η x w • v := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun z ↦ ?_)
  change S.metric x (S.cov.curvatureTensor x (S.ξ x) v w -
    (S.metric x v w • S.ξ x - S.η x w • v)) z = 0
  rw [map_sub, sub_apply, S.isLeviCivitaConnection.apply_curvatureTensor_swap_pairs,
    h.curvatureTensor_ξ, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    sub_apply, sub_apply, smul_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, S.metric_ξ_apply, S.metric.apply_comm x w v,
    S.metric.apply_comm x z v]
  ring

/-- Contact component of the curvature tensor on a Sasaki-like manifold:
`η(R(u, v) w) = η(u) g(v, w) - η(v) g(u, w)`. -/
theorem η_curvatureTensor (h : S.IsSasakiLike) (x : M) (u v w : TangentSpace I x) :
    S.η x (S.cov.curvatureTensor x u v w) =
      S.η x u * S.metric x v w - S.η x v * S.metric x u w := by
  rw [← S.metric_apply_ξ, S.isLeviCivitaConnection.apply_curvatureTensor_eq_neg,
    h.curvatureTensor_ξ, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    S.metric.apply_comm x w u, S.metric.apply_comm x w v]
  ring

/-- Ricci tensor along `ξ` on a Sasaki-like manifold: `Ric(u, ξ) = 2n η(u)`. -/
theorem ricciTensor_ξ_right (h : S.IsSasakiLike) (x : M) (u : TangentSpace I x) :
    S.cov.ricciTensor x u (S.ξ x) = (2 * (S.halfDim : ℝ)) * S.η x u := by
  have : Nonempty M := ⟨x⟩
  rw [S.cov.ricciTensor_apply]
  have hlin : (((S.cov.curvatureTensor x).flip u).flip (S.ξ x)) =
      S.η x u • LinearMap.id - (S.η x).smulRight u := by ext w; exact h.curvatureTensor_ξ x w u
  rw [hlin, map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul,
    S.finrank_tangent_eq x]
  push_cast; ring

theorem ricciTensor_ξ_ξ (h : S.IsSasakiLike) (x : M) :
    S.cov.ricciTensor x (S.ξ x) (S.ξ x) = 2 * (S.halfDim : ℝ) := by
  rw [h.ricciTensor_ξ_right, S.η_ξ, mul_one]

theorem ricciTensor_φ_ξ (h : S.IsSasakiLike) (x : M) (u : TangentSpace I x) :
    S.cov.ricciTensor x (S.φ x u) (S.ξ x) = 0 := by
  rw [h.ricciTensor_ξ_right, S.η_φ, mul_zero]

/-- Every non-degenerate `ξ`-section on a Sasaki-like manifold has sectional curvature `+1`. -/
theorem sectionalCurvature_ξ (h : S.IsSasakiLike) (x : M) {u : TangentSpace I x}
    (hnd : S.metric.IsNonDegeneratePlane x u (S.ξ x)) :
    S.metric.sectionalCurvature S.cov x u (S.ξ x) = 1 := by
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def, h.curvatureTensor_ξ, S.η_ξ, one_smul,
    map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply]
  have hd : S.metric x u u - S.η x u * S.η x u = S.metric.planeDisc x u (S.ξ x) := by
    rw [ContMDiffNondegenerateMetric.planeDisc_def, S.metric_ξ_ξ, S.metric_apply_ξ]; ring
  rw [hd]; exact div_self ((S.metric.isNonDegeneratePlane_iff x u (S.ξ x)).1 hnd)

end Curvature
end IsSasakiLike
end SasakiLike

/-! ### 3. Torse-Forming Vector Fields and Torse-Forming Reeb Fields -/

section TorseForming
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- A vector field `V` is **torse-forming** with generating function `f` and `1`-form `α` if
`∇_u V = f(x) • u + α_x(u) • V_x` everywhere. -/
def IsTorseFormingField (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (α : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) : Prop :=
  ∀ (x : M) (u : TangentSpace I x), S.cov V x u = f x • u + α x u • V x

theorem isTorseFormingField_def (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (α : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    S.IsTorseFormingField V f α ↔
      ∀ (x : M) (u : TangentSpace I x), S.cov V x u = f x • u + α x u • V x := Iff.rfl

@[simp, grind =] theorem isTorseFormingField_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (α : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    S.IsTorseFormingField V f α ↔
      ∀ (x : M) (u : TangentSpace I x), S.cov V x u = f x • u + α x u • V x := Iff.rfl

/-- The Reeb vector field `ξ` is **torse-forming** with generating function `f` if
`∇_u ξ = -f(x) • φ² u` everywhere. -/
def IsTorseFormingReeb (f : M → ℝ) : Prop :=
  ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u)

theorem isTorseFormingReeb_def (f : M → ℝ) :
    S.IsTorseFormingReeb f ↔
      ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u) := Iff.rfl

@[simp, grind =] theorem isTorseFormingReeb_iff (f : M → ℝ) :
    S.IsTorseFormingReeb f ↔
      ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = -f x • S.φ x (S.φ x u) := Iff.rfl

/-- The Reeb vector field `ξ` is torse-forming with `(f, α)` iff `∇_u ξ = -f φ² u` and
`α = -f η`. -/
theorem isTorseFormingField_ξ_iff (f : M → ℝ) (α : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    S.IsTorseFormingField S.ξ f α ↔ S.IsTorseFormingReeb f ∧ ∀ x : M, α x = -f x • S.η x := by
  constructor
  · intro h
    have hα : ∀ x : M, α x = -f x • S.η x := fun x ↦ LinearMap.ext fun u ↦ by
      have hη := congrArg (S.η x) (h x u)
      rw [S.η_cov_ξ, map_add, map_smul, map_smul, S.η_ξ, smul_eq_mul, smul_eq_mul, mul_one] at hη
      simp only [LinearMap.smul_apply, smul_eq_mul]; linarith
    refine ⟨fun x u ↦ ?_, hα⟩
    rw [h x u, hα x, S.φ_apply_φ]; simp only [LinearMap.smul_apply, smul_eq_mul]; module
  · rintro ⟨hf, hα⟩ x u
    rw [hf x u, hα x, S.φ_apply_φ]; simp only [LinearMap.smul_apply, smul_eq_mul]; module

/-- Equivalent `∇η`-characterization of a torse-forming Reeb vector field:
`(∇_u η)(Y) = -f(x) g(φ u, φ Y)`. -/
theorem isTorseFormingReeb_iff_covDerivEta (f : M → ℝ) :
    S.IsTorseFormingReeb f ↔
      ∀ (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x),
        MDiffAt (T% Y) x →
          mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u) =
            -f x * S.metric x (S.φ x u) (S.φ x (Y x)) := by
  refine ⟨fun h Y x u hY ↦ ?_, fun h x u ↦ ?_⟩
  · rw [S.covDerivEta_eq hY u, h x u, map_smul, smul_apply, smul_eq_mul, S.metric_φ_apply]
  · refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun v ↦ ?_)
    let Y := extend E v
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
    have heq := (S.covDerivEta_eq hY u).symm.trans (h Y x u hY)
    have hv : Y x = v := extend_apply_self ..; rw [hv] at heq
    change S.metric x (S.cov S.ξ x u - (-f x • S.φ x (S.φ x u))) v = 0
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_φ_apply, heq]; ring

namespace IsTorseFormingReeb
variable {S} {f : M → ℝ}

theorem cov_ξ_apply (h : S.IsTorseFormingReeb f) (x : M) (u : TangentSpace I x) :
    S.cov S.ξ x u = f x • u - (f x * S.η x u) • S.ξ x := by
  rw [h x u, S.φ_apply_φ]; module

/-- A torse-forming Reeb vector field is geodesic: `∇_ξ ξ = 0`. -/
theorem cov_ξ_ξ (h : S.IsTorseFormingReeb f) (x : M) : S.cov S.ξ x (S.ξ x) = 0 := by
  rw [h x (S.ξ x), S.φ_ξ, map_zero, smul_zero]

theorem leeFormOmega_eq_zero (h : S.IsTorseFormingReeb f) (x : M) : S.leeFormOmega x = 0 := by
  ext z; rw [S.leeFormOmega_eq, h.cov_ξ_ξ, map_zero, zero_apply, neg_zero, LinearMap.zero_apply]

/-- For a torse-forming Reeb field, `θ(ξ) = 0`. -/
theorem leeFormTheta_ξ_eq_zero (h : S.IsTorseFormingReeb f) (x : M) :
    S.leeFormTheta x (S.ξ x) = 0 := by
  rw [S.leeFormTheta_def]
  have hbil : LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v (S.ξ x))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.horizProj x) =
      (-f x) • (S.metric x).toBilinForm.compRight (S.φ x) := by
    ext u v
    change S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.ξ x) =
      -f x * S.metric x u (S.φ x v)
    rw [S.tensorF_apply_ξ_eq, h.cov_ξ_apply, S.η_horizProj, mul_zero, zero_smul, sub_zero,
      S.φ_horizProj, map_smul, smul_apply, smul_eq_mul, S.horizProj_apply, map_sub, sub_apply,
      map_smul, smul_apply, smul_eq_mul, S.metric_ξ_apply, S.η_φ]
    ring
  rw [hbil, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero, mul_zero]

/-- For a torse-forming Reeb field with generator `f`, `θ^*(ξ) = 2n f(x)`. -/
theorem leeFormThetaStar_ξ_eq (h : S.IsTorseFormingReeb f) (x : M) :
    S.leeFormThetaStar x (S.ξ x) = (2 * (S.halfDim : ℝ)) * f x := by
  have : Nonempty M := ⟨x⟩
  rw [S.leeFormThetaStar_def]
  have hbil : LinearMap.BilinForm.compRight (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v (S.ξ x))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x) =
      f x • ((S.metric x).toBilinForm - (S.η x).smulRight (S.η x)) := by
    ext u v
    change S.tensorF x u (S.φ x v) (S.ξ x) = f x * (S.metric x u v - S.η x u * S.η x v)
    rw [S.tensorF_φ_left_ξ, h.cov_ξ_apply, map_sub, map_smul, map_smul, sub_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, S.metric_ξ_apply]
    ring
  rw [hbil, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_self, S.η_def, (S.isBMetric x).metricTrace_etaMulEta,
    S.finrank_tangent_eq x]
  push_cast; ring

/-- Metric Lie derivative along a torse-forming Reeb field:
`(𝓛_ξ g)(u, v) = 2 f(x) (g(u, v) - η(u) η(v))`. -/
theorem lieDerivMetric_ξ (h : S.IsTorseFormingReeb f) (x : M) (u v : TangentSpace I x) :
    S.metric.lieDerivMetric S.cov S.ξ x u v =
      2 * f x * (S.metric x u v - S.η x u * S.η x v) := by
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, h.cov_ξ_apply, h.cov_ξ_apply]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply,
    S.metric_apply_ξ]; ring

/-- Divergence of a torse-forming Reeb field: `div ξ = 2n f(x)`. -/
theorem divVec_ξ (h : S.IsTorseFormingReeb f) (x : M) :
    divVec S.cov S.ξ x = (2 * (S.halfDim : ℝ)) * f x := by
  have : Nonempty M := ⟨x⟩
  rw [divVec_def]
  have heq : (S.cov S.ξ x).toLinearMap = f x • S.horizProj x := by
    ext u; simp only [ContinuousLinearMap.coe_coe, h.cov_ξ_apply, LinearMap.smul_apply,
      S.horizProj_apply]; module
  rw [heq, map_smul, S.horizProj_def, TauCeti.AlmostContactStructure.horizProj_def, map_sub,
    LinearMap.trace_id, LinearMap.trace_smulRight, (S.toAlmostContact x).η_ξ, smul_eq_mul,
    S.finrank_tangent_eq x]
  push_cast; ring

section ConstCurvature
variable [T2Space M] {c : ℝ}

/-- Curvature along a torse-forming Reeb field with constant generator `c`:
`R(u, v) ξ = c² • (η(u) • v - η(v) • u)`. -/
theorem curvatureTensor_ξ_const (hf : S.IsTorseFormingReeb (fun _ ↦ c))
    (x : M) (u v : TangentSpace I x) :
    S.cov.curvatureTensor x u v (S.ξ x) = c ^ 2 • (S.η x u • v - S.η x v • u) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hXm : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYm : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hstep : ∀ {Z : Π y : M, TangentSpace I y}, MDiffAt (T% Z) x → ∀ w : TangentSpace I x,
      S.cov (fun y ↦ S.cov S.ξ y (Z y)) x w =
        c • S.cov Z x w - (c * mvfderiv I (fun y ↦ S.η y (Z y)) x w) • S.ξ x -
          (c * S.η x (Z x)) • (c • w - (c * S.η x w) • S.ξ x) := fun {Z} hZ w ↦ by
    have hηZ : MDiffAt (fun y ↦ S.η y (Z y)) x := S.mdifferentiableAt_η_apply hZ
    have hfZ : MDiffAt (fun y ↦ c * S.η y (Z y)) x := (mdifferentiableAt_const (c := c)).mul hηZ
    have heq : (fun y ↦ S.cov S.ξ y (Z y)) =
        fun y ↦ c • Z y - (c * S.η y (Z y)) • S.ξ y := funext fun y ↦ hf.cov_ξ_apply y (Z y)
    have h1 : MDiffAt (T% fun y ↦ c • Z y) x :=
      (mdifferentiableAt_const (c := c)).smul_section hZ
    have h2 : MDiffAt (T% fun y ↦ (c * S.η y (Z y)) • S.ξ y) x :=
      hfZ.smul_section (S.mdifferentiableAt_ξ x)
    have hmv : mvfderiv I (fun y ↦ c * S.η y (Z y)) x w =
        c * mvfderiv I (fun y ↦ S.η y (Z y)) x w := by
      rw [mvfderiv_fun_mul (mdifferentiableAt_const (c := c)) hηZ, add_apply, smul_apply,
        smul_apply, mvfderiv_const, zero_apply, smul_zero, add_zero, smul_eq_mul]
    rw [heq, S.cov_sub h1 h2 w, S.cov_const_smul hZ w,
      S.cov_smul_fun hfZ (S.mdifferentiableAt_ξ x) w, hmv, hf.cov_ξ_apply x w]
    module
  rw [S.cov.curvatureTensor_apply x hX hY hξ, curvatureOperator_apply,
    hstep hYm (X x), hstep hXm (Y x), hf.cov_ξ_apply x (mlieBracket I X Y x)]
  have ht := (torsion_eq_zero_iff S.cov).1 S.isLeviCivitaConnection.torsion hXm hYm
  have hηbr : S.η x (mlieBracket I X Y x) =
      S.η x (S.cov Y x (X x)) - S.η x (S.cov X x (Y x)) := by rw [← ht, map_sub]
  have hmvY : mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) =
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) + S.η x (mlieBracket I X Y x) := by
    have h1 := (S.isTorseFormingReeb_iff_covDerivEta (fun _ ↦ c)).1 hf Y x (X x) hYm
    have h2 := (S.isTorseFormingReeb_iff_covDerivEta (fun _ ↦ c)).1 hf X x (Y x) hXm
    have hsym : S.metric x (S.φ x (X x)) (S.φ x (Y x)) =
        S.metric x (S.φ x (Y x)) (S.φ x (X x)) := S.metric.apply_comm x _ _
    rw [hsym] at h1; linarith
  rw [hmvY, ← ht, map_sub]; module

/-- Ricci tensor along a torse-forming Reeb field with constant generator `c`:
`Ric(u, ξ) = -2n c² η(u)`. -/
theorem ricciTensor_ξ_right_const (hf : S.IsTorseFormingReeb (fun _ ↦ c))
    (x : M) (u : TangentSpace I x) :
    S.cov.ricciTensor x u (S.ξ x) = -(2 * (S.halfDim : ℝ)) * c ^ 2 * S.η x u := by
  have : Nonempty M := ⟨x⟩
  rw [S.cov.ricciTensor_apply]
  have hlin : (((S.cov.curvatureTensor x).flip u).flip (S.ξ x)) =
      c ^ 2 • ((S.η x).smulRight u - S.η x u • LinearMap.id) := by
    ext w; exact hf.curvatureTensor_ξ_const x w u
  rw [hlin, map_smul, map_sub, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id,
    smul_eq_mul, smul_eq_mul, S.finrank_tangent_eq x]
  push_cast; ring

theorem ricciTensor_ξ_ξ_const (hf : S.IsTorseFormingReeb (fun _ ↦ c)) (x : M) :
    S.cov.ricciTensor x (S.ξ x) (S.ξ x) = -(2 * (S.halfDim : ℝ)) * c ^ 2 := by
  rw [hf.ricciTensor_ξ_right_const, S.η_ξ, mul_one]

/-- Every non-degenerate `ξ`-section of a torse-forming Reeb field with constant generator `c`
has sectional curvature `-c²`. -/
theorem sectionalCurvature_ξ_const (hf : S.IsTorseFormingReeb (fun _ ↦ c))
    (x : M) {u : TangentSpace I x} (hnd : S.metric.IsNonDegeneratePlane x u (S.ξ x)) :
    S.metric.sectionalCurvature S.cov x u (S.ξ x) = -(c ^ 2) := by
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def, hf.curvatureTensor_ξ_const, S.η_ξ,
    one_smul, map_smul, map_sub, map_smul, smul_apply, sub_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, S.metric_ξ_apply]
  have hd : c ^ 2 * (S.η x u * S.η x u - S.metric x u u) =
      -(c ^ 2) * S.metric.planeDisc x u (S.ξ x) := by
    rw [ContMDiffNondegenerateMetric.planeDisc_def, S.metric_ξ_ξ, S.metric_apply_ξ]; ring
  rw [hd]
  exact mul_div_cancel_right₀ (-(c ^ 2)) ((S.metric.isNonDegeneratePlane_iff x u (S.ξ x)).1 hnd)

end ConstCurvature
end IsTorseFormingReeb

/-- The Reeb vector field of a nonempty Sasaki-like manifold of dimension `≥ 3` (`halfDim ≥ 1`)
is never torse-forming. -/
theorem IsSasakiLike.not_isTorseFormingReeb {S : AlmostContactBMetricStructure I M} [Nonempty M]
    (h : S.IsSasakiLike) (hn : 1 ≤ S.halfDim) (f : M → ℝ) : ¬ S.IsTorseFormingReeb f := by
  intro hf; obtain ⟨x⟩ := ‹Nonempty M›
  have h1 := h.leeFormTheta_eq x (S.ξ x); have h2 := hf.leeFormTheta_ξ_eq_zero x
  rw [S.η_ξ, mul_one] at h1
  have hnpos : (0 : ℝ) < S.halfDim := Nat.cast_pos.mpr (by omega)
  linarith

/-- The Reeb vector field of a nonempty Sasaki-like manifold of dimension `≥ 3` (`halfDim ≥ 1`)
is never a torse-forming vector field for any `(f, α)`. -/
theorem IsSasakiLike.not_isTorseFormingField_ξ {S : AlmostContactBMetricStructure I M} [Nonempty M]
    (h : S.IsSasakiLike) (hn : 1 ≤ S.halfDim) (f : M → ℝ)
    (α : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) : ¬ S.IsTorseFormingField S.ξ f α :=
  fun htf ↦ h.not_isTorseFormingReeb hn f ((S.isTorseFormingField_ξ_iff f α).1 htf).1

end TorseForming

/-! ### 4. Einstein-Like Manifolds, Ricci Parallelism, and Divergences -/

section EinsteinLike
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : AlmostContactBMetricStructure I M)

/-- The Ricci tensor viewed as a field of continuous bilinear forms `T_x M →L[ℝ] T_x M →L[ℝ] ℝ`. -/
def ricciCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (S.cov.ricciTensor x))

theorem ricciCLM_def (x : M) :
    S.ricciCLM x = LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (S.cov.ricciTensor x)) := by rfl

@[simp, grind =] theorem ricciCLM_apply (x : M) (u v : TangentSpace I x) :
    S.ricciCLM x u v = S.cov.ricciTensor x u v := by
  simp only [ricciCLM_def, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, Function.comp_apply]

/-- The Ricci operator `Q : T_x M →ₗ[ℝ] T_x M` raising an index of `Ric` via `S.metric`. -/
def ricciOp (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := S.metric.ricciOp S.cov x

theorem ricciOp_def (x : M) : S.ricciOp x = S.metric.ricciOp S.cov x := by rfl

/-- The Ricci operator viewed as a field of continuous endomorphisms `T_x M →L[ℝ] T_x M`. -/
def ricciOpCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.ricciOp x).toContinuousLinearMap

theorem ricciOpCLM_def (x : M) : S.ricciOpCLM x = (S.ricciOp x).toContinuousLinearMap := by rfl

@[simp, grind =] theorem ricciOpCLM_apply (x : M) (u : TangentSpace I x) :
    S.ricciOpCLM x u = S.metric.ricciOp S.cov x u := by rfl

/-- The scalar curvature `τ(x) = tr_g(Ric_x)` of an almost contact B-metric manifold. -/
def scalarCurvature (x : M) : ℝ := S.metric.scalarCurvature S.cov x

theorem scalarCurvature_def (x : M) : S.scalarCurvature x = S.metric.scalarCurvature S.cov x := by
  rfl

/-- An almost contact B-metric manifold is **Einstein-like** with constants `(a, b, c)` if
`Ric = a g + b g̃ + c η ⊗ η` everywhere. -/
def IsEinsteinLike (a b c : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    S.cov.ricciTensor x u v =
      a * S.metric x u v + b * S.associatedMetric x u v + c * (S.η x u * S.η x v)

/-- An almost contact B-metric manifold is **`η`-Einstein** with constants `(a, c)` if
`Ric = a g + c η ⊗ η` everywhere. -/
def IsEtaEinstein (a c : ℝ) : Prop := S.IsEinsteinLike a 0 c

/-- An almost contact B-metric manifold is **Einstein** with constant `a` if `Ric = a g`. -/
def IsEinstein (a : ℝ) : Prop := S.IsEinsteinLike a 0 0

theorem isEinsteinLike_def (a b c : ℝ) :
    S.IsEinsteinLike a b c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.cov.ricciTensor x u v =
          a * S.metric x u v + b * S.associatedMetric x u v + c * (S.η x u * S.η x v) := Iff.rfl

@[simp, grind =] theorem isEinsteinLike_iff (a b c : ℝ) :
    S.IsEinsteinLike a b c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.cov.ricciTensor x u v =
          a * S.metric x u v + b * S.associatedMetric x u v + c * (S.η x u * S.η x v) := Iff.rfl

theorem isEtaEinstein_def (a c : ℝ) : S.IsEtaEinstein a c ↔ S.IsEinsteinLike a 0 c := Iff.rfl

@[simp, grind =] theorem isEtaEinstein_iff (a c : ℝ) :
    S.IsEtaEinstein a c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.cov.ricciTensor x u v = a * S.metric x u v + c * (S.η x u * S.η x v) := by
  simp [isEtaEinstein_def]

theorem isEinstein_def (a : ℝ) : S.IsEinstein a ↔ S.IsEinsteinLike a 0 0 := Iff.rfl

@[simp, grind =] theorem isEinstein_iff (a : ℝ) :
    S.IsEinstein a ↔
      ∀ (x : M) (u v : TangentSpace I x), S.cov.ricciTensor x u v = a * S.metric x u v := by
  simp [isEinstein_def]

/-- An almost contact B-metric manifold is **Ricci-symmetric** if `∇ Ric = 0`. -/
def IsRicciSymmetric : Prop := IsParallelBilin S.cov S.ricciCLM

/-- The Ricci tensor is **Reeb-parallel** (`ξ`-parallel) if `∇_ξ Ric = 0`. -/
def IsReebParallelRicci : Prop :=
  ∀ (x : M) (v w : TangentSpace I x), S.cov.derivBilinearTensor S.ricciCLM x v w (S.ξ x) = 0

/-- The Ricci tensor is **`η`-parallel** if `(∇_u Ric)(v, w) = 0` for all `u, v, w ∈ ker η`. -/
def IsEtaParallelRicci : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    S.η x u = 0 → S.η x v = 0 → S.η x w = 0 → S.cov.derivBilinearTensor S.ricciCLM x v w u = 0

theorem isRicciSymmetric_def : S.IsRicciSymmetric ↔ IsParallelBilin S.cov S.ricciCLM := Iff.rfl

@[simp, grind =] theorem isRicciSymmetric_iff :
    S.IsRicciSymmetric ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.cov.derivBilinearTensor S.ricciCLM x v w u = 0 :=
  isParallelBilin_iff S.cov S.ricciCLM

theorem isReebParallelRicci_def :
    S.IsReebParallelRicci ↔
      ∀ (x : M) (v w : TangentSpace I x),
        S.cov.derivBilinearTensor S.ricciCLM x v w (S.ξ x) = 0 := Iff.rfl

@[simp, grind =] theorem isReebParallelRicci_iff :
    S.IsReebParallelRicci ↔
      ∀ (x : M) (v w : TangentSpace I x),
        S.cov.derivBilinearTensor S.ricciCLM x v w (S.ξ x) = 0 := Iff.rfl

theorem isEtaParallelRicci_def :
    S.IsEtaParallelRicci ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.η x u = 0 → S.η x v = 0 → S.η x w = 0 →
          S.cov.derivBilinearTensor S.ricciCLM x v w u = 0 := Iff.rfl

@[simp, grind =] theorem isEtaParallelRicci_iff :
    S.IsEtaParallelRicci ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.η x u = 0 → S.η x v = 0 → S.η x w = 0 →
          S.cov.derivBilinearTensor S.ricciCLM x v w u = 0 := Iff.rfl

namespace IsEinsteinLike
variable {S} {a b c : ℝ}

/-- Scalar curvature of an Einstein-like manifold: `τ = (2n + 1) a + b + c`. -/
theorem scalarCurvature_eq (h : S.IsEinsteinLike a b c) (x : M) :
    S.scalarCurvature x = (2 * (S.halfDim : ℝ) + 1) * a + b + c := by
  have : Nonempty M := ⟨x⟩
  have hric : S.cov.ricciTensor x =
      a • (S.metric x).toBilinForm + b • (S.associatedMetric x).toBilinForm +
        c • (S.η x).smulRight (S.η x) := by
    ext u v
    simpa [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul] using
      h x u v
  rw [S.scalarCurvature_def, S.metric.scalarCurvature_def, hric,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    S.associatedMetric_toBilinForm, (S.isBMetric x).metricTrace_associatedBMetric_self, S.η_def,
    (S.isBMetric x).metricTrace_etaMulEta, S.finrank_tangent_eq x]
  push_cast; ring

/-- Ricci operator of an Einstein-like manifold: `Q u = a u + b φ u + (b + c) η(u) ξ`. -/
theorem ricciOp_eq (h : S.IsEinsteinLike a b c) (x : M) (u : TangentSpace I x) :
    S.ricciOp x u = a • u + b • S.φ x u + ((b + c) * S.η x u) • S.ξ x := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun v ↦ ?_)
  change S.metric x (S.metric.ricciOp S.cov x u -
    (a • u + b • S.φ x u + ((b + c) * S.η x u) • S.ξ x)) v = 0
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    ContMDiffNondegenerateMetric.apply_ricciOp_apply, h x u v, S.associatedMetric_apply,
    S.metric_φ_apply, S.metric_ξ_apply]
  ring

/-- The Reeb vector field `ξ` is an eigenvector of the Ricci operator with eigenvalue
`a + b + c`. -/
theorem ricciOp_ξ (h : S.IsEinsteinLike a b c) (x : M) :
    S.ricciOp x (S.ξ x) = (a + b + c) • S.ξ x := by
  rw [h.ricciOp_eq, S.φ_ξ, S.η_ξ]; module

/-- The Ricci operator section of an Einstein-like manifold is `C^∞`-smooth. -/
theorem contMDiff_ricciOpCLM (h : S.IsEinsteinLike a b c) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.ricciOpCLM x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (M := M) S.ricciOpCLM).2 fun X hX ↦ ?_
  have h1 : CMDiff ∞ (T% fun x ↦ a • X x) := contMDiff_const.smul_section hX
  have h2 : CMDiff ∞ (T% fun x ↦ b • S.φ x (X x)) :=
    contMDiff_const.smul_section (S.contMDiff_φ_apply hX)
  have h3 : CMDiff ∞ (T% fun x ↦ ((b + c) * S.η x (X x)) • S.ξ x) :=
    (contMDiff_const.mul (S.contMDiff_η_apply hX)).smul_section S.contMDiff_ξ
  exact ((h1.add_section h2).add_section h3).congr fun x ↦
    congrArg (TotalSpace.mk' E x) (by
      simp only [Pi.add_apply, S.ricciOpCLM_apply]
      rw [← S.ricciOp_def]; exact h.ricciOp_eq x (X x))

/-- Differentiability of `S.ricciOpCLM` at every point on an Einstein-like manifold. -/
theorem mdifferentiableAt_ricciOpCLM (h : S.IsEinsteinLike a b c) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.ricciOpCLM y)) x :=
  (h.contMDiff_ricciOpCLM x).mdifferentiableAt (by simp)

theorem ricciTensor_ξ_right (h : S.IsEinsteinLike a b c) (x : M) (u : TangentSpace I x) :
    S.cov.ricciTensor x u (S.ξ x) = (a + b + c) * S.η x u := by
  rw [h x u (S.ξ x), S.metric_apply_ξ, S.associatedMetric_apply, S.φ_ξ, map_zero, S.η_ξ]; ring

theorem ricciTensor_ξ_ξ (h : S.IsEinsteinLike a b c) (x : M) :
    S.cov.ricciTensor x (S.ξ x) (S.ξ x) = a + b + c := by
  rw [h.ricciTensor_ξ_right, S.η_ξ, mul_one]

theorem ricciTensor_φ_ξ (h : S.IsEinsteinLike a b c) (x : M) (u : TangentSpace I x) :
    S.cov.ricciTensor x (S.φ x u) (S.ξ x) = 0 := by
  rw [h.ricciTensor_ξ_right, S.η_φ, mul_zero]

theorem ricciTensor_φ_φ (h : S.IsEinsteinLike a b c) (x : M) (u v : TangentSpace I x) :
    S.cov.ricciTensor x (S.φ x u) (S.φ x v) =
      -S.cov.ricciTensor x u v + (a + b + c) * (S.η x u * S.η x v) := by
  have hgt : S.associatedMetric x (S.φ x u) (S.φ x v) =
      -S.associatedMetric x u v + S.η x u * S.η x v :=
    (S.associatedMetric_isBMetric x).apply_φ_φ u v
  rw [h x (S.φ x u) (S.φ x v), h x u v, S.metric_φ_φ', hgt, S.η_φ, S.η_φ]; ring

theorem ricciTensor_φ_comm (h : S.IsEinsteinLike a b c) (x : M) (u v : TangentSpace I x) :
    S.cov.ricciTensor x (S.φ x u) v = S.cov.ricciTensor x u (S.φ x v) := by
  have hgt : S.associatedMetric x (S.φ x u) v = S.associatedMetric x u (S.φ x v) :=
    (S.associatedMetric_isBMetric x).apply_φ_left u v
  rw [h x (S.φ x u) v, h x u (S.φ x v), S.metric_φ_apply, hgt, S.η_φ, S.η_φ]; ring

/-- Covariant derivative of the Ricci tensor on an Einstein-like manifold:
`(∇_u Ric)(v, w) = b F(u, v, w) + (b + c) (g(∇_u ξ, v) η(w) + g(∇_u ξ, w) η(v))`. -/
theorem derivBilinearTensor_ricci (h : S.IsEinsteinLike a b c) (x : M)
    (u v w : TangentSpace I x) :
    S.cov.derivBilinearTensor S.ricciCLM x v w u =
      b * S.tensorF x u v w +
        (b + c) * (S.metric x (S.cov S.ξ x u) v * S.η x w +
          S.metric x (S.cov S.ξ x u) w * S.η x v) := by
  rw [S.isMetricCompatible.derivBilinearTensor_eq_apply_hom (B := S.ricciCLM)
      (h.mdifferentiableAt_ricciOpCLM x) (fun _ _ _ ↦ by simp) u v w]
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hηY : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY
  have hfη : MDiffAt (fun y ↦ (b + c) * S.η y (Y y)) x :=
    (mdifferentiableAt_const (c := b + c)).mul hηY
  have h1 : MDiffAt (T% fun y ↦ a • Y y) x := (mdifferentiableAt_const (c := a)).smul_section hY
  have h2 : MDiffAt (T% fun y ↦ b • S.φ y (Y y)) x :=
    (mdifferentiableAt_const (c := b)).smul_section hφY
  have h12 : MDiffAt (T% fun y ↦ a • Y y + b • S.φ y (Y y)) x := mdifferentiableAt_add_section h1 h2
  have h3 : MDiffAt (T% fun y ↦ ((b + c) * S.η y (Y y)) • S.ξ y) x :=
    hfη.smul_section (S.mdifferentiableAt_ξ x)
  have hQY : (fun y ↦ S.ricciOpCLM y (Y y)) =
      fun y ↦ (a • Y y + b • S.φ y (Y y)) + ((b + c) * S.η y (Y y)) • S.ξ y :=
    funext fun y ↦ h.ricciOp_eq y (Y y)
  have hmv : mvfderiv I (fun y ↦ (b + c) * S.η y (Y y)) x u =
      (b + c) * mvfderiv I (fun y ↦ S.η y (Y y)) x u := by
    rw [mvfderiv_fun_mul (mdifferentiableAt_const (c := b + c)) hηY, add_apply, smul_apply,
      smul_apply, mvfderiv_const, zero_apply, smul_zero, add_zero, smul_eq_mul]
  have hv : Y x = v := extend_apply_self ..
  have hφeq := S.covDerivPhi_apply hY u; have hηeq := S.covDerivEta_eq hY u
  rw [hv] at hφeq hηeq
  have hhom : S.cov.hom S.cov S.ricciOpCLM x u v =
      b • S.covDerivPhi x u v +
        (b + c) • (S.metric x (S.cov S.ξ x u) v • S.ξ x + S.η x v • S.cov S.ξ x u) := by
    rw [S.cov.hom_apply_eq_extend S.cov (h.mdifferentiableAt_ricciOpCLM x) u v]
    change S.cov (fun y ↦ S.ricciOpCLM y (Y y)) x u - S.ricciOpCLM x (S.cov Y x u) = _
    rw [hQY, S.cov_add h12 h3 u, S.cov_add h1 h2 u, S.cov_const_smul hY u, S.cov_const_smul hφY u,
      S.cov_smul_fun hfη (S.mdifferentiableAt_ξ x) u, hmv, S.ricciOpCLM_apply, hv,
      show S.metric.ricciOp S.cov x (S.cov Y x u) = _ from h.ricciOp_eq x (S.cov Y x u),
      eq_add_of_sub_eq hφeq.symm, eq_add_of_sub_eq hηeq]
    module
  rw [hhom]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply,
    S.tensorF_apply_eq]
  ring

/-- **Uniqueness of Einstein-like constants**: on any nonempty almost contact B-metric manifold
with `halfDim ≥ 1`, the constants `(a, b, c)` are uniquely determined. -/
theorem coeff_eq_of_isEinsteinLike [Nonempty M] (hn : 1 ≤ S.halfDim) {a' b' c' : ℝ}
    (h1 : S.IsEinsteinLike a b c) (h2 : S.IsEinsteinLike a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hdim : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by rw [S.finrank_tangent_eq x]; omega
  have h0 := (S.isBMetric x).eq_zero_of_linear_comb hdim (a := a - a') (b := b - b') (c := c - c')
    fun u v ↦ by
      have heq := (h1 x u v).symm.trans (h2 x u v)
      rw [← S.associatedMetric_toBilinForm]
      simp only [ContinuousLinearMap.toBilinForm_apply, ← S.η_def]
      linarith
  exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2.1, sub_eq_zero.mp h0.2.2⟩

end IsEinsteinLike

/-! ### 5. Sasaki-Like and Torse-Forming Einstein-Like Manifolds -/

namespace IsSasakiLike
variable {S} {a b c : ℝ}

/-- On a nonempty Sasaki-like Einstein-like manifold, `a + b + c = 2n`. -/
theorem add_abc_eq_of_isEinsteinLike [Nonempty M] (hs : S.IsSasakiLike)
    (he : S.IsEinsteinLike a b c) : a + b + c = 2 * (S.halfDim : ℝ) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  linarith [hs.ricciTensor_ξ_ξ x, he.ricciTensor_ξ_ξ x]

/-- On a Sasaki-like Einstein-like manifold, `τ = 2n (a + 1)`. -/
theorem scalarCurvature_eq_of_isEinsteinLike (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c)
    (x : M) : S.scalarCurvature x = 2 * (S.halfDim : ℝ) * (a + 1) := by
  have : Nonempty M := ⟨x⟩
  have habc := hs.add_abc_eq_of_isEinsteinLike he
  rw [he.scalarCurvature_eq x]; linarith

/-- Explicit covariant derivative of `Ric` on a Sasaki-like Einstein-like manifold:
`(∇_u Ric)(v, w) = -(b + c) (g(u, φ v) η(w) + g(u, φ w) η(v))
  + b (g(φ u, φ v) η(w) + g(φ u, φ w) η(v))`. -/
theorem derivBilinearTensor_ricci_of_isEinsteinLike (hs : S.IsSasakiLike)
    (he : S.IsEinsteinLike a b c) (x : M) (u v w : TangentSpace I x) :
    S.cov.derivBilinearTensor S.ricciCLM x v w u =
      -(b + c) * (S.metric x u (S.φ x v) * S.η x w + S.metric x u (S.φ x w) * S.η x v) +
        b * (S.metric x (S.φ x u) (S.φ x v) * S.η x w +
          S.metric x (S.φ x u) (S.φ x w) * S.η x v) := by
  simp only [he.derivBilinearTensor_ricci, (S.isSasakiLike_iff_tensorF.1 hs), hs.cov_ξ, map_neg,
    neg_apply, S.metric_φ_apply]
  ring

private lemma derivBilinSlice_ricci_ξ (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c) (x : M) :
    LinearMap.mk₂ ℝ (fun u v ↦ S.cov.derivBilinearTensor S.ricciCLM x v (S.ξ x) u)
        (fun u₁ u₂ v ↦ map_add _ u₁ u₂) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) =
      (-(b + c)) • (S.metric x).toBilinForm.compRight (S.φ x) +
        b • (-(S.metric x).toBilinForm + (S.η x).smulRight (S.η x)) := by
  ext u v
  simp only [LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    LinearMap.BilinForm.compRight_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
    hs.derivBilinearTensor_ricci_of_isEinsteinLike he, S.η_ξ, S.φ_ξ, map_zero, zero_mul, add_zero,
    S.metric_φ_φ']
  ring

/-- `g`-divergence of `Ric` along `ξ` on a Sasaki-like Einstein-like manifold:
`(div Ric)(ξ) = -2n b`. -/
theorem div_ricci_ξ_of_isEinsteinLike (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c)
    (x : M) : S.metric.divBilin S.cov S.ricciCLM x (S.ξ x) = -(2 * (S.halfDim : ℝ)) * b := by
  have : Nonempty M := ⟨x⟩
  rw [S.metric.divBilin_def, hs.derivBilinSlice_ricci_ξ he, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_neg, LinearMap.BilinForm.metricTrace_self, S.η_def,
    (S.isBMetric x).metricTrace_etaMulEta, S.finrank_tangent_eq x]
  push_cast; ring

/-- `g̃`-divergence of `Ric` along `ξ` on a Sasaki-like Einstein-like manifold:
`(div* Ric)(ξ) = -2n (b + c)`. -/
theorem divStar_ricci_ξ_of_isEinsteinLike (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c)
    (x : M) :
    S.associatedMetric.divBilin S.cov S.ricciCLM x (S.ξ x) =
      -(2 * (S.halfDim : ℝ)) * (b + c) := by
  have : Nonempty M := ⟨x⟩
  have hcomp : (S.metric x).toBilinForm.compRight (S.φ x) =
      (S.associatedMetric x).toBilinForm - (S.η x).smulRight (S.η x) := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply, LinearMap.sub_apply,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, S.associatedMetric_apply]
    ring
  have htr_eq : ∀ {M₁ M₂ : LinearMap.BilinForm ℝ (TangentSpace I x)} (hM : M₁ = M₂)
      (h1 : M₁.Nondegenerate) (h2 : M₂.Nondegenerate)
      (B : LinearMap.BilinForm ℝ (TangentSpace I x)),
      M₁.metricTrace h1 B = M₂.metricTrace h2 B := by
    rintro M₁ _ rfl h1 h2 B; rfl
  have htr_g : (S.associatedMetric x).toBilinForm.metricTrace (S.associatedMetric.nondegenerate x)
      (S.metric x).toBilinForm = 1 :=
    (htr_eq (S.associatedMetric_toBilinForm x) _
      (S.isBMetric x).nondegenerate_associatedBMetric _).trans
      (S.isBMetric x).metricTrace_associatedBMetric_g
  have htr_η : (S.associatedMetric x).toBilinForm.metricTrace (S.associatedMetric.nondegenerate x)
      ((S.η x).smulRight (S.η x)) = 1 :=
    (htr_eq (S.associatedMetric_toBilinForm x) _
      (S.isBMetric x).nondegenerate_associatedBMetric _).trans
      (S.isBMetric x).metricTrace_associatedBMetric_etaMulEta
  rw [S.associatedMetric.divBilin_def, hs.derivBilinSlice_ricci_ξ he, hcomp,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_self, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_neg, htr_g, htr_η, S.finrank_tangent_eq x]
  push_cast; ring

/-- Constant `a` recovered from `div* Ric(ξ)`: `a = 2n + (div* Ric)(ξ) / (2n)`. -/
theorem eq_a_of_isEinsteinLike (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c)
    (hn : 1 ≤ S.halfDim) (x : M) :
    a = 2 * (S.halfDim : ℝ) +
      S.associatedMetric.divBilin S.cov S.ricciCLM x (S.ξ x) / (2 * (S.halfDim : ℝ)) := by
  have : Nonempty M := ⟨x⟩
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have habc := hs.add_abc_eq_of_isEinsteinLike he
  rw [hs.divStar_ricci_ξ_of_isEinsteinLike he x]; field_simp [h2n]; linarith

/-- Constant `b` recovered from `div Ric(ξ)`: `b = -(div Ric)(ξ) / (2n)`. -/
theorem eq_b_of_isEinsteinLike (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c)
    (hn : 1 ≤ S.halfDim) (x : M) :
    b = -(S.metric.divBilin S.cov S.ricciCLM x (S.ξ x) / (2 * (S.halfDim : ℝ))) := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  rw [hs.div_ricci_ξ_of_isEinsteinLike he x]; field_simp [h2n]

/-- Constant `c` recovered from divergences: `c = ((div Ric)(ξ) - (div* Ric)(ξ)) / (2n)`. -/
theorem eq_c_of_isEinsteinLike (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c)
    (hn : 1 ≤ S.halfDim) (x : M) :
    c = (S.metric.divBilin S.cov S.ricciCLM x (S.ξ x) -
      S.associatedMetric.divBilin S.cov S.ricciCLM x (S.ξ x)) / (2 * (S.halfDim : ℝ)) := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  rw [hs.div_ricci_ξ_of_isEinsteinLike he x, hs.divStar_ricci_ξ_of_isEinsteinLike he x]
  field_simp [h2n]; ring

/-- A nonempty Sasaki-like Einstein-like manifold with `halfDim ≥ 1` is scalar-flat iff
`a = -1`. -/
theorem isScalarFlat_iff_of_isEinsteinLike [Nonempty M] (hs : S.IsSasakiLike)
    (he : S.IsEinsteinLike a b c) (hn : 1 ≤ S.halfDim) :
    S.metric.IsScalarFlat S.cov ↔ a = -1 := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  rw [S.metric.isScalarFlat_iff S.cov]
  constructor
  · intro hflat; obtain ⟨x⟩ := ‹Nonempty M›
    have h0 : S.scalarCurvature x = 0 := hflat x
    rw [hs.scalarCurvature_eq_of_isEinsteinLike he x] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left h2n; linarith
  · rintro rfl x
    change S.scalarCurvature x = 0
    rw [hs.scalarCurvature_eq_of_isEinsteinLike he x]; ring

/-- Every Sasaki-like Einstein-like manifold has `η`-parallel Ricci tensor. -/
theorem isEtaParallelRicci_of_isEinsteinLike (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c) :
    S.IsEtaParallelRicci := fun x u v w _ hv hw ↦ by
  rw [hs.derivBilinearTensor_ricci_of_isEinsteinLike he, hv, hw]; ring

/-- Every Sasaki-like Einstein-like manifold has Reeb-parallel Ricci tensor (`∇_ξ Ric = 0`). -/
theorem isReebParallelRicci_of_isEinsteinLike (hs : S.IsSasakiLike) (he : S.IsEinsteinLike a b c) :
    S.IsReebParallelRicci := fun x v w ↦ by
  simp only [hs.derivBilinearTensor_ricci_of_isEinsteinLike he, S.metric_ξ_apply, S.η_φ, S.φ_ξ,
    map_zero, zero_apply]
  ring

/-- A nonempty Sasaki-like Einstein-like manifold (`halfDim ≥ 1`) is Ricci-symmetric iff it is
Einstein. -/
theorem isRicciSymmetric_iff_isEinstein_of_isEinsteinLike [Nonempty M] (hs : S.IsSasakiLike)
    (he : S.IsEinsteinLike a b c) (hn : 1 ≤ S.halfDim) :
    S.IsRicciSymmetric ↔ S.IsEinstein a := by
  rw [S.isRicciSymmetric_iff]
  constructor
  · intro hsym; obtain ⟨x⟩ := ‹Nonempty M›
    have h0 : LinearMap.mk₂ ℝ (fun u v ↦ S.cov.derivBilinearTensor S.ricciCLM x v (S.ξ x) u)
        (fun u₁ u₂ v ↦ map_add _ u₁ u₂) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) = 0 := by
      ext u v; exact hsym x u v (S.ξ x)
    have hdiv0 : S.metric.divBilin S.cov S.ricciCLM x (S.ξ x) = 0 := by
      rw [S.metric.divBilin_def, h0, LinearMap.BilinForm.metricTrace_zero]
    have hdivStar0 : S.associatedMetric.divBilin S.cov S.ricciCLM x (S.ξ x) = 0 := by
      rw [S.associatedMetric.divBilin_def, h0, LinearMap.BilinForm.metricTrace_zero]
    have hb : b = 0 := by rw [hs.eq_b_of_isEinsteinLike he hn x, hdiv0, zero_div, neg_zero]
    have hc : c = 0 := by rw [hs.eq_c_of_isEinsteinLike he hn x, hdiv0, hdivStar0]; simp
    subst hb; subst hc; exact he
  · intro hE x u v w
    rw [hs.derivBilinearTensor_ricci_of_isEinsteinLike hE]; ring

/-- A nonempty Sasaki-like Einstein-like manifold (`halfDim ≥ 1`) is `η`-Einstein iff
`div Q ∈ ker η` everywhere. -/
theorem isEtaEinstein_iff_divEndo_mem_ker_η [Nonempty M] (hs : S.IsSasakiLike)
    (he : S.IsEinsteinLike a b c) (hn : 1 ≤ S.halfDim) :
    S.IsEtaEinstein a c ↔
      ∀ x : M, S.metric.divEndo S.cov S.ricciOpCLM x ∈ LinearMap.ker (S.η x) := by
  have hη_eq : ∀ x : M, S.η x (S.metric.divEndo S.cov S.ricciOpCLM x) =
      -(2 * (S.halfDim : ℝ)) * b := fun x ↦ by
    rw [← S.metric_apply_ξ, S.isMetricCompatible.apply_divEndo_eq_divBilin (B := S.ricciCLM)
        (h := S.metric) (he.mdifferentiableAt_ricciOpCLM x) (fun _ _ _ ↦ by simp),
      hs.div_ricci_ξ_of_isEinsteinLike he x]
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  constructor
  · intro heta x
    have hb : b = 0 := (he.coeff_eq_of_isEinsteinLike hn heta).2.1
    rw [LinearMap.mem_ker, hη_eq x, hb, mul_zero]
  · intro hmem; obtain ⟨x⟩ := ‹Nonempty M›
    have h0 := LinearMap.mem_ker.mp (hmem x); rw [hη_eq x] at h0
    have hb : b = 0 := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr h2n)
    subst hb; exact he

/-- A nonempty Sasaki-like Einstein-like manifold (`halfDim ≥ 1`) is Einstein iff both
`div Q ∈ ker η` and `div* Q ∈ ker η` everywhere. -/
theorem isEinstein_iff_divEndo_and_divStarEndo_mem_ker_η [Nonempty M] (hs : S.IsSasakiLike)
    (he : S.IsEinsteinLike a b c) (hn : 1 ≤ S.halfDim) :
    S.IsEinstein a ↔
      ∀ x : M, S.metric.divEndo S.cov S.ricciOpCLM x ∈ LinearMap.ker (S.η x) ∧
        S.associatedMetric.divEndo S.cov S.ricciOpCLM x ∈ LinearMap.ker (S.η x) := by
  have hη1 : ∀ x : M, S.η x (S.metric.divEndo S.cov S.ricciOpCLM x) =
      -(2 * (S.halfDim : ℝ)) * b := fun x ↦ by
    rw [← S.metric_apply_ξ, S.isMetricCompatible.apply_divEndo_eq_divBilin (B := S.ricciCLM)
        (h := S.metric) (he.mdifferentiableAt_ricciOpCLM x) (fun _ _ _ ↦ by simp),
      hs.div_ricci_ξ_of_isEinsteinLike he x]
  have hη2 : ∀ x : M, S.η x (S.associatedMetric.divEndo S.cov S.ricciOpCLM x) =
      -(2 * (S.halfDim : ℝ)) * (b + c) := fun x ↦ by
    rw [← S.metric_apply_ξ, S.isMetricCompatible.apply_divEndo_eq_divBilin (B := S.ricciCLM)
        (h := S.associatedMetric) (he.mdifferentiableAt_ricciOpCLM x) (fun _ _ _ ↦ by simp),
      hs.divStar_ricci_ξ_of_isEinsteinLike he x]
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  constructor
  · intro hE x
    have ⟨_, hb, hc⟩ := he.coeff_eq_of_isEinsteinLike hn hE
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hη1 x, hη2 x, hb, hc]; simp
  · intro hmem; obtain ⟨x⟩ := ‹Nonempty M›
    have h1 := LinearMap.mem_ker.mp (hmem x).1; rw [hη1 x] at h1
    have h2 := LinearMap.mem_ker.mp (hmem x).2; rw [hη2 x] at h2
    have hb : b = 0 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr h2n)
    have hbc : b + c = 0 := (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr h2n)
    have hc : c = 0 := by linarith
    subst hb; subst hc; exact he

/-- Scalar curvature of an Einstein Sasaki-like manifold: `τ = 2n (2n + 1)`. -/
theorem scalarCurvature_eq_of_isEinstein (hs : S.IsSasakiLike) (hE : S.IsEinstein a) (x : M) :
    S.scalarCurvature x = 2 * (S.halfDim : ℝ) * (2 * (S.halfDim : ℝ) + 1) := by
  have : Nonempty M := ⟨x⟩
  have ha : a = 2 * (S.halfDim : ℝ) := by linarith [hs.add_abc_eq_of_isEinsteinLike hE]
  rw [hs.scalarCurvature_eq_of_isEinsteinLike hE x, ha]

end IsSasakiLike

/-- An Einstein-like manifold with a nonzero torse-forming Reeb field (`∃ x, f x ≠ 0`) and
`halfDim ≥ 1` is Ricci-symmetric iff it is Einstein. -/
theorem IsTorseFormingReeb.isRicciSymmetric_iff_isEinstein_of_isEinsteinLike
    {S : AlmostContactBMetricStructure I M} {f : M → ℝ} {a b c : ℝ}
    (hf : S.IsTorseFormingReeb f) (he : S.IsEinsteinLike a b c)
    (hne : ∃ x : M, f x ≠ 0) (hn : 1 ≤ S.halfDim) :
    S.IsRicciSymmetric ↔ S.IsEinstein a := by
  rw [S.isRicciSymmetric_iff]
  constructor
  · intro hsym
    obtain ⟨x, hfx⟩ := hne
    have : Nonempty M := ⟨x⟩
    obtain ⟨u, huη, hu0⟩ := S.exists_nonzero_mem_ker_η hn x
    have hpair : ∀ w : TangentSpace I x, S.metric x ((b + c) • u - b • S.φ x u) w = 0 := fun w ↦ by
      have h0 := hsym x u (S.horizProj x w) (S.ξ x)
      rw [he.derivBilinearTensor_ricci, S.tensorF_apply_ξ_eq, hf.cov_ξ_apply] at h0
      simp only [huη, mul_zero, zero_smul, sub_zero, S.η_ξ, S.η_φ, mul_one, map_smul,
        smul_apply, smul_eq_mul, S.horizProj_apply, map_sub, S.metric_apply_ξ,
        ← S.metric_φ_apply] at h0
      have hfac : f x * ((b + c) * S.metric x u w - b * S.metric x (S.φ x u) w) = 0 := by linarith
      have hlin := (mul_eq_zero.mp hfac).resolve_left hfx
      rw [map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact hlin
    have hlin : (b + c) • u - b • S.φ x u = 0 := (S.metric.nondegenerate x).1 _ hpair
    have hlinφ : (b + c) • S.φ x u + b • u = 0 := by
      have h1 := congrArg (S.φ x) hlin
      simp only [map_sub, map_smul, map_zero, S.φ_apply_φ, huη, zero_smul, add_zero] at h1
      rw [smul_neg, sub_neg_eq_add] at h1; exact h1
    have hsq : ((b + c) ^ 2 + b ^ 2) • u = 0 :=
      calc ((b + c) ^ 2 + b ^ 2) • u
          = (b + c) • ((b + c) • u - b • S.φ x u) + b • ((b + c) • S.φ x u + b • u) := by module
        _ = 0 := by rw [hlin, hlinφ, smul_zero, smul_zero, add_zero]
    have hsum0 : (b + c) ^ 2 + b ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right hu0
    have hb : b = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    subst hb; subst hc; exact he
  · intro hE x u v w
    rw [hE.derivBilinearTensor_ricci]; ring

end EinsteinLike

/-! ### 6. Ricci-Like Solitons on Almost Contact B-Metric Manifolds -/

section RicciLikeSoliton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : AlmostContactBMetricStructure I M)

/-- A soliton constant `lm` is **shrinking** if `lm < 0`. -/
def IsShrinkingRicciLikeSoliton (lm : ℝ) : Prop := lm < 0

/-- A soliton constant `lm` is **steady** if `lm = 0`. -/
def IsSteadyRicciLikeSoliton (lm : ℝ) : Prop := lm = 0

/-- A soliton constant `lm` is **expanding** if `0 < lm`. -/
def IsExpandingRicciLikeSoliton (lm : ℝ) : Prop := 0 < lm

theorem isShrinkingRicciLikeSoliton_def (lm : ℝ) : IsShrinkingRicciLikeSoliton lm ↔ lm < 0 :=
  Iff.rfl

@[simp, grind =] theorem isShrinkingRicciLikeSoliton_iff (lm : ℝ) :
    IsShrinkingRicciLikeSoliton lm ↔ lm < 0 := Iff.rfl

theorem isSteadyRicciLikeSoliton_def (lm : ℝ) : IsSteadyRicciLikeSoliton lm ↔ lm = 0 := Iff.rfl

@[simp, grind =] theorem isSteadyRicciLikeSoliton_iff (lm : ℝ) :
    IsSteadyRicciLikeSoliton lm ↔ lm = 0 := Iff.rfl

theorem isExpandingRicciLikeSoliton_def (lm : ℝ) : IsExpandingRicciLikeSoliton lm ↔ 0 < lm :=
  Iff.rfl

@[simp, grind =] theorem isExpandingRicciLikeSoliton_iff (lm : ℝ) :
    IsExpandingRicciLikeSoliton lm ↔ 0 < lm := Iff.rfl

/-- An almost contact B-metric manifold admits a **Ricci-like soliton** with potential vector
field `V` and constants `(lm, mu, nu)` if `(1 / 2) 𝓛_V g + Ric + lm g + mu g̃ + nu η ⊗ η = 0`. -/
def IsRicciLikeSoliton (V : Π x : M, TangentSpace I x) (lm mu nu : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v + S.cov.ricciTensor x u v +
      lm * S.metric x u v + mu * S.associatedMetric x u v + nu * (S.η x u * S.η x v) = 0

/-- A **Ricci-like soliton with potential Reeb vector field `ξ`**. -/
def IsRicciLikeSolitonReeb (lm mu nu : ℝ) : Prop := S.IsRicciLikeSoliton S.ξ lm mu nu

/-- An **`η`-Ricci soliton** (`mu = 0`). -/
def IsEtaRicciSoliton (V : Π x : M, TangentSpace I x) (lm nu : ℝ) : Prop :=
  S.IsRicciLikeSoliton V lm 0 nu

/-- A **Ricci soliton** (`mu = nu = 0`). -/
def IsRicciSoliton (V : Π x : M, TangentSpace I x) (lm : ℝ) : Prop :=
  S.IsRicciLikeSoliton V lm 0 0

theorem isRicciLikeSoliton_def (V : Π x : M, TangentSpace I x) (lm mu nu : ℝ) :
    S.IsRicciLikeSoliton V lm mu nu ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v + S.cov.ricciTensor x u v +
          lm * S.metric x u v + mu * S.associatedMetric x u v + nu * (S.η x u * S.η x v) = 0 :=
  Iff.rfl

@[simp, grind =] theorem isRicciLikeSoliton_iff (V : Π x : M, TangentSpace I x) (lm mu nu : ℝ) :
    S.IsRicciLikeSoliton V lm mu nu ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v + S.cov.ricciTensor x u v +
          lm * S.metric x u v + mu * S.associatedMetric x u v + nu * (S.η x u * S.η x v) = 0 :=
  Iff.rfl

theorem isRicciLikeSolitonReeb_def (lm mu nu : ℝ) :
    S.IsRicciLikeSolitonReeb lm mu nu ↔ S.IsRicciLikeSoliton S.ξ lm mu nu := Iff.rfl

@[simp, grind =] theorem isRicciLikeSolitonReeb_iff (lm mu nu : ℝ) :
    S.IsRicciLikeSolitonReeb lm mu nu ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov S.ξ x u v + S.cov.ricciTensor x u v +
          lm * S.metric x u v + mu * S.associatedMetric x u v + nu * (S.η x u * S.η x v) = 0 :=
  Iff.rfl

theorem isEtaRicciSoliton_def (V : Π x : M, TangentSpace I x) (lm nu : ℝ) :
    S.IsEtaRicciSoliton V lm nu ↔ S.IsRicciLikeSoliton V lm 0 nu := Iff.rfl

@[simp, grind =] theorem isEtaRicciSoliton_iff (V : Π x : M, TangentSpace I x) (lm nu : ℝ) :
    S.IsEtaRicciSoliton V lm nu ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v + S.cov.ricciTensor x u v +
          lm * S.metric x u v + nu * (S.η x u * S.η x v) = 0 := by
  simp [isEtaRicciSoliton_def]

theorem isRicciSoliton_def (V : Π x : M, TangentSpace I x) (lm : ℝ) :
    S.IsRicciSoliton V lm ↔ S.IsRicciLikeSoliton V lm 0 0 := Iff.rfl

@[simp, grind =] theorem isRicciSoliton_iff (V : Π x : M, TangentSpace I x) (lm : ℝ) :
    S.IsRicciSoliton V lm ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v + S.cov.ricciTensor x u v +
          lm * S.metric x u v = 0 := by
  simp [isRicciSoliton_def]

variable {S}

/-- Scalar curvature identity for any Ricci-like soliton with potential `ξ`:
`τ = -div ξ - (2n + 1) lm - mu - nu`. -/
theorem IsRicciLikeSolitonReeb.scalarCurvature_eq {lm mu nu : ℝ}
    (hsol : S.IsRicciLikeSolitonReeb lm mu nu) (x : M) :
    S.scalarCurvature x = -divVec S.cov S.ξ x - (2 * (S.halfDim : ℝ) + 1) * lm - mu - nu := by
  have : Nonempty M := ⟨x⟩
  have hric : S.cov.ricciTensor x =
      (-(1 / 2 : ℝ)) • S.metric.lieDerivMetric S.cov S.ξ x + (-lm) • (S.metric x).toBilinForm +
        (-mu) • (S.associatedMetric x).toBilinForm + (-nu) • (S.η x).smulRight (S.η x) := by
    ext u v
    have h1 := hsol x u v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    linarith
  rw [S.scalarCurvature_def, S.metric.scalarCurvature_def, hric,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, S.metric.metricTrace_lieDerivMetric,
    LinearMap.BilinForm.metricTrace_self, S.associatedMetric_toBilinForm,
    (S.isBMetric x).metricTrace_associatedBMetric_self, S.η_def,
    (S.isBMetric x).metricTrace_etaMulEta, S.finrank_tangent_eq x]
  push_cast; ring

/-- When the potential `V` is a Killing field, a Ricci soliton with constant `lm` is equivalent to
being Einstein with constant `-lm`. -/
theorem IsRicciLikeSoliton.isEinstein_iff_of_isKillingField {V : Π x : M, TangentSpace I x}
    (hK : S.metric.IsKillingField S.cov V) (lm : ℝ) :
    S.IsRicciSoliton V lm ↔ S.IsEinstein (-lm) := by
  refine forall₃_congr fun x u v ↦ ?_
  have hL : S.metric.lieDerivMetric S.cov V x u v = 0 := by
    rw [(S.metric.isKillingField_iff S.cov V).1 hK x]; rfl
  rw [hL, mul_zero, zero_add]; constructor <;> intro h <;> linarith

/-- Explicit Lie derivative `(𝓛_ξ g)` on an Einstein-like manifold admitting a Ricci-like soliton
with potential `ξ`. -/
theorem lieDerivMetric_ξ_of_isEinsteinLike_of_soliton {a b c lm mu nu : ℝ}
    (he : S.IsEinsteinLike a b c) (hsol : S.IsRicciLikeSolitonReeb lm mu nu)
    (x : M) (u v : TangentSpace I x) :
    S.metric.lieDerivMetric S.cov S.ξ x u v =
      -2 * ((a + lm) * S.metric x u v + (b + mu) * S.metric x u (S.φ x v) +
        (b + c + mu + nu) * (S.η x u * S.η x v)) := by
  have h1 := hsol x u v
  rw [he x u v, S.associatedMetric_apply] at h1; linarith

/-- On a nonempty Einstein-like manifold admitting a Ricci-like soliton with potential `ξ`,
`a + b + c + lm + mu + nu = 0`. -/
theorem add_consts_eq_zero_of_isEinsteinLike_of_soliton [Nonempty M] {a b c lm mu nu : ℝ}
    (he : S.IsEinsteinLike a b c) (hsol : S.IsRicciLikeSolitonReeb lm mu nu) :
    a + b + c + lm + mu + nu = 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 := lieDerivMetric_ξ_of_isEinsteinLike_of_soliton he hsol x (S.ξ x) (S.ξ x)
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, S.metric_apply_ξ, S.metric_ξ_apply,
    S.η_cov_ξ, S.metric_ξ_ξ, S.φ_ξ, map_zero, S.η_ξ] at h1
  linarith

/-- On an Einstein-like manifold admitting a Ricci-like soliton with potential `ξ`, `ξ` is
geodesic: `∇_ξ ξ = 0`. -/
theorem cov_ξ_ξ_of_isEinsteinLike_of_soliton {a b c lm mu nu : ℝ}
    (he : S.IsEinsteinLike a b c) (hsol : S.IsRicciLikeSolitonReeb lm mu nu) (x : M) :
    S.cov S.ξ x (S.ξ x) = 0 := by
  have : Nonempty M := ⟨x⟩
  have hsum := add_consts_eq_zero_of_isEinsteinLike_of_soliton he hsol
  refine (S.metric.nondegenerate x).2 _ fun u ↦ ?_
  have h1 := lieDerivMetric_ξ_of_isEinsteinLike_of_soliton he hsol x u (S.ξ x)
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, S.metric_apply_ξ, S.η_cov_ξ, zero_add,
    S.metric_apply_ξ, S.φ_ξ, map_zero, S.η_ξ] at h1
  have hfac : -2 * ((a + lm) * S.η x u + (b + mu) * 0 +
      (b + c + mu + nu) * (S.η x u * 1)) = -2 * (a + b + c + lm + mu + nu) * S.η x u := by ring
  change S.metric x u (S.cov S.ξ x (S.ξ x)) = 0
  rw [h1, hfac, hsum]; ring

/-- On an Einstein-like manifold admitting a Ricci-like soliton with potential `ξ`,
`(∇_ξ φ) ξ = 0`. -/
theorem covDerivPhi_ξ_ξ_of_isEinsteinLike_of_soliton {a b c lm mu nu : ℝ}
    (he : S.IsEinsteinLike a b c) (hsol : S.IsRicciLikeSolitonReeb lm mu nu) (x : M) :
    S.covDerivPhi x (S.ξ x) (S.ξ x) = 0 := by
  rw [S.covDerivPhi_ξ, cov_ξ_ξ_of_isEinsteinLike_of_soliton he hsol x, map_zero, neg_zero]

/-- On an Einstein-like manifold admitting a Ricci-like soliton with potential `ξ`, `∇_ξ η = 0`. -/
theorem covDerivEta_ξ_of_isEinsteinLike_of_soliton {a b c lm mu nu : ℝ}
    (he : S.IsEinsteinLike a b c) (hsol : S.IsRicciLikeSolitonReeb lm mu nu)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (S.ξ x) - S.η x (S.cov Y x (S.ξ x)) = 0 := by
  rw [S.covDerivEta_eq hY (S.ξ x), cov_ξ_ξ_of_isEinsteinLike_of_soliton he hsol x, map_zero,
    zero_apply]

/-- On an Einstein-like manifold admitting a Ricci-like soliton with potential `ξ`, `ω = 0`. -/
theorem leeFormOmega_eq_zero_of_isEinsteinLike_of_soliton {a b c lm mu nu : ℝ}
    (he : S.IsEinsteinLike a b c) (hsol : S.IsRicciLikeSolitonReeb lm mu nu) (x : M) :
    S.leeFormOmega x = 0 := by
  ext z
  rw [S.leeFormOmega_eq, cov_ξ_ξ_of_isEinsteinLike_of_soliton he hsol x, map_zero, zero_apply,
    neg_zero, LinearMap.zero_apply]

/-- On an Einstein-like manifold admitting a Ricci-like soliton with potential `ξ`,
`(∇_ξ Ric)(v, w) = b F(ξ, v, w)`. -/
theorem derivBilinearTensor_ricci_ξ_of_isEinsteinLike_of_soliton {a b c lm mu nu : ℝ}
    (he : S.IsEinsteinLike a b c) (hsol : S.IsRicciLikeSolitonReeb lm mu nu)
    (x : M) (v w : TangentSpace I x) :
    S.cov.derivBilinearTensor S.ricciCLM x v w (S.ξ x) = b * S.tensorF x (S.ξ x) v w := by
  simp only [he.derivBilinearTensor_ricci, cov_ξ_ξ_of_isEinsteinLike_of_soliton he hsol x,
    map_zero, zero_apply]
  ring

/-- On a Sasaki-like manifold, a Ricci-like soliton `(lm, mu, nu)` with potential `ξ` is equivalent
to being Einstein-like with constants `(-lm, 1 - mu, -1 - nu)`. -/
theorem IsSasakiLike.isRicciLikeSolitonReeb_iff_isEinsteinLike (hs : S.IsSasakiLike)
    (lm mu nu : ℝ) :
    S.IsRicciLikeSolitonReeb lm mu nu ↔ S.IsEinsteinLike (-lm) (1 - mu) (-1 - nu) := by
  refine forall₃_congr fun x u v ↦ ?_
  rw [hs.lieDerivMetric_ξ]; constructor <;> intro h <;> linarith

/-- On a manifold with a torse-forming Reeb field of constant generator `c`, a Ricci-like soliton
`(lm, mu, nu)` with potential `ξ` is equivalent to being Einstein-like with constants
`(-lm - c, -mu, c - nu)`. -/
theorem IsTorseFormingReeb.isRicciLikeSolitonReeb_iff_isEinsteinLike_const {c : ℝ}
    (hf : S.IsTorseFormingReeb (fun _ ↦ c)) (lm mu nu : ℝ) :
    S.IsRicciLikeSolitonReeb lm mu nu ↔ S.IsEinsteinLike (-lm - c) (-mu) (c - nu) := by
  refine forall₃_congr fun x u v ↦ ?_
  rw [hf.lieDerivMetric_ξ]; constructor <;> intro h <;> linarith

end RicciLikeSoliton
end TauCeti.Manifold.AlmostContactBMetricStructure
