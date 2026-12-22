module

public import PaperLib.Geometry.Contact.CompatibleMetric
public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Almost Contact B-Metric (Norden-Contact) Structures and Lee Forms

Domain-agnostic algebraic and smooth differential-geometric theory of almost contact B-metric
(Norden-contact) manifolds `(M, φ, ξ, η, g)`, built directly on `TauCeti.AlmostContactStructure`
and `TauCeti.Manifold.ContMDiffNondegenerateMetric` without proxy structures.

## Main declarations

- **Pointwise B-metric algebra (`TauCeti.AlmostContactStructure`)**:
  `IsBMetric`, `horizProj`, `fwdAssociatedEndo`, `associatedEndo`, `associatedBMetric`,
  `exists_finrank_eq_two_mul_add_one`, `odd_finrank`, `trace_φ_eq_zero`,
  `IsBMetric.isBMetric_associatedBMetric`, `IsBMetric.metricSharp_associatedBMetric`,
  `IsBMetric.metricOp_associatedBMetric`, `IsBMetric.metricTrace_associatedBMetric_self`,
  `IsBMetric.metricTrace_etaMulEta`, `IsBMetric.metricTrace_associatedBMetric_g`,
  `IsBMetric.metricTrace_associatedBMetric_etaMulEta`, `IsBMetric.eq_zero_of_linear_comb`,
  `IsBMetric.sigPos_eq`, `IsBMetric.sigNeg_eq`, `IsBMetric.sigPos_and_sigNeg`.
- **Smooth manifold theory (`TauCeti.Manifold`)**:
  `AlmostContactBMetricStructure`, `associatedMetric`, `toAssociatedStructure`, `halfDim`,
  `finrank_eq_two_mul_halfDim_add_one`, `signature_metric`, `signature_associatedMetric`,
  `cov`, `covDerivPhi`, `tensorF`, `η_cov_ξ`, `tensorF_comm_right`,
  `tensorF_eq_tensorF_φ_φ`, `tensorF_φ_left_ξ`, `covDerivEta_eq`, `IsCosymplectic`.
- **Basis-free Lee 1-forms (`TauCeti.Manifold.AlmostContactBMetricStructure`)**:
  `leeFormOmega`, `leeFormTheta`, `leeFormThetaFull`, `leeFormThetaStar`,
  `leeFormThetaFull_apply` (`θ_full = θ + ω`), `leeFormThetaStar_φ` (`θ^* ∘ φ = -θ ∘ φ²`,
  unconditional), `leeFormThetaStar_φ_full`, pseudo-orthonormal trace formulas, and cosymplectic
  vanishing.
- **Left-invariant Lie group constructor (`TauCeti.Manifold`)**:
  `leftInvariantAlmostContactBMetric` on `LieGroup I ∞ G` with evaluation and constancy theorems.
- **Nontrivial witnesses on `SemidirectProdR`**:
  `standardAlmostContact21`, `standardBMetricBilin21`, `semidirectBMetric3`,
  `not_isBMetric_posDef_standardAlmostContact21`, `isCosymplectic_semidirectBMetric3_zero`,
  `not_isCosymplectic_semidirectBMetric3_id`.

## References

* Marta Teofilova, *Linear Connections on Normal Almost Contact Manifolds with Norden Metric*,
  arXiv:1104.5342 (2011) (source licensed under CC-PDDC).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

private lemma bilin_nondegenerate_of_isSymm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hS : B.IsSymm)
    (hL : ∀ u, (∀ v, B u v = 0) → u = 0) : B.Nondegenerate :=
  ⟨hL, fun v hv ↦ hL v fun u ↦ by rw [hS.eq]; exact hv u⟩

/-! ### 1. Pointwise Almost Contact B-Metric Algebra -/

namespace TauCeti.AlmostContactStructure

section Pointwise
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : AlmostContactStructure V)

/-- A real bilinear form `g` on `V` is a **B-metric** (Norden metric) compatible with `S` if
`g` is symmetric, nondegenerate, and satisfies `g (φ u) (φ v) = -g u v + η u * η v`. -/
def IsBMetric (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = -g u v + S.η u * S.η v

theorem isBMetric_def (g : LinearMap.BilinForm ℝ V) :
    S.IsBMetric g ↔
      g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = -g u v + S.η u * S.η v :=
  Iff.rfl

@[simp, grind =] theorem isBMetric_iff (g : LinearMap.BilinForm ℝ V) :
    S.IsBMetric g ↔
      g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = -g u v + S.η u * S.η v :=
  Iff.rfl

/-- Horizontal projection `u ↦ u - η u • ξ = -φ² u` onto the contact hyperplane `ker η`. -/
def horizProj : V →ₗ[ℝ] V := LinearMap.id - S.η.smulRight S.ξ
theorem horizProj_def : S.horizProj = LinearMap.id - S.η.smulRight S.ξ := by rfl
@[simp, grind =] theorem horizProj_apply (u : V) : S.horizProj u = u - S.η u • S.ξ := by rfl
theorem horizProj_eq_neg_φ_φ (u : V) : S.horizProj u = -S.φ (S.φ u) := by
  rw [horizProj_apply, S.φ_apply_φ]; abel
@[grind =] theorem horizProj_ξ : S.horizProj S.ξ = 0 := by simp [horizProj_apply]
@[grind =] theorem η_horizProj (u : V) : S.η (S.horizProj u) = 0 := by simp [horizProj_apply]
theorem horizProj_mem_ker_η (u : V) : S.horizProj u ∈ LinearMap.ker S.η :=
  LinearMap.mem_ker.mpr (S.η_horizProj u)
@[grind =] theorem φ_horizProj (u : V) : S.φ (S.horizProj u) = S.φ u := by simp
@[grind =] theorem horizProj_φ (u : V) : S.horizProj (S.φ u) = S.φ u := by simp
@[grind =] theorem horizProj_horizProj (u : V) :
    S.horizProj (S.horizProj u) = S.horizProj u := by simp
theorem horizProj_add_smul_ξ (u : V) : S.horizProj u + S.η u • S.ξ = u := by simp

/-- Forward endomorphism `φ + η ⊗ ξ`, representing the twin B-metric via
`g̃(u, v) = g((φ + η ⊗ ξ) u, v)`. -/
def fwdAssociatedEndo : V →ₗ[ℝ] V := S.φ + S.η.smulRight S.ξ
theorem fwdAssociatedEndo_def : S.fwdAssociatedEndo = S.φ + S.η.smulRight S.ξ := by rfl
@[simp, grind =] theorem fwdAssociatedEndo_apply (u : V) :
    S.fwdAssociatedEndo u = S.φ u + S.η u • S.ξ := by rfl

/-- Inverse endomorphism `-φ + η ⊗ ξ`, inverse to `fwdAssociatedEndo`. -/
def associatedEndo : V →ₗ[ℝ] V := -S.φ + S.η.smulRight S.ξ
theorem associatedEndo_def : S.associatedEndo = -S.φ + S.η.smulRight S.ξ := by rfl
@[simp, grind =] theorem associatedEndo_apply (u : V) :
    S.associatedEndo u = -S.φ u + S.η u • S.ξ := by rfl
@[grind =] theorem fwdAssociatedEndo_associatedEndo (u : V) :
    S.fwdAssociatedEndo (S.associatedEndo u) = u := by simp
@[grind =] theorem associatedEndo_fwdAssociatedEndo (u : V) :
    S.associatedEndo (S.fwdAssociatedEndo u) = u := by simp
@[simp] theorem fwdAssociatedEndo_comp_associatedEndo :
    S.fwdAssociatedEndo.comp S.associatedEndo = LinearMap.id :=
  LinearMap.ext S.fwdAssociatedEndo_associatedEndo
@[simp] theorem associatedEndo_comp_fwdAssociatedEndo :
    S.associatedEndo.comp S.fwdAssociatedEndo = LinearMap.id :=
  LinearMap.ext S.associatedEndo_fwdAssociatedEndo

/-- The **associated (twin) B-metric** `g̃(u, v) = g(u, φ v) + η u * η v`. -/
def associatedBMetric (g : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ V :=
  g.compRight S.φ + S.η.smulRight S.η
theorem associatedBMetric_def (g : LinearMap.BilinForm ℝ V) :
    S.associatedBMetric g = g.compRight S.φ + S.η.smulRight S.η := by rfl
@[simp, grind =] theorem associatedBMetric_apply (g : LinearMap.BilinForm ℝ V) (u v : V) :
    S.associatedBMetric g u v = g u (S.φ v) + S.η u * S.η v := by rfl

namespace IsBMetric
variable {S} {g : LinearMap.BilinForm ℝ V}

theorem isSymm (hg : S.IsBMetric g) : g.IsSymm := hg.1
theorem nondegenerate (hg : S.IsBMetric g) : g.Nondegenerate := hg.2.1
theorem apply_φ_φ (hg : S.IsBMetric g) (u v : V) :
    g (S.φ u) (S.φ v) = -g u v + S.η u * S.η v := hg.2.2 u v
theorem apply_comm (hg : S.IsBMetric g) (u v : V) : g u v = g v u := hg.isSymm.eq u v
theorem apply_ξ_right (hg : S.IsBMetric g) (u : V) : g u S.ξ = S.η u := by
  have h := hg.apply_φ_φ u S.ξ; rw [S.φ_ξ, map_zero, S.η_ξ, mul_one] at h; linarith
theorem apply_ξ_left (hg : S.IsBMetric g) (u : V) : g S.ξ u = S.η u := by
  rw [hg.apply_comm, hg.apply_ξ_right]
theorem apply_ξ_ξ (hg : S.IsBMetric g) : g S.ξ S.ξ = 1 := by rw [hg.apply_ξ_right, S.η_ξ]
theorem apply_φ_ξ (hg : S.IsBMetric g) (u : V) : g (S.φ u) S.ξ = 0 := by
  rw [hg.apply_ξ_right, S.η_φ]
theorem apply_ξ_φ (hg : S.IsBMetric g) (u : V) : g S.ξ (S.φ u) = 0 := by
  rw [hg.apply_ξ_left, S.η_φ]

/-- **Self-adjointness of `φ`** with respect to a B-metric `g`: `g(φ u, v) = g(u, φ v)`. -/
theorem apply_φ_left (hg : S.IsBMetric g) (u v : V) : g (S.φ u) v = g u (S.φ v) := by
  have h := hg.apply_φ_φ u (S.φ v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, add_zero, map_add, map_neg, map_smul, smul_eq_mul,
    hg.apply_φ_ξ, mul_zero, add_zero] at h; linarith

theorem apply_φ_apply_φ_left (hg : S.IsBMetric g) (u v : V) :
    g (S.φ (S.φ u)) v = -g u v + S.η u * S.η v := by rw [hg.apply_φ_left, hg.apply_φ_φ]
theorem apply_φ_apply_φ_right (hg : S.IsBMetric g) (u v : V) :
    g u (S.φ (S.φ v)) = -g u v + S.η u * S.η v := by rw [← hg.apply_φ_left, hg.apply_φ_φ]

/-- Restriction of a B-metric `g` to the contact hyperplane `ker η` is nondegenerate. -/
theorem nondegenerate_restrict_ker (hg : S.IsBMetric g) :
    (g.restrict (LinearMap.ker S.η)).Nondegenerate := by
  refine bilin_nondegenerate_of_isSymm ⟨fun u v ↦ hg.apply_comm u v⟩ fun ⟨u, hu⟩ h ↦ Subtype.ext ?_
  refine hg.nondegenerate.1 u fun w ↦ ?_
  have hpw : g u (S.horizProj w) = 0 := h ⟨S.horizProj w, S.horizProj_mem_ker_η w⟩
  rw [← S.horizProj_add_smul_ξ w, map_add, map_smul, smul_eq_mul, hpw, hg.apply_ξ_right,
    LinearMap.mem_ker.mp hu, mul_zero, add_zero]

theorem associatedBMetric_eq_compLeft (hg : S.IsBMetric g) :
    S.associatedBMetric g = g.compLeft S.fwdAssociatedEndo := by
  ext u v; simp [hg.apply_φ_left, hg.apply_ξ_left]

theorem isSymm_associatedBMetric (hg : S.IsBMetric g) : (S.associatedBMetric g).IsSymm :=
  ⟨fun u v ↦ by
    simp only [associatedBMetric_apply, ← hg.apply_φ_left u v, hg.apply_comm (S.φ u) v,
      mul_comm (S.η u) (S.η v)]⟩

theorem nondegenerate_associatedBMetric (hg : S.IsBMetric g) :
    (S.associatedBMetric g).Nondegenerate := by
  refine bilin_nondegenerate_of_isSymm hg.isSymm_associatedBMetric fun u hu ↦ ?_
  have hfwd : S.fwdAssociatedEndo u = 0 := hg.nondegenerate.1 _ fun v ↦ by
    have := hu v; rwa [hg.associatedBMetric_eq_compLeft] at this
  rw [← S.associatedEndo_fwdAssociatedEndo u, hfwd, map_zero]

/-- The twin metric `g̃(u, v) = g(u, φ v) + η u * η v` of a B-metric `g` is again a B-metric. -/
theorem isBMetric_associatedBMetric (hg : S.IsBMetric g) : S.IsBMetric (S.associatedBMetric g) :=
  ⟨hg.isSymm_associatedBMetric, hg.nondegenerate_associatedBMetric, fun u v ↦ by
    rw [associatedBMetric_apply, associatedBMetric_apply, S.η_φ, zero_mul, add_zero, S.φ_apply_φ,
      map_add, map_neg, map_smul, smul_eq_mul, hg.apply_φ_ξ, mul_zero, add_zero, hg.apply_φ_left]
    ring⟩

theorem associatedBMetric_apply_ξ (hg : S.IsBMetric g) (u : V) :
    S.associatedBMetric g u S.ξ = S.η u := hg.isBMetric_associatedBMetric.apply_ξ_right u
theorem associatedBMetric_ξ_apply (hg : S.IsBMetric g) (u : V) :
    S.associatedBMetric g S.ξ u = S.η u := hg.isBMetric_associatedBMetric.apply_ξ_left u
theorem associatedBMetric_ξ_ξ (hg : S.IsBMetric g) :
    S.associatedBMetric g S.ξ S.ξ = 1 := hg.isBMetric_associatedBMetric.apply_ξ_ξ
theorem associatedBMetric_φ_apply (hg : S.IsBMetric g) (u v : V) :
    S.associatedBMetric g (S.φ u) v = -g u v + S.η u * S.η v := by
  rw [associatedBMetric_apply, S.η_φ, zero_mul, add_zero, hg.apply_φ_φ]

end IsBMetric
end Pointwise

section FiniteDim
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Every finite-dimensional real space with an almost contact structure has odd dimension
`2n + 1`. -/
theorem exists_finrank_eq_two_mul_add_one (S : AlmostContactStructure V) :
    ∃ n : ℕ, Module.finrank ℝ V = 2 * n + 1 := by
  obtain ⟨n, hn⟩ := S.kerAlmostComplex.even_finrank_real
  have hdim := Submodule.finrank_add_eq_of_isCompl S.isCompl_ker_η_span_ξ
  have hξ : Module.finrank ℝ (ℝ ∙ S.ξ) = 1 := finrank_span_singleton S.ξ_ne_zero
  exact ⟨n, by omega⟩

theorem odd_finrank (S : AlmostContactStructure V) : Odd (Module.finrank ℝ V) :=
  let ⟨n, hn⟩ := S.exists_finrank_eq_two_mul_add_one; ⟨n, hn⟩

theorem finrank_ker_η (S : AlmostContactStructure V) :
    Module.finrank ℝ (LinearMap.ker S.η) = Module.finrank ℝ V - 1 := by
  have hdim := Submodule.finrank_add_eq_of_isCompl S.isCompl_ker_η_span_ξ
  have hξ : Module.finrank ℝ (ℝ ∙ S.ξ) = 1 := finrank_span_singleton S.ξ_ne_zero
  omega

/-- The endomorphism `φ` of any almost contact structure on a finite-dimensional real vector space
is **traceless**: `tr(φ) = 0`. -/
theorem trace_φ_eq_zero (S : AlmostContactStructure V) : LinearMap.trace ℝ V S.φ = 0 := by
  obtain ⟨n, b, hb⟩ := S.kerAlmostComplex.exists_basis_apply_one_eq
  let eker : (LinearMap.ker S.η × (ℝ ∙ S.ξ)) ≃ₗ[ℝ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.ker S.η) (ℝ ∙ S.ξ) S.isCompl_ker_η_span_ξ
  let bξ : Module.Basis Unit ℝ (ℝ ∙ S.ξ) :=
    (Module.Basis.singleton Unit ℝ).map (LinearEquiv.toSpanNonzeroSingleton ℝ V S.ξ S.ξ_ne_zero)
  let c : Module.Basis ((Fin n × Fin 2) ⊕ Unit) ℝ V := (b.prod bξ).map eker
  rw [LinearMap.trace_eq_matrix_trace ℝ c]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have hleft : ∑ i : Fin n × Fin 2, c.repr (S.φ (c (Sum.inl i))) (Sum.inl i) = 0 := by
    refine Finset.sum_eq_zero fun ⟨k, a⟩ _ ↦ ?_
    have hc (p : Fin n × Fin 2) : c (Sum.inl p) = (b p : V) := by simp [c, eker]
    fin_cases a
    · change (c.repr (S.φ (c (Sum.inl (k, 0))))) (Sum.inl (k, 0)) = 0
      have hmap : S.φ (c (Sum.inl (k, 0))) = c (Sum.inl (k, 1)) := by rw [hc, hc, hb k]; rfl
      rw [hmap, c.repr_self]; simp
    · change (c.repr (S.φ (c (Sum.inl (k, 1))))) (Sum.inl (k, 1)) = 0
      have hmap : S.φ (c (Sum.inl (k, 1))) = -c (Sum.inl (k, 0)) := by
        rw [hc, hc, hb k]; exact congrArg Subtype.val (S.kerAlmostComplex.apply_apply (b (k, 0)))
      rw [hmap, map_neg, FunLike.coe_neg, Pi.neg_apply, c.repr_self]; simp
  have hright : ∑ u : Unit, c.repr (S.φ (c (Sum.inr u))) (Sum.inr u) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hcu : c (Sum.inr u) = S.ξ := by simp [c, eker, bξ]
    rw [hcu, S.φ_ξ, map_zero, FunLike.coe_zero, Pi.zero_apply]
  rw [hleft, hright, add_zero]

namespace IsBMetric
variable {S : AlmostContactStructure V} {g : LinearMap.BilinForm ℝ V}

theorem metricSharp_η (hg : S.IsBMetric g) : g.metricSharp hg.nondegenerate S.η = S.ξ :=
  ((LinearMap.BilinForm.eq_metricSharp_iff hg.nondegenerate S.ξ S.η).2 hg.apply_ξ_left).symm

theorem metricOp_associatedBMetric_self (hg : S.IsBMetric g) :
    g.metricOp hg.nondegenerate (S.associatedBMetric g) = S.fwdAssociatedEndo := by
  rw [hg.associatedBMetric_eq_compLeft, LinearMap.BilinForm.metricOp_compLeft]

theorem metricSharp_associatedBMetric (hg : S.IsBMetric g) (α : Module.Dual ℝ V) :
    (S.associatedBMetric g).metricSharp hg.nondegenerate_associatedBMetric α =
      S.associatedEndo (g.metricSharp hg.nondegenerate α) := by
  refine ((LinearMap.BilinForm.eq_metricSharp_iff hg.nondegenerate_associatedBMetric _ α).2
    fun v ↦ ?_).symm
  rw [hg.associatedBMetric_eq_compLeft, LinearMap.BilinForm.compLeft_apply,
    S.fwdAssociatedEndo_associatedEndo, LinearMap.BilinForm.apply_metricSharp_apply]

theorem metricOp_associatedBMetric (hg : S.IsBMetric g) (B : LinearMap.BilinForm ℝ V) :
    (S.associatedBMetric g).metricOp hg.nondegenerate_associatedBMetric B =
      S.associatedEndo.comp (g.metricOp hg.nondegenerate B) := by
  refine ((LinearMap.BilinForm.eq_metricOp_iff hg.nondegenerate_associatedBMetric B _).2
    fun u v ↦ ?_).symm
  rw [LinearMap.comp_apply, hg.associatedBMetric_eq_compLeft, LinearMap.BilinForm.compLeft_apply,
    S.fwdAssociatedEndo_associatedEndo, LinearMap.BilinForm.apply_metricOp_apply]

/-- `tr_g(g̃) = 1`. -/
theorem metricTrace_associatedBMetric_self (hg : S.IsBMetric g) :
    g.metricTrace hg.nondegenerate (S.associatedBMetric g) = 1 := by
  rw [LinearMap.BilinForm.metricTrace_def, hg.metricOp_associatedBMetric_self,
    fwdAssociatedEndo_def, map_add, S.trace_φ_eq_zero, zero_add, LinearMap.trace_smulRight, S.η_ξ]

/-- `tr_g(η ⊗ η) = 1`. -/
theorem metricTrace_etaMulEta (hg : S.IsBMetric g) :
    g.metricTrace hg.nondegenerate (S.η.smulRight S.η) = 1 := by
  rw [LinearMap.BilinForm.metricTrace_smulRight, hg.metricSharp_η, S.η_ξ]

/-- `tr_{g̃}(g) = 1`. -/
theorem metricTrace_associatedBMetric_g (hg : S.IsBMetric g) :
    (S.associatedBMetric g).metricTrace hg.nondegenerate_associatedBMetric g = 1 := by
  rw [LinearMap.BilinForm.metricTrace_def, hg.metricOp_associatedBMetric,
    LinearMap.BilinForm.metricOp_self, LinearMap.comp_id, associatedEndo_def, map_add, map_neg,
    S.trace_φ_eq_zero, neg_zero, zero_add, LinearMap.trace_smulRight, S.η_ξ]

/-- `tr_{g̃}(η ⊗ η) = 1`. -/
theorem metricTrace_associatedBMetric_etaMulEta (hg : S.IsBMetric g) :
    (S.associatedBMetric g).metricTrace hg.nondegenerate_associatedBMetric
      (S.η.smulRight S.η) = 1 := hg.isBMetric_associatedBMetric.metricTrace_etaMulEta

/-- **Linear independence of `{g, g̃, η ⊗ η}`** whenever `dim V ≥ 2` (`n ≥ 1`). -/
theorem eq_zero_of_linear_comb (hg : S.IsBMetric g) (hdim : 2 ≤ Module.finrank ℝ V) {a b c : ℝ}
    (h : ∀ u v : V, a * g u v + b * S.associatedBMetric g u v + c * (S.η u * S.η v) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker S.η) := by rw [S.finrank_ker_η]; omega
  have : Nontrivial (LinearMap.ker S.η) := Module.nontrivial_of_finrank_pos (R := ℝ) hker_pos
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : LinearMap.ker S.η)
  have huη : S.η u = 0 := LinearMap.mem_ker.mp hu
  have hlin : a • u + b • S.φ u = 0 := hg.nondegenerate.1 _ fun v ↦ by
    have hcomb := h u v
    rw [associatedBMetric_apply, huη, zero_mul, add_zero, mul_zero, add_zero,
      ← hg.apply_φ_left] at hcomb
    simpa [map_add, map_smul, smul_eq_mul] using hcomb
  have hlinφ : a • S.φ u + b • (-u) = 0 := by
    simpa [map_add, map_smul, S.φ_apply_φ, huη] using congrArg S.φ hlin
  have hsq : (a ^ 2 + b ^ 2) • u = 0 :=
    calc (a ^ 2 + b ^ 2) • u = a • (a • u + b • S.φ u) - b • (a • S.φ u + b • (-u)) := by module
      _ = 0 := by rw [hlin, hlinφ, smul_zero, smul_zero, sub_self]
  have hab0 : a ^ 2 + b ^ 2 = 0 :=
    (smul_eq_zero.mp hsq).resolve_right (fun h0 ↦ hu0 (Subtype.ext h0))
  have ha : a = 0 := by nlinarith
  have hb : b = 0 := by nlinarith
  have hξ := h S.ξ S.ξ
  rw [ha, hb, zero_mul, zero_mul, zero_add, zero_add, S.η_ξ, mul_one, mul_one] at hξ
  exact ⟨ha, hb, hξ⟩

private theorem sigPos_and_sigNeg_aux (hg : S.IsBMetric g) :
    sigPos g.toQuadraticMap = (Module.finrank ℝ V - 1) / 2 + 1 ∧
      sigNeg g.toQuadraticMap = (Module.finrank ℝ V - 1) / 2 := by
  let W := LinearMap.ker S.η; let L := (ℝ ∙ S.ξ)
  let Qker : QuadraticForm ℝ W := (g.restrict W).toQuadraticMap
  let Qline : QuadraticForm ℝ L := (g.restrict L).toQuadraticMap
  let e : (W × L) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl W L S.isCompl_ker_η_span_ξ
  have hisom : QuadraticMap.Equivalent (Qker.prod Qline) g.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := e, map_app' := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦ ?_ }⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have huw : g u (c • S.ξ) = 0 := by
      rw [map_smul, smul_eq_mul, hg.apply_ξ_right, LinearMap.mem_ker.mp hu, mul_zero]
    have hwu : g (c • S.ξ) u = 0 := by rw [hg.apply_comm, huw]
    change g (u + c • S.ξ) (u + c • S.ξ) = g u u + g (c • S.ξ) (c • S.ξ)
    simp only [map_add, LinearMap.add_apply, huw, hwu]; ring
  have hQker_eq : sigNeg Qker = sigPos Qker :=
    QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg Qker S.kerAlmostComplex.linearEquiv
      fun ⟨u, hu⟩ ↦ by
      change g (S.φ u) (S.φ u) = -g u u
      rw [hg.apply_φ_φ, LinearMap.mem_ker.mp hu, mul_zero, add_zero]
  have hQker_sum : sigPos Qker + sigNeg Qker = Module.finrank ℝ W :=
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qker
      (hg.nondegenerate_restrict_ker.toQuadraticMap
        (LinearMap.BilinForm.isSymm_iff_flip.mp ⟨fun u v ↦ hg.apply_comm u v⟩))
  have hQline_posDef : Qline.PosDef := by
    rintro ⟨w, hw⟩ hne; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hc : c ≠ 0 := by rintro rfl; exact hne (Subtype.ext (by simp))
    change 0 < g (c • S.ξ) (c • S.ξ)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hg.apply_ξ_ξ, mul_one]
    exact mul_self_pos.mpr hc
  have ⟨hQline_neg, hQline_rad⟩ :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qline).1 hQline_posDef
  have hQline_sum : sigPos Qline + sigNeg Qline = Module.finrank ℝ L :=
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qline
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hQline_rad)
  have hLdim : Module.finrank ℝ L = 1 := finrank_span_singleton S.ξ_ne_zero
  have hWdim : Module.finrank ℝ W = Module.finrank ℝ V - 1 := S.finrank_ker_η
  obtain ⟨n, hn⟩ := S.exists_finrank_eq_two_mul_add_one
  have hp : sigPos g.toQuadraticMap = sigPos Qker + sigPos Qline := by
    rw [← hisom.sigPos_eq, QuadraticForm.sigPos_prod]
  have hm : sigNeg g.toQuadraticMap = sigNeg Qker + sigNeg Qline := by
    rw [← hisom.sigNeg_eq, QuadraticForm.sigNeg_prod]
  omega

/-- The positive inertia index of any B-metric is `(dim V - 1) / 2 + 1`. -/
theorem sigPos_eq (hg : S.IsBMetric g) :
    sigPos g.toQuadraticMap = (Module.finrank ℝ V - 1) / 2 + 1 := hg.sigPos_and_sigNeg_aux.1
/-- The negative inertia index of any B-metric is `(dim V - 1) / 2`. -/
theorem sigNeg_eq (hg : S.IsBMetric g) :
    sigNeg g.toQuadraticMap = (Module.finrank ℝ V - 1) / 2 := hg.sigPos_and_sigNeg_aux.2
/-- **Signature Theorem**: every B-metric on a `(2n + 1)`-dimensional real space has signature
`(n + 1, n)`. -/
theorem sigPos_and_sigNeg (hg : S.IsBMetric g) {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n + 1) :
    sigPos g.toQuadraticMap = n + 1 ∧ sigNeg g.toQuadraticMap = n := by
  have ⟨hp, hneg⟩ := hg.sigPos_and_sigNeg_aux; rw [hdim] at hp hneg; omega
theorem sigPos_associatedBMetric (hg : S.IsBMetric g) :
    sigPos (S.associatedBMetric g).toQuadraticMap = (Module.finrank ℝ V - 1) / 2 + 1 :=
  hg.isBMetric_associatedBMetric.sigPos_eq
theorem sigNeg_associatedBMetric (hg : S.IsBMetric g) :
    sigNeg (S.associatedBMetric g).toQuadraticMap = (Module.finrank ℝ V - 1) / 2 :=
  hg.isBMetric_associatedBMetric.sigNeg_eq

end IsBMetric
end FiniteDim
end TauCeti.AlmostContactStructure

/-! ### 2. Smooth Almost Contact B-Metric Structures on Manifolds -/

namespace TauCeti.Manifold

section Definition
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **almost contact B-metric (Norden-contact) structure** `(φ, ξ, η, g)` on a
finite-dimensional smooth manifold `M`, built directly on `TauCeti.AlmostContactStructure` and
`ContMDiffNondegenerateMetric`. -/
structure AlmostContactBMetricStructure where
  /-- The underlying pointwise almost contact structure at each point. -/
  toAlmostContact : ∀ x : M, TauCeti.AlmostContactStructure (TangentSpace I x)
  /-- The smooth symmetric nondegenerate B-metric `g`. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Smoothness of the characteristic (Reeb) vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toAlmostContact x).ξ)
  /-- Smoothness of `φ` as a section of `Hom(TM, TM)`. -/
  contMDiff_φ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (toAlmostContact x).φ.toContinuousLinearMap)
  /-- B-metric compatibility `g(φ u, φ v) = -g(u, v) + η(u) η(v)`. -/
  metric_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    metric x ((toAlmostContact x).φ u) ((toAlmostContact x).φ v) =
      -metric x u v + (toAlmostContact x).η u * (toAlmostContact x).η v

end Definition

namespace AlmostContactBMetricStructure

section Core
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Half-dimension `n = (dim M - 1) / 2` of an almost contact B-metric manifold. -/
def halfDim : AlmostContactBMetricStructure I M → ℕ := fun _ ↦ (Module.finrank ℝ E - 1) / 2
theorem halfDim_def (S : AlmostContactBMetricStructure I M) :
    S.halfDim = (Module.finrank ℝ E - 1) / 2 := by rfl

variable (S : AlmostContactBMetricStructure I M)

/-- The `(1, 1)`-tensor field `φ` at `x : M`. -/
@[expose] def φ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toAlmostContact x).φ
/-- The characteristic (Reeb) vector field `ξ`. -/
@[expose] def ξ (x : M) : TangentSpace I x := (S.toAlmostContact x).ξ
/-- The contact `1`-form `η` at `x : M`. -/
@[expose] def η (x : M) : Module.Dual ℝ (TangentSpace I x) := (S.toAlmostContact x).η
/-- Continuous-linear-map view of `φ` at `x : M`. -/
@[expose] def φCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.toAlmostContact x).φ.toContinuousLinearMap
/-- Continuous-linear-map view of `η` at `x : M`, realized via `g(ξ, ·)`. -/
def ηCLM (x : M) : TangentSpace I x →L[ℝ] ℝ := S.metric x (S.ξ x)
/-- The continuous bilinear form field `η ⊗ η`. -/
def etaTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (S.ηCLM x).smulRight (S.ηCLM x)
/-- Horizontal projection `u ↦ u - η u • ξ = -φ² u` at `x : M`. -/
@[expose] def horizProj (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.toAlmostContact x).horizProj

theorem φ_def (x : M) : S.φ x = (S.toAlmostContact x).φ := by rfl
theorem ξ_def (x : M) : S.ξ x = (S.toAlmostContact x).ξ := by rfl
theorem η_def (x : M) : S.η x = (S.toAlmostContact x).η := by rfl
theorem φCLM_def (x : M) : S.φCLM x = (S.toAlmostContact x).φ.toContinuousLinearMap := by rfl
theorem ηCLM_def (x : M) : S.ηCLM x = S.metric x (S.ξ x) := by rfl
theorem etaTensor_def (x : M) : S.etaTensor x = (S.ηCLM x).smulRight (S.ηCLM x) := by rfl
theorem horizProj_def (x : M) : S.horizProj x = (S.toAlmostContact x).horizProj := by rfl

/-- Two almost contact B-metric structures with the same `(φ, ξ, η, g)` are equal. -/
@[ext] theorem ext {S₁ S₂ : AlmostContactBMetricStructure I M}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) (hg : ∀ x u v, S₁.metric x u v = S₂.metric x u v) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨funext fun x ↦ TauCeti.AlmostContactStructure.ext (hφ x) (hξ x) (hη x),
    ContMDiffNondegenerateMetric.ext hg⟩

theorem isBMetric (x : M) : (S.toAlmostContact x).IsBMetric (S.metric x).toBilinForm :=
  ⟨S.metric.symm x, S.metric.nondegenerate x, S.metric_φ_φ x⟩

@[simp, grind =] theorem φCLM_apply (x : M) (u : TangentSpace I x) : S.φCLM x u = S.φ x u := by rfl
@[simp, grind =] theorem φ_apply_φ (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + S.η x u • S.ξ x := (S.toAlmostContact x).φ_apply_φ u
@[simp, grind =] theorem η_ξ (x : M) : S.η x (S.ξ x) = 1 := (S.toAlmostContact x).η_ξ
@[simp, grind =] theorem φ_ξ (x : M) : S.φ x (S.ξ x) = 0 := (S.toAlmostContact x).φ_ξ
@[simp, grind =] theorem η_φ (x : M) (u : TangentSpace I x) :
    S.η x (S.φ x u) = 0 := (S.toAlmostContact x).η_φ u
@[simp, grind =] theorem metric_apply_ξ (x : M) (u : TangentSpace I x) :
    S.metric x u (S.ξ x) = S.η x u := (S.isBMetric x).apply_ξ_right u
@[simp, grind =] theorem metric_ξ_apply (x : M) (u : TangentSpace I x) :
    S.metric x (S.ξ x) u = S.η x u := (S.isBMetric x).apply_ξ_left u
@[grind =] theorem metric_ξ_ξ (x : M) :
    S.metric x (S.ξ x) (S.ξ x) = 1 := (S.isBMetric x).apply_ξ_ξ
theorem metric_φ_apply (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) v = S.metric x u (S.φ x v) := (S.isBMetric x).apply_φ_left u v
theorem metric_φ_φ' (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) (S.φ x v) = -S.metric x u v + S.η x u * S.η x v := S.metric_φ_φ x u v
@[simp, grind =] theorem ηCLM_apply (x : M) (u : TangentSpace I x) :
    S.ηCLM x u = S.η x u := S.metric_ξ_apply x u
@[simp, grind =] theorem etaTensor_apply (x : M) (u v : TangentSpace I x) :
    S.etaTensor x u v = S.η x u * S.η x v := by simp [etaTensor_def, smul_eq_mul]
@[simp, grind =] theorem horizProj_apply (x : M) (u : TangentSpace I x) :
    S.horizProj x u = u - S.η x u • S.ξ x := by rfl
@[grind =] theorem horizProj_ξ (x : M) : S.horizProj x (S.ξ x) = 0 :=
  (S.toAlmostContact x).horizProj_ξ
@[grind =] theorem η_horizProj (x : M) (u : TangentSpace I x) :
    S.η x (S.horizProj x u) = 0 := (S.toAlmostContact x).η_horizProj u
@[grind =] theorem φ_horizProj (x : M) (u : TangentSpace I x) :
    S.φ x (S.horizProj x u) = S.φ x u := (S.toAlmostContact x).φ_horizProj u
theorem horizProj_add_smul_ξ (x : M) (u : TangentSpace I x) :
    S.horizProj x u + S.η x u • S.ξ x = u := (S.toAlmostContact x).horizProj_add_smul_ξ u

/-- On any nonempty almost contact B-metric manifold, `dim M = 2 * halfDim + 1`. -/
theorem finrank_eq_two_mul_halfDim_add_one [Nonempty M] :
    Module.finrank ℝ E = 2 * S.halfDim + 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  obtain ⟨n, hn⟩ := (S.toAlmostContact x).exists_finrank_eq_two_mul_add_one
  change Module.finrank ℝ E = 2 * n + 1 at hn; rw [halfDim_def]; omega

/-- At every point `x : M`, `S.metric` has signature `(halfDim + 1, halfDim)`. -/
theorem signature_metric (x : M) : S.metric.signature x = (S.halfDim + 1, S.halfDim) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, (S.isBMetric x).sigPos_eq, halfDim_def]
        rfl)
    (by rw [ContMDiffNondegenerateMetric.signature_snd, (S.isBMetric x).sigNeg_eq, halfDim_def]
        rfl)

theorem contMDiff_φ_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.φ x (X x)) := S.contMDiff_φ.clm_bundle_apply hX
theorem contMDiff_ηCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.ηCLM x)) :=
  S.metric.contMDiff.clm_bundle_apply S.contMDiff_ξ
theorem contMDiff_η_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := by
  rw [show (fun x ↦ S.η x (X x)) = fun x ↦ S.metric x (S.ξ x) (X x) from
    funext fun x ↦ (S.metric_ξ_apply x (X x)).symm]
  exact fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((S.contMDiff_ηCLM x).clm_bundle_apply (hX x))).2
theorem mdifferentiableAt_ξ (x : M) : MDiffAt (T% S.ξ) x :=
  S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)
theorem mdifferentiableAt_φ (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.φCLM y)) x :=
  (S.contMDiff_φ x).mdifferentiableAt (by simp)
theorem mdifferentiableAt_φ_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.φ y (Y y)) x :=
  (S.mdifferentiableAt_φ x).clm_bundle_apply hY
theorem mdifferentiableAt_η_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ S.η y (Y y)) x := by
  rw [show (fun y ↦ S.η y (Y y)) = fun y ↦ S.metric y (S.ξ y) (Y y) from
    funext fun y ↦ (S.metric_ξ_apply y (Y y)).symm]
  exact S.metric.mdifferentiableAt_apply (by simp) (S.mdifferentiableAt_ξ x) hY

/-- The tensor product `η ⊗ η` is a smooth section of the bundle of continuous bilinear forms. -/
theorem contMDiff_etaTensor :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (S.etaTensor x)) := by
  intro x
  have hη : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (S.ηCLM y)) x := S.contMDiff_ηCLM x
  rw [contMDiffAt_section_iff] at hη ⊢
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hp := ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contMDiffAt
    hη).clm_apply hη
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  ext u w
  have hyc : y ∈ (chartAt H x).source := by simpa [TangentBundle.trivializationAt_baseSet] using hy
  simp [-ηCLM_apply, etaTensor_def, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    hyc]

private theorem associatedMetric_bilin_eq (x : M) :
    ((S.metric x).comp (S.φCLM x) + S.etaTensor x).toBilinForm =
      (S.toAlmostContact x).associatedBMetric (S.metric x).toBilinForm := by
  ext u v
  simp only [ContinuousLinearMap.toBilinForm_apply, add_apply, ContinuousLinearMap.comp_apply,
    S.φCLM_apply, S.etaTensor_apply, S.metric_φ_apply]
  rfl

/-- The **associated (twin) smooth B-metric** `g̃(u, v) = g(u, φ v) + η(u) η(v)`. -/
def associatedMetric : ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    ⟨fun x ↦ (S.metric x).comp (S.φCLM x) + S.etaTensor x,
      (S.metric.contMDiff.clm_bundle_comp S.contMDiff_φ).add_section S.contMDiff_etaTensor⟩
  symm x := by
    change ((S.metric x).comp (S.φCLM x) + S.etaTensor x).toBilinForm.IsSymm
    rw [S.associatedMetric_bilin_eq]; exact (S.isBMetric x).isSymm_associatedBMetric
  nondegenerate x := by
    change ((S.metric x).comp (S.φCLM x) + S.etaTensor x).toBilinForm.Nondegenerate
    rw [S.associatedMetric_bilin_eq]; exact (S.isBMetric x).nondegenerate_associatedBMetric

theorem associatedMetric_def (x : M) :
    S.associatedMetric x = (S.metric x).comp (S.φCLM x) + S.etaTensor x := by rfl
@[simp, grind =] theorem associatedMetric_apply (x : M) (u v : TangentSpace I x) :
    S.associatedMetric x u v = S.metric x u (S.φ x v) + S.η x u * S.η x v := by
  rw [S.associatedMetric_def, add_apply, add_apply, ContinuousLinearMap.comp_apply,
    S.φCLM_apply, S.etaTensor_apply, S.metric_φ_apply]
theorem associatedMetric_toBilinForm (x : M) :
    (S.associatedMetric x).toBilinForm =
      (S.toAlmostContact x).associatedBMetric (S.metric x).toBilinForm :=
  S.associatedMetric_bilin_eq x
theorem associatedMetric_isBMetric (x : M) :
    (S.toAlmostContact x).IsBMetric (S.associatedMetric x).toBilinForm := by
  rw [S.associatedMetric_toBilinForm]; exact (S.isBMetric x).isBMetric_associatedBMetric

/-- The twin B-metric `g̃` also has signature `(halfDim + 1, halfDim)` at every point. -/
theorem signature_associatedMetric (x : M) :
    S.associatedMetric.signature x = (S.halfDim + 1, S.halfDim) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst,
      (S.associatedMetric_isBMetric x).sigPos_eq, halfDim_def]; rfl)
    (by rw [ContMDiffNondegenerateMetric.signature_snd,
      (S.associatedMetric_isBMetric x).sigNeg_eq, halfDim_def]; rfl)

/-- Replacing `g` with `g̃` yields a smooth almost contact B-metric structure `(φ, ξ, η, g̃)`. -/
def toAssociatedStructure : AlmostContactBMetricStructure I M where
  toAlmostContact := S.toAlmostContact; metric := S.associatedMetric
  contMDiff_ξ := S.contMDiff_ξ; contMDiff_φ := S.contMDiff_φ
  metric_φ_φ x u v := (S.associatedMetric_isBMetric x).apply_φ_φ u v

/-! ### 3. Levi-Civita Connection and Fundamental `(0, 3)`-Tensor `F` -/

/-- The Levi-Civita connection `∇` of the B-metric `S.metric`. -/
def cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) := S.metric.leviCivitaConnection
theorem cov_def : S.cov = S.metric.leviCivitaConnection := by rfl
theorem isLeviCivitaConnection : S.metric.IsLeviCivitaConnection S.cov :=
  S.metric.isLeviCivitaConnection_leviCivitaConnection
theorem isMetricCompatible : S.metric.IsMetricCompatible S.cov :=
  S.isLeviCivitaConnection.isMetricCompatible
instance instContMDiffCovariantDerivative : ContMDiffCovariantDerivative S.cov ∞ :=
  S.isLeviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- The covariant derivative `∇φ` at `x : M`, viewed as `u ↦ v ↦ (∇_u φ)(v)`. -/
def covDerivPhi (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.cov.hom S.cov S.φCLM x).toLinearMap₁₂
theorem covDerivPhi_def (x : M) :
    S.covDerivPhi x = (S.cov.hom S.cov S.φCLM x).toLinearMap₁₂ := by rfl
theorem covDerivPhi_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivPhi x u (Y x) = S.cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (S.cov Y x u) :=
  S.cov.hom_apply S.cov (S.mdifferentiableAt_φ x) hY u

/-- The fundamental `(0, 3)`-tensor `F(u, v, w) = g((∇_u φ) v, w)`. -/
def tensorF (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (S.covDerivPhi x).compr₂ (S.metric x).toBilinForm
theorem tensorF_def (x : M) :
    S.tensorF x = (S.covDerivPhi x).compr₂ (S.metric x).toBilinForm := by rfl
theorem tensorF_apply_eq (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.metric x (S.covDerivPhi x u v) w := by rfl
theorem tensorF_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u w : TangentSpace I x) :
    S.tensorF x u (Y x) w =
      S.metric x (S.cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (S.cov Y x u)) w := by
  rw [tensorF_apply_eq, S.covDerivPhi_apply hY u]

/-- Since `g(ξ, ξ) = 1`, `∇_u ξ` is `g`-orthogonal to `ξ`: `η(∇_u ξ) = 0`. -/
@[simp, grind =] theorem η_cov_ξ (x : M) (u : TangentSpace I x) : S.η x (S.cov S.ξ x u) = 0 := by
  have hm := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_ξ x) u
  have hc : (fun y ↦ S.metric y (S.ξ y) (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.metric_ξ_ξ
  rw [hc, mvfderiv_const, zero_apply, S.metric_apply_ξ, S.metric_ξ_apply] at hm; linarith

/-- `(∇_u φ)(ξ) = -φ(∇_u ξ)`. -/
@[simp, grind =] theorem covDerivPhi_ξ (x : M) (u : TangentSpace I x) :
    S.covDerivPhi x u (S.ξ x) = -S.φ x (S.cov S.ξ x u) := by
  have hzero : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  rw [S.covDerivPhi_apply (S.mdifferentiableAt_ξ x) u, hzero, S.cov.zero, Pi.zero_apply,
    zero_apply, zero_sub]

/-- **Symmetry of `F` in its last two slots**: `F(u, v, w) = F(u, w, v)`. -/
theorem tensorF_comm_right (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.tensorF x u w v := by
  let Y := extend E v; let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hm1 := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_φ_apply hY) hZ u
  have hm2 := S.isMetricCompatible.mvfderiv_eq hY (S.mdifferentiableAt_φ_apply hZ) u
  rw [show (fun y ↦ S.metric y (S.φ y (Y y)) (Z y)) =
      fun y ↦ S.metric y (Y y) (S.φ y (Z y)) from funext fun y ↦ S.metric_φ_apply y _ _] at hm1
  have heq := hm1.symm.trans hm2
  have hv : Y x = v := extend_apply_self ..; have hw : Z x = w := extend_apply_self ..
  rw [hv, hw] at heq
  rw [← hv, ← hw, S.tensorF_apply hY u (Z x), S.tensorF_apply hZ u (Y x), hv, hw]
  simp only [map_sub, sub_apply]
  have h1 := S.metric_φ_apply x (S.cov Y x u) w
  have h2 : S.metric x (S.φ x v) (S.cov Z x u) = S.metric x (S.φ x (S.cov Z x u)) v := by
    rw [S.metric.apply_comm, S.metric_φ_apply x _ v]
  have h3 := S.metric.apply_comm x v (S.cov (fun y ↦ S.φ y (Z y)) x u)
  linarith

@[grind =] theorem tensorF_ξ_ξ (x : M) (u : TangentSpace I x) :
    S.tensorF x u (S.ξ x) (S.ξ x) = 0 := by
  rw [tensorF_apply_eq, S.covDerivPhi_ξ, map_neg, neg_apply, S.metric_apply_ξ, S.η_φ, neg_zero]
theorem tensorF_apply_ξ_eq (x : M) (u v : TangentSpace I x) :
    S.tensorF x u v (S.ξ x) = -S.metric x (S.cov S.ξ x u) (S.φ x v) := by
  rw [S.tensorF_comm_right, tensorF_apply_eq, S.covDerivPhi_ξ, map_neg, neg_apply,
    S.metric_φ_apply]
theorem tensorF_ξ_apply_eq (x : M) (u v : TangentSpace I x) :
    S.tensorF x u (S.ξ x) v = -S.metric x (S.cov S.ξ x u) (S.φ x v) := by
  rw [S.tensorF_comm_right, S.tensorF_apply_ξ_eq]
/-- `F(u, φ v, ξ) = g(∇_u ξ, v)`. -/
theorem tensorF_φ_left_ξ (x : M) (u v : TangentSpace I x) :
    S.tensorF x u (S.φ x v) (S.ξ x) = S.metric x (S.cov S.ξ x u) v := by
  rw [S.tensorF_apply_ξ_eq, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
    S.metric_apply_ξ, S.η_cov_ξ, mul_zero, add_zero, neg_neg]
theorem tensorF_φ_right_ξ (x : M) (u v : TangentSpace I x) :
    S.tensorF x u (S.ξ x) (S.φ x v) = S.metric x (S.cov S.ξ x u) v := by
  rw [S.tensorF_comm_right, S.tensorF_φ_left_ξ]

/-- **Covariant derivative of `η`**: `(∇_u η)(Y) = u(η(Y)) - η(∇_u Y) = g(∇_u ξ, Y)`. -/
theorem covDerivEta_eq {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u) =
      S.metric x (S.cov S.ξ x u) (Y x) := by
  rw [show (fun y ↦ S.η y (Y y)) = fun y ↦ S.metric y (S.ξ y) (Y y) from
    funext fun y ↦ (S.metric_ξ_apply y (Y y)).symm,
    S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_ξ x) hY u, S.metric_ξ_apply]; ring

theorem covDerivEta_eq_tensorF {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u) =
      S.tensorF x u (S.φ x (Y x)) (S.ξ x) := by rw [S.covDerivEta_eq hY u, S.tensorF_φ_left_ξ]

/-- Differentiated `φ² = -id + η ⊗ ξ` identity:
`(∇_u φ)(φ v) + φ((∇_u φ)(v)) = g(∇_u ξ, v) • ξ + η(v) • ∇_u ξ`. -/
theorem covDerivPhi_φ_add_φ_covDerivPhi (x : M) (u v : TangentSpace I x) :
    S.covDerivPhi x u (S.φ x v) + S.φ x (S.covDerivPhi x u v) =
      S.metric x (S.cov S.ξ x u) v • S.ξ x + S.η x v • S.cov S.ξ x u := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hηY : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY
  have hneg_eq : (-Y) = (fun _ : M ↦ (-1 : ℝ)) • Y := by ext y; simp
  have hneg : MDiffAt (T% (-Y)) x :=
    hneg_eq ▸ (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section hY
  have hcov := S.cov.isCovariantDerivativeOnUniv
  have hcov_neg : S.cov (-Y) x u = -S.cov Y x u := by
    rw [hneg_eq, hcov.leibniz hY (mdifferentiableAt_const (c := (-1 : ℝ))) (Set.mem_univ x)]
    simp [mvfderiv_const]
  have hderiv : S.cov (fun y ↦ S.φ y (S.φ y (Y y))) x u =
      -S.cov Y x u + (mvfderiv I (fun y ↦ S.η y (Y y)) x u • S.ξ x +
        S.η x (Y x) • S.cov S.ξ x u) := by
    rw [show (fun y ↦ S.φ y (S.φ y (Y y))) = (-Y) + (fun y ↦ S.η y (Y y)) • S.ξ from
      funext fun y ↦ S.φ_apply_φ y (Y y),
      hcov.add hneg (hηY.smul_section (S.mdifferentiableAt_ξ x)) (Set.mem_univ x), add_apply,
      hcov.leibniz (S.mdifferentiableAt_ξ x) hηY (Set.mem_univ x), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hcov_neg, add_comm (S.η x (Y x) • S.cov S.ξ x u)]
  have hv : Y x = v := extend_apply_self ..
  have h1 := S.covDerivPhi_apply hφY u; have h2 := S.covDerivPhi_apply hY u
  have hηeq := S.covDerivEta_eq hY u
  rw [hv] at h1 h2 hηeq hderiv
  rw [h1, h2, map_sub, S.φ_apply_φ, hderiv]
  have hsm : mvfderiv I (fun y ↦ S.η y (Y y)) x u • S.ξ x - S.η x (S.cov Y x u) • S.ξ x =
      S.metric x (S.cov S.ξ x u) v • S.ξ x := by rw [← sub_smul, hηeq]
  rw [← hsm]; abel

/-- **Fundamental identity** for `F`:
`F(u, v, w) = F(u, φ v, φ w) + η(v) F(u, ξ, w) + η(w) F(u, v, ξ)`. -/
theorem tensorF_eq_tensorF_φ_φ (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w =
      S.tensorF x u (S.φ x v) (S.φ x w) + S.η x v * S.tensorF x u (S.ξ x) w +
        S.η x w * S.tensorF x u v (S.ξ x) := by
  have h := congrArg (fun a ↦ S.metric x a (S.φ x w)) (S.covDerivPhi_φ_add_φ_covDerivPhi x u v)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply, S.η_φ,
    mul_zero, zero_add] at h
  have hφφ := S.metric_φ_φ' x (S.covDerivPhi x u v) w
  have hξw : S.metric x (S.cov S.ξ x u) (S.φ x w) = -S.tensorF x u (S.ξ x) w := by
    linarith [S.tensorF_ξ_apply_eq x u w]
  have hηd : S.η x (S.covDerivPhi x u v) = S.tensorF x u v (S.ξ x) := by
    rw [← S.metric_apply_ξ]; exact (S.tensorF_apply_eq x u v (S.ξ x)).symm
  rw [← S.tensorF_apply_eq, hφφ, ← S.tensorF_apply_eq, hηd, hξw] at h; linarith

theorem tensorF_φ_φ (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u (S.φ x v) (S.φ x w) =
      S.tensorF x u v w - S.η x v * S.tensorF x u (S.ξ x) w -
        S.η x w * S.tensorF x u v (S.ξ x) := by linarith [S.tensorF_eq_tensorF_φ_φ x u v w]

/-- An almost contact B-metric manifold is **cosymplectic** (class `𝓕₀`) if `F = 0` everywhere. -/
def IsCosymplectic : Prop := ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0
theorem isCosymplectic_def :
    S.IsCosymplectic ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 := Iff.rfl
@[simp, grind =] theorem isCosymplectic_iff :
    S.IsCosymplectic ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 := Iff.rfl
theorem isCosymplectic_iff_covDerivPhi_eq_zero :
    S.IsCosymplectic ↔ ∀ (x : M) (u v : TangentSpace I x), S.covDerivPhi x u v = 0 :=
  ⟨fun h x u v ↦ (S.metric.nondegenerate x).1 _ fun w ↦ h x u v w,
   fun h x u v w ↦ by rw [tensorF_apply_eq, h x u v, map_zero, zero_apply]⟩

/-! ### 4. Basis-Free Lee 1-Forms (`θ`, `θ_full`, `θ^*`, `ω`) -/

/-- The Lee `1`-form `ω(z) = F(ξ, ξ, z)`. -/
def leeFormOmega (x : M) : TangentSpace I x →ₗ[ℝ] ℝ := S.tensorF x (S.ξ x) (S.ξ x)
theorem leeFormOmega_def (x : M) : S.leeFormOmega x = S.tensorF x (S.ξ x) (S.ξ x) := by rfl
@[simp, grind =] theorem leeFormOmega_apply (x : M) (z : TangentSpace I x) :
    S.leeFormOmega x z = S.tensorF x (S.ξ x) (S.ξ x) z := by rfl
@[grind =] theorem leeFormOmega_ξ (x : M) : S.leeFormOmega x (S.ξ x) = 0 :=
  S.tensorF_ξ_ξ x (S.ξ x)
theorem leeFormOmega_eq (x : M) (z : TangentSpace I x) :
    S.leeFormOmega x z = -S.metric x (S.cov S.ξ x (S.ξ x)) (S.φ x z) :=
  S.tensorF_ξ_apply_eq x (S.ξ x) z

private def tensorFSlice (x : M) (z : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private def traceF (x : M) (L₁ L₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] ℝ where
  toFun z := (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (LinearMap.BilinForm.comp (S.tensorFSlice x z) L₁ L₂)
  map_add' z₁ z₂ := by
    have h : LinearMap.BilinForm.comp (S.tensorFSlice x (z₁ + z₂)) L₁ L₂ =
        LinearMap.BilinForm.comp (S.tensorFSlice x z₁) L₁ L₂ +
          LinearMap.BilinForm.comp (S.tensorFSlice x z₂) L₁ L₂ := by
      ext u v; exact map_add (S.tensorF x (L₁ u) (L₂ v)) z₁ z₂
    rw [h, LinearMap.BilinForm.metricTrace_add]
  map_smul' c z := by
    have h : LinearMap.BilinForm.comp (S.tensorFSlice x (c • z)) L₁ L₂ =
        c • LinearMap.BilinForm.comp (S.tensorFSlice x z) L₁ L₂ := by
      ext u v; exact map_smul (S.tensorF x (L₁ u) (L₂ v)) c z
    rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl

/-- The **horizontal Lee `1`-form** `θ(z) = tr_g((u, v) ↦ F(horizProj u, horizProj v, z))`. -/
def leeFormTheta (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  S.traceF x (S.horizProj x) (S.horizProj x)
/-- The **full-trace Lee `1`-form** `θ_full(z) = tr_g((u, v) ↦ F(u, v, z)) = θ(z) + ω(z)`. -/
def leeFormThetaFull (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  S.traceF x LinearMap.id LinearMap.id
/-- The **associated Lee `1`-form** `θ^*(z) = tr_g((u, v) ↦ F(u, φ v, z))`. -/
def leeFormThetaStar (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  S.traceF x LinearMap.id (S.φ x)

theorem leeFormTheta_def (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.horizProj x)) := by rfl

theorem leeFormThetaFull_def (x : M) (z : TangentSpace I x) :
    S.leeFormThetaFull x z = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by rfl

theorem leeFormThetaStar_def (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.BilinForm.compRight (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x)) := by
  change (S.metric x).toBilinForm.metricTrace _ _ = _; congr 1

/-- Full trace equals horizontal trace plus `ω`: `θ_full(z) = θ(z) + ω(z)`. -/
theorem leeFormThetaFull_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaFull x z = S.leeFormTheta x z + S.leeFormOmega x z := by
  let α : Module.Dual ℝ (TangentSpace I x) := (S.tensorF x (S.ξ x)).flip z ∘ₗ S.horizProj x
  let β : Module.Dual ℝ (TangentSpace I x) := ((S.tensorF x).flip (S.ξ x)).flip z ∘ₗ S.horizProj x
  have hsharp : (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x) (S.η x) = S.ξ x :=
    (S.isBMetric x).metricSharp_η
  have htrη : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.η x).smulRight (S.η x)) = 1 := (S.isBMetric x).metricTrace_etaMulEta
  have hdecomp : S.tensorFSlice x z =
      LinearMap.BilinForm.comp (S.tensorFSlice x z) (S.horizProj x) (S.horizProj x) +
        (S.η x).smulRight α + β.smulRight (S.η x) +
        S.leeFormOmega x z • (S.η x).smulRight (S.η x) := by
    ext u v
    conv_lhs => rw [← S.horizProj_add_smul_ξ x u, ← S.horizProj_add_smul_ξ x v]
    simp only [tensorFSlice, LinearMap.mk₂_apply, LinearMap.BilinForm.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul, LinearMap.comp_apply, LinearMap.flip_apply, α, β, leeFormOmega_apply]
    ring
  have htr1 : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.η x).smulRight α) = 0 := by
    rw [LinearMap.BilinForm.metricTrace_smulRight_symm (S.metric.symm x), hsharp]; simp [α]
  have htr2 : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (β.smulRight (S.η x)) = 0 := by
    rw [LinearMap.BilinForm.metricTrace_smulRight, hsharp]; simp [β]
  rw [S.leeFormThetaFull_def]
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.tensorFSlice x z) = _
  rw [hdecomp, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_add, htr1, htr2, add_zero, add_zero,
    LinearMap.BilinForm.metricTrace_smul, htrη, mul_one]; rfl

private theorem leeFormThetaStar_eq_horiz_aux (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x z =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        (LinearMap.BilinForm.comp (S.tensorFSlice x z) (S.horizProj x) (S.φ x)) := by
  let γ : Module.Dual ℝ (TangentSpace I x) := (S.tensorF x (S.ξ x)).flip z ∘ₗ S.φ x
  have hsharp : (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x) (S.η x) = S.ξ x :=
    (S.isBMetric x).metricSharp_η
  have hdecomp : LinearMap.BilinForm.comp (S.tensorFSlice x z) LinearMap.id (S.φ x) =
      LinearMap.BilinForm.comp (S.tensorFSlice x z) (S.horizProj x) (S.φ x) +
        (S.η x).smulRight γ := by
    ext u v
    change S.tensorF x u (S.φ x v) z =
      S.tensorF x (S.horizProj x u) (S.φ x v) z + S.η x u * S.tensorF x (S.ξ x) (S.φ x v) z
    conv_lhs => rw [← S.horizProj_add_smul_ξ x u]
    simp
  have htr : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((S.η x).smulRight γ) = 0 := by
    rw [LinearMap.BilinForm.metricTrace_smulRight_symm (S.metric.symm x), hsharp]; simp [γ]
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (LinearMap.BilinForm.comp (S.tensorFSlice x z) LinearMap.id (S.φ x)) = _
  rw [hdecomp, LinearMap.BilinForm.metricTrace_add, htr, add_zero]

/-- **Unconditional Lee-form identity**: `θ^*(φ z) = -θ(φ² z)` holds on every almost contact
B-metric manifold. -/
theorem leeFormThetaStar_φ (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x (S.φ x z) = -S.leeFormTheta x (S.φ x (S.φ x z)) := by
  rw [S.leeFormThetaStar_eq_horiz_aux x (S.φ x z)]
  have heq : LinearMap.BilinForm.comp (S.tensorFSlice x (S.φ x z)) (S.horizProj x) (S.φ x) =
      -LinearMap.BilinForm.comp (S.tensorFSlice x (S.φ x (S.φ x z)))
        (S.horizProj x) (S.horizProj x) := by
    ext u v
    change S.tensorF x (S.horizProj x u) (S.φ x v) (S.φ x z) =
      -S.tensorF x (S.horizProj x u) (S.horizProj x v) (S.φ x (S.φ x z))
    have h1 := S.tensorF_φ_φ x (S.horizProj x u) (S.horizProj x v) z
    rw [S.η_horizProj, zero_mul, sub_zero, S.φ_horizProj] at h1
    rw [h1, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul]; ring
  rw [heq, LinearMap.BilinForm.metricTrace_neg]; rfl

/-- Relation with the full trace: `θ^*(φ z) = -θ_full(φ² z) - ω(z)`. -/
theorem leeFormThetaStar_φ_full (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x (S.φ x z) =
      -S.leeFormThetaFull x (S.φ x (S.φ x z)) - S.leeFormOmega x z := by
  have hω : S.leeFormOmega x (S.φ x (S.φ x z)) = -S.leeFormOmega x z := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, S.leeFormOmega_ξ, smul_zero, add_zero]
  rw [S.leeFormThetaStar_φ, S.leeFormThetaFull_apply, hω]; ring

/-- Pseudo-orthonormal basis formula for `θ_full`: `θ_full(z) = ∑ i, ε i * F(b i, b i, z)`. -/
theorem leeFormThetaFull_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    S.leeFormThetaFull x z = ∑ i, ε i * S.tensorF x (b i) (b i) z := by
  rw [S.leeFormThetaFull_def]
  exact LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) (S.tensorFSlice x z) b ε hε hb

/-- Adapted pseudo-orthonormal basis formula for `θ` on `{b (some i); ξ}` (`b none = ξ`). -/
theorem leeFormTheta_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis (Option ι) ℝ (TangentSpace I x)) (ε : Option ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0)
    (hξ : b none = S.ξ x) (hker : ∀ i : ι, S.η x (b (some i)) = 0) (z : TangentSpace I x) :
    S.leeFormTheta x z = ∑ i : ι, ε (some i) * S.tensorF x (b (some i)) (b (some i)) z := by
  have hsum := LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x)
    (LinearMap.BilinForm.comp (S.tensorFSlice x z) (S.horizProj x) (S.horizProj x)) b ε hε hb
  rw [show S.leeFormTheta x z = _ from hsum, Fintype.sum_option]
  have hnone : ε none * S.tensorF x (S.horizProj x (b none)) (S.horizProj x (b none)) z = 0 := by
    simp [hξ]
  change ε none * S.tensorF x (S.horizProj x (b none)) (S.horizProj x (b none)) z + _ = _
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : S.horizProj x (b (some i)) = b (some i) := by simp [horizProj_apply, hker i]
  change ε (some i) * S.tensorF x (S.horizProj x (b (some i)))
    (S.horizProj x (b (some i))) z = _
  rw [hp]

/-- Adapted pseudo-orthonormal basis formula for `θ^*` on `{b (some i); ξ}` (`b none = ξ`). -/
theorem leeFormThetaStar_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis (Option ι) ℝ (TangentSpace I x)) (ε : Option ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0)
    (hξ : b none = S.ξ x) (z : TangentSpace I x) :
    S.leeFormThetaStar x z =
      ∑ i : ι, ε (some i) * S.tensorF x (b (some i)) (S.φ x (b (some i))) z := by
  have hsum := LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x)
    (LinearMap.BilinForm.comp (S.tensorFSlice x z) LinearMap.id (S.φ x)) b ε hε hb
  rw [show S.leeFormThetaStar x z = _ from hsum, Fintype.sum_option]
  change ε none * S.tensorF x (b none) (S.φ x (b none)) z + _ = _
  simp [hξ]; rfl

theorem IsCosymplectic.leeFormOmega_eq_zero {S : AlmostContactBMetricStructure I M}
    (h : S.IsCosymplectic) (x : M) : S.leeFormOmega x = 0 := LinearMap.ext fun z ↦ h x _ _ z
theorem IsCosymplectic.leeFormTheta_eq_zero {S : AlmostContactBMetricStructure I M}
    (h : S.IsCosymplectic) (x : M) : S.leeFormTheta x = 0 := by
  ext z
  have h0 : LinearMap.BilinForm.comp (S.tensorFSlice x z) (S.horizProj x) (S.horizProj x) = 0 := by
    ext u v; exact h x _ _ z
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) _ = 0
  rw [h0, LinearMap.BilinForm.metricTrace_zero]
theorem IsCosymplectic.leeFormThetaFull_eq_zero {S : AlmostContactBMetricStructure I M}
    (h : S.IsCosymplectic) (x : M) : S.leeFormThetaFull x = 0 := by
  ext z; rw [S.leeFormThetaFull_apply, h.leeFormTheta_eq_zero, h.leeFormOmega_eq_zero]; simp
theorem IsCosymplectic.leeFormThetaStar_eq_zero {S : AlmostContactBMetricStructure I M}
    (h : S.IsCosymplectic) (x : M) : S.leeFormThetaStar x = 0 := by
  ext z
  have h0 : LinearMap.BilinForm.comp (S.tensorFSlice x z) LinearMap.id (S.φ x) = 0 := by
    ext u v; exact h x _ _ z
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) _ = 0
  rw [h0, LinearMap.BilinForm.metricTrace_zero]

end Core
end AlmostContactBMetricStructure

/-! ### 5. Left-Invariant Almost Contact B-Metric Structures on Lie Groups -/

section LeftInvariant
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

private def leftTransEquiv (x : G) : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x :=
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  { toFun := fun a ↦ mulInvariantVectorField a x, invFun := mfderiv I I (x⁻¹ * ·) x
    left_inv := fun a ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField a x
    right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
    map_add' := fun a a' ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
    map_smul' := fun r a ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }

private def leftTransStructure (S₀ : TauCeti.AlmostContactStructure (GroupLieAlgebra I G))
    (x : G) : TauCeti.AlmostContactStructure (TangentSpace I x) where
  φ := (leftTransEquiv (I := I) x).toLinearMap.comp
    (S₀.φ.comp (leftTransEquiv (I := I) x).symm.toLinearMap)
  ξ := mulInvariantVectorField S₀.ξ x
  η := S₀.η.comp (leftTransEquiv (I := I) x).symm.toLinearMap
  η_ξ := by
    change S₀.η ((leftTransEquiv (I := I) x).symm (leftTransEquiv (I := I) x S₀.ξ)) = 1
    rw [LinearEquiv.symm_apply_apply, S₀.η_ξ]
  φ_apply_φ v := by
    change leftTransEquiv (I := I) x (S₀.φ ((leftTransEquiv (I := I) x).symm
        (leftTransEquiv (I := I) x (S₀.φ ((leftTransEquiv (I := I) x).symm v))))) =
      -v + S₀.η ((leftTransEquiv (I := I) x).symm v) • leftTransEquiv (I := I) x S₀.ξ
    rw [LinearEquiv.symm_apply_apply, S₀.φ_apply_φ, map_add, map_neg, map_smul,
      LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem contMDiff_finset_sum_section {ι : Type*} (s : Finset ι)
    (F : ι → Π x : G, TangentSpace I x) (hF : ∀ i ∈ s, CMDiff ∞ (T% (F i))) :
    CMDiff ∞ (T% fun x : G ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : CMDiff ∞ (T% (0 : Π x : G, TangentSpace I x)) := contMDiff_zeroSection _ _
    exact h0.congr fun x ↦ by simp
  | @insert a t ha ih =>
    have h1 := hF a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact (h1.add_section h2).congr fun x ↦ congrArg (TotalSpace.mk' E x) (Finset.sum_insert ha)

/-- The **left-invariant smooth almost contact B-metric structure** on a finite-dimensional Lie
group `G` determined by `S₀` on `GroupLieAlgebra I G` and a B-metric `b` on `T₁G`. -/
def leftInvariantAlmostContactBMetric
    (S₀ : TauCeti.AlmostContactStructure (GroupLieAlgebra I G))
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hbm : S₀.IsBMetric b.toBilinForm) : AlmostContactBMetricStructure I G where
  toAlmostContact := leftTransStructure (I := I) S₀
  metric := leftInvariantNondegenerateMetric b hbm.isSymm hbm.nondegenerate
  contMDiff_ξ := contMDiff_mulInvariantVectorField_infty S₀.ξ
  contMDiff_φ := by
    let g := leftInvariantNondegenerateMetric b hbm.isSymm hbm.nondegenerate
    have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (M := G)
      (fun x ↦ (leftTransStructure (I := I) S₀ x).φ.toContinuousLinearMap)).2 fun X hX ↦ ?_
    let bas := Module.finBasis ℝ (GroupLieAlgebra I G)
    let dual := b.toBilinForm.dualBasis hbm.nondegenerate bas
    have hrepr (x : G) (v : TangentSpace I x) :
        (leftTransStructure (I := I) S₀ x).φ.toContinuousLinearMap v =
          ∑ i, g x (mulInvariantVectorField (dual i) x) v •
            mulInvariantVectorField (S₀.φ (bas i)) x := by
      let a := (leftTransEquiv (I := I) x).symm v
      have hv : v = mulInvariantVectorField a x :=
        ((leftTransEquiv (I := I) x).apply_symm_apply v).symm
      have ha : a = ∑ i, b (dual i) a • bas i := by
        conv_lhs => rw [← bas.sum_repr a]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • bas i) ?_
        change bas.repr a i = b.toBilinForm (dual i) a
        conv_rhs => rw [← bas.sum_repr a]
        simp only [map_sum, map_smul, smul_eq_mul, dual,
          LinearMap.BilinForm.apply_dualBasis_left, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change leftTransEquiv (I := I) x (S₀.φ a) = _
      conv_lhs => rw [ha, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, hv, leftInvariantNondegenerateMetric_mulInvariantVectorField]; rfl
    refine (contMDiff_finset_sum_section Finset.univ
      (fun i x ↦ g x (mulInvariantVectorField (dual i) x) (X x) •
        mulInvariantVectorField (S₀.φ (bas i)) x) fun i _ ↦ ?_).congr fun x ↦
      congrArg (TotalSpace.mk' E x) (hrepr x (X x))
    have hsc : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (mulInvariantVectorField (dual i) x) (X x)) :=
      fun x ↦ by
        simpa using (contMDiffAt_totalSpace_iff.mp (((g.contMDiff.clm_bundle_apply
          (contMDiff_mulInvariantVectorField_infty (dual i))).clm_bundle_apply hX) x)).2
    exact hsc.smul_section (contMDiff_mulInvariantVectorField_infty (S₀.φ (bas i)))
  metric_φ_φ x u v := by
    rw [leftInvariantNondegenerateMetric_apply, leftInvariantNondegenerateMetric_apply]
    have hmap (w : TangentSpace I x) :
        mfderiv I I (x⁻¹ * ·) x ((leftTransStructure (I := I) S₀ x).φ w) =
          S₀.φ (mfderiv I I (x⁻¹ * ·) x w) :=
      LinearEquiv.symm_apply_apply (leftTransEquiv (I := I) x) _
    rw [hmap u, hmap v]; exact hbm.apply_φ_φ _ _

section LeftInvariantEval
variable (S₀ : TauCeti.AlmostContactStructure (GroupLieAlgebra I G))
  (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
  (hbm : S₀.IsBMetric b.toBilinForm)

@[simp] theorem leftInvariantAlmostContactBMetric_ξ (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).ξ x = mulInvariantVectorField S₀.ξ x := by rfl
@[simp] theorem leftInvariantAlmostContactBMetric_φ_mulInvariant (a : GroupLieAlgebra I G)
    (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).φ x (mulInvariantVectorField a x) =
      mulInvariantVectorField (S₀.φ a) x := by
  change leftTransEquiv (I := I) x (S₀.φ ((leftTransEquiv (I := I) x).symm
    (leftTransEquiv (I := I) x a))) = leftTransEquiv (I := I) x (S₀.φ a)
  rw [LinearEquiv.symm_apply_apply]
@[simp] theorem leftInvariantAlmostContactBMetric_η_mulInvariant (a : GroupLieAlgebra I G)
    (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).η x (mulInvariantVectorField a x) = S₀.η a := by
  change S₀.η ((leftTransEquiv (I := I) x).symm (leftTransEquiv (I := I) x a)) = S₀.η a
  rw [LinearEquiv.symm_apply_apply]
@[simp] theorem leftInvariantAlmostContactBMetric_metric_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).metric x
      (mulInvariantVectorField a x) (mulInvariantVectorField c x) = b a c :=
  leftInvariantNondegenerateMetric_mulInvariantVectorField b hbm.isSymm hbm.nondegenerate x a c
theorem leftInvariantAlmostContactBMetric_associatedMetric_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).associatedMetric x
      (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      S₀.associatedBMetric b.toBilinForm a c := by
  rw [AlmostContactBMetricStructure.associatedMetric_apply,
    leftInvariantAlmostContactBMetric_φ_mulInvariant,
    leftInvariantAlmostContactBMetric_η_mulInvariant,
    leftInvariantAlmostContactBMetric_η_mulInvariant,
    leftInvariantAlmostContactBMetric_metric_mulInvariant]; rfl
theorem leftInvariantAlmostContactBMetric_horizProj_mulInvariant
    (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).horizProj x (mulInvariantVectorField a x) =
      mulInvariantVectorField (S₀.horizProj a) x := by
  rw [AlmostContactBMetricStructure.horizProj_apply,
    leftInvariantAlmostContactBMetric_η_mulInvariant, leftInvariantAlmostContactBMetric_ξ]
  change leftTransEquiv (I := I) x a - S₀.η a • leftTransEquiv (I := I) x S₀.ξ =
    leftTransEquiv (I := I) x (a - S₀.η a • S₀.ξ)
  rw [map_sub, map_smul]

private theorem leftInvariant_metric_isom (x : G) (u v : GroupLieAlgebra I G) :
    ((leftInvariantAlmostContactBMetric S₀ b hbm).metric x).toBilinForm
        (leftTransEquiv (I := I) x u) (leftTransEquiv (I := I) x v) =
      ((leftInvariantAlmostContactBMetric S₀ b hbm).metric 1).toBilinForm u v := by
  change (leftInvariantAlmostContactBMetric S₀ b hbm).metric x
      (mulInvariantVectorField u x) (mulInvariantVectorField v x) =
    (leftInvariantAlmostContactBMetric S₀ b hbm).metric 1 u v
  rw [leftInvariantAlmostContactBMetric_metric_mulInvariant]
  have h1 := leftInvariantAlmostContactBMetric_metric_mulInvariant S₀ b hbm u v 1
  simp only [mulInvariantVectorField_one] at h1; exact h1.symm

section NablaAlg
variable (nablaAlg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G)
  (hnabla : ∀ (a c : GroupLieAlgebra I G) (y : G),
    (leftInvariantAlmostContactBMetric S₀ b hbm).cov (mulInvariantVectorField c) y
      (mulInvariantVectorField a y) = mulInvariantVectorField (nablaAlg a c) y)
include nablaAlg hnabla

/-- Left-invariant covariant derivative of `φ`:
`(∇_{X_a} φ)(X_c) = X_{∇_a (φ₀ c) - φ₀ (∇_a c)}`. -/
theorem leftInvariantAlmostContactBMetric_covDerivPhi_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).covDerivPhi x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      mulInvariantVectorField (nablaAlg a (S₀.φ c) - S₀.φ (nablaAlg a c)) x :=
  hom_mulInvariantVectorField nablaAlg (leftInvariantAlmostContactBMetric S₀ b hbm).φCLM S₀.φ x
    ((leftInvariantAlmostContactBMetric S₀ b hbm).mdifferentiableAt_φ x)
    (fun y d ↦ leftInvariantAlmostContactBMetric_φ_mulInvariant S₀ b hbm d y) hnabla a c

/-- Left-invariant fundamental tensor formula:
`F_x(X_a, X_c, X_d) = b(∇_a(φ₀ c) - φ₀(∇_a c), d)`. -/
theorem leftInvariantAlmostContactBMetric_tensorF_mulInvariant
    (a c d : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).tensorF x (mulInvariantVectorField a x)
        (mulInvariantVectorField c x) (mulInvariantVectorField d x) =
      b (nablaAlg a (S₀.φ c) - S₀.φ (nablaAlg a c)) d := by
  rw [AlmostContactBMetricStructure.tensorF_apply_eq,
    leftInvariantAlmostContactBMetric_covDerivPhi_mulInvariant S₀ b hbm nablaAlg hnabla a c x,
    leftInvariantAlmostContactBMetric_metric_mulInvariant]

private theorem leftInvariant_tensorF_eq_one (a c d : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).tensorF x (mulInvariantVectorField a x)
        (mulInvariantVectorField c x) (mulInvariantVectorField d x) =
      (leftInvariantAlmostContactBMetric S₀ b hbm).tensorF 1 a c d := by
  have h1 := leftInvariantAlmostContactBMetric_tensorF_mulInvariant S₀ b hbm nablaAlg hnabla
    a c d 1
  simp only [mulInvariantVectorField_one] at h1
  rw [leftInvariantAlmostContactBMetric_tensorF_mulInvariant S₀ b hbm nablaAlg hnabla a c d x, h1]

/-- Constancy of `ω` along left-invariant vector fields. -/
theorem leftInvariantAlmostContactBMetric_leeFormOmega (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).leeFormOmega x (mulInvariantVectorField a x) =
      (leftInvariantAlmostContactBMetric S₀ b hbm).leeFormOmega 1 a := by
  rw [AlmostContactBMetricStructure.leeFormOmega_apply,
    AlmostContactBMetricStructure.leeFormOmega_apply, leftInvariantAlmostContactBMetric_ξ,
    leftInvariantAlmostContactBMetric_ξ, mulInvariantVectorField_one]
  exact leftInvariant_tensorF_eq_one S₀ b hbm nablaAlg hnabla S₀.ξ S₀.ξ a x

/-- Constancy of `θ` along left-invariant vector fields. -/
theorem leftInvariantAlmostContactBMetric_leeFormTheta (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).leeFormTheta x (mulInvariantVectorField a x) =
      (leftInvariantAlmostContactBMetric S₀ b hbm).leeFormTheta 1 a := by
  let S := leftInvariantAlmostContactBMetric S₀ b hbm
  rw [S.leeFormTheta_def, S.leeFormTheta_def,
    LinearMap.BilinForm.metricTrace_isometry (S.metric.nondegenerate 1)
      (S.metric.nondegenerate x) _ (leftTransEquiv x) (leftInvariant_metric_isom S₀ b hbm x)]
  congr 1; ext u v
  change S.tensorF x (S.horizProj x (mulInvariantVectorField u x))
      (S.horizProj x (mulInvariantVectorField v x)) (mulInvariantVectorField a x) =
    S.tensorF 1 (S.horizProj 1 u) (S.horizProj 1 v) a
  have hp1 (w : GroupLieAlgebra I G) : S.horizProj 1 w = S₀.horizProj w := by
    simpa only [mulInvariantVectorField_one] using
      leftInvariantAlmostContactBMetric_horizProj_mulInvariant S₀ b hbm w 1
  rw [leftInvariantAlmostContactBMetric_horizProj_mulInvariant,
    leftInvariantAlmostContactBMetric_horizProj_mulInvariant, hp1 u, hp1 v]
  exact leftInvariant_tensorF_eq_one S₀ b hbm nablaAlg hnabla _ _ a x

/-- Constancy of `θ_full` along left-invariant vector fields. -/
theorem leftInvariantAlmostContactBMetric_leeFormThetaFull (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).leeFormThetaFull x (mulInvariantVectorField a x) =
      (leftInvariantAlmostContactBMetric S₀ b hbm).leeFormThetaFull 1 a := by
  rw [AlmostContactBMetricStructure.leeFormThetaFull_apply,
    AlmostContactBMetricStructure.leeFormThetaFull_apply,
    leftInvariantAlmostContactBMetric_leeFormTheta S₀ b hbm nablaAlg hnabla a x,
    leftInvariantAlmostContactBMetric_leeFormOmega S₀ b hbm nablaAlg hnabla a x]

/-- Constancy of `θ^*` along left-invariant vector fields. -/
theorem leftInvariantAlmostContactBMetric_leeFormThetaStar (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostContactBMetric S₀ b hbm).leeFormThetaStar x (mulInvariantVectorField a x) =
      (leftInvariantAlmostContactBMetric S₀ b hbm).leeFormThetaStar 1 a := by
  let S := leftInvariantAlmostContactBMetric S₀ b hbm
  rw [S.leeFormThetaStar_def, S.leeFormThetaStar_def,
    LinearMap.BilinForm.metricTrace_isometry (S.metric.nondegenerate 1)
      (S.metric.nondegenerate x) _ (leftTransEquiv x) (leftInvariant_metric_isom S₀ b hbm x)]
  congr 1; ext u v
  change S.tensorF x (mulInvariantVectorField u x) (S.φ x (mulInvariantVectorField v x))
      (mulInvariantVectorField a x) = S.tensorF 1 u (S.φ 1 v) a
  have hφ1 (w : GroupLieAlgebra I G) : S.φ 1 w = S₀.φ w := by
    simpa only [mulInvariantVectorField_one] using
      leftInvariantAlmostContactBMetric_φ_mulInvariant S₀ b hbm w 1
  rw [leftInvariantAlmostContactBMetric_φ_mulInvariant, hφ1 v]
  exact leftInvariant_tensorF_eq_one S₀ b hbm nablaAlg hnabla u (S₀.φ v) a x

end NablaAlg
end LeftInvariantEval
end LeftInvariant

/-! ### 6. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2) × ℝ` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def bMetricPhi2 : (E2 × ℝ) →ₗ[ℝ] (E2 × ℝ) where
  toFun p := (WithLp.toLp 2 ![-p.1 1, p.1 0], 0)
  map_add' p q := by ext i <;> [fin_cases i; skip] <;> simp [add_comm]
  map_smul' c p := by ext i <;> [fin_cases i; skip] <;> simp

/-- Standard pointwise almost contact structure on `EuclideanSpace ℝ (Fin 2) × ℝ` with
`φ((u₀, u₁), τ) = ((-u₁, u₀), 0)`, `ξ = (0, 1)`, and `η(u, τ) = τ`. -/
def standardAlmostContact21 : TauCeti.AlmostContactStructure (EuclideanSpace ℝ (Fin 2) × ℝ) where
  φ := bMetricPhi2; ξ := (0, 1); η := LinearMap.snd ℝ E2 ℝ; η_ξ := rfl
  φ_apply_φ p := by ext i <;> [fin_cases i; skip] <;> simp [bMetricPhi2]

@[simp, grind =] theorem standardAlmostContact21_φ_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    standardAlmostContact21.φ p = (WithLp.toLp 2 ![-p.1 1, p.1 0], 0) := by rfl

@[simp, grind =] theorem standardAlmostContact21_ξ : standardAlmostContact21.ξ = (0, 1) := by rfl

@[simp, grind =] theorem standardAlmostContact21_η_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    standardAlmostContact21.η p = p.2 := by rfl

/-- Standard B-metric bilinear form `g((u, τ), (v, σ)) = u₀ v₀ - u₁ v₁ + τ σ` on `ℝ² × ℝ`
(signature `(2, 1)`). -/
def standardBMetricBilin21 :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  TauCeti.SemidirectProdR.blockBilin (TauCeti.SemidirectProdR.diagSignBilin ![1, -1]) 1

@[simp, grind =] theorem standardBMetricBilin21_apply (p q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    standardBMetricBilin21 p q = p.1 0 * q.1 0 - p.1 1 * q.1 1 + p.2 * q.2 := by
  simp only [standardBMetricBilin21, TauCeti.SemidirectProdR.blockBilin_apply,
    TauCeti.SemidirectProdR.diagSignBilin_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- `standardBMetricBilin21` is a B-metric for `standardAlmostContact21`. -/
theorem isBMetric_standardBMetricBilin21 :
    standardAlmostContact21.IsBMetric standardBMetricBilin21.toBilinForm := by
  have hε : ∀ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  refine ⟨TauCeti.SemidirectProdR.isSymm_blockBilin
      (TauCeti.SemidirectProdR.isSymm_diagSignBilin _) 1,
    TauCeti.SemidirectProdR.nondegenerate_blockBilin
      (TauCeti.SemidirectProdR.nondegenerate_diagSignBilin hε) one_ne_zero, fun p q ↦ ?_⟩
  simp [standardBMetricBilin21_apply]

/-- Negative witness for `IsBMetric`: the positive-definite form `u₀ v₀ + u₁ v₁ + τ σ` is NOT a
B-metric for `standardAlmostContact21`. -/
theorem not_isBMetric_posDef_standardAlmostContact21 :
    ¬ standardAlmostContact21.IsBMetric
      (TauCeti.SemidirectProdR.blockBilin
        (TauCeti.SemidirectProdR.diagSignBilin ![1, 1]) 1).toBilinForm := by
  intro h; have h0 := h.apply_φ_φ (EuclideanSpace.single 0 1, 0) (EuclideanSpace.single 0 1, 0)
  simp [Fin.sum_univ_two] at h0; norm_num at h0

private def liftAlmostContact21 (A : E2 →L[ℝ] E2) :
    TauCeti.AlmostContactStructure
      (GroupLieAlgebra 𝓘(ℝ, E2 × ℝ) (TauCeti.SemidirectProdR A)) where
  φ := (TauCeti.SemidirectProdR.ofProd A).toLinearMap.comp
    (standardAlmostContact21.φ.comp (TauCeti.SemidirectProdR.ofProd A).symm.toLinearMap)
  ξ := TauCeti.SemidirectProdR.reebLie A
  η := standardAlmostContact21.η.comp (TauCeti.SemidirectProdR.ofProd A).symm.toLinearMap
  η_ξ := by simp [standardAlmostContact21]
  φ_apply_φ v := by
    change TauCeti.SemidirectProdR.ofProd A (standardAlmostContact21.φ
      ((TauCeti.SemidirectProdR.ofProd A).symm (TauCeti.SemidirectProdR.ofProd A
        (standardAlmostContact21.φ ((TauCeti.SemidirectProdR.ofProd A).symm v))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, standardAlmostContact21.φ_apply_φ, map_add,
      map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply, standardAlmostContact21_ξ,
      ← TauCeti.SemidirectProdR.reebLie_def]; rfl

private lemma isBMetric_liftAlmostContact21 (A : E2 →L[ℝ] E2) :
    (liftAlmostContact21 A).IsBMetric
      (TauCeti.SemidirectProdR.pullbackForm A standardBMetricBilin21).toBilinForm :=
  ⟨TauCeti.SemidirectProdR.isSymm_pullbackForm A isBMetric_standardBMetricBilin21.isSymm,
    TauCeti.SemidirectProdR.nondegenerate_pullbackForm A
      isBMetric_standardBMetricBilin21.nondegenerate, fun u v ↦ by simp [liftAlmostContact21]⟩

/-- Left-invariant almost contact B-metric structure on `SemidirectProdR A` (`ℝ² ⋊_A ℝ`). -/
def semidirectBMetric3 (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    AlmostContactBMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (TauCeti.SemidirectProdR A) :=
  leftInvariantAlmostContactBMetric (liftAlmostContact21 A)
    (TauCeti.SemidirectProdR.pullbackForm A standardBMetricBilin21)
    (isBMetric_liftAlmostContact21 A)

theorem halfDim_semidirectBMetric3
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (semidirectBMetric3 A).halfDim = 1 := by
  rw [AlmostContactBMetricStructure.halfDim_def, Module.finrank_prod, finrank_euclideanSpace]
  norm_num

theorem signature_semidirectBMetric3
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : TauCeti.SemidirectProdR A) :
    (semidirectBMetric3 A).metric.signature x = (2, 1) ∧
      (semidirectBMetric3 A).associatedMetric.signature x = (2, 1) := by
  rw [(semidirectBMetric3 A).signature_metric, (semidirectBMetric3 A).signature_associatedMetric,
    halfDim_semidirectBMetric3]; exact ⟨rfl, rfl⟩

/-- The metric of `semidirectBMetric3 A` coincides with `SemidirectProdR.leftInvariantMetric`. -/
theorem semidirectBMetric3_metric_eq
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (semidirectBMetric3 A).metric =
      TauCeti.SemidirectProdR.leftInvariantMetric A standardBMetricBilin21
        isBMetric_standardBMetricBilin21.isSymm isBMetric_standardBMetricBilin21.nondegenerate := by
  rw [TauCeti.SemidirectProdR.leftInvariantMetric_def]; rfl

private lemma liftAlmostContact21_φ_ofProd (A : E2 →L[ℝ] E2) (p : E2 × ℝ) :
    (liftAlmostContact21 A).φ (TauCeti.SemidirectProdR.ofProd A p) =
      TauCeti.SemidirectProdR.ofProd A (standardAlmostContact21.φ p) := by
  change TauCeti.SemidirectProdR.ofProd A (standardAlmostContact21.φ
    ((TauCeti.SemidirectProdR.ofProd A).symm (TauCeti.SemidirectProdR.ofProd A p))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Evaluation of `(semidirectBMetric3 A).metric` on left-invariant vector fields. -/
theorem semidirectBMetric3_metric_mulInvariant
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (p q : EuclideanSpace ℝ (Fin 2) × ℝ) (x : TauCeti.SemidirectProdR A) :
    (semidirectBMetric3 A).metric x
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A p) x)
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A q) x) =
      standardBMetricBilin21 p q := by
  simp [semidirectBMetric3]

/-- Evaluation of `(semidirectBMetric3 A).φ` on left-invariant vector fields. -/
theorem semidirectBMetric3_φ_mulInvariant
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (x : TauCeti.SemidirectProdR A) :
    (semidirectBMetric3 A).φ x (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A p) x) =
      mulInvariantVectorField
        (TauCeti.SemidirectProdR.ofProd A (standardAlmostContact21.φ p)) x := by
  simp [semidirectBMetric3, liftAlmostContact21_φ_ofProd]

/-- Evaluation of `(semidirectBMetric3 A).η` on left-invariant vector fields. -/
theorem semidirectBMetric3_η_mulInvariant
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) (x : TauCeti.SemidirectProdR A) :
    (semidirectBMetric3 A).η x (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A p) x) =
      p.2 := by
  have hη : (liftAlmostContact21 A).η (TauCeti.SemidirectProdR.ofProd A p) = p.2 := by
    change ((TauCeti.SemidirectProdR.ofProd A).symm (TauCeti.SemidirectProdR.ofProd A p)).2 = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  simp [semidirectBMetric3, hη]

/-- Evaluation of `(semidirectBMetric3 A).tensorF` on left-invariant vector fields. -/
theorem semidirectBMetric3_tensorF_mulInvariant
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (nablaProd : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hnabla : ∀ (p q : EuclideanSpace ℝ (Fin 2) × ℝ) (y : TauCeti.SemidirectProdR A),
      (semidirectBMetric3 A).cov
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A q)) y
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A p) y) =
      mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A (nablaProd p q)) y)
    (p q r : EuclideanSpace ℝ (Fin 2) × ℝ) (x : TauCeti.SemidirectProdR A) :
    (semidirectBMetric3 A).tensorF x
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A p) x)
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A q) x)
        (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A r) x) =
      standardBMetricBilin21 (nablaProd p (standardAlmostContact21.φ q) -
        standardAlmostContact21.φ (nablaProd p q)) r := by
  let e := TauCeti.SemidirectProdR.ofProd A
  let nablaAlg := LinearMap.mk₂ ℝ (fun a c ↦ e (nablaProd (e.symm a) (e.symm c)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hF := leftInvariantAlmostContactBMetric_tensorF_mulInvariant (liftAlmostContact21 A)
    (TauCeti.SemidirectProdR.pullbackForm A standardBMetricBilin21)
    (isBMetric_liftAlmostContact21 A) nablaAlg (fun a c y ↦ by
      obtain ⟨u, rfl⟩ : ∃ u, e u = a := ⟨e.symm a, e.apply_symm_apply a⟩
      obtain ⟨v, rfl⟩ : ∃ v, e v = c := ⟨e.symm c, e.apply_symm_apply c⟩
      simpa [semidirectBMetric3, nablaAlg, e] using hnabla u v y) (e p) (e q) (e r) x
  have hna : ∀ u v, nablaAlg (e u) (e v) = e (nablaProd u v) := fun u v ↦ by simp [nablaAlg]
  change (leftInvariantAlmostContactBMetric (liftAlmostContact21 A)
    (TauCeti.SemidirectProdR.pullbackForm A standardBMetricBilin21)
    (isBMetric_liftAlmostContact21 A)).tensorF x _ _ _ = _
  rw [hF, liftAlmostContact21_φ_ofProd, hna, hna, liftAlmostContact21_φ_ofProd, ← map_sub e,
    TauCeti.SemidirectProdR.pullbackForm_ofProd]

/-- Positive witness for `IsCosymplectic`: on `SemidirectProdR 0` (`ℝ³`),
`semidirectBMetric3 0` is cosymplectic (`F = 0`, all Lee forms `0`). -/
theorem isCosymplectic_semidirectBMetric3_zero :
    (semidirectBMetric3
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).IsCosymplectic := by
  let A : E2 →L[ℝ] E2 := 0; let e := TauCeti.SemidirectProdR.ofProd A
  have hnabla : ∀ (p q : E2 × ℝ) (y : TauCeti.SemidirectProdR A),
      (semidirectBMetric3 A).cov (mulInvariantVectorField (e q)) y
        (mulInvariantVectorField (e p) y) = mulInvariantVectorField (e 0) y := fun p q y ↦
    TauCeti.SemidirectProdR.apply_mulInvariantVectorField_eq A standardBMetricBilin21
      isBMetric_standardBMetricBilin21.isSymm isBMetric_standardBMetricBilin21.nondegenerate
      (cov := (semidirectBMetric3 A).cov)
      (semidirectBMetric3_metric_eq A ▸ (semidirectBMetric3 A).isLeviCivitaConnection)
      (v₁ := p) (v₂ := q) (c := 0) (fun d ↦ by simp [A]) y
  intro x u v w
  have : ContMDiffMul 𝓘(ℝ, E2 × ℝ) 1 (TauCeti.SemidirectProdR A) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨d, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
  obtain ⟨p, rfl⟩ : ∃ p, e p = a := ⟨e.symm a, e.apply_symm_apply a⟩
  obtain ⟨q, rfl⟩ : ∃ q, e q = c := ⟨e.symm c, e.apply_symm_apply c⟩
  obtain ⟨r, rfl⟩ : ∃ r, e r = d := ⟨e.symm d, e.apply_symm_apply d⟩
  simpa using semidirectBMetric3_tensorF_mulInvariant A 0 hnabla p q r x

/-- Negative witness for `IsCosymplectic`: on `SemidirectProdR id` (`ℝ² ⋊_{id} ℝ`),
`semidirectBMetric3 id` is NOT cosymplectic (`F(e₀, φ e₀, ξ) = -1 ≠ 0`). -/
theorem not_isCosymplectic_semidirectBMetric3_id :
    ¬ (semidirectBMetric3
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).IsCosymplectic := by
  intro hcos
  let A : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2; let e0 : E2 := EuclideanSpace.single 0 1
  have hcov := TauCeti.SemidirectProdR.apply_mulInvariantVectorField_eq A standardBMetricBilin21
    isBMetric_standardBMetricBilin21.isSymm isBMetric_standardBMetricBilin21.nondegenerate
    (cov := (semidirectBMetric3 A).cov)
    (semidirectBMetric3_metric_eq A ▸ (semidirectBMetric3 A).isLeviCivitaConnection)
    (v₁ := (e0, 0)) (v₂ := (0, 1)) (c := (-e0, 0)) (fun d ↦ by
      simp [A, e0, standardBMetricBilin21_apply]; ring) 1
  have hF := (semidirectBMetric3 A).tensorF_φ_left_ξ 1
    (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A (e0, 0)) 1)
    (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A (e0, 0)) 1)
  have hξ : (semidirectBMetric3 A).ξ =
      mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd A (0, 1)) := by
    rw [← TauCeti.SemidirectProdR.reebLie_def]; rfl
  rw [hcos 1 _ _ _, hξ, hcov, semidirectBMetric3_metric_mulInvariant] at hF
  simp [e0] at hF

end Witnesses

end TauCeti.Manifold
