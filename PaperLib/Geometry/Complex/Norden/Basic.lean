module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Symplectic.Finrank
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis

import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Almost Complex Manifolds with Norden Metric and Ganchev–Borisov Classes
Domain-agnostic algebraic and smooth differential-geometric theory of almost complex manifolds
with Norden metric (also called $B$-metric) `(M, J, g)` (Ganchev–Borisov 1986), built directly on
`TauCeti.SmoothAlmostComplexStructure` and `TauCeti.Manifold.ContMDiffNondegenerateMetric`.

## Main declarations

- **Pointwise Norden metric algebra (`TauCeti.AlmostComplexStructure`)**:
  `IsNordenMetric`, `associatedNordenMetric`, `trace_J_eq_zero`, `trace_eq_zero_of_anticommute_J`,
  `trace_J_comp_eq_zero_of_anticommute_J`, `IsNordenMetric.apply_J_left`,
  `IsNordenMetric.isNordenMetric_associatedNordenMetric`, `IsNordenMetric.eq_zero_of_linear_comb`,
  `IsNordenMetric.linearIndependent_pair`, `IsNordenMetric.sigPos_eq_sigNeg`,
  `IsNordenMetric.sigPos_eq`, `IsNordenMetric.sigNeg_eq`, `IsNordenMetric.sigPos_and_sigNeg`,
  `IsNordenMetric.metricSharp_associatedNordenMetric`,
  `IsNordenMetric.metricOp_associatedNordenMetric`,
  `IsNordenMetric.metricOp_associatedNordenMetric_self`,
  `IsNordenMetric.metricTrace_comp_J_J`, `IsNordenMetric.metricTrace_compLeft_J_eq_compRight_J`,
  `IsNordenMetric.metricTrace_associatedNordenMetric`,
  `IsNordenMetric.metricTrace_associatedNordenMetric_g`,
  `IsNordenMetric.metricTrace_associatedNordenMetric_self`,
  `IsNordenMetric.sum_dualBasis_J_left_eq_right`, `IsNordenMetric.sum_dualBasis_J_both`.
- **Smooth Norden manifolds (`Manifold`)**:
  `NordenStructure`, `NordenStructure.ext`, `J`, `isNordenMetric`, `metric_J_apply`, `halfDim`,
  `finrank_eq_two_mul_halfDim`, `signature_metric`, `associatedMetric`,
  `signature_associatedMetric`, `toAssociatedStructure`.
- **Levi-Civita connection, fundamental `(0, 3)`-tensor `F`, Lee `1`-forms, and `‖∇J‖²`**:
  `cov`, `isLeviCivitaConnection`, `isMetricCompatible`, `isTorsionFree`, `covDerivJCLM`,
  `covDerivJ`, `covDerivJ_apply_J`, `tensorF`, `tensorF_comm_right`, `tensorF_apply_J_J`,
  `tensorF_apply_J_left`, `tensorF_apply_J_right`, `trace_covDerivJ_eq_zero`,
  `trace_J_comp_covDerivJ_eq_zero`, `metricTrace_tensorF_eq_zero`,
  `metricTrace_tensorF_J_eq_zero`, `leeFormTheta`, `leeFormThetaStar`, `leeFormTheta_eq_trace`,
  `leeFormThetaCLM`, `leeFormThetaStarCLM`, `leeFormThetaForm`, `leeFormThetaStarForm`,
  `leeVector`, `normSqCovDerivJ`, `IsIsotropicKahler`.
- **Covariant derivative of `1`-forms, Ganchev–Borisov classes, and Nijenhuis bridge**:
  `covDerivForm`, `isClosed_smoothOneForm_iff_covDerivForm`, `covDerivTheta`,
  `covDerivThetaStar`, `covDerivThetaStar_eq`, `IsW0`, `IsW1`, `w2CyclicSum`, `IsW2`, `IsW3`,
  `IsConformalKahlerNorden`, `metric_nijenhuis_eq_tensorF`, `metric_nijenhuis_eq_w2CyclicSum`,
  `cyclic_metric_nijenhuis_eq_neg_two_w2CyclicSum`,
  `forall_w2CyclicSum_eq_zero_iff_nijenhuis_eq_zero`,
  `isW2_iff_nijenhuis_eq_zero_and_leeFormTheta_eq_zero`, `IsW0.isW1`, `IsW0.isW2`, `IsW0.isW3`,
  `IsW0.isIsotropicKahler`, `IsW0.isConformalKahlerNorden`, `IsW1.nijenhuis_eq_zero`,
  `IsW3.leeFormTheta_eq_zero`, `isConformalKahlerNorden_iff_covDeriv`.

## References

* Marta Teofilova, *Lie groups as four-dimensional special complex manifolds with Norden
  metric*, arXiv:1104.5349 (2011) (source licensed under CC-PDDC). -/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

noncomputable section

private lemma bilin_nondegenerate_of_isSymm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hS : B.IsSymm)
    (hL : ∀ u, (∀ v, B u v = 0) → u = 0) : B.Nondegenerate :=
  ⟨hL, fun v hv ↦ hL v fun u ↦ by rw [hS.eq]; exact hv u⟩

/-! ### 1. Pointwise Norden Metric Algebra -/

namespace TauCeti.AlmostComplexStructure

section Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)

/-- A real bilinear form `g` on `V` is a **Norden metric** (or `$B$-metric`) compatible with an
almost complex structure `J` if `g` is symmetric, nondegenerate, and satisfies
`g (J u) (J v) = -g u v` for all `u, v : V`. -/
def IsNordenMetric (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (J u) (J v) = -g u v

theorem isNordenMetric_def (g : LinearMap.BilinForm ℝ V) :
    J.IsNordenMetric g ↔ g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (J u) (J v) = -g u v :=
  Iff.rfl

@[simp, grind =] theorem isNordenMetric_iff (g : LinearMap.BilinForm ℝ V) :
    J.IsNordenMetric g ↔ g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (J u) (J v) = -g u v :=
  Iff.rfl

/-- The **associated (twin) bilinear form** `g̃(u, v) = g(u, J v)` of `g` with respect to `J`. -/
def associatedNordenMetric (g : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ V :=
  g.compRight J.toLinearMap

theorem associatedNordenMetric_def (g : LinearMap.BilinForm ℝ V) :
    J.associatedNordenMetric g = g.compRight J.toLinearMap := by rfl

@[simp, grind =] theorem associatedNordenMetric_apply (g : LinearMap.BilinForm ℝ V) (u v : V) :
    J.associatedNordenMetric g u v = g u (J v) := by rfl

namespace IsNordenMetric

variable {J} {g : LinearMap.BilinForm ℝ V}

theorem isSymm (hg : J.IsNordenMetric g) : g.IsSymm := hg.1

theorem nondegenerate (hg : J.IsNordenMetric g) : g.Nondegenerate := hg.2.1

theorem apply_J_J (hg : J.IsNordenMetric g) (u v : V) : g (J u) (J v) = -g u v := hg.2.2 u v

theorem apply_comm (hg : J.IsNordenMetric g) (u v : V) : g u v = g v u := hg.isSymm.eq u v

/-- **Self-adjointness of `J`** with respect to a Norden metric `g`: `g(J u, v) = g(u, J v)`. -/
theorem apply_J_left (hg : J.IsNordenMetric g) (u v : V) : g (J u) v = g u (J v) := by
  have h := hg.apply_J_J u (J v)
  rw [J.apply_apply, map_neg] at h
  linarith

theorem apply_left_apply (hg : J.IsNordenMetric g) (u v : V) : g (J u) v = g (J v) u := by
  rw [hg.apply_J_left, hg.apply_comm]

theorem associatedNordenMetric_eq_compLeft (hg : J.IsNordenMetric g) :
    J.associatedNordenMetric g = g.compLeft J.toLinearMap := by
  ext u v; exact (hg.apply_J_left u v).symm

theorem isSymm_associatedNordenMetric (hg : J.IsNordenMetric g) :
    (J.associatedNordenMetric g).IsSymm :=
  ⟨fun u v ↦ by rw [associatedNordenMetric_apply, associatedNordenMetric_apply, ← hg.apply_J_left,
    hg.apply_comm]⟩

theorem nondegenerate_associatedNordenMetric (hg : J.IsNordenMetric g) :
    (J.associatedNordenMetric g).Nondegenerate := by
  refine bilin_nondegenerate_of_isSymm hg.isSymm_associatedNordenMetric fun u hu ↦ ?_
  refine hg.nondegenerate.1 u fun w ↦ ?_
  have h := hu (-J w)
  rw [associatedNordenMetric_apply, map_neg, J.apply_apply, neg_neg] at h
  exact h

/-- The twin form `g̃(u, v) = g(u, J v)` of a Norden metric `g` is again a Norden metric. -/
theorem isNordenMetric_associatedNordenMetric (hg : J.IsNordenMetric g) :
    J.IsNordenMetric (J.associatedNordenMetric g) :=
  ⟨hg.isSymm_associatedNordenMetric, hg.nondegenerate_associatedNordenMetric, fun u v ↦ by
    rw [associatedNordenMetric_apply, associatedNordenMetric_apply, J.apply_apply, map_neg,
      hg.apply_J_left]⟩

/-- Linear independence of `g` and `g̃`: `a • g + b • g̃ = 0` implies `a = 0 ∧ b = 0`. -/
theorem eq_zero_of_linear_comb [Nontrivial V] (hg : J.IsNordenMetric g) {a b : ℝ}
    (h : a • g + b • J.associatedNordenMetric g = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvec : a • v + b • J v = 0 := by
    refine hg.nondegenerate.2 (a • v + b • J v) fun u ↦ ?_
    have hev := congrArg (fun (B : LinearMap.BilinForm ℝ V) ↦ B u v) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      associatedNordenMetric_apply, LinearMap.zero_apply] at hev
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
      hev
  exact (LinearIndependent.pair_iff.mp (J.linearIndependent_pair hv)) a b hvec

/-- On any nontrivial real vector space, `{g, g̃}` is linearly independent. -/
theorem linearIndependent_pair [Nontrivial V] (hg : J.IsNordenMetric g) :
    LinearIndependent ℝ ![g, J.associatedNordenMetric g] := by
  rw [LinearIndependent.pair_iff]
  exact fun _ _ h ↦ hg.eq_zero_of_linear_comb h

end IsNordenMetric
end Pointwise

section FiniteDim

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every linear map anticommuting with an almost complex structure `J` is traceless. -/
theorem trace_eq_zero_of_anticommute_J (J : AlmostComplexStructure V) {L : V →ₗ[ℝ] V}
    (hL : ∀ v : V, L (J v) = -J (L v)) : LinearMap.trace ℝ V L = 0 := by
  have hconj : J.linearEquiv.conj L = -L := by
    ext v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.neg_apply]
    change J (L (-J v)) = -L v
    rw [map_neg, hL, neg_neg, J.apply_apply]
  have htr : LinearMap.trace ℝ V (J.linearEquiv.conj L) = LinearMap.trace ℝ V L :=
    LinearMap.trace_conj' L J.linearEquiv
  rw [hconj, map_neg] at htr
  linarith

/-- If `L` anticommutes with `J`, then `J ∘ L` also anticommutes with `J` and is traceless. -/
theorem trace_J_comp_eq_zero_of_anticommute_J (J : AlmostComplexStructure V) {L : V →ₗ[ℝ] V}
    (hL : ∀ v : V, L (J v) = -J (L v)) :
    LinearMap.trace ℝ V (J.toLinearMap.comp L) = 0 :=
  J.trace_eq_zero_of_anticommute_J fun v ↦ by
    simp only [LinearMap.comp_apply, hL, map_neg]

/-- Any almost complex structure `J` on a finite-dimensional real space is traceless. -/
theorem trace_J_eq_zero [FiniteDimensional ℝ V] (J : AlmostComplexStructure V) :
    LinearMap.trace ℝ V J.toLinearMap = 0 := by
  obtain ⟨n, b, hb⟩ := J.exists_basis_apply_one_eq
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_eq_zero fun ⟨k, a⟩ _ ↦ ?_
  fin_cases a
  · change b.repr (J (b (k, 0))) (k, 0) = 0
    rw [← hb k, b.repr_self]; simp
  · change b.repr (J (b (k, 1))) (k, 1) = 0
    rw [hb k, J.apply_apply, map_neg, FunLike.coe_neg, Pi.neg_apply, b.repr_self]; simp

namespace IsNordenMetric

variable {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}

/-- Every Norden metric has equal positive and negative inertia indices. -/
theorem sigPos_eq_sigNeg (hg : J.IsNordenMetric g) :
    sigPos g.toQuadraticMap = sigNeg g.toQuadraticMap :=
  (QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg g.toQuadraticMap J.linearEquiv
    fun v ↦ hg.apply_J_J v v).symm

theorem two_mul_sigPos (hg : J.IsNordenMetric g) :
    2 * sigPos g.toQuadraticMap = Module.finrank ℝ V := by
  have hnd : g.toQuadraticMap.Nondegenerate :=
    hg.nondegenerate.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hg.isSymm)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate g.toQuadraticMap hnd
  rw [← hg.sigPos_eq_sigNeg] at hsum; omega

/-- Every Norden metric has positive inertia index `J.complexFinrank`. -/
theorem sigPos_eq (hg : J.IsNordenMetric g) :
    sigPos g.toQuadraticMap = J.complexFinrank := by
  have heq : sigNeg g.toQuadraticMap = sigPos g.toQuadraticMap :=
    QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg g.toQuadraticMap J.linearEquiv
      fun v ↦ hg.apply_J_J v v
  have hsum : sigPos g.toQuadraticMap + sigNeg g.toQuadraticMap = Module.finrank ℝ V :=
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate g.toQuadraticMap
      (hg.nondegenerate.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hg.isSymm))
  have hdim := J.finrank_real_eq_two_mul_complexFinrank
  omega

/-- Every Norden metric has negative inertia index `J.complexFinrank`. -/
theorem sigNeg_eq (hg : J.IsNordenMetric g) :
    sigNeg g.toQuadraticMap = J.complexFinrank := by
  rw [← hg.sigPos_eq_sigNeg, hg.sigPos_eq]

/-- **Neutral Signature Theorem**: every Norden metric on a `2n`-dimensional real space has
neutral signature `(n, n)`. -/
theorem sigPos_and_sigNeg (hg : J.IsNordenMetric g) {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n) :
    sigPos g.toQuadraticMap = n ∧ sigNeg g.toQuadraticMap = n := by
  have hcf := J.finrank_real_eq_two_mul_complexFinrank
  rw [hg.sigPos_eq, hg.sigNeg_eq]
  omega

variable [FiniteDimensional ℝ V]

/-- Raising an index with `g̃` negates and applies `J` relative to raising with `g`. -/
theorem metricSharp_associatedNordenMetric (hg : J.IsNordenMetric g) (α : Module.Dual ℝ V) :
    (J.associatedNordenMetric g).metricSharp hg.nondegenerate_associatedNordenMetric α =
      -J (g.metricSharp hg.nondegenerate α) := by
  symm; rw [LinearMap.BilinForm.eq_metricSharp_iff]
  intro w
  rw [associatedNordenMetric_apply, map_neg, LinearMap.neg_apply, ← hg.apply_J_left,
    J.apply_apply, map_neg, LinearMap.neg_apply, neg_neg,
    LinearMap.BilinForm.apply_metricSharp_apply]

/-- Raising an index of `B` via `g̃` yields `-J ∘ g.metricOp B`. -/
theorem metricOp_associatedNordenMetric (hg : J.IsNordenMetric g) (B : LinearMap.BilinForm ℝ V) :
    (J.associatedNordenMetric g).metricOp hg.nondegenerate_associatedNordenMetric B =
      -J.toLinearMap.comp (g.metricOp hg.nondegenerate B) := by
  ext u
  rw [LinearMap.BilinForm.metricOp_def, LinearMap.BilinForm.metricOp_def]
  exact hg.metricSharp_associatedNordenMetric (B u)

/-- Raising an index of `g̃` via `g` equals `J`. -/
theorem metricOp_associatedNordenMetric_self (hg : J.IsNordenMetric g) :
    g.metricOp hg.nondegenerate (J.associatedNordenMetric g) = J.toLinearMap := by
  symm; rw [LinearMap.BilinForm.eq_metricOp_iff hg.nondegenerate]
  intro u v; change g (J u) v = J.associatedNordenMetric g u v
  rw [hg.apply_J_left, associatedNordenMetric_apply]

theorem metricOp_compLeft_J (hg : J.IsNordenMetric g) (B : LinearMap.BilinForm ℝ V) :
    g.metricOp hg.nondegenerate (B.compLeft J.toLinearMap) =
      (g.metricOp hg.nondegenerate B).comp J.toLinearMap :=
  ((LinearMap.BilinForm.eq_metricOp_iff hg.nondegenerate _ _).2 fun _ _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.BilinForm.apply_metricOp_apply,
      LinearMap.BilinForm.compLeft_apply]).symm

theorem metricOp_compRight_J (hg : J.IsNordenMetric g) (B : LinearMap.BilinForm ℝ V) :
    g.metricOp hg.nondegenerate (B.compRight J.toLinearMap) =
      J.toLinearMap.comp (g.metricOp hg.nondegenerate B) :=
  ((LinearMap.BilinForm.eq_metricOp_iff hg.nondegenerate _ _).2 fun u v ↦ by
    change g (J (g.metricOp hg.nondegenerate B u)) v = B u (J v)
    rw [hg.apply_J_left, LinearMap.BilinForm.apply_metricOp_apply]).symm

/-- For a Norden metric `g`, moving `J` from the first slot to the second slot preserves
`metricTrace`: `tr_g(B(J ·, ·)) = tr_g(B(·, J ·))`. -/
theorem metricTrace_compLeft_J_eq_compRight_J (hg : J.IsNordenMetric g)
    (B : LinearMap.BilinForm ℝ V) :
    g.metricTrace hg.nondegenerate (B.compLeft J.toLinearMap) =
      g.metricTrace hg.nondegenerate (B.compRight J.toLinearMap) := by
  rw [LinearMap.BilinForm.metricTrace_def, LinearMap.BilinForm.metricTrace_def,
    hg.metricOp_compLeft_J, hg.metricOp_compRight_J]
  exact LinearMap.trace_mul_comm (R := ℝ) (M := V) (g.metricOp hg.nondegenerate B) J.toLinearMap

/-- For a Norden metric `g`, applying `J` to both slots negates `metricTrace`:
`tr_g(B(J ·, J ·)) = -tr_g(B)`. -/
theorem metricTrace_comp_J_J (hg : J.IsNordenMetric g) (B : LinearMap.BilinForm ℝ V) :
    g.metricTrace hg.nondegenerate (B.comp J.toLinearMap J.toLinearMap) =
      -g.metricTrace hg.nondegenerate B := by
  have h2 : (B.compRight J.toLinearMap).compRight J.toLinearMap = -B := by
    ext u v; change B u (J (J v)) = -B u v; rw [J.apply_apply, map_neg]
  rw [show B.comp J.toLinearMap J.toLinearMap = (B.compRight J.toLinearMap).compLeft J.toLinearMap
      from rfl,
    hg.metricTrace_compLeft_J_eq_compRight_J, h2, LinearMap.BilinForm.metricTrace_neg]

/-- Trace with respect to `g̃` equals `-tr_g(B(·, J·))`. -/
theorem metricTrace_associatedNordenMetric (hg : J.IsNordenMetric g)
    (B : LinearMap.BilinForm ℝ V) :
    (J.associatedNordenMetric g).metricTrace hg.nondegenerate_associatedNordenMetric B =
      -g.metricTrace hg.nondegenerate (B.compRight J.toLinearMap) := by
  rw [LinearMap.BilinForm.metricTrace_def, hg.metricOp_associatedNordenMetric B, map_neg,
    LinearMap.BilinForm.metricTrace_def, ← hg.metricOp_compRight_J B]

theorem metricTrace_associatedNordenMetric_g (hg : J.IsNordenMetric g) :
    g.metricTrace hg.nondegenerate (J.associatedNordenMetric g) = 0 := by
  rw [LinearMap.BilinForm.metricTrace_def, hg.metricOp_associatedNordenMetric_self, trace_J_eq_zero]

theorem metricTrace_associatedNordenMetric_self (hg : J.IsNordenMetric g) :
    (J.associatedNordenMetric g).metricTrace hg.nondegenerate_associatedNordenMetric
      (J.associatedNordenMetric g) = (Module.finrank ℝ V : ℝ) := by
  have hcomp : (J.associatedNordenMetric g).compRight J.toLinearMap = -g := by
    ext u v; change g u (J (J v)) = -g u v; rw [J.apply_apply, map_neg]
  rw [hg.metricTrace_associatedNordenMetric, hcomp]
  simp

/-- Dual-basis $J$-shifting identity: `∑ i, B (J dᵢ) bᵢ = ∑ i, B dᵢ (J bᵢ)`. -/
theorem sum_dualBasis_J_left_eq_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hg : J.IsNordenMetric g) (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ V) :
    ∑ i, B (J (g.dualBasis hg.nondegenerate b i)) (b i) =
      ∑ i, B (g.dualBasis hg.nondegenerate b i) (J (b i)) := by
  rw [show (∑ i, B (J (g.dualBasis hg.nondegenerate b i)) (b i)) =
      g.metricTrace hg.nondegenerate (B.compLeft J.toLinearMap) from
    (g.metricTrace_eq_sum_dualBasis hg.nondegenerate (B.compLeft J.toLinearMap) b).symm]
  rw [show (∑ i, B (g.dualBasis hg.nondegenerate b i) (J (b i))) =
      g.metricTrace hg.nondegenerate (B.compRight J.toLinearMap) from
    (g.metricTrace_eq_sum_dualBasis hg.nondegenerate (B.compRight J.toLinearMap) b).symm]
  exact hg.metricTrace_compLeft_J_eq_compRight_J B

/-- Dual-basis double-$J$ contraction identity: `∑ i, B (J dᵢ) (J bᵢ) = -∑ i, B dᵢ bᵢ`. -/
theorem sum_dualBasis_J_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hg : J.IsNordenMetric g) (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ V) :
    ∑ i, B (J (g.dualBasis hg.nondegenerate b i)) (J (b i)) =
      -∑ i, B (g.dualBasis hg.nondegenerate b i) (b i) := by
  rw [show (∑ i, B (J (g.dualBasis hg.nondegenerate b i)) (J (b i))) =
      g.metricTrace hg.nondegenerate (B.comp J.toLinearMap J.toLinearMap) from
    (g.metricTrace_eq_sum_dualBasis hg.nondegenerate
      (B.comp J.toLinearMap J.toLinearMap) b).symm]
  rw [← g.metricTrace_eq_sum_dualBasis hg.nondegenerate B b]
  exact hg.metricTrace_comp_J_J B

end IsNordenMetric
end FiniteDim
end TauCeti.AlmostComplexStructure

/-! ### 2. Smooth Almost Complex Manifolds with Norden Metric -/

open TauCeti.Manifold

namespace Manifold

section Definition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **almost complex manifold with Norden metric** (`(J, g)`), pairing a
`TauCeti.SmoothAlmostComplexStructure` with a smooth symmetric nondegenerate metric
`g : ContMDiffNondegenerateMetric` satisfying `g(J u, J v) = -g(u, v)` on every tangent fiber. -/
structure NordenStructure where
  /-- The underlying smooth almost complex structure `J`. -/
  toAlmostComplex : TauCeti.SmoothAlmostComplexStructure I M
  /-- The smooth symmetric nondegenerate Norden metric `g`. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Norden anti-isometry condition `g(J u, J v) = -g(u, v)`. -/
  metric_apply_J_J : ∀ (x : M) (u v : TangentSpace I x),
    metric x (toAlmostComplex x u) (toAlmostComplex x v) = -metric x u v

end Definition

section CovDerivOneForm

open TauCeti (SmoothForm mextDeriv)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The covariant derivative `(∇_u φ)(v)` of a smooth `1`-form `φ` with respect to a covariant
derivative `cov` on `TM`, taking the differentiation direction `u` first and vector `v` second. -/
def covDerivForm (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.hom (CovariantDerivative.trivial ℝ) (SmoothForm.degreeOneEquiv φ) x

theorem covDerivForm_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) :
    covDerivForm cov φ x =
      cov.hom (CovariantDerivative.trivial ℝ) (SmoothForm.degreeOneEquiv φ) x := by rfl

theorem covDerivForm_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    covDerivForm cov φ x u (Y x) =
      mvfderiv I (fun y ↦ SmoothForm.degreeOneEquiv φ y (Y y)) x u -
        SmoothForm.degreeOneEquiv φ x (cov Y x u) := by
  have hφ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv φ y)) x :=
    ((SmoothForm.degreeOneEquiv φ).contMDiff x).mdifferentiableAt (by simp)
  rw [covDerivForm_def, cov.hom_apply (CovariantDerivative.trivial ℝ) hφ hY u,
    CovariantDerivative.trivial_apply]

theorem covDerivForm_apply_extend (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) (u v : TangentSpace I x) :
    covDerivForm cov φ x u v =
      mvfderiv I (fun y ↦ SmoothForm.degreeOneEquiv φ y (extend E v y)) x u -
        SmoothForm.degreeOneEquiv φ x (cov (extend E v) x u) := by
  simpa using covDerivForm_apply cov φ (mdifferentiableAt_extend I E v) u

/-- For any torsion-free connection `∇`, the exterior derivative of a smooth `1`-form `φ` is the
skew-symmetrization of `∇φ`: `dφ(u, v) = (∇_u φ)(v) - (∇_v φ)(u)`. -/
theorem mextDeriv_one_apply_eq_covDerivForm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.IsTorsionFree)
    (φ : SmoothForm I M ℝ 1) (x : M) (u v : TangentSpace I x) :
    mextDeriv φ.val x ![u, v] = covDerivForm cov φ x u v - covDerivForm cov φ x v u := by
  let U := extend E u; let V := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hu : U x = u := extend_apply_self ..; have hv : V x = v := extend_apply_self ..
  have hd := SmoothForm.mextDeriv_apply_one (φ := φ) hU hV
  rw [hu, hv] at hd
  have htor := (isTorsionFree_iff cov).mp ht hU hV
  rw [hu, hv] at htor
  have hfun (W : Π y : M, TangentSpace I y) :
      (fun y ↦ φ.val y ![W y]) = fun y ↦ SmoothForm.degreeOneEquiv φ y (W y) :=
    funext fun y ↦ (SmoothForm.degreeOneEquiv_apply_apply_vec φ y (W y)).symm
  have hφ : φ.val x ![mlieBracket I U V x] =
      SmoothForm.degreeOneEquiv φ x (cov V x u) - SmoothForm.degreeOneEquiv φ x (cov U x v) := by
    rw [← htor, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub]
  rw [hd, hφ, hfun U, hfun V, covDerivForm_apply_extend, covDerivForm_apply_extend]; ring

/-- A smooth `1`-form `φ` is closed (`dφ = 0`) if and only if its covariant derivative with respect
to any torsion-free connection `∇` is symmetric: `(∇_u φ)(v) = (∇_v φ)(u)`. -/
theorem isClosed_smoothOneForm_iff_covDerivForm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.IsTorsionFree)
    (φ : SmoothForm I M ℝ 1) :
    φ.IsClosed ↔ ∀ (x : M) (u v : TangentSpace I x),
      covDerivForm cov φ x u v = covDerivForm cov φ x v u := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  refine ⟨fun h x u v ↦ ?_, fun h x ↦ ?_⟩
  · have hm : mextDeriv φ.val x ![u, v] = 0 := by simp [h x]
    rw [mextDeriv_one_apply_eq_covDerivForm ht φ x u v] at hm; linarith
  · ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    change (mextDeriv φ.val x w : ℝ) = 0
    rw [hw, mextDeriv_one_apply_eq_covDerivForm ht φ x (w 0) (w 1), h x (w 0) (w 1), sub_self]

end CovDerivOneForm

namespace NordenStructure

section Basic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Half-dimension `n = dim M / 2` of an almost complex manifold with Norden metric. -/
def halfDim : NordenStructure I M → ℕ := fun _ ↦ Module.finrank ℝ E / 2

theorem halfDim_def (S : NordenStructure I M) : S.halfDim = Module.finrank ℝ E / 2 := by rfl

variable (S : NordenStructure I M)

/-- The almost complex endomorphism `J_x : T_x M →L[ℝ] T_x M` at `x : M`. -/
@[expose] def J (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  S.toAlmostComplex.toEndomorphism x

theorem J_def (x : M) : S.J x = S.toAlmostComplex.toEndomorphism x := by rfl

theorem J_apply (x : M) (u : TangentSpace I x) :
    S.J x u = S.toAlmostComplex x u := by rfl

@[simp, grind =] theorem J_apply_J (x : M) (u : TangentSpace I x) :
    S.J x (S.J x u) = -u := S.toAlmostComplex.apply_apply x u

/-- Two Norden structures with the same `J` and `g` are equal. -/
@[ext] theorem ext {S₁ S₂ : NordenStructure I M}
    (hJ : ∀ x u, S₁.J x u = S₂.J x u) (hg : ∀ x u v, S₁.metric x u v = S₂.metric x u v) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨TauCeti.SmoothAlmostComplexStructure.ext hJ, ContMDiffNondegenerateMetric.ext hg⟩

/-- At every point `x : M`, `S.metric x` is a pointwise Norden metric for `J_x`. -/
theorem isNordenMetric (x : M) :
    (S.toAlmostComplex.almostComplexStructureAt x).IsNordenMetric (S.metric x).toBilinForm :=
  ⟨S.metric.symm x, S.metric.nondegenerate x, fun u v ↦ by
    simpa [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
      S.metric_apply_J_J x u v⟩

theorem metric_J_apply (x : M) (u v : TangentSpace I x) :
    S.metric x (S.J x u) v = S.metric x u (S.J x v) := by
  simpa [J_apply] using (S.isNordenMetric x).apply_J_left u v

theorem metric_J_J (x : M) (u v : TangentSpace I x) :
    S.metric x (S.J x u) (S.J x v) = -S.metric x u v :=
  S.metric_apply_J_J x u v

theorem metric_J_comm (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.J x v) = S.metric x v (S.J x u) := by
  rw [← S.metric_J_apply, S.metric.apply_comm]

theorem contMDiff_J :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.J x)) :=
  S.toAlmostComplex.toEndomorphism.contMDiff

theorem contMDiff_J_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.J x (X x)) := S.toAlmostComplex.contMDiff_apply hX

theorem mdifferentiableAt_J (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.J y)) x :=
  (S.toAlmostComplex.toEndomorphism.contMDiff x).mdifferentiableAt (by simp)

theorem mdifferentiableAt_J_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.J y (Y y)) x :=
  S.toAlmostComplex.mdifferentiableAt_apply hY

/-- On any nonempty Norden manifold, `dim M = 2 * halfDim`. -/
theorem finrank_eq_two_mul_halfDim [Nonempty M] : Module.finrank ℝ E = 2 * S.halfDim := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h := (S.toAlmostComplex.almostComplexStructureAt x).finrank_real_eq_two_mul_complexFinrank
  change Module.finrank ℝ E = 2 * _ at h
  rw [halfDim_def]; omega

private theorem associatedMetric_bilin_eq (x : M) :
    ((S.metric x).comp (S.J x)).toBilinForm =
      (S.toAlmostComplex.almostComplexStructureAt x).associatedNordenMetric
        (S.metric x).toBilinForm := by
  ext u v
  simp only [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.comp_apply,
    TauCeti.AlmostComplexStructure.associatedNordenMetric_apply,
    TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  exact S.metric_J_apply x u v

/-- The **associated (twin) smooth Norden metric** `g̃(u, v) = g(u, J v)`. -/
def associatedMetric : ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    ⟨fun x ↦ (S.metric x).comp (S.J x),
      S.metric.contMDiff.clm_bundle_comp S.toAlmostComplex.toEndomorphism.contMDiff⟩
  symm x := by
    change ((S.metric x).comp (S.J x)).toBilinForm.IsSymm
    rw [S.associatedMetric_bilin_eq]
    exact (S.isNordenMetric x).isSymm_associatedNordenMetric
  nondegenerate x := by
    change ((S.metric x).comp (S.J x)).toBilinForm.Nondegenerate
    rw [S.associatedMetric_bilin_eq]
    exact (S.isNordenMetric x).nondegenerate_associatedNordenMetric

theorem associatedMetric_def (x : M) : S.associatedMetric x = (S.metric x).comp (S.J x) := by rfl

@[simp, grind =] theorem associatedMetric_apply (x : M) (u v : TangentSpace I x) :
    S.associatedMetric x u v = S.metric x u (S.J x v) := by
  rw [S.associatedMetric_def, ContinuousLinearMap.comp_apply, S.metric_J_apply]

theorem associatedMetric_toBilinForm (x : M) :
    (S.associatedMetric x).toBilinForm =
      (S.toAlmostComplex.almostComplexStructureAt x).associatedNordenMetric
        (S.metric x).toBilinForm :=
  S.associatedMetric_bilin_eq x

theorem associatedMetric_isNordenMetric (x : M) :
    (S.toAlmostComplex.almostComplexStructureAt x).IsNordenMetric
      (S.associatedMetric x).toBilinForm := by
  rw [S.associatedMetric_toBilinForm]
  exact (S.isNordenMetric x).isNordenMetric_associatedNordenMetric

/-- Replacing `g` with its twin `g̃` yields a smooth Norden structure `(J, g̃)`. -/
@[expose] def toAssociatedStructure : NordenStructure I M where
  toAlmostComplex := S.toAlmostComplex
  metric := S.associatedMetric
  metric_apply_J_J x u v := by
    simpa using (S.associatedMetric_isNordenMetric x).apply_J_J u v

end Basic

section Core

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : NordenStructure I M)

/-- At every point `x : M`, `S.metric` has neutral signature `(halfDim, halfDim)`. -/
theorem signature_metric (x : M) : S.metric.signature x = (S.halfDim, S.halfDim) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hcf := (S.toAlmostComplex.almostComplexStructureAt x).finrank_real_eq_two_mul_complexFinrank
  change Module.finrank ℝ E = 2 * _ at hcf
  rw [Prod.ext_iff, ContMDiffNondegenerateMetric.signature_fst,
    ContMDiffNondegenerateMetric.signature_snd, (S.isNordenMetric x).sigPos_eq,
    (S.isNordenMetric x).sigNeg_eq, halfDim_def]
  exact ⟨by omega, by omega⟩

/-- The twin Norden metric `g̃` also has neutral signature `(halfDim, halfDim)` everywhere. -/
theorem signature_associatedMetric (x : M) :
    S.associatedMetric.signature x = (S.halfDim, S.halfDim) :=
  S.toAssociatedStructure.signature_metric x

/-! ### 3. Levi-Civita Connection, Fundamental Tensor `F`, Lie 1-Forms, and `‖∇J‖²` -/

/-- The Levi-Civita connection `∇` of the Norden metric `S.metric`. -/
def cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  S.metric.leviCivitaConnection

theorem cov_def : S.cov = S.metric.leviCivitaConnection := by rfl

theorem isLeviCivitaConnection : S.metric.IsLeviCivitaConnection S.cov :=
  S.metric.isLeviCivitaConnection_leviCivitaConnection

theorem isMetricCompatible : S.metric.IsMetricCompatible S.cov :=
  S.isLeviCivitaConnection.isMetricCompatible

theorem isTorsionFree : S.cov.IsTorsionFree :=
  (isTorsionFree_iff_torsion_eq_zero S.cov).mpr S.isLeviCivitaConnection.torsion

instance instContMDiffCovariantDerivative : ContMDiffCovariantDerivative S.cov ∞ :=
  S.isLeviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- The covariant derivative `∇J` as a continuous bilinear map at `x : M`. -/
def covDerivJCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  S.cov.hom S.cov S.J x

/-- The covariant derivative `∇J` at `x : M`, viewed as `u ↦ v ↦ (∇_u J)(v)`. -/
def covDerivJ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.covDerivJCLM x).toLinearMap₁₂

theorem covDerivJCLM_def (x : M) : S.covDerivJCLM x = S.cov.hom S.cov S.J x := by rfl

theorem covDerivJ_def (x : M) :
    S.covDerivJ x = (S.cov.hom S.cov S.J x).toLinearMap₁₂ := by rfl

@[simp, grind =] theorem covDerivJCLM_apply (x : M) (u v : TangentSpace I x) :
    S.covDerivJCLM x u v = S.covDerivJ x u v := by rfl

theorem covDerivJ_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivJ x u (Y x) = S.cov (fun y ↦ S.J y (Y y)) x u - S.J x (S.cov Y x u) :=
  S.cov.hom_apply S.cov (S.mdifferentiableAt_J x) hY u

theorem covDerivJ_apply_extend (x : M) (u v : TangentSpace I x) :
    S.covDerivJ x u v =
      S.cov (fun y ↦ S.J y (extend E v y)) x u - S.J x (S.cov (extend E v) x u) :=
  S.cov.hom_apply_eq_extend S.cov (S.mdifferentiableAt_J x) u v

/-- Smoothness of `∇J` as a section of `Hom(TM, End(TM))`. -/
theorem contMDiff_covDerivJCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
        x (S.covDerivJCLM x)) := by
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt (E →L[ℝ] E)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x₀
  let b := Module.finBasis ℝ E
  have hL (j) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b j)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b j
  have hfirst (i) : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z)
        y (S.covDerivJCLM y (e.localFrame b i y))) e.baseSet := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e) b contMDiffOn_id
      (fun y hy ↦ ⟨hy, hy⟩) (A := fun y ↦ S.covDerivJCLM y (e.localFrame b i y)) fun j ↦ ?_
    have hcovJL := S.isLeviCivitaConnection.contMDiffOn le_rfl e.open_baseSet
      (S.contMDiff_J.contMDiffOn.clm_bundle_apply (hL j))
    have hcovL := S.isLeviCivitaConnection.contMDiffOn le_rfl e.open_baseSet (hL j)
    refine ((hcovJL.clm_bundle_apply (hL i)).sub_section
      (S.contMDiff_J.contMDiffOn.clm_bundle_apply
        (hcovL.clm_bundle_apply (hL i)))).congr fun y hy ↦
      congrArg (TotalSpace.mk' E y) ?_
    have hLj : MDiffAt (T% (e.localFrame b j)) y :=
      ((hL j y hy).contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
    exact S.covDerivJ_apply hLj (e.localFrame b i y)
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (S.covDerivJCLM y)) (e.baseSet ∩ e'.baseSet) :=
    contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b contMDiffOn_id
      (fun y hy ↦ hy) (A := S.covDerivJCLM) fun i ↦ (hfirst i).mono Set.inter_subset_left
  exact (hhom.contMDiffAt ((e.open_baseSet.inter e'.open_baseSet).mem_nhds
    ⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀,
     mem_baseSet_trivializationAt (E →L[ℝ] E) _ x₀⟩)).contMDiffWithinAt

/-- Anticommutation of `∇_u J` with `J`: `(∇_u J)(J v) = -J ((∇_u J) v)`. -/
theorem covDerivJ_apply_J (x : M) (u v : TangentSpace I x) :
    S.covDerivJ x u (S.J x v) = -S.J x (S.covDerivJ x u v) := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hJY : MDiffAt (T% fun y ↦ S.J y (Y y)) x := S.toAlmostComplex.mdifferentiableAt_apply hY
  have hneg_eq : (-Y) = (fun _ : M ↦ (-1 : ℝ)) • Y := by ext y; simp
  have hcov_neg : S.cov (-Y) x u = -S.cov Y x u := by
    rw [hneg_eq, S.cov.isCovariantDerivativeOnUniv.leibniz hY
      (mdifferentiableAt_const (c := (-1 : ℝ))) (Set.mem_univ x)]
    simp [mvfderiv_const]
  have hJJ : (fun y ↦ S.J y (S.J y (Y y))) = -Y := funext fun y ↦ S.J_apply_J y (Y y)
  have h1 := S.covDerivJ_apply hJY u
  have h2 := S.covDerivJ_apply hY u
  have hv : Y x = v := extend_apply_self ..
  rw [hv] at h1 h2
  rw [h1, h2, hJJ, hcov_neg, map_sub, S.J_apply_J]
  abel

/-- The fundamental `(0, 3)`-tensor `F(u, v, w) = g((∇_u J) v, w)`. -/
def tensorF (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (S.covDerivJ x).compr₂ (S.metric x).toBilinForm

theorem tensorF_def (x : M) :
    S.tensorF x = (S.covDerivJ x).compr₂ (S.metric x).toBilinForm := by rfl

theorem tensorF_apply_eq (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.metric x (S.covDerivJ x u v) w := by rfl

theorem tensorF_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u w : TangentSpace I x) :
    S.tensorF x u (Y x) w =
      S.metric x (S.cov (fun y ↦ S.J y (Y y)) x u - S.J x (S.cov Y x u)) w := by
  rw [tensorF_apply_eq, S.covDerivJ_apply hY u]

/-- **Symmetry of `F` in its last two slots**: `F(u, v, w) = F(u, w, v)`. -/
theorem tensorF_comm_right (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.tensorF x u w v := by
  let Y := extend E v; let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hm1 := S.isMetricCompatible.mvfderiv_eq (S.toAlmostComplex.mdifferentiableAt_apply hY) hZ u
  have hm2 := S.isMetricCompatible.mvfderiv_eq hY (S.toAlmostComplex.mdifferentiableAt_apply hZ) u
  have hfn : (fun y ↦ S.metric y (S.toAlmostComplex y (Y y)) (Z y)) =
      fun y ↦ S.metric y (Y y) (S.toAlmostComplex y (Z y)) :=
    funext fun y ↦ S.metric_J_apply y (Y y) (Z y)
  rw [hfn] at hm1
  have heq : S.metric x (S.cov (fun y ↦ S.J y (Y y)) x u) w +
      S.metric x (S.J x v) (S.cov Z x u) =
      S.metric x (S.cov Y x u) (S.J x w) +
      S.metric x v (S.cov (fun y ↦ S.J y (Z y)) x u) := by
    have h0 := hm1.symm.trans hm2
    have hv : Y x = v := extend_apply_self ..; have hw : Z x = w := extend_apply_self ..
    rw [hv, hw] at h0
    exact h0
  have hv : Y x = v := extend_apply_self ..; have hw : Z x = w := extend_apply_self ..
  rw [← hv, ← hw, S.tensorF_apply hY u (Z x), S.tensorF_apply hZ u (Y x), hv, hw]
  simp only [map_sub, sub_apply]
  have h1 := S.metric_J_apply x (S.cov Y x u) w
  have h2 : S.metric x (S.J x v) (S.cov Z x u) = S.metric x (S.J x (S.cov Z x u)) v := by
    rw [S.metric.apply_comm, S.metric_J_apply x _ v]
  have h3 := S.metric.apply_comm x v (S.cov (fun y ↦ S.J y (Z y)) x u)
  linarith

/-- **$J$-invariance of `F` in its last two slots**: `F(u, J v, J w) = F(u, v, w)`. -/
theorem tensorF_apply_J_J (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u (S.J x v) (S.J x w) = S.tensorF x u v w := by
  rw [tensorF_apply_eq, S.covDerivJ_apply_J, map_neg, neg_apply, S.metric_J_J, neg_neg,
    tensorF_apply_eq]

/-- **Anti-symmetry under moving `J` between the last two slots**:
`F(u, J v, w) = -F(u, v, J w)`. -/
theorem tensorF_apply_J_left (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u (S.J x v) w = -S.tensorF x u v (S.J x w) := by
  have h := S.tensorF_apply_J_J x u v (S.J x w)
  rw [S.J_apply_J, map_neg] at h
  linarith

/-- `F(u, v, J w) = -F(u, J v, w)`. -/
theorem tensorF_apply_J_right (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v (S.J x w) = -S.tensorF x u (S.J x v) w := by
  linarith [S.tensorF_apply_J_left x u v w]

/-- `∇_u J` is traceless: `tr(∇_u J) = 0`. -/
theorem trace_covDerivJ_eq_zero (x : M) (u : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (S.covDerivJ x u) = 0 :=
  (S.toAlmostComplex.almostComplexStructureAt x).trace_eq_zero_of_anticommute_J fun v ↦ by
    simpa [J_apply] using S.covDerivJ_apply_J x u v

/-- `J ∘ ∇_u J` is traceless: `tr(J ∘ ∇_u J) = 0`. -/
theorem trace_J_comp_covDerivJ_eq_zero (x : M) (u : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) ((S.J x).toLinearMap.comp (S.covDerivJ x u)) = 0 := by
  rw [J_def, ← TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  exact (S.toAlmostComplex.almostComplexStructureAt x).trace_J_comp_eq_zero_of_anticommute_J
    fun v ↦ by simpa [J_apply] using S.covDerivJ_apply_J x u v

/-- Metric trace of `F(u, ·, ·)` vanishes identically. -/
theorem metricTrace_tensorF_eq_zero (x : M) (u : TangentSpace I x) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.tensorF x u) = 0 := by
  have h : S.tensorF x u = (S.metric x).toBilinForm.compLeft (S.covDerivJ x u) := by
    ext v w; rfl
  rw [h, LinearMap.BilinForm.metricTrace_compLeft, S.trace_covDerivJ_eq_zero]

/-- Metric trace of `(v, w) ↦ F(u, v, J w)` vanishes identically. -/
theorem metricTrace_tensorF_J_eq_zero (x : M) (u : TangentSpace I x) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.BilinForm.compRight (S.tensorF x u) (S.J x).toLinearMap) = 0 := by
  have h : LinearMap.BilinForm.compRight (S.tensorF x u) (S.J x).toLinearMap =
      (S.metric x).toBilinForm.compLeft ((S.J x).toLinearMap.comp (S.covDerivJ x u)) := by
    ext v w
    simp only [LinearMap.BilinForm.compLeft_apply, LinearMap.comp_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe]
    change S.tensorF x u v (S.J x w) = _
    rw [tensorF_apply_eq, S.metric_J_apply]
  rw [h, LinearMap.BilinForm.metricTrace_compLeft, S.trace_J_comp_covDerivJ_eq_zero]

private def tensorFSlice (x : M) (z : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The **Lie `1`-form** `θ(z) = tr_g((u, v) ↦ F(u, v, z)) = g^{ij} F(eᵢ, eⱼ, z)`. -/
def leeFormTheta (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun z := (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.tensorFSlice x z)
  map_add' z₁ z₂ := by
    have h : S.tensorFSlice x (z₁ + z₂) = S.tensorFSlice x z₁ + S.tensorFSlice x z₂ := by
      ext u v; exact map_add (S.tensorF x u v) z₁ z₂
    rw [h, LinearMap.BilinForm.metricTrace_add]
  map_smul' c z := by
    have h : S.tensorFSlice x (c • z) = c • S.tensorFSlice x z := by
      ext u v; exact map_smul (S.tensorF x u v) c z
    rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl

theorem leeFormTheta_def (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by rfl

/-- The **associated Lie `1`-form** `θ^* = θ ∘ J`. -/
def leeFormThetaStar (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  (S.leeFormTheta x).comp (S.J x).toLinearMap

theorem leeFormThetaStar_def (x : M) :
    S.leeFormThetaStar x = (S.leeFormTheta x).comp (S.J x).toLinearMap := by rfl

@[simp, grind =] theorem leeFormThetaStar_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = S.leeFormTheta x (S.J x z) := by rfl

/-- Dual-basis formula for `θ`: `θ(z) = ∑ i, F(dᵢ, bᵢ, z)`. -/
theorem leeFormTheta_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (z : TangentSpace I x) :
    S.leeFormTheta x z =
      ∑ i, S.tensorF x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        (b i) z :=
  LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
    (S.metric.nondegenerate x) (S.tensorFSlice x z) b

/-- Pseudo-orthonormal basis formula for `θ`: `θ(z) = ∑ i, ε i * F(bᵢ, bᵢ, z)`. -/
theorem leeFormTheta_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    S.leeFormTheta x z = ∑ i, ε i * S.tensorF x (b i) (b i) z :=
  LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) (S.tensorFSlice x z) b ε hε hb

/-- **Endomorphism-trace formula for `θ`**: `θ(z) = tr(u ↦ (∇_u J) z)`. -/
theorem leeFormTheta_eq_trace (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = LinearMap.trace ℝ (TangentSpace I x) ((S.covDerivJ x).flip z) := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.covDerivJ x).flip z
  have hop :
      (S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x) (S.tensorFSlice x z) = L := by
    symm
    rw [LinearMap.BilinForm.eq_metricOp_iff (S.metric.nondegenerate x)]
    intro u v
    change S.metric x (S.covDerivJ x u z) v = S.tensorF x u v z
    rw [← S.tensorF_apply_eq, S.tensorF_comm_right]
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.tensorFSlice x z) = _
  rw [LinearMap.BilinForm.metricTrace_def, hop]

/-- Pseudo-orthonormal basis formula for `θ*`: `θ*(z) = ∑ i, ε i * F(b i, b i, J z)`. -/
theorem leeFormThetaStar_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = ∑ i, ε i * S.tensorF x (b i) (b i) (S.J x z) :=
  S.leeFormTheta_eq_sum_pseudoOrthonormal x b ε hε hb (S.J x z)

/-- Continuous-linear-map view of `θ` at `x : M`. -/
def leeFormThetaCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (S.leeFormTheta x).toContinuousLinearMap

/-- Continuous-linear-map view of `θ*` at `x : M`. -/
def leeFormThetaStarCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (S.leeFormThetaCLM x).comp (S.J x)

@[simp, grind =] theorem leeFormThetaCLM_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaCLM x z = S.leeFormTheta x z := by rfl

@[simp, grind =] theorem leeFormThetaStarCLM_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStarCLM x z = S.leeFormThetaStar x z := by rfl

/-- Smoothness of the Lee `1`-form `θ` as a section of the cotangent bundle. -/
theorem contMDiff_leeFormThetaCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.leeFormThetaCLM x)) := by
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt ℝ (Trivial M ℝ) x₀
  let b := Module.finBasis ℝ E
  let s := e.baseSet ∩ e'.baseSet
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (S.leeFormThetaCLM y)) s := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b contMDiffOn_id
      (fun y hy ↦ hy) (A := S.leeFormThetaCLM) fun j ↦ ?_
    have hL (k) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b k)) :=
      e.contMDiffOn_localFrame_baseSet ∞ b k
    have hterm (i) : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦
        e.localFrameCoeff I b i y (S.covDerivJCLM y (e.localFrame b i y) (e.localFrame b j y)))
        e.baseSet := by
      have hsec := (S.contMDiff_covDerivJCLM.contMDiffOn.clm_bundle_apply (hL i)).clm_bundle_apply
        (hL j)
      have hcoord := ((e.contMDiffOn_iff (fun y hy ↦ e.mem_source.mpr hy)).1 hsec).2
      refine ((b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn
        hcoord).congr fun y hy ↦ ?_
      rw [Function.comp_apply, e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hy
        (fun z ↦ S.covDerivJCLM z (e.localFrame b i z) (e.localFrame b j z)) i]
      set w := S.covDerivJCLM y (e.localFrame b i y) (e.localFrame b j y)
      have hw : w = ∑ k, b.coord k (e ⟨y, w⟩).2 • e.basisAt b hy k := by
        have hsymm : (e.linearEquivAt ℝ y hy).symm (e ⟨y, w⟩).2 = w := by
          rw [← e.linearEquivAt_apply (R := ℝ) y hy w, LinearEquiv.symm_apply_apply]
        conv_lhs => rw [← hsymm, ← b.sum_repr (e ⟨y, w⟩).2, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, (e.basisAt b hy).repr_self, smul_eq_mul]
    have hsum : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ ∑ i, e.localFrameCoeff I b i y
          (S.covDerivJCLM y (e.localFrame b i y) (e.localFrame b j y))) e.baseSet :=
      contMDiffOn_finsetSum fun i _ ↦ hterm i
    have hcongr : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ S.leeFormThetaCLM y (e.localFrame b j y)) s := by
      refine (hsum.mono Set.inter_subset_left).congr fun y hy ↦ ?_
      rw [S.leeFormThetaCLM_apply, S.leeFormTheta_eq_trace,
        trace_eq_sum_localFrameCoeff I b hy.1 ((S.covDerivJ y).flip (e.localFrame b j y))]; rfl
    intro y hy; rw [contMDiffWithinAt_totalSpace_iff]
    exact ⟨contMDiffWithinAt_id, hcongr y hy⟩
  exact (hhom.contMDiffAt ((e.open_baseSet.inter e'.open_baseSet).mem_nhds
    ⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀,
     mem_baseSet_trivializationAt ℝ (Trivial M ℝ) x₀⟩)).contMDiffWithinAt

/-- Smoothness of the associated Lee `1`-form `θ*` as a section of the cotangent bundle. -/
theorem contMDiff_leeFormThetaStarCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.leeFormThetaStarCLM x)) :=
  S.contMDiff_leeFormThetaCLM.clm_bundle_comp S.contMDiff_J

/-- The smooth differential `1`-form `θ`. -/
def leeFormThetaForm : TauCeti.SmoothForm I M ℝ 1 :=
  TauCeti.SmoothForm.degreeOneEquiv.symm ⟨S.leeFormThetaCLM, S.contMDiff_leeFormThetaCLM⟩

/-- The smooth differential `1`-form `θ*`. -/
def leeFormThetaStarForm : TauCeti.SmoothForm I M ℝ 1 :=
  TauCeti.SmoothForm.degreeOneEquiv.symm ⟨S.leeFormThetaStarCLM, S.contMDiff_leeFormThetaStarCLM⟩

@[simp, grind =] theorem leeFormThetaForm_apply (x : M) (v : Fin 1 → TangentSpace I x) :
    S.leeFormThetaForm.val x v = S.leeFormTheta x (v 0) :=
  TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply
    ⟨S.leeFormThetaCLM, S.contMDiff_leeFormThetaCLM⟩ x v

@[simp, grind =] theorem leeFormThetaStarForm_apply (x : M) (v : Fin 1 → TangentSpace I x) :
    S.leeFormThetaStarForm.val x v = S.leeFormThetaStar x (v 0) :=
  TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply
    ⟨S.leeFormThetaStarCLM, S.contMDiff_leeFormThetaStarCLM⟩ x v

/-- The **Lee vector field** `Ω` metrically dual to `θ`, characterized by `g(z, Ω) = θ(z)`. -/
def leeVector (x : M) : TangentSpace I x :=
  S.metric.sharp x (S.leeFormThetaCLM x)

theorem leeVector_def (x : M) : S.leeVector x = S.metric.sharp x (S.leeFormThetaCLM x) := by rfl

@[simp, grind =] theorem metric_leeVector_apply (x : M) (z : TangentSpace I x) :
    S.metric x (S.leeVector x) z = S.leeFormTheta x z := by
  rw [leeVector_def, S.metric.apply_sharp_apply]; rfl

@[simp, grind =] theorem metric_apply_leeVector (x : M) (z : TangentSpace I x) :
    S.metric x z (S.leeVector x) = S.leeFormTheta x z := by
  rw [S.metric.apply_comm, S.metric_leeVector_apply]

theorem contMDiff_leeVector : CMDiff ∞ (T% S.leeVector) :=
  S.metric.contMDiff_sharp le_rfl S.contMDiff_leeFormThetaCLM

private def covDerivJPair (x : M) (u v : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun w z ↦ S.metric x (S.covDerivJ x u w) (S.covDerivJ x v z))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private def covDerivJGram (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (S.covDerivJPair x u v))
    (fun u₁ u₂ v ↦ by
      rw [show S.covDerivJPair x (u₁ + u₂) v = S.covDerivJPair x u₁ v + S.covDerivJPair x u₂ v
        from by ext _ _; simp [covDerivJPair], LinearMap.BilinForm.metricTrace_add])
    (fun c u v ↦ by
      rw [show S.covDerivJPair x (c • u) v = c • S.covDerivJPair x u v from by
        ext _ _; simp [covDerivJPair], LinearMap.BilinForm.metricTrace_smul]; rfl)
    (fun u v₁ v₂ ↦ by
      rw [show S.covDerivJPair x u (v₁ + v₂) = S.covDerivJPair x u v₁ + S.covDerivJPair x u v₂
        from by ext _ _; simp [covDerivJPair], LinearMap.BilinForm.metricTrace_add])
    (fun c u v ↦ by
      rw [show S.covDerivJPair x u (c • v) = c • S.covDerivJPair x u v from by
        ext _ _; simp [covDerivJPair], LinearMap.BilinForm.metricTrace_smul]; rfl)

/-- The **squared norm** `‖∇J‖² = g^{ij} g^{kl} g((∇_{eᵢ} J) eₖ, (∇_{eⱼ} J) eₗ)` at `x : M`,
defined basis-freely by iterated metric trace. -/
def normSqCovDerivJ (x : M) : ℝ :=
  (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.covDerivJGram x)

/-- Dual-basis formula for `‖∇J‖²`:
`‖∇J‖² = ∑ i, ∑ k, g((∇_{dᵢ} J) dₖ, (∇_{bᵢ} J) bₖ)`. -/
theorem normSqCovDerivJ_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.normSqCovDerivJ x =
      ∑ i, ∑ k, S.metric x
        (S.covDerivJ x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
          ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b k))
        (S.covDerivJ x (b i) (b k)) := by
  rw [normSqCovDerivJ,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
      (S.metric.nondegenerate x) _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ b

/-- Triple dual-basis formula for `‖∇J‖²`:
`‖∇J‖² = ∑ i, ∑ k, ∑ p, F(dᵢ, dₖ, dₚ) * F(bᵢ, bₖ, bₚ)`. -/
theorem normSqCovDerivJ_eq_triple_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.normSqCovDerivJ x =
      ∑ i, ∑ k, ∑ p,
        S.tensorF x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
          ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b k)
          ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b p) *
        S.tensorF x (b i) (b k) (b p) := by
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  rw [S.normSqCovDerivJ_eq_sum_dualBasis x b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hrepr : S.covDerivJ x (b i) (b k) =
      ∑ p, S.tensorF x (b i) (b k) (b p) • d p := by
    conv_lhs => rw [← d.sum_repr (S.covDerivJ x (b i) (b k))]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg (· • d p) ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply]; rfl
  conv_lhs => rw [hrepr]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_comm]; rfl

/-- Pseudo-orthonormal basis formula for `‖∇J‖²`:
`‖∇J‖² = ∑ i, ∑ k, ε i * ε k * g((∇_{bᵢ} J) bₖ, (∇_{bᵢ} J) bₖ)`. -/
theorem normSqCovDerivJ_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) :
    S.normSqCovDerivJ x =
      ∑ i, ∑ k, ε i * ε k * S.metric x (S.covDerivJ x (b i) (b k)) (S.covDerivJ x (b i) (b k)) := by
  rw [normSqCovDerivJ,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
      (S.metric.nondegenerate x) _ b ε hε hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ε i * (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (S.covDerivJPair x (b i) (b i)) = _
  rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ b ε hε hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ε i * (ε k * S.metric x (S.covDerivJ x (b i) (b k)) (S.covDerivJ x (b i) (b k))) = _
  ring

/-- Triple pseudo-orthonormal basis formula for `‖∇J‖²`:
`‖∇J‖² = ∑ i, ∑ k, ∑ p, ε i * ε k * ε p * (F(bᵢ, bₖ, bₚ))²`. -/
theorem normSqCovDerivJ_eq_triple_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) :
    S.normSqCovDerivJ x =
      ∑ i, ∑ k, ∑ p, ε i * ε k * ε p * (S.tensorF x (b i) (b k) (b p)) ^ 2 := by
  have hd : ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b :
      ι → TangentSpace I x) = fun i ↦ ε i • b i := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff (S.metric.nondegenerate x) b _).2 fun i j ↦ ?_
    change S.metric x (ε i • b i) (b j) = if j = i then 1 else 0
    rw [map_smul, smul_apply, smul_eq_mul, hb i j]
    split_ifs with h1 h2 h2
    · subst h1; simpa only [sq] using hε i
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · simp
  rw [S.normSqCovDerivJ_eq_triple_sum_dualBasis x b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  rw [congrFun hd i, congrFun hd k, congrFun hd p]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- An almost complex manifold with Norden metric is **isotropic Kähler** if `‖∇J‖² = 0`
everywhere. -/
def IsIsotropicKahler : Prop := ∀ x : M, S.normSqCovDerivJ x = 0

theorem isIsotropicKahler_def : S.IsIsotropicKahler ↔ ∀ x : M, S.normSqCovDerivJ x = 0 := Iff.rfl

@[simp, grind =] theorem isIsotropicKahler_iff :
    S.IsIsotropicKahler ↔ ∀ x : M, S.normSqCovDerivJ x = 0 := Iff.rfl

/-! ### 4. Ganchev–Borisov Classes and Nijenhuis Equivalence -/

/-- Class `𝒲₀` (**Kähler manifolds with Norden metric**): `F = 0` everywhere. -/
def IsW0 : Prop := ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0

theorem isW0_def : S.IsW0 ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 := Iff.rfl

@[simp, grind =] theorem isW0_iff :
    S.IsW0 ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 := Iff.rfl

theorem isW0_iff_covDerivJ_eq_zero :
    S.IsW0 ↔ ∀ (x : M) (u v : TangentSpace I x), S.covDerivJ x u v = 0 :=
  ⟨fun h x u v ↦ (S.metric.nondegenerate x).1 _ fun w ↦ h x u v w,
   fun h x u v w ↦ by rw [tensorF_apply_eq, h x u v, map_zero, zero_apply]⟩

/-- Class `𝒲₁` (**conformal Kähler manifolds with Norden metric**). -/
def IsW1 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v w =
      (1 / (2 * (S.halfDim : ℝ))) *
        (S.metric x u v * S.leeFormTheta x w + S.metric x u w * S.leeFormTheta x v +
          S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
          S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v))

theorem isW1_def :
    S.IsW1 ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.tensorF x u v w =
          (1 / (2 * (S.halfDim : ℝ))) *
            (S.metric x u v * S.leeFormTheta x w + S.metric x u w * S.leeFormTheta x v +
              S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
              S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v)) := Iff.rfl

@[simp, grind =] theorem isW1_iff :
    S.IsW1 ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.tensorF x u v w =
          (1 / (2 * (S.halfDim : ℝ))) *
            (S.metric x u v * S.leeFormTheta x w + S.metric x u w * S.leeFormTheta x v +
              S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
              S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v)) := Iff.rfl

/-- The cyclic `𝒲₂` expression `Σ(u, v, w) = F(u, v, J w) + F(v, w, J u) + F(w, u, J v)`. -/
def w2CyclicSum (x : M) (u v w : TangentSpace I x) : ℝ :=
  S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v)

theorem w2CyclicSum_def (x : M) (u v w : TangentSpace I x) :
    S.w2CyclicSum x u v w =
      S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v) := by rfl

/-- Class `𝒲₂` (**special complex manifolds with Norden metric**): `Σ = 0` and `θ = 0`. -/
def IsW2 : Prop :=
  (∀ (x : M) (u v w : TangentSpace I x), S.w2CyclicSum x u v w = 0) ∧
    ∀ x : M, S.leeFormTheta x = 0

theorem isW2_def :
    S.IsW2 ↔
      (∀ (x : M) (u v w : TangentSpace I x), S.w2CyclicSum x u v w = 0) ∧
        ∀ x : M, S.leeFormTheta x = 0 := Iff.rfl

@[simp, grind =] theorem isW2_iff :
    S.IsW2 ↔
      (∀ (x : M) (u v w : TangentSpace I x), S.w2CyclicSum x u v w = 0) ∧
        ∀ x : M, S.leeFormTheta x = 0 := Iff.rfl

/-- Class `𝒲₃` (**quasi-Kähler manifolds with Norden metric**):
`F(u, v, w) + F(v, w, u) + F(w, u, v) = 0`. -/
def IsW3 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0

theorem isW3_def :
    S.IsW3 ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0 := Iff.rfl

@[simp, grind =] theorem isW3_iff :
    S.IsW3 ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0 := Iff.rfl

/-- Expressing the Nijenhuis tensor `N_J` via `∇J` using torsion-freeness of `∇`. -/
theorem nijenhuis_eq_via_covDerivJ (S : NordenStructure I M) (x : M)
    (u v : TangentSpace I x) :
    S.toAlmostComplex.nijenhuis x u v =
      S.covDerivJ x (S.J x u) v - S.covDerivJ x (S.J x v) u -
        S.J x (S.covDerivJ x u v) + S.J x (S.covDerivJ x v u) := by
  let X := extend E u; let Y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hJX : MDiffAt (T% fun y ↦ S.J y (X y)) x := S.toAlmostComplex.mdifferentiableAt_apply hX
  have hJY : MDiffAt (T% fun y ↦ S.J y (Y y)) x := S.toAlmostComplex.mdifferentiableAt_apply hY
  have hu : X x = u := extend_apply_self ..; have hv : Y x = v := extend_apply_self ..
  have hN := S.toAlmostComplex.nijenhuis_apply hX hY
  have hb1 := ((isTorsionFree_iff S.cov).mp S.isTorsionFree hJX hJY).symm
  have hb2 := ((isTorsionFree_iff S.cov).mp S.isTorsionFree hX hY).symm
  have hb3 := ((isTorsionFree_iff S.cov).mp S.isTorsionFree hJX hY).symm
  have hb4 := ((isTorsionFree_iff S.cov).mp S.isTorsionFree hX hJY).symm
  have hJ1 := S.covDerivJ_apply hY (S.J x u)
  have hJ2 := S.covDerivJ_apply hX (S.J x v)
  have hJ3 := S.covDerivJ_apply hY u
  have hJ4 := S.covDerivJ_apply hX v
  simp only [hu, hv] at hN hb1 hb2 hb3 hb4 hJ1 hJ2 hJ3 hJ4
  change S.toAlmostComplex.nijenhuis x u v =
      mlieBracket I (fun y ↦ S.J y (X y)) (fun y ↦ S.J y (Y y)) x - mlieBracket I X Y x -
        S.J x (mlieBracket I (fun y ↦ S.J y (X y)) Y x) -
        S.J x (mlieBracket I X (fun y ↦ S.J y (Y y)) x) at hN
  rw [hN, hb1, hb2, hb3, hb4, hJ1, hJ2, hJ3, hJ4]
  simp only [map_sub, S.J_apply_J]; abel

/-- **Nijenhuis–`F` identity**:
`g(N(u, v), w) = F(J u, v, w) - F(J v, u, w) + F(v, u, J w) - F(u, v, J w)`. -/
theorem metric_nijenhuis_eq_tensorF (x : M) (u v w : TangentSpace I x) :
    S.metric x (S.toAlmostComplex.nijenhuis x u v) w =
      S.tensorF x (S.J x u) v w - S.tensorF x (S.J x v) u w +
        S.tensorF x v u (S.J x w) - S.tensorF x u v (S.J x w) := by
  rw [S.nijenhuis_eq_via_covDerivJ]
  simp only [map_add, map_sub, add_apply, sub_apply, S.metric_J_apply, ← S.tensorF_apply_eq]
  ring

/-- `g(N(u, v), w) = Σ(J u, J v, w) - Σ(u, v, w)`. -/
theorem metric_nijenhuis_eq_w2CyclicSum (x : M) (u v w : TangentSpace I x) :
    S.metric x (S.toAlmostComplex.nijenhuis x u v) w =
      S.w2CyclicSum x (S.J x u) (S.J x v) w - S.w2CyclicSum x u v w := by
  rw [S.metric_nijenhuis_eq_tensorF, w2CyclicSum_def, w2CyclicSum_def, S.J_apply_J, S.J_apply_J]
  have h1 := S.tensorF_apply_J_J x (S.J x u) v w
  have h2 : S.tensorF x (S.J x v) w (-u) = -S.tensorF x (S.J x v) u w := by
    rw [map_neg, S.tensorF_comm_right]
  have h3 : S.tensorF x w (S.J x u) (-v) = S.tensorF x w u (S.J x v) := by
    rw [map_neg, S.tensorF_apply_J_left]; ring
  have h4 : S.tensorF x v w (S.J x u) = -S.tensorF x v u (S.J x w) := by
    rw [S.tensorF_comm_right x v w (S.J x u), S.tensorF_apply_J_left, S.tensorF_comm_right]
  linarith

/-- Cyclic sum identity:
`g(N(u, v), w) + g(N(v, w), u) + g(N(w, u), v) = -2 * Σ(u, v, w)`. -/
theorem cyclic_metric_nijenhuis_eq_neg_two_w2CyclicSum (x : M) (u v w : TangentSpace I x) :
    S.metric x (S.toAlmostComplex.nijenhuis x u v) w +
        S.metric x (S.toAlmostComplex.nijenhuis x v w) u +
        S.metric x (S.toAlmostComplex.nijenhuis x w u) v =
      -2 * S.w2CyclicSum x u v w := by
  rw [S.metric_nijenhuis_eq_tensorF x u v w, S.metric_nijenhuis_eq_tensorF x v w u,
    S.metric_nijenhuis_eq_tensorF x w u v, w2CyclicSum_def]
  have h1 := S.tensorF_comm_right x (S.J x u) v w
  have h2 := S.tensorF_comm_right x (S.J x v) w u
  have h3 := S.tensorF_comm_right x (S.J x w) u v
  have h4 : S.tensorF x v u (S.J x w) = -S.tensorF x v w (S.J x u) := by
    rw [S.tensorF_comm_right x v u (S.J x w), S.tensorF_apply_J_left, S.tensorF_comm_right]
  have h5 : S.tensorF x w v (S.J x u) = -S.tensorF x w u (S.J x v) := by
    rw [S.tensorF_comm_right x w v (S.J x u), S.tensorF_apply_J_left, S.tensorF_comm_right]
  have h6 : S.tensorF x u w (S.J x v) = -S.tensorF x u v (S.J x w) := by
    rw [S.tensorF_comm_right x u w (S.J x v), S.tensorF_apply_J_left, S.tensorF_comm_right]
  linarith

/-- Vanishing of the cyclic `𝒲₂` sum is equivalent to vanishing of the Nijenhuis tensor `N`. -/
theorem forall_w2CyclicSum_eq_zero_iff_nijenhuis_eq_zero :
    (∀ (x : M) (u v w : TangentSpace I x), S.w2CyclicSum x u v w = 0) ↔
      S.toAlmostComplex.nijenhuis = 0 := by
  constructor
  · intro h
    ext x u v
    refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
    change S.metric x (S.toAlmostComplex.nijenhuis x u v) w = 0
    rw [S.metric_nijenhuis_eq_w2CyclicSum, h, h, sub_zero]
  · intro h x u v w
    have hcyc := S.cyclic_metric_nijenhuis_eq_neg_two_w2CyclicSum x u v w
    rw [h] at hcyc
    simp only [Pi.zero_apply, zero_apply, map_zero] at hcyc
    linarith

/-- **Ganchev–Borisov characterization of `𝒲₂`**:
`(M, J, g) ∈ 𝒲₂ ↔ N = 0 ∧ θ = 0`. -/
theorem isW2_iff_nijenhuis_eq_zero_and_leeFormTheta_eq_zero :
    S.IsW2 ↔ S.toAlmostComplex.nijenhuis = 0 ∧ ∀ x : M, S.leeFormTheta x = 0 := by
  rw [isW2_iff, S.forall_w2CyclicSum_eq_zero_iff_nijenhuis_eq_zero]

variable {S}

theorem IsW0.leeFormTheta_eq_zero (h : S.IsW0) (x : M) : S.leeFormTheta x = 0 := by
  ext z
  have h0 : S.tensorFSlice x z = 0 := by ext u v; exact h x u v z
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.tensorFSlice x z) = 0
  rw [h0, LinearMap.BilinForm.metricTrace_zero]

theorem IsW0.isW1 (h : S.IsW0) : S.IsW1 := fun x u v w ↦ by
  rw [h x u v w, h.leeFormTheta_eq_zero x]; simp

theorem IsW0.isW2 (h : S.IsW0) : S.IsW2 :=
  ⟨fun x u v w ↦ by rw [w2CyclicSum_def, h, h, h]; ring, h.leeFormTheta_eq_zero⟩

theorem IsW0.isW3 (h : S.IsW0) : S.IsW3 := fun x u v w ↦ by
  rw [h, h, h]; ring

theorem IsW0.isIsotropicKahler (h : S.IsW0) : S.IsIsotropicKahler := fun x ↦ by
  rw [S.normSqCovDerivJ_eq_triple_sum_dualBasis x (Module.finBasis ℝ (TangentSpace I x))]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
  rw [h x, zero_mul]

/-- Every `𝒲₃`-manifold has vanishing Lie `1`-form: `θ = 0`. -/
theorem IsW3.leeFormTheta_eq_zero (h : S.IsW3) (x : M) : S.leeFormTheta x = 0 := by
  ext z
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have hsum : ∑ i, (S.tensorF x (d i) (b i) z + S.tensorF x (b i) z (d i) +
      S.tensorF x z (d i) (b i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ h x (d i) (b i) z
  have h1 : ∑ i, S.tensorF x (d i) (b i) z = S.leeFormTheta x z :=
    (S.leeFormTheta_eq_sum_dualBasis x b z).symm
  have h2 : ∑ i, S.tensorF x (b i) z (d i) = S.leeFormTheta x z := by
    have hcomm : ∀ i, S.tensorF x (b i) z (d i) = S.tensorF x (b i) (d i) z :=
      fun i ↦ S.tensorF_comm_right x (b i) z (d i)
    simp_rw [hcomm]
    exact (LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (S.metric.symm x)
      (S.metric.nondegenerate x) (S.tensorFSlice x z) b).symm
  have h3 : ∑ i, S.tensorF x z (d i) (b i) = 0 := by
    rw [← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
      (S.metric.nondegenerate x) (S.tensorF x z) b, S.metricTrace_tensorF_eq_zero]
  simp only [Finset.sum_add_distrib, h1, h2, h3, add_zero] at hsum
  change S.leeFormTheta x z = 0
  linarith

theorem IsW0.leeFormThetaStar_eq_zero (h : S.IsW0) (x : M) : S.leeFormThetaStar x = 0 := by
  ext z; simp [leeFormThetaStar_apply, h.leeFormTheta_eq_zero x]

/-- Every `𝒲₁`-manifold has vanishing Nijenhuis tensor (hence `J` is integrable). -/
theorem IsW1.nijenhuis_eq_zero (h : S.IsW1) : S.toAlmostComplex.nijenhuis = 0 := by
  rw [← S.forall_w2CyclicSum_eq_zero_iff_nijenhuis_eq_zero]
  intro x u v w
  rw [w2CyclicSum_def, h x u v (S.J x w), h x v w (S.J x u), h x w u (S.J x v)]
  simp only [S.J_apply_J, map_neg]
  rw [S.metric.apply_comm x v u, S.metric.apply_comm x w u, S.metric.apply_comm x w v,
    S.metric_J_comm x v u, S.metric_J_comm x w v, S.metric_J_comm x u w]
  ring

/-- On any `𝒲₁`-manifold, `F(u, v, Ω) = F(v, u, Ω)`. -/
theorem IsW1.tensorF_symm_leeVector (h : S.IsW1) (x : M) (u v : TangentSpace I x) :
    S.tensorF x u v (S.leeVector x) = S.tensorF x v u (S.leeVector x) := by
  rw [h x u v (S.leeVector x), h x v u (S.leeVector x), S.metric.apply_comm x v u,
    S.metric_J_comm x v u, S.metric_apply_leeVector x u, S.metric_apply_leeVector x v,
    ← S.metric_J_apply x u (S.leeVector x), S.metric_apply_leeVector x (S.J x u),
    ← S.metric_J_apply x v (S.leeVector x), S.metric_apply_leeVector x (S.J x v)]
  ring

end Core
section ConformalKahler

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : NordenStructure I M)

/-- Covariant derivative `∇θ` of the Lee `1`-form `θ`. -/
def covDerivTheta (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  covDerivForm S.cov S.leeFormThetaForm x

/-- Covariant derivative `∇θ*` of the associated Lee `1`-form `θ*`. -/
def covDerivThetaStar (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  covDerivForm S.cov S.leeFormThetaStarForm x

theorem covDerivTheta_def (x : M) : S.covDerivTheta x = covDerivForm S.cov S.leeFormThetaForm x :=
  by rfl

theorem covDerivThetaStar_def (x : M) :
    S.covDerivThetaStar x = covDerivForm S.cov S.leeFormThetaStarForm x := by rfl

theorem covDerivTheta_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivTheta x u (Y x) =
      mvfderiv I (fun y ↦ S.leeFormTheta y (Y y)) x u - S.leeFormTheta x (S.cov Y x u) := by
  rw [covDerivTheta_def, covDerivForm_apply S.cov S.leeFormThetaForm hY u]
  simp [leeFormThetaForm]

theorem covDerivThetaStar_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivThetaStar x u (Y x) =
      mvfderiv I (fun y ↦ S.leeFormTheta y (S.J y (Y y))) x u -
        S.leeFormTheta x (S.J x (S.cov Y x u)) := by
  rw [covDerivThetaStar_def, covDerivForm_apply S.cov S.leeFormThetaStarForm hY u]
  simp [leeFormThetaStarForm]

/-- Unconditional identity relating `∇θ*` and `∇θ`:
`(∇_x θ*)(y) = (∇_x θ)(J y) + F(x, y, Ω)`. -/
theorem covDerivThetaStar_eq (x : M) (u v : TangentSpace I x) :
    S.covDerivThetaStar x u v =
      S.covDerivTheta x u (S.J x v) + S.tensorF x u v (S.leeVector x) := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hJY : MDiffAt (T% fun y ↦ S.J y (Y y)) x := S.mdifferentiableAt_J_apply hY
  have h1 := S.covDerivThetaStar_apply hY u
  have h2 := S.covDerivTheta_apply hJY u
  have hF := S.tensorF_apply hY u (S.leeVector x)
  have hv : Y x = v := extend_apply_self ..
  rw [hv] at h1 h2 hF
  rw [h1, h2, hF, S.metric_apply_leeVector, map_sub]; ring

/-- Class `𝒲₁⁰` (**conformal Kähler Norden**): `(M, J, g) ∈ 𝒲₁` with closed Lee forms
`dθ = 0` and `dθ* = 0`. -/
def IsConformalKahlerNorden : Prop :=
  S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed

theorem isConformalKahlerNorden_def :
    S.IsConformalKahlerNorden =
      (S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed) := by rfl

@[grind =] theorem isConformalKahlerNorden_iff :
    S.IsConformalKahlerNorden ↔
      S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed := Iff.rfl

variable {S}

theorem IsW0.isConformalKahlerNorden (h : S.IsW0) : S.IsConformalKahlerNorden := by
  refine ⟨h.isW1, ?_, ?_⟩ <;>
  · rw [isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree]; intro x u v
    simp [covDerivForm_apply_extend, leeFormThetaForm, leeFormThetaStarForm,
      h.leeFormTheta_eq_zero, h.leeFormThetaStar_eq_zero, mvfderiv_const]

theorem IsConformalKahlerNorden.isW1 (h : S.IsConformalKahlerNorden) : S.IsW1 := h.1

theorem IsConformalKahlerNorden.isClosed_theta (h : S.IsConformalKahlerNorden) :
    S.leeFormThetaForm.IsClosed := h.2.1

theorem IsConformalKahlerNorden.isClosed_thetaStar (h : S.IsConformalKahlerNorden) :
    S.leeFormThetaStarForm.IsClosed := h.2.2

/-- **Conformal Kähler characterization**: a Norden manifold belongs to `𝒲₁⁰` iff it lies in
`𝒲₁` and both `(∇_x θ)(y)` and `(∇_x θ)(J y)` are symmetric in `(x, y)`. -/
theorem isConformalKahlerNorden_iff_covDeriv :
    S.IsConformalKahlerNorden ↔
      S.IsW1 ∧
        (∀ (x : M) (u v : TangentSpace I x), S.covDerivTheta x u v = S.covDerivTheta x v u) ∧
        (∀ (x : M) (u v : TangentSpace I x),
          S.covDerivTheta x u (S.J x v) = S.covDerivTheta x v (S.J x u)) := by
  rw [isConformalKahlerNorden_iff,
    isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree S.leeFormThetaForm,
    isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree S.leeFormThetaStarForm]
  refine ⟨fun ⟨hW1, h1, h2⟩ ↦ ⟨hW1, h1, fun x u v ↦ ?_⟩,
    fun ⟨hW1, h1, h2⟩ ↦ ⟨hW1, h1, fun x u v ↦ ?_⟩⟩
  · have heq := h2 x u v
    change S.covDerivThetaStar x u v = S.covDerivThetaStar x v u at heq
    rw [S.covDerivThetaStar_eq x u v, S.covDerivThetaStar_eq x v u,
      hW1.tensorF_symm_leeVector x u v] at heq
    exact add_right_cancel heq
  · change S.covDerivThetaStar x u v = S.covDerivThetaStar x v u
    rw [S.covDerivThetaStar_eq x u v, S.covDerivThetaStar_eq x v u, h2 x u v,
      hW1.tensorF_symm_leeVector x u v]

end ConformalKahler
end NordenStructure

end Manifold
