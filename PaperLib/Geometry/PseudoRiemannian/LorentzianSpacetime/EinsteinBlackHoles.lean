module

public import PaperLib.Analysis.ODE.SpinTeukolsky.RadialSeparation
public import PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import PaperLib.Geometry.PseudoRiemannian.KerrMetric
public import PaperLib.Geometry.RobertsonWalker.Ricci
public import PaperLib.Geometry.RobertsonWalker.Spacetime

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic

/-!
# Einstein Field Equations, Energy Conditions, Killing Horizons, and Black-Hole Bridges

Einstein tensor geometry, contracted Bianchi divergence-freeness, vacuum and matter Einstein field
equations (including the trace-reversed form and local energy-momentum conservation), the
Lorentzian energy and convergence condition hierarchy, Killing horizons and surface gravity, and
concrete spacetime witnesses bridging Minkowski, flat de Sitter, Eddington–Finkelstein
Schwarzschild, Kerr, and Hawking mass geometry under standard Lean axioms.

## Main declarations

- **Einstein tensor & contracted Bianchi** (`PaperLib.PseudoRiemannian`):
  `PaperLib.PseudoRiemannian.einsteinTensor`,
  `PaperLib.PseudoRiemannian.metricTrace_einsteinTensor`,
  `PaperLib.PseudoRiemannian.IsMetricCompatible.isSymm_einsteinTensor`,
  `PaperLib.PseudoRiemannian.IsMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two`,
  `PaperLib.PseudoRiemannian.IsMetricCompatible.derivBilinearTensor_einsteinTensor`,
  `PaperLib.PseudoRiemannian.IsMetricCompatible.divBilin_einsteinTensor_eq_zero`,
  `PaperLib.PseudoRiemannian.divBilin_einsteinTensor_eq_zero`.
- **Einstein field equations** (`PaperLib.LorentzianSpacetime`):
  `PaperLib.LorentzianSpacetime.IsVacuumEinstein`,
  `PaperLib.LorentzianSpacetime.SatisfiesEinsteinEquations`,
  `PaperLib.LorentzianSpacetime.satisfiesEinsteinEquations_iff_traceReversed`,
  `PaperLib.LorentzianSpacetime.isVacuumEinstein_iff_isEinsteinWith`,
  `PaperLib.LorentzianSpacetime.isVacuumEinstein_zero_iff_ricciFlat`,
  `PaperLib.LorentzianSpacetime.divBilin_eq_zero_of_satisfiesEinsteinEquations`.
- **Energy & convergence conditions** (`PaperLib.LorentzianSpacetime`):
  `PaperLib.LorentzianSpacetime.energyMomentumFlux`,
  `PaperLib.LorentzianSpacetime.NullEnergyConditionAt`/`NullEnergyCondition`,
  `PaperLib.LorentzianSpacetime.WeakEnergyConditionAt`/`WeakEnergyCondition`,
  `PaperLib.LorentzianSpacetime.DominantEnergyConditionAt`/`DominantEnergyCondition`,
  `PaperLib.LorentzianSpacetime.StrongEnergyConditionAt`/`StrongEnergyCondition`,
  `PaperLib.LorentzianSpacetime.NullConvergenceConditionAt`/`NullConvergenceCondition`,
  `PaperLib.LorentzianSpacetime.TimelikeConvergenceConditionAt`/`TimelikeConvergenceCondition`,
  the hierarchy `DEC ⇒ WEC ⇒ NEC`, `TCC ⇒ NCC`,
  `PaperLib.LorentzianSpacetime.nullConvergenceCondition_of_nullEnergyCondition`,
  `PaperLib.LorentzianSpacetime.timelikeConvergenceCondition_iff_strongEnergyCondition`, and
  cosmological constant results.
- **Killing horizons & black-hole bridges** (`PaperLib.LorentzianSpacetime`):
  `PaperLib.LorentzianSpacetime.IsKillingHorizonAt`,
  `PaperLib.LorentzianSpacetime.IsKillingHorizon`, uniqueness and rescaling of surface gravity,
  vanishing deformation and divergence, gradient formula `d(g(ξ, ξ)) = -2 κ ξ_♭`, Kostant
  self-acceleration commutation, constancy of surface gravity along null generators, Minkowski and
  flat de Sitter vacuum witnesses, Eddington–Finkelstein Schwarzschild horizon (`κ = 1 / (4 M)`),
  and Kerr–Teukolsky–Hawking Smarr and Christodoulou irreducible-mass identities.

## References

* Mohsen Fathi, Ariel Guzmán, J. R. Villanueva, *A causal magnetic black hole with finite
  self-energy*, arXiv:2608.06639 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Einstein Tensor and Contracted Bianchi Identity -/

namespace PaperLib.PseudoRiemannian

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

section EinsteinTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **Einstein tensor** `G = Ric - (R / 2) • g` of a smooth connection `cov` with respect to
a smooth nondegenerate metric `g`. -/
def einsteinTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm

theorem einsteinTensor_def (x : M) :
    einsteinTensor g cov x =
      cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm := by rfl

@[simp, grind =] theorem einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    einsteinTensor g cov x u v =
      cov.ricciTensor x u v - (g.scalarCurvature cov x / 2) * g x u v := by rfl

/-- Vanishing of the curvature tensor implies vanishing of the Einstein tensor. -/
theorem einsteinTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : einsteinTensor g cov x = 0 := by
  ext u v
  simp [einsteinTensor_apply, cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x h,
    g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov x h]

/-- Metric trace of the Einstein tensor: `tr_g(G) = (1 - n / 2) * R`. -/
theorem metricTrace_einsteinTensor (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (einsteinTensor g cov x) =
      (1 - (Module.finrank ℝ (TangentSpace I x) : ℝ) / 2) * g.scalarCurvature cov x := by
  rw [einsteinTensor_def, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    ← g.scalarCurvature_def cov x]; ring

/-- In dimension `2`, the metric trace of the Einstein tensor vanishes identically. -/
theorem metricTrace_einsteinTensor_eq_zero_of_finrank_eq_two (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) = 2) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (einsteinTensor g cov x) = 0 := by
  rw [metricTrace_einsteinTensor, hn]; norm_num

private theorem mdifferentiableAt_einsteinTensor_apply {x : M}
    ⦃α β : Π y : M, TangentSpace I y⦄ (hα : MDiffAt (T% α) x) (hβ : MDiffAt (T% β) x) :
    MDiffAt (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap (α y) (β y)) x := by
  have hS := (g.contMDiff_scalarCurvature cov).mdifferentiableAt (by simp) (x := x)
  have hfun : (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap (α y) (β y)) =
      (fun y ↦ cov.ricciTensor y (α y) (β y)) -
        (g.scalarCurvature cov * fun _ ↦ (2 : ℝ)⁻¹) * fun y ↦ g y (α y) (β y) :=
    funext fun y ↦ by simp [einsteinTensor_apply, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply]
  rw [hfun]
  exact (cov.mdifferentiableAt_ricciTensor_apply hα hβ).sub
    ((hS.mul mdifferentiableAt_const).mul (g.mdifferentiableAt_apply (by simp) hα hβ))

section MetricCompat
variable {g cov}

/-- Symmetry of the Einstein tensor for any torsion-free `g`-compatible connection. -/
theorem IsMetricCompatible.einsteinTensor_comm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    einsteinTensor g cov x u v = einsteinTensor g cov x v u := by
  rw [einsteinTensor_apply, einsteinTensor_apply, hcov.ricciTensor_comm ht x u v, g.apply_comm x]

/-- Bundled symmetry of the Einstein tensor for a torsion-free `g`-compatible connection. -/
theorem IsMetricCompatible.isSymm_einsteinTensor (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) : (einsteinTensor g cov x).IsSymm :=
  ⟨IsMetricCompatible.einsteinTensor_comm hcov ht x⟩

/-- Symmetry of the Einstein tensor for a Levi-Civita connection. -/
theorem IsLeviCivitaConnection.isSymm_einsteinTensor (hcov : g.IsLeviCivitaConnection cov)
    (x : M) : (einsteinTensor g cov x).IsSymm :=
  IsMetricCompatible.isSymm_einsteinTensor hcov.isMetricCompatible hcov.torsion x

/-- **Two-dimensional vanishing of the Einstein tensor**: for any `g`-compatible connection on a
`2`-dimensional manifold, `G = 0` identically. -/
theorem IsMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two
    (hcov : g.IsMetricCompatible cov) (x : M) (hn : Module.finrank ℝ (TangentSpace I x) = 2) :
    einsteinTensor g cov x = 0 := by
  let b : Module.Basis (Fin 2) ℝ (TangentSpace I x) := Module.finBasisOfFinrankEq ℝ _ hn
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let R4 : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ :=
    fun a₁ a₂ a₃ a₄ ↦ g x (cov.curvatureTensor x a₁ a₂ a₃) a₄
  have hfirst (a₁ a₂ a₃ a₄) : R4 a₁ a₂ a₃ a₄ = -R4 a₂ a₁ a₃ a₄ := by
    simp only [R4, cov.curvatureTensor_antisymm x a₁ a₂, LinearMap.neg_apply, map_neg, neg_apply]
  have hlast (a₁ a₂ a₃ a₄) : R4 a₁ a₂ a₃ a₄ = -R4 a₁ a₂ a₄ a₃ := by
    simpa only [R4, g.apply_comm x] using hcov.apply_curvatureTensor_eq_neg x a₁ a₂ a₃ a₄
  have hexp (q : TangentSpace I x) : q = b.repr q 0 • b 0 + b.repr q 1 • b 1 := by
    have h := b.sum_repr q; rw [Fin.sum_univ_two] at h; exact h.symm
  set c : ℝ := R4 (b 0) (b 1) (b 0) (b 1)
  have hR4_basis (w u v z : TangentSpace I x) :
      R4 w u v z = (b.repr w 0 * b.repr u 1 - b.repr w 1 * b.repr u 0) *
        (b.repr v 0 * b.repr z 1 - b.repr v 1 * b.repr z 0) * c := by
    have hR4_ab (a₁ a₂ v₀ z₀ : TangentSpace I x) :
        R4 a₁ a₂ v₀ z₀ =
          (b.repr a₁ 0 * b.repr a₂ 1 - b.repr a₁ 1 * b.repr a₂ 0) * R4 (b 0) (b 1) v₀ z₀ := by
      conv_lhs => rw [hexp a₁, hexp a₂]
      simp only [R4, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        add_apply, smul_apply, smul_eq_mul]
      have h00 : R4 (b 0) (b 0) v₀ z₀ = 0 := by linarith [hfirst (b 0) (b 0) v₀ z₀]
      have h11 : R4 (b 1) (b 1) v₀ z₀ = 0 := by linarith [hfirst (b 1) (b 1) v₀ z₀]
      have h10 : R4 (b 1) (b 0) v₀ z₀ = -R4 (b 0) (b 1) v₀ z₀ := hfirst (b 1) (b 0) v₀ z₀
      dsimp only [R4] at h00 h11 h10; rw [h00, h11, h10]; ring
    have hR4_cd (a₁ a₂ v₀ z₀ : TangentSpace I x) :
        R4 a₁ a₂ v₀ z₀ =
          (b.repr v₀ 0 * b.repr z₀ 1 - b.repr v₀ 1 * b.repr z₀ 0) * R4 a₁ a₂ (b 0) (b 1) := by
      conv_lhs => rw [hexp v₀, hexp z₀]
      simp only [R4, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      have h00 : R4 a₁ a₂ (b 0) (b 0) = 0 := by linarith [hlast a₁ a₂ (b 0) (b 0)]
      have h11 : R4 a₁ a₂ (b 1) (b 1) = 0 := by linarith [hlast a₁ a₂ (b 1) (b 1)]
      have h10 : R4 a₁ a₂ (b 1) (b 0) = -R4 a₁ a₂ (b 0) (b 1) := hlast a₁ a₂ (b 1) (b 0)
      dsimp only [R4] at h00 h11 h10; rw [h00, h11, h10]; ring
    rw [hR4_ab w u v z, hR4_cd (b 0) (b 1) v z]; ring
  set g00 := g x (b 0) (b 0); set g01 := g x (b 0) (b 1); set g11 := g x (b 1) (b 1)
  have hsym01 : g x (b 1) (b 0) = g01 := g.apply_comm x (b 1) (b 0)
  have hgb (i j : Fin 2) : b.repr (d i) 0 * g x (b 0) (b j) + b.repr (d i) 1 * g x (b 1) (b j) =
      if j = i then 1 else 0 := by
    have h1 : g x (d i) (b j) = if j = i then 1 else 0 := by
      simpa [ContinuousLinearMap.toBilinForm_apply] using
        LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b i j
    rw [hexp (d i)] at h1
    simpa only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] using h1
  have h00 : b.repr (d 0) 0 * g00 + b.repr (d 0) 1 * g01 = 1 := by simpa [g00, hsym01] using hgb 0 0
  have h01 : b.repr (d 0) 0 * g01 + b.repr (d 0) 1 * g11 = 0 := by simpa [g01, g11] using hgb 0 1
  have h10 : b.repr (d 1) 0 * g00 + b.repr (d 1) 1 * g01 = 0 := by simpa [g00, hsym01] using hgb 1 0
  have h11 : b.repr (d 1) 0 * g01 + b.repr (d 1) 1 * g11 = 1 := by simpa [g01, g11] using hgb 1 1
  set Δ := g00 * g11 - g01 ^ 2
  have hΔ : Δ ≠ 0 := fun hΔ0 ↦ by
    have h1 : b.repr (d 0) 0 * Δ = g11 := by linear_combination g11 * h00 - g01 * h01
    have h2 : b.repr (d 0) 1 * Δ = -g01 := by linear_combination g00 * h01 - g01 * h00
    have h3 : b.repr (d 1) 1 * Δ = g00 := by linear_combination g00 * h11 - g01 * h10
    rw [hΔ0, mul_zero] at h1 h2 h3
    have hg00 : g00 = 0 := h3.symm
    have hg01 : g01 = 0 := by linarith
    rw [hg00, hg01] at h00; norm_num at h00
  have hd00 : b.repr (d 0) 0 = g11 / Δ := by
    field_simp [hΔ]; linear_combination g11 * h00 - g01 * h01
  have hd01 : b.repr (d 0) 1 = -g01 / Δ := by
    field_simp [hΔ]; linear_combination g00 * h01 - g01 * h00
  have hd10 : b.repr (d 1) 0 = -g01 / Δ := by
    field_simp [hΔ]; linear_combination g11 * h10 - g01 * h11
  have hd11 : b.repr (d 1) 1 = g00 / Δ := by
    field_simp [hΔ]; linear_combination g00 * h11 - g01 * h10
  have hRic_eq : cov.ricciTensor x = (-c / Δ) • (g x).toBilinForm := by
    ext u v
    rw [ricciTensor_eq_metricTrace g cov x u v,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
    simp only [Fin.sum_univ_two, LinearMap.BilinForm.compLeft_apply,
      ContinuousLinearMap.toBilinForm_apply, LinearMap.flip_apply, LinearMap.smul_apply,
      smul_eq_mul]
    change R4 (d 0) u v (b 0) + R4 (d 1) u v (b 1) = (-c / Δ) * g x u v
    rw [hR4_basis (d 0) u v (b 0), hR4_basis (d 1) u v (b 1)]
    have hguv : g x u v = b.repr u 0 * b.repr v 0 * g00 +
        (b.repr u 0 * b.repr v 1 + b.repr u 1 * b.repr v 0) * g01 +
        b.repr u 1 * b.repr v 1 * g11 := by
      conv_lhs => rw [hexp u, hexp v]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g00, g01, g11, hsym01]
      ring
    have hb00 : b.repr (b 0) 0 = 1 := by simp [b.repr_self]
    have hb01 : b.repr (b 0) 1 = 0 := by simp [b.repr_self]
    have hb10 : b.repr (b 1) 0 = 0 := by simp [b.repr_self]
    have hb11 : b.repr (b 1) 1 = 1 := by simp [b.repr_self]
    rw [hb00, hb01, hb10, hb11, hd00, hd01, hd10, hd11, hguv]; field_simp [hΔ]; ring
  have hR_eq : g.scalarCurvature cov x = 2 * (-c / Δ) := by
    rw [g.scalarCurvature_def cov x, hRic_eq, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self, hn]; norm_num; ring
  rw [einsteinTensor_def, hRic_eq, hR_eq]; ext u v; simp

omit [T2Space M] in
private theorem sum_mvfderiv_dualBasis_mul_metric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (L : TangentSpace I x →L[ℝ] ℝ)
    (v : TangentSpace I x) :
    ∑ i, L ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) * g x (b i) v = L v := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hv : ∑ i, g x (b i) v • d i = v := by
    apply (g x).toBilinForm.toDual (g.nondegenerate x) |>.injective; ext w
    have hbw (j : ι) : g x (∑ i, g x (b i) v • d i) (b j) = g x v (b j) := by
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      have hd (i : ι) : g x (d i) (b j) = if j = i then 1 else 0 := by
        simpa [ContinuousLinearMap.toBilinForm_apply] using
          LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b i j
      simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        g.apply_comm x (b j) v]
    let u := ∑ i, g x (b i) v • d i
    change g x u w = g x v w
    conv_lhs => rw [← b.sum_repr w]
    conv_rhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hbw j]
  calc ∑ i, L (d i) * g x (b i) v
      = ∑ i, L (g x (b i) v • d i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    _ = L (∑ i, g x (b i) v • d i) := (map_sum L _ _).symm
    _ = L v := by rw [hv]

omit [cov.ContMDiffCovariantDerivative ∞] in
/-- Covariant derivative of `fun y ↦ f y • (g y).toBilinForm` for a `g`-compatible connection. -/
theorem IsMetricCompatible.derivBilinearTensor_smul_metric (hcov : g.IsMetricCompatible cov)
    {f : M → ℝ} {x : M} (hf : MDiffAt f x) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ (f y • (g y).toBilinForm).toContinuousBilinearMap) x u v w =
      mvfderiv I f x w * g x u v := by
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hσx := hσ.mdifferentiableAt (by simp) (x := x)
  have hτx := hτ.mdifferentiableAt (by simp) (x := x)
  have hdiff : ∀ ⦃α β : Π y : M, TangentSpace I y⦄, MDiffAt (T% α) x → MDiffAt (T% β) x →
      MDiffAt (fun y ↦ ((f y • (g y).toBilinForm).toContinuousBilinearMap) (α y) (β y)) x :=
    fun α β hα hβ ↦ by
      have hfun : (fun y ↦ ((f y • (g y).toBilinForm).toContinuousBilinearMap) (α y) (β y)) =
          f * fun y ↦ g y (α y) (β y) := funext fun y ↦ by simp [Pi.mul_apply]
      rw [hfun]; exact hf.mul (g.mdifferentiableAt_apply (by simp) hα hβ)
  have hfun : (fun y ↦ ((f y • (g y).toBilinForm).toContinuousBilinearMap) (σ y) (τ y)) =
      f * fun y ↦ g y (σ y) (τ y) := funext fun y ↦ by simp [Pi.mul_apply]
  rw [cov.derivBilinearTensor_apply hdiff hσx hτx w, hfun,
    mvfderiv_mul hf (g.mdifferentiableAt_apply (by simp) hσx hτx)]
  simp only [add_apply, smul_apply, smul_eq_mul, hcov.mvfderiv_eq hσx hτx w,
    LinearMap.toContinuousBilinearMap_apply, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply]; ring

omit [cov.ContMDiffCovariantDerivative ∞] in
/-- Divergence of `f • g` equals `df` for any `g`-compatible connection. -/
theorem IsMetricCompatible.divBilin_smul_metric (hcov : g.IsMetricCompatible cov)
    {f : M → ℝ} {x : M} (hf : MDiffAt f x) (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ (f y • (g y).toBilinForm).toContinuousBilinearMap) x v =
      mvfderiv I f x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.divBilin_eq_sum_dualBasis cov _ x b v]
  simp_rw [IsMetricCompatible.derivBilinearTensor_smul_metric hcov hf]
  exact sum_mvfderiv_dualBasis_mul_metric g x b (mvfderiv I f x) v

omit [cov.ContMDiffCovariantDerivative ∞] in
/-- Divergence of a constant scalar multiple `c • g` vanishes identically. -/
theorem IsMetricCompatible.divBilin_const_smul_metric (hcov : g.IsMetricCompatible cov)
    (c : ℝ) (x : M) (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ (c • (g y).toBilinForm).toContinuousBilinearMap) x v = 0 := by
  rw [IsMetricCompatible.divBilin_smul_metric hcov (f := fun _ ↦ c) mdifferentiableAt_const v,
    mvfderiv_const]; rfl

/-- Covariant derivative of `einsteinTensor` for a `g`-compatible connection:
`(∇_w G)(u, v) = (∇_w Ric)(u, v) - (w(R) / 2) * g(u, v)`. -/
theorem IsMetricCompatible.derivBilinearTensor_einsteinTensor (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap) x u v w =
      cov.derivRicciTensor x u v w - (mvfderiv I (g.scalarCurvature cov) x w / 2) * g x u v := by
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hσx := hσ.mdifferentiableAt (by simp) (x := x)
  have hτx := hτ.mdifferentiableAt (by simp) (x := x)
  have hS := (g.contMDiff_scalarCurvature cov).mdifferentiableAt (by simp) (x := x)
  have hfun : (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap (σ y) (τ y)) =
      (fun y ↦ cov.ricciTensor y (σ y) (τ y)) -
        (g.scalarCurvature cov * fun _ ↦ (2 : ℝ)⁻¹) * fun y ↦ g y (σ y) (τ y) :=
    funext fun y ↦ by simp [einsteinTensor_apply, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply]
  rw [cov.derivBilinearTensor_apply (mdifferentiableAt_einsteinTensor_apply g cov) hσx hτx w,
    cov.derivRicciTensor_apply hσx hτx w, hfun,
    mvfderiv_sub (cov.mdifferentiableAt_ricciTensor_apply hσx hτx)
      ((hS.mul mdifferentiableAt_const).mul (g.mdifferentiableAt_apply (by simp) hσx hτx)),
    mvfderiv_mul (hS.mul mdifferentiableAt_const) (g.mdifferentiableAt_apply (by simp) hσx hτx),
    mvfderiv_mul hS mdifferentiableAt_const]
  simp only [mvfderiv_const, add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero,
    hcov.mvfderiv_eq hσx hτx w, LinearMap.toContinuousBilinearMap_apply, einsteinTensor_apply,
    div_eq_mul_inv, Pi.mul_apply]; ring

/-- **Contracted Bianchi identity (`div_g G = 0`)**: for any smooth torsion-free `g`-compatible
connection, the Einstein tensor is divergence-free. -/
theorem IsMetricCompatible.divBilin_einsteinTensor_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap) x v = 0 := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hdiv : g.divBilin cov (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap) x v =
      g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v -
        mvfderiv I (g.scalarCurvature cov) x v / 2 := by
    rw [g.divBilin_eq_sum_dualBasis cov _ x b v, g.divBilin_eq_sum_dualBasis cov _ x b v]
    simp_rw [IsMetricCompatible.derivBilinearTensor_einsteinTensor hcov,
      ← cov.derivRicciTensor_def x]
    rw [Finset.sum_sub_distrib]
    have hlin := sum_mvfderiv_dualBasis_mul_metric g x b (mvfderiv I (g.scalarCurvature cov) x) v
    have htr : ∑ i, mvfderiv I (g.scalarCurvature cov) x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) / 2 * g x (b i) v =
        mvfderiv I (g.scalarCurvature cov) x v / 2 := by
      rw [← hlin, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [htr]
  linarith [hcov.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature ht x v]

/-- Covariant derivative of `G + Λ g` equals covariant derivative of `G` for constant `Λ`. -/
theorem IsMetricCompatible.derivBilinearTensor_einsteinTensor_add_smul
    (hcov : g.IsMetricCompatible cov) (Λ : ℝ) (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor
        (fun y ↦ (einsteinTensor g cov y + Λ • (g y).toBilinForm).toContinuousBilinearMap)
        x u v w =
      cov.derivBilinearTensor
        (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap) x u v w := by
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hσx := hσ.mdifferentiableAt (by simp) (x := x)
  have hτx := hτ.mdifferentiableAt (by simp) (x := x)
  have hdiffG := mdifferentiableAt_einsteinTensor_apply g cov (x := x)
  have hdiff : ∀ ⦃α β : Π y : M, TangentSpace I y⦄, MDiffAt (T% α) x → MDiffAt (T% β) x →
      MDiffAt (fun y ↦ (einsteinTensor g cov y +
        Λ • (g y).toBilinForm).toContinuousBilinearMap (α y) (β y)) x := fun α β hα hβ ↦ by
    have hfun : (fun y ↦ (einsteinTensor g cov y +
          Λ • (g y).toBilinForm).toContinuousBilinearMap (α y) (β y)) =
        (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap (α y) (β y)) +
          (fun _ ↦ Λ) * fun y ↦ g y (α y) (β y) :=
      funext fun y ↦ by simp [Pi.add_apply, Pi.mul_apply]
    rw [hfun]
    exact (hdiffG hα hβ).add
      (mdifferentiableAt_const.mul (g.mdifferentiableAt_apply (by simp) hα hβ))
  have hfun : (fun y ↦ (einsteinTensor g cov y +
        Λ • (g y).toBilinForm).toContinuousBilinearMap (σ y) (τ y)) =
      (fun y ↦ (einsteinTensor g cov y).toContinuousBilinearMap (σ y) (τ y)) +
        (fun _ ↦ Λ) * fun y ↦ g y (σ y) (τ y) :=
    funext fun y ↦ by simp [Pi.add_apply, Pi.mul_apply]
  rw [cov.derivBilinearTensor_apply hdiff hσx hτx w,
    cov.derivBilinearTensor_apply hdiffG hσx hτx w, hfun,
    mvfderiv_add (hdiffG hσx hτx)
      (mdifferentiableAt_const.mul (g.mdifferentiableAt_apply (by simp) hσx hτx)),
    mvfderiv_mul mdifferentiableAt_const (g.mdifferentiableAt_apply (by simp) hσx hτx)]
  simp only [mvfderiv_const, add_apply, smul_apply, zero_apply, smul_eq_mul,
    hcov.mvfderiv_eq hσx hτx w, LinearMap.toContinuousBilinearMap_apply, LinearMap.add_apply,
    LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply]; ring

end MetricCompat

/-- **Contracted Bianchi identity for the Levi-Civita connection**: `div_g G = 0`. -/
theorem divBilin_einsteinTensor_eq_zero (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection
        (fun y ↦ (einsteinTensor g g.leviCivitaConnection y).toContinuousBilinearMap) x v = 0 :=
  IsMetricCompatible.divBilin_einsteinTensor_eq_zero
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    g.isLeviCivitaConnection_leviCivitaConnection.torsion x v

end EinsteinTensor

end PaperLib.PseudoRiemannian

/-! ### 2. Einstein Field Equations (Vacuum, Matter, Trace-Reversed Form) -/

namespace PaperLib.LorentzianSpacetime

open TauCeti.Manifold PaperLib.PseudoRiemannian

section FieldEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Vacuum Einstein field equations with cosmological constant `Λ`: `G + Λ g = 0`. -/
def IsVacuumEinstein (Λ : ℝ) : Prop :=
  ∀ x : M, einsteinTensor g g.leviCivitaConnection x + Λ • (g x).toBilinForm = 0

theorem isVacuumEinstein_def (Λ : ℝ) :
    IsVacuumEinstein g Λ ↔
      ∀ x : M, einsteinTensor g g.leviCivitaConnection x + Λ • (g x).toBilinForm = 0 := Iff.rfl

@[grind =] theorem isVacuumEinstein_iff (Λ : ℝ) :
    IsVacuumEinstein g Λ ↔
      ∀ x : M, einsteinTensor g g.leviCivitaConnection x + Λ • (g x).toBilinForm = 0 := Iff.rfl

/-- Einstein field equations with cosmological constant `Λ` and stress-energy tensor `T`
(geometric units): `G + Λ g = T`. -/
def SatisfiesEinsteinEquations (Λ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, einsteinTensor g g.leviCivitaConnection x + Λ • (g x).toBilinForm = T x

theorem satisfiesEinsteinEquations_def (Λ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    SatisfiesEinsteinEquations g Λ T ↔
      ∀ x : M, einsteinTensor g g.leviCivitaConnection x + Λ • (g x).toBilinForm = T x := Iff.rfl

@[grind =] theorem satisfiesEinsteinEquations_iff (Λ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    SatisfiesEinsteinEquations g Λ T ↔
      ∀ x : M, einsteinTensor g g.leviCivitaConnection x + Λ • (g x).toBilinForm = T x := Iff.rfl

/-- Vacuum Einstein equations are the `T = 0` specialization of the matter Einstein equations. -/
theorem isVacuumEinstein_iff_satisfiesEinsteinEquations_zero (Λ : ℝ) :
    IsVacuumEinstein g Λ ↔ SatisfiesEinsteinEquations g Λ 0 := Iff.rfl

/-- **Trace-reversed Einstein field equations**: away from dimension `2` (`dim M ≠ 2`),
`G + Λ g = T` iff `Ric = T - (tr_g(T) / (n - 2)) g + (2 Λ / (n - 2)) g`. -/
theorem satisfiesEinsteinEquations_iff_traceReversed (Λ : ℝ)
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (hn : Module.finrank ℝ E ≠ 2) :
    SatisfiesEinsteinEquations g Λ T ↔
      ∀ x : M, g.leviCivitaConnection.ricciTensor x =
        T x - ((g x).toBilinForm.metricTrace (g.nondegenerate x) (T x) /
          ((Module.finrank ℝ E : ℝ) - 2)) • (g x).toBilinForm +
          (2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) • (g x).toBilinForm := by
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  constructor
  · intro h x
    have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) (h x)
    rw [LinearMap.BilinForm.metricTrace_add, metricTrace_einsteinTensor,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
      TauCeti.finrank_tangentSpace] at htr
    have hR : g.scalarCurvature g.leviCivitaConnection x / 2 =
        ((Module.finrank ℝ E : ℝ) * Λ -
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x)) /
          ((Module.finrank ℝ E : ℝ) - 2) := by field_simp [hn2]; linarith
    ext u v
    have hpt := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B u v) (h x)
    simp only [einsteinTensor_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul] at hpt ⊢
    rw [hR] at hpt; field_simp [hn2] at hpt ⊢; linarith
  · intro h x
    have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) (h x)
    rw [← g.scalarCurvature_def g.leviCivitaConnection x, LinearMap.BilinForm.metricTrace_add,
      LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
      TauCeti.finrank_tangentSpace] at htr
    ext u v
    have hpt := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B u v) (h x)
    simp only [einsteinTensor_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul] at hpt ⊢
    rw [htr, hpt]; field_simp [hn2]; ring

/-- **Vacuum Einstein equivalence with `IsEinsteinWith`**: for `dim M ≠ 2`,
`IsVacuumEinstein g Λ ↔ g.IsEinsteinWith g.leviCivitaConnection (2 Λ / (n - 2))`. -/
theorem isVacuumEinstein_iff_isEinsteinWith (Λ : ℝ) (hn : Module.finrank ℝ E ≠ 2) :
    IsVacuumEinstein g Λ ↔
      g.IsEinsteinWith g.leviCivitaConnection (2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) := by
  rw [isVacuumEinstein_iff_satisfiesEinsteinEquations_zero,
    satisfiesEinsteinEquations_iff_traceReversed g Λ 0 hn,
    ContMDiffNondegenerateMetric.isEinsteinWith_iff]
  refine forall_congr' fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> ext u v <;>
    simpa [LinearMap.BilinForm.metricTrace_zero] using congr($hx u v)

/-- **Ricci-flatness equivalence**: away from dimension `2`, `G = 0` iff `Ric = 0`. -/
theorem isVacuumEinstein_zero_iff_ricciFlat (hn : Module.finrank ℝ E ≠ 2) :
    IsVacuumEinstein g 0 ↔ ∀ x : M, g.leviCivitaConnection.ricciTensor x = 0 := by
  rw [isVacuumEinstein_iff_isEinsteinWith g 0 hn]
  simp [ContMDiffNondegenerateMetric.isEinsteinWith_iff]

/-- **Local conservation of energy-momentum (`div_g T = 0`)**: every solution of `G + Λ g = T`
automatically has divergence-free stress-energy tensor `T` by the contracted Bianchi identity. -/
theorem divBilin_eq_zero_of_satisfiesEinsteinEquations {Λ : ℝ}
    {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hE : SatisfiesEinsteinEquations g Λ T) (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (fun y ↦ (T y).toContinuousBilinearMap) x v = 0 := by
  have hfun : (fun y ↦ (T y).toContinuousBilinearMap) =
      fun y ↦ (einsteinTensor g g.leviCivitaConnection y +
        Λ • (g y).toBilinForm).toContinuousBilinearMap := funext fun y ↦ by rw [hE y]
  rw [hfun]
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.divBilin_eq_sum_dualBasis g.leviCivitaConnection _ x b v]
  simp_rw [IsMetricCompatible.derivBilinearTensor_einsteinTensor_add_smul
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible Λ]
  rw [← g.divBilin_eq_sum_dualBasis g.leviCivitaConnection _ x b v]
  exact divBilin_einsteinTensor_eq_zero g x v

end FieldEquations

/-! ### 3. Lorentzian Energy and Convergence Conditions -/

section EnergyConditions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section BasicEnergy
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Pointwise **Null Energy Condition (NEC)**: `T(k, k) ≥ 0` for all lightlike `k`. -/
def NullEnergyConditionAt (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ k : TangentSpace I x, IsLightlikeVector g x k → 0 ≤ T k k

/-- Global **Null Energy Condition (NEC)** on `M`. -/
def NullEnergyCondition (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, NullEnergyConditionAt g x (T x)

/-- Pointwise **Weak Energy Condition (WEC)**: `T(u, u) ≥ 0` for all timelike `u`. -/
def WeakEnergyConditionAt (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ u : TangentSpace I x, IsTimelikeVector g x u → 0 ≤ T u u

/-- Global **Weak Energy Condition (WEC)** on `M`. -/
def WeakEnergyCondition (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, WeakEnergyConditionAt g x (T x)

@[grind =] theorem nullEnergyConditionAt_iff (x : M)
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    NullEnergyConditionAt g x T ↔ ∀ k, IsLightlikeVector g x k → 0 ≤ T k k := Iff.rfl

@[grind =] theorem nullEnergyCondition_iff
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    NullEnergyCondition g T ↔ ∀ x, NullEnergyConditionAt g x (T x) := Iff.rfl

@[grind =] theorem weakEnergyConditionAt_iff (x : M)
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    WeakEnergyConditionAt g x T ↔ ∀ u, IsTimelikeVector g x u → 0 ≤ T u u := Iff.rfl

@[grind =] theorem weakEnergyCondition_iff
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    WeakEnergyCondition g T ↔ ∀ x, WeakEnergyConditionAt g x (T x) := Iff.rfl

end BasicEnergy

section FiniteDimEnergy
variable [FiniteDimensional ℝ E] (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **energy-momentum flux vector** `J(u) = -T♯(u)` in `(-, +, ..., +)` signature, uniquely
characterized by `g(J(u), v) = -T(u, v)`. -/
def energyMomentumFlux (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u : TangentSpace I x) : TangentSpace I x :=
  -((g x).toBilinForm.metricOp (g.nondegenerate x) T u)

theorem energyMomentumFlux_def (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u : TangentSpace I x) :
    energyMomentumFlux g x T u = -((g x).toBilinForm.metricOp (g.nondegenerate x) T u) := by rfl

@[simp, grind =] theorem apply_energyMomentumFlux (x : M)
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    g x (energyMomentumFlux g x T u) v = -T u v := by
  rw [energyMomentumFlux_def, map_neg, neg_apply]
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    congrArg Neg.neg (LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm
      (g.nondegenerate x) T u v)

@[simp, grind =] theorem energyMomentumFlux_smul_metric (x : M) (c : ℝ) (u : TangentSpace I x) :
    energyMomentumFlux g x (c • (g x).toBilinForm) u = (-c) • u := by
  rw [energyMomentumFlux_def, LinearMap.BilinForm.metricOp_smul, LinearMap.BilinForm.metricOp_self]
  simp [neg_smul]

/-- Pointwise **Dominant Energy Condition (DEC)**: for every future-pointing causal `u`,
the energy-momentum flux `J(u) = -T♯(u)` is zero or future-pointing causal. -/
def DominantEnergyConditionAt {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ u : TangentSpace I x, IsFutureCausalVector τ x u →
    energyMomentumFlux g x T u = 0 ∨ IsFutureCausalVector τ x (energyMomentumFlux g x T u)

/-- Global **Dominant Energy Condition (DEC)** on `M`. -/
def DominantEnergyCondition {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, DominantEnergyConditionAt τ x (T x)

/-- Pointwise **Strong Energy Condition (SEC)**: for every timelike `u`,
`T(u, u) - (tr_g(T) / (n - 2)) g(u, u) ≥ 0`. -/
def StrongEnergyConditionAt (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ u : TangentSpace I x, IsTimelikeVector g x u →
    0 ≤ T u u - ((g x).toBilinForm.metricTrace (g.nondegenerate x) T /
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)) * g x u u

/-- Global **Strong Energy Condition (SEC)** on `M`. -/
def StrongEnergyCondition (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, StrongEnergyConditionAt g x (T x)

@[grind =] theorem dominantEnergyConditionAt_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    DominantEnergyConditionAt τ x T ↔ ∀ u, IsFutureCausalVector τ x u →
      energyMomentumFlux g x T u = 0 ∨ IsFutureCausalVector τ x (energyMomentumFlux g x T u) :=
  Iff.rfl

@[grind =] theorem dominantEnergyCondition_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TimeOrientation g) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    DominantEnergyCondition τ T ↔ ∀ x, DominantEnergyConditionAt τ x (T x) := Iff.rfl

@[grind =] theorem strongEnergyConditionAt_iff (x : M)
    (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    StrongEnergyConditionAt g x T ↔ ∀ u, IsTimelikeVector g x u →
      0 ≤ T u u - ((g x).toBilinForm.metricTrace (g.nondegenerate x) T /
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)) * g x u u := Iff.rfl

@[grind =] theorem strongEnergyCondition_iff
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    StrongEnergyCondition g T ↔ ∀ x, StrongEnergyConditionAt g x (T x) := Iff.rfl

section Convergence
variable [T2Space M] (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Pointwise **Null Convergence Condition (NCC)**: `Ric(k, k) ≥ 0` for all lightlike `k`. -/
def NullConvergenceConditionAt (x : M) : Prop :=
  ∀ k : TangentSpace I x, IsLightlikeVector g x k → 0 ≤ cov.ricciTensor x k k

/-- Global **Null Convergence Condition (NCC)** on `M`. -/
def NullConvergenceCondition : Prop := ∀ x : M, NullConvergenceConditionAt g cov x

/-- Pointwise **Timelike Convergence Condition (TCC)**: `Ric(u, u) ≥ 0` for all timelike `u`. -/
def TimelikeConvergenceConditionAt (x : M) : Prop :=
  ∀ u : TangentSpace I x, IsTimelikeVector g x u → 0 ≤ cov.ricciTensor x u u

/-- Global **Timelike Convergence Condition (TCC)** on `M`. -/
def TimelikeConvergenceCondition : Prop := ∀ x : M, TimelikeConvergenceConditionAt g cov x

@[grind =] theorem nullConvergenceConditionAt_iff (x : M) :
    NullConvergenceConditionAt g cov x ↔
      ∀ k, IsLightlikeVector g x k → 0 ≤ cov.ricciTensor x k k := Iff.rfl

@[grind =] theorem nullConvergenceCondition_iff :
    NullConvergenceCondition g cov ↔ ∀ x, NullConvergenceConditionAt g cov x := Iff.rfl

@[grind =] theorem timelikeConvergenceConditionAt_iff (x : M) :
    TimelikeConvergenceConditionAt g cov x ↔
      ∀ u, IsTimelikeVector g x u → 0 ≤ cov.ricciTensor x u u := Iff.rfl

@[grind =] theorem timelikeConvergenceCondition_iff :
    TimelikeConvergenceCondition g cov ↔ ∀ x, TimelikeConvergenceConditionAt g cov x := Iff.rfl

end Convergence
end FiniteDimEnergy

private theorem nonneg_of_forall_pos_quad {a b c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ a + b * ε + c * ε ^ 2) : 0 ≤ a := by
  by_contra ha; push Not at ha
  set K : ℝ := |b| + |c| + 1; have hK : 0 < K := by positivity
  set ε : ℝ := min 1 ((-a) / (2 * K))
  have hε : 0 < ε := lt_min one_pos (div_pos (neg_pos.mpr ha) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ (-a) / (2 * K) := min_le_right _ _
  have hbound : |b * ε + c * ε ^ 2| ≤ (|b| + |c|) * ε := by
    calc |b * ε + c * ε ^ 2| ≤ |b * ε| + |c * ε ^ 2| := abs_add_le _ _
      _ = |b| * ε + |c| * (ε * ε) := by rw [abs_mul, abs_mul, sq, abs_mul, abs_of_pos hε]
      _ ≤ |b| * ε + |c| * (1 * ε) := by gcongr
      _ = (|b| + |c|) * ε := by ring
  have hlt : (|b| + |c|) * ε < -a := by
    calc (|b| + |c|) * ε < K * ε := by nlinarith
      _ ≤ K * ((-a) / (2 * K)) := by gcongr
      _ = (-a) / 2 := by field_simp [hK.ne']
      _ < -a := by linarith
  linarith [h ε hε, le_abs_self (b * ε + c * ε ^ 2)]

/-- Pointwise **WEC ⇒ NEC** given any timelike vector `t` at `x`. -/
theorem WeakEnergyConditionAt.nullEnergyConditionAt
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    {T : LinearMap.BilinForm ℝ (TangentSpace I x)} (hWEC : WeakEnergyConditionAt g x T)
    {t : TangentSpace I x} (ht : IsTimelikeVector g x t) : NullEnergyConditionAt g x T := by
  intro k hk
  have htt : g x t t < 0 := (isTimelikeVector_iff g x t).mp ht
  have hkk : g x k k = 0 := ((isLightlikeVector_iff g x k).mp hk).1
  let w : TangentSpace I x := if g x k t ≤ 0 then t else -t
  have hww : g x w w < 0 := by
    dsimp only [w]; split_ifs
    · exact htt
    · simpa only [map_neg, neg_apply, neg_neg] using htt
  have hkw : g x k w ≤ 0 := by
    dsimp only [w]; split_ifs with h
    · exact h
    · push Not at h; simp only [map_neg]; linarith
  refine nonneg_of_forall_pos_quad (b := T k w + T w k) (c := T w w) fun ε hε ↦ ?_
  have htime : IsTimelikeVector g x (k + ε • w) := by
    rw [isTimelikeVector_iff]
    have hexp : g x (k + ε • w) (k + ε • w) =
        g x k k + 2 * ε * g x k w + ε ^ 2 * g x w w := by
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, g.apply_comm x w k]; ring
    rw [hexp, hkk]; nlinarith [sq_pos_of_pos hε]
  have hT := hWEC (k + ε • w) htime
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hT
  linarith

/-- Global **WEC ⇒ NEC** on any time-oriented spacetime. -/
theorem WeakEnergyCondition.nullEnergyCondition
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} (hWEC : WeakEnergyCondition g T) :
    NullEnergyCondition g T := fun x ↦ (hWEC x).nullEnergyConditionAt (τ.isTimelikeVector x)

/-- Pointwise **DEC** implies `T(u, w) ≥ 0` for all future-pointing causal vectors `u, w`. -/
theorem DominantEnergyConditionAt.apply_nonneg_of_isFutureCausalVector [FiniteDimensional ℝ E]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {x : M} {T : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hDEC : DominantEnergyConditionAt τ x T) {u w : TangentSpace I x}
    (hu : IsFutureCausalVector τ x u) (hw : IsFutureCausalVector τ x w) : 0 ≤ T u w := by
  have hpair := apply_energyMomentumFlux g x T u w
  rcases hDEC u hu with h0 | hfc
  · rw [h0, map_zero, zero_apply] at hpair; linarith
  · linarith [hg.apply_nonpos_of_isFutureCausalVector hfc hw]

/-- Pointwise **DEC ⇒ WEC** on any Lorentzian manifold. -/
theorem DominantEnergyConditionAt.weakEnergyConditionAt [FiniteDimensional ℝ E]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {x : M} {T : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hDEC : DominantEnergyConditionAt τ x T) : WeakEnergyConditionAt g x T := by
  intro u hu
  rcases hg.isFutureCausalVector_or_neg (τ := τ) hu.isCausalVector with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · exact hDEC.apply_nonneg_of_isFutureCausalVector hg hpos hpos
  · simpa only [map_neg, LinearMap.neg_apply, neg_neg] using
      hDEC.apply_nonneg_of_isFutureCausalVector hg hneg hneg

/-- Global **DEC ⇒ WEC** on any time-oriented Lorentzian manifold. -/
theorem DominantEnergyCondition.weakEnergyCondition [FiniteDimensional ℝ E]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hDEC : DominantEnergyCondition τ T) : WeakEnergyCondition g T :=
  fun x ↦ (hDEC x).weakEnergyConditionAt hg

/-- Global **DEC ⇒ NEC** on any time-oriented Lorentzian manifold. -/
theorem DominantEnergyCondition.nullEnergyCondition [FiniteDimensional ℝ E]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hDEC : DominantEnergyCondition τ T) : NullEnergyCondition g T :=
  (hDEC.weakEnergyCondition hg).nullEnergyCondition τ

/-- Pointwise **TCC ⇒ NCC** given any timelike vector `t` at `x`. -/
theorem TimelikeConvergenceConditionAt.nullConvergenceConditionAt [FiniteDimensional ℝ E]
    [T2Space M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {x : M}
    (hTCC : TimelikeConvergenceConditionAt g cov x)
    {t : TangentSpace I x} (ht : IsTimelikeVector g x t) : NullConvergenceConditionAt g cov x :=
  WeakEnergyConditionAt.nullEnergyConditionAt (T := cov.ricciTensor x) hTCC ht

/-- **NEC + Einstein equations (for ANY `Λ`) ⇒ NCC**: because `g(k, k) = 0` for lightlike `k`,
the cosmological constant term drops out identically. -/
theorem nullConvergenceCondition_of_nullEnergyCondition [FiniteDimensional ℝ E] [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {Λ : ℝ}
    {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hE : SatisfiesEinsteinEquations g Λ T) (hNEC : NullEnergyCondition g T) :
    NullConvergenceCondition g g.leviCivitaConnection := by
  intro x k hk
  have hkk : g x k k = 0 := ((isLightlikeVector_iff g x k).mp hk).1
  have hpt := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B k k) (hE x)
  simp only [einsteinTensor_apply, LinearMap.add_apply,
    LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, hkk, mul_zero,
    sub_zero, add_zero] at hpt
  rw [hpt]; exact hNEC x k hk

/-- **SEC ↔ TCC under Einstein equations (`Λ = 0`, `dim M ≠ 2`)**: in particular, the Strong
Energy Condition with `Λ = 0` implies the Timelike Convergence Condition. -/
theorem timelikeConvergenceCondition_iff_strongEnergyCondition [FiniteDimensional ℝ E] [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hE : SatisfiesEinsteinEquations g 0 T) (hn : Module.finrank ℝ E ≠ 2) :
    TimelikeConvergenceCondition g g.leviCivitaConnection ↔ StrongEnergyCondition g T := by
  have htr := (satisfiesEinsteinEquations_iff_traceReversed g 0 T hn).mp hE
  constructor
  · intro hTCC x u hu
    have hpt := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B u u) (htr x)
    simp only [mul_zero, zero_div, zero_smul, add_zero, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] at hpt
    rw [TauCeti.finrank_tangentSpace, ← hpt]; exact hTCC x u hu
  · intro hSEC x u hu
    have hpt := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B u u) (htr x)
    simp only [mul_zero, zero_div, zero_smul, add_zero, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] at hpt
    rw [hpt]; simpa only [TauCeti.finrank_tangentSpace] using hSEC x u hu

/-- The cosmological constant stress-energy tensor `T = -Λ g` satisfies NEC for all `Λ : ℝ`. -/
theorem nullEnergyCondition_cosmological (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Λ : ℝ) : NullEnergyCondition g (fun x ↦ (-Λ) • (g x).toBilinForm) := fun x k hk ↦ by
  have hkk : g x k k = 0 := ((isLightlikeVector_iff g x k).mp hk).1
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, hkk,
    mul_zero, le_refl]

/-- On a nonempty time-oriented manifold, `T = -Λ g` satisfies WEC iff `0 ≤ Λ`. -/
theorem weakEnergyCondition_cosmological_iff [Nonempty M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g) (Λ : ℝ) :
    WeakEnergyCondition g (fun x ↦ (-Λ) • (g x).toBilinForm) ↔ 0 ≤ Λ := by
  constructor
  · intro hWEC; obtain ⟨x⟩ := ‹Nonempty M›
    have h := hWEC x (τ x) (τ.isTimelikeVector x)
    simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] at h
    nlinarith [τ.timelike x]
  · intro hΛ x u hu
    simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    nlinarith [(isTimelikeVector_iff g x u).mp hu]

/-- On a nonempty time-oriented Lorentzian manifold, `T = -Λ g` satisfies DEC iff `0 ≤ Λ`. -/
theorem dominantEnergyCondition_cosmological_iff [FiniteDimensional ℝ E] [Nonempty M] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (Λ : ℝ) :
    DominantEnergyCondition τ (fun x ↦ (-Λ) • (g x).toBilinForm) ↔ 0 ≤ Λ := by
  refine ⟨fun hDEC ↦ (weakEnergyCondition_cosmological_iff τ Λ).mp (hDEC.weakEnergyCondition hg),
    fun hΛ x u hu ↦ ?_⟩
  rw [energyMomentumFlux_smul_metric, neg_neg]
  rcases hΛ.eq_or_lt with rfl | hpos
  · left; simp
  · right; exact hu.smul hpos

/-- On a nonempty time-oriented manifold of dimension `≥ 3`, `T = -Λ g` satisfies SEC iff
`Λ ≤ 0` (so positive cosmological constant violates SEC). -/
theorem strongEnergyCondition_cosmological_iff [FiniteDimensional ℝ E] [Nonempty M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (τ : TimeOrientation g)
    (hdim : 3 ≤ Module.finrank ℝ E) (Λ : ℝ) :
    StrongEnergyCondition g (fun x ↦ (-Λ) • (g x).toBilinForm) ↔ Λ ≤ 0 := by
  have hpos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have heval (x : M) (u : TangentSpace I x) :
      ((-Λ) • (g x).toBilinForm) u u -
        ((g x).toBilinForm.metricTrace (g.nondegenerate x) ((-Λ) • (g x).toBilinForm) /
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)) * g x u u =
        (2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) * g x u u := by
    rw [LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
      TauCeti.finrank_tangentSpace]
    simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    field_simp [hpos.ne']; ring
  constructor
  · intro hSEC; obtain ⟨x⟩ := ‹Nonempty M›
    have h := hSEC x (τ x) (τ.isTimelikeVector x); rw [heval] at h
    have hq : 2 * Λ / ((Module.finrank ℝ E : ℝ) - 2) ≤ 0 := by nlinarith [τ.timelike x]
    have h2 : 2 * Λ ≤ 0 := (div_nonpos_iff.mp hq).elim (fun h1 ↦ by linarith) (fun h1 ↦ h1.1)
    linarith
  · intro hΛ x u hu
    rw [heval]
    have hq : 2 * Λ / ((Module.finrank ℝ E : ℝ) - 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    nlinarith [(isTimelikeVector_iff g x u).mp hu]

end EnergyConditions

/-! ### 4. Killing Horizons, Surface Gravity, and Zeroth Law along Generators -/

section KillingHorizons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section KillingDefs
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (ξ : Π x : M, TangentSpace I x)

/-- A Killing field `ξ` forms a **Killing horizon at `x`** with **surface gravity `κ`** if `ξ` is
a Killing field of `(g, cov)`, is lightlike at `x`, and satisfies `∇_ξ ξ = κ ξ` at `x`. -/
def IsKillingHorizonAt (x : M) (κ : ℝ) : Prop :=
  g.IsKillingField cov ξ ∧ IsLightlikeVector g x (ξ x) ∧ cov ξ x (ξ x) = κ • ξ x

/-- A subset `S ⊆ M` is a **Killing horizon** for `ξ` with surface gravity `κ : M → ℝ` if
`IsKillingHorizonAt g cov ξ x (κ x)` holds at every `x ∈ S`. -/
def IsKillingHorizon (S : Set M) (κ : M → ℝ) : Prop :=
  ∀ x ∈ S, IsKillingHorizonAt g cov ξ x (κ x)

theorem isKillingHorizonAt_def (x : M) (κ : ℝ) :
    IsKillingHorizonAt g cov ξ x κ ↔
      g.IsKillingField cov ξ ∧ IsLightlikeVector g x (ξ x) ∧ cov ξ x (ξ x) = κ • ξ x := Iff.rfl

@[grind =] theorem isKillingHorizonAt_iff (x : M) (κ : ℝ) :
    IsKillingHorizonAt g cov ξ x κ ↔
      g.IsKillingField cov ξ ∧ IsLightlikeVector g x (ξ x) ∧ cov ξ x (ξ x) = κ • ξ x := Iff.rfl

theorem isKillingHorizon_def (S : Set M) (κ : M → ℝ) :
    IsKillingHorizon g cov ξ S κ ↔ ∀ x ∈ S, IsKillingHorizonAt g cov ξ x (κ x) := Iff.rfl

@[grind =] theorem isKillingHorizon_iff (S : Set M) (κ : M → ℝ) :
    IsKillingHorizon g cov ξ S κ ↔ ∀ x ∈ S, IsKillingHorizonAt g cov ξ x (κ x) := Iff.rfl

end KillingDefs

section KillingProps
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {ξ : Π x : M, TangentSpace I x} {x : M} {κ : ℝ}

/-- **Uniqueness of surface gravity**: at any Killing horizon point `x`, `κ` is uniquely
determined by `ξ`. -/
theorem IsKillingHorizonAt.surfaceGravity_unique {κ₁ κ₂ : ℝ}
    (h₁ : IsKillingHorizonAt g cov ξ x κ₁) (h₂ : IsKillingHorizonAt g cov ξ x κ₂) : κ₁ = κ₂ := by
  have heq : (κ₁ - κ₂) • ξ x = 0 := by rw [sub_smul, ← h₁.2.2, ← h₂.2.2, sub_self]
  exact sub_eq_zero.mp
    ((smul_eq_zero.mp heq).resolve_right ((isLightlikeVector_iff g x _).mp h₁.2.1).2)

/-- **Surface gravity rescaling law**: scaling a differentiable Killing generator `ξ` by `c ≠ 0`
scales the surface gravity from `κ` to `c * κ`. -/
theorem IsKillingHorizonAt.const_smul {c : ℝ} (hc : c ≠ 0) (hξ : ∀ y, MDiffAt (T% ξ) y)
    (hKH : IsKillingHorizonAt g cov ξ x κ) :
    IsKillingHorizonAt g cov (fun y ↦ c • ξ y) x (c * κ) := by
  have hcov_smul (y : M) (v : TangentSpace I y) : cov (fun z ↦ c • ξ z) y v = c • cov ξ y v := by
    have hsmul := congrArg (· v) (cov.isCovariantDerivativeOnUniv.smul_const c (hξ y))
    rwa [smul_apply] at hsmul
  refine ⟨?_, ?_, ?_⟩
  · rw [g.isKillingField_iff_apply]; intro y u v
    rw [hcov_smul y u, hcov_smul y v, map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_add, (g.isKillingField_iff_apply cov ξ).mp hKH.1 y u v, mul_zero]
  · exact (isLightlikeVector_smul_iff hc (ξ x)).mpr hKH.2.1
  · rw [hcov_smul x (c • ξ x), map_smul, hKH.2.2, smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- **Vanishing of symmetric deformation (expansion and shear)** on a Killing horizon. -/
theorem IsKillingHorizonAt.deformation_eq_zero (hKH : IsKillingHorizonAt g cov ξ x κ)
    (u v : TangentSpace I x) : g x (cov ξ x u) v + g x u (cov ξ x v) = 0 :=
  (g.isKillingField_iff_apply cov ξ).mp hKH.1 x u v

/-- **Zero directional expansion** along any tangent (or screen) vector `u` on a Killing horizon. -/
theorem IsKillingHorizonAt.apply_cov_self_eq_zero (hKH : IsKillingHorizonAt g cov ξ x κ)
    (u : TangentSpace I x) : g x (cov ξ x u) u = 0 := by
  have h := hKH.deformation_eq_zero u u; rw [g.apply_comm x u (cov ξ x u)] at h; linarith

/-- **Zero total divergence (expansion)** of a Killing horizon generator. -/
theorem IsKillingHorizonAt.divVec_eq_zero [FiniteDimensional ℝ E]
    (hKH : IsKillingHorizonAt g cov ξ x κ) : divVec cov ξ x = 0 := hKH.1.divVec_eq_zero x

/-- **Killing norm-gradient identity**: `d(g(ξ, ξ))(v) = -2 g(∇_ξ ξ, v)`. -/
theorem mvfderiv_apply_self_of_isKillingField (hcov : g.IsMetricCompatible cov)
    (hK : g.IsKillingField cov ξ) (hξ : MDiffAt (T% ξ) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (ξ y) (ξ y)) x v = -2 * g x (cov ξ x (ξ x)) v := by
  rw [hcov.mvfderiv_eq hξ hξ v, g.apply_comm x (ξ x) (cov ξ x v)]
  have hk := (g.isKillingField_iff_apply cov ξ).mp hK x v (ξ x)
  rw [g.apply_comm x v (cov ξ x (ξ x))] at hk; linarith

/-- **Surface gravity gradient formula**: on a Killing horizon, `d(g(ξ, ξ))(v) = -2 κ g(ξ, v)`. -/
theorem IsKillingHorizonAt.mvfderiv_apply_self_eq (hcov : g.IsMetricCompatible cov)
    (hξ : MDiffAt (T% ξ) x) (hKH : IsKillingHorizonAt g cov ξ x κ) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (ξ y) (ξ y)) x v = -2 * κ * g x (ξ x) v := by
  rw [mvfderiv_apply_self_of_isKillingField hcov hKH.1 hξ v, hKH.2.2, map_smul, smul_apply,
    smul_eq_mul]; ring

/-- **Kostant Killing second-derivative identity (self-acceleration commutation)**: for any smooth
Killing field `ξ` of a smooth Levi-Civita connection `cov`, `∇_ξ(∇_ξ ξ) = ∇_{∇_ξ ξ} ξ`. -/
theorem cov_self_cov_self_of_isKillingField [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hξ : CMDiff ∞ (T% ξ)) (hK : g.IsKillingField cov ξ) (x : M) :
    cov (fun y ↦ cov ξ y (ξ y)) x (ξ x) = cov ξ x (cov ξ x (ξ x)) := by
  have hmc := hcov.isMetricCompatible
  have hskew (X Y Z : Π y : M, TangentSpace I y) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
      g x (cov (fun y ↦ cov ξ y (Y y)) x (X x) - cov ξ x (cov Y x (X x))) (Z x) +
        g x (cov (fun y ↦ cov ξ y (Z y)) x (X x) - cov ξ x (cov Z x (X x))) (Y x) = 0 := by
    have h0 : (fun y ↦ g y (cov ξ y (Y y)) (Z y) + g y (Y y) (cov ξ y (Z y))) = fun _ ↦ 0 :=
      funext fun y ↦ (g.isKillingField_iff_apply cov ξ).mp hK y (Y y) (Z y)
    have hY' := (cov.contMDiff_apply hY hξ).mdifferentiable (by simp) x
    have hZ' := (cov.contMDiff_apply hZ hξ).mdifferentiable (by simp) x
    have hYd := hY.mdifferentiable (by simp) x; have hZd := hZ.mdifferentiable (by simp) x
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (X x)) h0
    rw [mvfderiv_const, zero_apply,
      mvfderiv_fun_add (g.mdifferentiableAt_apply (by simp) hY' hZd)
        (g.mdifferentiableAt_apply (by simp) hYd hZ'),
      add_apply, hmc.mvfderiv_eq hY' hZd (X x), hmc.mvfderiv_eq hYd hZ' (X x)] at hd
    have hK1 := (g.isKillingField_iff_apply cov ξ).mp hK x (Y x) (cov Z x (X x))
    have hK2 := (g.isKillingField_iff_apply cov ξ).mp hK x (cov Y x (X x)) (Z x)
    simp only [map_sub, sub_apply]
    rw [g.apply_comm x (Y x) (cov (fun y ↦ cov ξ y (Z y)) x (X x))] at hd
    rw [g.apply_comm x (cov ξ x (cov Z x (X x))) (Y x)]; linarith
  have hcurv (X Y Z : Π y : M, TangentSpace I y) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
      g x (cov (fun y ↦ cov ξ y (Y y)) x (X x) - cov ξ x (cov Y x (X x))) (Z x) -
        g x (cov (fun y ↦ cov ξ y (X y)) x (Y x) - cov ξ x (cov X x (Y x))) (Z x) =
        g x (cov.curvatureTensor x (X x) (Y x) (ξ x)) (Z x) := by
    have htor := (torsion_eq_zero_iff cov).1 hcov.torsion
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
    have hc := cov.curvatureTensor_apply x hX hY hξ
    rw [cov.curvatureOperator_apply, ← htor] at hc
    have hsub : cov (fun y ↦ cov ξ y (Y y)) x (X x) - cov ξ x (cov Y x (X x)) -
        (cov (fun y ↦ cov ξ y (X y)) x (Y x) - cov ξ x (cov X x (Y x))) =
        cov.curvatureTensor x (X x) (Y x) (ξ x) := by rw [hc, map_sub]; abel
    simpa only [map_sub, sub_apply] using congrArg (fun q ↦ g x q (Z x)) hsub
  apply (g x).toBilinForm.toDual (g.nondegenerate x) |>.injective; ext z
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have h1 := hskew ξ ξ Z hξ hZ
  have h2 := hcurv ξ Z ξ hξ hZ
  have h3 := hskew Z ξ ξ hξ hξ
  have h4 := hcov.apply_curvatureTensor_eq_neg x (ξ x) (Z x) (ξ x) (ξ x)
  rw [g.apply_comm x (ξ x)] at h4
  have hgoal : g x (cov (fun y ↦ cov ξ y (ξ y)) x (ξ x) - cov ξ x (cov ξ x (ξ x))) (Z x) = 0 := by
    linarith
  simp only [LinearMap.BilinForm.toDual_def, ContinuousLinearMap.toBilinForm_apply]
  simp only [map_sub, sub_apply] at hgoal; linarith

/-- **Zeroth Law along Killing horizon generators**: along any integral curve `γ` of a smooth
Levi-Civita Killing field `ξ` along which `∇_ξ ξ = κ ξ` and `ξ ≠ 0`, `κ' = 0`. -/
theorem deriv_surfaceGravity_eq_zero_along_generator [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hξ : CMDiff ∞ (T% ξ)) (hK : g.IsKillingField cov ξ) {γ : ℝ → M} {κ : ℝ → ℝ} {s : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ s (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ξ (γ s))))
    (hκ : DifferentiableAt ℝ κ s) (hξ_ne : ξ (γ s) ≠ 0)
    (hhor : ∀ᶠ t in 𝓝 s, cov ξ (γ t) (ξ (γ t)) = κ t • ξ (γ t)) : deriv κ s = 0 := by
  set V : Π y : M, TangentSpace I y := fun y ↦ cov ξ y (ξ y)
  have hV_diff : MDiffAt (T% V) (γ s) := (cov.contMDiff_apply hξ hξ).mdifferentiable (by simp) (γ s)
  have hξ_diff : MDiffAt (T% ξ) (γ s) := hξ.mdifferentiable (by simp) (γ s)
  have h1 : alongCurve cov γ (fun t ↦ V (γ t)) s = cov V (γ s) (ξ (γ s)) :=
    alongCurve_pullback cov γ V hγ hV_diff
  have h2 : alongCurve cov γ (fun t ↦ ξ (γ t)) s = cov ξ (γ s) (ξ (γ s)) :=
    alongCurve_pullback cov γ ξ hγ hξ_diff
  have hsc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun t ↦ ξ (γ t)) (γ s)) s :=
    differentiableAt_sectionCoord γ (fun t ↦ ξ (γ t)) (hξ_diff.comp s hγ.mdifferentiableAt)
      (mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
  have h3 : alongCurve cov γ (fun t ↦ V (γ t)) s =
      deriv κ s • ξ (γ s) + κ s • alongCurve cov γ (fun t ↦ ξ (γ t)) s := by
    rw [cov.alongCurve_congr γ _ hhor, cov.alongCurve_smul γ _ κ hκ hsc]
  have hkostant : cov V (γ s) (ξ (γ s)) = cov ξ (γ s) (V (γ s)) :=
    cov_self_cov_self_of_isKillingField hcov hξ hK (γ s)
  have h4 : deriv κ s • ξ (γ s) = 0 := by
    rw [h1, h2, hkostant] at h3
    dsimp only [V] at h3
    rw [hhor.self_of_nhds, map_smul, hhor.self_of_nhds] at h3
    have hsub : deriv κ s • ξ (γ s) + κ s • (κ s • ξ (γ s)) - κ s • (κ s • ξ (γ s)) = 0 := by
      rw [← h3, sub_self]
    simpa only [add_sub_cancel_right] using hsub
  exact (smul_eq_zero.mp h4).resolve_right hξ_ne

end KillingProps
end KillingHorizons

/-! ### 5. Concrete Spacetime and Black-Hole Bridges -/

section ConcreteSpacetimes

/-- The Einstein tensor of 4-dimensional Minkowski space vanishes identically. -/
theorem einsteinTensor_minkowskiMetric4 (x : EuclideanSpace ℝ (Fin 4)) :
    einsteinTensor minkowskiMetric4 minkowskiMetric4.leviCivitaConnection x = 0 := by
  ext u v
  rw [einsteinTensor_apply, minkowskiMetric4_def,
    ricciTensor_constNondegenerateMetric, scalarCurvature_constNondegenerateMetric]
  simp

/-- **Minkowski vacuum witness**: 4-dimensional Minkowski space satisfies `G = 0`. -/
theorem isVacuumEinstein_minkowskiMetric4 : IsVacuumEinstein minkowskiMetric4 0 := fun x ↦ by
  rw [einsteinTensor_minkowskiMetric4 x]; simp

/-- Exact Einstein tensor of `(m + 1)`-dimensional flat de Sitter spacetime:
`G = -(m (m - 1) / 2) c² g`. -/
theorem einsteinTensor_flatDeSitterMetric (m : ℕ) (c : ℝ)
    (p : ↥(⊤ : TopologicalSpace.Opens ℝ) × EuclideanSpace ℝ (Fin m)) :
    einsteinTensor (flatDeSitterMetric m c) (flatDeSitterMetric m c).leviCivitaConnection p =
      -((m : ℝ) * ((m : ℝ) - 1) / 2 * c ^ 2) • (flatDeSitterMetric m c p).toBilinForm := by
  rw [einsteinTensor_def, ricciTensor_flatDeSitterMetric,
    scalarCurvature_flatDeSitterMetric]
  ext u v; simp only [LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]; ring

/-- **Flat de Sitter vacuum witness**: `(m + 1)`-dimensional flat de Sitter spacetime satisfies the
vacuum Einstein equations with `Λ = m (m - 1) c² / 2`. -/
theorem isVacuumEinstein_flatDeSitterMetric (m : ℕ) (c : ℝ) :
    IsVacuumEinstein (flatDeSitterMetric m c) ((m : ℝ) * ((m : ℝ) - 1) / 2 * c ^ 2) := fun p ↦ by
  ext u v
  simp [einsteinTensor_flatDeSitterMetric m c p]

/-- Four-dimensional (`m = 3`) flat de Sitter spacetime satisfies `G + 3 H² g = 0`. -/
theorem isVacuumEinstein_flatDeSitterMetric_fourD (H : ℝ) :
    IsVacuumEinstein (flatDeSitterMetric 3 H) (3 * H ^ 2) := by
  have h := isVacuumEinstein_flatDeSitterMetric 3 H
  rwa [show ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / 2 * H ^ 2 = 3 * H ^ 2 by norm_num] at h

/-- Schwarzschild lapse function `f(t, r) = 1 - 2 m / r` in Eddington–Finkelstein coordinates. -/
def schwarzschildLapse (m : ℝ) : ℝ → ℝ → ℝ := fun _ r ↦ 1 - 2 * m / r

/-- Radial derivative `∂_r f(t, r) = 2 m / r²` of the Schwarzschild lapse function. -/
def schwarzschildLapseDr (m : ℝ) : ℝ → ℝ → ℝ := fun _ r ↦ 2 * m / r ^ 2

/-- Coordinate time-translation vector field `∂_t = (1, 0, 0, 0)` on `Fin 4 → ℝ`. -/
def efTimeTransVec (_ : Fin 4 → ℝ) : Fin 4 → ℝ := ![1, 0, 0, 0]

theorem schwarzschildLapse_def (m : ℝ) : schwarzschildLapse m = fun _ r ↦ 1 - 2 * m / r := by rfl

@[simp, grind =] theorem schwarzschildLapse_apply (m t r : ℝ) :
    schwarzschildLapse m t r = 1 - 2 * m / r := by rfl

theorem schwarzschildLapseDr_def (m : ℝ) :
    schwarzschildLapseDr m = fun _ r ↦ 2 * m / r ^ 2 := by rfl

@[simp, grind =] theorem schwarzschildLapseDr_apply (m t r : ℝ) :
    schwarzschildLapseDr m t r = 2 * m / r ^ 2 := by rfl

theorem efTimeTransVec_def : efTimeTransVec = fun _ : Fin 4 → ℝ ↦ ![1, 0, 0, 0] := by rfl

@[simp, grind =] theorem efTimeTransVec_apply (x : Fin 4 → ℝ) :
    efTimeTransVec x = ![1, 0, 0, 0] := by rfl

/-- Analytic radial derivative verification for `schwarzschildLapse m` away from `r = 0`. -/
theorem hasDerivAt_schwarzschildLapse (m t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ ↦ schwarzschildLapse m t ρ) (schwarzschildLapseDr m t r) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_const r (2 * m)).div (hasDerivAt_id r) hr)
  convert h using 1
  · funext ρ; simp [schwarzschildLapse_apply]
  · rw [schwarzschildLapseDr_apply]; dsimp only [id_eq]; field_simp [hr]; ring

/-- In Eddington–Finkelstein coordinates, `∂_t` is a Killing field for any static lapse. -/
theorem efLieDerivMetric_efTimeTransVec (κ : ℝ) (f fr : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)
    (α β : Fin 4) :
    Lorentzian.efLieDerivMetric κ f (fun _ _ ↦ 0) fr efTimeTransVec x α β = 0 := by
  have hfd : fderiv ℝ efTimeTransVec x = 0 := fderiv_const_apply ![1, 0, 0, 0]
  have hmd (a b : Fin 4) : Lorentzian.efMetricDeriv (fun _ _ ↦ 0) fr x 0 a b = 0 := by
    let g₀ : ℝ → ℝ → ℝ := fun _ r ↦ fr (x 0) (x 1) * r
    have hft : HasDerivAt (fun t ↦ g₀ t (x 1)) ((fun _ _ ↦ 0) (x 0) (x 1)) (x 0) :=
      hasDerivAt_const (x 0) _
    have hfr : HasDerivAt (fun r ↦ g₀ (x 0) r) (fr (x 0) (x 1)) (x 1) := by
      simpa [g₀] using (hasDerivAt_id (x 1)).const_mul (fr (x 0) (x 1))
    have hd1 := Lorentzian.hasDerivAt_efMetric_coord 1 (ft := fun _ _ ↦ 0) (fr := fr) hft hfr 0 a b
    have hconst : (fun s : ℝ ↦ Lorentzian.efMetric 1 g₀ (Function.update x 0 (x 0 + s)) a b) =
        fun _ ↦ Lorentzian.efMetric 1 g₀ x a b := funext fun s ↦ by
      rw [Lorentzian.efMetric_def, Lorentzian.efMetric_def]; simp [g₀]
    rw [hconst] at hd1
    exact hd1.unique (hasDerivAt_const (0 : ℝ) _)
  change (∑ ρ : Fin 4, efTimeTransVec x ρ * Lorentzian.efMetricDeriv (fun _ _ ↦ 0) fr x ρ α β) +
    (∑ ρ : Fin 4, Lorentzian.efMetric κ f x α ρ * fderiv ℝ efTimeTransVec x (Pi.single β 1) ρ) +
    (∑ ρ : Fin 4, Lorentzian.efMetric κ f x β ρ * fderiv ℝ efTimeTransVec x (Pi.single α 1) ρ) = 0
  simp only [hfd, zero_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    Fin.sum_univ_four, efTimeTransVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_mul, hmd]

/-- At the Schwarzschild event horizon `r = 2 m` (`m ≠ 0`), the Killing field `∂_t` is null. -/
theorem efQuadraticForm_efTimeTransVec_schwarzschild_horizon (κ : ℝ) {m : ℝ} (hm : m ≠ 0)
    (t θ φ : ℝ) :
    Lorentzian.efQuadraticForm κ (schwarzschildLapse m)
        (Lorentzian.mkEfPt t (2 * m) θ φ) (efTimeTransVec (Lorentzian.mkEfPt t (2 * m) θ φ)) =
      0 := by
  rw [Lorentzian.efQuadraticForm_eq]
  simp only [Lorentzian.mkEfPt_zero, Lorentzian.mkEfPt_one, Lorentzian.mkEfPt_two,
    efTimeTransVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    schwarzschildLapse_apply]
  field_simp [hm]; ring

/-- **Schwarzschild Killing horizon surface gravity (`κ = 1 / (4 M)`)**: in ingoing
Eddington–Finkelstein coordinates (`κ_ef = 1`), the covariant self-acceleration
`(∇_{∂_t} ∂_t)^α = ∑_{μ,ν} Γ^α_{μν} (∂_t)^μ (∂_t)^ν` at `r = 2 m` equals `(1 / (4 m)) • ∂_t`. -/
theorem efSchwarzschild_horizon_self_accel {m : ℝ} (hm : m ≠ 0) (t θ φ : ℝ) (α : Fin 4) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      Lorentzian.efChristoffel 1 (schwarzschildLapse m) (fun _ _ ↦ 0) (schwarzschildLapseDr m)
        (Lorentzian.mkEfPt t (2 * m) θ φ) α μ ν *
        efTimeTransVec (Lorentzian.mkEfPt t (2 * m) θ φ) μ *
        efTimeTransVec (Lorentzian.mkEfPt t (2 * m) θ φ) ν) =
      (1 / (4 * m)) * efTimeTransVec (Lorentzian.mkEfPt t (2 * m) θ φ) α := by
  have hneg : (∑ μ : Fin 4, ∑ ν : Fin 4,
      Lorentzian.efChristoffel 1 (schwarzschildLapse m) (fun _ _ ↦ 0) (schwarzschildLapseDr m)
        (Lorentzian.mkEfPt t (2 * m) θ φ) α μ ν *
        efTimeTransVec (Lorentzian.mkEfPt t (2 * m) θ φ) μ *
        efTimeTransVec (Lorentzian.mkEfPt t (2 * m) θ φ) ν) =
      -Lorentzian.efGeodesicAccel 1 (schwarzschildLapse m) (fun _ _ ↦ 0) (schwarzschildLapseDr m)
        (Lorentzian.mkEfPt t (2 * m) θ φ) (efTimeTransVec (Lorentzian.mkEfPt t (2 * m) θ φ)) α :=
    (neg_neg _).symm
  rw [hneg]
  match α with
  | 0 =>
    rw [Lorentzian.efGeodesicAccel_zero]
    simp [Lorentzian.mkEfPt_one, efTimeTransVec_apply, schwarzschildLapseDr_apply]
    field_simp [hm]; ring
  | 1 =>
    rw [Lorentzian.efGeodesicAccel_one]
    simp [Lorentzian.mkEfPt_one, efTimeTransVec_apply, schwarzschildLapse_apply,
      schwarzschildLapseDr_apply, hm]
  | 2 =>
    rw [Lorentzian.efGeodesicAccel_two]
    simp [efTimeTransVec_apply]
  | 3 =>
    rw [Lorentzian.efGeodesicAccel_three]
    simp [efTimeTransVec_apply]

/-- **Kerr–Teukolsky outer horizon bridge**: `kerrOuterHorizon a m = outerHorizonRadius m a`. -/
theorem kerrOuterHorizon_eq_outerHorizonRadius (a m : ℝ) :
    Lorentzian.kerrOuterHorizon a m = PaperLib.SpinTeukolsky.outerHorizonRadius m a := by
  rw [Lorentzian.kerrOuterHorizon_def, PaperLib.SpinTeukolsky.outerHorizonRadius_apply]

/-- **Kerr–Teukolsky inner horizon bridge**: `kerrInnerHorizon a m = innerHorizonRadius m a`. -/
theorem kerrInnerHorizon_eq_innerHorizonRadius (a m : ℝ) :
    Lorentzian.kerrInnerHorizon a m = PaperLib.SpinTeukolsky.innerHorizonRadius m a := by
  rw [Lorentzian.kerrInnerHorizon_def, PaperLib.SpinTeukolsky.innerHorizonRadius_apply]

/-- **Kerr–Teukolsky horizon polynomial bridge**: `kerrDelta a m r = kerrHorizonPoly m a r`. -/
theorem kerrDelta_eq_kerrHorizonPoly (a m r : ℝ) :
    Lorentzian.kerrDelta a m r = PaperLib.SpinTeukolsky.kerrHorizonPoly m a r := by
  rw [Lorentzian.kerrDelta_def, PaperLib.SpinTeukolsky.kerrHorizonPoly_apply]

/-- Subextremal Kerr black holes (`|a| < m`) have strictly positive outer surface gravity. -/
theorem outerSurfaceGravity_pos_of_isSubextremalKerr {a m : ℝ}
    (h : Lorentzian.IsSubextremalKerr a m) : 0 < PaperLib.SpinTeukolsky.outerSurfaceGravity m a :=
  PaperLib.SpinTeukolsky.outerSurfaceGravity_pos h.mass_pos
    (Lorentzian.isSubextremalKerr_iff.mp h)

/-- Extremal Kerr black holes (`a = m`) have zero surface gravity (`κ_+ = 0`). -/
theorem outerSurfaceGravity_extremal (m : ℝ) :
    PaperLib.SpinTeukolsky.outerSurfaceGravity m m = 0 := by
  simp [PaperLib.SpinTeukolsky.outerSurfaceGravity_apply,
    PaperLib.SpinTeukolsky.outerHorizonRadius_apply,
    PaperLib.SpinTeukolsky.innerHorizonRadius_apply]

/-- **Schwarzschild specialization**: for `m > 0`, `outerSurfaceGravity m 0 = 1 / (4 m)`. -/
theorem outerSurfaceGravity_schwarzschild {m : ℝ} (hm : 0 < m) :
    PaperLib.SpinTeukolsky.outerSurfaceGravity m 0 = 1 / (4 * m) := by
  rw [PaperLib.SpinTeukolsky.outerSurfaceGravity_eq (by nlinarith),
    PaperLib.SpinTeukolsky.outerHorizonRadius_apply]
  have hsq : Real.sqrt (m ^ 2 - (0 : ℝ) ^ 2) = m := by
    rw [zero_pow (by decide), sub_zero]; exact Real.sqrt_sq hm.le
  rw [hsq]; field_simp [hm.ne']; ring

/-- Schwarzschild horizon angular velocity vanishes (`Ω_H(m, 0) = 0`). -/
theorem horizonAngularVelocity_schwarzschild (m : ℝ) :
    PaperLib.SpinTeukolsky.horizonAngularVelocity m 0 = 0 := by
  simp [PaperLib.SpinTeukolsky.horizonAngularVelocity_apply]

/-- **Hawking mass of a minimal horizon sphere**: `hawkingMassFormula (4 π r²) 0 = r / 2`. -/
theorem hawkingMassFormula_horizon_area {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.hawkingMassFormula (4 * Real.pi * r ^ 2) 0 = r / 2 := by
  rw [TauCeti.hawkingMassFormula_zero_right]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show 4 * Real.pi * r ^ 2 / (16 * Real.pi) = (r / 2) ^ 2 by field_simp [hpi]; ring]
  exact Real.sqrt_sq (by linarith)

/-- **Schwarzschild horizon Hawking mass**: `hawkingMassFormula (16 π m²) 0 = m`. -/
theorem hawkingMassFormula_schwarzschild_horizon {m : ℝ} (hm : 0 ≤ m) :
    TauCeti.hawkingMassFormula (16 * Real.pi * m ^ 2) 0 = m := by
  simpa [show 4 * Real.pi * (2 * m) ^ 2 = 16 * Real.pi * m ^ 2 by ring] using
    hawkingMassFormula_horizon_area (r := 2 * m) (by linarith)

/-- **Kerr Smarr formula**: for any subextremal Kerr black hole with horizon area
`A = 4 π (r_+² + a²)` and angular momentum `J = m a`, `m = κ_+ A / (4 π) + 2 Ω_H J`. -/
theorem kerr_smarr_formula {a m : ℝ} (h : Lorentzian.IsSubextremalKerr a m) :
    let rPlus := Lorentzian.kerrOuterHorizon a m
    let area := 4 * Real.pi * (rPlus ^ 2 + a ^ 2)
    m = PaperLib.SpinTeukolsky.outerSurfaceGravity m a * area / (4 * Real.pi) +
      2 * PaperLib.SpinTeukolsky.horizonAngularVelocity m a * (m * a) := by
  have ha : a ^ 2 ≤ m ^ 2 := h.sq_lt_sq.le
  have hm : 0 < m := h.mass_pos
  have hrp : 0 < PaperLib.SpinTeukolsky.outerHorizonRadius m a :=
    PaperLib.SpinTeukolsky.outerHorizonRadius_pos hm a
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq := PaperLib.SpinTeukolsky.outerHorizonRadius_sq_add_sq ha
  have hmul := PaperLib.SpinTeukolsky.outerHorizonRadius_mul_innerHorizonRadius ha
  have hadd := PaperLib.SpinTeukolsky.outerHorizonRadius_add_innerHorizonRadius m a
  have hsub := PaperLib.SpinTeukolsky.outerHorizonRadius_sub_innerHorizonRadius m a
  dsimp only
  rw [kerrOuterHorizon_eq_outerHorizonRadius, PaperLib.SpinTeukolsky.outerSurfaceGravity_eq ha,
    PaperLib.SpinTeukolsky.horizonAngularVelocity_apply, hsq]
  field_simp [hpi, hm.ne', hrp.ne']; nlinarith [hm, hrp, hmul, hadd, hsub]

/-- **Kerr Christodoulou irreducible-mass formula**: the irreducible mass
`M_irr = hawkingMassFormula (4 π (r_+² + a²)) 0` of a subextremal Kerr black hole satisfies
`M_irr² = m r_+ / 2` and `m² = M_irr² + (m a)² / (4 M_irr²)`. -/
theorem kerr_christodoulou_irreducible_mass {a m : ℝ} (h : Lorentzian.IsSubextremalKerr a m) :
    let rPlus := Lorentzian.kerrOuterHorizon a m
    let mIrr := TauCeti.hawkingMassFormula (4 * Real.pi * (rPlus ^ 2 + a ^ 2)) 0
    mIrr ^ 2 = m * rPlus / 2 ∧ m ^ 2 = mIrr ^ 2 + (m * a) ^ 2 / (4 * mIrr ^ 2) := by
  have ha : a ^ 2 ≤ m ^ 2 := h.sq_lt_sq.le
  have hm : 0 < m := h.mass_pos
  have hrp : 0 < PaperLib.SpinTeukolsky.outerHorizonRadius m a :=
    PaperLib.SpinTeukolsky.outerHorizonRadius_pos hm a
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq := PaperLib.SpinTeukolsky.outerHorizonRadius_sq_add_sq ha
  dsimp only
  rw [kerrOuterHorizon_eq_outerHorizonRadius, TauCeti.hawkingMassFormula_zero_right, hsq]
  have harg : 4 * Real.pi * (2 * m * PaperLib.SpinTeukolsky.outerHorizonRadius m a) /
      (16 * Real.pi) =
      m * PaperLib.SpinTeukolsky.outerHorizonRadius m a / 2 := by field_simp [hpi]; ring
  rw [harg, Real.sq_sqrt (by positivity)]
  refine ⟨rfl, ?_⟩
  have hne : m * PaperLib.SpinTeukolsky.outerHorizonRadius m a / 2 ≠ 0 := by positivity
  field_simp [hne, hm.ne', hrp.ne']; nlinarith [hsq]

end ConcreteSpacetimes

end PaperLib.LorentzianSpacetime
