module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Multivariate Bargmann–Fock Spaces, Monomial Hilbert Basis, and Parseval Identity

For `α : ℝ` and `d : ℕ`, this module constructs the product Gaussian probability measure
`Complex.gaussianPiMeasure α d` on `Fin d → ℂ` and formalizes the multivariate Bargmann–Fock
Hilbert space `Complex.MultiBargmannFockSpace α d` of square-integrable entire functions:
1. **Product Gaussian measure and moments**: for `0 < α`, `gaussianPiMeasure α d` is a Borel
   probability measure positive on nonempty open sets, monomials lie in `L²`, and exact pairwise
   Gaussian moments hold by product integration.
2. **Completeness, Hilbert space API, and orthogonal projection**:
   `multiBargmannFockSubmodule α d` is a closed complex subspace of `Lp ℂ 2 (gaussianPiMeasure α d)`
   with unique entire representatives, yielding the complex Hilbert space
   `MultiBargmannFockSpace α d`, its `FunLike` coercion, and the orthogonal projection
   `multiBargmannFockProjection α d`.
3. **Orthonormal monomial Hilbert basis, Parseval identity, and exponential-type embedding**:
   the normalized monomials `multiFockMonomial α d` form an orthonormal `HilbertBasis`
   (`multiFockMonomialBasis α d`), with Taylor inner products via `Complex.holomorphicTaylorCoeff`,
   the Parseval Taylor identity, and the exponential-type `L²` norm bound.

## Main declarations

- `Complex.gaussianPiMeasure`, `Complex.gaussianPiMeasure_def`,
  `Complex.gaussianPiMeasure_univ`, `Complex.instIsProbabilityMeasureGaussianPiMeasure`,
  `Complex.isOpenPosMeasure_gaussianPiMeasure`, `Complex.instIsOpenPosMeasureGaussianPiMeasure`,
  `Complex.memLp_monomial_gaussianPiMeasure`,
  `Complex.integral_conj_monomial_mul_monomial_gaussianPiMeasure`
- `Complex.multiBargmannFockSubmodule`, `Complex.mem_multiBargmannFockSubmodule_iff`,
  `Complex.memLp_conj_zero_gaussianPiMeasure`,
  `Complex.toLp_conj_zero_notMem_multiBargmannFockSubmodule`,
  `Complex.isClosed_multiBargmannFockSubmodule`, `Complex.MultiBargmannFockSpace`,
  `Complex.MultiBargmannFockSpace.ofEntire`, `Complex.multiBargmannFockProjection`,
  `Complex.inner_multiBargmannFockProjection_right`,
  `Complex.multiBargmannFockProjection_of_mem`,
  `Complex.norm_sq_eq_norm_projection_sq_add_norm_sub_projection_sq`
- `Complex.multiFockMonomial`, `Complex.orthonormal_multiFockMonomial`,
  `Complex.integral_conj_monomial_mul_fock_eq`,
  `Complex.MultiBargmannFockSpace.inner_multiFockMonomial_left`,
  `Complex.orthogonal_span_multiFockMonomial_eq_bot`,
  `Complex.multiBargmannFockProjection_eq_of_inner_monomial_eq`,
  `Complex.multiFockMonomialBasis`, `Complex.topologicalClosure_span_multiFockMonomial`,
  `Complex.MultiBargmannFockSpace.hasSum_holomorphicTaylorCoeff_norm_sq`,
  `Complex.norm_le_exp_of_holomorphicTaylorCoeff_bound`,
  `Complex.memLp_gaussianPiMeasure_of_holomorphicTaylorCoeff_bound`,
  `Complex.MultiBargmannFockSpace.norm_ofEntire_le_exp_of_holomorphicTaylorCoeff_bound`,
  `Complex.MultiBargmannFockSpace.norm_ofEntire_le_exp_of_holomorphicTaylorCoeff_bound_one`

## References

* Arindam Chakraborty, *Understanding Partial PT symmetry as weighted composition conjugation in
  Reproducing Kernel Hilbert Space :An application to non-hermitian Bose-Hubbard type
  Hamiltonian in Fock space*, arXiv:2012.14101 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Complex

/-! ### 1. Product Gaussian Probability Measure and Moments -/

/-- The `d`-fold product Gaussian probability measure `μ_{α, d} = ⨂_{j : Fin d} μ_α` on
`Fin d → ℂ`, where `μ_α = gaussianPlanarMeasure α`. -/
def gaussianPiMeasure (α : ℝ) (d : ℕ) : Measure (Fin d → ℂ) :=
  Measure.pi fun _ : Fin d ↦ gaussianPlanarMeasure α

/-- Definitional equation for `Complex.gaussianPiMeasure`. -/
theorem gaussianPiMeasure_def (α : ℝ) (d : ℕ) :
    gaussianPiMeasure α d = Measure.pi (fun _ : Fin d ↦ gaussianPlanarMeasure α) := rfl

/-- Total mass of `gaussianPiMeasure α d` is `1` for every `α > 0`. -/
theorem gaussianPiMeasure_univ {α : ℝ} (hα : 0 < α) (d : ℕ) :
    gaussianPiMeasure α d univ = 1 := by
  have : Fact (0 < α) := ⟨hα⟩
  rw [gaussianPiMeasure_def, Measure.pi_univ]; simp [gaussianPlanarMeasure_univ hα]

/-- For `α > 0`, `gaussianPiMeasure α d` is a Borel probability measure on `Fin d → ℂ`. -/
instance instIsProbabilityMeasureGaussianPiMeasure (α : ℝ) [hα : Fact (0 < α)] (d : ℕ) :
    IsProbabilityMeasure (gaussianPiMeasure α d) :=
  ⟨gaussianPiMeasure_univ hα.out d⟩

/-- `gaussianPiMeasure α d` is strictly positive on nonempty open sets when `α > 0`. -/
theorem isOpenPosMeasure_gaussianPiMeasure {α : ℝ} (hα : 0 < α) (d : ℕ) :
    (gaussianPiMeasure α d).IsOpenPosMeasure := by
  have : Fact (0 < α) := ⟨hα⟩; rw [gaussianPiMeasure_def]; infer_instance

/-- Instance form of `isOpenPosMeasure_gaussianPiMeasure` under `[Fact (0 < α)]`. -/
instance instIsOpenPosMeasureGaussianPiMeasure (α : ℝ) [hα : Fact (0 < α)] (d : ℕ) :
    (gaussianPiMeasure α d).IsOpenPosMeasure :=
  isOpenPosMeasure_gaussianPiMeasure hα.out d

/-- Multivariate monomials `z ↦ ∏ j, z j ^ β j` belong to `L²(Fin d → ℂ, gaussianPiMeasure α d)`
for `α > 0`. -/
theorem memLp_monomial_gaussianPiMeasure {α : ℝ} (hα : 0 < α) {d : ℕ} (β : Fin d → ℕ) :
    MemLp (fun z : Fin d → ℂ ↦ ∏ j, z j ^ β j) 2 (gaussianPiMeasure α d) := by
  have : Fact (0 < α) := ⟨hα⟩
  have hcont : Continuous (fun z : Fin d → ℂ ↦ ∏ j, z j ^ β j) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have heq : (fun z : Fin d → ℂ ↦ ‖∏ j, z j ^ β j‖ ^ 2) =
      fun z : Fin d → ℂ ↦ ∏ j, ‖z j‖ ^ (2 * β j) := by
    ext z; simp only [norm_prod, norm_pow, ← Finset.prod_pow, ← pow_mul, mul_comm (β _) 2]
  rw [heq, gaussianPiMeasure_def]
  exact Integrable.fintype_prod (f := fun j (w : ℂ) ↦ ‖w‖ ^ (2 * β j))
    (fun j ↦ integrable_norm_pow_gaussianPlanarMeasure hα (2 * β j))

/-- Exact product Gaussian monomial moments:
`∫ (∏ j, conj (z j) ^ β j) * (∏ j, z j ^ γ j) dμ_{α, d}(z) = (∏ j, (β j)!) / α ^ (∑ j, β j)`
when `β = γ`, and `0` otherwise. -/
theorem integral_conj_monomial_mul_monomial_gaussianPiMeasure {α : ℝ} (hα : 0 < α) {d : ℕ}
    (β γ : Fin d → ℕ) :
    (∫ z : Fin d → ℂ, (∏ j, conj (z j) ^ β j) * (∏ j, z j ^ γ j) ∂gaussianPiMeasure α d) =
      if β = γ then (∏ j, (β j).factorial : ℂ) / (α : ℂ) ^ (∑ j, β j) else 0 := by
  have : Fact (0 < α) := ⟨hα⟩
  have heq : (fun z : Fin d → ℂ ↦ (∏ j, conj (z j) ^ β j) * (∏ j, z j ^ γ j)) =
      fun z : Fin d → ℂ ↦ ∏ j, (conj (z j) ^ β j * z j ^ γ j) := by
    ext z; rw [Finset.prod_mul_distrib]
  rw [heq, gaussianPiMeasure_def,
    integral_fintype_prod_eq_prod (f := fun j (w : ℂ) ↦ conj w ^ β j * w ^ γ j)]
  simp_rw [integral_conj_pow_mul_pow_gaussianPlanarMeasure hα]
  by_cases hβγ : β = γ
  · subst hβγ; simp only [↓reduceIte, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  · simp only [hβγ, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j : Fin d, β j ≠ γ j := by
      by_contra h; push Not at h; exact hβγ (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-! ### 2. Multivariate Bargmann–Fock Submodule, Completeness, and Hilbert Space API -/

/-- The complex linear submodule of `Lp ℂ 2 (gaussianPiMeasure α d)` consisting of equivalence
classes admitting an entire representative `f : (Fin d → ℂ) → ℂ`. -/
def multiBargmannFockSubmodule (α : ℝ) (d : ℕ) :
    Submodule ℂ (Lp ℂ 2 (gaussianPiMeasure α d)) where
  carrier := {u | ∃ f : (Fin d → ℂ) → ℂ, Differentiable ℂ f ∧ u =ᵐ[gaussianPiMeasure α d] f}
  zero_mem' := ⟨0, differentiable_const 0, by simpa using Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Membership characterization for `Complex.multiBargmannFockSubmodule`. -/
@[simp, grind =] theorem mem_multiBargmannFockSubmodule_iff {α : ℝ} {d : ℕ}
    {u : Lp ℂ 2 (gaussianPiMeasure α d)} :
    u ∈ multiBargmannFockSubmodule α d ↔
      ∃ f : (Fin d → ℂ) → ℂ, Differentiable ℂ f ∧ u =ᵐ[gaussianPiMeasure α d] f := Iff.rfl

/-- The anti-holomorphic coordinate `z ↦ conj (z 0)` belongs to
`L²(Fin (d + 1) → ℂ, gaussianPiMeasure α (d + 1))` for `α > 0`. -/
theorem memLp_conj_zero_gaussianPiMeasure {α : ℝ} (hα : 0 < α) (d : ℕ) :
    MemLp (fun z : Fin (d + 1) → ℂ ↦ conj (z 0)) 2 (gaussianPiMeasure α (d + 1)) := by
  have : Fact (0 < α) := ⟨hα⟩
  have hcont : Continuous (fun z : Fin (d + 1) → ℂ ↦ conj (z 0)) :=
    continuous_conj.comp (continuous_apply 0)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable, gaussianPiMeasure_def]
  simpa using integrable_comp_eval (μ := fun _ : Fin (d + 1) ↦ gaussianPlanarMeasure α)
    (i := (0 : Fin (d + 1))) (integrable_norm_pow_gaussianPlanarMeasure hα 2)

/-- Non-membership witness in `Lp ℂ 2 (gaussianPiMeasure α (d + 1))`: the `L²` class of
`z ↦ conj (z 0)` does not belong to `multiBargmannFockSubmodule α (d + 1)` when `α > 0`. -/
theorem toLp_conj_zero_notMem_multiBargmannFockSubmodule {α : ℝ} (hα : 0 < α) (d : ℕ) :
    (memLp_conj_zero_gaussianPiMeasure hα d).toLp (fun z : Fin (d + 1) → ℂ ↦ conj (z 0)) ∉
      multiBargmannFockSubmodule α (d + 1) := by
  rintro ⟨f, hf, hae⟩
  have : (gaussianPiMeasure α (d + 1)).IsOpenPosMeasure :=
    isOpenPosMeasure_gaussianPiMeasure hα (d + 1)
  have heq : (fun z : Fin (d + 1) → ℂ ↦ conj (z 0)) = f :=
    Measure.eq_of_ae_eq ((memLp_conj_zero_gaussianPiMeasure hα d).coeFn_toLp.symm.trans hae)
      (continuous_conj.comp (continuous_apply 0)) hf.continuous
  have hsingle : Differentiable ℂ (fun w : ℂ ↦ (Pi.single (0 : Fin (d + 1)) w : Fin (d + 1) → ℂ)) :=
    differentiable_pi.mpr fun j ↦ by
      by_cases hj : j = 0
      · subst hj; simp
      · have hzero : (fun w : ℂ ↦ (Pi.single (0 : Fin (d + 1)) w : Fin (d + 1) → ℂ) j) =
            fun _ ↦ 0 := funext fun _ ↦ Pi.single_eq_of_ne hj _
        rw [hzero]; exact differentiable_const (0 : ℂ)
  have hconj : Differentiable ℂ (conj : ℂ → ℂ) := by
    have hcomp := hf.comp hsingle
    have hfun : (f ∘ fun w : ℂ ↦ (Pi.single (0 : Fin (d + 1)) w : Fin (d + 1) → ℂ)) = conj := by
      ext w; simp [← heq]
    rwa [hfun] at hcomp
  exact toLp_conj_notMem_bargmannFockSubmodule hα
    ⟨conj, hconj, (memLp_conj_gaussianPlanarMeasure hα).coeFn_toLp⟩

private lemma volume_restrict_ball_le_smul_gaussianPlanarMeasure {α R : ℝ} (hα : 0 < α)
    (hR : 0 < R) :
    volume.restrict (ball (0 : ℂ) R) ≤
      ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2)) •
        (gaussianPlanarMeasure α).restrict (ball (0 : ℂ) R) := by
  let C : ℝ≥0∞ := ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2))
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    ← setLIntegral_one (μ := volume) (s ∩ ball 0 R), Measure.restrict_apply hs,
    ← setLIntegral_one (μ := gaussianPlanarMeasure α) (s ∩ ball 0 R),
    setLIntegral_gaussianPlanarMeasure α (fun _ ↦ 1) (hs.inter isOpen_ball.measurableSet),
    ← lintegral_const_mul C (f := fun z ↦ gaussianPlanarDensity α z * 1)
      ((measurable_gaussianPlanarDensity α).mul measurable_const)]
  refine setLIntegral_mono (f := fun _ ↦ (1 : ℝ≥0∞))
    (g := fun z ↦ C * (gaussianPlanarDensity α z * 1))
    (((measurable_gaussianPlanarDensity α).mul measurable_const).const_mul C) fun z hz ↦ ?_
  have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz.2
  have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_norm, abs_of_pos hR]; exact hzR.le)
  have hexp : Real.exp (-α * R ^ 2) ≤ Real.exp (-α * ‖z‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  simp only [mul_one, C, gaussianPlanarDensity_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = ((π / α) * Real.exp (α * R ^ 2)) * ((α / π) * Real.exp (-α * R ^ 2)) := by
        rw [mul_mul_mul_comm, div_mul_div_cancel₀ hα.ne', div_self Real.pi_pos.ne', one_mul,
          ← Real.exp_add]; simp
    _ ≤ ((π / α) * Real.exp (α * R ^ 2)) * ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) := by gcongr

private lemma measure_pi_le_of_le : ∀ {d : ℕ} {μ ν : Fin d → Measure ℂ}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
    (∀ i, μ i ≤ ν i) → Measure.pi μ ≤ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [Measure.pi_of_empty μ 0, Measure.pi_of_empty ν 0]
  | d + 1, μ, ν, _, _, h => by
      have ih := measure_pi_le_of_le (fun i : Fin d ↦ h i.succ)
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm
      rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).map_eq,
        ← ((measurePreserving_piFinSuccAbove ν 0).symm).map_eq]
      exact Measure.map_mono (Measure.prod_mono (h 0) ih) e.measurable

private lemma measure_pi_const_smul {d : ℕ} (c : ℝ≥0∞) (hc : c ≠ ∞) (μ : Measure ℂ)
    [IsFiniteMeasure μ] :
    Measure.pi (fun _ : Fin d ↦ c • μ) = c ^ d • Measure.pi (fun _ : Fin d ↦ μ) := by
  have : IsFiniteMeasure (c • μ) := ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)]⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  simp [smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

private lemma volume_restrict_polydisc_le_smul_gaussianPiMeasure {α R : ℝ} (hα : 0 < α)
    (hR : 0 < R) (d : ℕ) :
    (volume : Measure (Fin d → ℂ)).restrict (univ.pi fun _ ↦ ball (0 : ℂ) R) ≤
      ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2)) ^ d •
        (gaussianPiMeasure α d).restrict (univ.pi fun _ ↦ ball (0 : ℂ) R) := by
  have : Fact (0 < α) := ⟨hα⟩
  let C : ℝ≥0∞ := ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2))
  have hC_ne : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (C • (gaussianPlanarMeasure α).restrict (ball (0 : ℂ) R)) :=
    ⟨by simp [ENNReal.mul_lt_top hC_ne.lt_top (measure_lt_top _ _)]⟩
  rw [volume_pi, gaussianPiMeasure_def, Measure.restrict_pi_pi, Measure.restrict_pi_pi,
    ← measure_pi_const_smul C hC_ne ((gaussianPlanarMeasure α).restrict (ball (0 : ℂ) R))]
  exact measure_pi_le_of_le fun _ ↦ volume_restrict_ball_le_smul_gaussianPlanarMeasure hα hR

private lemma differentiable_cons_left {d : ℕ} {f : (Fin (d + 1) → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (w' : Fin d → ℂ) :
    Differentiable ℂ (fun w₀ : ℂ ↦ f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')) :=
  hf.comp <| differentiable_pi.mpr fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact differentiable_id
    · exact differentiable_const (w' i)

private lemma differentiable_cons_right {d : ℕ} {f : (Fin (d + 1) → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (w₀ : ℂ) :
    Differentiable ℂ (fun w' : Fin d → ℂ ↦ f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')) :=
  hf.comp <| differentiable_pi.mpr fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact differentiable_const w₀
    · exact differentiable_apply i

private lemma norm_le_polydisc_integral : ∀ {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (_hf : Differentiable ℂ f) (z : Fin d → ℂ) {r : ℝ} (_hr : 0 < r),
    ‖f z‖ ≤ (volume.real (ball (0 : ℂ) r))⁻¹ ^ d *
      ∫ w in univ.pi (fun j ↦ ball (z j) r), ‖f w‖
  | 0, f, _, z, r, _ => by
      have hpi : (univ.pi fun j : Fin 0 ↦ ball (z j) r) = univ := by ext w; simp
      rw [pow_zero, one_mul, hpi, Measure.restrict_univ, volume_pi,
        Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure ℂ)) 0, integral_dirac,
        Subsingleton.elim (0 : Fin 0 → ℂ) z]
  | d + 1, f, hf, z, r, hr => by
      let z' : Fin d → ℂ := fun j ↦ z j.succ
      let P' : Set (Fin d → ℂ) := univ.pi fun j ↦ ball (z' j) r
      let P : Set (Fin (d + 1) → ℂ) := univ.pi fun j ↦ ball (z j) r
      have hfz : f z = f (Fin.cons (α := fun _ ↦ ℂ) (z 0) z') := by
        congr 1; exact (Fin.cons_self_tail z).symm
      have ih := norm_le_polydisc_integral (differentiable_cons_right hf (z 0)) z' hr
      have hslice : ∀ w' : Fin d → ℂ, ‖f (Fin.cons (α := fun _ ↦ ℂ) (z 0) w')‖ ≤
          (volume.real (ball (0 : ℂ) r))⁻¹ *
            ∫ w₀ in ball (z 0) r, ‖f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')‖ :=
        fun w' ↦ TauCeti.HolomorphicFunctions.norm_le_ball_integral (U := ⊤)
          (differentiable_cons_left hf w').differentiableOn hr (subset_univ _)
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm
      have he_mp : MeasurePreserving e volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm _
      have he_pre : e ⁻¹' P = ball (z 0) r ×ˢ P' := by
        ext ⟨w₀, w'⟩
        simp only [mem_preimage, mem_prod, P, P', z', mem_univ_pi, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv_apply]
        exact Fin.forall_fin_succ
      have hcont : Continuous (fun p : ℂ × (Fin d → ℂ) ↦
          ‖f (Fin.cons (α := fun _ ↦ ℂ) p.1 p.2)‖) :=
        (hf.continuous.comp <| continuous_pi fun j ↦ by
          refine Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j).norm
      have hint_prod : Integrable (fun p : ℂ × (Fin d → ℂ) ↦
          ‖f (Fin.cons (α := fun _ ↦ ℂ) p.1 p.2)‖)
          ((volume.restrict (ball (z 0) r)).prod (volume.restrict P')) := by
        rw [Measure.prod_restrict]
        exact (hcont.continuousOn.integrableOn_compact
          ((isCompact_closedBall _ _).prod
            (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _))).mono_set
          (prod_mono ball_subset_closedBall (pi_mono fun _ _ ↦ ball_subset_closedBall))
      have hint_left : IntegrableOn (fun w' : Fin d → ℂ ↦
          ‖f (Fin.cons (α := fun _ ↦ ℂ) (z 0) w')‖) P' volume :=
        ((differentiable_cons_right hf (z 0)).continuous.norm.continuousOn.integrableOn_compact
          (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)).mono_set
            (pi_mono fun _ _ ↦ ball_subset_closedBall)
      have hint_eq : (∫ w' in P', ∫ w₀ in ball (z 0) r, ‖f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')‖) =
          ∫ w in P, ‖f w‖ := by
        rw [← integral_prod_symm _ hint_prod, Measure.prod_restrict, ← Measure.volume_eq_prod,
          ← he_pre, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding]
        refine setIntegral_congr_fun (e.measurable (MeasurableSet.univ_pi fun _ ↦
          isOpen_ball.measurableSet)) fun p _ ↦ ?_
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      calc ‖f z‖ = ‖f (Fin.cons (α := fun _ ↦ ℂ) (z 0) z')‖ := by rw [hfz]
        _ ≤ (volume.real (ball (0 : ℂ) r))⁻¹ ^ d *
              ∫ w' in P', ‖f (Fin.cons (α := fun _ ↦ ℂ) (z 0) w')‖ := ih
        _ ≤ (volume.real (ball (0 : ℂ) r))⁻¹ ^ d *
              ∫ w' in P', (volume.real (ball (0 : ℂ) r))⁻¹ *
                ∫ w₀ in ball (z 0) r, ‖f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')‖ :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_left
              (hint_prod.integral_prod_right.const_mul _)
              (MeasurableSet.univ_pi fun _ ↦ isOpen_ball.measurableSet) fun w' _ ↦ hslice w')
              (by positivity)
        _ = (volume.real (ball (0 : ℂ) r))⁻¹ ^ (d + 1) * ∫ w in P, ‖f w‖ := by
            rw [integral_const_mul, ← mul_assoc, ← pow_succ, hint_eq]

private lemma norm_le_const_mul_eLpNorm_gaussianPiMeasure {α R : ℝ} (hα : 0 < α) (hR : 0 < R)
    (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : (Fin d → ℂ) → ℂ}, Differentiable ℂ f →
      MemLp f 2 (gaussianPiMeasure α d) → ∀ z ∈ univ.pi (fun _ : Fin d ↦ ball (0 : ℂ) R),
        ‖f z‖ ≤ K * (eLpNorm f 2 (gaussianPiMeasure α d)).toReal := by
  let Cvol : ℝ := (volume.real (ball (0 : ℂ) 1))⁻¹ ^ d *
    (((volume (ball (0 : ℂ) 1)) ^ d) ^ (1 / 2 : ℝ)).toReal
  let Cg : ℝ≥0∞ := ENNReal.ofReal ((π / α) * Real.exp (α * (R + 1) ^ 2)) ^ d
  refine ⟨Cvol * √Cg.toReal, by positivity, fun {f} hf hm z hz ↦ ?_⟩
  let Pz : Set (Fin d → ℂ) := univ.pi fun j ↦ ball (z j) 1
  let PR : Set (Fin d → ℂ) := univ.pi fun _ ↦ ball (0 : ℂ) (R + 1)
  have hsub : Pz ⊆ PR := fun w hw j _ ↦ by
    have hwz : ‖w j - z j‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw j trivial
    have hzR : ‖z j‖ < R := by simpa [mem_ball_zero_iff] using hz j trivial
    rw [mem_ball_zero_iff]
    exact (norm_le_insert' (w j) (z j)).trans_lt (by linarith)
  have hmeas_Pz : (volume : Measure (Fin d → ℂ)) Pz = (volume (ball (0 : ℂ) 1)) ^ d := by
    rw [volume_pi, Measure.pi_pi]; simp [Measure.addHaar_ball_center]
  have hfm : AEStronglyMeasurable f (volume.restrict Pz) := hf.continuous.aestronglyMeasurable
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := volume.restrict Pz)
    one_le_two hfm
  have hpow : (volume.restrict Pz univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ((volume (ball (0 : ℂ) 1)) ^ d) ^ (1 / 2 : ℝ) := by
    rw [Measure.restrict_apply_univ, hmeas_Pz]; norm_num
  rw [hpow] at h12
  have h2_le : eLpNorm f 2 (volume.restrict Pz) ≤
      Cg ^ (1 / (2 : ℝ)) * eLpNorm f 2 (gaussianPiMeasure α d) :=
    calc eLpNorm f 2 (volume.restrict Pz)
        ≤ eLpNorm f 2 (volume.restrict PR) :=
          eLpNorm_mono_measure f (Measure.restrict_mono_set _ hsub)
      _ ≤ eLpNorm f 2 (Cg • (gaussianPiMeasure α d).restrict PR) :=
            eLpNorm_mono_measure f
              (volume_restrict_polydisc_le_smul_gaussianPiMeasure hα (by linarith) d)
      _ ≤ Cg ^ (1 / (2 : ℝ≥0∞)).toReal •
            eLpNorm f 2 ((gaussianPiMeasure α d).restrict PR) := eLpNorm_smul_measure_le _ f 2 _
      _ ≤ Cg ^ (1 / (2 : ℝ)) * eLpNorm f 2 (gaussianPiMeasure α d) := by
            simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
            gcongr; exact Measure.restrict_le_self
  have hfin : (Cg ^ (1 / (2 : ℝ)) * eLpNorm f 2 (gaussianPiMeasure α d)) *
      ((volume (ball (0 : ℂ) 1)) ^ d) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
        hm.eLpNorm_lt_top.ne)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top measure_ball_lt_top.ne))
  have htr := ENNReal.toReal_mono hfin
    (h12.trans (mul_le_mul h2_le le_rfl (by positivity) (by positivity)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at htr
  have hint : ∫ w in Pz, ‖f w‖ = (eLpNorm f 1 (volume.restrict Pz)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfm]; exact integral_norm_eq_lintegral_eNorm hfm
  calc ‖f z‖ ≤ (volume.real (ball (0 : ℂ) 1))⁻¹ ^ d * ∫ w in Pz, ‖f w‖ :=
        norm_le_polydisc_integral hf z zero_lt_one
    _ = (volume.real (ball (0 : ℂ) 1))⁻¹ ^ d * (eLpNorm f 1 (volume.restrict Pz)).toReal := by
        rw [hint]
    _ ≤ (volume.real (ball (0 : ℂ) 1))⁻¹ ^ d *
          (√Cg.toReal * (eLpNorm f 2 (gaussianPiMeasure α d)).toReal *
            (((volume (ball (0 : ℂ) 1)) ^ d) ^ (1 / 2 : ℝ)).toReal) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = (Cvol * √Cg.toReal) * (eLpNorm f 2 (gaussianPiMeasure α d)).toReal := by
        dsimp only [Cvol]; ring

/-- For `α > 0`, `multiBargmannFockSubmodule α d` is closed in
`Lp ℂ 2 (gaussianPiMeasure α d)`. -/
theorem isClosed_multiBargmannFockSubmodule {α : ℝ} (hα : 0 < α) (d : ℕ) :
    IsClosed (multiBargmannFockSubmodule α d : Set (Lp ℂ 2 (gaussianPiMeasure α d))) := by
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose f hf hu using hv
  have hmem : ∀ n, MemLp (f n) 2 (gaussianPiMeasure α d) := fun n ↦ (Lp.memLp (v n)).ae_eq (hu n)
  have hucauchy : ∀ R > (0 : ℝ),
      UniformCauchySeqOn f atTop (univ.pi fun _ : Fin d ↦ ball (0 : ℂ) R) := fun R hR ↦ by
    obtain ⟨K, hK, hbound⟩ := norm_le_const_mul_eLpNorm_gaussianPiMeasure hα hR d
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / (K + 1)) (by positivity)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hae : v m - v n =ᵐ[gaussianPiMeasure α d] f m - f n :=
      (Lp.coeFn_sub _ _).trans ((hu m).sub (hu n))
    have hnorm := hbound ((hf m).sub (hf n)) ((hmem m).sub (hmem n)) z hz
    rw [Pi.sub_apply, ← dist_eq_norm, ← eLpNorm_congr_ae hae, ← Lp.norm_def] at hnorm
    calc dist (f m z) (f n z) ≤ K * ‖v m - v n‖ := hnorm
      _ ≤ (K + 1) * dist (v m) (v n) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  let g : (Fin d → ℂ) → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hmem_pi : ∀ z : Fin d → ℂ, z ∈ univ.pi (fun _ : Fin d ↦ ball (0 : ℂ) (‖z‖ + 1)) :=
    fun z j _ ↦ by rw [mem_ball_zero_iff]; exact (norm_le_pi_norm z j).trans_lt (by linarith)
  have hpoint : ∀ z : Fin d → ℂ, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z ↦
    ((hucauchy (‖z‖ + 1) (by positivity)).cauchySeq (hmem_pi z)).tendsto_limUnder
  have hdiff : Differentiable ℂ g := fun z ↦ by
    let P : Set (Fin d → ℂ) := univ.pi fun _ : Fin d ↦ ball (0 : ℂ) (‖z‖ + 1)
    have hP_open : IsOpen P := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
    have hunif : TendstoUniformlyOn f g atTop P :=
      (hucauchy (‖z‖ + 1) (by positivity)).tendstoUniformlyOn_of_tendsto fun w _ ↦ hpoint w
    exact (hunif.differentiableOn (Eventually.of_forall fun n ↦ (hf n).differentiableOn)
      hP_open).differentiableAt (hP_open.mem_nhds (hmem_pi z))
  refine ⟨g, hdiff, ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hns_lim, ae_all_iff.2 hu] with z hz hzu
  exact tendsto_nhds_unique hz (((hpoint z).comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns n)).symm)

/-- The multivariate Bargmann–Fock space `𝓕_α²(ℂ^d)` of entire functions square-integrable against
`gaussianPiMeasure α d`, modeled as the subtype of `multiBargmannFockSubmodule α d`. -/
def MultiBargmannFockSpace (α : ℝ) (d : ℕ) : Type := ↥(multiBargmannFockSubmodule α d)

namespace MultiBargmannFockSpace

/-- Normed additive group structure on `MultiBargmannFockSpace α d` inherited from
`L²(μ_{α, d})`. -/
instance instNormedAddCommGroup (α : ℝ) (d : ℕ) :
    NormedAddCommGroup (MultiBargmannFockSpace α d) :=
  inferInstanceAs (NormedAddCommGroup ↥(multiBargmannFockSubmodule α d))

/-- Complex inner product space structure on `MultiBargmannFockSpace α d` inherited from
`L²(μ_{α, d})`. -/
instance instInnerProductSpace (α : ℝ) (d : ℕ) :
    InnerProductSpace ℂ (MultiBargmannFockSpace α d) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(multiBargmannFockSubmodule α d))

/-- Completeness of `MultiBargmannFockSpace α d` as a Hilbert space for `α > 0`. -/
instance instCompleteSpace (α : ℝ) [hα : Fact (0 < α)] (d : ℕ) :
    CompleteSpace (MultiBargmannFockSpace α d) :=
  (isClosed_multiBargmannFockSubmodule hα.out d).completeSpace_coe

/-- Embedding of `MultiBargmannFockSpace α d` into the ambient `L²(μ_{α, d})` space. -/
def toLp {α : ℝ} {d : ℕ} (f : MultiBargmannFockSpace α d) :
    Lp ℂ 2 (gaussianPiMeasure α d) :=
  (f : ↥(multiBargmannFockSubmodule α d)).val

/-- Injectivity of the embedding `MultiBargmannFockSpace.toLp`. -/
theorem toLp_injective {α : ℝ} {d : ℕ} :
    Function.Injective (toLp (α := α) (d := d)) := fun _ _ h ↦ Subtype.ext h

/-- The embedding `toLp` preserves `0`. -/
@[simp] theorem toLp_zero (α : ℝ) (d : ℕ) : (0 : MultiBargmannFockSpace α d).toLp = 0 := rfl

/-- The embedding `toLp` preserves negation. -/
@[simp] theorem toLp_neg {α : ℝ} {d : ℕ} (f : MultiBargmannFockSpace α d) : (-f).toLp = -f.toLp :=
  rfl

/-- The embedding `toLp` preserves the `L²` norm. -/
@[simp] theorem norm_toLp {α : ℝ} {d : ℕ} (f : MultiBargmannFockSpace α d) : ‖f.toLp‖ = ‖f‖ := rfl

/-- The embedding `toLp` preserves addition. -/
@[simp] theorem toLp_add {α : ℝ} {d : ℕ} (f g : MultiBargmannFockSpace α d) :
    (f + g).toLp = f.toLp + g.toLp := rfl

/-- The embedding `toLp` preserves subtraction. -/
@[simp] theorem toLp_sub {α : ℝ} {d : ℕ} (f g : MultiBargmannFockSpace α d) :
    (f - g).toLp = f.toLp - g.toLp := rfl

/-- The embedding `toLp` preserves complex scalar multiplication. -/
@[simp] theorem toLp_smul {α : ℝ} {d : ℕ} (c : ℂ) (f : MultiBargmannFockSpace α d) :
    (c • f).toLp = c • f.toLp := rfl

/-- The embedding `toLp` preserves the `L²` inner product. -/
@[simp] theorem inner_toLp {α : ℝ} {d : ℕ} (f g : MultiBargmannFockSpace α d) :
    ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := rfl

/-- Construct an element of `MultiBargmannFockSpace α d` from an entire `L²(μ_{α, d})` function. -/
def ofEntire {α : ℝ} {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianPiMeasure α d)) : MultiBargmannFockSpace α d :=
  ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩

/-- Definitional equation for `MultiBargmannFockSpace.ofEntire`. -/
theorem ofEntire_def {α : ℝ} {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianPiMeasure α d)) :
    ofEntire hf hm = ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩ := rfl

/-- `FunLike` coercion of `MultiBargmannFockSpace α d` to an entire representative on
`Fin d → ℂ` (unique when `α > 0`). -/
instance instFunLike (α : ℝ) (d : ℕ) :
    FunLike (MultiBargmannFockSpace α d) (Fin d → ℂ) ℂ where
  coe f := (f : ↥(multiBargmannFockSubmodule α d)).property.choose
  coe_injective f g hfg := toLp_injective <| Lp.ext <| by
    filter_upwards [(f : ↥(multiBargmannFockSubmodule α d)).property.choose_spec.2,
      (g : ↥(multiBargmannFockSubmodule α d)).property.choose_spec.2] with z hf hg
    have hz : (f : ↥(multiBargmannFockSubmodule α d)).property.choose z =
      (g : ↥(multiBargmannFockSubmodule α d)).property.choose z := congrFun hfg z
    dsimp only [toLp]; rw [hf, hg, hz]

section FunLikeAPI

variable {α : ℝ} {d : ℕ}

/-- Extensionality for `MultiBargmannFockSpace α d` via pointwise evaluation. -/
@[ext] theorem ext {f g : MultiBargmannFockSpace α d} (h : ∀ z, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Every element of `MultiBargmannFockSpace α d` coerces to an entire function on `Fin d → ℂ`. -/
@[fun_prop] theorem differentiable (f : MultiBargmannFockSpace α d) :
    Differentiable ℂ (f : (Fin d → ℂ) → ℂ) :=
  (f : ↥(multiBargmannFockSubmodule α d)).property.choose_spec.1

/-- Every element of `MultiBargmannFockSpace α d` coerces to a continuous function. -/
@[fun_prop] theorem continuous (f : MultiBargmannFockSpace α d) :
    Continuous (f : (Fin d → ℂ) → ℂ) := (differentiable f).continuous

/-- `(f : (Fin d → ℂ) → ℂ)` agrees `gaussianPiMeasure α d`-almost everywhere with `f.toLp`. -/
theorem coeFn_ae_eq (f : MultiBargmannFockSpace α d) :
    f.toLp =ᵐ[gaussianPiMeasure α d] (f : (Fin d → ℂ) → ℂ) :=
  (f : ↥(multiBargmannFockSubmodule α d)).property.choose_spec.2

/-- Every `f : MultiBargmannFockSpace α d` satisfies `MemLp f 2 (gaussianPiMeasure α d)`. -/
theorem memLp (f : MultiBargmannFockSpace α d) :
    MemLp (f : (Fin d → ℂ) → ℂ) 2 (gaussianPiMeasure α d) :=
  (Lp.memLp f.toLp).ae_eq (coeFn_ae_eq f)

/-- Squared norm of `f : MultiBargmannFockSpace α d` as an integral against
`gaussianPiMeasure α d`. -/
theorem norm_sq_eq_integral (f : MultiBargmannFockSpace α d) :
    ‖f‖ ^ 2 = ∫ z : Fin d → ℂ, ‖f z‖ ^ 2 ∂gaussianPiMeasure α d := by
  rw [← norm_toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f.toLp f.toLp)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f] with z hz
  change RCLike.re ⟪(f.toLp : (Fin d → ℂ) → ℂ) z, (f.toLp : (Fin d → ℂ) → ℂ) z⟫_ℂ = ‖f z‖ ^ 2
  rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Integrability of `z ↦ ‖f z‖ ^ 2` against `gaussianPiMeasure α d`. -/
theorem integrable_norm_sq (f : MultiBargmannFockSpace α d) :
    Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (gaussianPiMeasure α d) :=
  (memLp_two_iff_integrable_sq_norm (continuous f).aestronglyMeasurable).mp (memLp f)

/-- Integrability of `z ↦ conj (f z) * g z` against `gaussianPiMeasure α d`. -/
theorem integrable_conj_mul (f g : MultiBargmannFockSpace α d) :
    Integrable (fun z : Fin d → ℂ ↦ conj (f z) * g z) (gaussianPiMeasure α d) := by
  refine (L2.integrable_inner (𝕜 := ℂ) f.toLp g.toLp).congr ?_
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg
  change ⟪(f.toLp : (Fin d → ℂ) → ℂ) z, (g.toLp : (Fin d → ℂ) → ℂ) z⟫_ℂ = conj (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

/-- Inner product on `MultiBargmannFockSpace α d` as an integral against
`gaussianPiMeasure α d`. -/
theorem inner_eq_integral (f g : MultiBargmannFockSpace α d) :
    ⟪f, g⟫_ℂ = ∫ z : Fin d → ℂ, conj (f z) * g z ∂gaussianPiMeasure α d := by
  rw [← inner_toLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg
  change ⟪(f.toLp : (Fin d → ℂ) → ℂ) z, (g.toLp : (Fin d → ℂ) → ℂ) z⟫_ℂ = conj (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

section PosAlpha

variable [Fact (0 < α)]

/-- Any entire function almost everywhere equal to `f.toLp` agrees with `f` everywhere on
`Fin d → ℂ`. -/
theorem eq_of_ae_eq (f : MultiBargmannFockSpace α d) {g : (Fin d → ℂ) → ℂ}
    (hg : Differentiable ℂ g) (hu : f.toLp =ᵐ[gaussianPiMeasure α d] g) :
    (f : (Fin d → ℂ) → ℂ) = g :=
  Measure.eq_of_ae_eq ((coeFn_ae_eq f).symm.trans hu) (continuous f) hg.continuous

/-- Pointwise evaluation of `MultiBargmannFockSpace.ofEntire hf hm` agrees with `f`. -/
@[simp, grind =] theorem ofEntire_apply {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianPiMeasure α d)) (z : Fin d → ℂ) : ofEntire hf hm z = f z :=
  congrFun (eq_of_ae_eq (ofEntire hf hm) hf hm.coeFn_toLp) z

/-- Function coercion of `MultiBargmannFockSpace.ofEntire hf hm` equals `f`. -/
@[simp] theorem coe_ofEntire {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianPiMeasure α d)) :
    ((ofEntire hf hm : MultiBargmannFockSpace α d) : (Fin d → ℂ) → ℂ) = f :=
  funext (ofEntire_apply hf hm)

/-- Evaluation of `0 : MultiBargmannFockSpace α d` vanishes identically. -/
@[simp] theorem zero_apply (z : Fin d → ℂ) : (0 : MultiBargmannFockSpace α d) z = 0 :=
  congrFun (eq_of_ae_eq 0 (differentiable_const 0)
    (show (0 : MultiBargmannFockSpace α d).toLp =ᵐ[gaussianPiMeasure α d] fun _ ↦ (0 : ℂ) from
      Lp.coeFn_zero ℂ 2 _)) z

/-- Pointwise evaluation commutes with negation in `MultiBargmannFockSpace α d`. -/
@[simp] theorem neg_apply (f : MultiBargmannFockSpace α d) (z : Fin d → ℂ) : (-f) z = -f z :=
  congrFun (eq_of_ae_eq (-f) f.differentiable.neg ((Lp.coeFn_neg f.toLp).trans f.coeFn_ae_eq.neg)) z

/-- Pointwise evaluation commutes with addition in `MultiBargmannFockSpace α d`. -/
@[simp] theorem add_apply (f g : MultiBargmannFockSpace α d) (z : Fin d → ℂ) :
    (f + g) z = f z + g z :=
  congrFun (eq_of_ae_eq (f + g) (f.differentiable.add g.differentiable)
    ((Lp.coeFn_add f.toLp g.toLp).trans (f.coeFn_ae_eq.add g.coeFn_ae_eq))) z

/-- Pointwise evaluation commutes with subtraction in `MultiBargmannFockSpace α d`. -/
@[simp] theorem sub_apply (f g : MultiBargmannFockSpace α d) (z : Fin d → ℂ) :
    (f - g) z = f z - g z :=
  congrFun (eq_of_ae_eq (f - g) (f.differentiable.sub g.differentiable)
    ((Lp.coeFn_sub f.toLp g.toLp).trans (f.coeFn_ae_eq.sub g.coeFn_ae_eq))) z

/-- Pointwise evaluation commutes with complex scalar multiplication. -/
@[simp] theorem smul_apply (c : ℂ) (f : MultiBargmannFockSpace α d) (z : Fin d → ℂ) :
    (c • f) z = c * f z :=
  congrFun (eq_of_ae_eq (c • f) (f.differentiable.const_smul c)
    ((Lp.coeFn_smul c f.toLp).trans (f.coeFn_ae_eq.const_smul c))) z

/-- `MultiBargmannFockSpace α d` is nontrivial when `α > 0`. -/
instance instNontrivial : Nontrivial (MultiBargmannFockSpace α d) :=
  ⟨ofEntire (differentiable_const 1) (memLp_const 1), 0, fun h ↦ by
    simpa using congrArg (fun g : MultiBargmannFockSpace α d ↦ g 0) h⟩

end PosAlpha

end FunLikeAPI

end MultiBargmannFockSpace

/-- `multiBargmannFockSubmodule α d` admits an orthogonal projection when `α > 0`. -/
instance instHasOrthogonalProjectionMultiBargmannFockSubmodule (α : ℝ) [hα : Fact (0 < α)]
    (d : ℕ) : (multiBargmannFockSubmodule α d).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _
    (multiBargmannFockSubmodule α d)
    (isClosed_multiBargmannFockSubmodule hα.out d).completeSpace_coe

/-- The orthogonal projection `Π_{α, d} : L²(ℂ^d, μ_{α, d}) →L[ℂ] 𝓕_α²(ℂ^d)`. -/
def multiBargmannFockProjection (α : ℝ) [Fact (0 < α)] (d : ℕ) :
    Lp ℂ 2 (gaussianPiMeasure α d) →L[ℂ] MultiBargmannFockSpace α d :=
  (multiBargmannFockSubmodule α d).orthogonalProjectionOnto

section ProjectionAPI

variable {α : ℝ} [Fact (0 < α)] {d : ℕ}

/-- Definitional equation for `Complex.multiBargmannFockProjection`. -/
theorem multiBargmannFockProjection_def :
    multiBargmannFockProjection α d = (multiBargmannFockSubmodule α d).orthogonalProjectionOnto :=
  rfl

/-- Orthogonal projection adjointness on the right:
`⟪v, multiBargmannFockProjection α d u⟫_ℂ = ⟪v.toLp, u⟫_ℂ`. -/
theorem inner_multiBargmannFockProjection_right (v : MultiBargmannFockSpace α d)
    (u : Lp ℂ 2 (gaussianPiMeasure α d)) :
    ⟪v, multiBargmannFockProjection α d u⟫_ℂ = ⟪v.toLp, u⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v u

/-- `multiBargmannFockProjection α d` fixes every element in `multiBargmannFockSubmodule α d`. -/
theorem multiBargmannFockProjection_of_mem {u : Lp ℂ 2 (gaussianPiMeasure α d)}
    (hu : u ∈ multiBargmannFockSubmodule α d) :
    multiBargmannFockProjection α d u = (⟨u, hu⟩ : MultiBargmannFockSpace α d) :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩

/-- `multiBargmannFockProjection α d` fixes `v.toLp` for every `v : MultiBargmannFockSpace α d`. -/
@[simp] theorem multiBargmannFockProjection_toLp (v : MultiBargmannFockSpace α d) :
    multiBargmannFockProjection α d v.toLp = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

/-- Pythagorean decomposition of the `L²` norm with respect to
`multiBargmannFockProjection α d`. -/
theorem norm_sq_eq_norm_projection_sq_add_norm_sub_projection_sq
    (u : Lp ℂ 2 (gaussianPiMeasure α d)) :
    ‖u‖ ^ 2 = ‖multiBargmannFockProjection α d u‖ ^ 2 +
      ‖u - (multiBargmannFockProjection α d u).toLp‖ ^ 2 := by
  have horth : ⟪(multiBargmannFockProjection α d u).toLp,
      u - (multiBargmannFockProjection α d u).toLp⟫_ℂ = 0 := by
    rw [inner_sub_right, ← inner_multiBargmannFockProjection_right,
      MultiBargmannFockSpace.inner_toLp, sub_self]
  have hsum : (multiBargmannFockProjection α d u).toLp +
      (u - (multiBargmannFockProjection α d u).toLp) = u := add_sub_cancel _ _
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simpa only [sq, hsum, MultiBargmannFockSpace.norm_toLp] using hpyth

end ProjectionAPI

/-! ### 3. Orthonormal Monomial Hilbert Basis, Parseval Identity, and Exponential-Type Bound -/

/-- Normalized multivariate Bargmann–Fock monomial
`e_β(z) = √(α ^ |β| / β!) * ∏ j, z j ^ β j` in `MultiBargmannFockSpace α d`. -/
def multiFockMonomial (α : ℝ) [hα : Fact (0 < α)] (d : ℕ) (β : Fin d → ℕ) :
    MultiBargmannFockSpace α d :=
  MultiBargmannFockSpace.ofEntire
    (f := fun z : Fin d → ℂ ↦
      ((Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) * ∏ j, z j ^ β j)
    (by fun_prop) ((memLp_monomial_gaussianPiMeasure hα.out β).const_mul _)

section MonomialAPI

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `Complex.multiFockMonomial`. -/
theorem multiFockMonomial_def {d : ℕ} (β : Fin d → ℕ) :
    multiFockMonomial α d β = MultiBargmannFockSpace.ofEntire
      (f := fun z : Fin d → ℂ ↦
        ((Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) * ∏ j, z j ^ β j)
      (by fun_prop) ((memLp_monomial_gaussianPiMeasure hα.out β).const_mul _) := rfl

/-- Pointwise evaluation `multiFockMonomial α d β z = √(α ^ |β| / β!) * ∏ j, z j ^ β j`. -/
@[simp, grind =] theorem multiFockMonomial_apply {d : ℕ} (β : Fin d → ℕ) (z : Fin d → ℂ) :
    multiFockMonomial α d β z =
      ((Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) * ∏ j, z j ^ β j := by
  rw [multiFockMonomial_def, MultiBargmannFockSpace.ofEntire_apply]

/-- The normalized monomials `multiFockMonomial α d` form an orthonormal family in
`MultiBargmannFockSpace α d`. -/
theorem orthonormal_multiFockMonomial {d : ℕ} : Orthonormal ℂ (multiFockMonomial α d) := by
  have hpos : 0 < α := hα.out
  refine orthonormal_iff_ite.mpr fun β γ ↦ ?_
  rw [MultiBargmannFockSpace.inner_eq_integral]
  have heq : (fun z : Fin d → ℂ ↦ conj (multiFockMonomial α d β z) * multiFockMonomial α d γ z) =
      fun z : Fin d → ℂ ↦
        (((Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) *
          Real.sqrt (α ^ (∑ j, γ j) / (∏ j, (γ j).factorial : ℝ))) : ℝ) : ℂ) *
        ((∏ j, conj (z j) ^ β j) * (∏ j, z j ^ γ j)) := by
    ext z; simp only [multiFockMonomial_apply, map_mul, Complex.conj_ofReal, map_prod, map_pow,
      Complex.ofReal_mul]; ring
  rw [heq, integral_const_mul, integral_conj_monomial_mul_monomial_gaussianPiMeasure hpos β γ]
  by_cases hβγ : β = γ
  · subst hβγ; simp only [↓reduceIte]
    have hfac_pos : (0 : ℝ) < (∏ j, (β j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Real.mul_self_sqrt (by positivity)]
    have hfacC : (∏ j, ((β j).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcast : ((∏ j, (β j).factorial : ℝ) : ℂ) = (∏ j, (β j).factorial : ℂ) := by
      push_cast; rfl
    rw [Complex.ofReal_div, Complex.ofReal_pow, hcast]
    field_simp [hpos.ne', hfacC]
  · simp [hβγ]

private lemma torusIntegrable_cauchy_entire {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (c : Fin n → ℂ) (γ : Fin n → ℕ) :
    TorusIntegrable (fun ζ : Fin n → ℂ ↦ (∏ j, (ζ j - c j) ^ (γ j + 1))⁻¹ • f ζ)
      c (fun _ ↦ 1) := by
  have hne : ∀ θ : Fin n → ℝ, (∏ j, (torusMap c (fun _ ↦ 1) θ j - c j) ^ (γ j + 1)) ≠ 0 :=
    fun θ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simp [torusMap, Complex.exp_ne_zero]
  have hmap : Continuous (torusMap c (fun _ ↦ 1)) :=
    continuous_pi fun j ↦ by unfold torusMap; fun_prop
  have hprod : Continuous (fun θ : Fin n → ℝ ↦
      ∏ j, (torusMap c (fun _ ↦ 1) θ j - c j) ^ (γ j + 1)) := by fun_prop
  have hcont : Continuous (fun θ : Fin n → ℝ ↦
      (∏ j, (torusMap c (fun _ ↦ 1) θ j - c j) ^ (γ j + 1))⁻¹ • f (torusMap c (fun _ ↦ 1) θ)) :=
    (Continuous.inv₀ hprod hne).smul (hf.continuous.comp hmap)
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc

private lemma holomorphicTaylorCoeff_piSingle_zero {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (w' : Fin n → ℂ) (k : ℕ) :
    holomorphicTaylorCoeff f (Fin.cons (α := fun _ ↦ ℂ) 0 w') (Pi.single 0 k) =
      (k.factorial : ℂ)⁻¹ *
        iteratedDeriv k (fun w₀ : ℂ ↦ f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')) 0 := by
  let c : Fin (n + 1) → ℂ := Fin.cons (α := fun _ ↦ ℂ) 0 w'
  rw [holomorphicTaylorCoeff_eq_cauchyPowerCoeff isOpen_univ hf.differentiableOn
    (fun _ ↦ zero_lt_one) (subset_univ _) (Pi.single 0 k), cauchyPowerCoeff_def,
    torusIntegral_succ (torusIntegrable_cauchy_entire hf c (Pi.single 0 k))]
  have hc0 : c 0 = 0 := Fin.cons_zero (α := fun _ ↦ ℂ) 0 w'
  have hctail : c ∘ Fin.succ = w' := by ext j; exact Fin.cons_succ (α := fun _ ↦ ℂ) 0 w' j
  rw [hc0, hctail]
  have hinner : ∀ x : ℂ, (2 * π * I : ℂ)⁻¹ ^ n •
      (∯ y in T(w', (fun _ : Fin (n + 1) ↦ (1 : ℝ)) ∘ Fin.succ),
        (∏ j : Fin (n + 1),
          (Fin.cons (α := fun _ ↦ ℂ) x y j - c j) ^ (Pi.single 0 k j + 1))⁻¹ •
          f (Fin.cons (α := fun _ ↦ ℂ) x y)) =
      ((x - 0) ^ (k + 1))⁻¹ • f (Fin.cons (α := fun _ ↦ ℂ) x w') := fun x ↦ by
    have hsplit : ∀ y : Fin n → ℂ,
        (∏ j : Fin (n + 1),
          (Fin.cons (α := fun _ ↦ ℂ) x y j - c j) ^ (Pi.single 0 k j + 1))⁻¹ •
          f (Fin.cons (α := fun _ ↦ ℂ) x y) =
        ((x - 0) ^ (k + 1))⁻¹ •
          ((∏ j : Fin n, (y j - w' j) ^ (0 + 1))⁻¹ • f (Fin.cons (α := fun _ ↦ ℂ) x y)) :=
      fun y ↦ by rw [Fin.prod_univ_succ, mul_inv, smul_smul]; simp [c]
    have hrad : (fun _ : Fin (n + 1) ↦ (1 : ℝ)) ∘ Fin.succ = fun _ : Fin n ↦ (1 : ℝ) := rfl
    simp_rw [hsplit, hrad, torusIntegral_smul, smul_comm ((2 * π * I : ℂ)⁻¹ ^ n)]
    congr 1
    have hc := (holomorphicTaylorCoeff_eq_cauchyPowerCoeff (c := w') (R := fun _ ↦ 1)
      isOpen_univ (differentiable_cons_right hf x).differentiableOn (fun _ ↦ zero_lt_one)
      (subset_univ _) 0).symm
    rw [holomorphicTaylorCoeff_zero, cauchyPowerCoeff_def] at hc
    simpa only [Pi.zero_apply] using hc
  rw [pow_succ', mul_smul, ← circleIntegral.integral_smul]
  simp_rw [hinner]
  have hc1 := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul (c := (0 : ℂ)) (R := 1)
    zero_lt_one k (differentiable_cons_left hf w').differentiableOn.diffContOnCl
  simp only [one_div] at hc1
  rw [smul_eq_mul, hc1, smul_eq_mul]
  field_simp [two_pi_I_ne_zero]

private lemma differentiable_cons_zero (n : ℕ) :
    Differentiable ℂ (fun w' : Fin n → ℂ ↦ (Fin.cons (α := fun _ ↦ ℂ) 0 w' : Fin (n + 1) → ℂ)) :=
  differentiable_pi.mpr fun j ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact differentiable_const 0
    · exact differentiable_apply i

private lemma holomorphicTaylorCoeff_cons_slice {n : ℕ} {f : (Fin (n + 1) → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (β : Fin (n + 1) → ℕ) :
    holomorphicTaylorCoeff
      (fun w' : Fin n → ℂ ↦
        holomorphicTaylorCoeff f (Fin.cons (α := fun _ ↦ ℂ) 0 w') (Pi.single 0 (β 0)))
      0 (fun j ↦ β j.succ) = holomorphicTaylorCoeff f 0 β := by
  let g : (Fin n → ℂ) → ℂ := fun w' ↦
    holomorphicTaylorCoeff f (Fin.cons (α := fun _ ↦ ℂ) 0 w') (Pi.single 0 (β 0))
  have hg : Differentiable ℂ g :=
    (differentiableOn_univ.mp
      (differentiableOn_holomorphicTaylorCoeff isOpen_univ hf.differentiableOn
        (Pi.single 0 (β 0)))).comp (differentiable_cons_zero n)
  rw [holomorphicTaylorCoeff_eq_cauchyPowerCoeff isOpen_univ hg.differentiableOn
      (fun _ ↦ zero_lt_one) (subset_univ _) (fun j ↦ β j.succ),
    holomorphicTaylorCoeff_eq_cauchyPowerCoeff isOpen_univ hf.differentiableOn
      (fun _ ↦ zero_lt_one) (subset_univ _) β,
    cauchyPowerCoeff_def, cauchyPowerCoeff_def]
  simp only [Pi.zero_apply]
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm _
  have heπ : e ⁻¹' Icc (0 : Fin (n + 1) → ℝ) (fun _ ↦ 2 * π) =
      Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * π) :=
    ((Fin.insertNthOrderIso (fun _ : Fin (n + 1) ↦ ℝ) 0).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      (∏ i : Fin (n + 1), (1 : ℝ) * Complex.exp (e p i * I) * I : ℂ) •
        ((∏ j : Fin (n + 1), (torusMap 0 (fun _ ↦ 1) (e p) j - 0) ^ (β j + 1))⁻¹ •
          f (torusMap 0 (fun _ ↦ 1) (e p))))
      ((volume.restrict (Icc (0 : ℝ) (2 * π))).prod
        (volume.restrict (Icc (0 : Fin n → ℝ) (fun _ ↦ 2 * π)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← heπ]
    exact (hem.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (torusIntegrable_cauchy_entire hf 0 β).function_integrable
  have htor : (∯ ζ in T(0, fun _ ↦ 1), (∏ j, (ζ j - 0) ^ (β j + 1))⁻¹ • f ζ) =
      (2 * π * I : ℂ) • ∯ ζ' in T(0, fun _ ↦ 1),
        (∏ j : Fin n, (ζ' j - 0) ^ (β j.succ + 1))⁻¹ • g ζ' := by
    rw [torusIntegral, ← hem.map_eq, setIntegral_map_equiv, heπ, Measure.volume_eq_prod,
      ← Measure.prod_restrict, integral_prod_symm _ hint_prod, torusIntegral, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Icc fun Θ _ ↦ ?_
    have hmap : ∀ θ : ℝ, torusMap 0 (fun _ ↦ 1) (e (θ, Θ)) =
        Fin.cons (α := fun _ ↦ ℂ) (circleMap 0 1 θ) (torusMap 0 (fun _ ↦ 1) Θ) := fun θ ↦ by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j <;>
        simp [e, torusMap, circleMap, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hterm : ∀ θ : ℝ,
        (∏ i : Fin (n + 1), (1 : ℝ) * Complex.exp (e (θ, Θ) i * I) * I : ℂ) •
          ((∏ j : Fin (n + 1), (torusMap 0 (fun _ ↦ 1) (e (θ, Θ)) j - 0) ^ (β j + 1))⁻¹ •
            f (torusMap 0 (fun _ ↦ 1) (e (θ, Θ)))) =
        ((∏ i : Fin n, (1 : ℝ) * Complex.exp (Θ i * I) * I : ℂ) *
          (∏ j : Fin n, (torusMap 0 (fun _ ↦ 1) Θ j - 0) ^ (β j.succ + 1))⁻¹) •
        (deriv (circleMap 0 1) θ •
          ((circleMap 0 1 θ - 0) ^ (β 0 + 1))⁻¹ •
            f (Fin.cons (α := fun _ ↦ ℂ) (circleMap 0 1 θ) (torusMap 0 (fun _ ↦ 1) Θ))) :=
      fun θ ↦ by
        rw [hmap θ, Fin.prod_univ_succ, Fin.prod_univ_succ, mul_inv]
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
          Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, deriv_circleMap, circleMap_zero,
          smul_eq_mul]
        ring
    simp_rw [hterm, integral_smul]
    rw [← circleIntegral_def_Icc
      (f := fun w : ℂ ↦ ((w - 0) ^ (β 0 + 1))⁻¹ •
        f (Fin.cons (α := fun _ ↦ ℂ) w (torusMap 0 (fun _ ↦ 1) Θ))) 0 1]
    have hc := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul (c := (0 : ℂ)) (R := 1)
      zero_lt_one (β 0)
      (differentiable_cons_left hf (torusMap 0 (fun _ ↦ 1) Θ)).differentiableOn.diffContOnCl
    simp only [one_div] at hc
    rw [hc, ← mul_smul, ← mul_smul]
    simp only [g, holomorphicTaylorCoeff_piSingle_zero hf (torusMap 0 (fun _ ↦ 1) Θ) (β 0),
      smul_eq_mul]
    have hfac : ((β 0).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
    simp_rw [mul_comm _ I]
    ring
  rw [htor, pow_succ', smul_smul]
  congr 1
  field_simp [two_pi_I_ne_zero]

private lemma slice_fock_moment_and_bound (k : ℕ) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h)
    (hint : Integrable (fun w : ℂ ↦ ‖h w‖ ^ 2) (gaussianPlanarMeasure α)) :
    (∫ w : ℂ, conj w ^ k * h w ∂gaussianPlanarMeasure α) =
        iteratedDeriv k h 0 / (α : ℂ) ^ k ∧
      ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k h 0‖ ^ 2 ≤
        (α ^ k / (k.factorial : ℝ)) * ∫ w : ℂ, ‖h w‖ ^ 2 ∂gaussianPlanarMeasure α := by
  have hpos : 0 < α := hα.out
  have hmem : MemLp h 2 (gaussianPlanarMeasure α) :=
    (memLp_two_iff_integrable_sq_norm hh.continuous.aestronglyMeasurable).mpr hint
  let F : BargmannFockSpace α := BargmannFockSpace.ofEntire hh hmem
  have hF_coe : (F : ℂ → ℂ) = h := BargmannFockSpace.coe_ofEntire hh hmem
  have hfacR : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  constructor
  · have h1 := F.inner_fockMonomial_left k
    rw [BargmannFockSpace.inner_eq_integral] at h1
    have hpull : (∫ w : ℂ, conj (fockMonomial α k w) * F w ∂gaussianPlanarMeasure α) =
        ((Real.sqrt (α ^ k / k.factorial) : ℝ) : ℂ) *
          ∫ w : ℂ, conj w ^ k * h w ∂gaussianPlanarMeasure α := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp only [fockMonomial_apply, hF_coe, map_mul, Complex.conj_ofReal, map_pow]; ring
    rw [hpull, hF_coe] at h1
    have hsqrtC : ((Real.sqrt (α ^ k / k.factorial) : ℝ) : ℂ) *
        ((Real.sqrt (α ^ k * k.factorial) : ℝ) : ℂ) = (α : ℂ) ^ k := by
      exact_mod_cast (by
        rw [← Real.sqrt_mul (by positivity),
          show α ^ k / (k.factorial : ℝ) * (α ^ k * k.factorial) = (α ^ k) ^ 2 by
            field_simp [hfacR],
          Real.sqrt_sq (by positivity)] :
        Real.sqrt (α ^ k / k.factorial) * Real.sqrt (α ^ k * k.factorial) = α ^ k)
    have hne : ((Real.sqrt (α ^ k * k.factorial) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul : (α : ℂ) ^ k * ∫ w : ℂ, conj w ^ k * h w ∂gaussianPlanarMeasure α =
        iteratedDeriv k h 0 := by
      calc (α : ℂ) ^ k * ∫ w : ℂ, conj w ^ k * h w ∂gaussianPlanarMeasure α
          = ((Real.sqrt (α ^ k * k.factorial) : ℝ) : ℂ) *
              (((Real.sqrt (α ^ k / k.factorial) : ℝ) : ℂ) *
                ∫ w : ℂ, conj w ^ k * h w ∂gaussianPlanarMeasure α) := by
              rw [← mul_assoc, mul_comm _ (((Real.sqrt (α ^ k / _) : ℝ) : ℂ)), hsqrtC]
        _ = iteratedDeriv k h 0 := by rw [h1, mul_div_cancel₀ _ hne]
    rw [← hmul, mul_div_cancel_left₀ _ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hpos.ne'))]
  · have hparseval := le_hasSum F.hasSum_taylor_norm_sq k fun _ _ ↦ by positivity
    rw [F.norm_sq_eq_integral, hF_coe] at hparseval
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    have hstep : ‖iteratedDeriv k h 0‖ ^ 2 ≤
        (α ^ k * (k.factorial : ℝ)) * ∫ w : ℂ, ‖h w‖ ^ 2 ∂gaussianPlanarMeasure α := by
      rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hparseval
    calc ((k.factorial : ℝ) ^ 2)⁻¹ * ‖iteratedDeriv k h 0‖ ^ 2
        ≤ ((k.factorial : ℝ) ^ 2)⁻¹ * ((α ^ k * (k.factorial : ℝ)) *
            ∫ w : ℂ, ‖h w‖ ^ 2 ∂gaussianPlanarMeasure α) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (α ^ k / (k.factorial : ℝ)) * ∫ w : ℂ, ‖h w‖ ^ 2 ∂gaussianPlanarMeasure α := by
          field_simp [hfacR]

/-- Unnormalized pairing of a conjugate monomial with an element of `MultiBargmannFockSpace α d`:
`∫ (∏ j, conj (z j) ^ β j) * f z dμ_{α, d}(z) = β! * holomorphicTaylorCoeff f 0 β / α ^ |β|`. -/
theorem integral_conj_monomial_mul_fock_eq :
    ∀ {d : ℕ} (β : Fin d → ℕ) (f : MultiBargmannFockSpace α d),
      (∫ z : Fin d → ℂ, (∏ j, conj (z j) ^ β j) * f z ∂gaussianPiMeasure α d) =
        (∏ j, (β j).factorial : ℂ) * holomorphicTaylorCoeff (f : (Fin d → ℂ) → ℂ) 0 β /
          (α : ℂ) ^ (∑ j, β j)
  | 0, β, f => by
      have hβ : β = 0 := Subsingleton.elim β 0; subst hβ
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.sum_empty, pow_zero,
        div_one, holomorphicTaylorCoeff_zero, gaussianPiMeasure_def,
        Measure.pi_of_empty (fun _ : Fin 0 ↦ gaussianPlanarMeasure α) 0, integral_dirac]
  | d + 1, β, f => by
      have hpos : 0 < α := hα.out
      let g : (Fin d → ℂ) → ℂ := fun w' ↦
        holomorphicTaylorCoeff (f : (Fin (d + 1) → ℂ) → ℂ)
          (Fin.cons (α := fun _ ↦ ℂ) 0 w') (Pi.single 0 (β 0))
      have hg_diff : Differentiable ℂ g :=
        (differentiableOn_univ.mp
          (differentiableOn_holomorphicTaylorCoeff isOpen_univ
            f.differentiable.differentiableOn (Pi.single 0 (β 0)))).comp
          (differentiable_cons_zero d)
      let e : ℂ × (Fin d → ℂ) ≃ᵐ (Fin (d + 1) → ℂ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm
      have hem : MeasurePreserving e
          ((gaussianPlanarMeasure α).prod (gaussianPiMeasure α d))
          (gaussianPiMeasure α (d + 1)) := by
        simpa only [gaussianPiMeasure_def] using
          (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ gaussianPlanarMeasure α) 0).symm
      have hnorm_prod : Integrable (fun p : ℂ × (Fin d → ℂ) ↦
          ‖f (Fin.cons (α := fun _ ↦ ℂ) p.1 p.2)‖ ^ 2)
          ((gaussianPlanarMeasure α).prod (gaussianPiMeasure α d)) := by
        have h := (hem.integrable_comp_emb e.measurableEmbedding).mpr f.integrable_norm_sq
        simpa only [Function.comp_def, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_zero, Fin.consEquiv_apply] using h
      have hslice_eq : ∀ᵐ w' ∂gaussianPiMeasure α d,
          (∫ w₀ : ℂ, conj w₀ ^ β 0 * f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')
              ∂gaussianPlanarMeasure α) =
            ((β 0).factorial : ℂ) / (α : ℂ) ^ (β 0) * g w' ∧
          ‖g w'‖ ^ 2 ≤ (α ^ (β 0) / ((β 0).factorial : ℝ)) *
            ∫ w₀ : ℂ, ‖f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')‖ ^ 2 ∂gaussianPlanarMeasure α := by
        filter_upwards [hnorm_prod.prod_left_ae] with w' hw'
        have h1d := slice_fock_moment_and_bound (β 0)
          (differentiable_cons_left f.differentiable w') hw'
        have hg_val : g w' = ((β 0).factorial : ℂ)⁻¹ *
            iteratedDeriv (β 0) (fun w₀ : ℂ ↦ f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')) 0 :=
          holomorphicTaylorCoeff_piSingle_zero f.differentiable w' (β 0)
        have hfacC : ((β 0).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        refine ⟨?_, by rw [hg_val]; exact h1d.2⟩
        rw [h1d.1, hg_val]; field_simp [hfacC]
      have hg_memLp : MemLp g 2 (gaussianPiMeasure α d) := by
        rw [memLp_two_iff_integrable_sq_norm hg_diff.continuous.aestronglyMeasurable]
        refine (hnorm_prod.integral_prod_right.const_mul
          (α ^ (β 0) / ((β 0).factorial : ℝ))).mono'
          (hg_diff.continuous.norm.aestronglyMeasurable.pow 2) ?_
        filter_upwards [hslice_eq] with w' hw'
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hw'.2
      let G : MultiBargmannFockSpace α d := MultiBargmannFockSpace.ofEntire hg_diff hg_memLp
      let mon : MultiBargmannFockSpace α (d + 1) :=
        MultiBargmannFockSpace.ofEntire (by fun_prop) (memLp_monomial_gaussianPiMeasure hpos β)
      have hint_prod : Integrable (fun p : ℂ × (Fin d → ℂ) ↦
          (conj p.1 ^ β 0 * ∏ j : Fin d, conj (p.2 j) ^ β j.succ) *
            f (Fin.cons (α := fun _ ↦ ℂ) p.1 p.2))
          ((gaussianPlanarMeasure α).prod (gaussianPiMeasure α d)) := by
        have hint_mon : Integrable (fun z : Fin (d + 1) → ℂ ↦ (∏ j, conj (z j) ^ β j) * f z)
            (gaussianPiMeasure α (d + 1)) := by
          simpa [mon, map_prod, map_pow] using mon.integrable_conj_mul f
        simpa only [Function.comp_def, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_zero, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ] using (hem.integrable_comp_emb e.measurableEmbedding).mpr hint_mon
      have hfubini : (∫ z : Fin (d + 1) → ℂ, (∏ j, conj (z j) ^ β j) * f z
            ∂gaussianPiMeasure α (d + 1)) =
          ∫ w' : Fin d → ℂ, (∏ j : Fin d, conj (w' j) ^ β j.succ) *
            (∫ w₀ : ℂ, conj w₀ ^ β 0 * f (Fin.cons (α := fun _ ↦ ℂ) w₀ w')
              ∂gaussianPlanarMeasure α)
            ∂gaussianPiMeasure α d := by
        rw [← hem.integral_comp']
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
          Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [integral_prod_symm _ hint_prod]
        refine integral_congr_ae (ae_of_all _ fun w' ↦ ?_)
        dsimp only; rw [← integral_const_mul]; congr 1; ext w₀; ring
      have hstep : (∫ z : Fin (d + 1) → ℂ, (∏ j, conj (z j) ^ β j) * f z
            ∂gaussianPiMeasure α (d + 1)) =
          ((β 0).factorial : ℂ) / (α : ℂ) ^ (β 0) *
            ∫ w' : Fin d → ℂ, (∏ j : Fin d, conj (w' j) ^ β j.succ) * G w'
              ∂gaussianPiMeasure α d := by
        rw [hfubini, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hslice_eq] with w' hw'
        rw [hw'.1, MultiBargmannFockSpace.ofEntire_apply]; ring
      rw [hstep, integral_conj_monomial_mul_fock_eq (fun j ↦ β j.succ) G,
        MultiBargmannFockSpace.coe_ofEntire, holomorphicTaylorCoeff_cons_slice f.differentiable β,
        Fin.prod_univ_succ, Fin.sum_univ_succ, pow_add]
      ring

section MonomialAPI_d

variable {d : ℕ}

/-- Taylor coefficient formula for inner products with `multiFockMonomial α d β`:
`⟪multiFockMonomial α d β, f⟫_ℂ = (∏ j, (β j)!) * holomorphicTaylorCoeff f 0 β / √(α ^ |β| * β!)`.
-/
theorem MultiBargmannFockSpace.inner_multiFockMonomial_left (β : Fin d → ℕ)
    (f : MultiBargmannFockSpace α d) :
    ⟪multiFockMonomial α d β, f⟫_ℂ =
      (∏ j, (β j).factorial : ℂ) * holomorphicTaylorCoeff (f : (Fin d → ℂ) → ℂ) 0 β /
        ((Real.sqrt (α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) := by
  have hpos : 0 < α := hα.out
  have hfacR_pos : (0 : ℝ) < (∏ j, (β j).factorial : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hinner : ⟪multiFockMonomial α d β, f⟫_ℂ =
      ((Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) *
        ∫ z : Fin d → ℂ, (∏ j, conj (z j) ^ β j) * f z ∂gaussianPiMeasure α d := by
    rw [MultiBargmannFockSpace.inner_eq_integral, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [multiFockMonomial_apply, map_mul, Complex.conj_ofReal, map_prod, map_pow]; ring
  rw [hinner, integral_conj_monomial_mul_fock_eq β f]
  have hsqrtC :
      ((Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ) =
      (α : ℂ) ^ (∑ j, β j) := by
    exact_mod_cast (by
      rw [← Real.sqrt_mul (by positivity),
        show α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ) *
            (α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ)) =
          (α ^ (∑ j, β j)) ^ 2 by field_simp [hfacR_pos.ne'],
        Real.sqrt_sq (by positivity)] :
      Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) *
        Real.sqrt (α ^ (∑ j, β j) * (∏ j, (β j).factorial : ℝ)) = α ^ (∑ j, β j))
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'),
    mul_right_comm, hsqrtC,
    mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne'))]

/-- Triviality of the orthogonal complement of the span of `multiFockMonomial α d`. -/
theorem orthogonal_span_multiFockMonomial_eq_bot :
    (Submodule.span ℂ (Set.range (multiFockMonomial α d)))ᗮ = ⊥ := by
  have hpos : 0 < α := hα.out
  rw [Submodule.eq_bot_iff]; intro f hf
  have hcoeff : ∀ β : Fin d → ℕ, holomorphicTaylorCoeff (f : (Fin d → ℂ) → ℂ) 0 β = 0 := fun β ↦ by
    have horth : ⟪multiFockMonomial α d β, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨β, rfl⟩)
    rw [f.inner_multiFockMonomial_left β, div_eq_zero_iff] at horth
    have hfacR_pos : (0 : ℝ) < (∏ j, (β j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnum := horth.resolve_right
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    have hfacC : (∏ j, ((β j).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.mp hnum).resolve_left hfacC
  ext z; rw [MultiBargmannFockSpace.zero_apply]
  have htaylor := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
    isCompleteReinhardt_univ f.differentiable.differentiableOn (mem_univ z)
  simp only [hcoeff, smul_zero] at htaylor
  exact htaylor.unique hasSum_zero

/-- Uniqueness criterion for the orthogonal projection onto `MultiBargmannFockSpace α d`:
if `u` and `v` have the same inner products against all normalized monomials
`multiFockMonomial α d β`, then `multiBargmannFockProjection α d u = v`. -/
theorem multiBargmannFockProjection_eq_of_inner_monomial_eq
    {u : Lp ℂ 2 (gaussianPiMeasure α d)} {v : MultiBargmannFockSpace α d}
    (h : ∀ β : Fin d → ℕ, ⟪(multiFockMonomial α d β).toLp, u⟫_ℂ = ⟪multiFockMonomial α d β, v⟫_ℂ) :
    multiBargmannFockProjection α d u = v := by
  have horth : multiBargmannFockProjection α d u - v ∈
      (Submodule.span ℂ (Set.range (multiFockMonomial α d)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
    rintro _ ⟨β, rfl⟩
    rw [inner_sub_right, inner_multiBargmannFockProjection_right, h β, sub_self]
  rw [orthogonal_span_multiFockMonomial_eq_bot, Submodule.mem_bot, sub_eq_zero] at horth
  exact horth

end MonomialAPI_d

end MonomialAPI

/-- Orthonormal monomial `HilbertBasis` of `MultiBargmannFockSpace α d` (`α > 0`). -/
def multiFockMonomialBasis (α : ℝ) [Fact (0 < α)] (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℂ (MultiBargmannFockSpace α d) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_multiFockMonomial
    orthogonal_span_multiFockMonomial_eq_bot

/-- Coercion of `Complex.multiFockMonomialBasis α d` agrees with `Complex.multiFockMonomial α d`. -/
@[simp] theorem coe_multiFockMonomialBasis {α : ℝ} [Fact (0 < α)] {d : ℕ} :
    ⇑(multiFockMonomialBasis α d) = multiFockMonomial α d :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Holomorphic polynomials (the span of `multiFockMonomial α d`) are dense in
`MultiBargmannFockSpace α d` for `α > 0`. -/
theorem topologicalClosure_span_multiFockMonomial {α : ℝ} [Fact (0 < α)] (d : ℕ) :
    (Submodule.span ℂ (Set.range (multiFockMonomial α d))).topologicalClosure = ⊤ := by
  rw [← coe_multiFockMonomialBasis (α := α) (d := d)]
  exact (multiFockMonomialBasis α d).dense_span

/-- Parseval Taylor series identity on `MultiBargmannFockSpace α d`:
`∑_β (∏ j, (β j)!) * ‖holomorphicTaylorCoeff f 0 β‖ ^ 2 / α ^ |β| = ‖f‖ ^ 2`. -/
theorem MultiBargmannFockSpace.hasSum_holomorphicTaylorCoeff_norm_sq {α : ℝ} [hα : Fact (0 < α)]
    {d : ℕ} (f : MultiBargmannFockSpace α d) :
    HasSum (fun β : Fin d → ℕ ↦
        (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff (f : (Fin d → ℂ) → ℂ) 0 β‖ ^ 2 /
          α ^ (∑ j, β j))
      (‖f‖ ^ 2) := by
  have hpos : 0 < α := hα.out
  refine ((multiFockMonomialBasis α d).hasSum_norm_inner_sq f).congr_fun fun β ↦ ?_
  have hfac_pos : (0 : ℝ) < (∏ j, (β j).factorial : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcast : ‖(∏ j, ((β j).factorial : ℂ))‖ = (∏ j, (β j).factorial : ℝ) := by
    rw [norm_prod]; exact Finset.prod_congr rfl fun j _ ↦ Complex.norm_natCast _
  rw [congrFun coe_multiFockMonomialBasis β, f.inner_multiFockMonomial_left β, norm_div, norm_mul,
    hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp [hpos.ne', hfac_pos.ne']

/-! ### 4. Exponential-Type `L²` Embedding and Parseval Norm Bound -/

private lemma hasSum_exp_div_factorial (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma hasSum_prod_exp_div_factorial {d : ℕ} (a : Fin d → ℝ) :
    HasSum (fun β : Fin d → ℕ ↦ ∏ j, a j ^ β j / ((β j).factorial : ℝ))
      (Real.exp (∑ j, a j)) := by
  rw [Real.exp_sum]
  exact TauCeti.hasSum_prod_of_summable_norm (ι := Fin d) (β := ℕ) (R := ℝ)
    (f := fun j k ↦ a j ^ k / (k.factorial : ℝ)) (s := fun j ↦ Real.exp (a j))
    (fun j ↦ hasSum_exp_div_factorial (a j))
    (fun j ↦ NormedSpace.norm_expSeries_div_summable (𝔸 := ℝ) (a j))

/-- Pointwise exponential growth bound deduced from Taylor-coefficient bounds:
if `U : (Fin d → ℂ) → ℂ` is entire and `β! * ‖holomorphicTaylorCoeff U 0 β‖ ≤ M * r ^ |β|`
for all `β`, then `‖U z‖ ≤ M * exp (r * ∑ j, ‖z j‖)` for every `z : Fin d → ℂ`. -/
theorem norm_le_exp_of_holomorphicTaylorCoeff_bound {d : ℕ} {U : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) {M r : ℝ}
    (hcoeff : ∀ β : Fin d → ℕ,
      (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ≤ M * r ^ (∑ j, β j))
    (z : Fin d → ℂ) :
    ‖U z‖ ≤ M * Real.exp (r * ∑ j, ‖z j‖) := by
  have hsum_U := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
    isCompleteReinhardt_univ hU.differentiableOn (mem_univ z)
  have hmaj_sum : HasSum
      (fun β : Fin d → ℕ ↦ M * ∏ j, (r * ‖z j‖) ^ β j / ((β j).factorial : ℝ))
      (M * Real.exp (r * ∑ j, ‖z j‖)) := by
    rw [Finset.mul_sum]
    exact (hasSum_prod_exp_div_factorial (fun j ↦ r * ‖z j‖)).mul_left M
  have hle : ∀ β : Fin d → ℕ,
      ‖(∏ j, z j ^ β j) • holomorphicTaylorCoeff U 0 β‖ ≤
        M * ∏ j, (r * ‖z j‖) ^ β j / ((β j).factorial : ℝ) := fun β ↦ by
    have hfac_pos : (0 : ℝ) < (∏ j, (β j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hc : ‖holomorphicTaylorCoeff U 0 β‖ ≤
        M * r ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ) :=
      (le_div_iff₀' hfac_pos).mpr (hcoeff β)
    have hprod_eq : (∏ j, ‖z j‖ ^ β j) * (M * r ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) =
        M * ∏ j, (r * ‖z j‖) ^ β j / ((β j).factorial : ℝ) := by
      simp only [Finset.prod_div_distrib, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      ring
    calc ‖(∏ j, z j ^ β j) • holomorphicTaylorCoeff U 0 β‖
        = (∏ j, ‖z j‖ ^ β j) * ‖holomorphicTaylorCoeff U 0 β‖ := by
          rw [norm_smul, norm_prod]; simp only [norm_pow]
      _ ≤ (∏ j, ‖z j‖ ^ β j) * (M * r ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      _ = M * ∏ j, (r * ‖z j‖) ^ β j / ((β j).factorial : ℝ) := hprod_eq
  have hnorm_sum : Summable (fun β : Fin d → ℕ ↦
      ‖(∏ j, z j ^ β j) • holomorphicTaylorCoeff U 0 β‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj_sum.summable
  calc ‖U z‖ = ‖∑' β : Fin d → ℕ, (∏ j, z j ^ β j) • holomorphicTaylorCoeff U 0 β‖ := by
        rw [hsum_U.tsum_eq]
    _ ≤ ∑' β : Fin d → ℕ, ‖(∏ j, z j ^ β j) • holomorphicTaylorCoeff U 0 β‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ M * Real.exp (r * ∑ j, ‖z j‖) := by
        rw [← hmaj_sum.tsum_eq]
        exact hnorm_sum.tsum_le_tsum hle hmaj_sum.summable

private lemma integrable_exp_mul_norm_gaussianPlanarMeasure {α c : ℝ} (hα : 0 < α) :
    Integrable (fun w : ℂ ↦ Real.exp (c * ‖w‖)) (gaussianPlanarMeasure α) := by
  rw [integrable_gaussianPlanarMeasure_iff hα.le]
  have hhalf : (0 : ℝ) < α / 2 := half_pos hα
  have hbase : Integrable (fun w : ℂ ↦ ((α / 2) / π) * Real.exp (-(α / 2) * ‖w‖ ^ 2)) volume := by
    simpa using (integrable_gaussianPlanarMeasure_iff hhalf.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hhalf 0)
  refine (hbase.const_mul (2 * Real.exp (c ^ 2 / (2 * α)))).mono' (by fun_prop)
    (ae_of_all _ fun w ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  have hsq : c * ‖w‖ ≤ (α / 2) * ‖w‖ ^ 2 + c ^ 2 / (2 * α) := by
    have hnn : 0 ≤ (α * ‖w‖ - c) ^ 2 := sq_nonneg _
    have hmul : 2 * α * (c * ‖w‖) ≤ 2 * α * ((α / 2) * ‖w‖ ^ 2 + c ^ 2 / (2 * α)) := by
      have h2α : 2 * α ≠ 0 := by positivity
      calc 2 * α * (c * ‖w‖) ≤ 2 * α * (c * ‖w‖) + (α * ‖w‖ - c) ^ 2 := by linarith
        _ = α ^ 2 * ‖w‖ ^ 2 + c ^ 2 := by ring
        _ = 2 * α * ((α / 2) * ‖w‖ ^ 2 + c ^ 2 / (2 * α)) := by field_simp [h2α]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hexp_le : Real.exp (-α * ‖w‖ ^ 2) * Real.exp (c * ‖w‖) ≤
      Real.exp (c ^ 2 / (2 * α)) * Real.exp (-(α / 2) * ‖w‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc (α / π) * Real.exp (-α * ‖w‖ ^ 2) * Real.exp (c * ‖w‖)
      = (α / π) * (Real.exp (-α * ‖w‖ ^ 2) * Real.exp (c * ‖w‖)) := by ring
    _ ≤ (α / π) * (Real.exp (c ^ 2 / (2 * α)) * Real.exp (-(α / 2) * ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 2 * Real.exp (c ^ 2 / (2 * α)) * ((α / 2 / π) * Real.exp (-(α / 2) * ‖w‖ ^ 2)) := by
        ring

/-- Every entire function satisfying exponential-type Taylor-coefficient bounds belongs to
`L²(Fin d → ℂ, gaussianPiMeasure α d)` for any `α > 0`. -/
theorem memLp_gaussianPiMeasure_of_holomorphicTaylorCoeff_bound {α : ℝ} (hα : 0 < α) {d : ℕ}
    {U : (Fin d → ℂ) → ℂ} (hU : Differentiable ℂ U) {M r : ℝ}
    (hcoeff : ∀ β : Fin d → ℕ,
      (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ≤ M * r ^ (∑ j, β j)) :
    MemLp U 2 (gaussianPiMeasure α d) := by
  have : Fact (0 < α) := ⟨hα⟩
  rw [memLp_two_iff_integrable_sq_norm hU.continuous.aestronglyMeasurable]
  have hint_prod : Integrable (fun z : Fin d → ℂ ↦ ∏ j, Real.exp (2 * r * ‖z j‖))
      (gaussianPiMeasure α d) := by
    rw [gaussianPiMeasure_def]
    exact Integrable.fintype_prod (f := fun (_ : Fin d) (w : ℂ) ↦ Real.exp (2 * r * ‖w‖))
      (fun _ ↦ integrable_exp_mul_norm_gaussianPlanarMeasure hα)
  refine (hint_prod.const_mul (M ^ 2)).mono' (hU.continuous.norm.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hpt := norm_le_exp_of_holomorphicTaylorCoeff_bound hU hcoeff z
  calc ‖U z‖ ^ 2 ≤ (M * Real.exp (r * ∑ j, ‖z j‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hpt 2
    _ = M ^ 2 * Real.exp (2 * r * ∑ j, ‖z j‖) := by
        rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]; ring_nf
    _ = M ^ 2 * ∏ j, Real.exp (2 * r * ‖z j‖) := by rw [Finset.mul_sum, Real.exp_sum]

/-- Exponential-type Parseval norm bound in `MultiBargmannFockSpace α d` (`α > 0`):
if `β! * ‖holomorphicTaylorCoeff U 0 β‖ ≤ M * r ^ |β|` for all `β`, then
`‖ofEntire hU hm‖ ≤ exp (d * r ^ 2 / (2 * α)) * M`. -/
theorem MultiBargmannFockSpace.norm_ofEntire_le_exp_of_holomorphicTaylorCoeff_bound
    {α : ℝ} [hα : Fact (0 < α)] {d : ℕ} {U : (Fin d → ℂ) → ℂ} (hU : Differentiable ℂ U)
    {M r : ℝ} (hM : 0 ≤ M)
    (hcoeff : ∀ β : Fin d → ℕ,
      (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ≤ M * r ^ (∑ j, β j))
    (hm : MemLp U 2 (gaussianPiMeasure α d) :=
      memLp_gaussianPiMeasure_of_holomorphicTaylorCoeff_bound hα.out hU hcoeff) :
    ‖MultiBargmannFockSpace.ofEntire hU hm‖ ≤ Real.exp ((d : ℝ) * r ^ 2 / (2 * α)) * M := by
  have hpos : 0 < α := hα.out
  let f : MultiBargmannFockSpace α d := MultiBargmannFockSpace.ofEntire hU hm
  have hparseval := f.hasSum_holomorphicTaylorCoeff_norm_sq
  rw [MultiBargmannFockSpace.coe_ofEntire] at hparseval
  have hmaj_sum : HasSum
      (fun β : Fin d → ℕ ↦ M ^ 2 * ∏ j, (r ^ 2 / α) ^ β j / ((β j).factorial : ℝ))
      (M ^ 2 * Real.exp ((d : ℝ) * r ^ 2 / α)) := by
    have h := (hasSum_prod_exp_div_factorial (fun _ : Fin d ↦ r ^ 2 / α)).mul_left (M ^ 2)
    have hsum_eq : (∑ _ : Fin d, r ^ 2 / α) = (d : ℝ) * r ^ 2 / α := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    rwa [hsum_eq] at h
  have hle : ∀ β : Fin d → ℕ,
      (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ^ 2 / α ^ (∑ j, β j) ≤
        M ^ 2 * ∏ j, (r ^ 2 / α) ^ β j / ((β j).factorial : ℝ) := fun β ↦ by
    have hfac_pos : (0 : ℝ) < (∏ j, (β j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsq : ((∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖) ^ 2 ≤
        (M * r ^ (∑ j, β j)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hcoeff β) 2
    have hstep : (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ^ 2 ≤
        M ^ 2 * (r ^ 2) ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ) := by
      rw [le_div_iff₀' hfac_pos]
      calc (∏ j, (β j).factorial : ℝ) *
              ((∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ^ 2)
          = ((∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖) ^ 2 := by ring
        _ ≤ (M * r ^ (∑ j, β j)) ^ 2 := hsq
        _ = M ^ 2 * (r ^ 2) ^ (∑ j, β j) := by rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    calc (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ^ 2 / α ^ (∑ j, β j)
        ≤ (M ^ 2 * (r ^ 2) ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) / α ^ (∑ j, β j) :=
          div_le_div_of_nonneg_right hstep (by positivity)
      _ = M ^ 2 * ∏ j, (r ^ 2 / α) ^ β j / ((β j).factorial : ℝ) := by
          simp only [Finset.prod_div_distrib, div_pow, Finset.prod_pow_eq_pow_sum]
          field_simp [hpos.ne', hfac_pos.ne']
  have hsq_le : ‖f‖ ^ 2 ≤ (Real.exp ((d : ℝ) * r ^ 2 / (2 * α)) * M) ^ 2 := by
    calc ‖f‖ ^ 2
        = ∑' β : Fin d → ℕ, (∏ j, (β j).factorial : ℝ) *
            ‖holomorphicTaylorCoeff U 0 β‖ ^ 2 / α ^ (∑ j, β j) := hparseval.tsum_eq.symm
      _ ≤ ∑' β : Fin d → ℕ, M ^ 2 * ∏ j, (r ^ 2 / α) ^ β j / ((β j).factorial : ℝ) :=
          hparseval.summable.tsum_le_tsum hle hmaj_sum.summable
      _ = M ^ 2 * Real.exp ((d : ℝ) * r ^ 2 / α) := hmaj_sum.tsum_eq
      _ = (Real.exp ((d : ℝ) * r ^ 2 / (2 * α)) * M) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_comm (M ^ 2)]
          congr 2; field_simp [hpos.ne']
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Exponential-type Parseval norm bound in `MultiBargmannFockSpace 1 d`:
if `β! * ‖holomorphicTaylorCoeff U 0 β‖ ≤ M * r ^ |β|` for all `β`, then
`‖ofEntire hU hm‖ ≤ exp (d * r ^ 2 / 2) * M`. -/
theorem MultiBargmannFockSpace.norm_ofEntire_le_exp_of_holomorphicTaylorCoeff_bound_one
    {d : ℕ} {U : (Fin d → ℂ) → ℂ} (hU : Differentiable ℂ U)
    {M r : ℝ} (hM : 0 ≤ M)
    (hcoeff : ∀ β : Fin d → ℕ,
      (∏ j, (β j).factorial : ℝ) * ‖holomorphicTaylorCoeff U 0 β‖ ≤ M * r ^ (∑ j, β j))
    (hm : MemLp U 2 (gaussianPiMeasure 1 d) :=
      memLp_gaussianPiMeasure_of_holomorphicTaylorCoeff_bound zero_lt_one hU hcoeff) :
    ‖MultiBargmannFockSpace.ofEntire hU hm‖ ≤ Real.exp ((d : ℝ) * r ^ 2 / 2) * M := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  simpa only [mul_one] using
    MultiBargmannFockSpace.norm_ofEntire_le_exp_of_holomorphicTaylorCoeff_bound
      (α := 1) hU hM hcoeff hm

end Complex
