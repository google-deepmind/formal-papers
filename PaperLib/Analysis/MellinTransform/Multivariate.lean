module

public import PaperLib.MeasureTheory.Integral.OrthantSpherical.Coords
public import Mathlib.Analysis.MellinInversion

import PaperLib.Analysis.MellinTransform.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Multivariate Mellin Transform, Euclidean Fourier Inversion, and Sectorial Holomorphicity

This module develops the multivariate Mellin transform and its complex-analytic inverse integral on
the $p$-dimensional positive orthant `posOrthant p = (0, ∞)^p ⊆ (Fin p → ℝ)` for functions valued
in a complex normed or Banach space `E`:

1. **Positive orthant and measure-zero boundary**:
   Re-exports `PaperLib.MeasureTheory.posOrthant`, `PaperLib.MeasureTheory.isOpen_posOrthant`, and
   `PaperLib.MeasureTheory.measurableSet_posOrthant` from
   `PaperLib.MeasureTheory.Integral.OrthantSpherical.Coords`, and proves `posOrthant_def`,
   `mem_posOrthant_iff`, `posOrthant_nonempty`, `volume_Ici_sdiff_posOrthant`, and
   `ae_eq_posOrthant_Ici`, establishing that `(0, ∞)^p` and `[0, ∞)^p` differ by a null set.
2. **Multivariate Mellin transform on `(0, ∞)^p`**:
   Defines `MvMellinConvergent`, `mvMellin`, and `HasMvMellin`, together with linearity, `[0, ∞)^p`
   set-integral equivalence (`mvMellinConvergent_iff_integrableOn_Ici`,
   `mvMellin_eq_setIntegral_Ici`), real-part convergence invariance (`mvMellinConvergent_iff_re`),
   exact `p = 0` and `p = 1` bridges (`mvMellin_fin_zero`, `mvMellin_fin_one_eq_mellin`), the
   weighted $L^1$ norm estimate `norm_mvMellin_le`, and separable product factorization
   (`mvMellinConvergent_prod`, `mvMellin_prod`, `hasMvMellin_prod`).
3. **Multivariate Mellin inversion via `EuclideanSpace ℝ (Fin p)` Fourier inversion**:
   Defines `MvVerticalIntegrable`, `mvMellinInv`, and the principal-branch complex extension
   `holomorphicMvMellinInv`, proves the scalar contour-prefactor identity
   `mvMellinInv_eq_contour_prefactor` and positive-orthant compatibility
   `holomorphicMvMellinInv_ofReal_eq_mvMellinInv`, builds the logarithmic pullback dictionary
   (`mvMellinLogPullback`, `mvMellin_eq_fourier`, `mvMellinInv_eq_fourierInv`), and proves the
   pointwise multivariate Mellin inversion theorem `mvMellinInv_mvMellin_eq`.
4. **Coordinate Cauchy contour shift and polysectorial holomorphicity**:
   Lifts univariate Cauchy contour shifting via Fubini along `MeasurableEquiv.piFinSuccAbove` to
   single-coordinate vertical strips (`mvMellinInv_eq_of_differentiableOn_coord_strip`,
   `mvMellinInv_coord_shift_of_exp_decay`), and combines univariate differentiation under the
   integral sign with Osgood's theorem in several complex variables to establish polysectorial
   complex analyticity and differentiability (`analyticOnNhd_holomorphicMvMellinInv_of_exp_decay`,
   `differentiableOn_holomorphicMvMellinInv_of_exp_decay`) as well as real analyticity and
   `ContDiffOn ℝ ⊤` smoothness of `mvMellinInv` on `posOrthant p`
   (`analyticOnNhd_real_mvMellinInv_of_exp_decay`, `contDiffOn_mvMellinInv_of_exp_decay`).
5. **Concrete benchmarks and non-vacuity witnesses**:
   Evaluates `x ↦ ∏ i, exp (-x i)` as `∏ i, Γ (u i)` on `∀ i, 0 < (u i).re`
   (`hasMvMellin_prod_exp_neg`), proves divergence of `1` on `posOrthant p` for `1 ≤ p`
   (`not_mvMellinConvergent_const_one`), and verifies `u ↦ exp (∑ i, (u i) ^ 2)`.

## Main declarations

- `MeasureTheory.posOrthant_def`, `MeasureTheory.mem_posOrthant_iff`,
  `MeasureTheory.posOrthant_nonempty`, `MeasureTheory.volume_Ici_sdiff_posOrthant`,
  `MeasureTheory.ae_eq_posOrthant_Ici`
- `MeasureTheory.MvMellinConvergent`, `MeasureTheory.mvMellin`, `MeasureTheory.HasMvMellin`,
  `MeasureTheory.mvMellinConvergent_iff`, `MeasureTheory.hasMvMellin_iff`,
  `MeasureTheory.mvMellin_zero`, `MeasureTheory.mvMellin_neg`, `MeasureTheory.mvMellin_add`,
  `MeasureTheory.mvMellin_const_smul`, `MeasureTheory.mvMellinConvergent_iff_integrableOn_Ici`,
  `MeasureTheory.mvMellin_eq_setIntegral_Ici`, `MeasureTheory.mvMellin_fin_zero`,
  `MeasureTheory.mvMellin_fin_one_eq_mellin`, `MeasureTheory.norm_mvMellin_le`,
  `MeasureTheory.mvMellin_prod`, `MeasureTheory.hasMvMellin_prod`
- `MeasureTheory.MvVerticalIntegrable`, `MeasureTheory.mvMellinInv`,
  `MeasureTheory.mvMellinInv_eq_contour_prefactor`, `MeasureTheory.holomorphicMvMellinInv`,
  `MeasureTheory.holomorphicMvMellinInv_eq_cpow`,
  `MeasureTheory.holomorphicMvMellinInv_ofReal_eq_mvMellinInv`,
  `MeasureTheory.mvMellinLogPullback`, `MeasureTheory.mvMellin_eq_fourier`,
  `MeasureTheory.mvMellinInv_eq_fourierInv`, `MeasureTheory.mvMellinInv_mvMellin_eq`
- `MeasureTheory.mvMellinInv_eq_of_differentiableOn_coord_strip`,
  `MeasureTheory.mvMellinInv_coord_shift_of_exp_decay`,
  `MeasureTheory.mvVerticalIntegrable_of_exp_decay`,
  `MeasureTheory.analyticOnNhd_holomorphicMvMellinInv_slitPlane_of_exp_decay`,
  `MeasureTheory.analyticOnNhd_holomorphicMvMellinInv_of_exp_decay`,
  `MeasureTheory.differentiableOn_holomorphicMvMellinInv_of_exp_decay`,
  `MeasureTheory.analyticOnNhd_real_mvMellinInv_of_exp_decay`,
  `MeasureTheory.contDiffOn_mvMellinInv_of_exp_decay`
- `MeasureTheory.hasMvMellin_prod_exp_neg`, `MeasureTheory.not_mvMellinConvergent_const_one`,
  `MeasureTheory.differentiableOn_holomorphicMvMellinInv_exp_sum_sq`

## References

* Wayne Lawton, *An Explanation of Mellin's 1921 Paper*, arXiv:2110.00281 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Real Complex Metric
open scoped Topology FourierTransform Interval ENNReal ContDiff

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### 1. Positive Orthant and Measure-Zero Boundary -/

section PosOrthant

/-- Product-set characterization of `PaperLib.MeasureTheory.posOrthant`. -/
theorem posOrthant_def (p : ℕ) : posOrthant p = Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ) :=
  posOrthant_eq_univ_pi p

/-- Coordinatewise positivity characterization of `PaperLib.MeasureTheory.posOrthant`. -/
@[grind =]
theorem mem_posOrthant_iff {p : ℕ} {x : Fin p → ℝ} : x ∈ posOrthant p ↔ ∀ i, 0 < x i :=
  mem_posOrthant

/-- The open positive orthant `(0, ∞)^p` is nonempty for every dimension `p : ℕ`. -/
theorem posOrthant_nonempty (p : ℕ) : (posOrthant p).Nonempty :=
  ⟨fun _ ↦ 1, mem_posOrthant.mpr fun _ ↦ zero_lt_one⟩

/-- The open positive orthant `(0, ∞)^p` is contained in `Set.Ici (0 : Fin p → ℝ) = [0, ∞)^p`. -/
theorem posOrthant_subset_Ici (p : ℕ) : posOrthant p ⊆ Set.Ici (0 : Fin p → ℝ) :=
  fun _ hx i ↦ (mem_posOrthant.mp hx i).le

/-- The boundary `[0, ∞)^p \ (0, ∞)^p` of the positive orthant has Lebesgue volume zero. -/
theorem volume_Ici_sdiff_posOrthant (p : ℕ) :
    volume (Set.Ici (0 : Fin p → ℝ) \ posOrthant p) = 0 := by
  classical
  let H : Fin p → Set (Fin p → ℝ) := fun k ↦
    Set.univ.pi (Function.update (fun _ : Fin p ↦ (Set.univ : Set ℝ)) k {(0 : ℝ)})
  have hsub : Set.Ici (0 : Fin p → ℝ) \ posOrthant p ⊆ ⋃ k : Fin p, H k := by
    rintro x ⟨hx_nn, hx_npos⟩
    rw [mem_posOrthant, not_forall] at hx_npos
    obtain ⟨k, hk⟩ := hx_npos
    have hxk : x k = 0 := le_antisymm (not_lt.mp hk) (hx_nn k)
    refine Set.mem_iUnion.mpr ⟨k, fun j _ ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [hxk]
    · simp [Function.update_of_ne hjk]
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  rw [volume_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- `posOrthant p = (0, ∞)^p` and `Set.Ici (0 : Fin p → ℝ) = [0, ∞)^p` are a.e. equal under
Lebesgue volume on `Fin p → ℝ`. -/
theorem ae_eq_posOrthant_Ici (p : ℕ) :
    (posOrthant p : Set (Fin p → ℝ)) =ᵐ[volume] Set.Ici (0 : Fin p → ℝ) := by
  rw [ae_eq_set, Set.sdiff_eq_empty.mpr (posOrthant_subset_Ici p)]
  exact ⟨measure_empty, volume_Ici_sdiff_posOrthant p⟩

end PosOrthant

/-! ### 2. Multivariate Mellin Transform on `(0, ∞)^p` -/

section MvMellinDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Convergence predicate for the multivariate Mellin transform of `f : (Fin p → ℝ) → E` at
`u : Fin p → ℂ`, asserting Bochner integrability of
`x ↦ (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x` on `posOrthant p = (0, ∞)^p`. -/
def MvMellinConvergent {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) : Prop :=
  IntegrableOn (fun x ↦ (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x) (posOrthant p)

/-- Multivariate Mellin transform `∫ x in posOrthant p, (∏ i, (x i : ℂ) ^ (u i - 1)) • f x`.
Evaluates to `0` under Bochner totalization when `¬ MvMellinConvergent f u`. -/
noncomputable def mvMellin {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) : E :=
  ∫ x in posOrthant p, (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x

/-- Predicate asserting that `mvMellin f` converges at `u` and equals `v`. -/
def HasMvMellin {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) (v : E) : Prop :=
  MvMellinConvergent f u ∧ mvMellin f u = v

theorem mvMellinConvergent_def {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) :
    MvMellinConvergent f u =
      IntegrableOn (fun x ↦ (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x) (posOrthant p) := by rfl

@[simp, grind =]
theorem mvMellinConvergent_iff {p : ℕ} {f : (Fin p → ℝ) → E} {u : Fin p → ℂ} :
    MvMellinConvergent f u ↔
      IntegrableOn (fun x ↦ (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x) (posOrthant p) := by rfl

theorem mvMellin_def {p : ℕ} (f : (Fin p → ℝ) → E) :
    mvMellin f = fun u ↦ ∫ x in posOrthant p, (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x := by rfl

@[grind =]
theorem mvMellin_apply {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) :
    mvMellin f u = ∫ x in posOrthant p, (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x := by rfl

theorem hasMvMellin_def {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) (v : E) :
    HasMvMellin f u v = (MvMellinConvergent f u ∧ mvMellin f u = v) := by rfl

@[simp, grind =]
theorem hasMvMellin_iff {p : ℕ} {f : (Fin p → ℝ) → E} {u : Fin p → ℂ} {v : E} :
    HasMvMellin f u v ↔ MvMellinConvergent f u ∧ mvMellin f u = v := by rfl

@[simp, grind =]
theorem mvMellin_zero {p : ℕ} (u : Fin p → ℂ) : mvMellin (0 : (Fin p → ℝ) → E) u = 0 := by
  simp [mvMellin_apply]

@[simp, grind =]
theorem mvMellin_neg {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) :
    mvMellin (-f) u = -mvMellin f u := by simp [mvMellin_apply, integral_neg]

/-- Addition of multivariate Mellin transforms under convergence of both summands. -/
theorem mvMellin_add {p : ℕ} {f g : (Fin p → ℝ) → E} {u : Fin p → ℂ}
    (hf : MvMellinConvergent f u) (hg : MvMellinConvergent g u) :
    mvMellin (f + g) u = mvMellin f u + mvMellin g u := by
  simp only [mvMellin_apply, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Bundled `HasMvMellin` addition rule. -/
theorem hasMvMellin_add {p : ℕ} {f g : (Fin p → ℝ) → E} {u : Fin p → ℂ} {vf vg : E}
    (hf : HasMvMellin f u vf) (hg : HasMvMellin g u vg) :
    HasMvMellin (f + g) u (vf + vg) :=
  ⟨(hf.1.add hg.1).congr_fun (fun _ _ ↦ by simp [smul_add]) (measurableSet_posOrthant p),
    by rw [mvMellin_add hf.1 hg.1, hf.2, hg.2]⟩

/-- Subtraction of multivariate Mellin transforms under convergence of both functions. -/
theorem mvMellin_sub {p : ℕ} {f g : (Fin p → ℝ) → E} {u : Fin p → ℂ}
    (hf : MvMellinConvergent f u) (hg : MvMellinConvergent g u) :
    mvMellin (f - g) u = mvMellin f u - mvMellin g u := by
  simp only [mvMellin_apply, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

@[simp]
theorem mvMellin_const_smul {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ)
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℂ 𝕜 E] (c : 𝕜) :
    mvMellin (fun x ↦ c • f x) u = c • mvMellin f u := by
  simp only [mvMellin_apply, smul_comm, integral_smul]

private lemma mvMellinConvergent_of_eq_re {p : ℕ} {f : (Fin p → ℝ) → E} {u v : Fin p → ℂ}
    (hre : ∀ i, (u i).re = (v i).re) (hu : MvMellinConvergent f u) :
    MvMellinConvergent f v := by
  have hcont : ContinuousOn (fun x : Fin p → ℝ ↦ ∏ i : Fin p, (x i : ℂ) ^ (v i - u i))
      (posOrthant p) :=
    continuousOn_finsetProd Finset.univ fun i _ ↦ continuousOn_of_forall_continuousAt fun x hx ↦
      ContinuousAt.comp (f := fun y : Fin p → ℝ ↦ (y i : ℂ))
        (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (mem_posOrthant.mp hx i)))
        (Complex.continuous_ofReal.comp (continuous_apply i)).continuousAt
  refine (hu.bdd_smul 1 (hcont.aestronglyMeasurable (measurableSet_posOrthant p)) ?_).congr ?_
  · filter_upwards [ae_restrict_mem (measurableSet_posOrthant p)] with x hx
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun i _ ↦ ?_)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (mem_posOrthant.mp hx i)]; simp [hre i]
  · filter_upwards [ae_restrict_mem (measurableSet_posOrthant p)] with x hx
    change (∏ i : Fin p, (x i : ℂ) ^ (v i - u i)) • ((∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x) =
      (∏ i : Fin p, (x i : ℂ) ^ (v i - 1)) • f x
    rw [smul_smul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (mem_posOrthant.mp hx i).ne')]
    congr 1; ring

/-- Convergence of `mvMellin f u` depends only on the real parts `(u i).re`. -/
theorem mvMellinConvergent_iff_re {p : ℕ} {f : (Fin p → ℝ) → E} {u : Fin p → ℂ} :
    MvMellinConvergent f u ↔ MvMellinConvergent f (fun i ↦ ((u i).re : ℂ)) :=
  ⟨mvMellinConvergent_of_eq_re fun _ ↦ by simp, mvMellinConvergent_of_eq_re fun _ ↦ by simp⟩

/-- `MvMellinConvergent f u` is equivalent to `IntegrableOn` over `Set.Ici (0 : Fin p → ℝ)`. -/
theorem mvMellinConvergent_iff_integrableOn_Ici {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) :
    MvMellinConvergent f u ↔
      IntegrableOn (fun x ↦ (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x)
        (Set.Ici (0 : Fin p → ℝ)) :=
  integrableOn_congr_set_ae (ae_eq_posOrthant_Ici p)

/-- `mvMellin f u` coincides with the set integral over `Set.Ici (0 : Fin p → ℝ) = [0, ∞)^p`. -/
theorem mvMellin_eq_setIntegral_Ici {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) :
    mvMellin f u = ∫ x in Set.Ici (0 : Fin p → ℝ), (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • f x :=
  setIntegral_congr_set (ae_eq_posOrthant_Ici p)

/-- In dimension `p = 0`, every `f : (Fin 0 → ℝ) → E` is multivariate Mellin-convergent. -/
theorem mvMellinConvergent_fin_zero (f : (Fin 0 → ℝ) → E) (u : Fin 0 → ℂ) :
    MvMellinConvergent f u := by
  have huniv : posOrthant 0 = Set.univ := by ext x; simp
  have hconst : (fun x : Fin 0 → ℝ ↦ (∏ i : Fin 0, (x i : ℂ) ^ (u i - 1)) • f x) = fun _ ↦ f 0 := by
    ext x; simp [Subsingleton.elim x 0]
  rw [mvMellinConvergent_iff, huniv, integrableOn_univ, hconst]
  exact integrable_const (f 0)

/-- In dimension `p = 0` (for complete `E`), `mvMellin f u` evaluates to `f 0`. -/
@[simp, grind =]
theorem mvMellin_fin_zero [CompleteSpace E] (f : (Fin 0 → ℝ) → E) (u : Fin 0 → ℂ) :
    mvMellin f u = f 0 := by
  have huniv : posOrthant 0 = Set.univ := by ext x; simp
  have hconst : (fun x : Fin 0 → ℝ ↦ (∏ i : Fin 0, (x i : ℂ) ^ (u i - 1)) • f x) = fun _ ↦ f 0 := by
    ext x; simp [Subsingleton.elim x 0]
  have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    simp [measureReal_def, volume_pi]
  rw [mvMellin_apply, huniv, Measure.restrict_univ, hconst, integral_const, hvol, one_smul]

/-- Exact 1D convergence bridge to Mathlib's `MellinConvergent`. -/
theorem mvMellinConvergent_fin_one_iff (f : (Fin 1 → ℝ) → E) (u : Fin 1 → ℂ) :
    MvMellinConvergent f u ↔ MellinConvergent (fun t : ℝ ↦ f (fun _ ↦ t)) (u 0) := by
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e ⁻¹' posOrthant 1 = Set.Ioi (0 : ℝ) := by ext t; simp [e, mem_posOrthant]
  rw [mvMellinConvergent_iff, ← hmp.integrableOn_comp_preimage e.measurableEmbedding, hpre,
    MellinConvergent]
  refine integrableOn_congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Function.comp_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  congr 2

/-- Exact 1D bridge to Mathlib's `mellin`:
`mvMellin f u = mellin (fun t ↦ f (fun _ ↦ t)) (u 0)`. -/
theorem mvMellin_fin_one_eq_mellin (f : (Fin 1 → ℝ) → E) (u : Fin 1 → ℂ) :
    mvMellin f u = mellin (fun t : ℝ ↦ f (fun _ ↦ t)) (u 0) := by
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e ⁻¹' posOrthant 1 = Set.Ioi (0 : ℝ) := by ext t; simp [e, mem_posOrthant]
  rw [mvMellin_apply, ← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  congr 2

/-- Pointwise weighted $L^1$ norm bound on `mvMellin`. -/
theorem norm_mvMellin_le {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) :
    ‖mvMellin f u‖ ≤ ∫ x in posOrthant p, (∏ i : Fin p, (x i) ^ ((u i).re - 1)) * ‖f x‖ := by
  rw [mvMellin_apply]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun (measurableSet_posOrthant p) fun x hx ↦ ?_
  rw [norm_smul, norm_prod]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (mem_posOrthant.mp hx i)]; simp

/-- Fubini convergence for a separable scalar product `x ↦ ∏ i, g i (x i)` on `(0, ∞)^p`. -/
theorem mvMellinConvergent_prod {p : ℕ} {g : Fin p → ℝ → ℂ} {u : Fin p → ℂ}
    (hg : ∀ i, MellinConvergent (g i) (u i)) :
    MvMellinConvergent (fun x : Fin p → ℝ ↦ ∏ i : Fin p, g i (x i)) u := by
  rw [mvMellinConvergent_iff, IntegrableOn, posOrthant_def, volume_pi, Measure.restrict_pi_pi]
  have hprod : Integrable (fun x : Fin p → ℝ ↦ ∏ i : Fin p, ((x i : ℂ) ^ (u i - 1) * g i (x i)))
      (Measure.pi fun _ : Fin p ↦ volume.restrict (Set.Ioi (0 : ℝ))) :=
    Integrable.fintype_prod fun i ↦ by simpa [MellinConvergent, IntegrableOn] using hg i
  exact hprod.congr (.of_forall fun x ↦ by simp [Finset.prod_mul_distrib])

/-- Fubini factorization of `mvMellin` on any separable scalar product `x ↦ ∏ i, g i (x i)`. -/
theorem mvMellin_prod {p : ℕ} (g : Fin p → ℝ → ℂ) (u : Fin p → ℂ) :
    mvMellin (fun x : Fin p → ℝ ↦ ∏ i : Fin p, g i (x i)) u = ∏ i : Fin p, mellin (g i) (u i) := by
  rw [mvMellin_apply, posOrthant_def, volume_pi, Measure.restrict_pi_pi]
  have heq : (fun x : Fin p → ℝ ↦ (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) • ∏ i : Fin p, g i (x i)) =
      fun x : Fin p → ℝ ↦ ∏ i : Fin p, ((x i : ℂ) ^ (u i - 1) * g i (x i)) := by
    ext x; simp [Finset.prod_mul_distrib]
  rw [heq, integral_fintype_prod_eq_prod (E := fun _ : Fin p ↦ ℝ)
    (fun j (t : ℝ) ↦ (t : ℂ) ^ (u j - 1) * g j t)]
  simp only [mellin, smul_eq_mul]

/-- Bundled `HasMvMellin` factorization for separable scalar products. -/
theorem hasMvMellin_prod {p : ℕ} {g : Fin p → ℝ → ℂ} {u v : Fin p → ℂ}
    (hg : ∀ i, HasMellin (g i) (u i) (v i)) :
    HasMvMellin (fun x : Fin p → ℝ ↦ ∏ i : Fin p, g i (x i)) u (∏ i : Fin p, v i) :=
  ⟨mvMellinConvergent_prod fun i ↦ (hg i).1,
    (mvMellin_prod g u).trans (Finset.prod_congr rfl fun i _ ↦ (hg i).2)⟩

end MvMellinDefs

/-! ### 3. Multivariate Mellin Inversion via `EuclideanSpace ℝ (Fin p)` Fourier Inversion -/

section MvMellinInvDefs

/-- Vertical integrability of `F : (Fin p → ℂ) → E` along `a + i ℝ^p`. -/
def MvVerticalIntegrable {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (F : (Fin p → ℂ) → E) (a : Fin p → ℝ) : Prop :=
  Integrable (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I))

theorem mvVerticalIntegrable_def {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (F : (Fin p → ℂ) → E) (a : Fin p → ℝ) :
    MvVerticalIntegrable F a =
      Integrable (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) := by rfl

@[simp, grind =]
theorem mvVerticalIntegrable_iff {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    {F : (Fin p → ℂ) → E} {a : Fin p → ℝ} :
    MvVerticalIntegrable F a ↔
      Integrable (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `F` is vertically integrable at `a` and `x ∈ posOrthant p`, then the `mvMellinInv`
integrand is Bochner integrable on `Fin p → ℝ`. -/
theorem MvVerticalIntegrable.integrable_prod_cpow_smul {p : ℕ} {F : (Fin p → ℂ) → E}
    {a x : Fin p → ℝ} (hF : MvVerticalIntegrable F a) (hx : x ∈ posOrthant p) :
    Integrable (fun t : Fin p → ℝ ↦
      (∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
        F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) := by
  have hcont : Continuous fun t : Fin p → ℝ ↦
      ∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I)) :=
    continuous_finsetProd Finset.univ fun i _ ↦ Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr (mem_posOrthant.mp hx i).ne'))
  refine hF.bdd_smul (∏ i : Fin p, (x i) ^ (-a i)) hcont.aestronglyMeasurable
    (.of_forall fun _ ↦ le_of_eq ?_)
  rw [norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (mem_posOrthant.mp hx i)]; simp

/-- Multivariate inverse Mellin transform of `F : (Fin p → ℂ) → E` along `a + i ℝ^p`. -/
noncomputable def mvMellinInv {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E) (x : Fin p → ℝ) : E :=
  ((2 * Real.pi) ^ p)⁻¹ •
    ∫ t : Fin p → ℝ,
      (∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
        F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)

theorem mvMellinInv_def {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E) :
    mvMellinInv a F = fun x ↦
      ((2 * Real.pi) ^ p)⁻¹ •
        ∫ t : Fin p → ℝ,
          (∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
            F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) := by rfl

@[grind =]
theorem mvMellinInv_apply {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E) (x : Fin p → ℝ) :
    mvMellinInv a F x = ((2 * Real.pi) ^ p)⁻¹ • ∫ t : Fin p → ℝ,
      (∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
        F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem mvMellinInv_zero {p : ℕ} (a : Fin p → ℝ) (x : Fin p → ℝ) :
    mvMellinInv a (0 : (Fin p → ℂ) → E) x = 0 := by simp [mvMellinInv_apply]

@[simp, grind =]
theorem mvMellinInv_neg {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E) (x : Fin p → ℝ) :
    mvMellinInv a (-F) x = -mvMellinInv a F x := by simp [mvMellinInv_apply, integral_neg]

@[simp]
theorem mvMellinInv_const_smul {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E) (x : Fin p → ℝ)
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [SMulCommClass ℂ 𝕜 E]
    (c : 𝕜) : mvMellinInv a (fun u ↦ c • F u) x = c • mvMellinInv a F x := by
  simp only [mvMellinInv_apply, smul_comm _ c, integral_smul]

/-- Pointwise norm estimate for `mvMellinInv` on `posOrthant p`. -/
theorem norm_mvMellinInv_le {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E)
    {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    ‖mvMellinInv a F x‖ ≤ ((2 * Real.pi) ^ p)⁻¹ * (∏ i : Fin p, (x i) ^ (-a i)) *
      ∫ t : Fin p → ℝ, ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ := by
  rw [mvMellinInv_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have heq : (∫ t : Fin p → ℝ, ‖(∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
      F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖) = (∏ i : Fin p, (x i) ^ (-a i)) *
        ∫ t : Fin p → ℝ, ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun _ ↦ ?_)
    dsimp only; rw [norm_smul, norm_prod]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (mem_posOrthant.mp hx i)]; simp
  rw [mul_assoc, ← heq]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

/-- Scalar contour-prefactor reformulation of `mvMellinInv` with `(2 * π * I) ^ (-p)`. -/
theorem mvMellinInv_eq_contour_prefactor {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → ℂ)
    (x : Fin p → ℝ) :
    mvMellinInv a F x = ((2 * Real.pi * Complex.I) ^ p)⁻¹ * ∫ t : Fin p → ℝ,
      F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) *
        (∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) * Complex.I ^ p := by
  rw [mvMellinInv_apply, integral_mul_const, Complex.real_smul]
  have hcomm : (∫ t : Fin p → ℝ, F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) *
      ∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) =
      ∫ t : Fin p → ℝ, (∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
        F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hcomm]
  set J : ℂ := ∫ t : Fin p → ℝ, (∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
    F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hIp : (Complex.I : ℂ) ^ p ≠ 0 := pow_ne_zero p Complex.I_ne_zero
  push_cast; field_simp [hpi, hIp, Complex.I_ne_zero]; ring

/-- Principal-branch complex-space inverse Mellin integral of `F : (Fin p → ℂ) → E` along
`a + i ℝ^p`, defined via `∏ i, exp (-((a i : ℂ) + t i * I) * log (z i))`. -/
noncomputable def holomorphicMvMellinInv {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E)
    (z : Fin p → ℂ) : E :=
  ((2 * Real.pi : ℂ) ^ p)⁻¹ • ∫ t : Fin p → ℝ,
    (∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i))) •
      F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)

theorem holomorphicMvMellinInv_def {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E) :
    holomorphicMvMellinInv a F = fun z ↦ ((2 * Real.pi : ℂ) ^ p)⁻¹ • ∫ t : Fin p → ℝ,
      (∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i))) •
        F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) := by rfl

@[grind =]
theorem holomorphicMvMellinInv_apply {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E)
    (z : Fin p → ℂ) :
    holomorphicMvMellinInv a F z = ((2 * Real.pi : ℂ) ^ p)⁻¹ • ∫ t : Fin p → ℝ,
      (∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i))) •
        F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem holomorphicMvMellinInv_zero {p : ℕ} (a : Fin p → ℝ) (z : Fin p → ℂ) :
    holomorphicMvMellinInv a (0 : (Fin p → ℂ) → E) z = 0 := by simp [holomorphicMvMellinInv_apply]

@[simp, grind =]
theorem holomorphicMvMellinInv_neg {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E)
    (z : Fin p → ℂ) : holomorphicMvMellinInv a (-F) z = -holomorphicMvMellinInv a F z := by
  simp [holomorphicMvMellinInv_apply, integral_neg]

/-- Principal-branch complex-power form of `holomorphicMvMellinInv` when `∀ i, z i ≠ 0`. -/
theorem holomorphicMvMellinInv_eq_cpow {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E)
    {z : Fin p → ℂ} (hz : ∀ i, z i ≠ 0) :
    holomorphicMvMellinInv a F z = ((2 * Real.pi : ℂ) ^ p)⁻¹ • ∫ t : Fin p → ℝ,
      (∏ i : Fin p, (z i) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
        F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) := by
  rw [holomorphicMvMellinInv_apply]; congr 1
  refine integral_congr_ae (.of_forall fun _ ↦ ?_)
  dsimp only; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Complex.cpow_def_of_ne_zero (hz i), mul_comm (Complex.log (z i))]

/-- On `posOrthant p`, `holomorphicMvMellinInv a F` agrees with `mvMellinInv a F`. -/
theorem holomorphicMvMellinInv_ofReal_eq_mvMellinInv {p : ℕ} (a : Fin p → ℝ)
    (F : (Fin p → ℂ) → E) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    holomorphicMvMellinInv a F (fun i ↦ (x i : ℂ)) = mvMellinInv a F x := by
  rw [holomorphicMvMellinInv_eq_cpow a F fun i ↦
    Complex.ofReal_ne_zero.mpr (mem_posOrthant.mp hx i).ne', mvMellinInv_apply]
  have hcast : (((((2 * Real.pi) ^ p)⁻¹ : ℝ) : ℂ)) = ((2 * Real.pi : ℂ) ^ p)⁻¹ := by push_cast; rfl
  rw [← hcast, Complex.coe_smul]

end MvMellinInvDefs

section FourierBridgeAndInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multivariate logarithmic Mellin pullback on `EuclideanSpace ℝ (Fin p)` at `a : Fin p → ℝ`. -/
noncomputable def mvMellinLogPullback {p : ℕ} (a : Fin p → ℝ) (f : (Fin p → ℝ) → E)
    (v : EuclideanSpace ℝ (Fin p)) : E :=
  Real.exp (-∑ i : Fin p, a i * v.ofLp i) • f (fun i ↦ Real.exp (-v.ofLp i))

theorem mvMellinLogPullback_def {p : ℕ} (a : Fin p → ℝ) (f : (Fin p → ℝ) → E) :
    mvMellinLogPullback a f = fun v ↦
      Real.exp (-∑ i : Fin p, a i * v.ofLp i) • f (fun i ↦ Real.exp (-v.ofLp i)) := by rfl

@[simp, grind =]
theorem mvMellinLogPullback_apply {p : ℕ} (a : Fin p → ℝ) (f : (Fin p → ℝ) → E)
    (v : EuclideanSpace ℝ (Fin p)) :
    mvMellinLogPullback a f v =
      Real.exp (-∑ i : Fin p, a i * v.ofLp i) • f (fun i ↦ Real.exp (-v.ofLp i)) := by rfl

private def projFin (p : ℕ) (i : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private noncomputable def expNegFDeriv {p : ℕ} (v : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ (-Real.exp (-v i)) • projFin p i

private lemma hasFDerivWithinAt_expNeg {p : ℕ} (v : Fin p → ℝ) :
    HasFDerivWithinAt (fun w : Fin p → ℝ ↦ fun i : Fin p ↦ Real.exp (-w i))
      (expNegFDeriv v) Set.univ v := by
  refine (hasFDerivAt_pi.mpr fun i ↦ ?_).hasFDerivWithinAt
  have hd := (((projFin p i).hasFDerivAt (x := v)).neg).exp
  rw [hasFDerivAt_iff_tendsto] at hd ⊢
  exact hd.congr fun x' ↦ by simp [projFin]

private lemma abs_det_expNegFDeriv {p : ℕ} (v : Fin p → ℝ) :
    |(expNegFDeriv v).det| = ∏ i : Fin p, Real.exp (-v i) := by
  have hmat : LinearMap.toMatrix' (expNegFDeriv v).toLinearMap =
      Matrix.diagonal fun i : Fin p ↦ -Real.exp (-v i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [expNegFDeriv, projFin, LinearMap.toMatrix'_apply]
    · simp [hij, expNegFDeriv, projFin, LinearMap.toMatrix'_apply]
  have hdet : (expNegFDeriv v).det = ∏ i : Fin p, (-Real.exp (-v i)) := by
    change LinearMap.det (expNegFDeriv v).toLinearMap = _
    rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]
  rw [hdet, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_neg, abs_of_pos (Real.exp_pos _)]

private lemma image_expNeg_univ (p : ℕ) :
    (fun v : Fin p → ℝ ↦ fun i : Fin p ↦ Real.exp (-v i)) '' Set.univ = posOrthant p := by
  ext x
  simp only [Set.mem_image, Set.mem_univ, true_and, mem_posOrthant]
  refine ⟨fun ⟨v, hv⟩ i ↦ hv ▸ Real.exp_pos (-v i), fun hx ↦ ⟨fun i ↦ -Real.log (x i), ?_⟩⟩
  ext i; simp [Real.exp_log (hx i)]

private lemma injOn_expNeg_univ (p : ℕ) :
    Set.univ.InjOn (fun v : Fin p → ℝ ↦ fun i : Fin p ↦ Real.exp (-v i)) := fun _ _ _ _ hvw ↦
  funext fun i ↦ neg_injective (Real.exp_injective (congrFun hvw i))

private lemma rexp_mul_cexp_pow (t : ℝ) (s : ℂ) :
    (Real.exp (-t) : ℂ) * (Real.exp (-t) : ℂ) ^ (s - 1) = Complex.exp (-s * (t : ℂ)) := by
  have h0 : (Real.exp (-t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Logarithmic-pullback integrability characterization of `MvMellinConvergent`. -/
theorem mvMellinConvergent_iff_integrable_mvMellinLogPullback {p : ℕ}
    (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) :
    MvMellinConvergent f u ↔ Integrable (mvMellinLogPullback (fun i ↦ (u i).re) f) volume := by
  rw [mvMellinConvergent_iff_re, mvMellinConvergent_iff, ← image_expNeg_univ p,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun v _ ↦ hasFDerivWithinAt_expNeg v) (injOn_expNeg_univ p), integrableOn_univ]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm.measurableEmbedding]
  refine integrable_congr (.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mvMellinLogPullback_apply]
  change |(expNegFDeriv v.ofLp).det| •
      ((∏ i : Fin p, (Real.exp (-v.ofLp i) : ℂ) ^ (((u i).re : ℂ) - 1)) •
        f (fun i ↦ Real.exp (-v.ofLp i))) =
    Real.exp (-∑ i : Fin p, (u i).re * v.ofLp i) • f (fun i ↦ Real.exp (-v.ofLp i))
  rw [abs_det_expNegFDeriv, ← Complex.coe_smul (∏ i : Fin p, Real.exp (-v.ofLp i)),
    smul_smul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin p, ((Real.exp (-v.ofLp i) : ℂ) *
      (Real.exp (-v.ofLp i) : ℂ) ^ (((u i).re : ℂ) - 1))) =
      ((Real.exp (-∑ i : Fin p, (u i).re * v.ofLp i) : ℝ) : ℂ) := by
    trans ∏ i : Fin p, Complex.exp (-((u i).re : ℂ) * (v.ofLp i : ℂ))
    · exact Finset.prod_congr rfl fun i _ ↦ rexp_mul_cexp_pow (v.ofLp i) ((u i).re : ℂ)
    · rw [← Complex.exp_sum, Complex.ofReal_exp]
      congr 1; push_cast; simp [Finset.sum_neg_distrib]
  rw [hprod, Complex.coe_smul]

/-- Multidimensional Euclidean Fourier representation of `mvMellin`. -/
theorem mvMellin_eq_fourier {p : ℕ} (f : (Fin p → ℝ) → E) (u : Fin p → ℂ) :
    mvMellin f u =
      𝓕 (mvMellinLogPullback (fun i ↦ (u i).re) f)
        (WithLp.toLp 2 fun i ↦ (u i).im / (2 * Real.pi)) := by
  rw [mvMellin_apply, ← image_expNeg_univ p,
    integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun v _ ↦ hasFDerivWithinAt_expNeg v) (injOn_expNeg_univ p), Measure.restrict_univ]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)
  rw [← hmp.integral_comp' (g := fun v : Fin p → ℝ ↦
    |(expNegFDeriv v).det| •
      ((∏ i : Fin p, (Real.exp (-v i) : ℂ) ^ (u i - 1)) • f (fun i ↦ Real.exp (-v i)))),
    Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  rw [MeasurableEquiv.toLp_symm_apply, mvMellinLogPullback_apply, abs_det_expNegFDeriv,
    ← Complex.coe_smul (∏ i : Fin p, Real.exp (-v.ofLp i)), smul_smul, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin p, ((Real.exp (-v.ofLp i) : ℂ) *
      (Real.exp (-v.ofLp i) : ℂ) ^ (u i - 1))) =
      Complex.exp (-∑ i : Fin p, u i * (v.ofLp i : ℂ)) := by
    trans ∏ i : Fin p, Complex.exp (-u i * (v.ofLp i : ℂ))
    · exact Finset.prod_congr rfl fun i _ ↦ rexp_mul_cexp_pow (v.ofLp i) (u i)
    · rw [← Complex.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ neg_mul _ _
  rw [hprod, ← Complex.coe_smul (Real.exp (-∑ i : Fin p, (u i).re * v.ofLp i)), smul_smul,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  push_cast
  simp only [star_trivial]
  rw [Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib (f := fun x : Fin p ↦ ((u x).re : ℂ) * (v.ofLp x : ℂ)),
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← Complex.re_add_im (u i)]
  have hdiv : -2 * (Real.pi : ℂ) * (((u i).im : ℂ) / (2 * (Real.pi : ℂ)) * (v.ofLp i : ℂ)) *
      Complex.I = -((u i).im : ℂ) * (v.ofLp i : ℂ) * Complex.I := by field_simp [hpi]
  rw [hdiv]; ring

/-- Multidimensional Euclidean inverse Fourier representation of `mvMellinInv` on `posOrthant p`. -/
theorem mvMellinInv_eq_fourierInv {p : ℕ} (a : Fin p → ℝ) (F : (Fin p → ℂ) → E)
    {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    mvMellinInv a F x = (∏ i : Fin p, (x i : ℂ) ^ (-a i : ℂ)) •
      𝓕⁻ (fun w : EuclideanSpace ℝ (Fin p) ↦
          F (fun i ↦ (a i : ℂ) + 2 * Real.pi * (w.ofLp i : ℂ) * Complex.I))
        (WithLp.toLp 2 fun i ↦ -Real.log (x i)) := by
  rw [mvMellinInv_apply, Real.fourierInv_eq']
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin p → ℝ)))
    (fun t : Fin p → ℝ ↦ (∏ i : Fin p, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
      F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) (2 * Real.pi) (hR := by positivity)
  have hfin : Module.finrank ℝ (Fin p → ℝ) = p := by simp
  rw [hfin] at hscale
  rw [← hscale, ← hmp.integral_comp', ← integral_smul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [MeasurableEquiv.toLp_symm_apply]
  have hprod : (∏ i : Fin p, (x i : ℂ) ^
      (-((a i : ℂ) + (((2 * Real.pi) * w.ofLp i : ℝ) : ℂ) * Complex.I))) =
      (∏ i : Fin p, (x i : ℂ) ^ (-a i : ℂ)) *
        Complex.exp (2 * Real.pi *
          (∑ i : Fin p, (-Real.log (x i)) * w.ofLp i : ℝ) * Complex.I) := by
    rw [Complex.ofReal_sum]
    have hexp_sum :
        Complex.exp (2 * (Real.pi : ℂ) *
          (∑ i : Fin p, (((-Real.log (x i)) * w.ofLp i : ℝ) : ℂ)) * Complex.I) =
        ∏ i : Fin p, Complex.exp (2 * (Real.pi : ℂ) *
          (((-Real.log (x i)) * w.ofLp i : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hexp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxi_pos : 0 < x i := mem_posOrthant.mp hx i
    have hxi0 : (x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxi_pos.ne'
    rw [neg_add, Complex.cpow_add _ _ hxi0]; congr 1
    rw [Complex.cpow_def_of_ne_zero hxi0, ← Complex.ofReal_log hxi_pos.le]
    push_cast; ring_nf
  have hinner : Complex.exp (((2 * Real.pi *
      inner ℝ w (WithLp.toLp 2 fun i ↦ -Real.log (x i)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * (Real.pi : ℂ) *
        ((∑ i : Fin p, (-Real.log (x i)) * w.ofLp i : ℝ) : ℂ) * Complex.I) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    push_cast; simp
  have hf_arg :
      F (fun i ↦ (a i : ℂ) + (((2 * Real.pi) * w.ofLp i : ℝ) : ℂ) * Complex.I) =
      F (fun i ↦ (a i : ℂ) + 2 * Real.pi * (w.ofLp i : ℂ) * Complex.I) := by
    congr 1; ext i; push_cast; ring
  rw [hprod, smul_smul, hinner, hf_arg]

/-- **Multivariate Pointwise Mellin Inversion Theorem**: for complete `E`, if `f` is multivariate
Mellin-convergent at `a`, `mvMellin f` is vertically integrable at `a`, and `f` is continuous at
`x ∈ posOrthant p`, then `mvMellinInv a (mvMellin f) x = f x`. -/
theorem mvMellinInv_mvMellin_eq [CompleteSpace E] {p : ℕ} (a : Fin p → ℝ)
    (f : (Fin p → ℝ) → E) {x : Fin p → ℝ} (hx : x ∈ posOrthant p)
    (hf : MvMellinConvergent f (fun i ↦ (a i : ℂ)))
    (hF : MvVerticalIntegrable (mvMellin f) a) (hfx : ContinuousAt f x) :
    mvMellinInv a (mvMellin f) x = f x := by
  let g : EuclideanSpace ℝ (Fin p) → E := mvMellinLogPullback a f
  have hg_int : Integrable g volume :=
    (mvMellinConvergent_iff_integrable_mvMellinLogPullback f (fun i ↦ (a i : ℂ))).mp hf
  have hFg_eq : 𝓕 g = fun w : EuclideanSpace ℝ (Fin p) ↦
      mvMellin f (fun i ↦ (a i : ℂ) + 2 * Real.pi * (w.ofLp i : ℂ) * Complex.I) := by
    ext w
    have hre : (fun i : Fin p ↦ ((a i : ℂ) + 2 * Real.pi * (w.ofLp i : ℂ) * Complex.I).re) = a := by
      ext i; simp
    have him : (WithLp.toLp 2 fun i : Fin p ↦
        ((a i : ℂ) + 2 * Real.pi * (w.ofLp i : ℂ) * Complex.I).im / (2 * Real.pi)) = w := by
      ext i; simp [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    rw [mvMellin_eq_fourier, hre, him]
  have hFg_int : Integrable (𝓕 g) volume := by
    rw [hFg_eq]
    have hscale : Integrable (fun y : Fin p → ℝ ↦
        mvMellin f (fun i ↦ (a i : ℂ) + (((2 * Real.pi) • y) i : ℂ) * Complex.I)) volume :=
      (integrable_comp_smul_iff volume
        (fun t : Fin p → ℝ ↦ mvMellin f (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I))
        (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mpr hF
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)
    exact ((hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm.measurableEmbedding).mpr hscale).congr
      (.of_forall fun w ↦ by
        change mvMellin f (fun i ↦ (a i : ℂ) + (((2 * Real.pi) * w.ofLp i : ℝ) : ℂ) * Complex.I) =
          mvMellin f (fun i ↦ (a i : ℂ) + 2 * Real.pi * (w.ofLp i : ℂ) * Complex.I)
        congr 1; ext i; push_cast; ring)
  let v₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun i ↦ -Real.log (x i)
  have hexp_v₀ : (fun i : Fin p ↦ Real.exp (-v₀.ofLp i)) = x := by
    ext i; simp [v₀, Real.exp_log (mem_posOrthant.mp hx i)]
  have hg_cont : ContinuousAt g v₀ := by
    have hφ_cont : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦
        fun i : Fin p ↦ Real.exp (-v.ofLp i)) :=
      continuous_pi fun i ↦ Real.continuous_exp.comp ((EuclideanSpace.proj i).continuous.neg)
    have hw_cont : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦
        Real.exp (-∑ i : Fin p, a i * v.ofLp i)) := by fun_prop
    exact hw_cont.continuousAt.smul ((hexp_v₀.symm ▸ hfx).comp hφ_cont.continuousAt)
  rw [mvMellinInv_eq_fourierInv a (mvMellin f) hx, ← hFg_eq,
    show (WithLp.toLp 2 fun i : Fin p ↦ -Real.log (x i)) = v₀ from rfl,
    hg_int.fourierInv_fourier_eq hFg_int hg_cont]
  dsimp only [g]
  rw [mvMellinLogPullback_apply, hexp_v₀, ← Complex.coe_smul (Real.exp _), smul_smul]
  have hcancel : (∏ i : Fin p, (x i : ℂ) ^ (-a i : ℂ)) *
      ((Real.exp (-∑ i : Fin p, a i * v₀.ofLp i) : ℝ) : ℂ) = 1 := by
    simp only [v₀, mul_neg, Finset.sum_neg_distrib, neg_neg, Real.exp_sum, Complex.ofReal_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hxi : 0 < x i := mem_posOrthant.mp hx i
    rw [mul_comm (a i), ← Real.rpow_def_of_pos hxi,
      show (-a i : ℂ) = ((-a i : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hxi.le]
    norm_cast
    rw [Real.rpow_neg hxi.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hxi _).ne']
  rw [hcancel, one_smul]

end FourierBridgeAndInversion

/-! ### 4. Coordinate Vertical-Strip Contour Shift and Polysectorial Holomorphicity -/

section CoordShiftAndSector

private lemma integrable_exp_neg_abs_1d {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_abs_mul_exp_neg_abs_1d {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ |t| * Real.exp (-η * |t|)) volume := by
  refine ((integrable_exp_neg_abs_1d (half_pos hη)).const_mul (2 / η)).mono'
    (by fun_prop) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (Real.exp_pos _).le)]
  have hexp_le : (η / 2) * |t| ≤ Real.exp ((η / 2) * |t|) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h1 : |t| * Real.exp (-(η / 2) * |t|) * (η / 2) ≤ 1 := calc
    |t| * Real.exp (-(η / 2) * |t|) * (η / 2)
      = ((η / 2) * |t|) * Real.exp (-((η / 2) * |t|)) := by rw [neg_mul]; ring
    _ ≤ Real.exp ((η / 2) * |t|) * Real.exp (-((η / 2) * |t|)) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc |t| * Real.exp (-η * |t|)
      = (|t| * Real.exp (-(η / 2) * |t|) * (η / 2)) * (2 / η) * Real.exp (-(η / 2) * |t|) := by
        have h1_eq : (|t| * Real.exp (-(η / 2) * |t|) * (η / 2)) * (2 / η) =
            |t| * Real.exp (-(η / 2) * |t|) := by field_simp [hη.ne']
        rw [h1_eq, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * (2 / η) * Real.exp (-(η / 2) * |t|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.exp_pos _).le
    _ = (2 / η) * Real.exp (-(η / 2) * |t|) := by ring

private lemma integrable_exp_neg_sum_abs {p : ℕ} {η : Fin p → ℝ} (hη : ∀ i, 0 < η i) :
    Integrable (fun t : Fin p → ℝ ↦ Real.exp (-∑ i : Fin p, η i * |t i|)) volume := by
  rw [volume_pi]
  refine (Integrable.fintype_prod (f := fun i (τ : ℝ) ↦ Real.exp (-η i * |τ|))
    fun i ↦ integrable_exp_neg_abs_1d (hη i)).congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ neg_mul (η i) |t i|

/-- Vertical integrability of `F` at `a` under sub-sectorial exponential decay
`‖F (a + t * I)‖ ≤ M_η * exp (- ∑ i, η i * |t i|)` for every `0 < η i < θ i`. -/
theorem mvVerticalIntegrable_of_exp_decay {E : Type*} [NormedAddCommGroup E]
    {p : ℕ} {a θ : Fin p → ℝ} {F : (Fin p → ℂ) → E} (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) →
      ∃ M : ℝ, ∀ t : Fin p → ℝ,
        ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-∑ i : Fin p, η i * |t i|)) :
    MvVerticalIntegrable F a := by
  obtain ⟨M, hM⟩ := hbd (fun i ↦ θ i / 2) fun i ↦ ⟨half_pos (hθ_pos i), half_lt_self (hθ_pos i)⟩
  exact ((integrable_exp_neg_sum_abs fun i ↦ half_pos (hθ_pos i)).const_mul M).mono'
    hmeas (.of_forall hM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Coordinate Vertical-Strip Cauchy Contour Shift**: for `s : Fin p`, `c₁, c₂ ∈ Ioo α β`, and
`x ∈ posOrthant p`, if `F` is holomorphic in `u s` across `{z : ℂ | α < z.re ∧ z.re < β}` for
all fixed other vertical coordinates, vertically integrable at `Function.update a s c₁` and
`Function.update a s c₂`, and decays uniformly to `0` on `uIcc c₁ c₂ + i τ` as `|τ| → ∞` along
coordinate `s`, then
`mvMellinInv (Function.update a s c₁) F x = mvMellinInv (Function.update a s c₂) F x`. -/
theorem mvMellinInv_eq_of_differentiableOn_coord_strip
    {p : ℕ} (s : Fin p) (a : Fin p → ℝ) {α β c₁ c₂ : ℝ} {F : (Fin p → ℂ) → E} {x : Fin p → ℝ}
    (hc₁ : c₁ ∈ Ioo α β) (hc₂ : c₂ ∈ Ioo α β) (hx : x ∈ posOrthant p)
    (hdiff : ∀ t : Fin p → ℝ,
      DifferentiableOn ℂ
        (fun z : ℂ ↦ F (Function.update (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) s z))
        {z : ℂ | α < z.re ∧ z.re < β})
    (hint₁ : MvVerticalIntegrable F (Function.update a s c₁))
    (hint₂ : MvVerticalIntegrable F (Function.update a s c₂))
    (hdecay : ∀ t : Fin p → ℝ, ∀ ε > 0, ∃ T₀ : ℝ, ∀ τ : ℝ, T₀ ≤ |τ| →
      ∀ σ ∈ uIcc c₁ c₂,
        ‖F (Function.update (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) s
          ((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤ ε) :
    mvMellinInv (Function.update a s c₁) F x = mvMellinInv (Function.update a s c₂) F x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fin.pos s)).symm⟩
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) s).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) s).symm
  let G : ℝ → (Fin (n + 1) → ℝ) → E := fun c t ↦
    (∏ i : Fin (n + 1),
      (x i : ℂ) ^ (-((Function.update a s c i : ℂ) + (t i : ℂ) * Complex.I))) •
      F (fun i ↦ (Function.update a s c i : ℂ) + (t i : ℂ) * Complex.I)
  have hG₁_int : Integrable (fun q ↦ G c₁ (e q)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hint₁.integrable_prod_cpow_smul hx)
  have hG₂_int : Integrable (fun q ↦ G c₂ (e q)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hint₂.integrable_prod_cpow_smul hx)
  have hF₁_prod : Integrable
      (fun q : ℝ × (Fin n → ℝ) ↦
        F (fun i ↦ (Function.update a s c₁ i : ℂ) + (e q i : ℂ) * Complex.I))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint₁
  have hF₂_prod : Integrable
      (fun q : ℝ × (Fin n → ℝ) ↦
        F (fun i ↦ (Function.update a s c₂ i : ℂ) + (e q i : ℂ) * Complex.I))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint₂
  rw [mvMellinInv_apply, mvMellinInv_apply]
  congr 1
  change ∫ t : Fin (n + 1) → ℝ, G c₁ t = ∫ t : Fin (n + 1) → ℝ, G c₂ t
  rw [← hmp.integral_comp' (g := G c₁), ← hmp.integral_comp' (g := G c₂),
    MeasureTheory.integral_prod_symm (fun q ↦ G c₁ (e q)) hG₁_int,
    MeasureTheory.integral_prod_symm (fun q ↦ G c₂ (e q)) hG₂_int]
  refine integral_congr_ae ?_
  filter_upwards [hF₁_prod.prod_left_ae, hF₂_prod.prod_left_ae] with t' ht'₁ ht'₂
  let tBase : Fin (n + 1) → ℝ := s.insertNth 0 t'
  let φ : ℂ → E := fun z ↦
    F (Function.update (fun i ↦ (a i : ℂ) + (tBase i : ℂ) * Complex.I) s z)
  let κ : ℂ := ∏ j : Fin n,
    (x (s.succAbove j) : ℂ) ^ (-((a (s.succAbove j) : ℂ) + (t' j : ℂ) * Complex.I))
  have harg_eq : ∀ (σ τ : ℝ),
      (fun i : Fin (n + 1) ↦
        (Function.update a s σ i : ℂ) + (e (τ, t') i : ℂ) * Complex.I) =
      Function.update (fun i ↦ (a i : ℂ) + (tBase i : ℂ) * Complex.I) s
        ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
    intro σ τ; ext i
    by_cases his : i = s
    · subst his; simp [e]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq his
      simp [e, tBase, Fin.succAbove_ne]
  have hslice_eq : ∀ c : ℝ,
      (∫ τ : ℝ, G c (e (τ, t'))) = ((2 * Real.pi : ℝ) • (κ • mellinInv c φ (x s))) := by
    intro c
    rw [mellinInv, one_div, smul_comm κ, smul_smul,
      mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only [G, φ]
    rw [harg_eq c τ, Fin.prod_univ_succAbove _ s]
    have hhead : (x s : ℂ) ^ (-((Function.update a s c s : ℂ) + (e (τ, t') s : ℂ) * Complex.I)) =
        (x s : ℂ) ^ (-((c : ℂ) + (τ : ℂ) * Complex.I)) := by simp [e]
    have htail : (∏ j : Fin n,
        (x (s.succAbove j) : ℂ) ^
          (-((Function.update a s c (s.succAbove j) : ℂ) +
            (e (τ, t') (s.succAbove j) : ℂ) * Complex.I))) = κ :=
      Finset.prod_congr rfl fun j _ ↦ by simp [e, Fin.succAbove_ne]
    rw [hhead, htail, mul_comm, mul_smul]
  have hvi₁ : Complex.VerticalIntegrable φ c₁ := by
    simpa only [Complex.VerticalIntegrable, φ, ← harg_eq c₁] using ht'₁
  have hvi₂ : Complex.VerticalIntegrable φ c₂ := by
    simpa only [Complex.VerticalIntegrable, φ, ← harg_eq c₂] using ht'₂
  rw [hslice_eq c₁, hslice_eq c₂,
    mellinInv_eq_of_differentiableOn_strip hc₁ hc₂ (mem_posOrthant.mp hx s)
      (hdiff tBase) hvi₁ hvi₂ (hdecay tBase)]

/-- **Exponential-Decay Coordinate Contour Shift**: one-shot specialization of
`mvMellinInv_eq_of_differentiableOn_coord_strip` under uniform vertical exponential decay across
`σ ∈ uIcc c₁ c₂`. -/
theorem mvMellinInv_coord_shift_of_exp_decay
    {p : ℕ} (s : Fin p) (a : Fin p → ℝ) {α β c₁ c₂ M : ℝ} {η : Fin p → ℝ}
    {F : (Fin p → ℂ) → E} {x : Fin p → ℝ}
    (hc₁ : c₁ ∈ Ioo α β) (hc₂ : c₂ ∈ Ioo α β) (hx : x ∈ posOrthant p) (hη : ∀ i, 0 < η i)
    (hdiff : ∀ t : Fin p → ℝ,
      DifferentiableOn ℂ
        (fun z : ℂ ↦ F (Function.update (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) s z))
        {z : ℂ | α < z.re ∧ z.re < β})
    (hmeas₁ : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (Function.update a s c₁ i : ℂ) + (t i : ℂ) * Complex.I))
      volume)
    (hmeas₂ : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (Function.update a s c₂ i : ℂ) + (t i : ℂ) * Complex.I))
      volume)
    (hbd : ∀ σ ∈ uIcc c₁ c₂, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (Function.update a s σ i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|)) :
    mvMellinInv (Function.update a s c₁) F x = mvMellinInv (Function.update a s c₂) F x := by
  have hint₁ : MvVerticalIntegrable F (Function.update a s c₁) :=
    ((integrable_exp_neg_sum_abs hη).const_mul M).mono' hmeas₁
      (.of_forall fun t ↦ hbd c₁ Set.left_mem_uIcc t)
  have hint₂ : MvVerticalIntegrable F (Function.update a s c₂) :=
    ((integrable_exp_neg_sum_abs hη).const_mul M).mono' hmeas₂
      (.of_forall fun t ↦ hbd c₂ Set.right_mem_uIcc t)
  refine mvMellinInv_eq_of_differentiableOn_coord_strip s a hc₁ hc₂ hx hdiff hint₁ hint₂
    fun t ε hε ↦ ?_
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hbd c₁ Set.left_mem_uIcc 0)
  have hlim : Tendsto (fun τ : ℝ ↦ M * Real.exp (-(η s * τ))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (hη s)))).const_mul M
    simpa using h1
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max T₀ 0, fun τ hτ σ hσ ↦ ?_⟩
  have harg : Function.update (fun i : Fin p ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) s
      ((σ : ℂ) + (τ : ℂ) * Complex.I) =
      fun i ↦ (Function.update a s σ i : ℂ) + (Function.update t s τ i : ℂ) * Complex.I := by
    ext i
    by_cases hi : i = s
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [harg]
  have hsum_ge : η s * |τ| ≤ ∑ i : Fin p, η i * |Function.update t s τ i| := by
    have hterm : η s * |Function.update t s τ s| = η s * |τ| := by simp
    rw [← hterm]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hη i).le (abs_nonneg _)) (Finset.mem_univ s)
  have hdist := hT₀ |τ| ((le_max_left T₀ 0).trans hτ)
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg hM (Real.exp_pos _).le)] at hdist
  exact (hbd σ hσ (Function.update t s τ)).trans <|
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsum_ge)) hM).trans hdist.le

private lemma isOpen_slitOne (B : ℝ) : IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < B} := by
  rw [Metric.isOpen_iff]
  rintro w₀ ⟨hw₀_s, hw₀_a⟩
  have hev_s : ∀ᶠ w : ℂ in 𝓝 w₀, w ∈ Complex.slitPlane :=
    Filter.eventually_mem_set.mpr (Complex.isOpen_slitPlane.mem_nhds hw₀_s)
  exact Metric.mem_nhds_iff.mp
    (hev_s.and ((Complex.continuousAt_arg hw₀_s).abs.eventually (Iio_mem_nhds hw₀_a)))

private lemma isOpen_slitPolysector {p : ℕ} (θ : Fin p → ℝ) :
    IsOpen {z : Fin p → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i} := by
  have heq : {z : Fin p → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i} =
      Set.univ.pi fun i ↦ {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < θ i} := by ext z; simp
  rw [heq]; exact isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_slitOne (θ i)

private lemma rpow_le_max_Icc {a b x α : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ α ≤ max (a ^ α) (b ^ α) := by
  rcases le_total 0 α with hα | hα
  · exact (Real.rpow_le_rpow (ha.trans_le hax).le hxb hα).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hax hα).trans (le_max_left _ _)

private lemma norm_cexp_neg_mul_log {z : ℂ} (hz : z ≠ 0) (c t : ℝ) :
    ‖Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z)‖ =
      ‖z‖ ^ (-c) * Real.exp (t * z.arg) := by
  rw [Complex.norm_exp]
  have hre : (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z).re =
      -c * Real.log ‖z‖ + t * z.arg := by
    simp only [mul_re, neg_re, add_re, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, log_re, neg_im, add_im, zero_add, log_im]
    ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm (Real.log ‖z‖) (-c)]

private lemma integrable_abs_coord_mul_exp_neg_sum_abs {p : ℕ} (k : Fin p) {δ : Fin p → ℝ}
    (hδ : ∀ i, 0 < δ i) :
    Integrable (fun t : Fin p → ℝ ↦ |t k| * Real.exp (-∑ i : Fin p, δ i * |t i|)) volume := by
  classical
  rw [volume_pi]
  let g : Fin p → ℝ → ℝ :=
    Function.update (fun i (τ : ℝ) ↦ Real.exp (-δ i * |τ|)) k
      (fun τ : ℝ ↦ |τ| * Real.exp (-δ k * |τ|))
  have hg_int : ∀ i, Integrable (g i) volume := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa [g] using integrable_abs_mul_exp_neg_abs_1d (hδ i)
    · simpa [g, Function.update_of_ne hik] using integrable_exp_neg_abs_1d (hδ i)
  refine (Integrable.fintype_prod hg_int).congr (.of_forall fun t ↦ ?_)
  dsimp only [g]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  rw [mul_assoc]; congr 1
  have herase : (∏ i ∈ Finset.univ.erase k,
      Function.update (fun i (τ : ℝ) ↦ Real.exp (-δ i * |τ|)) k
        (fun τ : ℝ ↦ |τ| * Real.exp (-δ k * |τ|)) i (t i)) =
      ∏ i ∈ Finset.univ.erase k, Real.exp (-δ i * |t i|) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase, Finset.mul_prod_erase Finset.univ (fun i ↦ Real.exp (-δ i * |t i|))
    (Finset.mem_univ k), ← Real.exp_sum]
  congr 1; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ neg_mul (δ i) |t i|

private lemma continuous_prod_cexp_log {p : ℕ} (a : Fin p → ℝ) (z : Fin p → ℂ) :
    Continuous fun t : Fin p → ℝ ↦
      ∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i)) :=
  continuous_finsetProd Finset.univ fun _ _ ↦ by fun_prop

private lemma continuousAt_prod_cexp_log_z {p : ℕ} (a t : Fin p → ℝ) {z₀ : Fin p → ℂ}
    (hz₀ : ∀ i, z₀ i ∈ Complex.slitPlane) :
    ContinuousAt (fun z : Fin p → ℂ ↦
      ∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i))) z₀ := by
  have hopen : IsOpen (Set.univ.pi fun _ : Fin p ↦ Complex.slitPlane) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Complex.isOpen_slitPlane
  refine (continuousOn_finsetProd Finset.univ fun i _ ↦
    continuousOn_of_forall_continuousAt fun z hz ↦ ?_).continuousAt
    (hopen.mem_nhds fun i _ ↦ hz₀ i)
  exact ((ContinuousAt.comp (f := fun q : Fin p → ℂ ↦ q i)
    (Complex.hasDerivAt_log (hz i (Set.mem_univ i))).continuousAt
    (continuous_apply i).continuousAt).const_mul _).cexp

private lemma continuous_deriv_factor_cexp_log {p : ℕ} (a : Fin p → ℝ) (z : Fin p → ℂ)
    (k : Fin p) :
    Continuous fun t : Fin p → ℝ ↦ (-((a k : ℂ) + (t k : ℂ) * Complex.I) * (z k)⁻¹) *
      ∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i)) :=
  (by fun_prop : Continuous fun t : Fin p → ℝ ↦
    -((a k : ℂ) + (t k : ℂ) * Complex.I) * (z k)⁻¹).mul (continuous_prod_cexp_log a z)

private lemma hasDerivAt_prod_cexp_log_update {p : ℕ} (a : Fin p → ℝ) (z₀ : Fin p → ℂ)
    (k : Fin p) (t : Fin p → ℝ) (v : E) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt
      (fun ζ : ℂ ↦ (∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) *
        Complex.log (Function.update z₀ k ζ i))) • v)
      (((-((a k : ℂ) + (t k : ℂ) * Complex.I) * w⁻¹) *
        ∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) *
          Complex.log (Function.update z₀ k w i))) • v) w := by
  let rest : ℂ := ∏ i ∈ Finset.univ.erase k,
    Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z₀ i))
  have hsplit : ∀ ζ : ℂ, (∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) *
      Complex.log (Function.update z₀ k ζ i))) =
      Complex.exp (-((a k : ℂ) + (t k : ℂ) * Complex.I) * Complex.log ζ) * rest := fun ζ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self]; congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hd : HasDerivAt
      (fun ζ : ℂ ↦ (Complex.exp (-((a k : ℂ) + (t k : ℂ) * Complex.I) * Complex.log ζ) * rest) • v)
      (((-((a k : ℂ) + (t k : ℂ) * Complex.I) * w⁻¹) *
        ∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) *
          Complex.log (Function.update z₀ k w i))) • v) w := by
    have hd0 := (((Complex.hasDerivAt_log hw).const_mul
      (-((a k : ℂ) + (t k : ℂ) * Complex.I))).cexp.mul_const rest).smul_const v
    have heq : ((Complex.exp (-((a k : ℂ) + (t k : ℂ) * Complex.I) * Complex.log w) *
        (-((a k : ℂ) + (t k : ℂ) * Complex.I) * w⁻¹) * rest) • v) =
        (((-((a k : ℂ) + (t k : ℂ) * Complex.I) * w⁻¹) *
          ∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) *
            Complex.log (Function.update z₀ k w i))) • v) := by
      rw [hsplit w]; congr 1; ring
    rwa [heq] at hd0
  exact hd.congr_of_eventuallyEq (.of_forall fun ζ ↦ by dsimp only; rw [hsplit ζ])

/-- **Slit-Polysector Complex Analyticity of `holomorphicMvMellinInv`**: under sub-sectorial
exponential decay, `holomorphicMvMellinInv a F` is jointly complex-analytic (`AnalyticOnNhd ℂ`)
on `{z : Fin p → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i}`. -/
theorem analyticOnNhd_holomorphicMvMellinInv_slitPlane_of_exp_decay [CompleteSpace E]
    {p : ℕ} {a θ : Fin p → ℝ} {F : (Fin p → ℂ) → E}
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) →
      ∃ M : ℝ, ∀ t : Fin p → ℝ,
        ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-∑ i : Fin p, η i * |t i|)) :
    AnalyticOnNhd ℂ (holomorphicMvMellinInv a F)
      {z : Fin p → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i} := by
  let U : Set (Fin p → ℂ) := {z : Fin p → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i}
  let Ψ : (Fin p → ℂ) → (Fin p → ℝ) → E := fun z t ↦
    (∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i))) •
      F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)
  have hΨ_meas : ∀ z : Fin p → ℂ, AEStronglyMeasurable (Ψ z) volume := fun z ↦
    (continuous_prod_cexp_log a z).aestronglyMeasurable.smul hmeas
  have hloc : ∀ z₀ ∈ U,
      ContinuousAt (holomorphicMvMellinInv a F) z₀ ∧
        ∀ k : Fin p, DifferentiableAt ℂ
          (fun w : ℂ ↦ holomorphicMvMellinInv a F (Function.update z₀ k w)) (z₀ k) := by
    intro z₀ hz₀
    let B : Fin p → ℝ := fun i ↦ (2 * |(z₀ i).arg| + θ i) / 3
    let η : Fin p → ℝ := fun i ↦ (|(z₀ i).arg| + 2 * θ i) / 3
    let δ : Fin p → ℝ := fun i ↦ η i - B i
    have hB_lt : ∀ i, |(z₀ i).arg| < B i := fun i ↦ by dsimp only [B]; linarith [(hz₀ i).2]
    have hη_spec : ∀ i, 0 < η i ∧ η i < θ i := fun i ↦ by
      have hnn := abs_nonneg (z₀ i).arg
      dsimp only [η]; exact ⟨by linarith [(hz₀ i).2], by linarith [(hz₀ i).2]⟩
    have hδ_pos : ∀ i, 0 < δ i := fun i ↦ by dsimp only [δ, η, B]; linarith [(hz₀ i).2]
    obtain ⟨M, hM_bd⟩ := hbd η hη_spec
    have hz₀_pos : ∀ i, 0 < ‖z₀ i‖ := fun i ↦
      norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hz₀ i).1)
    let ρ₁ : Fin p → ℝ := fun i ↦ ‖z₀ i‖ / 2
    let ρ₂ : Fin p → ℝ := fun i ↦ 3 * ‖z₀ i‖ / 2
    have hρ₁_pos : ∀ i, 0 < ρ₁ i := fun i ↦ half_pos (hz₀_pos i)
    let R₀ : Fin p → ℝ := fun i ↦ max ((ρ₁ i) ^ (-a i)) ((ρ₂ i) ^ (-a i))
    have hR₀_nn : ∀ i, 0 ≤ R₀ i := fun i ↦ le_max_of_le_left (Real.rpow_nonneg (hρ₁_pos i).le _)
    have hex_r : ∀ i : Fin p, ∃ r > 0, r ≤ ‖z₀ i‖ / 2 ∧
        Metric.ball (z₀ i) r ⊆ {w : ℂ | w ∈ Complex.slitPlane ∧ |w.arg| < B i} := fun i ↦ by
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
        Metric.isOpen_iff.mp (isOpen_slitOne (B i)) (z₀ i) ⟨(hz₀ i).1, hB_lt i⟩
      exact ⟨min r₁ (‖z₀ i‖ / 2), lt_min hr₁_pos (half_pos (hz₀_pos i)), min_le_right _ _,
        (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub⟩
    choose r hr_pos hr_le hr_sub using hex_r
    let P : Set (Fin p → ℂ) := Set.univ.pi fun i ↦ Metric.ball (z₀ i) (r i)
    have hP_nhds : P ∈ 𝓝 z₀ :=
      set_pi_mem_nhds Set.finite_univ fun i _ ↦ Metric.ball_mem_nhds (z₀ i) (hr_pos i)
    have hP_props : ∀ z ∈ P, ∀ i : Fin p,
        z i ∈ Complex.slitPlane ∧ |(z i).arg| ≤ B i ∧ ‖z i‖ ∈ Icc (ρ₁ i) (ρ₂ i) := by
      intro z hz i
      have hzi : z i ∈ Metric.ball (z₀ i) (r i) := hz i (Set.mem_univ i)
      obtain ⟨hs, hb⟩ := hr_sub i hzi
      rw [Metric.mem_ball, dist_eq_norm] at hzi
      have h1 := norm_sub_norm_le (z i) (z₀ i)
      have h2 := norm_sub_norm_le (z₀ i) (z i)
      rw [norm_sub_rev] at h2
      have hri := hr_le i
      exact ⟨hs, hb.le, ⟨by dsimp only [ρ₁]; linarith, by dsimp only [ρ₂]; linarith⟩⟩
    have hprod_bound : ∀ z ∈ P, ∀ t : Fin p → ℝ,
        ‖∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i))‖ ≤
          (∏ i : Fin p, R₀ i) * Real.exp (∑ i : Fin p, B i * |t i|) := by
      intro z hz t
      rw [norm_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      obtain ⟨hz_s, hz_arg, hz_n⟩ := hP_props z hz i
      rw [norm_cexp_neg_mul_log (Complex.slitPlane_ne_zero hz_s)]
      have harg_le : t i * (z i).arg ≤ B i * |t i| := calc
        t i * (z i).arg ≤ |t i * (z i).arg| := le_abs_self _
        _ = |(z i).arg| * |t i| := by rw [abs_mul, mul_comm]
        _ ≤ B i * |t i| := mul_le_mul_of_nonneg_right hz_arg (abs_nonneg _)
      exact mul_le_mul (rpow_le_max_Icc (hρ₁_pos i) hz_n.1 hz_n.2)
        (Real.exp_le_exp.mpr harg_le) (Real.exp_pos _).le (hR₀_nn i)
    let C₀ : ℝ := (∏ i : Fin p, R₀ i) * M
    have hΨ_bound : ∀ z ∈ P, ∀ t : Fin p → ℝ,
        ‖Ψ z t‖ ≤ C₀ * Real.exp (-∑ i : Fin p, δ i * |t i|) := by
      intro z hz t
      dsimp only [Ψ, C₀]
      rw [norm_smul]
      calc ‖∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) * Complex.log (z i))‖ *
            ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖
          ≤ ((∏ i : Fin p, R₀ i) * Real.exp (∑ i : Fin p, B i * |t i|)) *
              (M * Real.exp (-∑ i : Fin p, η i * |t i|)) :=
            mul_le_mul (hprod_bound z hz t) (hM_bd t) (norm_nonneg _)
              (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hR₀_nn i) (Real.exp_pos _).le)
        _ = (∏ i : Fin p, R₀ i) * M *
              (Real.exp (∑ i : Fin p, B i * |t i|) * Real.exp (-∑ i : Fin p, η i * |t i|)) := by
            ring
        _ = (∏ i : Fin p, R₀ i) * M * Real.exp (-∑ i : Fin p, δ i * |t i|) := by
            rw [← Real.exp_add]; congr 2
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [δ]; ring
    have hdom_int : Integrable (fun t : Fin p → ℝ ↦
        C₀ * Real.exp (-∑ i : Fin p, δ i * |t i|)) volume :=
      (integrable_exp_neg_sum_abs hδ_pos).const_mul C₀
    have hcont_int : ContinuousAt (fun z ↦ ∫ t : Fin p → ℝ, Ψ z t) z₀ :=
      continuousAt_of_dominated (F := Ψ) (bound := fun t ↦ C₀ * Real.exp (-∑ i, δ i * |t i|))
        (eventually_of_mem hP_nhds fun z _ ↦ hΨ_meas z)
        (eventually_of_mem hP_nhds fun z hz ↦ .of_forall fun t ↦ hΨ_bound z hz t)
        hdom_int (.of_forall fun t ↦
          (continuousAt_prod_cexp_log_z a t fun i ↦ (hz₀ i).1).smul continuousAt_const)
    have hcont : ContinuousAt (holomorphicMvMellinInv a F) z₀ := by
      rw [holomorphicMvMellinInv_def]
      exact hcont_int.const_smul (((2 * Real.pi : ℂ) ^ p)⁻¹)
    refine ⟨hcont, fun k ↦ ?_⟩
    have hupd_mem : ∀ w ∈ Metric.ball (z₀ k) (r k), Function.update z₀ k w ∈ P := by
      intro w hw i _
      by_cases hik : i = k
      · subst hik; simpa using hw
      · rw [Function.update_of_ne hik]; exact Metric.mem_ball_self (hr_pos i)
    let Φ : ℂ → (Fin p → ℝ) → E := fun w t ↦ Ψ (Function.update z₀ k w) t
    let Φ' : ℂ → (Fin p → ℝ) → E := fun w t ↦
      ((-((a k : ℂ) + (t k : ℂ) * Complex.I) * w⁻¹) *
        ∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) *
          Complex.log (Function.update z₀ k w i))) •
        F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)
    let K : ℝ := (ρ₁ k)⁻¹ * C₀
    let dbound : (Fin p → ℝ) → ℝ := fun t ↦
      K * |a k| * Real.exp (-∑ i : Fin p, δ i * |t i|) +
        K * (|t k| * Real.exp (-∑ i : Fin p, δ i * |t i|))
    have hdbound_int : Integrable dbound volume :=
      ((integrable_exp_neg_sum_abs hδ_pos).const_mul (K * |a k|)).add
        ((integrable_abs_coord_mul_exp_neg_sum_abs k hδ_pos).const_mul K)
    have hΦ_int : ∀ w ∈ Metric.ball (z₀ k) (r k), Integrable (Φ w) volume := fun w hw ↦
      hdom_int.mono' (hΨ_meas (Function.update z₀ k w))
        (.of_forall fun t ↦ hΨ_bound (Function.update z₀ k w) (hupd_mem w hw) t)
    have hΦ'_meas : AEStronglyMeasurable (Φ' (z₀ k)) volume := by
      have heq_upd : Function.update z₀ k (z₀ k) = z₀ := Function.update_eq_self k z₀
      exact ((continuous_deriv_factor_cexp_log a z₀ k).aestronglyMeasurable.smul hmeas).congr
        (.of_forall fun t ↦ by dsimp only [Φ']; rw [heq_upd]; rfl)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := Φ) (F' := Φ') (bound := dbound) (Metric.ball_mem_nhds (z₀ k) (hr_pos k))
      (eventually_of_mem (Metric.ball_mem_nhds (z₀ k) (hr_pos k)) fun w hw ↦
        (hΦ_int w hw).aestronglyMeasurable)
      (hΦ_int (z₀ k) (Metric.mem_ball_self (hr_pos k))) hΦ'_meas
      (.of_forall fun t w hw ↦ by
        have hwP := hupd_mem w hw
        obtain ⟨_, _, hw_norm⟩ := hP_props (Function.update z₀ k w) hwP k
        simp only [Function.update_self] at hw_norm
        have hinv_le : ‖w⁻¹‖ ≤ (ρ₁ k)⁻¹ := by
          rw [norm_inv]; exact inv_anti₀ (hρ₁_pos k) hw_norm.1
        have hnorm_s : ‖-((a k : ℂ) + (t k : ℂ) * Complex.I)‖ ≤ |a k| + |t k| := by
          rw [norm_neg]
          simpa [Complex.norm_real] using norm_add_le (a k : ℂ) ((t k : ℂ) * Complex.I)
        have hΨw := hΨ_bound (Function.update z₀ k w) hwP t
        dsimp only [Ψ] at hΨw; rw [norm_smul] at hΨw
        dsimp only [Φ', dbound]
        rw [norm_smul, norm_mul, norm_mul, mul_assoc, mul_assoc]
        calc ‖-((a k : ℂ) + (t k : ℂ) * Complex.I)‖ * (‖w⁻¹‖ *
              (‖∏ i : Fin p, Complex.exp (-((a i : ℂ) + (t i : ℂ) * Complex.I) *
                Complex.log (Function.update z₀ k w i))‖ *
                ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖))
            ≤ (|a k| + |t k|) * ((ρ₁ k)⁻¹ * (C₀ * Real.exp (-∑ i : Fin p, δ i * |t i|))) :=
              mul_le_mul hnorm_s (mul_le_mul hinv_le hΨw (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = K * |a k| * Real.exp (-∑ i : Fin p, δ i * |t i|) +
                K * (|t k| * Real.exp (-∑ i : Fin p, δ i * |t i|)) := by dsimp only [K]; ring)
      hdbound_int
      (.of_forall fun t w hw ↦ by
        have hw_s : w ∈ Complex.slitPlane := by
          simpa using (hP_props (Function.update z₀ k w) (hupd_mem w hw) k).1
        exact hasDerivAt_prod_cexp_log_update a z₀ k t
          (F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) hw_s)).2
    have hfun : (fun w : ℂ ↦ holomorphicMvMellinInv a F (Function.update z₀ k w)) =
        fun w : ℂ ↦ ((2 * Real.pi : ℂ) ^ p)⁻¹ • ∫ t : Fin p → ℝ, Φ w t := rfl
    rw [hfun]; exact (hd.const_smul _).differentiableAt
  exact (continuousOn_of_forall_continuousAt fun z hz ↦ (hloc z hz).1)
    |>.analyticOnNhd_of_differentiableAt_update (isOpen_slitPolysector θ)
      fun z hz k ↦ (hloc z hz).2 k

/-- **Polysectorial Complex Analyticity (`θ i ≤ π`)**: when `θ i ≤ π`, `holomorphicMvMellinInv a F`
is jointly complex-analytic on `{z : Fin p → ℂ | ∀ i, z i ≠ 0 ∧ |(z i).arg| < θ i}`. -/
theorem analyticOnNhd_holomorphicMvMellinInv_of_exp_decay [CompleteSpace E]
    {p : ℕ} {a θ : Fin p → ℝ} {F : (Fin p → ℂ) → E} (hθ_le : ∀ i, θ i ≤ Real.pi)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|)) :
    AnalyticOnNhd ℂ (holomorphicMvMellinInv a F)
      {z : Fin p → ℂ | ∀ i, z i ≠ 0 ∧ |(z i).arg| < θ i} := by
  refine (analyticOnNhd_holomorphicMvMellinInv_slitPlane_of_exp_decay hmeas hbd).mono
    fun z hz i ↦ ?_
  obtain ⟨hzi0, hzi_arg⟩ := hz i
  exact ⟨Complex.mem_slitPlane_iff_arg.mpr
    ⟨((le_abs_self (z i).arg).trans_lt (hzi_arg.trans_le (hθ_le i))).ne, hzi0⟩, hzi_arg⟩

/-- **Polysectorial Complex Differentiability of `holomorphicMvMellinInv`**: under `θ i ≤ π` and
sub-sectorial exponential decay, `holomorphicMvMellinInv a F` is `DifferentiableOn ℂ` on
`{z : Fin p → ℂ | ∀ i, z i ≠ 0 ∧ |(z i).arg| < θ i}`. -/
theorem differentiableOn_holomorphicMvMellinInv_of_exp_decay [CompleteSpace E]
    {p : ℕ} {a θ : Fin p → ℝ} {F : (Fin p → ℂ) → E} (hθ_le : ∀ i, θ i ≤ Real.pi)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|)) :
    DifferentiableOn ℂ (holomorphicMvMellinInv a F)
      {z : Fin p → ℂ | ∀ i, z i ≠ 0 ∧ |(z i).arg| < θ i} :=
  (analyticOnNhd_holomorphicMvMellinInv_of_exp_decay hθ_le hmeas hbd).differentiableOn

/-- **Real Analyticity of `mvMellinInv` on `posOrthant p`**: under `0 < θ i` and sub-sectorial
exponential decay, `mvMellinInv a F` is jointly real-analytic on `posOrthant p`. -/
theorem analyticOnNhd_real_mvMellinInv_of_exp_decay [CompleteSpace E]
    {p : ℕ} {a θ : Fin p → ℝ} {F : (Fin p → ℂ) → E} (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|)) :
    AnalyticOnNhd ℝ (mvMellinInv a F) (posOrthant p) := by
  let ι : (Fin p → ℝ) →L[ℝ] (Fin p → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hhol := analyticOnNhd_holomorphicMvMellinInv_slitPlane_of_exp_decay hmeas hbd
  intro x hx
  have hιx : ι x ∈ {z : Fin p → ℂ | ∀ i, z i ∈ Complex.slitPlane ∧ |(z i).arg| < θ i} := fun i ↦ by
    have hxi : 0 < x i := mem_posOrthant.mp hx i
    refine ⟨Complex.ofReal_mem_slitPlane.mpr hxi, ?_⟩
    dsimp only [ι, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
    rw [Complex.arg_ofReal_of_nonneg hxi.le, abs_zero]; exact hθ_pos i
  exact (((hhol (ι x) hιx).restrictScalars (𝕜 := ℝ)).comp (ι.analyticAt x)).congr <|
    Filter.eventually_of_mem ((isOpen_posOrthant p).mem_nhds hx) fun _ hy ↦
      holomorphicMvMellinInv_ofReal_eq_mvMellinInv a F hy

/-- **Smoothness of `mvMellinInv` on `posOrthant p`**: under `0 < θ i` and sub-sectorial
exponential decay, `mvMellinInv a F` is `ContDiffOn ℝ n` (in particular `ContDiffOn ℝ ⊤`) on
`posOrthant p`. -/
theorem contDiffOn_mvMellinInv_of_exp_decay [CompleteSpace E]
    {p : ℕ} {a θ : Fin p → ℝ} {F : (Fin p → ℂ) → E} {n : WithTop ℕ∞} (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|)) :
    ContDiffOn ℝ n (mvMellinInv a F) (posOrthant p) :=
  (analyticOnNhd_real_mvMellinInv_of_exp_decay hθ_pos hmeas hbd).contDiffOn_of_completeSpace

end CoordShiftAndSector

/-! ### 5. Concrete Benchmarks and Non-Vacuity Witnesses -/

section Benchmarks

private lemma hasMellin_exp_neg_1d {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s (Complex.Gamma s) := by
  have hconv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s :=
    (Complex.GammaIntegral_convergent hs).congr_fun (fun _ _ ↦ by dsimp only [smul_eq_mul]; ring)
      measurableSet_Ioi
  refine ⟨hconv, ?_⟩
  rw [Complex.Gamma_eq_integral hs]
  change (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) • (Real.exp (-t) : ℂ)) =
    ∫ t : ℝ in Set.Ioi 0, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- **Multivariate Gamma Product Benchmark**: for `0 < (u i).re`, `x ↦ ∏ i, (Real.exp (-x i) : ℂ)`
has multivariate Mellin transform `∏ i, Complex.Gamma (u i)`. -/
theorem hasMvMellin_prod_exp_neg {p : ℕ} {u : Fin p → ℂ} (hu : ∀ i, 0 < (u i).re) :
    HasMvMellin (fun x : Fin p → ℝ ↦ ∏ i : Fin p, (Real.exp (-x i) : ℂ)) u
      (∏ i : Fin p, Complex.Gamma (u i)) :=
  hasMvMellin_prod fun i ↦ hasMellin_exp_neg_1d (hu i)

/-- **Non-Convergence of Constants on `(0, ∞)^p` (`1 ≤ p`)**: the constant function `1 : ℂ` is not
multivariate Mellin-convergent at any `u : Fin p → ℂ` whenever `1 ≤ p`. -/
theorem not_mvMellinConvergent_const_one {p : ℕ} (hp : 1 ≤ p) (u : Fin p → ℂ) :
    ¬ MvMellinConvergent (fun _ : Fin p → ℝ ↦ (1 : ℂ)) u := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
  intro hconv
  rw [mvMellinConvergent_iff, IntegrableOn, posOrthant_def, volume_pi,
    Measure.restrict_pi_pi] at hconv
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let μ' : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ₀
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e (μ₀.prod μ') (Measure.pi fun _ : Fin (n + 1) ↦ μ₀) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) 0).symm
  have hprod_int : Integrable
      (fun q : ℝ × (Fin n → ℝ) ↦ ‖(∏ i : Fin (n + 1), (e q i : ℂ) ^ (u i - 1)) • (1 : ℂ)‖)
      (μ₀.prod μ') :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hconv.norm
  have hae_pos : ∀ᵐ x' : Fin n → ℝ ∂μ', ∀ j : Fin n, 0 < x' j := by
    have hmem : posOrthant n ∈ ae μ' := by
      rw [mem_ae_iff, posOrthant_def]; dsimp only [μ']
      have hcompl : (Set.univ.pi fun _ : Fin n ↦ Set.Ioi (0 : ℝ))ᶜ ⊆
          ⋃ j : Fin n, Set.univ.pi
            (Function.update (fun _ : Fin n ↦ (Set.univ : Set ℝ)) j (Set.Ioi (0 : ℝ))ᶜ) := by
        intro x' hx'
        simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
          not_forall] at hx'
        obtain ⟨j, hj⟩ := hx'
        refine Set.mem_iUnion.mpr ⟨j, fun k _ ↦ ?_⟩
        by_cases hkj : k = j
        · subst hkj; simpa using hj
        · simp [Function.update_of_ne hkj]
      refine measure_mono_null hcompl (measure_iUnion_null fun j ↦ ?_)
      rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [Function.update_self, μ₀, Measure.restrict_apply measurableSet_Ioi.compl,
        Set.compl_inter_self, measure_empty]
    filter_upwards [hmem] with x' hx' using mem_posOrthant.mp hx'
  have hμ'_ne : μ' ≠ 0 := by
    intro hzero
    have hcube : μ' (Set.univ.pi fun _ : Fin n ↦ Set.Ioc (1 : ℝ) 2) = 1 := by
      dsimp only [μ']; rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioi, max_eq_left zero_le_one,
        Real.volume_Ioc]
      norm_num
    rw [hzero, FunLike.coe_zero, Pi.zero_apply] at hcube
    exact zero_ne_one hcube
  have : NeZero μ' := ⟨hμ'_ne⟩
  obtain ⟨x', hx'_int, hx'_pos⟩ := (hprod_int.prod_left_ae.and hae_pos).exists
  let C : ℝ := ∏ j : Fin n, (x' j) ^ ((u j.succ).re - 1)
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx'_pos j) _
  have h1d : IntegrableOn (fun t : ℝ ↦ C * t ^ ((u 0).re - 1)) (Set.Ioi 0) volume := by
    refine hx'_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [e]
    rw [norm_smul, norm_one, mul_one, norm_prod, Fin.prod_univ_succ]
    have hhead : ‖((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        (t, x') 0 : ℂ) ^ (u 0 - 1)‖ = t ^ ((u 0).re - 1) := by
      simp [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have htail : (∏ j : Fin n,
        ‖((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (t, x') j.succ : ℂ) ^
          (u j.succ - 1)‖) = C :=
      Finset.prod_congr rfl fun j _ ↦ by simp [Complex.norm_cpow_eq_rpow_re_of_pos (hx'_pos j)]
    rw [hhead, htail, mul_comm]
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ ((u 0).re - 1)) (Set.Ioi 0) volume := by
    refine (h1d.const_mul C⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    field_simp [hC_pos.ne']
  have hgt : -1 < (u 0).re - 1 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp
      (hrpow.mono_set Set.Ioo_subset_Ioi_self)
  have hlt : (u 0).re - 1 < -1 :=
    (integrableOn_Ioi_rpow_iff zero_lt_one).mp (hrpow.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  linarith

/-- Non-vacuity witness for `differentiableOn_holomorphicMvMellinInv_of_exp_decay` and
`contDiffOn_mvMellinInv_of_exp_decay` via `F u = exp (∑ i, (u i) ^ 2)`. -/
theorem differentiableOn_holomorphicMvMellinInv_exp_sum_sq {p : ℕ} (a θ : Fin p → ℝ)
    (hθ_pos : ∀ i, 0 < θ i) (hθ_le : ∀ i, θ i ≤ Real.pi) :
    DifferentiableOn ℂ
      (holomorphicMvMellinInv a (fun u : Fin p → ℂ ↦ Complex.exp (∑ i : Fin p, (u i) ^ 2)))
      {z : Fin p → ℂ | ∀ i, z i ≠ 0 ∧ |(z i).arg| < θ i} ∧
    ContDiffOn ℝ ⊤
      (mvMellinInv a (fun u : Fin p → ℂ ↦ Complex.exp (∑ i : Fin p, (u i) ^ 2)))
      (posOrthant p) := by
  let F : (Fin p → ℂ) → ℂ := fun u ↦ Complex.exp (∑ i : Fin p, (u i) ^ 2)
  have hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume :=
    (by fun_prop : Continuous fun t : Fin p → ℝ ↦
      Complex.exp (∑ i : Fin p, ((a i : ℂ) + (t i : ℂ) * Complex.I) ^ 2)).aestronglyMeasurable
  have hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|) := fun η _ ↦ by
    refine ⟨Real.exp (∑ i : Fin p, ((a i) ^ 2 + (η i) ^ 2 / 4)), fun t ↦ ?_⟩
    dsimp only [F]; rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [Complex.re_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hre : (((a i : ℂ) + (t i : ℂ) * Complex.I) ^ 2).re = (a i) ^ 2 - (t i) ^ 2 := by
      simp [sq, mul_re, add_re, mul_im, add_im]
    rw [hre, ← sq_abs (t i)]
    have hsq1 : 0 ≤ (|t i| - η i / 2) ^ 2 := sq_nonneg _
    have _hsq2 : (|t i| - η i / 2) ^ 2 = |t i| ^ 2 - η i * |t i| + (η i) ^ 2 / 4 := by ring
    linarith
  exact ⟨differentiableOn_holomorphicMvMellinInv_of_exp_decay hθ_le hmeas hbd,
    contDiffOn_mvMellinInv_of_exp_decay hθ_pos hmeas hbd⟩

end Benchmarks

end MeasureTheory
