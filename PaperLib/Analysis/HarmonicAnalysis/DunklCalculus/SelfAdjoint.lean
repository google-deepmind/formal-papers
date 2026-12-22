module

public import PaperLib.Analysis.HarmonicAnalysis.DunklCalculus.AngularMomentum
public import PaperLib.Analysis.HarmonicAnalysis.DunklCalculus.InnerProduct

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Formal Self-Adjointness and Strict Definiteness of the Dunkl Dirichlet Form

On the compactly supported smooth regular test subspace
`LinearMap.range (testFunctionToSmoothMap d)` (`C_c^∞(Ω_d, ℂ)`) inside
`SmoothMap (regularLocusOpens d) ℂ` equipped with the weighted Dunkl sesquilinear inner product
`dunklInner μ` (`⟨· | ·⟩_μ`), this module establishes under standard Lean axioms:

1. Invariance of `LinearMap.range (testFunctionToSmoothMap d)` under the second-order and
   rotational Dunkl operators `dunklLaplacian` (`Δ_μ`), `dunklEuler` (`E_μ`), `classicalEuler`
   (`E_0`), `reflSum` (`S_μ`), `dunklAngular` (`J_{ij}`), and `dunklAngularSq` (`J²`).
2. Formal self-adjointness of `reflSum`, `dunklLaplacian`, `dunklAngular`, and `dunklAngularSq`,
   together with non-positivity of `⟨Δ_μ f | f⟩_μ` and nonnegativity of `⟨J² f | f⟩_μ`.
3. The formal adjoint identity `⟨E_μ g | f⟩_μ = -⟨g | (E_μ + d + 2 S_μ) f⟩_μ` and formal
   skew-adjointness of `E_μ + (d / 2) · 1 + S_μ`.
4. Vanishing `f = 0` for any `f ∈ LinearMap.range (testFunctionToSmoothMap d)` annihilated by a
   single Dunkl operator `D_i f = 0`, and strict positive-definiteness of the Dunkl Dirichlet
   energy `dunklDirichletEnergy μ f = Re ⟨-Δ_μ f | f⟩_μ` in dimension `d ≥ 1`.

## Main declarations

- `DunklCalculus.dunklLaplacian_mem_range_testFunction`,
  `DunklCalculus.dunklEuler_mem_range_testFunction`,
  `DunklCalculus.reflSum_mem_range_testFunction`,
  `DunklCalculus.dunklAngular_mem_range_testFunction`,
  `DunklCalculus.dunklAngularSq_mem_range_testFunction`.
- `DunklCalculus.dunklInner_reflSum_left`, `DunklCalculus.dunklInner_dunklLaplacian_left`,
  `DunklCalculus.dunklInner_dunklLaplacian_self_eq`,
  `DunklCalculus.dunklInner_dunklLaplacian_self_re_nonpos`,
  `DunklCalculus.dunklInner_dunklAngular_left`, `DunklCalculus.dunklInner_dunklAngularSq_left`,
  `DunklCalculus.dunklInner_dunklAngularSq_self_eq`,
  `DunklCalculus.dunklInner_dunklAngularSq_self_re_nonneg`,
  `DunklCalculus.dunklInner_dunklEuler_left`, `DunklCalculus.dunklInner_dunklEuler_shifted_left`.
- `DunklCalculus.eq_zero_of_mem_range_testFunction_of_dunklOp_eq_zero`,
  `DunklCalculus.dunklDirichletEnergy`, `DunklCalculus.dunklDirichletEnergy_eq_sum`,
  `DunklCalculus.dunklDirichletEnergy_nonneg`, `DunklCalculus.dunklDirichletEnergy_eq_zero_iff`,
  `DunklCalculus.dunklDirichletEnergy_pos_of_ne_zero`.

## References

* Christiane Quesne, *Dynamical and invariance algebras of the $d$-dimensional Dunkl-Coulomb
  problem*, arXiv:2410.07862 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace DunklCalculus

/-! ### Second-Order and Dynamical Operator Stability -/

section SecondOrderStability
variable {d : ℕ} (μ : Fin d → ℝ)

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `dunklLaplacian μ`. -/
theorem dunklLaplacian_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklLaplacian μ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [dunklLaplacian_def, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [sq, mul_apply_eq_comp]
  exact dunklOp_mem_range_testFunction μ i (dunklOp_mem_range_testFunction μ i hf)

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `dunklEuler μ`. -/
theorem dunklEuler_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklEuler μ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [dunklEuler_def, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mul_apply_eq_comp]
  exact coordOp_mem_range_testFunction i (dunklOp_mem_range_testFunction μ i hf)

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `classicalEuler d`. -/
theorem classicalEuler_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    classicalEuler d f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [← dunklEuler_zero_param]
  exact dunklEuler_mem_range_testFunction 0 hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `reflSum μ`. -/
theorem reflSum_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    reflSum μ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [reflSum_def, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (reflOp_mem_range_testFunction i hf)

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `dunklAngular μ i j`. -/
theorem dunklAngular_mem_range_testFunction (i j : Fin d)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklAngular μ i j f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [dunklAngular_def, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (coordOp_mem_range_testFunction i (dunklOp_mem_range_testFunction μ j hf))
    (coordOp_mem_range_testFunction j (dunklOp_mem_range_testFunction μ i hf)))

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `dunklAngularSq μ`. -/
theorem dunklAngularSq_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklAngularSq μ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [dunklAngularSq_def, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [sq, mul_apply_eq_comp]
  exact dunklAngular_mem_range_testFunction μ i j
    (dunklAngular_mem_range_testFunction μ i j hf)

end SecondOrderStability

/-! ### Symmetry of the Weighted Reflection Sum `reflSum` -/

/-- Formal self-adjointness `⟨S_μ g | f⟩_μ = ⟨g | S_μ f⟩_μ` of `reflSum μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_reflSum_left {d : ℕ} (μ : Fin d → ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (reflSum μ g) f = dunklInner μ g (reflSum μ f) := by
  rw [reflSum_def, LinearMap.sum_apply, LinearMap.sum_apply, dunklInner_sum_left μ _ _ hf,
    dunklInner_sum_right μ _ _ hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, dunklInner_smul_left, dunklInner_smul_right,
    Complex.conj_ofReal, dunklInner_reflOp_left]

/-! ### Formal Self-Adjointness of `Δ_μ`, `J_{ij}`, and `J²` and Adjoint of `E_μ` -/

section SelfAdjointness
variable {d : ℕ} (μ : Fin d → ℝ)

/-- Polarized Dirichlet integration-by-parts identity
`⟨Δ_μ g | f⟩_μ = -∑ i, ⟨D_i g | D_i f⟩_μ` on `LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklLaplacian_eq_neg_sum {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklLaplacian μ g) f =
      -∑ i : Fin d, dunklInner μ (dunklOp μ i g) (dunklOp μ i f) := by
  rw [dunklLaplacian_def, LinearMap.sum_apply, dunklInner_sum_left μ _ _ hf,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, mul_apply_eq_comp]
  exact dunklInner_dunklOp_left μ i (dunklOp_mem_range_testFunction μ i hg) hf

/-- Formal self-adjointness `⟨Δ_μ g | f⟩_μ = ⟨g | Δ_μ f⟩_μ` of `dunklLaplacian μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklLaplacian_left {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklLaplacian μ g) f = dunklInner μ g (dunklLaplacian μ f) := by
  rw [dunklInner_dunklLaplacian_eq_neg_sum μ hg hf, dunklLaplacian_def, LinearMap.sum_apply,
    dunklInner_sum_right μ _ _ hg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, mul_apply_eq_comp,
    dunklInner_dunklOp_left μ i hg (dunklOp_mem_range_testFunction μ i hf), neg_neg]

/-- Quadratic-form identity `⟨Δ_μ f | f⟩_μ = -∑ i, ⟨D_i f | D_i f⟩_μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklLaplacian_self_eq {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklLaplacian μ f) f =
      -∑ i : Fin d, dunklInner μ (dunklOp μ i f) (dunklOp μ i f) :=
  dunklInner_dunklLaplacian_eq_neg_sum μ hf hf

/-- Non-positivity `Re ⟨Δ_μ f | f⟩_μ ≤ 0` of `dunklLaplacian μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklLaplacian_self_re_nonpos {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    (dunklInner μ (dunklLaplacian μ f) f).re ≤ 0 := by
  rw [dunklInner_dunklLaplacian_self_eq μ hf, Complex.neg_re, Complex.re_sum]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ dunklInner_self_re_nonneg μ (dunklOp μ i f))

/-- Reality `Im ⟨Δ_μ f | f⟩_μ = 0` of the Dunkl Laplacian quadratic form on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklLaplacian_self_im {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    (dunklInner μ (dunklLaplacian μ f) f).im = 0 := by
  rw [dunklInner_dunklLaplacian_self_eq μ hf, Complex.neg_im, Complex.im_sum,
    Finset.sum_eq_zero fun i _ ↦ dunklInner_self_im μ (dunklOp μ i f), neg_zero]

/-- Formal self-adjointness `⟨J_{ij} g | f⟩_μ = ⟨g | J_{ij} f⟩_μ` of `dunklAngular μ i j` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklAngular_left (i j : Fin d) {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklAngular μ i j g) f = dunklInner μ g (dunklAngular μ i j f) := by
  have hcomm : dunklOp μ j * coordOp d i - dunklOp μ i * coordOp d j =
      coordOp d i * dunklOp μ j - coordOp d j * dunklOp μ i := by
    rw [dunklOp_mul_coordOp, dunklOp_mul_coordOp]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; abel
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, add_zero]
  rw [dunklAngular_def, LinearMap.smul_apply, LinearMap.smul_apply, dunklInner_smul_left,
    dunklInner_smul_right, LinearMap.sub_apply, dunklInner_sub_left μ hf, mul_apply_eq_comp,
    mul_apply_eq_comp, dunklInner_coordOp_left, dunklInner_coordOp_left,
    dunklInner_dunklOp_left μ j hg (coordOp_mem_range_testFunction i hf),
    dunklInner_dunklOp_left μ i hg (coordOp_mem_range_testFunction j hf),
    ← mul_apply_eq_comp (dunklOp μ j), ← mul_apply_eq_comp (dunklOp μ i)]
  have hsub : -dunklInner μ g ((dunklOp μ j * coordOp d i) f) -
      -dunklInner μ g ((dunklOp μ i * coordOp d j) f) =
      -dunklInner μ g ((dunklOp μ j * coordOp d i - dunklOp μ i * coordOp d j) f) := by
    rw [LinearMap.sub_apply, dunklInner_sub_right μ hg]; ring
  have hI : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  rw [hI, hsub, hcomm]; ring

/-- Polarized angular quadratic-form identity
`⟨J² g | f⟩_μ = (1 / 2) ∑ i, ∑ j, ⟨J_{ij} g | J_{ij} f⟩_μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklAngularSq_eq_sum {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklAngularSq μ g) f =
      (2 : ℂ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
        dunklInner μ (dunklAngular μ i j g) (dunklAngular μ i j f) := by
  have h2 : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp [map_ofNat]
  rw [dunklAngularSq_def, LinearMap.smul_apply, dunklInner_smul_left, h2, LinearMap.sum_apply,
    dunklInner_sum_left μ _ _ hf]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.sum_apply, dunklInner_sum_left μ _ _ hf]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, mul_apply_eq_comp]
  exact dunklInner_dunklAngular_left μ i j (dunklAngular_mem_range_testFunction μ i j hg) hf

/-- Formal self-adjointness `⟨J² g | f⟩_μ = ⟨g | J² f⟩_μ` of `dunklAngularSq μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklAngularSq_left {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklAngularSq μ g) f = dunklInner μ g (dunklAngularSq μ f) := by
  rw [dunklInner_dunklAngularSq_eq_sum μ hg hf, dunklAngularSq_def, LinearMap.smul_apply,
    dunklInner_smul_right, LinearMap.sum_apply, dunklInner_sum_right μ _ _ hg]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.sum_apply, dunklInner_sum_right μ _ _ hg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, mul_apply_eq_comp,
    dunklInner_dunklAngular_left μ i j hg (dunklAngular_mem_range_testFunction μ i j hf)]

/-- Quadratic-form identity `⟨J² f | f⟩_μ = (1 / 2) ∑ i, ∑ j, ⟨J_{ij} f | J_{ij} f⟩_μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklAngularSq_self_eq {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklAngularSq μ f) f =
      (2 : ℂ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
        dunklInner μ (dunklAngular μ i j f) (dunklAngular μ i j f) :=
  dunklInner_dunklAngularSq_eq_sum μ hf hf

/-- Nonnegativity `0 ≤ Re ⟨J² f | f⟩_μ` of `dunklAngularSq μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklAngularSq_self_re_nonneg {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    0 ≤ (dunklInner μ (dunklAngularSq μ f) f).re := by
  have h2 : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [dunklInner_dunklAngularSq_self_eq μ hf, h2, Complex.re_ofReal_mul, Complex.re_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun j _ ↦ dunklInner_self_re_nonneg μ (dunklAngular μ i j f)

/-- Reality `Im ⟨J² f | f⟩_μ = 0` of `dunklAngularSq μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklAngularSq_self_im {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    (dunklInner μ (dunklAngularSq μ f) f).im = 0 := by
  have h2 : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [dunklInner_dunklAngularSq_self_eq μ hf, h2, Complex.im_ofReal_mul, Complex.im_sum,
    Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun j _ ↦ dunklInner_self_im μ (dunklAngular μ i j f)

/-- Formal adjoint identity `⟨E_μ g | f⟩_μ = -⟨g | (E_μ + d · 1 + 2 S_μ) f⟩_μ` for `dunklEuler μ`
on `LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklEuler_left {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklEuler μ g) f =
      -dunklInner μ g ((dunklEuler μ + (d : ℂ) • 1 + (2 : ℂ) • reflSum μ) f) := by
  have hsum : (∑ i : Fin d, dunklOp μ i * coordOp d i) =
      dunklEuler μ + (d : ℂ) • 1 + (2 : ℂ) • reflSum μ := by
    have hterm : ∀ i : Fin d, dunklOp μ i * coordOp d i =
        coordOp d i * dunklOp μ i + 1 + (2 : ℂ) • ((μ i : ℂ) • reflOp d i) := fun i ↦ by
      rw [dunklOp_mul_coordOp]; simp only [↓reduceIte, smul_smul, ← add_assoc]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← dunklEuler_def, ← reflSum_def,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  nth_rw 1 [dunklEuler_def]
  rw [LinearMap.sum_apply, dunklInner_sum_left μ _ _ hf]
  have hpt : ∀ i : Fin d, dunklInner μ ((coordOp d i * dunklOp μ i) g) f =
      -dunklInner μ g ((dunklOp μ i * coordOp d i) f) := fun i ↦ by
    rw [mul_apply_eq_comp, dunklInner_coordOp_left,
      dunklInner_dunklOp_left μ i hg (coordOp_mem_range_testFunction i hf), mul_apply_eq_comp]
  simp only [hpt, Finset.sum_neg_distrib, ← dunklInner_sum_right μ _ _ hg, ← LinearMap.sum_apply,
    hsum]

/-- Formal skew-adjointness of `E_μ + (d / 2) · 1 + S_μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklEuler_shifted_left {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ ((dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) g) f =
      -dunklInner μ g ((dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) f) := by
  have hd : starRingEnd ℂ ((d : ℂ) / 2) = (d : ℂ) / 2 := by simp [map_ofNat]
  have hlhs : dunklInner μ ((dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) g) f =
      -dunklInner μ g (dunklEuler μ f) - ((d : ℂ) / 2) * dunklInner μ g f -
        dunklInner μ g (reflSum μ f) := by
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      dunklInner_add_left μ hf, dunklInner_add_left μ hf, dunklInner_smul_left, hd,
      dunklInner_dunklEuler_left μ hg hf, dunklInner_reflSum_left μ hg hf,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, dunklInner_add_right μ hg, dunklInner_add_right μ hg,
      dunklInner_smul_right, dunklInner_smul_right]
    ring
  have hrhs : dunklInner μ g ((dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ) f) =
      dunklInner μ g (dunklEuler μ f) + ((d : ℂ) / 2) * dunklInner μ g f +
        dunklInner μ g (reflSum μ f) := by
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      dunklInner_add_right μ hg, dunklInner_add_right μ hg, dunklInner_smul_right]
  rw [hlhs, hrhs]
  ring

end SelfAdjointness

/-! ### Strict Definiteness of the Dunkl Dirichlet Form -/

private theorem rayCurve_mem_regularLocus {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ regularLocus d) (i : Fin d) {u : ℝ} (hu : 0 < u) :
    x + ((u - 1) * x i) • EuclideanSpace.single i (1 : ℝ) ∈ regularLocus d := by
  refine mem_regularLocus_iff.mpr fun j ↦ ?_
  have hxj : x j ≠ 0 := mem_regularLocus_iff.mp hx j
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    have heq : x j + (u - 1) * x j * 1 = u * x j := by ring
    simp only [↓reduceIte, heq]
    exact mul_ne_zero hu.ne' hxj
  · simp [hji, hxj]

private theorem eq_zero_of_mem_range_testFunction_of_partialOp_eq {d : ℕ} (i : Fin d)
    {h : SmoothMap (regularLocusOpens d) ℂ}
    (hh : h ∈ LinearMap.range (testFunctionToSmoothMap d)) (a : ℝ)
    (hp : ∀ y : regularLocusOpens d, partialOp d i h y = -(a : ℂ) * (y.val i : ℂ)⁻¹ * h y) :
    h = 0 := by
  refine SmoothMap.ext fun x ↦ ?_
  rw [IsZeroApply.zero_apply]
  have hx : x.val ∈ regularLocus d := mem_regularLocusOpens_iff_mem_regularLocus.mp x.property
  have hx_coord : ∀ j, x.val j ≠ 0 := mem_regularLocus_iff.mp hx
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ x.val + ((u - 1) * x.val i) • v
  let Ψ : ℝ → ℂ := fun u ↦ ((u ^ a : ℝ) : ℂ) * h.extend (γ u)
  have hγ1 : γ 1 = x.val := by simp [γ]
  have hΨ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Ψ 0 u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hγu : γ u ∈ regularLocus d := rayCurve_mem_regularLocus hx i hu_pos
    have hγuo : γ u ∈ regularLocusOpens d := mem_regularLocusOpens_iff_mem_regularLocus.mpr hγu
    let y : regularLocusOpens d := ⟨γ u, hγuo⟩
    have hd_γ : HasDerivAt γ (x.val i • v) u := by
      have hd_lin : HasDerivAt (fun t : ℝ ↦ (t - 1) * x.val i) (1 * x.val i) u :=
        ((hasDerivAt_id u).sub_const 1).mul_const (x.val i)
      rw [one_mul] at hd_lin
      simpa [γ] using (hd_lin.smul_const v).const_add x.val
    have hd_h : HasDerivAt (fun t : ℝ ↦ h.extend (γ t))
        ((x.val i : ℂ) * partialOp d i h y) u := by
      have hdf :=
        ((h.contDiffAt_extend hγuo).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hd_γ
      refine hdf.congr_deriv ?_
      rw [ContinuousLinearMap.map_smul, Complex.real_smul, partialOp_apply]
    have hd_pow : HasDerivAt (fun t : ℝ ↦ ((t ^ a : ℝ) : ℂ))
        ((a * u ^ (a - 1) : ℝ) : ℂ) u := by
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
        (Real.hasDerivAt_rpow_const (p := a) (Or.inl hu_pos.ne'))
      exact hc.congr_deriv (by simp)
    refine (hd_pow.mul hd_h).congr_deriv ?_
    have hγui : γ u i = u * x.val i := by
      simp only [γ, v, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]
      ring
    have hxi_ne : (x.val i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx_coord i)
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hrpow : u ^ (a - 1) = u ^ a * u⁻¹ := by
      rw [Real.rpow_sub hu_pos, Real.rpow_one, div_eq_mul_inv]
    rw [SmoothMap.extend_apply_of_mem _ hγuo, hp y, hrpow]
    dsimp only [y]
    rw [hγui]
    push_cast
    field_simp [hxi_ne, hu_ne]
    ring
  have hΨ_diff : DifferentiableOn ℝ Ψ (Set.Ioi 0) :=
    fun u hu ↦ (hΨ_deriv u hu).differentiableAt.differentiableWithinAt
  have hΨ_d0 : Set.EqOn (deriv Ψ) 0 (Set.Ioi 0) := fun u hu ↦ (hΨ_deriv u hu).deriv
  obtain ⟨R, hR⟩ :=
    (hasCompactSupport_extend_of_mem_range_testFunction hh).isBounded.subset_ball 0
  have hxi_abs : 0 < |x.val i| := abs_pos.mpr (hx_coord i)
  let u₀ : ℝ := max 1 ((max R 0 + 1) / |x.val i|)
  have hu₀_pos : u₀ ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hγu₀_zero : h.extend (γ u₀) = 0 := by
    refine Function.notMem_support.mp fun hs ↦ ?_
    have hlt : ‖γ u₀‖ < R := by simpa using hR (subset_tsupport h.extend hs)
    have hcoord : |γ u₀ i| ≤ ‖γ u₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ u₀) i
    have hγu₀i : γ u₀ i = u₀ * x.val i := by
      simp only [γ, v, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul]
      ring
    have hge : max R 0 + 1 ≤ u₀ * |x.val i| := by
      have hle : (max R 0 + 1) / |x.val i| ≤ u₀ := le_max_right _ _
      exact (div_le_iff₀ hxi_abs).mp hle
    rw [hγu₀i, abs_mul, abs_of_pos hu₀_pos] at hcoord
    linarith [le_max_left R 0]
  have hconst : Ψ 1 = Ψ u₀ :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hΨ_diff hΨ_d0
      (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one) hu₀_pos
  simpa [Ψ, hγ1, hγu₀_zero, SmoothMap.extend_coe] using hconst

/-- If `f ∈ LinearMap.range (testFunctionToSmoothMap d)` satisfies `dunklOp μ i f = 0` for some
coordinate index `i : Fin d`, then `f = 0`. -/
theorem eq_zero_of_mem_range_testFunction_of_dunklOp_eq_zero {d : ℕ} {μ : Fin d → ℝ} {i : Fin d}
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) (hDf : dunklOp μ i f = 0) :
    f = 0 := by
  let fp : SmoothMap (regularLocusOpens d) ℂ := ((2 : ℂ)⁻¹) • ((1 + reflOp d i) f)
  let fm : SmoothMap (regularLocusOpens d) ℂ := ((2 : ℂ)⁻¹) • ((1 - reflOp d i) f)
  have hfp_mem : fp ∈ LinearMap.range (testFunctionToSmoothMap d) := by
    dsimp only [fp]
    rw [LinearMap.add_apply, one_apply_eq_self]
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _ hf (reflOp_mem_range_testFunction i hf))
  have hfm_mem : fm ∈ LinearMap.range (testFunctionToSmoothMap d) := by
    dsimp only [fm]
    rw [LinearMap.sub_apply, one_apply_eq_self]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ hf (reflOp_mem_range_testFunction i hf))
  have hsum : fp + fm = f := by
    refine SmoothMap.ext fun x ↦ ?_
    simp only [fp, fm, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
      IsAddApply.add_apply, IsSubApply.sub_apply, IsSMulApply.smul_apply]
    ring
  have hDRf : dunklOp μ i (reflOp d i f) = 0 := by
    have hac : dunklOp μ i (reflOp d i f) = -reflOp d i (dunklOp μ i f) := by
      have h := congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L f)
        (reflOp_mul_dunklOp_self μ i)
      simpa only [mul_apply_eq_comp, LinearMap.neg_apply] using (neg_eq_iff_eq_neg.mp h.symm)
    rw [hac, hDf, map_zero, neg_zero]
  have hDfp : dunklOp μ i fp = 0 := by
    dsimp only [fp]
    rw [LinearMap.add_apply, one_apply_eq_self, map_smul, map_add, hDf, hDRf, add_zero, smul_zero]
  have hDfm : dunklOp μ i fm = 0 := by
    dsimp only [fm]
    rw [LinearMap.sub_apply, one_apply_eq_self, map_smul, map_sub, hDf, hDRf, sub_zero, smul_zero]
  have hRfp : reflOp d i fp = fp := by
    dsimp only [fp]
    rw [map_smul, LinearMap.add_apply, one_apply_eq_self, map_add, ← mul_apply_eq_comp,
      reflOp_mul_self, one_apply_eq_self, add_comm]
  have hRfm : reflOp d i fm = -fm := by
    dsimp only [fm]
    rw [map_smul, LinearMap.sub_apply, one_apply_eq_self, map_sub, ← mul_apply_eq_comp,
      reflOp_mul_self, one_apply_eq_self, ← smul_neg, neg_sub]
  have hfp_zero : fp = 0 := by
    refine eq_zero_of_mem_range_testFunction_of_partialOp_eq i hfp_mem 0 fun y ↦ ?_
    have hp : partialOp d i fp = 0 := by rw [← dunklOp_of_reflOp_eq μ hRfp, hDfp]
    simp [hp]
  have hfm_zero : fm = 0 := by
    refine eq_zero_of_mem_range_testFunction_of_partialOp_eq i hfm_mem (2 * μ i) fun y ↦ ?_
    have h0 : dunklOp μ i fm y = 0 := by simp [hDfm]
    rw [dunklOp_def, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self, hRfm, sub_neg_eq_add, IsAddApply.add_apply,
      IsSMulApply.smul_apply, coordInvOp_apply, IsAddApply.add_apply] at h0
    push_cast
    linear_combination h0
  rw [← hsum, hfp_zero, hfm_zero, add_zero]

/-- The Dunkl Dirichlet energy `ℰ_μ(f) = Re ⟨-Δ_μ f | f⟩_μ` of
`f : SmoothMap (regularLocusOpens d) ℂ`. -/
def dunklDirichletEnergy {d : ℕ} (μ : Fin d → ℝ) (f : SmoothMap (regularLocusOpens d) ℂ) : ℝ :=
  (dunklInner μ (-dunklLaplacian μ f) f).re

/-- Definitional formula `dunklDirichletEnergy μ f = (dunklInner μ (-dunklLaplacian μ f) f).re`.
-/
theorem dunklDirichletEnergy_def {d : ℕ} (μ : Fin d → ℝ) (f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklDirichletEnergy μ f = (dunklInner μ (-dunklLaplacian μ f) f).re := by rfl

section DirichletBasic
variable {d : ℕ} (μ : Fin d → ℝ)

@[simp] theorem dunklDirichletEnergy_zero : dunklDirichletEnergy μ 0 = 0 := by
  rw [dunklDirichletEnergy_def, map_zero, neg_zero, dunklInner_zero_left, Complex.zero_re]

@[simp] theorem dunklDirichletEnergy_neg (f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklDirichletEnergy μ (-f) = dunklDirichletEnergy μ f := by
  rw [dunklDirichletEnergy_def, dunklDirichletEnergy_def, map_neg, neg_neg, dunklInner_neg_right,
    ← dunklInner_neg_left]

/-- Quadratic homogeneity `ℰ_μ(c • f) = ‖c‖² ℰ_μ(f)` under complex scalar multiplication. -/
theorem dunklDirichletEnergy_smul (c : ℂ) (f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklDirichletEnergy μ (c • f) = Complex.normSq c * dunklDirichletEnergy μ f := by
  rw [dunklDirichletEnergy_def, dunklDirichletEnergy_def, map_smul, ← smul_neg,
    dunklInner_smul_left, dunklInner_smul_right, ← mul_assoc, mul_comm (starRingEnd ℂ c) c,
    Complex.mul_conj, Complex.re_ofReal_mul]

/-- On `LinearMap.range (testFunctionToSmoothMap d)`, `⟨-Δ_μ f | f⟩_μ` is purely real and equals
`(dunklDirichletEnergy μ f : ℂ)`. -/
theorem coe_dunklDirichletEnergy {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    (dunklDirichletEnergy μ f : ℂ) = dunklInner μ (-dunklLaplacian μ f) f :=
  Complex.ext (by simp [dunklDirichletEnergy_def])
    (by rw [Complex.ofReal_im, dunklInner_neg_left, Complex.neg_im,
      dunklInner_dunklLaplacian_self_im μ hf, neg_zero])

/-- Sum-of-squares expansion `ℰ_μ(f) = ∑ i, Re ⟨D_i f | D_i f⟩_μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklDirichletEnergy_eq_sum {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklDirichletEnergy μ f =
      ∑ i : Fin d, (dunklInner μ (dunklOp μ i f) (dunklOp μ i f)).re := by
  rw [dunklDirichletEnergy_def, dunklInner_neg_left, dunklInner_dunklLaplacian_self_eq μ hf,
    neg_neg, Complex.re_sum]

/-- Nonnegativity `0 ≤ dunklDirichletEnergy μ f` on `LinearMap.range (testFunctionToSmoothMap d)`
for every `d ≥ 0`. -/
theorem dunklDirichletEnergy_nonneg {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    0 ≤ dunklDirichletEnergy μ f := by
  rw [dunklDirichletEnergy_eq_sum μ hf]
  exact Finset.sum_nonneg fun i _ ↦ dunklInner_self_re_nonneg μ (dunklOp μ i f)

end DirichletBasic

section DirichletStrict
variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

/-- Strict definiteness of the Dunkl Dirichlet form in dimension `d ≥ 1`: for
`f ∈ LinearMap.range (testFunctionToSmoothMap d)`, `dunklDirichletEnergy μ f = 0 ↔ f = 0`. -/
theorem dunklDirichletEnergy_eq_zero_iff {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklDirichletEnergy μ f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    rw [dunklDirichletEnergy_eq_sum μ hf] at h0
    have hi0 : (dunklInner μ (dunklOp μ 0 f) (dunklOp μ 0 f)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ ↦ dunklInner_self_re_nonneg μ (dunklOp μ i f)).mp h0 0 (Finset.mem_univ 0)
    have hD0_inner : dunklInner μ (dunklOp μ 0 f) (dunklOp μ 0 f) = 0 := by
      rw [dunklInner_self_eq_ofReal_re, hi0, Complex.ofReal_zero]
    have hD0 : dunklOp μ 0 f = 0 :=
      (dunklInner_self_eq_zero_iff μ (dunklOp_mem_range_testFunction μ 0 hf)).mp hD0_inner
    exact eq_zero_of_mem_range_testFunction_of_dunklOp_eq_zero hf hD0
  · rintro rfl
    exact dunklDirichletEnergy_zero μ

/-- Strict positivity `0 < dunklDirichletEnergy μ f` for nonzero
`f ∈ LinearMap.range (testFunctionToSmoothMap d)` in dimension `d ≥ 1`. -/
theorem dunklDirichletEnergy_pos_of_ne_zero {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) (hne : f ≠ 0) :
    0 < dunklDirichletEnergy μ f :=
  lt_of_le_of_ne (dunklDirichletEnergy_nonneg μ hf) fun h0 ↦
    hne ((dunklDirichletEnergy_eq_zero_iff μ hf).mp h0.symm)

/-- Non-vacuity witness: in every positive dimension `d ≥ 1`, there exists
`f ∈ LinearMap.range (testFunctionToSmoothMap d)` with `0 < dunklDirichletEnergy μ f`. -/
theorem exists_mem_range_testFunction_dunklDirichletEnergy_pos :
    ∃ f : SmoothMap (regularLocusOpens d) ℂ,
      f ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ 0 < dunklDirichletEnergy μ f := by
  obtain ⟨f, hf, hf_ne⟩ := exists_ne_zero_mem_range_testFunction d
  exact ⟨f, hf, dunklDirichletEnergy_pos_of_ne_zero μ hf hf_ne⟩

end DirichletStrict

/-- Dimension-zero sharpness witness: when `d = 0`,
`LinearMap.range (testFunctionToSmoothMap 0)` contains a nonzero function `f` whose Dunkl
Dirichlet energy vanishes, showing `[NeZero d]` in `dunklDirichletEnergy_eq_zero_iff` cannot be
omitted. -/
theorem exists_mem_range_testFunction_ne_zero_and_dunklDirichletEnergy_eq_zero_zero
    (μ : Fin 0 → ℝ) :
    ∃ f : SmoothMap (regularLocusOpens 0) ℂ,
      f ∈ LinearMap.range (testFunctionToSmoothMap 0) ∧
        f ≠ 0 ∧ dunklDirichletEnergy μ f = 0 := by
  obtain ⟨f, hf, hf_ne⟩ := exists_ne_zero_mem_range_testFunction 0
  refine ⟨f, hf, hf_ne, ?_⟩
  rw [dunklDirichletEnergy_eq_sum μ hf]
  simp

end DunklCalculus
