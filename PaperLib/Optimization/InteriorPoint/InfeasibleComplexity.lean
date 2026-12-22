module

public import PaperLib.Optimization.InteriorPoint.StandardFormQP

/-!
# Infeasible Path-Following Complexity and Inexact Neighbourhood Preservation

Reusable central-path neighbourhood preservation and polynomial iteration-complexity theory for
primal–dual interior-point methods, complementing `StandardFormQP`:

1. **Inexact-direction neighbourhood preservation**: explicit minimum stepsize
   `minInexactStepsize`, positivity/upper bounds (`minInexactStepsize_pos`,
   `minInexactStepsize_le_one`, `minInexactStepsize_lt_inv`), relative-ratio quadratic bounds
   (`abs_mul_le_of_relRatio_le`, `abs_dotProduct_le_of_relRatio_le`), and full-step
   neighbourhood/Armijo/lower-complementarity preservation (`inexact_step_inequalities`).
2. **Wright Chapter 6 infeasible LP complexity**: orthogonal ray alignment
   (`infeasible_ray_orthogonality`), iterate `ℓ₁` norm bound `wrightC1` (`wright_lemma_6_3`),
   scaled Newton-direction norm and second-order bounds `wrightC2` (`wright_lemma_6_5`), and
   infeasible neighbourhood preservation and complementarity decrease for `wrightMinStepsize`
   (`wright_lemma_6_7`).
3. **Generic starting-point `O(n³)` bound & geometric Armijo complexity**: explicit box-start
   bounds `generic_start_wrightC1_le`, `generic_start_wrightC2_le`, and
   `generic_start_wrightMinStepsize_ge`, geometric decay `armijo_geometric_decay`, logarithmic
   iteration complexity `armijo_geometric_iter_bound`, and concrete `Fin 2` non-vacuity and
   sharpness witnesses.

## Main declarations

- Inexact-direction stepsize & neighbourhood preservation:
  `Optimization.InteriorPoint.minInexactStepsize`,
  `Optimization.InteriorPoint.minInexactStepsize_def`,
  `Optimization.InteriorPoint.minInexactStepsize_pos`,
  `Optimization.InteriorPoint.minInexactStepsize_le_one`,
  `Optimization.InteriorPoint.minInexactStepsize_lt_inv`,
  `Optimization.InteriorPoint.abs_mul_le_of_relRatio_le`,
  `Optimization.InteriorPoint.abs_dotProduct_le_of_relRatio_le`,
  `Optimization.InteriorPoint.inexact_step_inequalities`.
- Wright Chapter 6 infeasible LP lemmas:
  `Optimization.InteriorPoint.wrightC1`,
  `Optimization.InteriorPoint.wrightC1_def`,
  `Optimization.InteriorPoint.wrightC2`,
  `Optimization.InteriorPoint.wrightC2_def`,
  `Optimization.InteriorPoint.infeasible_ray_orthogonality`,
  `Optimization.InteriorPoint.wright_lemma_6_3`,
  `Optimization.InteriorPoint.wright_lemma_6_5`,
  `Optimization.InteriorPoint.wrightMinStepsize`,
  `Optimization.InteriorPoint.wrightMinStepsize_def`,
  `Optimization.InteriorPoint.wrightMinStepsize_pos`,
  `Optimization.InteriorPoint.wrightMinStepsize_le_one`,
  `Optimization.InteriorPoint.wright_lemma_6_7`.
- Generic starting-point `O(n³)` & Armijo geometric complexity:
  `Optimization.InteriorPoint.generic_start_wrightC1_le`,
  `Optimization.InteriorPoint.generic_start_wrightC2_le`,
  `Optimization.InteriorPoint.generic_start_wrightMinStepsize_ge`,
  `Optimization.InteriorPoint.armijo_geometric_decay`,
  `Optimization.InteriorPoint.armijo_geometric_iter_bound`.
- Concrete witnesses:
  `Optimization.InteriorPoint.exists_inexact_step_fin_two`,
  `Optimization.InteriorPoint.exists_not_inexact_step_of_sigma_ge_fin_two`,
  `Optimization.InteriorPoint.exists_wright_step_fin_two`,
  `Optimization.InteriorPoint.exists_not_wright_step_beyond_minStepsize_fin_two`,
  `Optimization.InteriorPoint.exists_armijo_geometric_iter_bound`,
  `Optimization.InteriorPoint.exists_not_armijo_geometric_before_bound`.

## References

* Filippo Zanetti, Jacek Gondzio, *A new stopping criterion for Krylov solvers applied in
  Interior Point Methods*, arXiv:2106.16090 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Optimization.InteriorPoint

/-! ### 1. Inexact-Direction Neighbourhood Preservation and Minimum Stepsizes -/

section InexactStepsize

/-- Explicit minimum stepsize preserving the symmetric central-path neighbourhood, an Armijo
complementarity decrease of rate `0.01`, and a lower complementarity rate `1 - ω * α` under
relative direction bounds `|dx j / x j| ≤ M` and `|ds j / s j| ≤ M`. -/
@[expose] noncomputable def minInexactStepsize (γ σMin σMax δ M : ℝ) : ℝ :=
  min (σMin * γ * (1 - γ) / (M ^ 2 * (1 + γ ^ 2)))
    (min (σMin * (1 - γ) / (2 * M ^ 2))
      (min ((0.99 - σMax) / M ^ 2) (min (δ / M ^ 2) 1)))

/-- Definitional unfolding of `minInexactStepsize`. -/
theorem minInexactStepsize_def (γ σMin σMax δ M : ℝ) :
    minInexactStepsize γ σMin σMax δ M =
      min (σMin * γ * (1 - γ) / (M ^ 2 * (1 + γ ^ 2)))
        (min (σMin * (1 - γ) / (2 * M ^ 2))
          (min ((0.99 - σMax) / M ^ 2) (min (δ / M ^ 2) 1))) := rfl

/-- `minInexactStepsize` is strictly positive under `0 < γ < 1`, `0 < δ`, `0 < σMin`,
`σMax < 0.99`, and `0 < M`. -/
theorem minInexactStepsize_pos {γ σMin σMax δ M : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ) (hσMin : 0 < σMin) (hσMax : σMax < 0.99)
    (hM : 0 < M) :
    0 < minInexactStepsize γ σMin σMax δ M := by
  rw [minInexactStepsize_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ zero_lt_one)))
  · exact div_pos (mul_pos (mul_pos hσMin hγ0) h1γ) (mul_pos hM2 (by positivity))
  · exact div_pos (mul_pos hσMin h1γ) (by positivity)
  · exact div_pos (sub_pos.mpr hσMax) hM2
  · exact div_pos hδ hM2

/-- `minInexactStepsize` is always at most `1`. -/
theorem minInexactStepsize_le_one (γ σMin σMax δ M : ℝ) :
    minInexactStepsize γ σMin σMax δ M ≤ 1 := by
  rw [minInexactStepsize_def]
  exact le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

/-- `minInexactStepsize` is strictly less than `1 / M` when `0 ≤ σMax` and `0 < M`. -/
theorem minInexactStepsize_lt_inv {γ σMin σMax δ M : ℝ}
    (hσMax0 : 0 ≤ σMax) (hM : 0 < M) :
    minInexactStepsize γ σMin σMax δ M < 1 / M := by
  by_cases hM1 : M < 1
  · exact lt_of_le_of_lt (minInexactStepsize_le_one γ σMin σMax δ M) ((one_lt_div hM).mpr hM1)
  · have hMge : 1 ≤ M := le_of_not_gt hM1
    have hinv : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le hM (by nlinarith)
    have hle : minInexactStepsize γ σMin σMax δ M ≤ (0.99 - σMax) / M ^ 2 := by
      rw [minInexactStepsize_def]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hlt : (0.99 - σMax) / M ^ 2 < 1 / M ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hM)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt hinv)

private lemma abs_mul_le_rel_sq_mul {a b da db M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hda : |da / a| ≤ M) (hdb : |db / b| ≤ M) :
    |da * db| ≤ M ^ 2 * (a * b) := by
  have hane : a ≠ 0 := ha.ne'
  have hbne : b ≠ 0 := hb.ne'
  have hab : 0 < a * b := mul_pos ha hb
  have heq : da * db = (da / a) * (db / b) * (a * b) := by field_simp
  rw [heq, abs_mul, abs_mul, abs_of_pos hab]
  have hprod : |da / a| * |db / b| ≤ M ^ 2 := by
    rw [sq]
    exact mul_le_mul hda hdb (abs_nonneg _) (le_trans (abs_nonneg _) hda)
  exact mul_le_mul_of_nonneg_right hprod hab.le

/-- Coordinatewise quadratic perturbation bound from relative step bounds `|dx j / x j| ≤ M`,
`|ds j / s j| ≤ M` and upper complementarity bound `x j * s j ≤ μ / γ`. -/
theorem abs_mul_le_of_relRatio_le {n : Type*} {x s dx ds : n → ℝ} {γ μ M : ℝ}
    (hxs : ∀ j, 0 < x j ∧ 0 < s j) (hupper : ∀ j, x j * s j ≤ μ / γ)
    (hrel : ∀ j, |dx j / x j| ≤ M ∧ |ds j / s j| ≤ M) (j : n) :
    |dx j * ds j| ≤ M ^ 2 * μ / γ := by
  have h1 := abs_mul_le_rel_sq_mul (hxs j).1 (hxs j).2 (hrel j).1 (hrel j).2
  have h2 : M ^ 2 * (x j * s j) ≤ M ^ 2 * (μ / γ) :=
    mul_le_mul_of_nonneg_left (hupper j) (sq_nonneg M)
  simpa only [mul_div_assoc'] using h1.trans h2

private lemma compMeasure_mul_card {n : Type*} [Fintype n] (x s : n → ℝ) :
    (Fintype.card n : ℝ) * compMeasure x s = x ⬝ᵥ s := by
  by_cases hcard : Fintype.card n = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard
    simp [dotProduct, compMeasure_def]
  · simp only [compMeasure_def, hcard, ↓reduceIte]
    have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    field_simp

/-- Inner-product quadratic perturbation bound `|dx ⬝ᵥ ds| ≤ M ^ 2 * card n * compMeasure x s`
from relative step bounds `|dx j / x j| ≤ M` and `|ds j / s j| ≤ M`. -/
theorem abs_dotProduct_le_of_relRatio_le {n : Type*} [Fintype n] {x s dx ds : n → ℝ} {M : ℝ}
    (hxs : ∀ j, 0 < x j ∧ 0 < s j) (hrel : ∀ j, |dx j / x j| ≤ M ∧ |ds j / s j| ≤ M) :
    |dx ⬝ᵥ ds| ≤ M ^ 2 * (Fintype.card n : ℝ) * compMeasure x s := by
  rw [mul_assoc, compMeasure_mul_card, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    abs_mul_le_rel_sq_mul (hxs j).1 (hxs j).2 (hrel j).1 (hrel j).2

private lemma compMeasure_step_formula {n : Type*} [Fintype n] [Nonempty n]
    {x s dx ds : n → ℝ} {σ α : ℝ}
    (hcomp : ∀ j, s j * dx j + x j * ds j = σ * compMeasure x s - x j * s j) :
    (∀ j, (x + α • dx) j * (s + α • ds) j =
      (1 - α) * (x j * s j) + α * σ * compMeasure x s + α ^ 2 * (dx j * ds j)) ∧
      compMeasure (x + α • dx) (s + α • ds) =
        (1 - α + α * σ) * compMeasure x s + α ^ 2 * (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) := by
  have hcoord : ∀ j, (x + α • dx) j * (s + α • ds) j =
      (1 - α) * (x j * s j) + α * σ * compMeasure x s + α ^ 2 * (dx j * ds j) := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (x j + α * dx j) * (s j + α * ds j)
          = x j * s j + α * (s j * dx j + x j * ds j) + α ^ 2 * (dx j * ds j) := by ring
      _ = (1 - α) * (x j * s j) + α * σ * compMeasure x s + α ^ 2 * (dx j * ds j) := by
          rw [hcomp j]; ring
  refine ⟨hcoord, ?_⟩
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [compMeasure_eq_div, dotProduct]
  simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hxs_eq : ∑ i, x i * s i = (Fintype.card n : ℝ) * compMeasure x s := by
    rw [← dotProduct, compMeasure_mul_card]
  have hdx_eq : ∑ i, dx i * ds i = dx ⬝ᵥ ds := rfl
  rw [hxs_eq, hdx_eq]
  field_simp

private lemma step_nbhd_core {n : Type*} [Fintype n] [Nonempty n]
    {x s dx ds : n → ℝ} {γ σMin σ σMax α Qpt Qavg : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσlo : σMin ≤ σ) (hσhi : σ ≤ σMax)
    (hxs : ∀ j, 0 < x j ∧ 0 < s j)
    (hnbhd : ∀ j, γ * compMeasure x s ≤ x j * s j ∧ x j * s j ≤ compMeasure x s / γ)
    (hcomp : ∀ j, s j * dx j + x j * ds j = σ * compMeasure x s - x j * s j)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQpt : ∀ j, |dx j * ds j| ≤ Qpt)
    (hQavg : |(dx ⬝ᵥ ds) / (Fintype.card n : ℝ)| ≤ Qavg)
    (hb_low : α * (Qpt + γ * Qavg) ≤ σMin * (1 - γ) * compMeasure x s)
    (hb_hi : α * (Qavg + γ * Qpt) ≤ σMin * (1 - γ) * compMeasure x s)
    (hb_arm : α * Qavg ≤ (0.99 - σMax) * compMeasure x s) :
    (∀ j, γ * compMeasure (x + α • dx) (s + α • ds) ≤ (x + α • dx) j * (s + α • ds) j) ∧
      (∀ j, (x + α • dx) j * (s + α • ds) j ≤ compMeasure (x + α • dx) (s + α • ds) / γ) ∧
      compMeasure (x + α • dx) (s + α • ds) ≤ (1 - 0.01 * α) * compMeasure x s ∧
      compMeasure (x + α • dx) (s + α • ds) =
        (1 - α + α * σ) * compMeasure x s + α ^ 2 * (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) := by
  have hμ_pos : 0 < compMeasure x s := compMeasure_pos (fun j ↦ (hxs j).1) (fun j ↦ (hxs j).2)
  obtain ⟨hcoord, hμ'⟩ := compMeasure_step_formula (α := α) hcomp
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ1).le
  have hσ_mul : σMin * (1 - γ) * compMeasure x s ≤ (1 - γ) * σ * compMeasure x s := by
    have h1 : σMin * (1 - γ) ≤ σ * (1 - γ) := mul_le_mul_of_nonneg_right hσlo h1γ
    nlinarith
  have hlower : ∀ j, γ * compMeasure (x + α • dx) (s + α • ds) ≤
      (x + α • dx) j * (s + α • ds) j := by
    intro j
    have hdiff_abs : |dx j * ds j - γ * ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ))| ≤ Qpt + γ * Qavg := by
      have htri : |dx j * ds j - γ * ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ))| ≤
          |dx j * ds j| + γ * |(dx ⬝ᵥ ds) / (Fintype.card n : ℝ)| := by
        simpa only [abs_mul, abs_of_pos hγ0] using
          abs_sub (dx j * ds j) (γ * ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ)))
      exact htri.trans (add_le_add (hQpt j) (mul_le_mul_of_nonneg_left hQavg hγ0.le))
    have hquad_neg : -(Qpt + γ * Qavg) ≤
        dx j * ds j - γ * ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ)) := (abs_le.mp hdiff_abs).1
    have hα2_bound : α ^ 2 * (Qpt + γ * Qavg) ≤ (1 - γ) * α * σ * compMeasure x s := by
      calc
        α ^ 2 * (Qpt + γ * Qavg) = α * (α * (Qpt + γ * Qavg)) := by ring
        _ ≤ α * (σMin * (1 - γ) * compMeasure x s) := mul_le_mul_of_nonneg_left hb_low hα0
        _ ≤ α * ((1 - γ) * σ * compMeasure x s) := mul_le_mul_of_nonneg_left hσ_mul hα0
        _ = (1 - γ) * α * σ * compMeasure x s := by ring
    have hnbhd_low : 0 ≤ (1 - α) * (x j * s j - γ * compMeasure x s) :=
      mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr (hnbhd j).1)
    have hdiff_eq : (x + α • dx) j * (s + α • ds) j -
        γ * compMeasure (x + α • dx) (s + α • ds) =
        (1 - α) * (x j * s j - γ * compMeasure x s) + (1 - γ) * α * σ * compMeasure x s +
          α ^ 2 * (dx j * ds j - γ * ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ))) := by
      rw [hcoord j, hμ']; ring
    have hquad_mul : α ^ 2 * (-(Qpt + γ * Qavg)) ≤
        α ^ 2 * (dx j * ds j - γ * ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ))) :=
      mul_le_mul_of_nonneg_left hquad_neg (sq_nonneg α)
    linarith
  have hupper : ∀ j, (x + α • dx) j * (s + α • ds) j ≤
      compMeasure (x + α • dx) (s + α • ds) / γ := by
    intro j
    rw [le_div_iff₀ hγ0, mul_comm _ γ]
    have hdiff_abs : |(dx ⬝ᵥ ds) / (Fintype.card n : ℝ) - γ * (dx j * ds j)| ≤ Qavg + γ * Qpt := by
      have htri : |(dx ⬝ᵥ ds) / (Fintype.card n : ℝ) - γ * (dx j * ds j)| ≤
          |(dx ⬝ᵥ ds) / (Fintype.card n : ℝ)| + γ * |dx j * ds j| := by
        simpa only [abs_mul, abs_of_pos hγ0] using
          abs_sub ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ)) (γ * (dx j * ds j))
      exact htri.trans (add_le_add hQavg (mul_le_mul_of_nonneg_left (hQpt j) hγ0.le))
    have hquad_neg : -(Qavg + γ * Qpt) ≤
        (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) - γ * (dx j * ds j) := (abs_le.mp hdiff_abs).1
    have hα2_bound : α ^ 2 * (Qavg + γ * Qpt) ≤ (1 - γ) * α * σ * compMeasure x s := by
      calc
        α ^ 2 * (Qavg + γ * Qpt) = α * (α * (Qavg + γ * Qpt)) := by ring
        _ ≤ α * (σMin * (1 - γ) * compMeasure x s) := mul_le_mul_of_nonneg_left hb_hi hα0
        _ ≤ α * ((1 - γ) * σ * compMeasure x s) := mul_le_mul_of_nonneg_left hσ_mul hα0
        _ = (1 - γ) * α * σ * compMeasure x s := by ring
    have hnbhd_hi : 0 ≤ (1 - α) * (compMeasure x s - γ * (x j * s j)) := by
      have hle : x j * s j * γ ≤ compMeasure x s := (le_div_iff₀ hγ0).mp (hnbhd j).2
      exact mul_nonneg (sub_nonneg.mpr hα1) (by linarith)
    have hdiff_eq : compMeasure (x + α • dx) (s + α • ds) -
        γ * ((x + α • dx) j * (s + α • ds) j) =
        (1 - α) * (compMeasure x s - γ * (x j * s j)) + (1 - γ) * α * σ * compMeasure x s +
          α ^ 2 * ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ) - γ * (dx j * ds j)) := by
      rw [hcoord j, hμ']; ring
    have hquad_mul : α ^ 2 * (-(Qavg + γ * Qpt)) ≤
        α ^ 2 * ((dx ⬝ᵥ ds) / (Fintype.card n : ℝ) - γ * (dx j * ds j)) :=
      mul_le_mul_of_nonneg_left hquad_neg (sq_nonneg α)
    linarith
  have harmijo : compMeasure (x + α • dx) (s + α • ds) ≤ (1 - 0.01 * α) * compMeasure x s := by
    have hdot_le : (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) ≤ Qavg := (abs_le.mp hQavg).2
    have h1 : α ^ 2 * (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) ≤ α * (α * Qavg) := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hdot_le (sq_nonneg α)).trans_eq (by ring)
    have h2 : α * (α * Qavg) ≤ α * ((0.99 - σMax) * compMeasure x s) :=
      mul_le_mul_of_nonneg_left hb_arm hα0
    have h3 : α * σ * compMeasure x s + α * ((0.99 - σMax) * compMeasure x s) ≤
        α * 0.99 * compMeasure x s := by
      have hσ099 : σ + (0.99 - σMax) ≤ 0.99 := by linarith
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hσ099 hμ_pos.le) hα0
      linarith
    rw [hμ']
    linarith
  exact ⟨hlower, hupper, harmijo, hμ'⟩

/-- Neighbourhood preservation, Armijo complementarity decrease `(1 - 0.01 * α) * μ`, and lower
complementarity bound `(1 - ω * α) * (x ⬝ᵥ s)` for any stepsize `0 ≤ α ≤ minInexactStepsize`
along an inexact-direction step satisfying relative ratio bounds `M`. -/
theorem inexact_step_inequalities {n : Type*} [Fintype n] [Nonempty n]
    {x s dx ds : n → ℝ} {γ σMin σ σMax δ M ω α : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσMin : 0 < σMin) (hσlo : σMin ≤ σ)
    (hσhi : σ ≤ σMax) (hM : 0 < M) (hω : 1 - σ + δ ≤ ω)
    (hxs : ∀ j, 0 < x j ∧ 0 < s j)
    (hnbhd : ∀ j, γ * compMeasure x s ≤ x j * s j ∧ x j * s j ≤ compMeasure x s / γ)
    (hrel : ∀ j, |dx j / x j| ≤ M ∧ |ds j / s j| ≤ M)
    (hcomp : ∀ j, s j * dx j + x j * ds j = σ * compMeasure x s - x j * s j)
    (hα0 : 0 ≤ α) (hα : α ≤ minInexactStepsize γ σMin σMax δ M) :
    (∀ j, 0 < (x + α • dx) j ∧ 0 < (s + α • ds) j) ∧
      (∀ j, γ * compMeasure (x + α • dx) (s + α • ds) ≤ (x + α • dx) j * (s + α • ds) j) ∧
      (∀ j, (x + α • dx) j * (s + α • ds) j ≤ compMeasure (x + α • dx) (s + α • ds) / γ) ∧
      compMeasure (x + α • dx) (s + α • ds) ≤ (1 - 0.01 * α) * compMeasure x s ∧
      (1 - ω * α) * (x ⬝ᵥ s) ≤ (x + α • dx) ⬝ᵥ (s + α • ds) := by
  have hμ_pos : 0 < compMeasure x s := compMeasure_pos (fun j ↦ (hxs j).1) (fun j ↦ (hxs j).2)
  have hσMax0 : 0 ≤ σMax := (hσMin.trans_le (hσlo.trans hσhi)).le
  have hα_lt_inv : α < 1 / M := hα.trans_lt (minInexactStepsize_lt_inv hσMax0 hM)
  have hα_le_one : α ≤ 1 := hα.trans (minInexactStepsize_le_one γ σMin σMax δ M)
  have hα1 : α ≤ σMin * γ * (1 - γ) / (M ^ 2 * (1 + γ ^ 2)) := by
    rw [minInexactStepsize_def] at hα; exact hα.trans (min_le_left _ _)
  have hα2 : α ≤ σMin * (1 - γ) / (2 * M ^ 2) := by
    rw [minInexactStepsize_def] at hα
    exact hα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α ≤ (0.99 - σMax) / M ^ 2 := by
    rw [minInexactStepsize_def] at hα
    exact hα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα4 : α ≤ δ / M ^ 2 := by
    rw [minInexactStepsize_def] at hα
    exact hα.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hpos : ∀ j, 0 < (x + α • dx) j ∧ 0 < (s + α • ds) j := by
    intro j
    have hαM : α * M < 1 := (lt_div_iff₀ hM).mp hα_lt_inv
    have hpos_coord : ∀ {u du : ℝ}, 0 < u → |du / u| ≤ M → 0 < u + α * du := by
      intro u du hu hdu
      have h1 : -(α * M) ≤ α * (du / u) := by
        have := (abs_le.mp hdu).1
        nlinarith
      have heq : u + α * du = u * (1 + α * (du / u)) := by
        have hne : u ≠ 0 := hu.ne'
        field_simp
      rw [heq]
      exact mul_pos hu (by linarith)
    exact ⟨hpos_coord (hxs j).1 (hrel j).1, hpos_coord (hxs j).2 (hrel j).2⟩
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQavg : |(dx ⬝ᵥ ds) / (Fintype.card n : ℝ)| ≤ M ^ 2 * compMeasure x s := by
    have hraw := abs_dotProduct_le_of_relRatio_le hxs hrel
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    linarith
  have hQpt : ∀ j, |dx j * ds j| ≤ M ^ 2 * compMeasure x s / γ :=
    fun j ↦ abs_mul_le_of_relRatio_le hxs (fun k ↦ (hnbhd k).2) hrel j
  have hb_low : α * (M ^ 2 * compMeasure x s / γ + γ * (M ^ 2 * compMeasure x s)) ≤
      σMin * (1 - γ) * compMeasure x s := by
    have hden : 0 < M ^ 2 * (1 + γ ^ 2) := mul_pos (sq_pos_of_pos hM) (by positivity)
    have h1 : α * (M ^ 2 * (1 + γ ^ 2)) ≤ σMin * γ * (1 - γ) := (le_div_iff₀ hden).mp hα1
    have h2 : α * (M ^ 2 * (1 + γ ^ 2) / γ) ≤ σMin * (1 - γ) := by
      rw [mul_div_assoc', div_le_iff₀ hγ0]
      linarith
    have heq : M ^ 2 * compMeasure x s / γ + γ * (M ^ 2 * compMeasure x s) =
        (M ^ 2 * (1 + γ ^ 2) / γ) * compMeasure x s := by
      have hγne : γ ≠ 0 := hγ0.ne'
      field_simp
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hμ_pos.le
  have hb_hi : α * (M ^ 2 * compMeasure x s + γ * (M ^ 2 * compMeasure x s / γ)) ≤
      σMin * (1 - γ) * compMeasure x s := by
    have h1 : α * (2 * M ^ 2) ≤ σMin * (1 - γ) := (le_div_iff₀ (by positivity)).mp hα2
    have heq : M ^ 2 * compMeasure x s + γ * (M ^ 2 * compMeasure x s / γ) =
        (2 * M ^ 2) * compMeasure x s := by
      have hγne : γ ≠ 0 := hγ0.ne'
      field_simp
      ring
    rw [heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hμ_pos.le
  have hb_arm : α * (M ^ 2 * compMeasure x s) ≤ (0.99 - σMax) * compMeasure x s := by
    have h1 : α * M ^ 2 ≤ 0.99 - σMax := (le_div_iff₀ (sq_pos_of_pos hM)).mp hα3
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hμ_pos.le
  have hcore := step_nbhd_core hγ0 hγ1 hσlo hσhi hxs hnbhd hcomp hα0 hα_le_one
    hQpt hQavg hb_low hb_hi hb_arm
  have hgap_low : (1 - ω * α) * (x ⬝ᵥ s) ≤ (x + α • dx) ⬝ᵥ (s + α • ds) := by
    have hαM2 : α * M ^ 2 ≤ δ := (le_div_iff₀ (sq_pos_of_pos hM)).mp hα4
    have hdot_ge : -(M ^ 2 * compMeasure x s) ≤ (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) :=
      (abs_le.mp hQavg).1
    have h1 : -(α ^ 2 * M ^ 2 * compMeasure x s) ≤ α ^ 2 * (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hdot_ge (sq_nonneg α)).trans_eq' (by ring)
    have h2 : α * (1 - σ + α * M ^ 2) ≤ α * ω := mul_le_mul_of_nonneg_left (by linarith) hα0
    have hμ_low : (1 - ω * α) * compMeasure x s ≤ compMeasure (x + α • dx) (s + α • ds) := by
      rw [hcore.2.2.2]
      have h3 : α ^ 2 * M ^ 2 * compMeasure x s ≤ α * (α * M ^ 2) * compMeasure x s := by
        nlinarith
      nlinarith
    rw [← compMeasure_mul_card x s, ← compMeasure_mul_card (x + α • dx) (s + α • ds)]
    calc
      (1 - ω * α) * ((Fintype.card n : ℝ) * compMeasure x s)
          = (Fintype.card n : ℝ) * ((1 - ω * α) * compMeasure x s) := by ring
      _ ≤ (Fintype.card n : ℝ) * compMeasure (x + α • dx) (s + α • ds) :=
          mul_le_mul_of_nonneg_left hμ_low hN_pos.le
  exact ⟨hpos, hcore.1, hcore.2.1, hcore.2.2.1, hgap_low⟩

end InexactStepsize

/-! ### 2. Wright Chapter 6 Infeasible LP Complexity -/

section WrightChapter6

/-- Wright's Lemma 6.3 iterate `ℓ₁` bound coefficient
`(β * n + n + β * (max0 / mu0) * optL1) / min0`. -/
@[expose] noncomputable def wrightC1 (β : ℝ) (n : ℕ) (min0 max0 mu0 optL1 : ℝ) : ℝ :=
  (β * n + n + β * (max0 / mu0) * optL1) / min0

/-- Definitional unfolding of `wrightC1`. -/
theorem wrightC1_def (β : ℝ) (n : ℕ) (min0 max0 mu0 optL1 : ℝ) :
    wrightC1 β n min0 max0 mu0 optL1 = (β * n + n + β * (max0 / mu0) * optL1) / min0 := rfl

@[simp, grind =] theorem wrightC1_zero_optL1 (β : ℝ) (n : ℕ) (min0 max0 mu0 : ℝ) :
    wrightC1 β n min0 max0 mu0 0 = (β * n + n) / min0 := by
  simp [wrightC1_def]

@[simp, grind =] theorem wrightC1_zero_card (β min0 max0 mu0 optL1 : ℝ) :
    wrightC1 β 0 min0 max0 mu0 optL1 = (β * (max0 / mu0) * optL1) / min0 := by
  simp [wrightC1_def]

/-- Wright's Lemma 6.5 scaled Newton-step bound coefficient
`2 * (C1 / Real.sqrt γ) * maxDist + n / Real.sqrt γ`. -/
@[expose] noncomputable def wrightC2 (C1 γ maxDist : ℝ) (n : ℕ) : ℝ :=
  2 * (C1 / Real.sqrt γ) * maxDist + n / Real.sqrt γ

/-- Definitional unfolding of `wrightC2`. -/
theorem wrightC2_def (C1 γ maxDist : ℝ) (n : ℕ) :
    wrightC2 C1 γ maxDist n = 2 * (C1 / Real.sqrt γ) * maxDist + n / Real.sqrt γ := rfl

@[simp, grind =] theorem wrightC2_zero_maxDist (C1 γ : ℝ) (n : ℕ) :
    wrightC2 C1 γ 0 n = n / Real.sqrt γ := by
  simp [wrightC2_def]

@[simp, grind =] theorem wrightC2_zero_card (C1 γ maxDist : ℝ) :
    wrightC2 C1 γ maxDist 0 = 2 * (C1 / Real.sqrt γ) * maxDist := by
  simp [wrightC2_def]

/-- Wright's Lemma 6.7 minimum stepsize preserving `InCentralPathNbhd` and Armijo decrease
rate `0.01` for an infeasible LP Newton step bounded by `C2`. -/
@[expose] noncomputable def wrightMinStepsize (γ σMin σMax C2 : ℝ) : ℝ :=
  min (σMin * γ * (1 - γ) / (2 * C2 ^ 2))
    (min ((0.99 - σMax) / C2 ^ 2) (min (σMin / C2 ^ 2) 1))

/-- Definitional unfolding of `wrightMinStepsize`. -/
theorem wrightMinStepsize_def (γ σMin σMax C2 : ℝ) :
    wrightMinStepsize γ σMin σMax C2 =
      min (σMin * γ * (1 - γ) / (2 * C2 ^ 2))
        (min ((0.99 - σMax) / C2 ^ 2) (min (σMin / C2 ^ 2) 1)) := rfl

/-- `wrightMinStepsize` is strictly positive whenever `0 < γ < 1`, `0 < σMin`, `σMax < 0.99`,
and `0 < C2`. -/
theorem wrightMinStepsize_pos {γ σMin σMax C2 : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσMin : 0 < σMin) (hσMax : σMax < 0.99) (hC2 : 0 < C2) :
    0 < wrightMinStepsize γ σMin σMax C2 := by
  rw [wrightMinStepsize_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hC22 : 0 < C2 ^ 2 := sq_pos_of_pos hC2
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ zero_lt_one))
  · exact div_pos (mul_pos (mul_pos hσMin hγ0) h1γ) (by positivity)
  · exact div_pos (sub_pos.mpr hσMax) hC22
  · exact div_pos hσMin hC22

/-- `wrightMinStepsize` is always at most `1`. -/
theorem wrightMinStepsize_le_one (γ σMin σMax C2 : ℝ) :
    wrightMinStepsize γ σMin σMax C2 ≤ 1 := by
  rw [wrightMinStepsize_def]
  exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

private lemma dotProduct_eq_zero_of_mulVec_add {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {u v : n → ℝ} {w : m → ℝ}
    (hu : A *ᵥ u = 0) (hv : Aᵀ *ᵥ w + v = 0) : u ⬝ᵥ v = 0 := by
  rw [eq_neg_of_add_eq_zero_right hv, dotProduct_neg]
  have hperp : u ⬝ᵥ (Aᵀ *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hu,
      zero_dotProduct]
  rw [hperp, neg_zero]

/-- Orthogonality of the infeasible primal–dual affine ray. -/
theorem infeasible_ray_orthogonality {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {x x0 xStar s s0 sStar : n → ℝ} {dyDiff : m → ℝ} {ν : ℝ}
    (hp : A *ᵥ (x - ν • x0 - (1 - ν) • xStar) = 0)
    (hd : Aᵀ *ᵥ dyDiff + (s - ν • s0 - (1 - ν) • sStar) = 0) :
    (x - ν • x0 - (1 - ν) • xStar) ⬝ᵥ (s - ν • s0 - (1 - ν) • sStar) = 0 :=
  dotProduct_eq_zero_of_mulVec_add hp hd

/-- Wright's Lemma 6.3: along an infeasible primal–dual path with residual ratio `ν`, the weighted
iterate sum `ν * (∑ j, x j + ∑ j, s j)` is bounded by
`wrightC1 β (Fintype.card n) min0 max0 (compMeasure x0 s0) optL1 * compMeasure x s`. -/
theorem wright_lemma_6_3 {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {x x0 xStar s s0 sStar : n → ℝ} {dyDiff : m → ℝ}
    {ν β min0 max0 optL1 : ℝ}
    (hp : A *ᵥ (x - ν • x0 - (1 - ν) • xStar) = 0)
    (hd : Aᵀ *ᵥ dyDiff + (s - ν • s0 - (1 - ν) • sStar) = 0)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hνμ : ν ≤ β * (compMeasure x s / compMeasure x0 s0))
    (hmu0 : 0 < compMeasure x0 s0) (hmin0 : 0 < min0)
    (hxs : ∀ j, 0 < x j ∧ 0 < s j)
    (h0 : ∀ j, min0 ≤ x0 j ∧ min0 ≤ s0 j ∧ x0 j ≤ max0 ∧ s0 j ≤ max0)
    (hStar : ∀ j, 0 ≤ xStar j ∧ 0 ≤ sStar j)
    (hcompStar : xStar ⬝ᵥ sStar = 0)
    (hoptL1 : ∑ j, (xStar j + sStar j) ≤ optL1) :
    ν * (∑ j, x j + ∑ j, s j) ≤
      wrightC1 β (Fintype.card n) min0 max0 (compMeasure x0 s0) optL1 * compMeasure x s := by
  have horth := infeasible_ray_orthogonality hp hd
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν1
  have hexpand : (x - ν • x0 - (1 - ν) • xStar) ⬝ᵥ (s - ν • s0 - (1 - ν) • sStar) =
      x ⬝ᵥ s - ν * (x ⬝ᵥ s0 + x0 ⬝ᵥ s) - (1 - ν) * (x ⬝ᵥ sStar + xStar ⬝ᵥ s) +
        ν ^ 2 * (x0 ⬝ᵥ s0) + ν * (1 - ν) * (x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0) +
        (1 - ν) ^ 2 * (xStar ⬝ᵥ sStar) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hexpand, hcompStar, mul_zero, add_zero] at horth
  have hcross_nonneg : 0 ≤ (1 - ν) * (x ⬝ᵥ sStar + xStar ⬝ᵥ s) := mul_nonneg h1ν
    (add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hxs j).1.le (hStar j).2)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hStar j).1 (hxs j).2.le))
  have hle_sum : ν * (x ⬝ᵥ s0 + x0 ⬝ᵥ s) ≤
      x ⬝ᵥ s + ν ^ 2 * (x0 ⬝ᵥ s0) + ν * (1 - ν) * (x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0) := by linarith
  have h_lhs : min0 * (ν * (∑ j, x j + ∑ j, s j)) ≤ ν * (x ⬝ᵥ s0 + x0 ⬝ᵥ s) := by
    have hxs0 : min0 * ∑ j, x j ≤ x ⬝ᵥ s0 := by
      rw [Finset.mul_sum, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_left (h0 j).2.1 (hxs j).1.le).trans_eq' (mul_comm _ _)
    have hx0s : min0 * ∑ j, s j ≤ x0 ⬝ᵥ s := by
      rw [Finset.mul_sum, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h0 j).1 (hxs j).2.le
    exact (mul_le_mul_of_nonneg_left (by linarith : min0 * (∑ j, x j + ∑ j, s j) ≤
      x ⬝ᵥ s0 + x0 ⬝ᵥ s) hν0).trans_eq' (by ring)
  have hcard_ne : Fintype.card n ≠ 0 := fun hzero ↦ by
    have hmu0_zero : compMeasure x0 s0 = 0 := by simp [compMeasure_def, hzero]
    linarith
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)
  have hxs_eq : x ⬝ᵥ s = (Fintype.card n : ℝ) * compMeasure x s := (compMeasure_mul_card x s).symm
  have hx0s0_eq : x0 ⬝ᵥ s0 = (Fintype.card n : ℝ) * compMeasure x0 s0 :=
    (compMeasure_mul_card x0 s0).symm
  have hterm2 : ν ^ 2 * (x0 ⬝ᵥ s0) ≤ β * (Fintype.card n : ℝ) * compMeasure x s := by
    have h0_pos : 0 ≤ x0 ⬝ᵥ s0 := by rw [hx0s0_eq]; exact mul_nonneg hN_pos.le hmu0.le
    calc
      ν ^ 2 * (x0 ⬝ᵥ s0) ≤ ν * (x0 ⬝ᵥ s0) := mul_le_mul_of_nonneg_right (by nlinarith) h0_pos
      _ ≤ (β * (compMeasure x s / compMeasure x0 s0)) *
          ((Fintype.card n : ℝ) * compMeasure x0 s0) := by
          rw [hx0s0_eq]
          exact mul_le_mul_of_nonneg_right hνμ (mul_nonneg hN_pos.le hmu0.le)
      _ = β * (Fintype.card n : ℝ) * compMeasure x s := by
          have hne : compMeasure x0 s0 ≠ 0 := hmu0.ne'; field_simp
  have hmax0_pos : 0 < max0 := by
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard_ne)
    exact lt_of_lt_of_le hmin0 ((h0 j₀).1.trans (h0 j₀).2.2.1)
  have hterm3 : ν * (1 - ν) * (x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0) ≤
      β * (max0 / compMeasure x0 s0) * optL1 * compMeasure x s := by
    have hstar_bd : x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0 ≤ max0 * optL1 := by
      have h1 : x0 ⬝ᵥ sStar + xStar ⬝ᵥ s0 = ∑ j, (x0 j * sStar j + xStar j * s0 j) := by
        simp only [dotProduct, Finset.sum_add_distrib]
      have h2 : ∑ j, (x0 j * sStar j + xStar j * s0 j) ≤ max0 * ∑ j, (xStar j + sStar j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        linarith [mul_le_mul_of_nonneg_right (h0 j).2.2.1 (hStar j).2,
          mul_le_mul_of_nonneg_left (h0 j).2.2.2 (hStar j).1]
      exact h1.trans_le (h2.trans (mul_le_mul_of_nonneg_left hoptL1 hmax0_pos.le))
    have hopt_nonneg : 0 ≤ optL1 :=
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (hStar j).1 (hStar j).2).trans hoptL1
    have hν_1ν : ν * (1 - ν) ≤ β * (compMeasure x s / compMeasure x0 s0) :=
      (mul_le_mul_of_nonneg_left (by linarith : 1 - ν ≤ 1) hν0).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hstar_bd (mul_nonneg hν0 h1ν)).trans
      ((mul_le_mul_of_nonneg_right hν_1ν (mul_nonneg hmax0_pos.le hopt_nonneg)).trans_eq
        (by ring))
  rw [wrightC1_def, div_mul_eq_mul_div, le_div_iff₀ hmin0]
  rw [hxs_eq] at hle_sum
  linarith

private lemma scaled_vecNorm_le {n : Type*} [Fintype n] {a b d : n → ℝ} {γ μ ν : ℝ}
    (hab : ∀ j, 0 < a j ∧ 0 < b j) (hcomp : ∀ j, γ * μ ≤ a j * b j)
    (hγ0 : 0 < γ) (hμ0 : 0 < μ) (hν : 0 ≤ ν) :
    vecNorm (fun j ↦ ν * Real.sqrt (b j / a j) * d j) ≤
      (ν * ∑ j, b j) / Real.sqrt (γ * μ) * vecNorm d := by
  have hsq : vecNorm (fun j ↦ ν * Real.sqrt (b j / a j) * d j) ^ 2 ≤
      ((ν * ∑ j, b j) / Real.sqrt (γ * μ) * vecNorm d) ^ 2 := by
    rw [vecNorm_sq, dotProduct, mul_pow, div_pow, Real.sq_sqrt (mul_pos hγ0 hμ0).le, vecNorm_sq]
    have hterm_le : ∀ j, (ν * Real.sqrt (b j / a j) * d j) *
        (ν * Real.sqrt (b j / a j) * d j) ≤
        (ν * ∑ k, b k) ^ 2 / (γ * μ) * (d j * d j) := by
      intro j
      have haj : 0 < a j := (hab j).1
      have hbj : 0 < b j := (hab j).2
      have hsq_b : Real.sqrt (b j / a j) ^ 2 = b j / a j :=
        Real.sq_sqrt (div_nonneg hbj.le haj.le)
      have hb_le : b j ≤ ∑ k, b k :=
        Finset.single_le_sum (fun k _ ↦ (hab k).2.le) (Finset.mem_univ j)
      have hb_nn : 0 ≤ ∑ k, b k := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ (hab k).2.le
      have hb_sq : b j ^ 2 ≤ (∑ k, b k) ^ 2 := sq_le_sq' (by linarith) hb_le
      have hdiv_eq : b j / a j = b j ^ 2 / (a j * b j) := by
        have hane : a j ≠ 0 := haj.ne'
        have hbne : b j ≠ 0 := hbj.ne'
        field_simp
      have hdiv_le : b j / a j ≤ (∑ k, b k) ^ 2 / (γ * μ) := by
        rw [hdiv_eq]
        exact div_le_div₀ (sq_nonneg _) hb_sq (mul_pos hγ0 hμ0) (hcomp j)
      have heq : (ν * Real.sqrt (b j / a j) * d j) * (ν * Real.sqrt (b j / a j) * d j) =
          ν ^ 2 * (b j / a j) * (d j * d j) := by
        calc
          (ν * Real.sqrt (b j / a j) * d j) * (ν * Real.sqrt (b j / a j) * d j)
              = ν ^ 2 * Real.sqrt (b j / a j) ^ 2 * (d j * d j) := by ring
          _ = ν ^ 2 * (b j / a j) * (d j * d j) := by rw [hsq_b]
      rw [heq]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg ν))
        (mul_self_nonneg (d j))).trans_eq (by ring)
    calc
      ∑ j, (ν * Real.sqrt (b j / a j) * d j) * (ν * Real.sqrt (b j / a j) * d j)
          ≤ ∑ j, (ν * ∑ k, b k) ^ 2 / (γ * μ) * (d j * d j) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (ν * ∑ k, b k) ^ 2 / (γ * μ) * (d ⬝ᵥ d) := by
          rw [← Finset.mul_sum, dotProduct]
  have hrhs_nn : 0 ≤ (ν * ∑ j, b j) / Real.sqrt (γ * μ) * vecNorm d :=
    mul_nonneg (div_nonneg (mul_nonneg hν (Finset.sum_nonneg fun j _ ↦ (hab j).2.le))
      (Real.sqrt_nonneg _)) (vecNorm_nonneg _)
  exact le_of_sq_le_sq hsq hrhs_nn

private lemma abs_coord_le_vecNorm {n : Type*} [Fintype n] (u : n → ℝ) (j : n) :
    |u j| ≤ vecNorm u := by
  have hsq : u j ^ 2 ≤ vecNorm u ^ 2 := by
    rw [vecNorm_sq, dotProduct]
    simp_rw [← sq]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k)) (Finset.mem_univ j)
  simpa only [Real.sqrt_sq_eq_abs] using
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecNorm_nonneg u))

/-- Wright's Lemma 6.5: scaled Newton-direction `ℓ₂` norm bounds and second-order component
and inner-product bounds in terms of `wrightC2`. -/
theorem wright_lemma_6_5 {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x x0 xStar s s0 sStar dx ds : n → ℝ}
    {y0 yStar dy : m → ℝ} {ν σ γ C1 maxDist : ℝ}
    (hp : A *ᵥ dx = ν • (b - A *ᵥ x0))
    (hd : Aᵀ *ᵥ dy + ds = ν • (c - Aᵀ *ᵥ y0 - s0))
    (hc : ∀ j, s j * dx j + x j * ds j = σ * compMeasure x s - x j * s j)
    (hpStar : A *ᵥ xStar = b)
    (hdStar : Aᵀ *ᵥ yStar + sStar = c)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hxs : ∀ j, 0 < x j ∧ 0 < s j)
    (hcomp : ∀ j, γ * compMeasure x s ≤ x j * s j)
    (hray : ν * (∑ j, x j + ∑ j, s j) ≤ C1 * compMeasure x s)
    (hν : 0 ≤ ν)
    (hx0 : vecNorm (x0 - xStar) ≤ maxDist)
    (hs0 : vecNorm (s0 - sStar) ≤ maxDist) :
    vecNorm (fun j ↦ Real.sqrt (s j / x j) * dx j) ≤
        wrightC2 C1 γ maxDist (Fintype.card n) * Real.sqrt (compMeasure x s) ∧
      vecNorm (fun j ↦ Real.sqrt (x j / s j) * ds j) ≤
        wrightC2 C1 γ maxDist (Fintype.card n) * Real.sqrt (compMeasure x s) ∧
      (∀ j, |dx j * ds j| ≤ wrightC2 C1 γ maxDist (Fintype.card n) ^ 2 * compMeasure x s) ∧
      |dx ⬝ᵥ ds| ≤ wrightC2 C1 γ maxDist (Fintype.card n) ^ 2 * compMeasure x s := by
  have hμ_pos : 0 < compMeasure x s := compMeasure_pos (fun j ↦ (hxs j).1) (fun j ↦ (hxs j).2)
  set u : n → ℝ := fun j ↦ Real.sqrt (s j / x j) * dx j
  set v : n → ℝ := fun j ↦ Real.sqrt (x j / s j) * ds j
  set p : n → ℝ := fun j ↦ ν * Real.sqrt (s j / x j) * (x0 j - xStar j)
  set q : n → ℝ := fun j ↦ ν * Real.sqrt (x j / s j) * (s0 j - sStar j)
  set u' : n → ℝ := u + p
  set v' : n → ℝ := v + q
  have hdx'_p : A *ᵥ (dx + ν • (x0 - xStar)) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, hp, hpStar]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have hds'_d : Aᵀ *ᵥ (dy + ν • (y0 - yStar)) + (ds + ν • (s0 - sStar)) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    ext j
    have h1 := congrFun hd j
    have h2 := congrFun hdStar j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
    rw [← h2] at h1
    linarith
  have horth_dxds : (dx + ν • (x0 - xStar)) ⬝ᵥ (ds + ν • (s0 - sStar)) = 0 :=
    dotProduct_eq_zero_of_mulVec_add hdx'_p hds'_d
  have hsqrt_prod : ∀ j, Real.sqrt (s j / x j) * Real.sqrt (x j / s j) = 1 := by
    intro j
    rw [← Real.sqrt_mul (div_nonneg (hxs j).2.le (hxs j).1.le)]
    have hxne : x j ≠ 0 := (hxs j).1.ne'
    have hsne : s j ≠ 0 := (hxs j).2.ne'
    have h1 : (s j / x j) * (x j / s j) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  have horth_uv' : u' ⬝ᵥ v' = 0 := by
    have hdot_eq : u' ⬝ᵥ v' = (dx + ν • (x0 - xStar)) ⬝ᵥ (ds + ν • (s0 - sStar)) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hu'j : u' j = Real.sqrt (s j / x j) * (dx j + ν * (x0 j - xStar j)) := by
        simp only [u', u, p, Pi.add_apply]; ring
      have hv'j : v' j = Real.sqrt (x j / s j) * (ds j + ν * (s0 j - sStar j)) := by
        simp only [v', v, q, Pi.add_apply]; ring
      rw [hu'j, hv'j]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        Real.sqrt (s j / x j) * (dx j + ν * (x0 j - xStar j)) *
            (Real.sqrt (x j / s j) * (ds j + ν * (s0 j - sStar j)))
            = (Real.sqrt (s j / x j) * Real.sqrt (x j / s j)) *
              ((dx j + ν * (x0 j - xStar j)) * (ds j + ν * (s0 j - sStar j))) := by ring
        _ = (dx j + ν * (x0 j - xStar j)) * (ds j + ν * (s0 j - sStar j)) := by
            rw [hsqrt_prod j, one_mul]
    rw [hdot_eq, horth_dxds]
  have hpyth : vecNorm u' ^ 2 + vecNorm v' ^ 2 = vecNorm (u' + v') ^ 2 := by
    calc
      vecNorm u' ^ 2 + vecNorm v' ^ 2 = u' ⬝ᵥ u' + v' ⬝ᵥ v' := by rw [vecNorm_sq, vecNorm_sq]
      _ = u' ⬝ᵥ u' + 2 * (u' ⬝ᵥ v') + v' ⬝ᵥ v' := by rw [horth_uv', mul_zero, add_zero]
      _ = (u' + v') ⬝ᵥ (u' + v') := by
          rw [add_dotProduct u' v' (u' + v'), dotProduct_add u' u' v', dotProduct_add v' u' v',
            dotProduct_comm v' u']
          ring
      _ = vecNorm (u' + v') ^ 2 := (vecNorm_sq (u' + v')).symm
  have hu'_le : vecNorm u' ≤ vecNorm (u' + v') :=
    le_of_sq_le_sq (by linarith [sq_nonneg (vecNorm v')]) (vecNorm_nonneg _)
  have hv'_le : vecNorm v' ≤ vecNorm (u' + v') :=
    le_of_sq_le_sq (by linarith [sq_nonneg (vecNorm u')]) (vecNorm_nonneg _)
  have hsum_uv_sq : vecNorm (u + v) ^ 2 ≤ ((Fintype.card n : ℝ) / γ) * compMeasure x s := by
    have hterm : ∀ j, (u j + v j) ^ 2 =
        σ ^ 2 * compMeasure x s ^ 2 / (x j * s j) - 2 * σ * compMeasure x s + x j * s j := by
      intro j
      have hxj : 0 < x j := (hxs j).1
      have hsj : 0 < s j := (hxs j).2
      have hxne : x j ≠ 0 := hxj.ne'
      have hsne : s j ≠ 0 := hsj.ne'
      have hcalc : (u j + v j) ^ 2 = (s j * dx j + x j * ds j) ^ 2 / (x j * s j) := by
        simp only [u, v]
        calc
          (Real.sqrt (s j / x j) * dx j + Real.sqrt (x j / s j) * ds j) ^ 2
              = Real.sqrt (s j / x j) ^ 2 * dx j ^ 2 +
                2 * (Real.sqrt (s j / x j) * Real.sqrt (x j / s j)) * (dx j * ds j) +
                Real.sqrt (x j / s j) ^ 2 * ds j ^ 2 := by ring
          _ = (s j / x j) * dx j ^ 2 + 2 * 1 * (dx j * ds j) + (x j / s j) * ds j ^ 2 := by
              rw [Real.sq_sqrt (div_nonneg hsj.le hxj.le),
                Real.sq_sqrt (div_nonneg hxj.le hsj.le), hsqrt_prod j]
          _ = (s j * dx j + x j * ds j) ^ 2 / (x j * s j) := by field_simp; ring
      rw [hcalc, hc j]
      field_simp
      ring
    rw [vecNorm_sq, dotProduct]
    simp only [Pi.add_apply]
    simp_rw [← sq, hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hinv_le : ∑ j, σ ^ 2 * compMeasure x s ^ 2 / (x j * s j) ≤
        (Fintype.card n : ℝ) * (σ ^ 2 * compMeasure x s ^ 2 / (γ * compMeasure x s)) := by
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hγ0 hμ_pos) (hcomp j)
    have hxs_sum : ∑ j, x j * s j = (Fintype.card n : ℝ) * compMeasure x s :=
      (compMeasure_mul_card x s).symm
    have hpoly : σ ^ 2 / γ - 2 * σ + 1 ≤ 1 / γ := by
      rw [← sub_nonneg]
      have hid : 1 / γ - (σ ^ 2 / γ - 2 * σ + 1) =
          ((1 - σ) * (1 + σ - γ) + γ * σ) / γ := by
        have hγne : γ ≠ 0 := hγ0.ne'
        field_simp
        ring
      rw [hid]
      exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hσ1) (by linarith))
        (mul_nonneg hγ0.le hσ0)) hγ0.le
    calc
      ∑ j, σ ^ 2 * compMeasure x s ^ 2 / (x j * s j) -
          (Fintype.card n : ℝ) * (2 * σ * compMeasure x s) + ∑ j, x j * s j
          ≤ (Fintype.card n : ℝ) * (σ ^ 2 * compMeasure x s ^ 2 / (γ * compMeasure x s)) -
            (Fintype.card n : ℝ) * (2 * σ * compMeasure x s) +
            (Fintype.card n : ℝ) * compMeasure x s := by linarith
      _ = (σ ^ 2 / γ - 2 * σ + 1) * ((Fintype.card n : ℝ) * compMeasure x s) := by
          have hμne : compMeasure x s ≠ 0 := hμ_pos.ne'
          field_simp
      _ ≤ (1 / γ) * ((Fintype.card n : ℝ) * compMeasure x s) :=
          mul_le_mul_of_nonneg_right hpoly (mul_nonneg (Nat.cast_nonneg _) hμ_pos.le)
      _ = ((Fintype.card n : ℝ) / γ) * compMeasure x s := by ring
  have huv_le : vecNorm (u + v) ≤
      ((Fintype.card n : ℝ) / Real.sqrt γ) * Real.sqrt (compMeasure x s) := by
    have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    have hN_le_sq : (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 := by nlinarith
    have hsq : vecNorm (u + v) ^ 2 ≤
        (((Fintype.card n : ℝ) / Real.sqrt γ) * Real.sqrt (compMeasure x s)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hγ0.le, Real.sq_sqrt hμ_pos.le]
      exact hsum_uv_sq.trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN_le_sq hγ0.le) hμ_pos.le)
    exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  have hp_le : vecNorm p ≤
      (ν * ∑ j, s j) / Real.sqrt (γ * compMeasure x s) * vecNorm (x0 - xStar) :=
    scaled_vecNorm_le hxs hcomp hγ0 hμ_pos hν
  have hq_le : vecNorm q ≤
      (ν * ∑ j, x j) / Real.sqrt (γ * compMeasure x s) * vecNorm (s0 - sStar) :=
    scaled_vecNorm_le (fun j ↦ ⟨(hxs j).2, (hxs j).1⟩)
      (fun j ↦ by simpa only [mul_comm] using hcomp j) hγ0 hμ_pos hν
  have hpq_le : vecNorm p + vecNorm q ≤
      (C1 / Real.sqrt γ) * maxDist * Real.sqrt (compMeasure x s) := by
    have hs_nn : 0 ≤ (ν * ∑ j, s j) / Real.sqrt (γ * compMeasure x s) :=
      div_nonneg (mul_nonneg hν (Finset.sum_nonneg fun j _ ↦ (hxs j).2.le)) (Real.sqrt_nonneg _)
    have hx_nn : 0 ≤ (ν * ∑ j, x j) / Real.sqrt (γ * compMeasure x s) :=
      div_nonneg (mul_nonneg hν (Finset.sum_nonneg fun j _ ↦ (hxs j).1.le)) (Real.sqrt_nonneg _)
    have h1 := hp_le.trans (mul_le_mul_of_nonneg_left hx0 hs_nn)
    have h2 := hq_le.trans (mul_le_mul_of_nonneg_left hs0 hx_nn)
    have hmaxDist : 0 ≤ maxDist := (vecNorm_nonneg _).trans hx0
    have hsqrt_pos : 0 < Real.sqrt (γ * compMeasure x s) := Real.sqrt_pos.mpr (mul_pos hγ0 hμ_pos)
    have h3 : (ν * ∑ j, s j) / Real.sqrt (γ * compMeasure x s) * maxDist +
        (ν * ∑ j, x j) / Real.sqrt (γ * compMeasure x s) * maxDist =
        (ν * (∑ j, x j + ∑ j, s j)) / Real.sqrt (γ * compMeasure x s) * maxDist := by ring
    have h4 : (ν * (∑ j, x j + ∑ j, s j)) / Real.sqrt (γ * compMeasure x s) * maxDist ≤
        (C1 * compMeasure x s) / Real.sqrt (γ * compMeasure x s) * maxDist := by gcongr
    have h5 : (C1 * compMeasure x s) / Real.sqrt (γ * compMeasure x s) * maxDist =
        (C1 / Real.sqrt γ) * maxDist * Real.sqrt (compMeasure x s) := by
      rw [Real.sqrt_mul hγ0.le]
      have hsqμ : Real.sqrt (compMeasure x s) * Real.sqrt (compMeasure x s) = compMeasure x s :=
        Real.mul_self_sqrt hμ_pos.le
      have hγne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
      have hμne : Real.sqrt (compMeasure x s) ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
      calc
        (C1 * compMeasure x s) / (Real.sqrt γ * Real.sqrt (compMeasure x s)) * maxDist
            = (C1 * (Real.sqrt (compMeasure x s) * Real.sqrt (compMeasure x s))) /
              (Real.sqrt γ * Real.sqrt (compMeasure x s)) * maxDist := by rw [hsqμ]
        _ = (C1 / Real.sqrt γ) * maxDist * Real.sqrt (compMeasure x s) := by field_simp
    linarith
  have hu'_tri : vecNorm (u' + v') ≤ vecNorm (u + v) + (vecNorm p + vecNorm q) := by
    have heq : u' + v' = (u + v) + (p + q) := by ext j; simp only [u', v', Pi.add_apply]; ring
    rw [heq]
    exact (vecNorm_add_le _ _).trans (by linarith [vecNorm_add_le p q])
  have hu_le : vecNorm u ≤
      wrightC2 C1 γ maxDist (Fintype.card n) * Real.sqrt (compMeasure x s) := by
    have heq : u = u' + (-p) := by ext j; simp only [u', Pi.add_apply, Pi.neg_apply]; ring
    have hu_tri : vecNorm u ≤ vecNorm u' + vecNorm p := by
      rw [heq, ← vecNorm_neg p]
      exact vecNorm_add_le u' (-p)
    rw [wrightC2_def]
    linarith [vecNorm_nonneg q]
  have hv_le : vecNorm v ≤
      wrightC2 C1 γ maxDist (Fintype.card n) * Real.sqrt (compMeasure x s) := by
    have heq : v = v' + (-q) := by ext j; simp only [v', Pi.add_apply, Pi.neg_apply]; ring
    have hv_tri : vecNorm v ≤ vecNorm v' + vecNorm q := by
      rw [heq, ← vecNorm_neg q]
      exact vecNorm_add_le v' (-q)
    rw [wrightC2_def]
    linarith [vecNorm_nonneg p]
  have hdxds_eq : ∀ j, dx j * ds j = u j * v j := by
    intro j
    calc
      dx j * ds j = (Real.sqrt (s j / x j) * Real.sqrt (x j / s j)) * (dx j * ds j) := by
          rw [hsqrt_prod j, one_mul]
      _ = u j * v j := by simp only [u, v]; ring
  have hmul : ∀ j, |dx j * ds j| ≤
      wrightC2 C1 γ maxDist (Fintype.card n) ^ 2 * compMeasure x s := by
    intro j
    rw [hdxds_eq j, abs_mul]
    calc
      |u j| * |v j| ≤ vecNorm u * vecNorm v :=
          mul_le_mul (abs_coord_le_vecNorm u j) (abs_coord_le_vecNorm v j)
            (abs_nonneg _) (vecNorm_nonneg u)
      _ ≤ (wrightC2 C1 γ maxDist (Fintype.card n) * Real.sqrt (compMeasure x s)) *
          (wrightC2 C1 γ maxDist (Fintype.card n) * Real.sqrt (compMeasure x s)) :=
          mul_le_mul hu_le hv_le (vecNorm_nonneg v) ((vecNorm_nonneg u).trans hu_le)
      _ = wrightC2 C1 γ maxDist (Fintype.card n) ^ 2 * compMeasure x s := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hμ_pos.le, sq]
  have hdot : |dx ⬝ᵥ ds| ≤ wrightC2 C1 γ maxDist (Fintype.card n) ^ 2 * compMeasure x s := by
    have heq : dx ⬝ᵥ ds = u ⬝ᵥ v := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ hdxds_eq j
    have hcs : |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
      have h1 : (u ⬝ᵥ v) ^ 2 ≤ vecNorm u ^ 2 * vecNorm v ^ 2 := by
        rw [vecNorm_sq, vecNorm_sq]
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have h2 : (u ⬝ᵥ v) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
        linarith [mul_pow (vecNorm u) (vecNorm v) 2]
      simpa only [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt h2).trans_eq
        (Real.sqrt_sq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)))
    rw [heq]
    calc
      |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := hcs
      _ ≤ (wrightC2 C1 γ maxDist (Fintype.card n) * Real.sqrt (compMeasure x s)) *
          (wrightC2 C1 γ maxDist (Fintype.card n) * Real.sqrt (compMeasure x s)) :=
          mul_le_mul hu_le hv_le (vecNorm_nonneg v) ((vecNorm_nonneg u).trans hu_le)
      _ = wrightC2 C1 γ maxDist (Fintype.card n) ^ 2 * compMeasure x s := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hμ_pos.le, sq]
  exact ⟨hu_le, hv_le, hmul, hdot⟩

private lemma wright_step_comp_bounds {n : Type*} [Fintype n] [Nonempty n]
    {x s dx ds : n → ℝ} {γ σMin σ σMax C2 t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσMin : 0 < σMin) (hσlo : σMin ≤ σ)
    (hσhi : σ ≤ σMax) (hσMax : σMax < 0.99) (hC2 : 0 < C2)
    (hxs : ∀ j, 0 < x j ∧ 0 < s j)
    (hcomp_nbhd : ∀ j, γ * compMeasure x s ≤ x j * s j ∧ x j * s j ≤ compMeasure x s / γ)
    (hdxds : ∀ j, |dx j * ds j| ≤ C2 ^ 2 * compMeasure x s)
    (hdot : |dx ⬝ᵥ ds| ≤ C2 ^ 2 * compMeasure x s)
    (hcomp : ∀ j, s j * dx j + x j * ds j = σ * compMeasure x s - x j * s j)
    (ht0 : 0 ≤ t) (ht : t ≤ wrightMinStepsize γ σMin σMax C2) :
    0 < compMeasure (x + t • dx) (s + t • ds) ∧
      (∀ j, γ * compMeasure (x + t • dx) (s + t • ds) ≤ (x + t • dx) j * (s + t • ds) j) ∧
      (∀ j, (x + t • dx) j * (s + t • ds) j ≤ compMeasure (x + t • dx) (s + t • ds) / γ) ∧
      compMeasure (x + t • dx) (s + t • ds) ≤ (1 - 0.01 * t) * compMeasure x s ∧
      (1 - t) * compMeasure x s ≤ compMeasure (x + t • dx) (s + t • ds) := by
  have hμ_pos : 0 < compMeasure x s := compMeasure_pos (fun j ↦ (hxs j).1) (fun j ↦ (hxs j).2)
  have ht_le_one : t ≤ 1 := ht.trans (wrightMinStepsize_le_one γ σMin σMax C2)
  have ht1 : t ≤ σMin * γ * (1 - γ) / (2 * C2 ^ 2) := by
    rw [wrightMinStepsize_def] at ht; exact ht.trans (min_le_left _ _)
  have ht2 : t ≤ (0.99 - σMax) / C2 ^ 2 := by
    rw [wrightMinStepsize_def] at ht
    exact ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : t ≤ σMin / C2 ^ 2 := by
    rw [wrightMinStepsize_def] at ht
    exact ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by linarith
  have hQavg : |(dx ⬝ᵥ ds) / (Fintype.card n : ℝ)| ≤ C2 ^ 2 * compMeasure x s := by
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    exact hdot.trans (le_mul_of_one_le_right (mul_nonneg (sq_nonneg C2) hμ_pos.le) hN_ge1)
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ1).le
  have hb_2C2 : t * (C2 ^ 2 * compMeasure x s + γ * (C2 ^ 2 * compMeasure x s)) ≤
      σMin * (1 - γ) * compMeasure x s := by
    have h1 : t * (2 * C2 ^ 2) ≤ σMin * γ * (1 - γ) :=
      (le_div_iff₀ (by positivity : 0 < 2 * C2 ^ 2)).mp ht1
    have h2 : σMin * γ * (1 - γ) ≤ σMin * (1 - γ) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hσMin.le hγ1.le) h1γ
    have h3 : t * (C2 ^ 2 * compMeasure x s + γ * (C2 ^ 2 * compMeasure x s)) ≤
        t * (2 * C2 ^ 2) * compMeasure x s := by
      have h_in : C2 ^ 2 * compMeasure x s + γ * (C2 ^ 2 * compMeasure x s) ≤
          2 * C2 ^ 2 * compMeasure x s := by
        have hγ_mul : γ * (C2 ^ 2 * compMeasure x s) ≤ 1 * (C2 ^ 2 * compMeasure x s) :=
          mul_le_mul_of_nonneg_right hγ1.le (mul_nonneg (sq_nonneg C2) hμ_pos.le)
        linarith
      exact (mul_le_mul_of_nonneg_left h_in ht0).trans_eq (by ring)
    exact h3.trans (mul_le_mul_of_nonneg_right (h1.trans h2) hμ_pos.le)
  have hb_arm : t * (C2 ^ 2 * compMeasure x s) ≤ (0.99 - σMax) * compMeasure x s := by
    have h1 : t * C2 ^ 2 ≤ 0.99 - σMax := (le_div_iff₀ (sq_pos_of_pos hC2)).mp ht2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hμ_pos.le
  have hcore := step_nbhd_core hγ0 hγ1 hσlo hσhi hxs hcomp_nbhd hcomp ht0 ht_le_one
    hdxds hQavg hb_2C2 hb_2C2 hb_arm
  have htC2 : t * C2 ^ 2 ≤ σ := ((le_div_iff₀ (sq_pos_of_pos hC2)).mp ht3).trans hσlo
  have hdot_ge : -(C2 ^ 2 * compMeasure x s) ≤ (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) :=
    (abs_le.mp hQavg).1
  have h1 : -(t ^ 2 * C2 ^ 2 * compMeasure x s) ≤ t ^ 2 * (dx ⬝ᵥ ds) / (Fintype.card n : ℝ) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hdot_ge (sq_nonneg t)).trans_eq' (by ring)
  have hμ'_ge : (1 - t) * compMeasure x s ≤ compMeasure (x + t • dx) (s + t • ds) := by
    have h2 : t ^ 2 * C2 ^ 2 * compMeasure x s ≤ t * σ * compMeasure x s := by
      calc
        t ^ 2 * C2 ^ 2 * compMeasure x s = t * (t * C2 ^ 2) * compMeasure x s := by ring
        _ ≤ t * σ * compMeasure x s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htC2 ht0) hμ_pos.le
    rw [hcore.2.2.2]
    linarith
  have hμ'_pos : 0 < compMeasure (x + t • dx) (s + t • ds) := by
    have htC2_half : t * C2 ^ 2 ≤ σ / 2 := by
      have h1' : t * (2 * C2 ^ 2) ≤ σMin * γ * (1 - γ) :=
        (le_div_iff₀ (by positivity : 0 < 2 * C2 ^ 2)).mp ht1
      have hσ_nn : 0 ≤ σ := hσMin.le.trans hσlo
      have h_sg : σMin * γ ≤ σ * 1 := mul_le_mul hσlo hγ1.le hγ0.le hσ_nn
      have h2' : (σMin * γ) * (1 - γ) ≤ (σ * 1) * 1 :=
        mul_le_mul h_sg (by linarith) h1γ (by linarith)
      linarith
    have h2 : t ^ 2 * C2 ^ 2 * compMeasure x s ≤ t * (σ / 2) * compMeasure x s := by
      calc
        t ^ 2 * C2 ^ 2 * compMeasure x s = t * (t * C2 ^ 2) * compMeasure x s := by ring
        _ ≤ t * (σ / 2) * compMeasure x s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htC2_half ht0) hμ_pos.le
    have hcomb_pos : 0 < (1 - t + t * (σ / 2)) * compMeasure x s := by
      have hσ_pos : 0 < σ := hσMin.trans_le hσlo
      exact mul_pos (by nlinarith) hμ_pos
    rw [hcore.2.2.2]
    linarith
  exact ⟨hμ'_pos, hcore.1, hcore.2.1, hcore.2.2.1, hμ'_ge⟩

private lemma residual_norm_step_le {n : Type*} [Fintype n]
    {x s dx ds : n → ℝ} {rNorm β mu0 α : ℝ} {ι : Type*} [Fintype ι] {r r' : ι → ℝ}
    (hr_eq : r' = (1 - α) • r) (hr_bd : vecNorm r ≤ rNorm * β * (compMeasure x s / mu0))
    (h1α : 0 ≤ 1 - α) (hμ_pos : 0 < compMeasure x s)
    (hμ_ge : (1 - α) * compMeasure x s ≤ compMeasure (x + α • dx) (s + α • ds)) :
    vecNorm r' ≤ rNorm * β * (compMeasure (x + α • dx) (s + α • ds) / mu0) := by
  rw [hr_eq, vecNorm_smul, abs_of_nonneg h1α]
  have hcoeff_nn : 0 ≤ rNorm * β / mu0 := by
    have heq : rNorm * β * (compMeasure x s / mu0) = (rNorm * β / mu0) * compMeasure x s := by ring
    have h1 : 0 ≤ (rNorm * β / mu0) * compMeasure x s :=
      heq ▸ (vecNorm_nonneg r).trans hr_bd
    exact nonneg_of_mul_nonneg_left h1 hμ_pos
  calc
    (1 - α) * vecNorm r ≤ (1 - α) * (rNorm * β * (compMeasure x s / mu0)) :=
        mul_le_mul_of_nonneg_left hr_bd h1α
    _ = (rNorm * β / mu0) * ((1 - α) * compMeasure x s) := by ring
    _ ≤ (rNorm * β / mu0) * compMeasure (x + α • dx) (s + α • ds) :=
        mul_le_mul_of_nonneg_left hμ_ge hcoeff_nn
    _ = rNorm * β * (compMeasure (x + α • dx) (s + α • ds) / mu0) := by ring

/-- Wright's Lemma 6.7: for any stepsize `α ∈ Set.Icc 0 (wrightMinStepsize γ σMin σMax C2)`, an
infeasible LP Newton step starting in `InCentralPathNbhd` remains in `InCentralPathNbhd` and
achieves `compMeasure (x + α • dx) (s + α • ds) ≤ (1 - 0.01 * α) * compMeasure x s`. -/
theorem wright_lemma_6_7 {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n → ℝ} {y dy : m → ℝ}
    {γ β rP0Norm rD0Norm mu0 σMin σ σMax C2 α : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσMin : 0 < σMin) (hσlo : σMin ≤ σ)
    (hσhi : σ ≤ σMax) (hσMax : σMax < 0.99) (hC2 : 0 < C2)
    (hnbhd : InCentralPathNbhd 0 A b c γ β rP0Norm rD0Norm mu0 x y s)
    (hdxds : ∀ j, |dx j * ds j| ≤ C2 ^ 2 * compMeasure x s)
    (hdot : |dx ⬝ᵥ ds| ≤ C2 ^ 2 * compMeasure x s)
    (hcomp : ∀ j, s j * dx j + x j * ds j = σ * compMeasure x s - x j * s j)
    (hp : A *ᵥ dx = primalResidual A b x)
    (hd : Aᵀ *ᵥ dy + ds = dualResidual 0 A c x y s)
    (hα : α ∈ Set.Icc 0 (wrightMinStepsize γ σMin σMax C2)) :
    InCentralPathNbhd 0 A b c γ β rP0Norm rD0Norm mu0 (x + α • dx) (y + α • dy) (s + α • ds) ∧
      compMeasure (x + α • dx) (s + α • ds) ≤ (1 - 0.01 * α) * compMeasure x s := by
  have hxs : ∀ j, 0 < x j ∧ 0 < s j := fun j ↦ ⟨hnbhd.x_pos j, hnbhd.s_pos j⟩
  have hcomp_nbhd : ∀ j, γ * compMeasure x s ≤ x j * s j ∧ x j * s j ≤ compMeasure x s / γ :=
    fun j ↦ ⟨hnbhd.comp_lower j, hnbhd.comp_upper j⟩
  have hmain := wright_step_comp_bounds hγ0 hγ1 hσMin hσlo hσhi hσMax hC2 hxs hcomp_nbhd
    hdxds hdot hcomp hα.1 hα.2
  have hpos_all : ∀ j, 0 < (x + α • dx) j ∧ 0 < (s + α • ds) j := by
    intro j
    have hpos_x : 0 < (x + α • dx) j := by
      by_contra hle
      have hxle : (x + α • dx) j ≤ 0 := not_lt.mp hle
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxle
      have hdx_neg : dx j < 0 := by
        by_contra hdx0
        linarith [hnbhd.x_pos j, mul_nonneg hα.1 (not_lt.mp hdx0)]
      set t := -x j / dx j
      have ht0 : 0 ≤ t := (div_pos_of_neg_of_neg (neg_lt_zero.mpr (hnbhd.x_pos j)) hdx_neg).le
      have htα : t ≤ α := by
        have h1 : x j ≤ α * (-dx j) := by linarith
        have h2 : x j / (-dx j) ≤ α := (div_le_iff₀ (neg_pos.mpr hdx_neg)).mpr h1
        simpa only [t, neg_div, div_neg] using h2
      have hsub := wright_step_comp_bounds hγ0 hγ1 hσMin hσlo hσhi hσMax hC2 hxs hcomp_nbhd
        hdxds hdot hcomp ht0 (htα.trans hα.2)
      have hprod_pos : 0 < (x + t • dx) j * (s + t • ds) j :=
        lt_of_lt_of_le (mul_pos hγ0 hsub.1) (hsub.2.1 j)
      have hzero : (x + t • dx) j = 0 := by
        simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hdxne : dx j ≠ 0 := hdx_neg.ne
        field_simp
        ring
      rw [hzero, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    have hprod_pos : 0 < (x + α • dx) j * (s + α • ds) j :=
      lt_of_lt_of_le (mul_pos hγ0 hmain.1) (hmain.2.1 j)
    exact ⟨hpos_x, pos_of_mul_pos_right hprod_pos hpos_x.le⟩
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr (hα.2.trans (wrightMinStepsize_le_one γ σMin σMax C2))
  have hμ_pos : 0 < compMeasure x s :=
    compMeasure_pos (fun j ↦ hnbhd.x_pos j) (fun j ↦ hnbhd.s_pos j)
  have hrP_eq : primalResidual A b (x + α • dx) = (1 - α) • primalResidual A b x := by
    ext i
    have hpi := congrFun hp i
    simp only [primalResidual_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hpi ⊢
    rw [hpi]; ring
  have hrD_eq : dualResidual 0 A c (x + α • dx) (y + α • dy) (s + α • ds) =
      (1 - α) • dualResidual 0 A c x y s := by
    ext j
    have hdj := congrFun hd j
    simp only [dualResidual_apply, Matrix.zero_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero,
      mul_zero] at hdj ⊢
    have hds_eq : ds j = c j - (Aᵀ *ᵥ y) j - s j - (Aᵀ *ᵥ dy) j := by linarith
    rw [hds_eq]; ring
  have hrP_norm := residual_norm_step_le hrP_eq hnbhd.primalResidual_le h1α hμ_pos hmain.2.2.2.2
  have hrD_norm := residual_norm_step_le hrD_eq hnbhd.dualResidual_le h1α hμ_pos hmain.2.2.2.2
  rw [inCentralPathNbhd_iff]
  exact ⟨⟨fun j ↦ (hpos_all j).1, fun j ↦ (hpos_all j).2,
    fun j ↦ ⟨hmain.2.1 j, hmain.2.2.1 j⟩, hrP_norm, hrD_norm⟩, hmain.2.2.2.1⟩

end WrightChapter6

/-! ### 3. Generic Starting Point `O(n³)` Bound & Geometric Armijo Complexity -/

section GenericStartAndArmijo

/-- Generic box-bounded starting point `O(n)` estimate for `wrightC1`. -/
theorem generic_start_wrightC1_le {n : Type*} [Fintype n] [Nonempty n]
    {x0 s0 xStar sStar : n → ℝ} {γ epsStar β ξ : ℝ}
    (hγ : 0 < γ) (heps0 : 0 < epsStar) (heps : epsStar < compMeasure x0 s0)
    (hβ : 0 < β) (hξ : 0 < ξ)
    (hx0s0 : ∀ j, 0 < x0 j ∧ x0 j ≤ ξ ∧ 0 < s0 j ∧ s0 j ≤ ξ)
    (hcomp0 : ∀ j, γ * compMeasure x0 s0 ≤ x0 j * s0 j)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ sStar j ∧ sStar j ≤ ξ) :
    (∀ j, γ * epsStar / ξ ≤ x0 j ∧ γ * epsStar / ξ ≤ s0 j) ∧
      (∑ j, (xStar j + sStar j) ≤ 2 * (Fintype.card n : ℝ) * ξ) ∧
      wrightC1 β (Fintype.card n) (γ * epsStar / ξ) ξ (compMeasure x0 s0)
        (2 * (Fintype.card n : ℝ) * ξ) ≤
        (β + 1 + 2 * β * ξ ^ 2 / epsStar) * (ξ / (γ * epsStar)) * (Fintype.card n : ℝ) := by
  have hmin0 : ∀ j, γ * epsStar / ξ ≤ x0 j ∧ γ * epsStar / ξ ≤ s0 j := by
    intro j
    have hprod : γ * epsStar ≤ x0 j * s0 j :=
      (mul_le_mul_of_nonneg_left heps.le hγ.le).trans (hcomp0 j)
    have hxj : γ * epsStar / ξ ≤ x0 j := by
      have h1 : γ * epsStar / ξ ≤ x0 j * s0 j / ξ := div_le_div_of_nonneg_right hprod hξ.le
      have h2 : x0 j * s0 j / ξ ≤ x0 j * ξ / ξ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hx0s0 j).2.2.2 (hx0s0 j).1.le) hξ.le
      exact h1.trans (h2.trans_eq (by field_simp [hξ.ne']))
    have hsj : γ * epsStar / ξ ≤ s0 j := by
      have h1 : γ * epsStar / ξ ≤ x0 j * s0 j / ξ := div_le_div_of_nonneg_right hprod hξ.le
      have h2 : x0 j * s0 j / ξ ≤ ξ * s0 j / ξ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hx0s0 j).2.1 (hx0s0 j).2.2.1.le)
          hξ.le
      exact h1.trans (h2.trans_eq (by field_simp [hξ.ne']))
    exact ⟨hxj, hsj⟩
  have hoptL1 : ∑ j, (xStar j + sStar j) ≤ 2 * (Fintype.card n : ℝ) * ξ := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 2 * ξ) fun j _ ↦
      by linarith [(hStar j).2.1, (hStar j).2.2.2]).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hC1 : wrightC1 β (Fintype.card n) (γ * epsStar / ξ) ξ (compMeasure x0 s0)
      (2 * (Fintype.card n : ℝ) * ξ) ≤
      (β + 1 + 2 * β * ξ ^ 2 / epsStar) * (ξ / (γ * epsStar)) * (Fintype.card n : ℝ) := by
    rw [wrightC1_def]
    have hinv_le : ξ / compMeasure x0 s0 ≤ ξ / epsStar :=
      div_le_div_of_nonneg_left hξ.le heps0 heps.le
    have hnum : β * (Fintype.card n : ℝ) + (Fintype.card n : ℝ) +
        β * (ξ / compMeasure x0 s0) * (2 * (Fintype.card n : ℝ) * ξ) ≤
        (β + 1 + 2 * β * ξ ^ 2 / epsStar) * (Fintype.card n : ℝ) := by
      have hN_nn : (0 : ℝ) ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
      have hterm : β * (ξ / compMeasure x0 s0) * (2 * (Fintype.card n : ℝ) * ξ) ≤
          β * (ξ / epsStar) * (2 * (Fintype.card n : ℝ) * ξ) := by gcongr
      have heq : β * (Fintype.card n : ℝ) + (Fintype.card n : ℝ) +
          β * (ξ / epsStar) * (2 * (Fintype.card n : ℝ) * ξ) =
          (β + 1 + 2 * β * ξ ^ 2 / epsStar) * (Fintype.card n : ℝ) := by
        have heps_ne : epsStar ≠ 0 := heps0.ne'; field_simp
      linarith
    have h1 := div_le_div_of_nonneg_right hnum (div_pos (mul_pos hγ heps0) hξ).le
    refine h1.trans_eq ?_
    have hγne : γ ≠ 0 := hγ.ne'
    have heps_ne : epsStar ≠ 0 := heps0.ne'
    have hξne : ξ ≠ 0 := hξ.ne'
    field_simp
  exact ⟨hmin0, hoptL1, hC1⟩

private lemma vecNorm_box_diff_le {n : Type*} [Fintype n] {u v : n → ℝ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ ξ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ ξ) :
    vecNorm (u - v) ≤ ξ * Real.sqrt (Fintype.card n) := by
  have hsq : vecNorm (u - v) ^ 2 ≤ (ξ * Real.sqrt (Fintype.card n)) ^ 2 := by
    rw [vecNorm_sq, dotProduct, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ j, (u - v) j * (u - v) j ≤ ∑ _j : n, ξ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [Pi.sub_apply, ← sq]
        have h1 : |u j - v j| ≤ ξ :=
          abs_le.mpr ⟨by linarith [(hu j).1, (hv j).2], by linarith [(hu j).2, (hv j).1]⟩
        simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u j - v j)]) h1
      _ = ξ ^ 2 * (Fintype.card n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact le_of_sq_le_sq hsq (mul_nonneg hξ (Real.sqrt_nonneg _))

/-- Generic box-bounded starting point `O(n ^ (3 / 2))` estimate for `wrightC2`. -/
theorem generic_start_wrightC2_le {n : Type*} [Fintype n] [Nonempty n]
    {x0 s0 xStar sStar : n → ℝ} {γ epsStar β ξ C1 : ℝ}
    (hγ : 0 < γ) (hξ : 0 < ξ)
    (hx0s0 : ∀ j, 0 < x0 j ∧ x0 j ≤ ξ ∧ 0 < s0 j ∧ s0 j ≤ ξ)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ sStar j ∧ sStar j ≤ ξ)
    (hC1 : C1 ≤ (β + 1 + 2 * β * ξ ^ 2 / epsStar) * (ξ / (γ * epsStar)) * (Fintype.card n : ℝ)) :
    vecNorm (x0 - xStar) ≤ ξ * Real.sqrt (Fintype.card n) ∧
      vecNorm (s0 - sStar) ≤ ξ * Real.sqrt (Fintype.card n) ∧
      wrightC2 C1 γ (ξ * Real.sqrt (Fintype.card n)) (Fintype.card n) ≤
        (2 * ξ ^ 2 / (γ ^ (3 / 2 : ℝ) * epsStar) * (β + 1 + 2 * β * ξ ^ 2 / epsStar) +
          1 / Real.sqrt γ) * (Fintype.card n : ℝ) ^ (3 / 2 : ℝ) := by
  have hx_norm : vecNorm (x0 - xStar) ≤ ξ * Real.sqrt (Fintype.card n) :=
    vecNorm_box_diff_le hξ.le (fun j ↦ ⟨(hx0s0 j).1.le, (hx0s0 j).2.1⟩)
      (fun j ↦ ⟨(hStar j).1, (hStar j).2.1⟩)
  have hs_norm : vecNorm (s0 - sStar) ≤ ξ * Real.sqrt (Fintype.card n) :=
    vecNorm_box_diff_le hξ.le (fun j ↦ ⟨(hx0s0 j).2.2.1.le, (hx0s0 j).2.2.2⟩)
      (fun j ↦ ⟨(hStar j).2.2.1, (hStar j).2.2.2⟩)
  have hC2 : wrightC2 C1 γ (ξ * Real.sqrt (Fintype.card n)) (Fintype.card n) ≤
      (2 * ξ ^ 2 / (γ ^ (3 / 2 : ℝ) * epsStar) * (β + 1 + 2 * β * ξ ^ 2 / epsStar) +
        1 / Real.sqrt γ) * (Fintype.card n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [wrightC2_def]
    have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by linarith
    have hrpow_eq : ∀ {a : ℝ}, 0 < a → a * Real.sqrt a = a ^ (3 / 2 : ℝ) := by
      intro a ha
      have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add ha, Real.rpow_one, Real.sqrt_eq_rpow]
    have hN_rpow := hrpow_eq hN_pos
    have hγ_rpow := hrpow_eq hγ
    have hN_le_rpow : (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← hN_rpow]
      exact le_mul_of_one_le_right hN_pos.le (Real.one_le_sqrt.mpr hN_ge1)
    have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hterm1 : 2 * (C1 / Real.sqrt γ) * (ξ * Real.sqrt (Fintype.card n)) ≤
        2 * ξ ^ 2 / (γ ^ (3 / 2 : ℝ) * epsStar) * (β + 1 + 2 * β * ξ ^ 2 / epsStar) *
          (Fintype.card n : ℝ) ^ (3 / 2 : ℝ) := by
      have hcoeff_nn : 0 ≤ 2 * (ξ * Real.sqrt (Fintype.card n)) / Real.sqrt γ :=
        div_nonneg (mul_nonneg (by positivity) (mul_nonneg hξ.le (Real.sqrt_nonneg _)))
          hsqrtγ_pos.le
      calc
        2 * (C1 / Real.sqrt γ) * (ξ * Real.sqrt (Fintype.card n))
            = 2 * (ξ * Real.sqrt (Fintype.card n)) / Real.sqrt γ * C1 := by ring
        _ ≤ 2 * (ξ * Real.sqrt (Fintype.card n)) / Real.sqrt γ *
              ((β + 1 + 2 * β * ξ ^ 2 / epsStar) * (ξ / (γ * epsStar)) * (Fintype.card n : ℝ)) :=
            mul_le_mul_of_nonneg_left hC1 hcoeff_nn
        _ = 2 * ξ ^ 2 / ((γ * Real.sqrt γ) * epsStar) * (β + 1 + 2 * β * ξ ^ 2 / epsStar) *
              ((Fintype.card n : ℝ) * Real.sqrt (Fintype.card n)) := by ring
        _ = 2 * ξ ^ 2 / (γ ^ (3 / 2 : ℝ) * epsStar) * (β + 1 + 2 * β * ξ ^ 2 / epsStar) *
              (Fintype.card n : ℝ) ^ (3 / 2 : ℝ) := by rw [hγ_rpow, hN_rpow]
    have hterm2 : (Fintype.card n : ℝ) / Real.sqrt γ ≤
        (1 / Real.sqrt γ) * (Fintype.card n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hN_le_rpow (one_div_nonneg.mpr hsqrtγ_pos.le)
    linarith
  exact ⟨hx_norm, hs_norm, hC2⟩

/-- Explicit `O(n⁻³)` lower bound on `wrightMinStepsize`: if `0 < C2 ≤ B * n ^ (3 / 2)` for
`B > 0` and `1 ≤ n`, then `wrightMinStepsize γ σMin σMax B / n ^ 3 ≤ wrightMinStepsize γ σMin
σMax C2`, with `wrightMinStepsize γ σMin σMax B > 0` independent of `n`. -/
theorem generic_start_wrightMinStepsize_ge {γ σMin σMax B C2 : ℝ} {n : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσMin : 0 < σMin) (hσMax : σMax < 0.99)
    (hB : 0 < B) (hn : 1 ≤ n)
    (hC2_pos : 0 < C2) (hC2_le : C2 ≤ B * (n : ℝ) ^ (3 / 2 : ℝ)) :
    0 < wrightMinStepsize γ σMin σMax B ∧
      wrightMinStepsize γ σMin σMax B / (n : ℝ) ^ 3 ≤ wrightMinStepsize γ σMin σMax C2 := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
  have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hC2_sq : C2 ^ 2 ≤ B ^ 2 * (n : ℝ) ^ 3 := by
    have hsq := pow_le_pow_left₀ hC2_pos.le hC2_le 2
    have hrpow2 : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    simpa only [mul_pow, hrpow2] using hsq
  have hC3_pos : 0 < wrightMinStepsize γ σMin σMax B :=
    wrightMinStepsize_pos hγ0 hγ1 hσMin hσMax hB
  refine ⟨hC3_pos, ?_⟩
  rw [wrightMinStepsize_def, wrightMinStepsize_def]
  have hmin_div : ∀ a b c d : ℝ,
      min a (min b (min c d)) / (n : ℝ) ^ 3 ≤
        min (a / (n : ℝ) ^ 3)
          (min (b / (n : ℝ) ^ 3) (min (c / (n : ℝ) ^ 3) (d / (n : ℝ) ^ 3))) := by
    intro a b c d
    refine le_min (div_le_div_of_nonneg_right (min_le_left _ _) hn3_pos.le)
      (le_min (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hn3_pos.le)
      (le_min (div_le_div_of_nonneg_right ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))) hn3_pos.le)
      (div_le_div_of_nonneg_right ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))) hn3_pos.le)))
  refine (hmin_div _ _ _ _).trans ?_
  have hb1 : (σMin * γ * (1 - γ) / (2 * B ^ 2)) / (n : ℝ) ^ 3 ≤
      σMin * γ * (1 - γ) / (2 * C2 ^ 2) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hσMin.le hγ0.le) (sub_pos.mpr hγ1).le)
      (by positivity) (by linarith)
  have hb2 : ((0.99 - σMax) / B ^ 2) / (n : ℝ) ^ 3 ≤ (0.99 - σMax) / C2 ^ 2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (sub_pos.mpr hσMax).le (sq_pos_of_pos hC2_pos) hC2_sq
  have hb3 : (σMin / B ^ 2) / (n : ℝ) ^ 3 ≤ σMin / C2 ^ 2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hσMin.le (sq_pos_of_pos hC2_pos) hC2_sq
  have hb4 : (1 : ℝ) / (n : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ hn3_ge1 hn3_pos.le
  exact min_le_min hb1 (min_le_min hb2 (min_le_min hb3 hb4))

/-- Geometric decay along a sequence satisfying `μ (k + 1) ≤ (1 - r) * μ k` with `r ≤ 1`. -/
theorem armijo_geometric_decay {μ : ℕ → ℝ} {r : ℝ} (hr1 : r ≤ 1)
    (hstep : ∀ k, μ (k + 1) ≤ (1 - r) * μ k) (k : ℕ) :
    μ k ≤ (1 - r) ^ k * μ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      μ (k + 1) ≤ (1 - r) * μ k := hstep k
      _ ≤ (1 - r) * ((1 - r) ^ k * μ 0) := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr1)
      _ = (1 - r) ^ (k + 1) * μ 0 := by ring

/-- Logarithmic iteration complexity for geometric Armijo decay: if `μ 0 ≤ ν ^ (-κ)`
(`0 < ν < 1`, `0 < κ`) and `μ (k + 1) ≤ (1 - r) * μ k` (`0 < r < 1`), then `μ k ≤ ν` for every
`k ≥ Nat.ceil (((κ + 1) * |Real.log ν|) / r)`. -/
theorem armijo_geometric_iter_bound {μ : ℕ → ℝ} {ν κ r : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hμ0 : μ 0 ≤ ν ^ (-κ)) (hstep : ∀ k, μ (k + 1) ≤ (1 - r) * μ k)
    {k : ℕ} (hk : Nat.ceil (((κ + 1) * |Real.log ν|) / r) ≤ k) :
    μ k ≤ ν := by
  have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  have hμ_rpow : μ k ≤ (1 - r) ^ k * ν ^ (-κ) :=
    (armijo_geometric_decay hr1.le hstep k).trans
      (mul_le_mul_of_nonneg_left hμ0 (pow_nonneg h1r_nn k))
  have hexp_step : (1 - r) ^ k ≤ Real.exp (-(k : ℝ) * r) := by
    have h1 : 1 - r ≤ Real.exp (-r) := by
      simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-r)
    have h2 : (1 - r) ^ k ≤ (Real.exp (-r)) ^ k := pow_le_pow_left₀ h1r_nn h1 k
    have h3 : (Real.exp (-r)) ^ k = Real.exp (-(k : ℝ) * r) := by
      rw [← Real.exp_natCast_mul]; ring_nf
    exact h2.trans_eq h3
  have habs_log : |Real.log ν| = -Real.log ν := abs_of_neg (Real.log_neg hν0 hν1)
  have hk_real : ((κ + 1) * |Real.log ν|) / r ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk_mul : (κ + 1) * (-Real.log ν) ≤ (k : ℝ) * r := by
    rw [← habs_log]
    exact (div_le_iff₀ hr0).mp hk_real
  have hν_rpow : ν ^ (-κ) = Real.exp ((-κ) * Real.log ν) := by
    rw [Real.rpow_def_of_pos hν0, mul_comm]
  calc
    μ k ≤ (1 - r) ^ k * ν ^ (-κ) := hμ_rpow
    _ = (1 - r) ^ k * Real.exp ((-κ) * Real.log ν) := by rw [hν_rpow]
    _ ≤ Real.exp (-(k : ℝ) * r) * Real.exp ((-κ) * Real.log ν) :=
        mul_le_mul_of_nonneg_right hexp_step (Real.exp_pos _).le
    _ = Real.exp (-(k : ℝ) * r + (-κ) * Real.log ν) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.log ν) := Real.exp_le_exp.mpr (by linarith)
    _ = ν := Real.exp_log hν0

end GenericStartAndArmijo

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: existence of valid parameters and step vectors satisfying
`inexact_step_inequalities` at `α = minInexactStepsize`. -/
theorem exists_inexact_step_fin_two :
    ∃ (x s dx ds : Fin 2 → ℝ) (γ σMin σMax δ M ω : ℝ),
      0 < minInexactStepsize γ σMin σMax δ M ∧
      (∀ j, 0 < (x + minInexactStepsize γ σMin σMax δ M • dx) j ∧
        0 < (s + minInexactStepsize γ σMin σMax δ M • ds) j) ∧
      compMeasure (x + minInexactStepsize γ σMin σMax δ M • dx)
          (s + minInexactStepsize γ σMin σMax δ M • ds) ≤
        (1 - 0.01 * minInexactStepsize γ σMin σMax δ M) * compMeasure x s ∧
      (1 - ω * minInexactStepsize γ σMin σMax δ M) * (x ⬝ᵥ s) ≤
        (x + minInexactStepsize γ σMin σMax δ M • dx) ⬝ᵥ
          (s + minInexactStepsize γ σMin σMax δ M • ds) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ -1 / 4, fun _ ↦ -1 / 4,
    1 / 2, 1 / 4, 1 / 2, 1 / 4, 1, 3 / 4, ?_⟩
  have hcomp_eq : compMeasure (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
    rw [compMeasure_eq_div]; simp [dotProduct]
  have hpos_step : 0 < minInexactStepsize (1 / 2) (1 / 4) (1 / 2) (1 / 4) 1 :=
    minInexactStepsize_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hineq := inexact_step_inequalities (x := fun _ : Fin 2 ↦ (1 : ℝ)) (s := fun _ ↦ 1)
    (dx := fun _ ↦ -1 / 4) (ds := fun _ ↦ -1 / 4)
    (γ := 1 / 2) (σMin := 1 / 4) (σ := 1 / 2) (σMax := 1 / 2) (δ := 1 / 4) (M := 1) (ω := 3 / 4)
    (α := minInexactStepsize (1 / 2) (1 / 4) (1 / 2) (1 / 4) 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩)
    (fun _ ↦ by rw [hcomp_eq]; constructor <;> norm_num)
    (fun _ ↦ by constructor <;> norm_num)
    (fun _ ↦ by rw [hcomp_eq]; norm_num)
    hpos_step.le le_rfl
  exact ⟨hpos_step, hineq.1, hineq.2.2.2.1, hineq.2.2.2.2⟩

/-- Sharpness witness on `Fin 2`: dropping `σMax < 0.99` allows `minInexactStepsize < 0`, and
taking `σ = 1` with zero step violates the `0.01` Armijo decrease for every `α > 0`. -/
theorem exists_not_inexact_step_of_sigma_ge_fin_two :
    ∃ (x s dx ds : Fin 2 → ℝ) (γ σMin σMax δ M : ℝ),
      ¬ (σMax < 0.99) ∧ minInexactStepsize γ σMin σMax δ M < 0 ∧
      ∀ α > 0, ¬ compMeasure (x + α • dx) (s + α • ds) ≤
        (1 - 0.01 * α) * compMeasure x s := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, 0, 0, 1 / 2, 1 / 4, 1, 1 / 4, 1, by norm_num, ?_, ?_⟩
  · rw [minInexactStepsize_def]
    refine min_lt_of_right_lt (min_lt_of_right_lt (min_lt_of_left_lt ?_))
    norm_num
  · intro α hα hle
    have hcomp_eq : compMeasure (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
      rw [compMeasure_eq_div]; simp [dotProduct]
    simp only [smul_zero, add_zero, hcomp_eq, mul_one] at hle
    linarith

/-- Non-vacuity witness on `Fin 2`: existence of a concrete LP step satisfying
`wright_lemma_6_7` at `α = wrightMinStepsize`. -/
theorem exists_wright_step_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c x s dx ds : Fin 2 → ℝ) (y dy : Fin 2 → ℝ)
      (γ β rP0Norm rD0Norm mu0 σMin σMax C2 : ℝ),
      0 < wrightMinStepsize γ σMin σMax C2 ∧
      InCentralPathNbhd 0 A b c γ β rP0Norm rD0Norm mu0
        (x + wrightMinStepsize γ σMin σMax C2 • dx)
        (y + wrightMinStepsize γ σMin σMax C2 • dy)
        (s + wrightMinStepsize γ σMin σMax C2 • ds) ∧
      compMeasure (x + wrightMinStepsize γ σMin σMax C2 • dx)
          (s + wrightMinStepsize γ σMin σMax C2 • ds) ≤
        (1 - 0.01 * wrightMinStepsize γ σMin σMax C2) * compMeasure x s := by
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    0, fun _ ↦ -1 / 2, 0, fun _ ↦ 1 / 2, 1 / 2, 1, 0, 0, 1, 1 / 4, 1 / 2, 1, ?_⟩
  have hcomp_eq : compMeasure (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
    rw [compMeasure_eq_div]; simp [dotProduct]
  have hrP : primalResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
    rw [primalResidual_eq_zero_iff, Matrix.one_mulVec]
  have hrD : dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ ↦ 1) (fun _ ↦ 1) 0 (fun _ ↦ 1) = 0 := by
    rw [dualResidual_eq_zero_iff, Matrix.transpose_one, Matrix.one_mulVec, Matrix.zero_mulVec,
      sub_zero, zero_add]
  have hnbhd : InCentralPathNbhd (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 0 0 1 (fun _ ↦ 1) 0 (fun _ ↦ 1) := by
    rw [inCentralPathNbhd_iff, hcomp_eq, hrP, hrD, vecNorm_zero]
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ ?_, ?_, ?_⟩ <;> norm_num
  have hpos : 0 < wrightMinStepsize (1 / 2) (1 / 4) (1 / 2) 1 :=
    wrightMinStepsize_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h67 := wright_lemma_6_7 (A := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (b := fun _ ↦ 1)
    (c := fun _ ↦ 1) (x := fun _ ↦ 1) (s := fun _ ↦ 1) (dx := 0) (ds := fun _ ↦ -1 / 2)
    (y := 0) (dy := fun _ ↦ 1 / 2)
    (γ := 1 / 2) (β := 1) (rP0Norm := 0) (rD0Norm := 0) (mu0 := 1)
    (σMin := 1 / 4) (σ := 1 / 2) (σMax := 1 / 2) (C2 := 1)
    (α := wrightMinStepsize (1 / 2) (1 / 4) (1 / 2) 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hnbhd
    (fun _ ↦ by rw [hcomp_eq]; simp) (by rw [hcomp_eq]; simp)
    (fun _ ↦ by rw [hcomp_eq]; norm_num)
    (by rw [hrP, Matrix.mulVec_zero])
    (by rw [hrD, Matrix.transpose_one, Matrix.one_mulVec]; ext j; simp; norm_num)
    ⟨hpos.le, le_rfl⟩
  exact ⟨hpos, h67.1, h67.2⟩

/-- Sharpness witness on `Fin 2`: exceeding `wrightMinStepsize` can leave `InCentralPathNbhd`. -/
theorem exists_not_wright_step_beyond_minStepsize_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c x s dx ds : Fin 2 → ℝ) (y : Fin 2 → ℝ)
      (γ β rP0Norm rD0Norm mu0 σMin σMax C2 α : ℝ),
      InCentralPathNbhd 0 A b c γ β rP0Norm rD0Norm mu0 x y s ∧
      wrightMinStepsize γ σMin σMax C2 < α ∧
      ¬ InCentralPathNbhd 0 A b c γ β rP0Norm rD0Norm mu0
        (x + α • dx) y (s + α • ds) := by
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    ![(-2 : ℝ), 2], ![3 / 2, -5 / 2], 0, 1 / 2, 1, 0, 0, 1, 1 / 4, 1 / 2, 3, 1, ?_, ?_, ?_⟩
  · have hcomp_eq : compMeasure (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
      rw [compMeasure_eq_div]; simp [dotProduct]
    have hrP : primalResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
      rw [primalResidual_eq_zero_iff, Matrix.one_mulVec]
    have hrD : dualResidual (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ ↦ 1) (fun _ ↦ 1) 0 (fun _ ↦ 1) = 0 := by
      rw [dualResidual_eq_zero_iff, Matrix.transpose_one, Matrix.one_mulVec, Matrix.zero_mulVec,
        sub_zero, zero_add]
    rw [inCentralPathNbhd_iff, hcomp_eq, hrP, hrD, vecNorm_zero]
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ ?_, ?_, ?_⟩ <;> norm_num
  · rw [wrightMinStepsize_def]
    refine min_lt_of_left_lt ?_
    norm_num
  · intro hnbhd
    have h0 := hnbhd.x_pos 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- Non-vacuity witness for `armijo_geometric_iter_bound`: `k ↦ (1 / 2) ^ k` with `ν = 1 / 4`,
`κ = 1`, and `r = 1 / 2` satisfies all hypotheses and attains `μ k ≤ 1 / 4` at the bound. -/
theorem exists_armijo_geometric_iter_bound :
    ∃ (μ : ℕ → ℝ) (ν κ r : ℝ),
      0 < ν ∧ ν < 1 ∧ 0 < κ ∧ 0 < r ∧ r < 1 ∧
      μ 0 ≤ ν ^ (-κ) ∧ (∀ k, μ (k + 1) ≤ (1 - r) * μ k) ∧
      ∀ k, Nat.ceil (((κ + 1) * |Real.log ν|) / r) ≤ k → μ k ≤ ν := by
  refine ⟨fun k ↦ (1 / 2 : ℝ) ^ k, 1 / 4, 1, 1 / 2, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro k
    dsimp only
    rw [pow_succ']
    norm_num
  · intro k hk
    exact armijo_geometric_iter_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun j ↦ by simp only [pow_succ']; norm_num) hk

/-- Sharpness witness for `armijo_geometric_iter_bound`: dropping `0 < r` (`r = 0`) allows a
constant sequence `μ k = 1` that never falls below `ν = 1 / 2`. -/
theorem exists_not_armijo_geometric_before_bound :
    ∃ (μ : ℕ → ℝ) (ν κ r : ℝ),
      0 < ν ∧ ν < 1 ∧ 0 < κ ∧ ¬ (0 < r) ∧ r < 1 ∧
      μ 0 ≤ ν ^ (-κ) ∧ (∀ k, μ (k + 1) ≤ (1 - r) * μ k) ∧
      ∀ k, ¬ (μ k ≤ ν) := by
  refine ⟨fun _ ↦ 1, 1 / 2, 1, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ hle ↦ by norm_num at hle⟩

end Witnesses

end Optimization.InteriorPoint
