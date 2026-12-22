module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.AnalyticBesov.Parseval
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Schur–Carlson Bounds, Root Transforms, Inverse Coefficients, and Symmetric Toeplitz Determinants

This module develops four interconnected tools for coefficient problems in geometric function
theory on the open unit disc `Metric.ball (0 : ℂ) 1`:

1. **Schur–Carlson, Livingston, and finite Parseval bounds**: first- and second-order coefficient
   inequalities for bounded holomorphic functions into the closed unit disc (including Carlson's
   inequality), explicit first- through third-order Taylor coefficients of the Cayley–Schwarz
   contraction `Complex.cayleySchwarzMap`, Livingston's sharp inequality `|p₃ - p₁ p₂| ≤ 2` on the
   normalized Carathéodory class $\mathcal{P}$, and the finite Parseval coefficient inequality.
2. **Holomorphic $k$-th root transform**: `PaperLib.Complex.rootTransformDisc`, extracting the
   normalized holomorphic $k$-th root $F_k(z) = z \exp(H(z^k)/k)$ when $\Delta_0 f$ is
   nonvanishing on `Metric.ball (0 : ℂ) 1`, preserving $\mathcal{A}$ and $\mathcal{S}$, and
   computing its sparse Taylor expansion up to degree $2 k + 1$.
3. **Local inverse Taylor coefficients up to order $4$**: formulas expressing the second, third,
   and fourth Taylor coefficients of any local holomorphic right inverse at `0` of
   `f ∈ Complex.IsNormalizedAnalytic` in terms of the Taylor coefficients of `f`.
4. **Symmetric Toeplitz matrices and determinants**: `PaperLib.Matrix.symmToeplitzSubmatrix`
   over arbitrary types and commutative rings with explicit $1 \times 1$, $2 \times 2$, and
   $3 \times 3$ determinant factorizations, specialized via
   `PaperLib.Complex.taylorSymmToeplitzDet` to Taylor coefficients at `0`.

## Main definitions

- `PaperLib.Matrix.symmToeplitzSubmatrix`: the `q × q` symmetric Toeplitz matrix $T_q(n)(a)$
  whose `(i, j)`-entry is `a (n + |(i : ℤ) - (j : ℤ)|)`.
- `PaperLib.Complex.rootTransformDisc`: the holomorphic $k$-th root transform
  $F_k(z) = z \exp(H(z^k)/k)$ on `Metric.ball (0 : ℂ) 1`.
- `PaperLib.Complex.taylorSymmToeplitzDet`: the `q × q` symmetric Toeplitz determinant
  $T_q(n)(f) = \det T_q(n)(m \mapsto f^{(m)}(0) / m!)$ of Taylor coefficients at `0`.

## Main results

- `PaperLib.Complex.norm_eval_zero_le_one_of_norm_le_one_ball`,
  `PaperLib.Complex.schwarzPick_norm_deriv_zero_le_one_sub_sq`,
  `PaperLib.Complex.carlson_norm_taylorCoeffZero_two_le`,
  `PaperLib.Complex.carlson_norm_taylorCoeffZero_two_le_one_sub_sq`: Schur–Pick and Carlson
  inequalities for bounded holomorphic maps into the unit disc.
- `PaperLib.Complex.IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_one`,
  `PaperLib.Complex.IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_two`,
  `PaperLib.Complex.IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_three`,
  `PaperLib.Complex.IsNormalizedCaratheodory.livingston_norm_taylorCoeffZero_three_sub_mul_le`,
  `PaperLib.Complex.exists_isNormalizedCaratheodory_livingston_eq`,
  `PaperLib.Complex.parseval_sum_norm_taylorCoeffZero_sq_le`: Cayley–Schwarz Taylor formulas,
  Livingston's Carathéodory inequality, and finite Parseval bound.
- `PaperLib.Complex.isNormalizedAnalytic_rootTransformDisc`,
  `PaperLib.Complex.rootTransformDisc_pow_eq`, `PaperLib.Complex.rootTransformDisc_one_eqOn`,
  `PaperLib.Complex.rootTransformDisc_id_eqOn`,
  `PaperLib.Complex.IsSchlicht.isSchlicht_rootTransformDisc`,
  `PaperLib.Complex.taylorCoeffZero_rootTransformDisc_eq_zero_of_mod_ne`,
  `PaperLib.Complex.taylorCoeffZero_rootTransformDisc_add_one`,
  `PaperLib.Complex.taylorCoeffZero_rootTransformDisc_two_mul_add_one`: univalence and Taylor
  coefficient properties of the holomorphic $k$-th root transform.
- `PaperLib.Complex.IsNormalizedAnalytic.localInverse_taylorCoeffZero_two`,
  `PaperLib.Complex.IsNormalizedAnalytic.localInverse_taylorCoeffZero_three`,
  `PaperLib.Complex.IsNormalizedAnalytic.localInverse_taylorCoeffZero_four`: inverse Taylor
  coefficients up to order $4$.
- `PaperLib.Matrix.isSymm_symmToeplitzSubmatrix`,
  `PaperLib.Matrix.det_symmToeplitzSubmatrix_one`,
  `PaperLib.Matrix.det_symmToeplitzSubmatrix_two`,
  `PaperLib.Matrix.det_symmToeplitzSubmatrix_three`,
  `PaperLib.Complex.taylorSymmToeplitzDet_one`, `PaperLib.Complex.taylorSymmToeplitzDet_two`,
  `PaperLib.Complex.taylorSymmToeplitzDet_three`,
  `PaperLib.Complex.IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one`: symmetric Toeplitz
  matrices and their determinants.

## References

- J. Schur, *Über Potenzreihen, die im Innern des Einheitskreises beschränkt sind*, Journal für die
  reine und angewandte Mathematik (1917), DOI: `10.1515/crll.1917.147.205`.
- Karl Löwner, *Untersuchungen über schlichte konforme Abbildungen des Einheitskreises. I*,
  Mathematische Annalen **89** (1923), no. 1–2, 103–121, DOI: `10.1007/bf01448091`.
- M. Fekete and G. Szegö, *Eine Bemerkung über ungerade schlichte Funktionen*, Journal of the
  London Mathematical Society **s1-8** (1933), no. 2, 85–89, DOI: `10.1112/jlms/s1-8.2.85`.
- A. Schaeffer and D. Spencer, *Coefficient Regions for Schlicht Functions*, American Mathematical
  Society, 2016, DOI: `10.1090/coll/035`.
- I. Milin, *Univalent Functions and Orthonormal Systems*, American Mathematical Society, 2008,
  DOI: `10.1090/mmono/049`.
- Derek K. Thomas, Nikola Tuneski, and Allu Vasudevarao, *Univalent Functions*, De Gruyter, 2018,
  DOI: `10.1515/9783110560961`.
* Hesam Mahzoon, Rahim Kargar, *Further results for a subclass of univalent functions related
  with differential equation*, arXiv:1901.02408 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Symmetric Toeplitz matrices over commutative rings -/

namespace PaperLib.Matrix

open _root_.Matrix

/-- The `q × q` symmetric Toeplitz matrix $T_q(n)(a)$ associated to a sequence `a : ℕ → R` and
indices `q, n : ℕ`, whose `(i, j)`-entry is `a (n + |(i : ℤ) - (j : ℤ)|)`. -/
def symmToeplitzSubmatrix {R : Type*} (a : ℕ → R) (q n : ℕ) : Matrix (Fin q) (Fin q) R :=
  Matrix.of fun i j ↦ a (n + Int.natAbs ((i : ℤ) - (j : ℤ)))

/-- Definitional formula for `PaperLib.Matrix.symmToeplitzSubmatrix`. -/
theorem symmToeplitzSubmatrix_def {R : Type*} (a : ℕ → R) (q n : ℕ) :
    symmToeplitzSubmatrix a q n =
      Matrix.of fun i j : Fin q ↦ a (n + Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  rw [symmToeplitzSubmatrix]

/-- Entrywise evaluation of `PaperLib.Matrix.symmToeplitzSubmatrix`. -/
@[simp, grind =]
theorem symmToeplitzSubmatrix_apply {R : Type*} (a : ℕ → R) (q n : ℕ) (i j : Fin q) :
    symmToeplitzSubmatrix a q n i j = a (n + Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  rw [symmToeplitzSubmatrix, Matrix.of_apply]

/-- Every symmetric Toeplitz matrix `PaperLib.Matrix.symmToeplitzSubmatrix a q n` is symmetric. -/
theorem isSymm_symmToeplitzSubmatrix {R : Type*} (a : ℕ → R) (q n : ℕ) :
    (symmToeplitzSubmatrix a q n).IsSymm :=
  IsSymm.ext fun i j ↦ by simp only [symmToeplitzSubmatrix_apply]; rw [← Int.natAbs_neg, neg_sub]

/-- Determinant of a `1 × 1` symmetric Toeplitz matrix over a commutative ring. -/
theorem det_symmToeplitzSubmatrix_one {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    (symmToeplitzSubmatrix a 1 n).det = a n := by rw [Matrix.det_fin_one]; simp

/-- Determinant of a `2 × 2` symmetric Toeplitz matrix over a commutative ring:
`det T_2(n)(a) = a n ^ 2 - a (n + 1) ^ 2`. -/
theorem det_symmToeplitzSubmatrix_two {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    (symmToeplitzSubmatrix a 2 n).det = a n ^ 2 - a (n + 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [symmToeplitzSubmatrix_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  norm_num; ring

/-- Determinant of a `3 × 3` symmetric Toeplitz matrix over a commutative ring:
`det T_3(n)(a) = (a n - a (n + 2)) * (a n ^ 2 - 2 * a (n + 1) ^ 2 + a n * a (n + 2))`. -/
theorem det_symmToeplitzSubmatrix_three {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    (symmToeplitzSubmatrix a 3 n).det =
      (a n - a (n + 2)) * (a n ^ 2 - 2 * a (n + 1) ^ 2 + a n * a (n + 2)) := by
  rw [Matrix.det_fin_three]
  simp only [symmToeplitzSubmatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat]
  norm_num; ring

end PaperLib.Matrix

namespace PaperLib.Complex

open _root_.Complex

/-! ### Private Taylor coefficient calculus at the origin -/

section TaylorHelpers
private lemma analyticAt_fun_id : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id

private lemma taylorCoeffZero_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeffZero_neg (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ -f z) n = -taylorCoeffZero f n := by
  simpa only [neg_one_mul] using taylorCoeffZero_const_mul (-1) f n

private lemma taylorCoeffZero_const (c : ℂ) (n : ℕ) :
    taylorCoeffZero (fun _ ↦ c) n = if n = 0 then c else 0 := by
  cases n with
  | zero => simp
  | succ _ => simp [taylorCoeffZero_def, iteratedDeriv_const]

private lemma taylorCoeffZero_id (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z) n = if n = 1 then 1 else 0 := by
  rw [taylorCoeffZero_def, iteratedDeriv_fun_id_zero]; split_ifs with h <;> simp [h]

private lemma taylorCoeffZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z + g z) n = taylorCoeffZero f n + taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def,
    show (fun z ↦ f z + g z) = f + g from rfl,
    iteratedDeriv_add (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), add_div]

private lemma taylorCoeffZero_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z - g z) n = taylorCoeffZero f n - taylorCoeffZero g n := by
  simpa only [sub_eq_add_neg, taylorCoeffZero_neg] using taylorCoeffZero_add hf hg.fun_neg n

private lemma taylorCoeffZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [taylorCoeffZero_def,
    iteratedDeriv_fun_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfs : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hchoose : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [taylorCoeffZero_def, taylorCoeffZero_def]; field_simp [hfn, hfi, hfs]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * hchoose

private lemma taylorCoeffZero_mul_id {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * f z) (n + 1) = taylorCoeffZero f n := by
  rw [taylorCoeffZero_mul analyticAt_fun_id hf (n + 1), Finset.sum_eq_single 1]
  · simp
  · intro i _ hi; simp [taylorCoeffZero_id, hi]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma analyticAt_dslope_zero {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (dslope F 0) 0 := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hF.eventually_analyticAt
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  exact ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr
    fun _ hz ↦ (hball (mem_ball.mp hz)).differentiableAt.differentiableWithinAt).analyticAt
    (isOpen_ball.mem_nhds h0)

private lemma eq_add_mul_dslope_zero (F : ℂ → ℂ) (z : ℂ) : F z = F 0 + z * dslope F 0 z := by
  have h := sub_smul_dslope F 0 z; rw [sub_zero, smul_eq_mul] at h; linear_combination -h

private lemma taylorCoeffZero_dslope {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (n : ℕ) :
    taylorCoeffZero (dslope F 0) n = taylorCoeffZero F (n + 1) := by
  have hd := analyticAt_dslope_zero hF
  conv_rhs => rw [funext (eq_add_mul_dslope_zero F)]
  rw [taylorCoeffZero_add analyticAt_const (analyticAt_fun_id.fun_mul hd) (n + 1),
    taylorCoeffZero_const _ (n + 1), ite_eq_right (Nat.succ_ne_zero n), zero_add,
    taylorCoeffZero_mul_id hd n]

private lemma analyticAt_zero_of_ball {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) :
    AnalyticAt ℂ F 0 :=
  hF.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
end TaylorHelpers

/-! ### Schur–Carlson, Livingston, and finite Parseval coefficient bounds -/

section SchurCarlson

/-- Evaluating a function bounded in norm by `1` on `Metric.ball (0 : ℂ) 1` at the origin yields
`‖ψ 0‖ ≤ 1`. -/
theorem norm_eval_zero_le_one_of_norm_le_one_ball {ψ : ℂ → ℂ}
    (hbdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) : ‖ψ 0‖ ≤ 1 :=
  hbdd 0 (mem_ball_self one_pos)

private lemma mapsTo_ball_of_norm_le_one_of_norm_zero_lt_one {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hbdd : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1)
    (hc₀ : ‖ψ 0‖ < 1) : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (hbdd z hz) fun hmax ↦ ?_
  have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) z := fun w hw ↦ by
    simp only [Function.comp_apply, hmax]; exact hbdd w hw
  have hconst := eq_const_of_exists_max hψ hz hismax (mem_ball_self one_pos)
  rw [Function.const_apply] at hconst; linarith [hconst ▸ hmax]

/-- **Schur–Pick derivative bound at the origin.** For `ψ` holomorphic on `Metric.ball (0 : ℂ) 1`
with `‖ψ z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`, we have `‖deriv ψ 0‖ ≤ 1 - ‖ψ 0‖ ^ 2`. -/
theorem schwarzPick_norm_deriv_zero_le_one_sub_sq {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hbdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) : ‖deriv ψ 0‖ ≤ 1 - ‖ψ 0‖ ^ 2 := by
  rcases (norm_eval_zero_le_one_of_norm_le_one_ball hbdd).eq_or_lt with hc₀_eq | hc₀_lt
  · have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) 0 := fun z hz ↦ by
      simp only [Function.comp_apply, hc₀_eq]; exact hbdd z hz
    have hev : ψ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ ψ 0 :=
      (eq_const_of_exists_max hψ (mem_ball_self one_pos) hismax).eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rw [hev.deriv_eq, deriv_const, norm_zero, hc₀_eq]; norm_num
  · have hmaps := mapsTo_ball_of_norm_le_one_of_norm_zero_lt_one hψ hbdd hc₀_lt
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ hmaps (mem_ball_self one_pos)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at hsp
    exact (div_le_one (by nlinarith [norm_nonneg (ψ 0)])).mp hsp

/-- **Carlson's inequality** for the second Taylor coefficient of a holomorphic function `ψ` on
`Metric.ball (0 : ℂ) 1` bounded in norm by `1`:
`(1 + ‖ψ 0‖) * ‖taylorCoeffZero ψ 2‖ ≤ (1 - ‖ψ 0‖ ^ 2) * (1 + ‖ψ 0‖) - ‖deriv ψ 0‖ ^ 2`. -/
theorem carlson_norm_taylorCoeffZero_two_le {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hbdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) :
    (1 + ‖ψ 0‖) * ‖taylorCoeffZero ψ 2‖ ≤
      (1 - ‖ψ 0‖ ^ 2) * (1 + ‖ψ 0‖) - ‖deriv ψ 0‖ ^ 2 := by
  set c₀ : ℂ := ψ 0
  rcases (norm_eval_zero_le_one_of_norm_le_one_ball hbdd).eq_or_lt with hc₀_eq | hc₀_lt
  · have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) 0 := fun z hz ↦ by
      simp only [Function.comp_apply, hc₀_eq]; exact hbdd z hz
    have hev : ψ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ c₀ :=
      (eq_const_of_exists_max hψ (mem_ball_self one_pos) hismax).eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hd : deriv ψ 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    have hc2 : taylorCoeffZero ψ 2 = 0 := by
      rw [taylorCoeffZero_congr_nhds hev 2, taylorCoeffZero_const]; simp
    rw [hc2, hd, show ‖c₀‖ = 1 from hc₀_eq]; norm_num
  · have hmaps := mapsTo_ball_of_norm_le_one_of_norm_zero_lt_one hψ hbdd hc₀_lt
    let g : ℂ → ℂ := (fun w ↦ (w - c₀) / (1 - starRingEnd ℂ c₀ * w)) ∘ ψ
    have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
      ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hc₀_lt).comp hψ hmaps,
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hc₀_lt).comp hmaps,
        by simp [g, c₀]⟩
    have hψ_an := analyticAt_zero_of_ball hψ
    have hg_an := analyticAt_zero_of_ball hg.differentiableOn
    have hrel : (fun z ↦ ψ z * (1 + starRingEnd ℂ c₀ * g z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ g z + c₀ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hc₀_lt (hmaps hz)
      have hψ_eq : ψ z = (g z + c₀) / (1 + starRingEnd ℂ c₀ * g z) := by
        simpa only [g, Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul] using hinv.symm
      have hden_ne : 1 + starRingEnd ℂ c₀ * g z ≠ 0 := fun h0 ↦ by
        have hlt : ‖starRingEnd ℂ c₀ * g z‖ < 1 := by
          rw [norm_mul, norm_conj]
          nlinarith [norm_nonneg c₀, norm_nonneg (g z), mem_ball_zero_iff.mp (hg.mapsTo hz)]
        have hnorm : ‖starRingEnd ℂ c₀ * g z‖ = 1 := by
          simpa [norm_neg] using congrArg norm (by linear_combination -h0 :
            -(starRingEnd ℂ c₀ * g z) = 1)
        linarith
      rw [hψ_eq, div_mul_cancel₀ _ hden_ne]
    let D : ℂ → ℂ := fun z ↦ 1 + starRingEnd ℂ c₀ * g z
    have hD_an : AnalyticAt ℂ D 0 := analyticAt_const.fun_add (analyticAt_const.fun_mul hg_an)
    have hD0 : taylorCoeffZero D 0 = 1 := by simp [D, hg.map_zero]
    have hD1 : taylorCoeffZero D 1 = starRingEnd ℂ c₀ * deriv g 0 := by
      change taylorCoeffZero (fun z ↦ (1 : ℂ) + starRingEnd ℂ c₀ * g z) 1 = _
      rw [taylorCoeffZero_add analyticAt_const (analyticAt_const.fun_mul hg_an) 1,
        taylorCoeffZero_const, ite_eq_right one_ne_zero, zero_add, taylorCoeffZero_const_mul,
        taylorCoeffZero_one]
    have hD2 : taylorCoeffZero D 2 = starRingEnd ℂ c₀ * taylorCoeffZero g 2 := by
      change taylorCoeffZero (fun z ↦ (1 : ℂ) + starRingEnd ℂ c₀ * g z) 2 = _
      rw [taylorCoeffZero_add analyticAt_const (analyticAt_const.fun_mul hg_an) 2,
        taylorCoeffZero_const, ite_eq_right (by decide), zero_add, taylorCoeffZero_const_mul]
    have hcast : ((1 - ‖c₀‖ ^ 2 : ℝ) : ℂ) = 1 - c₀ * starRingEnd ℂ c₀ := by
      rw [mul_comm, conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
    have hc1_eq : deriv ψ 0 = ((1 - ‖c₀‖ ^ 2 : ℝ) : ℂ) * deriv g 0 := by
      have h1 := taylorCoeffZero_congr_nhds hrel 1
      rw [taylorCoeffZero_mul hψ_an hD_an 1, Finset.sum_range_succ, Finset.sum_range_one,
        taylorCoeffZero_add hg_an analyticAt_const 1, taylorCoeffZero_const,
        ite_eq_right one_ne_zero, add_zero, taylorCoeffZero_zero, show ψ 0 = c₀ from rfl,
        taylorCoeffZero_one ψ, taylorCoeffZero_one g, hD0, hD1] at h1
      rw [hcast]; linear_combination h1
    have hc2_eq : taylorCoeffZero ψ 2 =
        ((1 - ‖c₀‖ ^ 2 : ℝ) : ℂ) * (taylorCoeffZero g 2 - starRingEnd ℂ c₀ * deriv g 0 ^ 2) := by
      have h2 := taylorCoeffZero_congr_nhds hrel 2
      rw [taylorCoeffZero_mul hψ_an hD_an 2, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, taylorCoeffZero_add hg_an analyticAt_const 2,
        taylorCoeffZero_const, ite_eq_right (by decide), add_zero, taylorCoeffZero_zero,
        show ψ 0 = c₀ from rfl, taylorCoeffZero_one ψ, hD0, hD1, hD2, hc1_eq] at h2
      rw [hcast] at h2 ⊢; linear_combination h2
    have hφ_diff : DifferentiableOn ℂ (dslope g 0) (ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg.differentiableOn
    have hg2_le : ‖taylorCoeffZero g 2‖ ≤ 1 - ‖deriv g 0‖ ^ 2 := by
      rw [← taylorCoeffZero_dslope hg_an 1, taylorCoeffZero_one, ← dslope_same g 0]
      exact schwarzPick_norm_deriv_zero_le_one_sub_sq hφ_diff fun _ hz ↦ hg.norm_dslope_le_one hz
    have h1c_nn : 0 ≤ 1 - ‖c₀‖ ^ 2 := by nlinarith [norm_nonneg c₀]
    have hc1_norm : ‖deriv ψ 0‖ = (1 - ‖c₀‖ ^ 2) * ‖deriv g 0‖ := by
      rw [hc1_eq, norm_mul, norm_real, Real.norm_of_nonneg h1c_nn]
    have hc2_norm : ‖taylorCoeffZero ψ 2‖ ≤
        (1 - ‖c₀‖ ^ 2) * (1 - ‖deriv g 0‖ ^ 2 + ‖c₀‖ * ‖deriv g 0‖ ^ 2) := by
      rw [hc2_eq, norm_mul, norm_real, Real.norm_of_nonneg h1c_nn]
      refine mul_le_mul_of_nonneg_left ?_ h1c_nn
      calc ‖taylorCoeffZero g 2 - starRingEnd ℂ c₀ * deriv g 0 ^ 2‖
          ≤ ‖taylorCoeffZero g 2‖ + ‖starRingEnd ℂ c₀ * deriv g 0 ^ 2‖ := norm_sub_le _ _
        _ = ‖taylorCoeffZero g 2‖ + ‖c₀‖ * ‖deriv g 0‖ ^ 2 := by rw [norm_mul, norm_conj, norm_pow]
        _ ≤ 1 - ‖deriv g 0‖ ^ 2 + ‖c₀‖ * ‖deriv g 0‖ ^ 2 := by linarith
    have hmul_le := mul_le_mul_of_nonneg_left hc2_norm (by positivity : 0 ≤ 1 + ‖c₀‖)
    have halg : (1 + ‖c₀‖) * ((1 - ‖c₀‖ ^ 2) * (1 - ‖deriv g 0‖ ^ 2 + ‖c₀‖ * ‖deriv g 0‖ ^ 2)) =
        (1 - ‖c₀‖ ^ 2) * (1 + ‖c₀‖) - ((1 - ‖c₀‖ ^ 2) * ‖deriv g 0‖) ^ 2 := by ring
    rwa [halg, ← hc1_norm] at hmul_le

/-- **Second-order Schur–Carlson bound.** For `ψ` holomorphic on `Metric.ball (0 : ℂ) 1` with
`‖ψ z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`, we have `‖taylorCoeffZero ψ 2‖ ≤ 1 - ‖ψ 0‖ ^ 2`. -/
theorem carlson_norm_taylorCoeffZero_two_le_one_sub_sq {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hbdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) : ‖taylorCoeffZero ψ 2‖ ≤ 1 - ‖ψ 0‖ ^ 2 := by
  nlinarith [carlson_norm_taylorCoeffZero_two_le hψ hbdd, norm_nonneg (ψ 0), sq_nonneg ‖deriv ψ 0‖]

end SchurCarlson

section LivingstonAndParseval

private lemma cayleySchwarzMap_taylorCoeff_one_two_three {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    taylorCoeffZero (cayleySchwarzMap p) 1 = (1 / 2 : ℂ) * taylorCoeffZero p 1 ∧
      taylorCoeffZero (cayleySchwarzMap p) 2 =
        (1 / 2 : ℂ) * (taylorCoeffZero p 2 - (1 / 2 : ℂ) * taylorCoeffZero p 1 ^ 2) ∧
      taylorCoeffZero (cayleySchwarzMap p) 3 =
        (1 / 2 : ℂ) * (taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          (1 / 4 : ℂ) * taylorCoeffZero p 1 ^ 3) := by
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := cayleySchwarzMap p
  have hp_an : AnalyticAt ℂ p 0 :=
    analyticAt_zero_of_ball (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hω_an : AnalyticAt ℂ ω 0 := analyticAt_zero_of_ball hω_diff
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hlt : ‖ω z‖ < 1 := (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
    rw [hp_eq z hz, div_mul_cancel₀ _ (isUnit_one_sub_of_norm_lt_one hlt).ne_zero]
  let q : ℂ → ℂ := fun z ↦ 1 - ω z
  have hq_an : AnalyticAt ℂ q 0 := analyticAt_const.fun_sub hω_an
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_zero]; dsimp only [q, ω]; rw [hω0, sub_zero]
  have hq_succ : ∀ k : ℕ, taylorCoeffZero q (k + 1) = -taylorCoeffZero ω (k + 1) := fun k ↦ by
    change taylorCoeffZero (fun z ↦ (1 : ℂ) - ω z) (k + 1) = _
    rw [taylorCoeffZero_sub analyticAt_const hω_an (k + 1), taylorCoeffZero_const,
      ite_eq_right (Nat.succ_ne_zero k), zero_sub]
  have hrhs : ∀ k : ℕ, taylorCoeffZero (fun z ↦ 1 + ω z) (k + 1) = taylorCoeffZero ω (k + 1) :=
    fun k ↦ by
      rw [taylorCoeffZero_add analyticAt_const hω_an (k + 1), taylorCoeffZero_const,
        ite_eq_right (Nat.succ_ne_zero k), zero_add]
  have heq1 := taylorCoeffZero_congr_nhds hrel 1
  rw [taylorCoeffZero_mul hp_an hq_an 1, hrhs 0, Finset.sum_range_succ, Finset.sum_range_one,
    taylorCoeffZero_zero, hp0, hq0, hq_succ 0] at heq1
  have h1 : taylorCoeffZero ω 1 = (1 / 2 : ℂ) * taylorCoeffZero p 1 := by
    linear_combination -heq1 / 2
  have heq2 := taylorCoeffZero_congr_nhds hrel 2
  rw [taylorCoeffZero_mul hp_an hq_an 2, hrhs 1, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, taylorCoeffZero_zero, hp0, hq0, hq_succ 0, hq_succ 1, h1] at heq2
  have h2 : taylorCoeffZero ω 2 =
      (1 / 2 : ℂ) * (taylorCoeffZero p 2 - (1 / 2 : ℂ) * taylorCoeffZero p 1 ^ 2) := by
    linear_combination -heq2 / 2
  have heq3 := taylorCoeffZero_congr_nhds hrel 3
  rw [taylorCoeffZero_mul hp_an hq_an 3, hrhs 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, taylorCoeffZero_zero, hp0, hq0, hq_succ 0,
    hq_succ 1, hq_succ 2, h1, h2] at heq3
  refine ⟨h1, h2, ?_⟩; linear_combination -heq3 / 2

/-- First Taylor coefficient at `0` of `Complex.cayleySchwarzMap p` for a normalized Carathéodory
function `p`: `ω₁ = (1 / 2) * p₁`. -/
theorem IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_one {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    taylorCoeffZero (cayleySchwarzMap p) 1 = (1 / 2 : ℂ) * taylorCoeffZero p 1 :=
  (cayleySchwarzMap_taylorCoeff_one_two_three hp).1

/-- Second Taylor coefficient at `0` of `Complex.cayleySchwarzMap p` for a normalized Carathéodory
function `p`: `ω₂ = (1 / 2) * (p₂ - (1 / 2) * p₁ ^ 2)`. -/
theorem IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_two {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    taylorCoeffZero (cayleySchwarzMap p) 2 =
      (1 / 2 : ℂ) * (taylorCoeffZero p 2 - (1 / 2 : ℂ) * taylorCoeffZero p 1 ^ 2) :=
  (cayleySchwarzMap_taylorCoeff_one_two_three hp).2.1

/-- Third Taylor coefficient at `0` of `Complex.cayleySchwarzMap p` for a normalized Carathéodory
function `p`: `ω₃ = (1 / 2) * (p₃ - p₁ * p₂ + (1 / 4) * p₁ ^ 3)`. -/
theorem IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_three {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    taylorCoeffZero (cayleySchwarzMap p) 3 =
      (1 / 2 : ℂ) * (taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        (1 / 4 : ℂ) * taylorCoeffZero p 1 ^ 3) :=
  (cayleySchwarzMap_taylorCoeff_one_two_three hp).2.2

/-- **Livingston's Carathéodory inequality.** For every normalized Carathéodory function `p`, its
Taylor coefficients at `0` satisfy `‖p₃ - p₁ * p₂‖ ≤ 2`. -/
theorem IsNormalizedCaratheodory.livingston_norm_taylorCoeffZero_three_sub_mul_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ‖taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 2‖ ≤ 2 := by
  obtain ⟨hω_diff, hω0, hω_norm, _⟩ := hp.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := cayleySchwarzMap p
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω_diff
  have hψ_bdd : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1 := fun _ hz ↦ hω.norm_dslope_le_one hz
  have hω_an : AnalyticAt ℂ ω 0 := analyticAt_zero_of_ball hω_diff
  have hid : taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 2 =
      2 * (taylorCoeffZero ψ 2 - ψ 0 ^ 3) := by
    rw [← taylorCoeffZero_zero ψ, taylorCoeffZero_dslope hω_an 0, taylorCoeffZero_dslope hω_an 2]
    change _ = 2 * (taylorCoeffZero (cayleySchwarzMap p) 3 -
      taylorCoeffZero (cayleySchwarzMap p) 1 ^ 3)
    rw [PaperLib.Complex.IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_one hp,
      PaperLib.Complex.IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_three hp]
    ring
  have h0_le : ‖ψ 0‖ ≤ 1 := norm_eval_zero_le_one_of_norm_le_one_ball hψ_bdd
  have h2_le : ‖taylorCoeffZero ψ 2‖ ≤ 1 - ‖ψ 0‖ ^ 2 :=
    carlson_norm_taylorCoeffZero_two_le_one_sub_sq hψ_diff hψ_bdd
  have hsub_le : ‖taylorCoeffZero ψ 2 - ψ 0 ^ 3‖ ≤ 1 := by
    calc ‖taylorCoeffZero ψ 2 - ψ 0 ^ 3‖
        ≤ ‖taylorCoeffZero ψ 2‖ + ‖ψ 0 ^ 3‖ := norm_sub_le _ _
      _ = ‖taylorCoeffZero ψ 2‖ + ‖ψ 0‖ ^ 3 := by rw [norm_pow]
      _ ≤ 1 - ‖ψ 0‖ ^ 2 + ‖ψ 0‖ ^ 3 := by linarith
      _ ≤ 1 := by nlinarith [sq_nonneg ‖ψ 0‖, norm_nonneg (ψ 0)]
  rw [hid, norm_mul, Complex.norm_ofNat]; linarith

/-- Sharpness witness for Livingston's Carathéodory inequality: there exists a normalized
Carathéodory function attaining `‖p₃ - p₁ * p₂‖ = 2`. -/
theorem exists_isNormalizedCaratheodory_livingston_eq :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      ‖taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 2‖ = 2 := by
  refine ⟨cayleyCaratheodoryKernel, isNormalizedCaratheodory_cayleyCaratheodoryKernel, ?_⟩
  have hc : ∀ n : ℕ, taylorCoeffZero cayleyCaratheodoryKernel n = if n = 0 then 1 else 2 :=
    taylorCoeffZero_eq_of_hasSum_on_ball fun _ hz ↦ hasSum_cayleyCaratheodoryKernel hz
  rw [hc 3, hc 1, hc 2]; norm_num

/-- **Finite Parseval bound.** If `g : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` and bounded
in norm by `M ≥ 0` on `Metric.ball (0 : ℂ) 1`, then for every finite set `s : Finset ℕ`,
`∑ n ∈ s, ‖taylorCoeffZero g n‖ ^ 2 ≤ M ^ 2`. -/
theorem parseval_sum_norm_taylorCoeffZero_sq_le {g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hbdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ M) (s : Finset ℕ) :
    ∑ n ∈ s, ‖taylorCoeffZero g n‖ ^ 2 ≤ M ^ 2 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hrad : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∑ n ∈ s, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n) ≤ M ^ 2 := fun r hr ↦ by
    have hr0 : 0 ≤ r := hr.1.le
    let ρ : ℝ≥0 := ⟨r, hr0⟩
    have hlt_rad : (ρ : ℝ≥0∞) <
        (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero g)).radius :=
      (ENNReal.coe_lt_one_iff.mpr hr.2).trans_le (hasFPowerSeriesOnBall_taylorCoeffZero hg).r_le
    have hsum_c : Summable fun n : ℕ ↦ ‖taylorCoeffZero g n‖ * r ^ n :=
      ((FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero g)).summable_norm_mul_pow
        hlt_rad).congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_norm]; rfl
    have hmem : ∀ θ : AddCircle (1 : ℝ),
        (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
    have hparseval := radialMean_two_eq_tsum_of_hasSum hr0 hsum_c fun θ ↦
      hasSum_taylorCoeffZero_mul_pow hg (hmem θ)
    have hsum_sq : Summable fun n : ℕ ↦ ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n) := by
      refine Summable.of_norm_bounded_eventually_nat hsum_c ?_
      filter_upwards [hsum_c.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
      have hnn : 0 ≤ ‖taylorCoeffZero g n‖ * r ^ n := mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)
      have hsq_eq : ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n) = (‖taylorCoeffZero g n‖ * r ^ n) ^ 2 :=
        by rw [pow_mul]; ring
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)), hsq_eq]; nlinarith
    have hmean_le : DiskHardySpace.radialMean 2 g r ≤ M ^ 2 := by
      rw [DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def]
      have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
          ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ) :=
        ((hg.continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmem).norm).rpow_const
          fun _ ↦ Or.inr zero_le_two
      calc ∫ θ : AddCircle (1 : ℝ),
              ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ) ∂AddCircle.haarAddCircle
          ≤ ∫ _ : AddCircle (1 : ℝ), M ^ 2 ∂AddCircle.haarAddCircle := by
            refine integral_mono
              (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const (M ^ 2)) fun θ ↦ ?_
            rw [Real.rpow_two]
            exact sq_le_sq'
              (by linarith [hM, norm_nonneg (g ((r : ℂ) * PolydiscHardyCore.circleChar θ))])
              (hbdd _ (hmem θ))
        _ = M ^ 2 := by simp [MeasureTheory.probReal_univ]
    calc ∑ n ∈ s, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n)
        ≤ ∑' n : ℕ, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n) :=
          hsum_sq.sum_le_tsum s fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)
      _ = DiskHardySpace.radialMean 2 g r := hparseval.symm
      _ ≤ M ^ 2 := hmean_le
  have hcont : Continuous fun r : ℝ ↦ ∑ n ∈ s, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n) := by
    fun_prop
  have htend : Tendsto (fun r : ℝ ↦ ∑ n ∈ s, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n))
      (𝓝[<] 1) (𝓝 (∑ n ∈ s, ‖taylorCoeffZero g n‖ ^ 2)) := by
    simpa only [one_pow, mul_one] using
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hrad)

end LivingstonAndParseval

/-! ### Holomorphic $k$-th root transform -/

section KthRootTransform

/-- The holomorphic `k`-th root transform $F_k(z) = z \exp(H(z^k) / k)$ of `f : ℂ → ℂ` on
`Metric.ball (0 : ℂ) 1`, where `H` is a holomorphic logarithm of `dslope f 0` on
`Metric.ball (0 : ℂ) 1` satisfying `H 0 = 0` when one exists, defaulting to `z` otherwise. -/
noncomputable def rootTransformDisc (k : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧ H 0 = 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (H w) = dslope f 0 w then
    z * Complex.exp (Classical.choose h (z ^ k) / (k : ℂ))
  else z

/-- Definitional formula for `PaperLib.Complex.rootTransformDisc`. -/
theorem rootTransformDisc_def (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    rootTransformDisc k f z =
      @dite ℂ (∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧ H 0 = 0 ∧
          ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (H w) = dslope f 0 w)
        (Classical.propDecidable _)
        (fun h ↦ z * Complex.exp (Classical.choose h (z ^ k) / (k : ℂ)))
        (fun _ ↦ z) := by
  rw [rootTransformDisc]

/-- Every `k`-th root transform fixes the origin. -/
@[simp, grind =]
theorem rootTransformDisc_zero (k : ℕ) (f : ℂ → ℂ) : rootTransformDisc k f 0 = 0 := by
  classical rw [rootTransformDisc_def]; split_ifs <;> simp

private lemma exists_holomorphic_log_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ H 0 = 0 ∧
      ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (H w) = dslope f 0 w := by
  have hq : DifferentiableOn ℂ (dslope f 0) (ball 0 1) := hf.differentiableOn_dslope
  obtain ⟨P, hP⟩ := ((hq.deriv isOpen_ball).div hq hne).isExactOn_ball
  let H : ℂ → ℂ := fun w ↦ P w - P 0
  have hH_deriv : ∀ w ∈ ball (0 : ℂ) 1,
      HasDerivAt H (deriv (dslope f 0) w / dslope f 0 w) w := fun w hw ↦ (hP w hw).sub_const (P 0)
  let Φ : ℂ → ℂ := fun w ↦ dslope f 0 w * Complex.exp (-H w)
  have hΦ_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt Φ 0 w := fun w hw ↦
    (((hq.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).mul
      (hH_deriv w hw).neg.cexp).congr_deriv (by have := hne w hw; field_simp [this]; ring)
  have hΦ0 : Φ 0 = 1 := by
    dsimp only [Φ, H]; rw [sub_self, neg_zero, exp_zero, hf.dslope_zero, mul_one]
  refine ⟨H, fun w hw ↦ (hH_deriv w hw).differentiableAt.differentiableWithinAt, sub_self _,
    fun w hw ↦ ?_⟩
  have hΦw : dslope f 0 w * Complex.exp (-H w) = 1 :=
    (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun u hu ↦ (hΦ_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hΦ_deriv u hu).deriv) hw (mem_ball_self one_pos)).trans hΦ0
  rw [← one_mul (Complex.exp (H w)), ← hΦw, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private lemma mapsTo_pow_ball {k : ℕ} (hk : 1 ≤ k) :
    MapsTo (fun z : ℂ ↦ z ^ k) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)

private lemma rootTransformDisc_hasSum_and_factor {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ G 0 = 1 ∧
      (∀ z : ℂ, rootTransformDisc k f z = z * G (z ^ k)) ∧
      (∀ w ∈ ball (0 : ℂ) 1, G w ^ k = dslope f 0 w) ∧
      taylorCoeffZero G 1 = (1 / (k : ℂ)) * taylorCoeffZero f 2 ∧
      taylorCoeffZero G 2 =
        (1 / (k : ℂ)) * taylorCoeffZero f 3 -
          (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) ^ 2) * taylorCoeffZero f 2 ^ 2 ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦
          (if 1 ≤ m ∧ (m - 1) % k = 0 then taylorCoeffZero G ((m - 1) / k) else 0) * z ^ m)
          (rootTransformDisc k f z) := by
  classical
  have hex := exists_holomorphic_log_dslope hf hne
  let H : ℂ → ℂ := Classical.choose hex
  obtain ⟨hH_diff, hH0, hH_exp⟩ := Classical.choose_spec hex
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ℂ → ℂ := fun w ↦ (1 / (k : ℂ)) * H w; let G : ℂ → ℂ := fun w ↦ Complex.exp (H w / (k : ℂ))
  have hu_eq : ∀ w, H w / (k : ℂ) = u w := fun w ↦ by simp [u, div_eq_inv_mul]
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) := (hH_diff.div_const (k : ℂ)).cexp
  have hG0 : G 0 = 1 := by dsimp only [G, H]; rw [hH0, zero_div, exp_zero]
  have hFk_eq : ∀ z : ℂ, rootTransformDisc k f z = z * G (z ^ k) :=
    fun _ ↦ by rw [rootTransformDisc_def, dite_eq_left hex]
  have hG_pow : ∀ w ∈ ball (0 : ℂ) 1, G w ^ k = dslope f 0 w := fun w hw ↦ by
    dsimp only [G]; rw [← exp_natCast_mul, mul_div_cancel₀ _ hk_ne, hH_exp w hw]
  have hH_ev : (fun w ↦ (1 / 2 : ℂ) * H w) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 w) := by
    have h0_nhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
    have him : ∀ᶠ w in 𝓝 (0 : ℂ), (H w).im ∈ Ioo (-Real.pi) Real.pi :=
      (Complex.continuous_im.continuousAt.comp
        (hH_diff.differentiableAt h0_nhds).continuousAt).eventually
        (isOpen_Ioo.mem_nhds
          ⟨by simp only [Function.comp_apply, hH0, zero_im]; linarith [Real.pi_pos],
            by simp only [Function.comp_apply, hH0, zero_im]; linarith [Real.pi_pos]⟩)
    filter_upwards [h0_nhds, him] with w hw hI
    rw [← hH_exp w hw, Complex.log_exp hI.1 hI.2.le]
  have hH_coeff : ∀ n : ℕ, taylorCoeffZero H n = 2 * logCoeff f n := fun n ↦ by
    have hc := taylorCoeffZero_congr_nhds hH_ev n
    rw [taylorCoeffZero_const_mul,
      taylorCoeffZero_def (fun w ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 w)), ← logCoeff_def] at hc
    linear_combination 2 * hc
  have ha2_eq : iteratedDeriv 2 f 0 / 2 = taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_def]; norm_num
  have ha3_eq : iteratedDeriv 3 f 0 / 6 = taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_def]; norm_num [Nat.factorial]
  have hu1 : deriv u 0 = (1 / (k : ℂ)) * taylorCoeffZero f 2 := by
    rw [← taylorCoeffZero_one u, taylorCoeffZero_const_mul, hH_coeff 1, hf.logCoeff_one, ha2_eq]
    ring
  have hu2 : taylorCoeffZero u 2 =
      (1 / (k : ℂ)) * (taylorCoeffZero f 3 - (1 / 2 : ℂ) * taylorCoeffZero f 2 ^ 2) := by
    rw [taylorCoeffZero_const_mul, hH_coeff 2, hf.logCoeff_two, ha2_eq, ha3_eq]; ring
  have hu_diff : DifferentiableOn ℂ u (ball 0 1) := (differentiableOn_const _).mul hH_diff
  have hG_deriv_ev : deriv G =ᶠ[𝓝 (0 : ℂ)] fun w ↦ G w * deriv u w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    have hud : HasDerivAt u (deriv u w) w :=
      (hu_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    simpa only [G, hu_eq] using hud.cexp.deriv
  have hG1 : taylorCoeffZero G 1 = (1 / (k : ℂ)) * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_one, hG_deriv_ev.self_of_nhds]
    change G 0 * deriv u 0 = _; rw [hG0, one_mul, hu1]
  have hG2 : taylorCoeffZero G 2 =
      (1 / (k : ℂ)) * taylorCoeffZero f 3 -
        (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) ^ 2) * taylorCoeffZero f 2 ^ 2 := by
    have hG_an := analyticAt_zero_of_ball hG_diff
    have hu'_an := analyticAt_zero_of_ball (hu_diff.deriv isOpen_ball)
    have hdG : taylorCoeffZero (deriv G) 1 = 2 * taylorCoeffZero G 2 := by
      rw [taylorCoeffZero_one, taylorCoeffZero_def, show (2 : ℕ).factorial = 2 from rfl,
        Nat.cast_ofNat, iteratedDeriv_succ, iteratedDeriv_one]; ring
    have hdu : taylorCoeffZero (deriv u) 1 = 2 * taylorCoeffZero u 2 := by
      rw [taylorCoeffZero_one, taylorCoeffZero_def, show (2 : ℕ).factorial = 2 from rfl,
        Nat.cast_ofNat, iteratedDeriv_succ, iteratedDeriv_one]; ring
    have hm := taylorCoeffZero_congr_nhds hG_deriv_ev 1
    rw [hdG, taylorCoeffZero_mul hG_an hu'_an 1, Finset.sum_range_succ, Finset.sum_range_one,
      taylorCoeffZero_zero, taylorCoeffZero_zero, hG0, hdu, hG1, hu1, hu2] at hm
    field_simp [hk_ne, (two_ne_zero : (2 : ℂ) ≠ 0)] at hm ⊢; linear_combination hm
  refine ⟨G, hG_diff, hG0, hFk_eq, hG_pow, hG1, hG2, fun z hz ↦ ?_⟩
  let φ : ℕ → ℕ := fun n ↦ k * n + 1
  have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦
    Nat.mul_left_cancel (by omega) (Nat.add_right_cancel h)
  have hsum_G := (hasSum_taylorCoeffZero_mul_pow hG_diff (mapsTo_pow_ball hk hz)).mul_left z
  rw [hFk_eq z]
  refine (hφ_inj.hasSum_iff ?_).mp (hsum_G.congr_fun fun n ↦ ?_)
  · intro m hm
    have hnot : ¬ (1 ≤ m ∧ (m - 1) % k = 0) := by
      rintro ⟨hm1, hmod⟩; refine hm ⟨(m - 1) / k, ?_⟩
      dsimp only [φ]; have := Nat.div_add_mod (m - 1) k; omega
    rw [ite_eq_right hnot, zero_mul]
  · dsimp only [Function.comp_apply, φ]
    have hcond : 1 ≤ k * n + 1 ∧ (k * n + 1 - 1) % k = 0 :=
      ⟨by omega, by rw [Nat.add_sub_cancel, Nat.mul_mod_right]⟩
    rw [ite_eq_left hcond, Nat.add_sub_cancel, Nat.mul_div_right n (by omega), ← pow_mul,
      mul_left_comm, ← pow_succ']

/-- For `1 ≤ k` and `f ∈ Complex.IsNormalizedAnalytic` with `dslope f 0` nonvanishing on
`Metric.ball (0 : ℂ) 1`, the `k`-th root transform `rootTransformDisc k f` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_rootTransformDisc {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    IsNormalizedAnalytic (rootTransformDisc k f) := by
  obtain ⟨G, hG_diff, hG0, hFk_eq, _, _, _, hsum⟩ := rootTransformDisc_hasSum_and_factor hk hf hne
  have hdiff : DifferentiableOn ℂ (rootTransformDisc k f) (ball 0 1) := by
    rw [funext hFk_eq]
    exact differentiableOn_id.mul (hG_diff.comp (differentiableOn_id.pow k) (mapsTo_pow_ball hk))
  have hc1 := taylorCoeffZero_eq_of_hasSum_on_ball hsum 1
  simp only [le_refl, tsub_self, Nat.zero_mod, and_self, ↓reduceIte, Nat.zero_div,
    taylorCoeffZero_zero, hG0, taylorCoeffZero_one] at hc1
  exact isNormalizedAnalytic_iff.mpr ⟨hdiff, rootTransformDisc_zero k f, hc1⟩

/-- Fundamental `k`-th power identity `(rootTransformDisc k f z) ^ k = f (z ^ k)` on
`Metric.ball (0 : ℂ) 1` when `1 ≤ k`, `IsNormalizedAnalytic f`, and `dslope f 0` is nonvanishing
on `Metric.ball (0 : ℂ) 1`. -/
theorem rootTransformDisc_pow_eq {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (rootTransformDisc k f z) ^ k = f (z ^ k) := by
  obtain ⟨G, _, _, hFk_eq, hG_pow, _, _, _⟩ := rootTransformDisc_hasSum_and_factor hk hf hne
  rw [hFk_eq z, mul_pow, hG_pow (z ^ k) (mapsTo_pow_ball hk hz), ← hf.eq_mul_dslope (z ^ k)]

/-- For `f ∈ Complex.IsNormalizedAnalytic` with `dslope f 0` nonvanishing on
`Metric.ball (0 : ℂ) 1`, the `1`-st root transform `rootTransformDisc 1 f` agrees with `f` on
`Metric.ball (0 : ℂ) 1`. -/
theorem rootTransformDisc_one_eqOn {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    Set.EqOn (rootTransformDisc 1 f) f (Metric.ball 0 1) := fun z hz ↦ by
  simpa using rootTransformDisc_pow_eq (le_refl 1) hf hne hz

/-- Concrete sanity check: for every `1 ≤ k`, `rootTransformDisc k id` agrees with `id` on
`Metric.ball (0 : ℂ) 1`. -/
theorem rootTransformDisc_id_eqOn {k : ℕ} (hk : 1 ≤ k) :
    Set.EqOn (rootTransformDisc k id) id (Metric.ball 0 1) := fun z hz ↦ by
  have hpow_one : ∀ w ∈ ball (0 : ℂ) 1, dslope (id : ℂ → ℂ) 0 w = 1 := fun w _ ↦ by
    by_cases hw : w = 0
    · subst hw; simp [dslope_same]
    · simp [dslope_of_ne _ hw, slope_def_field, div_self hw]
  obtain ⟨G, hG_diff, hG0, hFk_eq, hG_pow, _, _, _⟩ := rootTransformDisc_hasSum_and_factor hk
    isNormalizedAnalytic_id fun w hw ↦ (hpow_one w hw).symm ▸ one_ne_zero
  have hGk : ∀ w ∈ ball (0 : ℂ) 1, G w ^ k = 1 := fun w hw ↦ (hG_pow w hw).trans (hpow_one w hw)
  have hG_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv G w = 0 := fun w hw ↦ by
    have hGd := (hG_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hpd : HasDerivAt (fun u ↦ G u ^ k) ((k : ℂ) * G w ^ (k - 1) * deriv G w) w := by
      simpa [mul_assoc] using hGd.fun_pow k
    have hcd := (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hGk)
    have hGw_ne : G w ≠ 0 := fun h0 ↦ by
      have h1 := hGk w hw; rw [h0, zero_pow (by omega)] at h1; exact zero_ne_one h1
    exact (mul_eq_zero.mp (hpd.unique hcd)).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hGw_ne))
  have hG_one : G (z ^ k) = 1 :=
    (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hG_diff
      hG_deriv (mapsTo_pow_ball hk hz) (mem_ball_self one_pos)).trans hG0
  rw [hFk_eq z, hG_one, mul_one, id_eq]

/-- **Univalence of the $k$-th root transform.** For every `f ∈ Complex.IsSchlicht` and `1 ≤ k`,
`rootTransformDisc k f` belongs to `Complex.IsSchlicht`. -/
theorem IsSchlicht.isSchlicht_rootTransformDisc {f : ℂ → ℂ} (hf : IsSchlicht f) {k : ℕ}
    (hk : 1 ≤ k) : IsSchlicht (rootTransformDisc k f) := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hf.isNormalizedAnalytic.dslope_zero]; exact one_ne_zero
    · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]
      exact div_ne_zero
        (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))) hz0
  refine isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
    ⟨isNormalizedAnalytic_rootTransformDisc hk hf.isNormalizedAnalytic hne, ?_⟩
  obtain ⟨G, _, _, hFk_eq, hG_pow, _, _, _⟩ :=
    rootTransformDisc_hasSum_and_factor hk hf.isNormalizedAnalytic hne
  intro z₁ hz₁ z₂ hz₂ hEq
  have hpow_eq : f (z₁ ^ k) = f (z₂ ^ k) := by
    rw [← rootTransformDisc_pow_eq hk hf.isNormalizedAnalytic hne hz₁,
      ← rootTransformDisc_pow_eq hk hf.isNormalizedAnalytic hne hz₂, hEq]
  have hzk_eq : z₁ ^ k = z₂ ^ k :=
    hf.injOn (mapsTo_pow_ball hk hz₁) (mapsTo_pow_ball hk hz₂) hpow_eq
  have hG_ne : G (z₂ ^ k) ≠ 0 := fun h0 ↦ by
    have hp := hG_pow (z₂ ^ k) (mapsTo_pow_ball hk hz₂)
    rw [h0, zero_pow (by omega)] at hp; exact hne (z₂ ^ k) (mapsTo_pow_ball hk hz₂) hp.symm
  rw [hFk_eq z₁, hFk_eq z₂, hzk_eq] at hEq; exact mul_right_cancel₀ hG_ne hEq

/-- For `2 ≤ k` and `f ∈ Complex.IsNormalizedAnalytic` with `dslope f 0` nonvanishing on
`Metric.ball (0 : ℂ) 1`, the `m`-th Taylor coefficient of `rootTransformDisc k f` vanishes whenever
`m % k ≠ 1`. -/
theorem taylorCoeffZero_rootTransformDisc_eq_zero_of_mod_ne {k : ℕ} (hk : 2 ≤ k) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    {m : ℕ} (hm : m % k ≠ 1) : taylorCoeffZero (rootTransformDisc k f) m = 0 := by
  obtain ⟨G, _, _, _, _, _, _, hsum⟩ :=
    rootTransformDisc_hasSum_and_factor (by omega : 1 ≤ k) hf hne
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum m]
  refine ite_eq_right_iff.mpr fun ⟨_hm1, _hmod⟩ ↦ ?_
  exfalso; apply hm
  have hdiv := Nat.div_add_mod (m - 1) k
  rw [show m = 1 + k * ((m - 1) / k) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

/-- The `(k + 1)`-st Taylor coefficient of `rootTransformDisc k f` equals `(1 / k) * a₂`. -/
theorem taylorCoeffZero_rootTransformDisc_add_one {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    taylorCoeffZero (rootTransformDisc k f) (k + 1) = (1 / (k : ℂ)) * taylorCoeffZero f 2 := by
  obtain ⟨G, _, _, _, _, hG1, _, hsum⟩ := rootTransformDisc_hasSum_and_factor hk hf hne
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1),
    ite_eq_left ⟨by omega, by rw [Nat.add_sub_cancel, Nat.mod_self]⟩, Nat.add_sub_cancel,
    Nat.div_self (by omega), hG1]

/-- The `(2 * k + 1)`-st Taylor coefficient of `rootTransformDisc k f` equals
`(1 / k) * a₃ - (1 / 2) * ((k - 1) / k ^ 2) * a₂ ^ 2`. -/
theorem taylorCoeffZero_rootTransformDisc_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) =
      (1 / (k : ℂ)) * taylorCoeffZero f 3 -
        (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) ^ 2) * (taylorCoeffZero f 2) ^ 2 := by
  obtain ⟨G, _, _, _, _, _, hG2, hsum⟩ := rootTransformDisc_hasSum_and_factor hk hf hne
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum (2 * k + 1),
    ite_eq_left ⟨by omega, by rw [Nat.add_sub_cancel, Nat.mul_mod_left]⟩, Nat.add_sub_cancel,
    Nat.mul_div_left 2 (by omega), hG2]

end KthRootTransform

/-! ### Inverse Taylor coefficients up to order $4$ -/

section InverseCoefficients

/-- Second Taylor coefficient at `0` of any local holomorphic right inverse `g` of
`f ∈ Complex.IsNormalizedAnalytic`: `b₂ = -a₂`. -/
theorem IsNormalizedAnalytic.localInverse_taylorCoeffZero_two {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 2 = -taylorCoeffZero f 2 := by
  have h := hf.iteratedDeriv_two_localInv_zero_div_two hg
  rw [taylorCoeffZero_def, taylorCoeffZero_def]; norm_num [Nat.factorial] at h ⊢; exact h

/-- Third Taylor coefficient at `0` of any local holomorphic right inverse `g` of
`f ∈ Complex.IsNormalizedAnalytic`: `b₃ = 2 * a₂ ^ 2 - a₃`. -/
theorem IsNormalizedAnalytic.localInverse_taylorCoeffZero_three {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 := by
  have h := hf.iteratedDeriv_three_localInv_zero_div_six hg
  rw [taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def]
  norm_num [Nat.factorial] at h ⊢; exact h

private lemma analyticAt_of_isLocalInverseAtZero_aux {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) : AnalyticAt ℂ g 0 := by
  have han : AnalyticAt ℂ f 0 := analyticAt_zero_of_ball hf.differentiableOn
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  let g₀ := han.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd
  have hg₀_an : AnalyticAt ℂ g₀ 0 := by
    have := han.analyticAt_localInverse hd; rwa [hf.map_zero] at this
  have hequiv := han.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  have hg₀_inv : IsLocalInverseAtZero f g₀ := isLocalInverseAtZero_iff.mpr
    ⟨hg₀_an.differentiableAt,
      by simpa [g₀, HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image hequiv,
      by have := han.hasStrictDerivAt.eventually_right_inverse hd; rwa [hf.map_zero] at this⟩
  exact hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)

/-- Fourth Taylor coefficient at `0` of any local holomorphic right inverse `g` of
`f ∈ Complex.IsNormalizedAnalytic`: `b₄ = -(5 * a₂ ^ 3 - 5 * a₂ * a₃ + a₄)`. -/
theorem IsNormalizedAnalytic.localInverse_taylorCoeffZero_four {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 4 =
      -(5 * taylorCoeffZero f 2 ^ 3 -
        5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 + taylorCoeffZero f 4) := by
  obtain ⟨_, hg0, hfg_ev⟩ := isLocalInverseAtZero_iff.mp hg
  have hfan : AnalyticAt ℂ f 0 := analyticAt_zero_of_ball hf.differentiableOn
  have hgan : AnalyticAt ℂ g 0 := analyticAt_of_isLocalInverseAtZero_aux hf hg
  let q₁ : ℂ → ℂ := dslope f 0; let q₂ : ℂ → ℂ := dslope q₁ 0
  let q₃ : ℂ → ℂ := dslope q₂ 0; let q₄ : ℂ → ℂ := dslope q₃ 0; let q₅ : ℂ → ℂ := dslope q₄ 0
  have hq₁ := analyticAt_dslope_zero hfan; have hq₂ := analyticAt_dslope_zero hq₁
  have hq₃ := analyticAt_dslope_zero hq₂; have hq₄ := analyticAt_dslope_zero hq₃
  have hq₅ : AnalyticAt ℂ q₅ 0 := analyticAt_dslope_zero hq₄
  have hq₂0 : q₂ 0 = taylorCoeffZero f 2 := by
    rw [← taylorCoeffZero_zero q₂, taylorCoeffZero_dslope hq₁ 0, taylorCoeffZero_dslope hfan 1]
  have hq₃0 : q₃ 0 = taylorCoeffZero f 3 := by
    rw [← taylorCoeffZero_zero q₃, taylorCoeffZero_dslope hq₂ 0, taylorCoeffZero_dslope hq₁ 1,
      taylorCoeffZero_dslope hfan 2]
  have hq₄0 : q₄ 0 = taylorCoeffZero f 4 := by
    rw [← taylorCoeffZero_zero q₄, taylorCoeffZero_dslope hq₃ 0, taylorCoeffZero_dslope hq₂ 1,
      taylorCoeffZero_dslope hq₁ 2, taylorCoeffZero_dslope hfan 3]
  have hf_exp : ∀ u : ℂ, f u = u + taylorCoeffZero f 2 * u ^ 2 +
      taylorCoeffZero f 3 * u ^ 3 + taylorCoeffZero f 4 * u ^ 4 + u ^ 5 * q₅ u := fun u ↦ by
    have e₁ := eq_add_mul_dslope_zero f u; have e₂ := eq_add_mul_dslope_zero q₁ u
    have e₃ := eq_add_mul_dslope_zero q₂ u; have e₄ := eq_add_mul_dslope_zero q₃ u
    have e₅ := eq_add_mul_dslope_zero q₄ u
    rw [hf.map_zero] at e₁; rw [show q₁ 0 = 1 from hf.dslope_zero] at e₂; rw [hq₂0] at e₃
    rw [hq₃0] at e₄; rw [hq₄0] at e₅
    dsimp only [q₁, q₂, q₃, q₄, q₅] at e₁ e₂ e₃ e₄ e₅ ⊢; rw [e₁, e₂, e₃, e₄, e₅]; ring
  let h : ℂ → ℂ := dslope g 0
  have hhan : AnalyticAt ℂ h 0 := analyticAt_dslope_zero hgan
  have hg_eq : ∀ w : ℂ, g w = w * h w := fun w ↦ by
    have e := eq_add_mul_dslope_zero g w; rw [hg0, zero_add] at e; exact e
  have hh0 : h 0 = 1 := by simp [h, dslope_same, hf.deriv_localInv_zero hg]
  have hh1 : taylorCoeffZero h 1 = taylorCoeffZero g 2 := taylorCoeffZero_dslope hgan 1
  have hh2 : taylorCoeffZero h 2 = taylorCoeffZero g 3 := taylorCoeffZero_dslope hgan 2
  have hq₅_at : AnalyticAt ℂ q₅ (g 0) := by rwa [hg0]
  have hq₅_comp : AnalyticAt ℂ (fun w ↦ q₅ (g w)) 0 := hq₅_at.comp hgan
  let Φ : ℂ → ℂ := fun w ↦ h w ^ 5 * q₅ (g w)
  have hΦ_an : AnalyticAt ℂ Φ 0 := (hhan.fun_pow 5).fun_mul hq₅_comp
  have hrem_zero : taylorCoeffZero (fun w ↦ g w ^ 5 * q₅ (g w)) 4 = 0 := by
    have hfun : (fun w ↦ g w ^ 5 * q₅ (g w)) = fun w ↦ w * (w * (w * (w * (w * Φ w)))) := by
      ext w; dsimp only [Φ]; rw [hg_eq w]; ring
    have ha1 := analyticAt_fun_id.fun_mul hΦ_an; have ha2 := analyticAt_fun_id.fun_mul ha1
    have ha3 := analyticAt_fun_id.fun_mul ha2; have ha4 := analyticAt_fun_id.fun_mul ha3
    rw [hfun, taylorCoeffZero_mul_id ha4 3, taylorCoeffZero_mul_id ha3 2,
      taylorCoeffZero_mul_id ha2 1, taylorCoeffZero_mul_id ha1 0, taylorCoeffZero_zero, zero_mul]
  have hg2_4 : taylorCoeffZero (fun w ↦ g w ^ 2) 4 =
      2 * taylorCoeffZero g 3 + taylorCoeffZero g 2 ^ 2 := by
    have hfun : (fun w ↦ g w ^ 2) = fun w ↦ w * (w * (h w * h w)) := by
      ext w; rw [hg_eq w]; ring
    have hh_sq := hhan.fun_mul hhan
    rw [hfun, taylorCoeffZero_mul_id (analyticAt_fun_id.fun_mul hh_sq) 3,
      taylorCoeffZero_mul_id hh_sq 2, taylorCoeffZero_mul hhan hhan 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      taylorCoeffZero_zero, hh0, hh1, hh2]; ring
  have hg3_4 : taylorCoeffZero (fun w ↦ g w ^ 3) 4 = 3 * taylorCoeffZero g 2 := by
    have hfun : (fun w ↦ g w ^ 3) = fun w ↦ w * (w * (w * (h w * (h w * h w)))) := by
      ext w; rw [hg_eq w]; ring
    have hh_sq := hhan.fun_mul hhan; have hh_cu := hhan.fun_mul hh_sq
    have hc1 := analyticAt_fun_id.fun_mul hh_cu
    rw [hfun, taylorCoeffZero_mul_id (analyticAt_fun_id.fun_mul hc1) 3,
      taylorCoeffZero_mul_id hc1 2, taylorCoeffZero_mul_id hh_cu 1,
      taylorCoeffZero_mul hhan hh_sq 1, Finset.sum_range_succ, Finset.sum_range_one,
      taylorCoeffZero_mul hhan hhan 1, Finset.sum_range_succ, Finset.sum_range_one,
      taylorCoeffZero_zero, taylorCoeffZero_zero, hh0, hh1]; ring
  have hg4_4 : taylorCoeffZero (fun w ↦ g w ^ 4) 4 = 1 := by
    have hfun : (fun w ↦ g w ^ 4) = fun w ↦ w * (w * (w * (w * h w ^ 4))) := by
      ext w; rw [hg_eq w]; ring
    have hp4 := hhan.fun_pow 4; have hb1 := analyticAt_fun_id.fun_mul hp4
    have hb2 := analyticAt_fun_id.fun_mul hb1
    rw [hfun, taylorCoeffZero_mul_id (analyticAt_fun_id.fun_mul hb2) 3,
      taylorCoeffZero_mul_id hb2 2, taylorCoeffZero_mul_id hb1 1, taylorCoeffZero_mul_id hp4 0,
      taylorCoeffZero_zero, hh0, one_pow]
  have ht2 : AnalyticAt ℂ (fun w ↦ taylorCoeffZero f 2 * g w ^ 2) 0 :=
    analyticAt_const.fun_mul (hgan.fun_pow 2)
  have ht3 : AnalyticAt ℂ (fun w ↦ taylorCoeffZero f 3 * g w ^ 3) 0 :=
    analyticAt_const.fun_mul (hgan.fun_pow 3)
  have ht4 : AnalyticAt ℂ (fun w ↦ taylorCoeffZero f 4 * g w ^ 4) 0 :=
    analyticAt_const.fun_mul (hgan.fun_pow 4)
  let P : ℂ → ℂ := fun w ↦ g w + taylorCoeffZero f 2 * g w ^ 2 +
    taylorCoeffZero f 3 * g w ^ 3 + taylorCoeffZero f 4 * g w ^ 4
  have hP_an : AnalyticAt ℂ P 0 := ((hgan.fun_add ht2).fun_add ht3).fun_add ht4
  have hrem_an : AnalyticAt ℂ (fun w ↦ g w ^ 5 * q₅ (g w)) 0 :=
    (hgan.fun_pow 5).fun_mul hq₅_comp
  have hid4 : taylorCoeffZero (f ∘ g) 4 = 0 := by
    rw [taylorCoeffZero_congr_nhds hfg_ev 4]
    change taylorCoeffZero (fun z : ℂ ↦ z) 4 = 0; simpa using taylorCoeffZero_id 4
  rw [show f ∘ g = fun w ↦ P w + g w ^ 5 * q₅ (g w) from funext fun w ↦ hf_exp (g w),
    taylorCoeffZero_add hP_an hrem_an 4, hrem_zero, add_zero] at hid4
  dsimp only [P] at hid4
  rw [taylorCoeffZero_add ((hgan.fun_add ht2).fun_add ht3) ht4 4,
    taylorCoeffZero_add (hgan.fun_add ht2) ht3 4, taylorCoeffZero_add hgan ht2 4,
    taylorCoeffZero_const_mul, taylorCoeffZero_const_mul, taylorCoeffZero_const_mul,
    hg2_4, hg3_4, hg4_4,
    PaperLib.Complex.IsNormalizedAnalytic.localInverse_taylorCoeffZero_two hf hg,
    PaperLib.Complex.IsNormalizedAnalytic.localInverse_taylorCoeffZero_three hf hg] at hid4
  linear_combination hid4

end InverseCoefficients

/-! ### Symmetric Toeplitz determinants of Taylor coefficients -/

section SymmetricToeplitzDet

/-- The `q × q` symmetric Toeplitz determinant $T_q(n)(f) = \det T_q(n)(m \mapsto f^{(m)}(0) / m!)$
of the Taylor coefficients of `f : ℂ → ℂ` at the origin. -/
noncomputable def taylorSymmToeplitzDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  (PaperLib.Matrix.symmToeplitzSubmatrix (taylorCoeffZero f) q n).det

/-- Definitional formula for `PaperLib.Complex.taylorSymmToeplitzDet`. -/
theorem taylorSymmToeplitzDet_def (f : ℂ → ℂ) (q n : ℕ) :
    taylorSymmToeplitzDet f q n =
      (PaperLib.Matrix.symmToeplitzSubmatrix (taylorCoeffZero f) q n).det := by
  rw [taylorSymmToeplitzDet]

/-- The `1 × 1` symmetric Toeplitz determinant of `f` at index `n` equals `taylorCoeffZero f n`. -/
theorem taylorSymmToeplitzDet_one (f : ℂ → ℂ) (n : ℕ) :
    taylorSymmToeplitzDet f 1 n = taylorCoeffZero f n := by
  rw [taylorSymmToeplitzDet_def, PaperLib.Matrix.det_symmToeplitzSubmatrix_one]

/-- The `2 × 2` symmetric Toeplitz determinant of `f` at index `n`:
`T_2(n)(f) = a_n ^ 2 - a_{n + 1} ^ 2`. -/
theorem taylorSymmToeplitzDet_two (f : ℂ → ℂ) (n : ℕ) :
    taylorSymmToeplitzDet f 2 n = taylorCoeffZero f n ^ 2 - taylorCoeffZero f (n + 1) ^ 2 := by
  rw [taylorSymmToeplitzDet_def, PaperLib.Matrix.det_symmToeplitzSubmatrix_two]

/-- The `3 × 3` symmetric Toeplitz determinant of `f` at index `n`:
`T_3(n)(f) = (a_n - a_{n + 2}) * (a_n ^ 2 - 2 * a_{n + 1} ^ 2 + a_n * a_{n + 2})`. -/
theorem taylorSymmToeplitzDet_three (f : ℂ → ℂ) (n : ℕ) :
    taylorSymmToeplitzDet f 3 n =
      (taylorCoeffZero f n - taylorCoeffZero f (n + 2)) *
        (taylorCoeffZero f n ^ 2 - 2 * taylorCoeffZero f (n + 1) ^ 2 +
          taylorCoeffZero f n * taylorCoeffZero f (n + 2)) := by
  rw [taylorSymmToeplitzDet_def, PaperLib.Matrix.det_symmToeplitzSubmatrix_three]

/-- Expanded formula for the `3 × 3` symmetric Toeplitz determinant `T_3(1)(f)` of a function
`f ∈ Complex.IsNormalizedAnalytic`:
`T_3(1)(f) = 1 - 2 * a₂ ^ 2 + 2 * a₃ * a₂ ^ 2 - a₃ ^ 2`. -/
theorem IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    taylorSymmToeplitzDet f 3 1 =
      1 - 2 * taylorCoeffZero f 2 ^ 2 +
        2 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 := by
  rw [taylorSymmToeplitzDet_three, taylorCoeffZero_one, hf.deriv_zero]; ring
end SymmetricToeplitzDet

end PaperLib.Complex
