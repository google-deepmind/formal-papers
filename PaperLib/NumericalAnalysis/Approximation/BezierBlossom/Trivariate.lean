module

public import PaperLib.NumericalAnalysis.Approximation.BezierBlossom.Univariate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trivariate Tensor-Product Bézier Functions, Polar Forms, and Subdivision

Develops trivariate tensor-product Bézier scalar functions, nested polar forms (blossoms),
affine subdivision reproduction over boxes `[a, b] × [c, d] × [e, f]`, continuity, and uniqueness
of trivariate Bernstein–Bézier coefficients on `(0, 1)^3`.

## Main declarations

- `Bezier.evalVol`, `Bezier.evalVol_def`, `Bezier.evalVol_eq_evalCurve`,
  `Bezier.evalVol_at_zero`, `Bezier.evalVol_nonneg_of_forall_nonneg`,
  `Bezier.evalVol_pos_of_forall_pos`, `Bezier.continuous_evalVol`,
  `Bezier.eq_zero_of_evalVol_eq_zero_on_Ioo`, `Bezier.eq_of_evalVol_eq_on_Ioo`
- `Bezier.blossomVol`, `Bezier.blossomVol_def`, `Bezier.blossomVol_eq_sum_finset`,
  `Bezier.blossomVol_const_eq_evalVol`
- `Bezier.subdivideVolControl`, `Bezier.subdivideVolControl_def`,
  `Bezier.evalVol_subdivideVolControl`

## References

* Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li, Ye Ji, et al., *Regularity analysis and
  verification of Coons volume mappings*, arXiv:2512.21656 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Bezier

section Trivariate

/-- Evaluate a trivariate tensor-product Bézier scalar function of degrees `(d₁, d₂, d₃)` with
control net `P` at `(u, v, w) : ℝ³`. -/
noncomputable def evalVol (d₁ d₂ d₃ : ℕ) (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (u v w : ℝ) : ℝ :=
  ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), ∑ k : Fin (d₃ + 1),
    P i j k * bernsteinEval d₁ i u * bernsteinEval d₂ j v * bernsteinEval d₃ k w

/-- Definitional formula for `Bezier.evalVol`. -/
theorem evalVol_def (d₁ d₂ d₃ : ℕ) (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (u v w : ℝ) :
    evalVol d₁ d₂ d₃ P u v w =
      ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), ∑ k : Fin (d₃ + 1),
        P i j k * bernsteinEval d₁ i u * bernsteinEval d₂ j v * bernsteinEval d₃ k w := by rfl

/-- Nested univariate-curve representation of `Bezier.evalVol`. -/
theorem evalVol_eq_evalCurve (d₁ d₂ d₃ : ℕ) (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (u v w : ℝ) :
    evalVol d₁ d₂ d₃ P u v w =
      evalCurve d₁ (fun i ↦ evalCurve d₂ (fun j ↦ evalCurve d₃ (fun k ↦ P i j k) w) v) u := by
  simp only [evalVol_def, evalCurve_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

@[simp, grind =]
theorem evalVol_at_zero (d₁ d₂ d₃ : ℕ) (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ) :
    evalVol d₁ d₂ d₃ P 0 0 0 = P 0 0 0 := by
  rw [evalVol_eq_evalCurve]; simp

/-- Nonnegativity of `evalVol` on `[0, 1]^3` when all control net values are `≥ 0`. -/
theorem evalVol_nonneg_of_forall_nonneg {d₁ d₂ d₃ : ℕ}
    {P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ}
    (hP : ∀ i j k, 0 ≤ P i j k) {u v w : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    0 ≤ evalVol d₁ d₂ d₃ P u v w := by
  rw [evalVol_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  have h1 := hP i j k
  have hbu := bernsteinEval_nonneg d₁ i hu.1 hu.2
  have hbv := bernsteinEval_nonneg d₂ j hv.1 hv.2
  have hbw := bernsteinEval_nonneg d₃ k hw.1 hw.2
  positivity

/-- Strict positivity of `evalVol` on `[0, 1]^3` when all control net values are `> 0`. -/
theorem evalVol_pos_of_forall_pos {d₁ d₂ d₃ : ℕ}
    {P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ}
    (hP : ∀ i j k, 0 < P i j k) {u v w : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    0 < evalVol d₁ d₂ d₃ P u v w := by
  have hsumu : ∑ i : Fin (d₁ + 1), bernsteinEval d₁ i u ≠ 0 := by
    rw [sum_bernsteinEval]; exact one_ne_zero
  have hsumv : ∑ j : Fin (d₂ + 1), bernsteinEval d₂ j v ≠ 0 := by
    rw [sum_bernsteinEval]; exact one_ne_zero
  have hsumw : ∑ k : Fin (d₃ + 1), bernsteinEval d₃ k w ≠ 0 := by
    rw [sum_bernsteinEval]; exact one_ne_zero
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumu
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumv
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsumw
  have hbu₀ : 0 < bernsteinEval d₁ i₀ u :=
    lt_of_le_of_ne (bernsteinEval_nonneg d₁ i₀ hu.1 hu.2) hi₀.symm
  have hbv₀ : 0 < bernsteinEval d₂ j₀ v :=
    lt_of_le_of_ne (bernsteinEval_nonneg d₂ j₀ hv.1 hv.2) hj₀.symm
  have hbw₀ : 0 < bernsteinEval d₃ k₀ w :=
    lt_of_le_of_ne (bernsteinEval_nonneg d₃ k₀ hw.1 hw.2) hk₀.symm
  rw [evalVol_def]
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
      ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun k _ ↦ ?_)
        ⟨k₀, Finset.mem_univ k₀, by have := hP i₀ j₀ k₀; positivity⟩⟩⟩
  · have := hP i j k; have := bernsteinEval_nonneg d₁ i hu.1 hu.2
    have := bernsteinEval_nonneg d₂ j hv.1 hv.2; have := bernsteinEval_nonneg d₃ k hw.1 hw.2
    positivity
  · have := hP i₀ j k; have := bernsteinEval_nonneg d₁ i₀ hu.1 hu.2
    have := bernsteinEval_nonneg d₂ j hv.1 hv.2; have := bernsteinEval_nonneg d₃ k hw.1 hw.2
    positivity
  · have := hP i₀ j₀ k; have := bernsteinEval_nonneg d₁ i₀ hu.1 hu.2
    have := bernsteinEval_nonneg d₂ j₀ hv.1 hv.2; have := bernsteinEval_nonneg d₃ k hw.1 hw.2
    positivity

/-- Trivariate polar form (blossom) of a scalar Bézier volume obtained by nested univariate
blossoms along each coordinate. -/
def blossomVol (d₁ d₂ d₃ : ℕ) (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) (w : Fin d₃ → ℝ) : ℝ :=
  blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ blossom d₃ (fun k ↦ P i j k) w) v) u

/-- Definitional formula for `Bezier.blossomVol`. -/
theorem blossomVol_def (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) (w : Fin d₃ → ℝ) :
    blossomVol d₁ d₂ d₃ P u v w =
      blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ blossom d₃ (fun k ↦ P i j k) w) v) u := by rfl

/-- Explicit multiset-sum expansion of `blossomVol`. -/
theorem blossomVol_eq_sum_finset (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) (w : Fin d₃ → ℝ) :
    blossomVol d₁ d₂ d₃ P u v w =
      ∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
        ((∏ r ∈ S₁, u r) * (∏ r ∈ Finset.univ \ S₁, (1 - u r))) *
        ((∏ r ∈ S₂, v r) * (∏ r ∈ Finset.univ \ S₂, (1 - v r))) *
        ((∏ r ∈ S₃, w r) * (∏ r ∈ Finset.univ \ S₃, (1 - w r))) *
          P ⟨S₁.card, finset_card_lt_succ S₁⟩
            ⟨S₂.card, finset_card_lt_succ S₂⟩
            ⟨S₃.card, finset_card_lt_succ S₃⟩ := by
  simp only [blossomVol_def, blossom_eq_sum_finset, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦
    Finset.sum_congr rfl fun S₃ _ ↦ by ring

/-- Diagonal property for `Bezier.blossomVol`. -/
@[simp]
theorem blossomVol_const_eq_evalVol (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ) (u v w : ℝ) :
    blossomVol d₁ d₂ d₃ P (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ w) = evalVol d₁ d₂ d₃ P u v w := by
  simp only [blossomVol_def, blossom_const_eq_evalCurve, evalVol_eq_evalCurve]

/-- Subdivided trivariate control net over a box `[a, b] × [c, d] × [e, f]`. -/
def subdivideVolControl (d₁ d₂ d₃ : ℕ) (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (a b c d e f : ℝ) (p : Fin (d₁ + 1)) (q : Fin (d₂ + 1)) (r : Fin (d₃ + 1)) : ℝ :=
  blossomVol d₁ d₂ d₃ P
    (fun s ↦ if (s : ℕ) < d₁ - (p : ℕ) then a else b)
    (fun s ↦ if (s : ℕ) < d₂ - (q : ℕ) then c else d)
    (fun s ↦ if (s : ℕ) < d₃ - (r : ℕ) then e else f)

/-- Definitional formula for `Bezier.subdivideVolControl`. -/
theorem subdivideVolControl_def (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (a b c d e f : ℝ) (p : Fin (d₁ + 1)) (q : Fin (d₂ + 1)) (r : Fin (d₃ + 1)) :
    subdivideVolControl d₁ d₂ d₃ P a b c d e f p q r =
      blossomVol d₁ d₂ d₃ P
        (fun s ↦ if (s : ℕ) < d₁ - (p : ℕ) then a else b)
        (fun s ↦ if (s : ℕ) < d₂ - (q : ℕ) then c else d)
        (fun s ↦ if (s : ℕ) < d₃ - (r : ℕ) then e else f) := by rfl

private lemma blossom_evalCurve_comm (d₁ d₂ : ℕ) (Q : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ)
    (u : Fin d₁ → ℝ) (t : ℝ) :
    blossom d₁ (fun i ↦ evalCurve d₂ (fun j ↦ Q i j) t) u =
      evalCurve d₂ (fun j ↦ blossom d₁ (fun i ↦ Q i j) u) t := by
  simp only [blossom_eq_sum_finset, evalCurve_def, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring

private lemma blossom_blossom_comm (d₁ d₂ : ℕ) (Q : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ)
    (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) :
    blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ Q i j) v) u =
      blossom d₂ (fun j ↦ blossom d₁ (fun i ↦ Q i j) u) v := by
  simp only [blossom_eq_sum_finset, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S₂ _ ↦ Finset.sum_congr rfl fun S₁ _ ↦ by ring

/-- Trivariate subdivision reproduction identity: evaluating the subdivided control net at
`(s₁, s₂, s₃)` recovers the original volume at
`((1 - s₁) * a + s₁ * b, (1 - s₂) * c + s₂ * d, (1 - s₃) * e + s₃ * f)`. -/
@[simp, grind =]
theorem evalVol_subdivideVolControl (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (a b c d e f s₁ s₂ s₃ : ℝ) :
    evalVol d₁ d₂ d₃ (subdivideVolControl d₁ d₂ d₃ P a b c d e f) s₁ s₂ s₃ =
      evalVol d₁ d₂ d₃ P
        ((1 - s₁) * a + s₁ * b) ((1 - s₂) * c + s₂ * d) ((1 - s₃) * e + s₃ * f) := by
  let u₁ : Fin (d₁ + 1) → Fin d₁ → ℝ := fun p s ↦ if (s : ℕ) < d₁ - (p : ℕ) then a else b
  let u₂ : Fin (d₂ + 1) → Fin d₂ → ℝ := fun q s ↦ if (s : ℕ) < d₂ - (q : ℕ) then c else d
  let u₃ : Fin (d₃ + 1) → Fin d₃ → ℝ := fun r s ↦ if (s : ℕ) < d₃ - (r : ℕ) then e else f
  rw [evalVol_eq_evalCurve, evalVol_eq_evalCurve]
  have hstep3 : ∀ (p : Fin (d₁ + 1)) (q : Fin (d₂ + 1)),
      evalCurve d₃ (fun r ↦ subdivideVolControl d₁ d₂ d₃ P a b c d e f p q r) s₃ =
        blossom d₁ (fun i ↦ blossom d₂
          (fun j ↦ evalCurve d₃ (fun k ↦ P i j k) ((1 - s₃) * e + s₃ * f)) (u₂ q)) (u₁ p) := by
    intro p q
    have hcomm : ∀ r : Fin (d₃ + 1),
        subdivideVolControl d₁ d₂ d₃ P a b c d e f p q r =
          blossom d₃ (fun k ↦ blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ P i j k) (u₂ q)) (u₁ p))
            (u₃ r) := by
      intro r
      rw [subdivideVolControl_def, blossomVol_def]
      have hbody :
          (fun i ↦ blossom d₂ (fun j ↦ blossom d₃ (fun k ↦ P i j k)
            (fun s ↦ if (s : ℕ) < d₃ - (r : ℕ) then e else f)) (u₂ q)) =
          fun i ↦ blossom d₃ (fun k ↦ blossom d₂ (fun j ↦ P i j k) (u₂ q)) (u₃ r) :=
        funext fun i ↦ blossom_blossom_comm d₂ d₃ (fun j k ↦ P i j k) (u₂ q) (u₃ r)
      change blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ blossom d₃ (fun k ↦ P i j k)
          (fun s ↦ if (s : ℕ) < d₃ - (r : ℕ) then e else f)) (u₂ q)) (u₁ p) = _
      rw [hbody]
      exact blossom_blossom_comm d₁ d₃ (fun i k ↦ blossom d₂ (fun j ↦ P i j k) (u₂ q)) (u₁ p) (u₃ r)
    simp_rw [hcomm]
    have hsub := evalCurve_subdivideControl d₃
      (fun k ↦ blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ P i j k) (u₂ q)) (u₁ p)) e f s₃
    have hfun : (fun r : Fin (d₃ + 1) ↦
        blossom d₃ (fun k ↦ blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ P i j k) (u₂ q)) (u₁ p))
          (u₃ r)) =
        subdivideControl d₃
          (fun k ↦ blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ P i j k) (u₂ q)) (u₁ p)) e f := by
      ext r; simp only [subdivideControl_def, u₃]
    rw [hfun, hsub, ← blossom_evalCurve_comm]
    congr 1; ext i
    exact (blossom_evalCurve_comm d₂ d₃ (fun j k ↦ P i j k) (u₂ q) _).symm
  simp_rw [hstep3]
  let Q : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ :=
    fun i j ↦ evalCurve d₃ (fun k ↦ P i j k) ((1 - s₃) * e + s₃ * f)
  have hstep2 : ∀ p : Fin (d₁ + 1),
      evalCurve d₂ (fun q ↦ blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ Q i j) (u₂ q)) (u₁ p)) s₂ =
        blossom d₁ (fun i ↦ evalCurve d₂ (fun j ↦ Q i j) ((1 - s₂) * c + s₂ * d)) (u₁ p) := by
    intro p
    have hcomm : ∀ q : Fin (d₂ + 1),
        blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ Q i j) (u₂ q)) (u₁ p) =
          blossom d₂ (fun j ↦ blossom d₁ (fun i ↦ Q i j) (u₁ p)) (u₂ q) := fun q ↦
      blossom_blossom_comm d₁ d₂ Q (u₁ p) (u₂ q)
    simp_rw [hcomm]
    have hsub := evalCurve_subdivideControl d₂ (fun j ↦ blossom d₁ (fun i ↦ Q i j) (u₁ p)) c d s₂
    have hfun : (fun q : Fin (d₂ + 1) ↦
        blossom d₂ (fun j ↦ blossom d₁ (fun i ↦ Q i j) (u₁ p)) (u₂ q)) =
        subdivideControl d₂ (fun j ↦ blossom d₁ (fun i ↦ Q i j) (u₁ p)) c d := by
      ext q; simp only [subdivideControl_def, u₂]
    rw [hfun, hsub]
    exact (blossom_evalCurve_comm d₁ d₂ Q (u₁ p) _).symm
  have houter :
      (fun p : Fin (d₁ + 1) ↦ evalCurve d₂
        (fun q ↦ blossom d₁ (fun i ↦ blossom d₂ (fun j ↦ Q i j) (u₂ q)) (u₁ p)) s₂) =
      subdivideControl d₁
        (fun i ↦ evalCurve d₂ (fun j ↦ Q i j) ((1 - s₂) * c + s₂ * d)) a b := by
    ext p
    rw [hstep2 p, subdivideControl_def]
  rw [houter]
  exact evalCurve_subdivideControl d₁
    (fun i ↦ evalCurve d₂ (fun j ↦ Q i j) ((1 - s₂) * c + s₂ * d)) a b s₁

/-- Continuity of `evalVol d₁ d₂ d₃ P` on `ℝ × ℝ × ℝ`. -/
theorem continuous_evalVol (d₁ d₂ d₃ : ℕ)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ) :
    Continuous (fun x : ℝ × ℝ × ℝ ↦ evalVol d₁ d₂ d₃ P x.1 x.2.1 x.2.2) := by
  have hbern : ∀ (d i : ℕ) (f : ℝ × ℝ × ℝ → ℝ), Continuous f →
      Continuous (fun x : ℝ × ℝ × ℝ ↦ bernsteinEval d i (f x)) := fun d i f hf ↦ by
    simp only [bernsteinEval_def]
    exact ((continuous_const.mul (hf.pow i)).mul ((continuous_const.sub hf).pow (d - i)))
  simp only [evalVol_def]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun k _ ↦ ?_
  exact (((continuous_const.mul (hbern d₁ i (fun x ↦ x.1) continuous_fst)).mul
    (hbern d₂ j (fun x ↦ x.2.1) (continuous_fst.comp continuous_snd))).mul
    (hbern d₃ k (fun x ↦ x.2.2) (continuous_snd.comp continuous_snd)))

/-- Uniqueness of trivariate Bernstein–Bézier coefficients on `(0, 1)^3`: if `evalVol` vanishes
identically on `(0, 1)^3`, every control value `P i j k` vanishes. -/
theorem eq_zero_of_evalVol_eq_zero_on_Ioo {d₁ d₂ d₃ : ℕ}
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (h : ∀ u v w : ℝ, 0 < u → u < 1 → 0 < v → v < 1 → 0 < w → w < 1 →
      evalVol d₁ d₂ d₃ P u v w = 0) :
    ∀ i j k, P i j k = 0 := by
  have h1 : ∀ (v w : ℝ), 0 < v → v < 1 → 0 < w → w < 1 →
      ∀ i : Fin (d₁ + 1), evalCurve d₂ (fun j ↦ evalCurve d₃ (fun k ↦ P i j k) w) v = 0 := by
    intro v w hv0 hv1 hw0 hw1
    refine eq_zero_of_sum_bernsteinEval_eq_zero_on_Ioo _ fun u hu0 hu1 ↦ ?_
    have heq := h u v w hu0 hu1 hv0 hv1 hw0 hw1
    rw [evalVol_eq_evalCurve, evalCurve_def] at heq
    simpa only [smul_eq_mul, mul_comm] using heq
  have h2 : ∀ (w : ℝ), 0 < w → w < 1 →
      ∀ (i : Fin (d₁ + 1)) (j : Fin (d₂ + 1)), evalCurve d₃ (fun k ↦ P i j k) w = 0 := by
    intro w hw0 hw1 i
    refine eq_zero_of_sum_bernsteinEval_eq_zero_on_Ioo _ fun v hv0 hv1 ↦ ?_
    have heq := h1 v w hv0 hv1 hw0 hw1 i
    rw [evalCurve_def] at heq
    simpa only [smul_eq_mul, mul_comm] using heq
  intro i j
  refine eq_zero_of_sum_bernsteinEval_eq_zero_on_Ioo _ fun w hw0 hw1 ↦ ?_
  have heq := h2 w hw0 hw1 i j
  rw [evalCurve_def] at heq
  simpa only [smul_eq_mul, mul_comm] using heq

/-- Two trivariate Bernstein–Bézier control nets of the same degrees that agree everywhere on
`(0, 1)^3` have identical coefficients. -/
theorem eq_of_evalVol_eq_on_Ioo {d₁ d₂ d₃ : ℕ}
    (P Q : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (h : ∀ u v w : ℝ, 0 < u → u < 1 → 0 < v → v < 1 → 0 < w → w < 1 →
      evalVol d₁ d₂ d₃ P u v w = evalVol d₁ d₂ d₃ Q u v w) :
    ∀ i j k, P i j k = Q i j k := by
  have hdiff : ∀ u v w : ℝ, 0 < u → u < 1 → 0 < v → v < 1 → 0 < w → w < 1 →
      evalVol d₁ d₂ d₃ (fun i j k ↦ P i j k - Q i j k) u v w = 0 := by
    intro u v w hu0 hu1 hv0 hv1 hw0 hw1
    have hsub : evalVol d₁ d₂ d₃ (fun i j k ↦ P i j k - Q i j k) u v w =
        evalVol d₁ d₂ d₃ P u v w - evalVol d₁ d₂ d₃ Q u v w := by
      simp only [evalVol_def, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, h u v w hu0 hu1 hv0 hv1 hw0 hw1, sub_self]
  intro i j k
  exact sub_eq_zero.mp (eq_zero_of_evalVol_eq_zero_on_Ioo _ hdiff i j k)

end Trivariate

end Bezier
