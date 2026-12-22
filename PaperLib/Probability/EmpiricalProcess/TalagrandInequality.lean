module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import PaperLib.Probability.LogSobolev.Entropy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Talagrand's Empirical Process Concentration Inequalities and Variance Comparison

For mutually independent measurable random variables `X : Fin n → Ω → S` on a probability space
`(Ω, μ)` and a countable nonempty class `f : ι → S → ℝ` of bounded measurable functions, we prove:

1. **Ledoux–Talagrand weak-versus-strong variance comparison** (Lemma 6.6): for `0 ≤ a`,
   `|f j x| ≤ a`, and `∫ ω, f j (X i ω) ∂μ = 0`, `σ² ≤ V ≤ σ² + 8 * a * E[Z_abs]` (hence `16 * a`).
2. **Finite-class product-space Talagrand Bennett and Bernstein inequalities** (without centering):
   for `0 < a`, `|f j x| ≤ a`, `Z x = s.sup' hs (fun j ↦ ∑ i, f j (x i))`, and
   `V = ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P`, two-sided Bennett and
   lower-tail Bernstein bounds via entropy tensorization, self-bounding MGFs, Herbst, and
   level-dependent truncation. Countable-class extensions and `[Nontrivial]` witnesses live in
   `PaperLib.Probability.EmpiricalProcess.TalagrandCountable`.

## Main declarations

* `ProbabilityTheory.iSup_sum_integral_sq_le_integral_iSup_sum_sq`: lower comparison `σ² ≤ V`.
* `ProbabilityTheory.integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_eight_mul`,
  `ProbabilityTheory.integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_sixteen_mul`:
  Ledoux–Talagrand Lemma 6.6.
* `ProbabilityTheory.talagrand_upper_bennett_finset_pi`,
  `ProbabilityTheory.talagrand_lower_bernstein_finset_pi`,
  `ProbabilityTheory.talagrand_lower_bennett_finset_pi`: finite-class product-space Talagrand
  Bennett and Bernstein tail bounds.
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Elementary Analytic Inequalities -/

section AnalyticHelpers
private noncomputable def phiNeg (u : ℝ) : ℝ := exp (-u) + u - 1

private lemma phiNeg_nonneg (u : ℝ) : 0 ≤ phiNeg u := by
  dsimp [phiNeg]; linarith [add_one_le_exp (-u)]

private lemma phiNeg_pos {u : ℝ} (hu : 0 < u) : 0 < phiNeg u := by
  dsimp [phiNeg]; linarith [add_one_lt_exp (show -u ≠ 0 by linarith)]

private lemma phiNeg_le_self {u : ℝ} (hu : 0 ≤ u) : phiNeg u ≤ u := by
  dsimp [phiNeg]; linarith [exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]

private lemma measurable_phiNeg : Measurable phiNeg :=
  (measurable_id.neg.exp.add measurable_id).sub measurable_const

private lemma sq_le_sq_of_abs_le {x a : ℝ} (h : |x| ≤ a) : x ^ 2 ≤ a ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma units_abs_one (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma nonneg_of_deriv_nonneg_Ici {g g' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (h0 : 0 ≤ g 0)
    (hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (g' x) x) (hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g' x) :
    0 ≤ g u := h0.trans <| monotoneOn_of_deriv_nonneg (convex_Ici 0)
  (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
  (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x hx.out.le).deriv]; exact hnn x hx)
  (le_refl 0) hu hu

private lemma hasDerivAt_phiNeg (u : ℝ) : HasDerivAt phiNeg (1 - exp (-u)) u :=
  (((by simpa using (hasDerivAt_neg u).exp : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-u)) u).add
    (hasDerivAt_id u)).sub_const 1).congr_deriv (by ring)

private lemma phiNeg_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : phiNeg u ≤ phiNeg v :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_phiNeg x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_phiNeg x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hasDerivAt_phiNeg x).deriv]; linarith
      [exp_le_one_iff.mpr (show -x ≤ 0 by linarith [hx.out])]) hu (hu.trans huv) huv

private lemma phiNeg_le_half_sq {u : ℝ} (hu : 0 ≤ u) : phiNeg u ≤ u ^ 2 / 2 := by
  linarith [nonneg_of_deriv_nonneg_Ici (g := fun x ↦ x ^ 2 / 2 - phiNeg x) (g' := phiNeg) hu
    (by simp [phiNeg]) (fun x _ ↦ (((hasDerivAt_pow 2 x).div_const 2).sub
      (hasDerivAt_phiNeg x)).congr_deriv (by dsimp [phiNeg]; ring)) (fun x _ ↦ phiNeg_nonneg x)]

private lemma convexOn_phiNeg : ConvexOn ℝ Set.univ phiNeg := ⟨convex_univ, fun x _ y _ a b ha hb
    hab ↦ by
  have hexp := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [phiNeg, smul_eq_mul] at hexp ⊢
  rw [show -(a * x + b * y) = a * (-x) + b * (-y) by ring]
  linarith [show a * x + b * y - 1 = a * (x - 1) + b * (y - 1) by nlinarith]⟩

private lemma phiNeg_le_div_mul {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R) :
    phiNeg r ≤ (phiNeg R / R) * r := by
  have hc := convexOn_phiNeg.2 (mem_univ 0) (mem_univ R)
    (sub_nonneg.mpr ((div_le_one hR).mpr hrR)) (div_nonneg hr hR.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ r hR.ne',
    show phiNeg 0 = 0 by simp [phiNeg]] at hc
  linarith [show r / R * phiNeg R = (phiNeg R / R) * r by ring]

private lemma mul_one_sub_exp_neg_le_two_phiNeg {u : ℝ} (hu : 0 ≤ u) :
    u * (1 - exp (-u)) ≤ 2 * phiNeg u := by
  linarith [nonneg_of_deriv_nonneg_Ici (g := fun x ↦ 2 * phiNeg x - x * (1 - exp (-x)))
    (g' := fun x ↦ 1 - (x + 1) * exp (-x)) hu (by simp [phiNeg])
    (fun x _ ↦ (((hasDerivAt_phiNeg x).const_mul 2).sub ((hasDerivAt_id x).mul
      ((hasDerivAt_const x (1 : ℝ)).sub (by simpa using (hasDerivAt_neg x).exp)))).congr_deriv
      (by simp only [id_eq, Pi.sub_apply]; ring)) (fun x _ ↦ by
      have h1 := (mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le).trans_eq
        (by rw [← exp_add, add_neg_cancel, exp_zero])
      linarith)]

private lemma mul_exp_sub_one_le_bennettPhi_two {u : ℝ} (hu : 0 ≤ u) :
    u * (exp u - 1) ≤ bennettPhi (2 * u) := by
  have h := nonneg_of_deriv_nonneg_Ici (g := fun x ↦ (exp (2 * x) - 1 - 2 * x) - x * (exp x - 1))
    (g' := fun x ↦ 2 * exp (2 * x) - (x + 1) * exp x - 1) hu (by simp)
    (fun x _ ↦ ((((by simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp :
      HasDerivAt (fun t : ℝ ↦ exp (2 * t)) (exp (2 * x) * 2) x).sub_const 1).sub
      ((hasDerivAt_id x).const_mul 2)).sub
      ((hasDerivAt_id x).mul ((hasDerivAt_exp x).sub_const 1))).congr_deriv
      (by simp only [id_eq]; ring)) (fun x hx ↦ by
      have h1 := (mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos x).le).trans_eq
        (by rw [← exp_add, ← two_mul])
      linarith [one_le_exp (show 0 ≤ 2 * x by linarith [hx.out])])
  rw [bennettPhi_def]; linarith

private lemma half_mul_log_one_add_le_bennettRate {u : ℝ} (hu : 0 ≤ u) :
    u * log (1 + u) / 2 ≤ bennettRate u := by
  have h := nonneg_of_deriv_nonneg_Ici (g := fun x ↦ (1 + x / 2) * log (1 + x) - x)
    (g' := fun x ↦ log (1 + x) / 2 - x / (2 * (1 + x))) hu (by simp) (fun x hx ↦ by
      have hx1 : (0 : ℝ) < 1 + x := by linarith [hx.out]
      exact ((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).div_const 2)).mul
        (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hx1.ne')).sub
        (hasDerivAt_id x)).congr_deriv (by simp only [Pi.add_apply, id_eq]; field_simp; ring))
    (fun x hx ↦ by
      have hx1 : (0 : ℝ) < 1 + x := by linarith [hx.out]
      linarith [one_sub_inv_le_log_of_pos hx1,
        show x / (2 * (1 + x)) = (1 - (1 + x)⁻¹) / 2 by field_simp; ring])
  rw [bennettRate_def]; linarith

private lemma exp_sub_one_div_le_exp {r : ℝ} (hr : 0 < r) : (exp r - 1) / r ≤ exp r := by
  rw [div_le_iff₀ hr]
  have hm := (mul_le_mul_of_nonneg_left (show 1 - r ≤ exp (-r) by linarith [add_one_le_exp (-r)])
    (exp_pos r).le).trans_eq (by rw [← exp_add, add_neg_cancel, exp_zero])
  linarith

private lemma log_one_add_div_four_ge {u : ℝ} (hu : 0 ≤ u) : log (1 + u) / 4 ≤ log (1 + u / 4) := by
  have hlog := log_le_log (by linarith) (show 1 + u ≤ (1 + u / 4) ^ 4 by
    linarith [show (1 + u / 4) ^ 4 - (1 + u) = u ^ 2 * (3 / 8 + u / 16 + u ^ 2 / 256) by ring,
      show (0 : ℝ) ≤ u ^ 2 * (3 / 8 + u / 16 + u ^ 2 / 256) by positivity])
  rw [log_pow] at hlog; push_cast at hlog; linarith

private lemma four_mul_log_and_quarter_log_of_gt {u : ℝ} (hu : 80 < u) :
    4 * log (1 + u) ≤ u ∧ log (1 + u) / 4 ≤ log (1 + u / (4 * log (1 + u))) := by
  have hu1 : (0 : ℝ) < 1 + u := by linarith
  set w : ℝ := (1 + u) ^ (1 / 4 : ℝ)
  have hw4 : w ^ 4 = 1 + u := by rw [← rpow_natCast _ 4, ← rpow_mul hu1.le]; norm_num
  have hw3 : 3 ≤ w := by
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (rpow_nonneg hu1.le _) (by norm_num : 4 ≠ 0)]
  have hlog : log (1 + u) = 4 * log w := by rw [← hw4, log_pow]; push_cast; rfl
  have hlw := log_le_sub_one_of_pos (show 0 < w by linarith)
  have hlog_pos : 0 < log (1 + u) := log_pos (by linarith)
  refine ⟨by nlinarith [sq_nonneg (w - 3), sq_nonneg w], ?_⟩
  linarith [log_le_log (by linarith) (show w ≤ 1 + u / (4 * log (1 + u)) by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (w - 3), sq_nonneg w])]

private lemma sq_div_add_le_div_mul_log {V a t : ℝ} (hV : 0 < V) (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ 2 / (V + a * t) ≤ (t / a) * log (1 + t * a / V) := by
  set x : ℝ := t * a / V; have h1x : 0 < 1 + x := by positivity
  have hm := mul_le_mul_of_nonneg_left (show x / (1 + x) ≤ log (1 + x) by
    linarith [one_sub_inv_le_log_of_pos h1x, show x / (1 + x) = 1 - (1 + x)⁻¹ by field_simp; ring])
    (div_nonneg ht ha.le)
  rwa [show (t / a) * (x / (1 + x)) = t ^ 2 / (V + a * t) by
    dsimp only [x]; have : V + a * t ≠ 0 := by positivity
    field_simp [hV.ne', ha.ne']] at hm
end AnalyticHelpers

/-! ### 2. Product-Measure, Supremum, and Coordinate-Swap Helpers -/

section ProductHelpers
private lemma meas_finset_sup' {β ι : Type*} [MeasurableSpace β] (s : Finset ι) (hs : s.Nonempty)
    (g : ι → β → ℝ) (hg : ∀ j ∈ s, Measurable (g j)) :
    Measurable (fun x ↦ s.sup' hs fun j ↦ g j x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t _ ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hg a (Finset.mem_cons_self a t)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma integrable_of_abs_le_const {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {g : β → ℝ} {C : ℝ} (hm : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    Integrable g ν := Integrable.of_bound hm.aestronglyMeasurable C
  (ae_of_all ν fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))

private lemma integrable_finset_sup' {β ι : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] (s : Finset ι) (hs : s.Nonempty) (g : ι → β → ℝ) {C : ℝ}
    (hm : ∀ j ∈ s, Measurable (g j)) (hb : ∀ j ∈ s, ∀ x, |g j x| ≤ C) :
    Integrable (fun x ↦ s.sup' hs fun j ↦ g j x) ν :=
  integrable_of_abs_le_const (meas_finset_sup' s hs g hm) fun x ↦ by
    obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ g j x; rw [hsup]; exact hb j₀ hj₀ x

private lemma sup'_sum_nonneg {n : ℕ} {S ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {g : ι → S → ℝ} (hnn : ∀ j ∈ s, ∀ y, 0 ≤ g j y) (x : Fin n → S) :
    0 ≤ s.sup' hs fun j ↦ ∑ i, g j (x i) := by
  obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ ∑ i, g j (x i)
  rw [hsup]; exact Finset.sum_nonneg fun _ _ ↦ hnn j₀ hj₀ _

private lemma sup'_sum_meas_bdd {n : ℕ} {S ι : Type*} [MeasurableSpace S] (s : Finset ι)
    (hs : s.Nonempty) {g : ι → S → ℝ} {B : ℝ} (hm : ∀ j ∈ s, Measurable (g j))
    (hb : ∀ j ∈ s, ∀ y, |g j y| ≤ B) :
    Measurable (fun x : Fin n → S ↦ s.sup' hs fun j ↦ ∑ i, g j (x i)) ∧
      ∀ x : Fin n → S, |s.sup' hs fun j ↦ ∑ i, g j (x i)| ≤ n * B :=
  ⟨meas_finset_sup' s hs _ fun j hj ↦
    Finset.measurable_sum _ fun i _ ↦ (hm j hj).comp (measurable_pi_apply i), fun x ↦ by
    obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ ∑ i, g j (x i); rw [hsup]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ : Fin n ↦ B) fun i _ ↦ hb j₀ hj₀ (x i)).trans_eq (by simp)⟩

private lemma sup'_sum_nn_meas_bdd {n : ℕ} {S ι : Type*} [MeasurableSpace S] (s : Finset ι)
    (hs : s.Nonempty) {g : ι → S → ℝ} {B : ℝ} (hm : ∀ j ∈ s, Measurable (g j))
    (hnn : ∀ j ∈ s, ∀ y, 0 ≤ g j y) (hle : ∀ j ∈ s, ∀ y, g j y ≤ B) :
    Measurable (fun x : Fin n → S ↦ s.sup' hs fun j ↦ ∑ i, g j (x i)) ∧
      ∀ x : Fin n → S, |s.sup' hs fun j ↦ ∑ i, g j (x i)| ≤ n * B :=
  sup'_sum_meas_bdd s hs hm fun j hj y ↦ by rw [abs_of_nonneg (hnn j hj y)]; exact hle j hj y

private lemma sum_abs_sq_bdd {n : ℕ} {S ι : Type*} [Nonempty ι] {f : ι → S → ℝ} {a : ℝ}
    (hf : ∀ j y, |f j y| ≤ a) (x : Fin n → S) :
    (BddAbove (range fun j : ι ↦ ∑ i, f j (x i)) ∧
      BddAbove (range fun j : ι ↦ |∑ i, f j (x i)|) ∧
      BddAbove (range fun j : ι ↦ ∑ i, (f j (x i)) ^ 2)) ∧
    |⨆ j, ∑ i, f j (x i)| ≤ n * a ∧
      (0 ≤ ⨆ j, |∑ i, f j (x i)| ∧ ⨆ j, |∑ i, f j (x i)| ≤ n * a) ∧
      (0 ≤ ⨆ j, ∑ i, (f j (x i)) ^ 2 ∧ ⨆ j, ∑ i, (f j (x i)) ^ 2 ≤ n * a ^ 2) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have habs (j : ι) : |∑ i : Fin n, f j (x i)| ≤ n * a := (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ : Fin n ↦ a) fun i _ ↦ hf j (x i)).trans_eq (by simp)
  have hsq (j : ι) : ∑ i : Fin n, (f j (x i)) ^ 2 ≤ n * a ^ 2 :=
    (Finset.sum_le_sum (g := fun _ : Fin n ↦ a ^ 2) fun i _ ↦
      sq_le_sq_of_abs_le (hf j (x i))).trans_eq (by simp)
  have hb1 : BddAbove (range fun j : ι ↦ ∑ i, f j (x i)) :=
    ⟨n * a, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (habs j)⟩
  have hb2 : BddAbove (range fun j : ι ↦ |∑ i, f j (x i)|) :=
    ⟨n * a, by rintro _ ⟨j, rfl⟩; exact habs j⟩
  have hb3 : BddAbove (range fun j : ι ↦ ∑ i, (f j (x i)) ^ 2) :=
    ⟨n * a ^ 2, by rintro _ ⟨j, rfl⟩; exact hsq j⟩
  exact ⟨⟨hb1, hb2, hb3⟩, abs_le.mpr ⟨(abs_le.mp (habs j₀)).1.trans (le_ciSup hb1 j₀),
      ciSup_le fun j ↦ (le_abs_self _).trans (habs j)⟩,
    ⟨le_ciSup_of_le hb2 j₀ (abs_nonneg _), ciSup_le habs⟩,
    ⟨le_ciSup_of_le hb3 j₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ciSup_le hsq⟩⟩

private lemma tendsto_finset_sup'_iSup {ι : Type*} [DecidableEq ι] [Nonempty ι] (u : ℕ → ι)
    (hu : Function.Surjective u) (φ : ι → ℝ) (hb : BddAbove (range φ)) :
    Tendsto (fun m : ℕ ↦ ((Finset.range (m + 1)).image u).sup'
        (Finset.nonempty_range_add_one.image u) φ) atTop (𝓝 (⨆ j, φ j)) :=
  tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono φ
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))) _)
    ⟨by rintro _ ⟨m, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun j _ ↦ le_ciSup hb j,
     fun _ hb_up ↦ ciSup_le fun j ↦ by
      obtain ⟨k, rfl⟩ := hu j; exact (Finset.le_sup' φ (Finset.mem_image_of_mem u
        (Finset.mem_range.mpr (Nat.lt_succ_self k)))).trans (hb_up ⟨k, rfl⟩)⟩

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hmp : MeasurePreserving φ μ ν)
    {g : β → ℝ} (hg : Measurable g) : ∫ a, g (φ a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma measurePreserving_pi_of_iIndepFun {n : ℕ} {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} {X : Fin n → Ω → S}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) :
    MeasurePreserving (fun ω i ↦ X i ω) μ (Measure.pi fun i ↦ μ.map (X i)) :=
  ⟨measurable_pi_iff.mpr hX_meas, hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable⟩

private lemma integrable_expect {α β : Type*} [Fintype α] [MeasurableSpace β] {ν : Measure β}
    {g : α → β → ℝ} (hg : ∀ a, Integrable (g a) ν) : Integrable (fun x ↦ 𝔼 a, g a x) ν := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun a _ ↦ hg a).div_const _

private lemma integral_expect_eq {α β : Type*} [Fintype α] [MeasurableSpace β] {ν : Measure β}
    {g : α → β → ℝ} (hg : ∀ a, Integrable (g a) ν) :
    (𝔼 a, ∫ x, g a x ∂ν) = ∫ x, (𝔼 a, g a x) ∂ν := by
  simp_rw [Fintype.expect_eq_sum_div_card]; rw [← integral_finsetSum _ fun a _ ↦ hg a, integral_div]

private def heteroSwap {n : ℕ} {S : Type*} (ε : Fin n → ℤˣ)
    (p : (Fin n → S) × (Fin n → S)) : (Fin n → S) × (Fin n → S) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma measurePreserving_heteroSwap {n : ℕ} {S : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)] (ε : Fin n → ℤˣ) :
    MeasurePreserving (heteroSwap (S := S) ε)
      ((Measure.pi P).prod (Measure.pi P)) ((Measure.pi P).prod (Measure.pi P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow S S (Fin n)
  let sw (i : Fin n) : S × S → S × S := if ε i = 1 then id else Prod.swap
  have hmp_sw (i : Fin n) : MeasurePreserving (sw i) ((P i).prod (P i)) ((P i).prod (P i)) := by
    by_cases h : ε i = 1 <;> simp [sw, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have hmp_e1 := measurePreserving_arrowProdEquivProdArrow S S (Fin n) P P
  have heq : (e1 ∘ (fun (z : Fin n → S × S) i ↦ sw i (z i)) ∘ e1.symm) = heteroSwap ε := by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, sw, heteroSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [← heq]; exact hmp_e1.comp ((measurePreserving_pi _ _ hmp_sw).comp hmp_e1.symm)
end ProductHelpers

/-! ### 3. Ledoux–Talagrand Weak-vs-Strong Variance Comparison (Lemma 6.6) -/

section LedouxTalagrandVariance
private lemma clampedSq_lipschitz {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    |(max (-a) (min a x)) ^ 2 - (max (-a) (min a y)) ^ 2| ≤ 2 * a * |x - y| := by
  set u := max (-a) (min a x); set v := max (-a) (min a y)
  have hu : |u| ≤ a := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hv : |v| ≤ a := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have huv : |u - v| ≤ |x - y| := by
    have hmin (z : ℝ) : max (-z) (-a) = -min a z := by
      rcases le_total a z with h | h
      · rw [min_eq_left h, max_eq_right (neg_le_neg h)]
      · rw [min_eq_right h, max_eq_left (neg_le_neg h)]
    have hm := abs_max_sub_max_le_abs (-x) (-y) (-a)
    rw [hmin x, hmin y, neg_sub_neg, abs_sub_comm] at hm
    simpa only [u, v, max_comm (-a)] using (abs_max_sub_max_le_abs (min a x) (min a y) (-a)).trans
      (hm.trans_eq (by rw [neg_sub_neg, abs_sub_comm]))
  calc |u ^ 2 - v ^ 2| = |u + v| * |u - v| := by rw [← abs_mul]; ring_nf
    _ ≤ (|u| + |v|) * |u - v| := mul_le_mul_of_nonneg_right (abs_add_le u v) (abs_nonneg _)
    _ ≤ (2 * a) * |x - y| := mul_le_mul (by linarith) huv (abs_nonneg _) (by positivity)
section FinitePiVariance
variable {n : ℕ} {S ι : Type*} [MeasurableSpace S]
  (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
  {s : Finset ι} (hs : s.Nonempty) {f : ι → S → ℝ} {a : ℝ}
private lemma integrable_rad_sq (hf_meas : ∀ j ∈ s, Measurable (f j))
    (hf_bdd : ∀ j ∈ s, ∀ y, |f j y| ≤ a) (ε : Fin n → ℤˣ) :
    Integrable (fun x : Fin n → S ↦ s.sup' hs fun j ↦ ∑ i, ((ε i : ℤ) : ℝ) * (f j (x i)) ^ 2)
      (Measure.pi P) := integrable_finset_sup' s hs _ (C := n * a ^ 2)
  (fun j hj ↦ Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (((hf_meas j hj).comp (measurable_pi_apply i)).pow_const 2))
  fun j hj x ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ : Fin n ↦ a ^ 2) fun i _ ↦ by
      rw [abs_mul, units_abs_one, one_mul, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq_of_abs_le (hf_bdd j hj (x i))).trans_eq (by simp)

private lemma sum_sub_integral_le_prod {B : ℝ} {g : ι → S → ℝ} (hg_m : ∀ j ∈ s, Measurable (g j))
    (hg_b : ∀ j ∈ s, ∀ y, |g j y| ≤ B) (x : Fin n → S) {j : ι} (hj : j ∈ s)
    {D : (Fin n → S) → ℝ} (hD_int : Integrable D (Measure.pi P))
    (hD_le : ∀ x', ∑ i, (g j (x i) - g j (x' i)) ≤ D x') :
    ∑ i, (g j (x i) - ∫ y, g j y ∂P i) ≤ ∫ x', D x' ∂Measure.pi P := by
  have hfi (i : Fin n) : Integrable (fun x' : Fin n → S ↦ g j (x' i)) (Measure.pi P) :=
    (measurePreserving_eval P i).integrable_comp_of_integrable
      (integrable_of_abs_le_const (hg_m j hj) (hg_b j hj))
  have hsub (i : Fin n) : Integrable (fun x' ↦ g j (x i) - g j (x' i)) (Measure.pi P) :=
    (integrable_const (g j (x i))).sub (hfi i)
  rw [show ∑ i, (g j (x i) - ∫ y, g j y ∂P i) = ∫ x', ∑ i, (g j (x i) - g j (x' i)) ∂Measure.pi P by
    rw [integral_finsetSum _ fun i _ ↦ hsub i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sub (integrable_const _) (hfi i), integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_comp_mp (measurePreserving_eval P i) (hg_m j hj)]]
  exact integral_mono (integrable_finsetSum _ fun i _ ↦ hsub i) hD_int hD_le

private lemma symmetrize_sq_finset_pi (hf_meas : ∀ j ∈ s, Measurable (f j))
    (hf_bdd : ∀ j ∈ s, ∀ y, |f j y| ≤ a) :
    ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P ≤
      s.sup' hs (fun j ↦ ∑ i, ∫ y, (f j y) ^ 2 ∂P i) + 2 * ∫ x, (𝔼 ε : Fin n → ℤˣ,
        s.sup' hs fun j ↦ ∑ i, ((ε i : ℤ) : ℝ) * (f j (x i)) ^ 2) ∂Measure.pi P := by
  classical
  set ν : Measure (Fin n → S) := Measure.pi P
  have hW_mb := sup'_sum_nn_meas_bdd (n := n) s hs (fun j hj ↦ (hf_meas j hj).pow_const 2)
    (fun _ _ _ ↦ sq_nonneg _) (fun j hj y ↦ sq_le_sq_of_abs_le (hf_bdd j hj y))
  set diff2 : (Fin n → S) × (Fin n → S) → ℝ :=
    fun p ↦ s.sup' hs fun j ↦ ∑ i, ((f j (p.1 i)) ^ 2 - (f j (p.2 i)) ^ 2)
  have hdiff2_m : Measurable diff2 := meas_finset_sup' s hs _ fun j hj ↦
    Finset.measurable_sum _ fun i _ ↦
      (((hf_meas j hj).comp ((measurable_pi_apply i).comp measurable_fst)).pow_const 2).sub
        (((hf_meas j hj).comp ((measurable_pi_apply i).comp measurable_snd)).pow_const 2)
  have hdiff2_int : Integrable diff2 (ν.prod ν) := integrable_of_abs_le_const hdiff2_m
    (C := n * (2 * a ^ 2)) fun p ↦ by
      obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦
        ∑ i, ((f j (p.1 i)) ^ 2 - (f j (p.2 i)) ^ 2)
      dsimp only [diff2]; rw [hsup]; exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ 2 * a ^ 2) fun i _ ↦ by
          rw [abs_le]; constructor <;> linarith [sq_nonneg (f j₀ (p.1 i)), sq_nonneg (f j₀ (p.2 i)),
            sq_le_sq_of_abs_le (hf_bdd j₀ hj₀ (p.1 i)),
            sq_le_sq_of_abs_le (hf_bdd j₀ hj₀ (p.2 i))]).trans_eq (by simp)
  set c0 := s.sup' hs fun j ↦ ∑ i, ∫ y, (f j y) ^ 2 ∂P i
  have hW_le :
      ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂ν ≤ c0 + ∫ p, diff2 p ∂(ν.prod ν) := by
    rw [integral_prod _ hdiff2_int]
    refine (integral_mono_ae (integrable_of_abs_le_const hW_mb.1 hW_mb.2)
      ((integrable_const c0).add hdiff2_int.integral_prod_left) ?_).trans_eq (by
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const c0) hdiff2_int.integral_prod_left]; simp)
    filter_upwards [hdiff2_int.prod_right_ae] with x hx_int
    refine (Finset.sup'_le_iff hs _).mpr fun j hj ↦ ?_
    have hle1 := sum_sub_integral_le_prod P (B := a ^ 2) (g := fun k y ↦ (f k y) ^ 2)
      (fun k hk ↦ (hf_meas k hk).pow_const 2) (fun k hk y ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hf_bdd k hk y))
      x hj hx_int fun x' ↦ Finset.le_sup' (fun k ↦ ∑ i, ((f k (x i)) ^ 2 - (f k (x' i)) ^ 2)) hj
    have hsum_eq : ∑ i : Fin n, (f j (x i)) ^ 2 = (∑ i, ∫ y, (f j y) ^ 2 ∂P i) +
        ∑ i, ((f j (x i)) ^ 2 - ∫ y, (f j y) ^ 2 ∂P i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [Pi.add_apply]; linarith [Finset.le_sup' (fun k ↦ ∑ i, ∫ y, (f k y) ^ 2 ∂P i) hj]
  let rad2 (ε : Fin n → ℤˣ) (x : Fin n → S) : ℝ :=
    s.sup' hs fun j ↦ ∑ i, ((ε i : ℤ) : ℝ) * (f j (x i)) ^ 2
  have hrad2_int (ε : Fin n → ℤˣ) : Integrable (rad2 ε) ν := integrable_rad_sq P hs hf_meas hf_bdd ε
  have hswap (ε : Fin n → ℤˣ) :
      ∫ p, diff2 p ∂(ν.prod ν) ≤ ∫ x, rad2 ε x ∂ν + ∫ x', rad2 (-ε) x' ∂ν := by
    have hmp := measurePreserving_heteroSwap P ε; rw [← integral_comp_mp hmp hdiff2_m]
    refine (integral_mono (hmp.integrable_comp_of_integrable hdiff2_int)
      ((hrad2_int ε).comp_fst ν |>.add ((hrad2_int (-ε)).comp_snd ν))
      fun p ↦ (Finset.sup'_le_iff hs _).mpr fun j hj ↦ ?_).trans_eq ?_
    · rw [show ∑ i : Fin n, ((f j ((heteroSwap ε p).1 i)) ^ 2 - (f j ((heteroSwap ε p).2 i)) ^ 2) =
        (∑ i, ((ε i : ℤ) : ℝ) * (f j (p.1 i)) ^ 2) +
          ∑ i, (((-ε) i : ℤ) : ℝ) * (f j (p.2 i)) ^ 2 by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases Int.units_eq_one_or (ε i) with h | h <;> (simp [heteroSwap, h]; ring)]
      exact add_le_add (Finset.le_sup' (fun k ↦ ∑ i, ((ε i : ℤ) : ℝ) * (f k (p.1 i)) ^ 2) hj)
        (Finset.le_sup' (fun k ↦ ∑ i, (((-ε) i : ℤ) : ℝ) * (f k (p.2 i)) ^ 2) hj)
    · simp only [Pi.add_apply]
      rw [integral_add ((hrad2_int ε).comp_fst ν) ((hrad2_int (-ε)).comp_snd ν),
        integral_prod _ ((hrad2_int ε).comp_fst ν),
        integral_prod_symm _ ((hrad2_int (-ε)).comp_snd ν)]; simp
  have havg := Finset.le_expect Finset.univ_nonempty fun ε (_ : ε ∈ Finset.univ) ↦ hswap ε
  have hneg_eq : (𝔼 ε : Fin n → ℤˣ, ∫ x', rad2 (-ε) x' ∂ν) =
      𝔼 ε : Fin n → ℤˣ, ∫ x, rad2 ε x ∂ν :=
    Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ (fun ε ↦ ∫ x, rad2 ε x ∂ν) fun _ ↦ rfl
  rw [Finset.expect_add_distrib, hneg_eq, integral_expect_eq hrad2_int] at havg; linarith

private lemma ledoux_talagrand_finset_pi (hf_meas : ∀ j ∈ s, Measurable (f j)) (ha : 0 ≤ a)
    (hf_bdd : ∀ j ∈ s, ∀ y, |f j y| ≤ a) (hf_mean : ∀ j ∈ s, ∀ i, ∫ y, f j y ∂P i = 0) :
    ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P ≤
      s.sup' hs (fun j ↦ ∑ i, ∫ y, (f j y) ^ 2 ∂P i) +
        8 * a * ∫ x, s.sup' hs (fun j ↦ |∑ i, f j (x i)|) ∂Measure.pi P := by
  classical
  set ν : Measure (Fin n → S) := Measure.pi P
  let rad2 (ε : Fin n → ℤˣ) (x : Fin n → S) : ℝ :=
    s.sup' hs fun j ↦ ∑ i, ((ε i : ℤ) : ℝ) * (f j (x i)) ^ 2
  let rad1 (ε : Fin n → ℤˣ) (x : Fin n → S) : ℝ :=
    s.sup' hs fun j ↦ |∑ i, ((ε i : ℤ) : ℝ) * f j (x i)|
  have hrad2_int (ε : Fin n → ℤˣ) : Integrable (rad2 ε) ν := integrable_rad_sq P hs hf_meas hf_bdd ε
  have hrad1_m (ε : Fin n → ℤˣ) : Measurable (rad1 ε) := meas_finset_sup' s hs _ fun j hj ↦
    continuous_abs.measurable.comp <| Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul ((hf_meas j hj).comp (measurable_pi_apply i))
  have hrad1_int (ε : Fin n → ℤˣ) : Integrable (rad1 ε) ν :=
    integrable_of_abs_le_const (hrad1_m ε) (C := n * a) fun x ↦ by
      obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ |∑ i, ((ε i : ℤ) : ℝ) * f j (x i)|
      dsimp only [rad1]; rw [hsup, abs_of_nonneg (abs_nonneg _)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ a) fun i _ ↦ by
          rw [abs_mul, units_abs_one, one_mul]; exact hf_bdd j₀ hj₀ (x i)).trans_eq (by simp)
  have hcontr (x : Fin n → S) :
      (𝔼 ε : Fin n → ℤˣ, rad2 ε x) ≤ 2 * a * (𝔼 ε : Fin n → ℤˣ, rad1 ε x) := by
    let T : Finset (Fin n → ℝ) := s.image fun j i ↦ f j (x i); have hT : T.Nonempty := hs.image _
    rw [show (𝔼 ε : Fin n → ℤˣ, rad2 ε x) = 𝔼 ε : Fin n → ℤˣ,
      T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * (max (-a) (min a (t i))) ^ 2 from
      Finset.expect_congr rfl fun ε _ ↦ by
        rw [Finset.sup'_image]; refine Finset.sup'_congr hs rfl fun j hj ↦ Finset.sum_congr rfl
          fun i _ ↦ ?_
        have hb := abs_le.mp (hf_bdd j hj (x i)); simp [min_eq_right hb.2, max_eq_right hb.1]]
    exact (expect_sup'_sum_rademacher_lipschitz_le hT (by positivity)
      (fun _ t ↦ (max (-a) (min a t)) ^ 2) (fun _ u v ↦ clampedSq_lipschitz ha u v)).trans
      (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun ε _ ↦ by
        rw [Finset.sup'_image]; exact (Finset.sup'_le_iff hs _).mpr fun j hj ↦
          (le_abs_self _).trans (Finset.le_sup' (fun k ↦ |∑ i, ((ε i : ℤ) : ℝ) * f k (x i)|) hj))
        (by positivity))
  have hZabs_m : Measurable (fun x : Fin n → S ↦ s.sup' hs fun j ↦ |∑ i, f j (x i)|) := by
    simpa [rad1] using hrad1_m 1
  have hZabs_int : Integrable (fun x : Fin n → S ↦ s.sup' hs fun j ↦ |∑ i, f j (x i)|) ν := by
    simpa [rad1] using hrad1_int 1
  have hdesym (ε : Fin n → ℤˣ) :
      ∫ x, rad1 ε x ∂ν ≤ 2 * ∫ x, s.sup' hs (fun j ↦ |∑ i, f j (x i)|) ∂ν := by
    let G : (Fin n → S) × (Fin n → S) → ℝ := fun p ↦
      s.sup' hs (fun j ↦ |∑ i, f j (p.1 i)|) + s.sup' hs (fun j ↦ |∑ i, f j (p.2 i)|)
    have hmp := measurePreserving_heteroSwap P ε
    have hF_int : Integrable (fun p ↦ G (heteroSwap ε p)) (ν.prod ν) :=
      hmp.integrable_comp_of_integrable ((hZabs_int.comp_fst ν).add (hZabs_int.comp_snd ν))
    rw [show 2 * ∫ x, s.sup' hs (fun j ↦ |∑ i, f j (x i)|) ∂ν =
        ∫ p, G (heteroSwap ε p) ∂(ν.prod ν) by
      rw [integral_comp_mp hmp (g := G) ((hZabs_m.comp measurable_fst).add
            (hZabs_m.comp measurable_snd)),
        integral_add (hZabs_int.comp_fst ν) (hZabs_int.comp_snd ν),
        integral_prod _ (hZabs_int.comp_fst ν), integral_prod_symm _ (hZabs_int.comp_snd ν),
        two_mul]; simp, integral_prod _ hF_int]
    refine integral_mono_ae (hrad1_int ε) hF_int.integral_prod_left ?_
    filter_upwards [hF_int.prod_right_ae] with x hx_int
    refine (Finset.sup'_le_iff hs _).mpr fun j hj ↦ ?_
    have hi_c (i : Fin n) : Integrable (fun x' : Fin n → S ↦ ((ε i : ℤ) : ℝ) * f j (x' i)) ν :=
      ((measurePreserving_eval P i).integrable_comp_of_integrable
        (integrable_of_abs_le_const (hf_meas j hj) (hf_bdd j hj))).const_mul _
    have hpt (x' : Fin n → S) :
        (∑ i, f j ((heteroSwap ε (x, x')).1 i) - ∑ i, f j ((heteroSwap ε (x, x')).2 i)) =
          (∑ i, ((ε i : ℤ) : ℝ) * f j (x i)) - ∑ i, ((ε i : ℤ) : ℝ) * f j (x' i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h | h; · simp [heteroSwap, h]
      simp [heteroSwap, h]; ring
    rw [show ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f j (x i) =
        ∫ x', (∑ i, f j ((heteroSwap ε (x, x')).1 i) -
          ∑ i, f j ((heteroSwap ε (x, x')).2 i)) ∂ν by
      simp_rw [hpt]
      rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun i _ ↦ hi_c i),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_finsetSum _ fun i _ ↦ hi_c i,
        show ∑ i : Fin n, ∫ x', ((ε i : ℤ) : ℝ) * f j (x' i) ∂ν = 0 from Finset.sum_eq_zero
          fun i _ ↦ by rw [integral_const_mul,
            integral_comp_mp (measurePreserving_eval P i) (hf_meas j hj), hf_mean j hj i, mul_zero],
        sub_zero]]
    exact abs_integral_le_integral_abs.trans (integral_mono
      (by simp_rw [hpt]; exact ((integrable_const _).sub
        (integrable_finsetSum _ fun i _ ↦ hi_c i)).abs) hx_int fun x' ↦ (abs_sub _ _).trans <|
      add_le_add (Finset.le_sup' (fun k ↦ |∑ i, f k ((heteroSwap ε (x, x')).1 i)|) hj)
        (Finset.le_sup' (fun k ↦ |∑ i, f k ((heteroSwap ε (x, x')).2 i)|) hj))
  have hint_rad2 : ∫ x, (𝔼 ε, rad2 ε x) ∂ν ≤
      4 * a * ∫ x, s.sup' hs (fun j ↦ |∑ i, f j (x i)|) ∂ν :=
    (((integral_mono (integrable_expect hrad2_int)
      ((integrable_expect hrad1_int).const_mul _) hcontr).trans_eq
      (by rw [integral_const_mul, integral_expect_eq hrad1_int])).trans <|
      mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty fun ε _ ↦ hdesym ε)
        (by positivity)).trans_eq (by ring)
  linarith [symmetrize_sq_finset_pi P hs hf_meas hf_bdd]
end FinitePiVariance

/-- **Lower comparison of weak and strong variance**: for any countable nonempty uniformly bounded
measurable class `f : ι → S → ℝ` and any measurable family `X : Fin n → Ω → S` on a probability
space `(Ω, μ)`, `⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ`. -/
theorem iSup_sum_integral_sq_le_integral_iSup_sum_sq {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a : ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hf_meas : ∀ j, Measurable (f j))
    (hf_bdd : ∀ j y, |f j y| ≤ a) :
    (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) ≤ ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ := by
  have hW_int : Integrable (fun ω ↦ ⨆ j, ∑ i, (f j (X i ω)) ^ 2) μ :=
    integrable_of_abs_le_const (Measurable.iSup fun j ↦ Finset.measurable_sum _ fun i _ ↦
      ((hf_meas j).comp (hX_meas i)).pow_const 2) fun ω ↦ by
        have h := (sum_abs_sq_bdd hf_bdd (fun i ↦ X i ω)).2.2.2; rw [abs_of_nonneg h.1]; exact h.2
  refine ciSup_le fun j ↦ ?_
  have hf2_int (i : Fin n) : Integrable (fun ω ↦ (f j (X i ω)) ^ 2) μ :=
    integrable_of_abs_le_const (((hf_meas j).comp (hX_meas i)).pow_const 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hf_bdd j (X i ω))
  rw [← integral_finsetSum _ fun i _ ↦ hf2_int i]
  exact integral_mono (integrable_finsetSum _ fun i _ ↦ hf2_int i) hW_int fun ω ↦
    le_ciSup (sum_abs_sq_bdd hf_bdd (fun i ↦ X i ω)).1.2.2 j

/-- **Sharp Ledoux–Talagrand weak-vs-strong variance comparison**: for mutually independent
measurable random variables `X : Fin n → Ω → S` and a countable nonempty class `f : ι → S → ℝ`
with `|f j y| ≤ a` (`0 ≤ a`) and centered coordinates `∫ ω, f j (X i ω) ∂μ = 0`,
`V ≤ σ² + 8 * a * ∫ ω, (⨆ j, |∑ i, f j (X i ω)|) ∂μ`. -/
theorem integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_eight_mul {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a : ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hf_meas : ∀ j, Measurable (f j)) (ha : 0 ≤ a) (hf_bdd : ∀ j y, |f j y| ≤ a)
    (hf_mean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) :
    ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ ≤
      (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) + 8 * a * ∫ ω, (⨆ j, |∑ i, f j (X i ω)|) ∂μ := by
  classical
  let P : Fin n → Measure S := fun i ↦ μ.map (X i)
  have : ∀ i, IsProbabilityMeasure (P i) := fun i ↦
    ⟨by rw [Measure.map_apply (hX_meas i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmp := measurePreserving_pi_of_iIndepFun hX_meas hX_indep
  have hW_m : Measurable (fun x : Fin n → S ↦ ⨆ j, ∑ i, (f j (x i)) ^ 2) := Measurable.iSup
    fun j ↦ Finset.measurable_sum _ fun i _ ↦ ((hf_meas j).comp (measurable_pi_apply i)).pow_const 2
  have hZ_m : Measurable (fun x : Fin n → S ↦ ⨆ j, |∑ i, f j (x i)|) := Measurable.iSup fun j ↦
    continuous_abs.measurable.comp <| Finset.measurable_sum _ fun i _ ↦
      (hf_meas j).comp (measurable_pi_apply i)
  rw [integral_comp_mp hmp hW_m, integral_comp_mp hmp hZ_m]
  obtain ⟨u, hu⟩ := exists_surjective_nat ι
  let sm (m : ℕ) : Finset ι := (Finset.range (m + 1)).image u
  have hsm (m : ℕ) : (sm m).Nonempty := Finset.nonempty_range_add_one.image u
  have hbdd_σ : BddAbove (range fun j : ι ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) := ⟨n * a ^ 2, by
    rintro _ ⟨j, rfl⟩
    refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ a ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
    exact (integral_mono (integrable_of_abs_le_const (((hf_meas j).comp (hX_meas i)).pow_const 2)
      fun ω ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hf_bdd j (X i ω)))
      (integrable_const _) fun ω ↦ sq_le_sq_of_abs_le (hf_bdd j (X i ω))).trans_eq (by simp)⟩
  have hZ_int : Integrable (fun x : Fin n → S ↦ ⨆ j, |∑ i, f j (x i)|) (Measure.pi P) :=
    integrable_of_abs_le_const hZ_m fun x ↦ by
      have h := (sum_abs_sq_bdd hf_bdd x).2.2.1; rw [abs_of_nonneg h.1]; exact h.2
  have hWm (m : ℕ) := sup'_sum_nn_meas_bdd (n := n) (sm m) (hsm m)
    (fun j _ ↦ (hf_meas j).pow_const 2) (fun _ _ _ ↦ sq_nonneg _)
    (fun j _ y ↦ sq_le_sq_of_abs_le (hf_bdd j y))
  have hstep (m : ℕ) : ∫ x, (sm m).sup' (hsm m) (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P ≤
      (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) +
        8 * a * ∫ x, (⨆ j, |∑ i, f j (x i)|) ∂Measure.pi P := by
    have hfin := ledoux_talagrand_finset_pi P (hsm m) (fun j _ ↦ hf_meas j) ha
      (fun j _ y ↦ hf_bdd j y) fun j _ i ↦ by
        rw [integral_map (hX_meas i).aemeasurable (hf_meas j).aestronglyMeasurable]
        exact hf_mean j i
    have h1 : (sm m).sup' (hsm m) (fun j ↦ ∑ i, ∫ y, (f j y) ^ 2 ∂P i) ≤
        ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ :=
      (Finset.sup'_le_iff (hsm m) _).mpr fun j _ ↦ by
        rw [show ∑ i, ∫ y, (f j y) ^ 2 ∂P i = ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ from
          Finset.sum_congr rfl fun i _ ↦
            integral_map (hX_meas i).aemeasurable ((hf_meas j).pow_const 2).aestronglyMeasurable]
        exact le_ciSup hbdd_σ j
    have h2 : ∫ x, (sm m).sup' (hsm m) (fun j ↦ |∑ i, f j (x i)|) ∂Measure.pi P ≤
        ∫ x, (⨆ j, |∑ i, f j (x i)|) ∂Measure.pi P :=
      integral_mono (integrable_finset_sup' (sm m) (hsm m) _ (C := n * a)
        (fun j _ ↦ continuous_abs.measurable.comp <| Finset.measurable_sum _ fun i _ ↦
          (hf_meas j).comp (measurable_pi_apply i)) fun j _ x ↦ by
            rw [abs_of_nonneg (abs_nonneg _)]; exact (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum (g := fun _ : Fin n ↦ a) fun i _ ↦ hf_bdd j (x i)).trans_eq
                (by simp)) hZ_int fun x ↦ (Finset.sup'_le_iff (hsm m) _).mpr fun j _ ↦
                  le_ciSup (sum_abs_sq_bdd hf_bdd x).1.2.1 j
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * a by positivity)]
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ ↦ n * a ^ 2)
    (fun m ↦ (hWm m).1.aestronglyMeasurable) (integrable_const _)
    (fun m ↦ ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le ((hWm m).2 x))
    (ae_of_all _ fun x ↦ tendsto_finset_sup'_iSup u hu (fun j ↦ ∑ i, (f j (x i)) ^ 2)
      (sum_abs_sq_bdd hf_bdd x).1.2.2)) (Eventually.of_forall hstep)

/-- **Ledoux–Talagrand Lemma 6.6** (weak-vs-strong variance comparison): for mutually independent
measurable random variables `X : Fin n → Ω → S` and a countable nonempty class `f : ι → S → ℝ`
with `|f j y| ≤ a` (`0 ≤ a`) and centered coordinates `∫ ω, f j (X i ω) ∂μ = 0`,
`V ≤ σ² + 16 * a * ∫ ω, (⨆ j, |∑ i, f j (X i ω)|) ∂μ`. -/
theorem integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_sixteen_mul {n : ℕ} {Ω S ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Countable ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → S} {f : ι → S → ℝ} {a : ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hf_meas : ∀ j, Measurable (f j)) (ha : 0 ≤ a) (hf_bdd : ∀ j y, |f j y| ≤ a)
    (hf_mean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) :
    ∫ ω, (⨆ j, ∑ i, (f j (X i ω)) ^ 2) ∂μ ≤
      (⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) + 16 * a * ∫ ω, (⨆ j, |∑ i, f j (X i ω)|) ∂μ := by
  have hnn : 0 ≤ ∫ ω, (⨆ j, |∑ i, f j (X i ω)|) ∂μ :=
    integral_nonneg fun ω ↦ (sum_abs_sq_bdd hf_bdd (fun i ↦ X i ω)).2.2.1.1
  nlinarith [integral_iSup_sum_sq_le_iSup_sum_integral_sq_add_eight_mul
      hX_meas hX_indep hf_meas ha hf_bdd hf_mean]
end LedouxTalagrandVariance

/-! ### 4. Herbst, Self-Bounding Exponential Moments, and Modified Log-Sobolev -/

section EntropyAndSelfBounding
section GeneralEntropy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
private lemma integrable_exp_mul_of_bdd (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ}
    {M : ℝ} (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) (t : ℝ) :
    Integrable (fun x ↦ exp (t * g x)) μ ∧
      Integrable (fun x ↦ exp (t * g x) * log (exp (t * g x))) μ := by
  have htg (x : Ω) : |t * g x| ≤ |t| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)
  refine ⟨integrable_of_abs_le_const (hg.const_mul t).exp (C := exp (|t| * M)) fun x ↦ by
      rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr ((le_abs_self _).trans (htg x)),
    integrable_of_abs_le_const ((hg.const_mul t).exp.mul (hg.const_mul t).exp.log)
      (C := exp (|t| * M) * (|t| * M)) fun x ↦ by
      rw [log_exp, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans (htg x))) (htg x)
        (abs_nonneg _) (exp_pos _).le⟩

private lemma entropy_exp_mul_eq {g : Ω → ℝ} (s : ℝ) :
    μ.entropy (fun x ↦ exp (s * g x)) = s * (∫ x, g x * exp (s * g x) ∂μ) -
      (∫ x, exp (s * g x) ∂μ) * log (∫ x, exp (s * g x) ∂μ) := by
  rw [Measure.entropy_def, show ∫ x, exp (s * g x) * log (exp (s * g x)) ∂μ =
    s * ∫ x, g x * exp (s * g x) ∂μ by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only; rw [log_exp]; ring)]

private lemma hasDerivAt_log_mgf_of_bdd [IsProbabilityMeasure μ] {g : Ω → ℝ} {M : ℝ}
    (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) (s : ℝ) :
    HasDerivAt (fun u ↦ log (∫ x, exp (u * g x) ∂μ))
      ((∫ x, g x * exp (s * g x) ∂μ) / ∫ x, exp (s * g x) ∂μ) s :=
  (hasDerivAt_mgf (by simp [integrableExpSet, fun t ↦ (integrable_exp_mul_of_bdd μ hg hM t).1])).log
    (integral_exp_pos (integrable_exp_mul_of_bdd μ hg hM s).1).ne'

private lemma tendsto_log_mgf_div [IsProbabilityMeasure μ] {g : Ω → ℝ} {M : ℝ}
    (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) :
    Tendsto (fun s ↦ log (∫ x, exp (s * g x) ∂μ) / s) (𝓝[>] 0) (𝓝 (∫ x, g x ∂μ)) :=
  ((hasDerivAt_iff_tendsto_slope.mp
      (by simpa using hasDerivAt_log_mgf_of_bdd (μ := μ) hg hM 0)).mono_left
    (nhdsWithin_mono 0 (s := Ioi 0) fun _ hu ↦ ne_of_gt hu)).congr fun _ ↦ by simp [slope_def_field]

private lemma herbst_of_entropy_le [IsProbabilityMeasure μ] {g : Ω → ℝ} {M : ℝ}
    (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) {t : ℝ} (ht : 0 < t) {F F' : ℝ → ℝ}
    (hF_cont : ContinuousAt F 0) (hF_deriv : ∀ s ∈ Ioc 0 t, HasDerivAt F (F' s) s)
    (hent : ∀ s ∈ Ioc 0 t,
      μ.entropy (fun x ↦ exp (s * g x)) ≤ s ^ 2 * F' s * ∫ x, exp (s * g x) ∂μ) :
    log (∫ x, exp (t * g x) ∂μ) ≤ t * (∫ x, g x ∂μ + (F t - F 0)) := by
  set Z : ℝ → ℝ := fun s ↦ ∫ x, exp (s * g x) ∂μ; set Φ : ℝ → ℝ := fun s ↦ F s - log (Z s) / s
  have hΦ_deriv {s : ℝ} (hs : s ∈ Ioc 0 t) : HasDerivAt Φ
      (F' s - ((∫ x, g x * exp (s * g x) ∂μ) / Z s * s - log (Z s) * 1) / s ^ 2) s :=
    (hF_deriv s hs).sub ((hasDerivAt_log_mgf_of_bdd hg hM s).div (hasDerivAt_id s) hs.1.ne')
  have hΦ_mono : MonotoneOn Φ (Ioc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 t)
      (fun s hs ↦ (hΦ_deriv hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ_deriv (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' : s ∈ Ioc 0 t := interior_subset hs
    rw [(hΦ_deriv hs').deriv, sub_nonneg, div_le_iff₀ (sq_pos_of_pos hs'.1)]
    set I := ∫ x, g x * exp (s * g x) ∂μ
    have hZ_pos : 0 < Z s := integral_exp_pos (integrable_exp_mul_of_bdd μ hg hM s).1
    have hZ_ne : Z s ≠ 0 := hZ_pos.ne'
    have hent_eq : μ.entropy (fun x ↦ exp (s * g x)) = s * I - Z s * log (Z s) :=
      entropy_exp_mul_eq (μ := μ) (g := g) s
    rw [show I / Z s * s - log (Z s) * 1 = μ.entropy (fun x ↦ exp (s * g x)) / Z s by
      rw [hent_eq]; field_simp, div_le_iff₀ hZ_pos]
    exact (hent s hs').trans_eq (by ring)
  have hle : F 0 - ∫ x, g x ∂μ ≤ Φ t := le_of_tendsto
    ((hF_cont.tendsto.mono_left nhdsWithin_le_nhds).sub (tendsto_log_mgf_div hg hM)) <| by
      filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
      exact hΦ_mono ⟨hε.1, hε.2.le⟩ ⟨ht, le_rfl⟩ hε.2.le
  rw [mul_comm, ← div_le_iff₀ ht]; dsimp only [Φ] at hle; linarith

private lemma measureReal_ge_le_of_log_mgf [IsProbabilityMeasure μ] {g : Ω → ℝ} {M : ℝ}
    (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) {lam B u : ℝ} (hlam : 0 < lam)
    (hmgf : log (∫ x, exp (lam * g x) ∂μ) ≤ lam * ∫ x, g x ∂μ + B) :
    μ.real {x | ∫ y, g y ∂μ + u ≤ g x} ≤ exp (B - lam * u) := by
  set m := ∫ y, g y ∂μ; have hint := (integrable_exp_mul_of_bdd μ hg hM lam).1
  have hmarkov : exp (lam * (m + u)) * μ.real {x | m + u ≤ g x} ≤ ∫ x, exp (lam * g x) ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) fun x hx ↦
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam.le)) (exp_pos _).le).trans <|
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (exp_pos _).le) hint _
  have hint_le : ∫ x, exp (lam * g x) ∂μ ≤ exp (lam * m + B) := by
    rw [← exp_log (integral_exp_pos hint)]; exact exp_le_exp.mpr hmgf
  refine ((le_div_iff₀' (exp_pos _)).mpr hmarkov).trans <|
    (div_le_div_of_nonneg_right hint_le (exp_pos _).le).trans_eq (by
      rw [← exp_sub]; congr 1; ring)
end GeneralEntropy
private lemma entropyDefect_exp_eq (c x y : ℝ) :
    entropyDefect (exp (c * y)) (exp (c * x)) =
      exp (c * x) * phiNeg (c * (x - y)) := by
  rw [entropyDefect_apply, log_exp, log_exp, phiNeg,
    show exp (c * y) = exp (c * x) * exp (-(c * (x - y))) by rw [← exp_add]; congr 1; ring]; ring

private lemma selfBounding_entropy_le {n : ℕ} {S ι : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    {s : Finset ι} (hs : s.Nonempty) {g : ι → S → ℝ} {b : ℝ}
    (hg_meas : ∀ j ∈ s, Measurable (g j)) (hb : 0 < b)
    (hg_nn : ∀ j ∈ s, ∀ y, 0 ≤ g j y) (hg_le : ∀ j ∈ s, ∀ y, g j y ≤ b) {t : ℝ} (ht : 0 < t) :
    (Measure.pi P).entropy (fun x ↦ exp (t * s.sup' hs fun j ↦ ∑ i, g j (x i))) ≤
      (phiNeg (b * t) / b) * ∫ x, (s.sup' hs fun j ↦ ∑ i, g j (x i)) *
        exp (t * s.sup' hs fun j ↦ ∑ i, g j (x i)) ∂Measure.pi P := by
  classical
  set ν : Measure (Fin n → S) := Measure.pi P
  set H : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, g j (x i)
  have hH_mb := sup'_sum_nn_meas_bdd (n := n) s hs hg_meas hg_nn hg_le
  let Hi (i : Fin n) (x : Fin n → S) : ℝ := s.sup' hs fun j ↦ ∑ k ∈ Finset.univ.erase i, g j (x k)
  have hHi_meas (i : Fin n) : Measurable (Hi i) := meas_finset_sup' s hs _ fun j hj ↦
    Finset.measurable_sum _ fun k _ ↦ (hg_meas j hj).comp (measurable_pi_apply k)
  have hHi_upd (i : Fin n) (x : Fin n → S) (y : S) : Hi i (Function.update x i y) = Hi i x :=
    Finset.sup'_congr hs rfl fun _ _ ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hHi_diff (i : Fin n) (x : Fin n → S) : 0 ≤ H x - Hi i x ∧ H x - Hi i x ≤ b := by
    refine ⟨sub_nonneg.mpr <| (Finset.sup'_le_iff hs _).mpr fun j hj ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
          fun k _ _ ↦ hg_nn j hj (x k)).trans (Finset.le_sup' (fun k ↦ ∑ r, g k (x r)) hj), ?_⟩
    obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ ∑ r, g j (x r)
    dsimp only [H, Hi]; linarith [Finset.le_sup' (fun k ↦ ∑ r ∈ Finset.univ.erase i, g k (x r)) hj₀,
      Finset.add_sum_erase Finset.univ (fun r ↦ g j₀ (x r)) (Finset.mem_univ i), hg_le j₀ hj₀ (x i)]
  have hsum_diff (x : Fin n → S) : ∑ i : Fin n, (H x - Hi i x) ≤ H x := by
    obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ ∑ r, g j (x r)
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hsup.symm
    dsimp only [H, Hi]; linarith [Finset.le_sup' (fun k ↦ ∑ r ∈ Finset.univ.erase i, g k (x r)) hj₀,
      Finset.add_sum_erase Finset.univ (fun r ↦ g j₀ (x r)) (Finset.mem_univ i)]
  have hphi_int (i : Fin n) :
      Integrable (fun x ↦ exp (t * H x) * phiNeg (t * (H x - Hi i x))) ν :=
    integrable_of_abs_le_const ((hH_mb.1.const_mul t).exp.mul
      (measurable_phiNeg.comp ((hH_mb.1.sub (hHi_meas i)).const_mul t)))
      (C := exp (|t| * (n * b)) * phiNeg (b * t)) fun x ↦ by
        rw [abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (phiNeg_nonneg _)]
        exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hH_mb.2 x) (abs_nonneg t))))
          (phiNeg_mono (by nlinarith [(hHi_diff i x).1]) (by nlinarith [(hHi_diff i x).2]))
          (phiNeg_nonneg _) (exp_pos _).le
  have hHexp_int : Integrable (fun x ↦ H x * exp (t * H x)) ν :=
    integrable_of_abs_le_const (hH_mb.1.mul (hH_mb.1.const_mul t).exp)
      (C := (n * b) * exp (|t| * (n * b))) fun x ↦ by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul (hH_mb.2 x) (exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hH_mb.2 x) (abs_nonneg t))))
          (exp_pos _).le (by positivity)
  have hcoord (i : Fin n) : ∫ x, (P i).entropy (fun y ↦ exp (t * H (Function.update x i y))) ∂ν ≤
      ∫ x, exp (t * H x) * phiNeg (t * (H x - Hi i x)) ∂ν := by
    rw [← TauCeti.integral_integral_update_pi P i (hphi_int i)]
    refine integral_mono ((TauCeti.integrable_entropyAlong P
          (hH_mb.1.const_mul t).exp.aestronglyMeasurable
          (integrable_exp_mul_of_bdd ν hH_mb.1 hH_mb.2 t).2 i).congr
        (.of_forall fun _ ↦ TauCeti.entropyAlong_def ..))
      (((TauCeti.measurePreserving_update_prod_pi P i).integrable_comp_of_integrable
        (hphi_int i)).integral_prod_left) fun x ↦ ?_
    have hsm : Measurable fun y : S ↦ H (Function.update x i y) :=
      hH_mb.1.comp (measurable_update'.comp (measurable_const.prodMk measurable_id))
    refine (Measure.entropy_le_integral_entropyDefect (μ := P i)
      (ae_of_all _ fun _ ↦ (exp_pos _).le)
      (integrable_exp_mul_of_bdd (P i) hsm (fun _ ↦ hH_mb.2 _) t).1
      (integrable_exp_mul_of_bdd (P i) hsm (fun _ ↦ hH_mb.2 _) t).2
      (exp_pos (t * Hi i x))).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
    dsimp only; rw [entropyDefect_exp_eq, hHi_upd i x y]
  refine (((TauCeti.entropy_pi_le_sum_integral P (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (hH_mb.1.const_mul t).exp.aestronglyMeasurable
    (integrable_exp_mul_of_bdd ν hH_mb.1 hH_mb.2 t).2).trans
      (Finset.sum_le_sum fun i _ ↦ by
        simpa only [TauCeti.entropyAlong_def] using hcoord i)).trans_eq
      (integral_finsetSum _ fun i _ ↦ hphi_int i).symm).trans <|
    (integral_mono (integrable_finsetSum _ fun i _ ↦ hphi_int i) (hHexp_int.const_mul _) fun x ↦ by
      have hterm (i : Fin n) : exp (t * H x) * phiNeg (t * (H x - Hi i x)) ≤
          (phiNeg (b * t) / b) * exp (t * H x) * (H x - Hi i x) := by
        have hp : phiNeg (t * (H x - Hi i x)) ≤ (phiNeg (b * t) / b) * (H x - Hi i x) :=
          (phiNeg_le_div_mul (r := t * (H x - Hi i x)) (R := b * t)
            (by nlinarith [(hHi_diff i x).1]) (by nlinarith [(hHi_diff i x).2])
            (by positivity)).trans_eq (by field_simp [hb.ne', ht.ne'])
        exact (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans_eq (by ring)
      exact ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.mul_sum ..).symm).trans <|
        (mul_le_mul_of_nonneg_left (hsum_diff x)
          (mul_nonneg (div_nonneg (phiNeg_nonneg _) hb.le) (exp_pos _).le)).trans_eq
            (by ring)).trans_eq (integral_const_mul _ _)

private lemma selfBounding_log_mgf_le {n : ℕ} {S ι : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    {s : Finset ι} (hs : s.Nonempty) {g : ι → S → ℝ} {b : ℝ}
    (hg_meas : ∀ j ∈ s, Measurable (g j)) (hb : 0 < b)
    (hg_nn : ∀ j ∈ s, ∀ y, 0 ≤ g j y) (hg_le : ∀ j ∈ s, ∀ y, g j y ≤ b) {θ : ℝ} (hθ : 0 < θ) :
    log (∫ x, exp (θ * s.sup' hs fun j ↦ ∑ i, g j (x i)) ∂Measure.pi P) ≤
      ((exp (b * θ) - 1) / b) * ∫ x, s.sup' hs (fun j ↦ ∑ i, g j (x i)) ∂Measure.pi P := by
  classical
  set ν : Measure (Fin n → S) := Measure.pi P
  set H : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, g j (x i)
  have hH_mb := sup'_sum_nn_meas_bdd (n := n) s hs hg_meas hg_nn hg_le
  set Z : ℝ → ℝ := fun t ↦ ∫ x, exp (t * H x) ∂ν
  set G : ℝ → ℝ := fun t ↦ b * log (Z t) / (exp (b * t) - 1)
  have hG_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt G
      ((b * ((∫ x, H x * exp (t * H x) ∂ν) / Z t) * (exp (b * t) - 1) -
        b * log (Z t) * (b * exp (b * t))) / (exp (b * t) - 1) ^ 2) t :=
    ((hasDerivAt_log_mgf_of_bdd hH_mb.1 hH_mb.2 t).const_mul b).div
      ((((hasDerivAt_id t).const_mul b).exp.sub_const 1).congr_deriv (by simp only [id_eq]; ring))
      (sub_ne_zero.mpr (one_lt_exp_iff.mpr (by positivity)).ne')
  have hG_anti : AntitoneOn G (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht ↦ (hG_deriv ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [(hG_deriv ht).deriv, div_nonpos_iff]; right
    refine ⟨?_, sq_nonneg _⟩
    have hbnd := selfBounding_entropy_le P hs hg_meas hb hg_nn hg_le ht
    rw [entropy_exp_mul_eq, phiNeg] at hbnd; set I := ∫ x, H x * exp (t * H x) ∂ν
    have hstep1 : (1 - exp (-(b * t))) / b * I ≤ Z t * log (Z t) := by
      have : (exp (-(b * t)) + b * t - 1) / b * I = t * I - (1 - exp (-(b * t))) / b * I := by
        field_simp [hb.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ b ^ 2 * exp (b * t) by positivity)
    rw [show b ^ 2 * exp (b * t) * ((1 - exp (-(b * t))) / b * I) = b * I * (exp (b * t) - 1) by
      have he : exp (b * t) * (1 - exp (-(b * t))) = exp (b * t) - 1 := by
        rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
      rw [show b ^ 2 * exp (b * t) * ((1 - exp (-(b * t))) / b * I) =
        b * I * (exp (b * t) * (1 - exp (-(b * t)))) by field_simp [hb.ne'], he]] at hmul
    have hZ_pos : 0 < Z t := integral_exp_pos (integrable_exp_mul_of_bdd ν hH_mb.1 hH_mb.2 t).1
    have hdiv := div_le_div_of_nonneg_right hmul hZ_pos.le; have hZ_ne : Z t ≠ 0 := hZ_pos.ne'
    linarith [show b * I * (exp (b * t) - 1) / Z t = b * (I / Z t) * (exp (b * t) - 1) by ring,
      show b ^ 2 * exp (b * t) * (Z t * log (Z t)) / Z t = b * log (Z t) * (b * exp (b * t)) by
        field_simp]
  have hG_tend : Tendsto G (𝓝[>] 0) (𝓝 (∫ x, H x ∂ν)) := by
    have h2 : Tendsto (fun t ↦ (exp (b * t) - 1) / t) (𝓝[>] 0) (𝓝 b) :=
      ((hasDerivAt_iff_tendsto_slope.mp
          (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).exp)).mono_left
        (nhdsWithin_mono 0 (s := Ioi 0) fun _ hu ↦ ne_of_gt hu)).congr fun _ ↦
        by simp [slope_def_field]
    have h3 := ((tendsto_log_mgf_div (μ := ν) (g := H) hH_mb.1 hH_mb.2).const_mul b).div h2 hb.ne'
    rw [mul_div_cancel_left₀ _ hb.ne'] at h3; refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Pi.div_apply, G, Z]; field_simp
  have hle : G θ ≤ ∫ x, H x ∂ν := ge_of_tendsto hG_tend <| by
    filter_upwards [Ioo_mem_nhdsGT hθ] with ε hε; exact hG_anti hε.1 hθ hε.2.le
  dsimp only [G] at hle; rw [div_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]; linarith

private lemma selfBounding_tail_le {n : ℕ} {S ι : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    {s : Finset ι} (hs : s.Nonempty) {g : ι → S → ℝ} {b v u : ℝ}
    (hg_meas : ∀ j ∈ s, Measurable (g j)) (hb : 0 < b)
    (hg_nn : ∀ j ∈ s, ∀ y, 0 ≤ g j y) (hg_le : ∀ j ∈ s, ∀ y, g j y ≤ b) (hv : 0 < v)
    (hmean : ∫ x, s.sup' hs (fun j ↦ ∑ i, g j (x i)) ∂Measure.pi P ≤ v) (hu : 0 ≤ u) :
    (Measure.pi P).real {x | ∫ y, s.sup' hs (fun j ↦ ∑ i, g j (y i)) ∂Measure.pi P + u ≤
      s.sup' hs fun j ↦ ∑ i, g j (x i)} ≤ exp (-(u / (2 * b)) * log (1 + u / v)) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [zero_div, neg_zero, zero_mul, exp_zero]; exact measureReal_le_one
  set ν : Measure (Fin n → S) := Measure.pi P
  set H : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, g j (x i)
  have hH_mb := sup'_sum_nn_meas_bdd (n := n) s hs hg_meas hg_nn hg_le
  set θ : ℝ := log (1 + u / v) / b
  have hθ : 0 < θ := div_pos (log_pos (by linarith [div_pos hu_pos hv])) hb
  have hbθ : b * θ = log (1 + u / v) := mul_div_cancel₀ _ hb.ne'
  have hmgf : log (∫ x, exp (θ * H x) ∂ν) ≤ θ * ∫ x, H x ∂ν + bennettPhi (b * θ) / b * v := by
    have hdiff : (exp (b * θ) - 1) / b - θ = bennettPhi (b * θ) / b := by
      rw [bennettPhi_def]; field_simp
    linarith [selfBounding_log_mgf_le P hs hg_meas hb hg_nn hg_le hθ,
      mul_le_mul_of_nonneg_left hmean (div_nonneg (bennettPhi_nonneg (b * θ)) hb.le),
      show ((exp (b * θ) - 1) / b) * ∫ x, H x ∂ν =
        θ * ∫ x, H x ∂ν + bennettPhi (b * θ) / b * ∫ x, H x ∂ν by rw [← hdiff]; ring]
  refine (measureReal_ge_le_of_log_mgf hH_mb.1 hH_mb.2 hθ hmgf).trans (exp_le_exp.mpr ?_)
  rw [show bennettPhi (b * θ) / b * v - θ * u =
      -(v / b) * (log (1 + u / v) * (u / v) - bennettPhi (log (1 + u / v))) by
      rw [show θ * u = (b * θ) * u / b by field_simp [hb.ne'], hbθ]
      field_simp [hb.ne', hv.ne']; ring,
    mul_sub_bennettPhi_log_one_add (by linarith [div_nonneg hu_pos.le hv.le] : (-1 : ℝ) < u / v)]
  linarith [mul_le_mul_of_nonneg_left
      (half_mul_log_one_add_le_bennettRate (div_nonneg hu_pos.le hv.le))
      (show 0 ≤ v / b by positivity),
    show v / b * (u / v * log (1 + u / v) / 2) = u / (2 * b) * log (1 + u / v) by
      field_simp [hb.ne', hv.ne']]

private lemma abs_exp_sub_mul_le {c M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |(exp (c * x) - exp (c * y)) * (c * (x - y))| ≤ 4 * exp (|c| * M) * (|c| * M) := by
  have hcx : |c * x| ≤ |c| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)
  have hcy : |c * y| ≤ |c| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg c)
  have hex : |exp (c * x)| ≤ exp (|c| * M) :=
    (abs_of_pos (exp_pos _)).trans_le (exp_le_exp.mpr ((le_abs_self _).trans hcx))
  have hey : |exp (c * y)| ≤ exp (|c| * M) :=
    (abs_of_pos (exp_pos _)).trans_le (exp_le_exp.mpr ((le_abs_self _).trans hcy))
  rw [abs_mul, mul_sub]; exact (mul_le_mul (b := 2 * exp (|c| * M)) (d := 2 * (|c| * M))
    (by linarith [abs_sub (exp (c * x)) (exp (c * y))])
    (by linarith [abs_sub (c * x) (c * y)]) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma entropy_exp_le_integral_prod_lt {S : Type*} [MeasurableSpace S]
    (Q : Measure S) [IsProbabilityMeasure Q] {h : S → ℝ} {M : ℝ}
    (hh : Measurable h) (hM : ∀ y, |h y| ≤ M) (c : ℝ) :
    Q.entropy (fun y ↦ exp (c * h y)) ≤ ∫ p : S × S, (if h p.2 < h p.1 then
      (exp (c * h p.1) - exp (c * h p.2)) * (c * (h p.1 - h p.2)) else 0) ∂(Q.prod Q) := by
  let g : S → ℝ := fun y ↦ exp (c * h y)
  have hdef_meas : Measurable (fun p : S × S ↦ entropyDefect (g p.2) (g p.1)) := by
    dsimp only [g]; simp_rw [entropyDefect_exp_eq]
    exact (((hh.comp measurable_fst).const_mul c).exp).mul
      (measurable_phiNeg.comp (((hh.comp measurable_fst).sub (hh.comp measurable_snd)).const_mul c))
  have hdef_int : Integrable (fun p : S × S ↦ entropyDefect (g p.2) (g p.1)) (Q.prod Q) :=
    integrable_of_abs_le_const (C := exp (|c| * M) * (exp (2 * |c| * M) + 2 * |c| * M))
      hdef_meas fun p ↦ by
      have h1 : |c * h p.1| ≤ |c| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM p.1) (abs_nonneg c)
      have h2 : |c * (h p.1 - h p.2)| ≤ 2 * |c| * M := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (add_le_add (hM p.1) (hM p.2))) (abs_nonneg c)).trans_eq (by ring)
      rw [show entropyDefect (g p.2) (g p.1) = exp (c * h p.1) * phiNeg (c * (h p.1 - h p.2)) from
        entropyDefect_exp_eq c (h p.1) (h p.2), abs_mul, abs_of_pos (exp_pos _),
        abs_of_nonneg (phiNeg_nonneg _)]
      refine mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans h1)) ?_
        (phiNeg_nonneg _) (exp_pos _).le
      have hd : c * (h p.1 - h p.2) ≤ 2 * |c| * M := (le_abs_self _).trans h2
      have hnd : -(c * (h p.1 - h p.2)) ≤ 2 * |c| * M := (neg_le_abs _).trans h2
      dsimp [phiNeg]; linarith [exp_le_exp.mpr hnd]
  have h1 : Q.entropy g ≤ ∫ p : S × S, entropyDefect (g p.2) (g p.1) ∂(Q.prod Q) := by
    rw [integral_prod_symm _ hdef_int]
    simpa using integral_mono (integrable_const _) hdef_int.integral_prod_right fun y' ↦
      Measure.entropy_le_integral_entropyDefect (ae_of_all _ fun _ ↦ (exp_pos _).le)
        (integrable_exp_mul_of_bdd Q hh hM c).1 (integrable_exp_mul_of_bdd Q hh hM c).2
        (exp_pos (c * h y'))
  have hswap_mp : MeasurePreserving Prod.swap (Q.prod Q) (Q.prod Q) :=
    Measure.measurePreserving_swap
  have hdef_swap : Integrable (fun p : S × S ↦ entropyDefect (g p.1) (g p.2)) (Q.prod Q) :=
    hswap_mp.integrable_comp_of_integrable hdef_int
  have h2 :=
    integral_comp_mp hswap_mp (g := fun p : S × S ↦ entropyDefect (g p.2) (g p.1)) hdef_meas
  dsimp only [Prod.swap] at h2
  let K : S × S → ℝ := fun p ↦ (g p.1 - g p.2) * (c * (h p.1 - h p.2))
  let Kpos : S × S → ℝ := fun p ↦ if h p.2 < h p.1 then K p else 0
  have hKpos_meas : Measurable Kpos :=
    ((((hh.comp measurable_fst).const_mul c).exp.sub
      ((hh.comp measurable_snd).const_mul c).exp).mul
      (((hh.comp measurable_fst).sub (hh.comp measurable_snd)).const_mul c)).ite
      (measurableSet_lt (hh.comp measurable_snd) (hh.comp measurable_fst)) measurable_const
  have hKpos_int : Integrable Kpos (Q.prod Q) :=
    integrable_of_abs_le_const hKpos_meas (C := 4 * exp (|c| * M) * (|c| * M)) fun p ↦ by
      dsimp only [Kpos]; split_ifs
      · exact abs_exp_sub_mul_le (hM p.1) (hM p.2)
      · rw [abs_zero]; have hM0 : 0 ≤ M := (abs_nonneg (h p.1)).trans (hM p.1); positivity
  have hK_split (p : S × S) : K p = Kpos p + Kpos p.swap := by
    dsimp only [Kpos, Prod.swap]; rcases lt_trichotomy (h p.2) (h p.1) with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_right hlt.asymm, add_zero]
    · simp [K, heq]
    · rw [ite_eq_right hgt.asymm, ite_eq_left hgt, zero_add]; simp only [K]; ring
  have hKpos_swap : Integrable (fun p ↦ Kpos p.swap) (Q.prod Q) :=
    hswap_mp.integrable_comp_of_integrable hKpos_int
  have hdef_sum (p : S × S) :
      entropyDefect (g p.2) (g p.1) + entropyDefect (g p.1) (g p.2) = K p := by
    simp only [K, g, entropyDefect_apply, log_exp]; ring
  have h2ent : 2 * Q.entropy g ≤ 2 * ∫ p, Kpos p ∂(Q.prod Q) :=
    ((by linarith : 2 * Q.entropy g ≤ (∫ p, entropyDefect (g p.2) (g p.1) ∂(Q.prod Q)) +
      ∫ p, entropyDefect (g p.1) (g p.2) ∂(Q.prod Q)).trans_eq <|
      (integral_add hdef_int hdef_swap).symm.trans <|
      integral_congr_ae (.of_forall hdef_sum)).trans_eq <| by
      simp_rw [hK_split]; rw [integral_add hKpos_int hKpos_swap,
        integral_comp_mp hswap_mp hKpos_meas, two_mul]
  linarith

private noncomputable def updateKernel {n : ℕ} {S : Type*} (Z : (Fin n → S) → ℝ) (c : ℝ)
    (i : Fin n) (x : Fin n → S) (y' : S) : ℝ :=
  if Z (Function.update x i y') < Z x then
    (exp (c * Z x) - exp (c * Z (Function.update x i y'))) *
      (c * (Z x - Z (Function.update x i y'))) else 0

private lemma updateKernel_meas_bdd {n : ℕ} {S : Type*} [MeasurableSpace S]
    {Z : (Fin n → S) → ℝ} {M : ℝ} (hZ : Measurable Z) (hM : ∀ x, |Z x| ≤ M) (c : ℝ) (i : Fin n) :
    Measurable (fun q : (Fin n → S) × S ↦ updateKernel Z c i q.1 q.2) ∧
      ∀ x y', |updateKernel Z c i x y'| ≤ 4 * exp (|c| * M) * (|c| * M) := by
  have hZ1 : Measurable fun q : (Fin n → S) × S ↦ Z q.1 := hZ.comp measurable_fst
  have hZ2 : Measurable fun q : (Fin n → S) × S ↦ Z (Function.update q.1 i q.2) :=
    hZ.comp measurable_update'
  refine ⟨(((hZ1.const_mul c).exp.sub (hZ2.const_mul c).exp).mul
      ((hZ1.sub hZ2).const_mul c)).ite (measurableSet_lt hZ2 hZ1) measurable_const, fun x y' ↦ ?_⟩
  dsimp only [updateKernel]; split_ifs
  · exact abs_exp_sub_mul_le (hM x) (hM _)
  · rw [abs_zero]; have hM0 : 0 ≤ M := (abs_nonneg (Z x)).trans (hM x); positivity

private lemma entropy_exp_pi_le_sum_update {n : ℕ} {S : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    {Z : (Fin n → S) → ℝ} {M : ℝ} (hZ : Measurable Z) (hM : ∀ x, |Z x| ≤ M) (c : ℝ) :
    (Measure.pi P).entropy (fun x ↦ exp (c * Z x)) ≤
      ∑ i, ∫ x, ∫ y', updateKernel Z c i x y' ∂P i ∂Measure.pi P := by
  set ν : Measure (Fin n → S) := Measure.pi P
  refine (TauCeti.entropy_pi_le_sum_integral P (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (hZ.const_mul c).exp.aestronglyMeasurable
    (integrable_exp_mul_of_bdd ν hZ hM c).2).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
  have hK := updateKernel_meas_bdd hZ hM c i
  have hmean_int : Integrable (fun x ↦ ∫ y', updateKernel Z c i x y' ∂P i) ν :=
    (integrable_of_abs_le_const (ν := ν.prod (P i)) hK.1 fun q ↦ hK.2 q.1 q.2).integral_prod_left
  rw [← TauCeti.integral_integral_update_pi P i hmean_int]
  simp_rw [TauCeti.entropyAlong_def]
  refine integral_mono ((TauCeti.integrable_entropyAlong P
        (hZ.const_mul c).exp.aestronglyMeasurable
        (integrable_exp_mul_of_bdd ν hZ hM c).2 i).congr
      (.of_forall fun _ ↦ TauCeti.entropyAlong_def ..))
    (((TauCeti.measurePreserving_update_prod_pi P i).integrable_comp_of_integrable
      hmean_int).integral_prod_left) fun x ↦ ?_
  have hprod_int : Integrable (fun p : S × S ↦ updateKernel Z c i (Function.update x i p.1) p.2)
      ((P i).prod (P i)) := integrable_of_abs_le_const
    (hK.1.comp ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)) fun _ ↦ hK.2 _ _
  refine (entropy_exp_le_integral_prod_lt (P i) (h := fun y ↦ Z (Function.update x i y))
    (hZ.comp (measurable_update'.comp (measurable_const.prodMk measurable_id)))
    (fun _ ↦ hM _) c).trans_eq ?_
  rw [← integral_prod _ hprod_int]; exact integral_congr_ae (.of_forall fun _ ↦ by
    simp only [updateKernel, Function.update_idem])
end EntropyAndSelfBounding

/-! ### 5. Talagrand's Inequalities for Finite Function Classes on Product Measures -/

section TalagrandFinitePi
private lemma sup'_sub_update_le {n : ℕ} {S ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → S → ℝ} {j₀ : ι} (hj₀ : j₀ ∈ s) (x : Fin n → S) (i : Fin n) (y' : S)
    (hsup : (s.sup' hs fun k ↦ ∑ r, f k (x r)) = ∑ r, f j₀ (x r)) :
    (s.sup' hs fun k ↦ ∑ r, f k (x r)) -
      (s.sup' hs fun k ↦ ∑ r, f k (Function.update x i y' r)) ≤ |f j₀ (x i)| + |f j₀ y'| := by
  have h1 := Finset.le_sup' (fun k ↦ ∑ r, f k (Function.update x i y' r)) hj₀
  have h2 : ∑ r, f j₀ (x r) - ∑ r, f j₀ (Function.update x i y' r) = f j₀ (x i) - f j₀ y' := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]; · simp
    · intro k _ hki; simp [Function.update_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith [le_abs_self (f j₀ (x i)), neg_le_abs (f j₀ y')]

private lemma talagrand_entropy_master_finset_pi {n : ℕ} {S ι : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    {s : Finset ι} (hs : s.Nonempty) {f q : ι → S → ℝ} {a c Q : ℝ}
    (hf_meas : ∀ j ∈ s, Measurable (f j)) (hf_bdd : ∀ j ∈ s, ∀ y, |f j y| ≤ a)
    (hq_meas : ∀ j ∈ s, Measurable (q j)) (hQ : 0 < Q)
    (hq_nn : ∀ j ∈ s, ∀ y, 0 ≤ q j y) (hq_le : ∀ j ∈ s, ∀ y, q j y ≤ Q)
    (hpt : ∀ j ∈ s, ∀ (x : Fin n → S) (i : Fin n) (y' : S),
      (s.sup' hs fun k ↦ ∑ r, f k (x r)) = ∑ r, f j (x r) →
      (s.sup' hs fun k ↦ ∑ r, f k (Function.update x i y' r)) <
        (s.sup' hs fun k ↦ ∑ r, f k (x r)) →
      (exp (c * s.sup' hs fun k ↦ ∑ r, f k (x r)) -
          exp (c * s.sup' hs fun k ↦ ∑ r, f k (Function.update x i y' r))) *
        (c * ((s.sup' hs fun k ↦ ∑ r, f k (x r)) -
          s.sup' hs fun k ↦ ∑ r, f k (Function.update x i y' r))) ≤
        exp (c * s.sup' hs fun k ↦ ∑ r, f k (x r)) * (q j (x i) + q j y')) :
    (Measure.pi P).entropy (fun x ↦ exp (c * s.sup' hs fun j ↦ ∑ i, f j (x i))) ≤
      (2 * exp (2 * Q) + 2) * (∫ x, s.sup' hs (fun j ↦ ∑ i, q j (x i)) ∂Measure.pi P) *
        ∫ x, exp (c * s.sup' hs fun j ↦ ∑ i, f j (x i)) ∂Measure.pi P := by
  set ν : Measure (Fin n → S) := Measure.pi P
  set Z : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, f j (x i)
  set U : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, q j (x i)
  have hZ_mb := sup'_sum_meas_bdd (n := n) s hs hf_meas hf_bdd
  have hU_mb := sup'_sum_nn_meas_bdd (n := n) s hs hq_meas hq_nn hq_le
  have hU_int : Integrable U ν := integrable_of_abs_le_const hU_mb.1 hU_mb.2
  have hEU_nn : 0 ≤ ∫ x, U x ∂ν := integral_nonneg fun x ↦ sup'_sum_nonneg (g := q) s hs hq_nn x
  have hK_mb (i : Fin n) := updateKernel_meas_bdd hZ_mb.1 hZ_mb.2 c i
  have hK_int (i : Fin n) := (integrable_of_abs_le_const (ν := ν.prod (P i)) (hK_mb i).1
    fun p ↦ (hK_mb i).2 p.1 p.2).integral_prod_left
  have hexpZ_int := (integrable_exp_mul_of_bdd ν hZ_mb.1 hZ_mb.2 c).1
  have hexpZU_int : Integrable (fun x ↦ exp (c * Z x) * U x) ν :=
    integrable_of_abs_le_const ((hZ_mb.1.const_mul c).exp.mul hU_mb.1)
      (C := exp (|c| * (n * a)) * (n * Q)) fun x ↦ by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZ_mb.2 x) (abs_nonneg c))))
          (hU_mb.2 x) (abs_nonneg _) (exp_pos _).le
  have hent_le1 : ν.entropy (fun x ↦ exp (c * Z x)) ≤
      ∫ x, exp (c * Z x) * U x ∂ν + (∫ x', U x' ∂ν) * ∫ x, exp (c * Z x) ∂ν := by
    rw [← integral_const_mul, ← integral_add hexpZU_int (hexpZ_int.const_mul (∫ x', U x' ∂ν))]
    refine ((entropy_exp_pi_le_sum_update P hZ_mb.1 hZ_mb.2 c).trans_eq
      (integral_finsetSum _ fun i _ ↦ hK_int i).symm).trans <|
      integral_mono (integrable_finsetSum _ fun i _ ↦ hK_int i)
        (g := fun x ↦ exp (c * Z x) * U x + (∫ x', U x' ∂ν) * exp (c * Z x))
        (hexpZU_int.add (hexpZ_int.const_mul _)) fun x ↦ ?_
    obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ ∑ i, f j (x i)
    have hcoord (i : Fin n) : ∫ y', updateKernel Z c i x y' ∂P i ≤
        exp (c * Z x) * (q j₀ (x i) + ∫ y', q j₀ y' ∂P i) := by
      have hqi : Integrable (q j₀) (P i) := integrable_of_abs_le_const (ν := P i)
        (hq_meas j₀ hj₀) fun y ↦ by rw [abs_of_nonneg (hq_nn j₀ hj₀ y)]; exact hq_le j₀ hj₀ y
      have hKi : Integrable (fun y' ↦ updateKernel Z c i x y') (P i) :=
        integrable_of_abs_le_const (ν := P i) (hK_mb i).1.of_uncurry_left fun y' ↦ (hK_mb i).2 x y'
      refine (integral_mono hKi (g := fun y' ↦ exp (c * Z x) * (q j₀ (x i) + q j₀ y'))
        (((integrable_const (q j₀ (x i))).add hqi).const_mul (exp (c * Z x))) fun y' ↦ ?_).trans_eq
        (by rw [integral_const_mul, integral_add (integrable_const _) hqi, integral_const,
          probReal_univ, smul_eq_mul, one_mul])
      dsimp only [updateKernel]; split_ifs with hlt
      · exact hpt j₀ hj₀ x i y' hsup hlt
      · exact mul_nonneg (exp_pos _).le (add_nonneg (hq_nn j₀ hj₀ _) (hq_nn j₀ hj₀ _))
    have hU_mean : ∑ i, ∫ y', q j₀ y' ∂P i ≤ ∫ x', U x' ∂ν := by
      have hqi (i : Fin n) : Integrable (fun x' : Fin n → S ↦ q j₀ (x' i)) ν :=
        (measurePreserving_eval P i).integrable_comp_of_integrable
          (integrable_of_abs_le_const (hq_meas j₀ hj₀) fun y ↦ by
            rw [abs_of_nonneg (hq_nn j₀ hj₀ y)]; exact hq_le j₀ hj₀ y)
      rw [show ∑ i, ∫ y', q j₀ y' ∂P i = ∫ x', (∑ i, q j₀ (x' i)) ∂ν by
        rw [integral_finsetSum _ fun i _ ↦ hqi i]; exact Finset.sum_congr rfl fun i _ ↦
          (integral_comp_mp (measurePreserving_eval P i) (hq_meas j₀ hj₀)).symm]
      exact integral_mono (integrable_finsetSum _ fun i _ ↦ hqi i) hU_int fun x' ↦ by
        classical exact Finset.le_sup' (fun k ↦ ∑ i, q k (x' i)) hj₀
    exact ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_add_distrib])).trans <|
      (mul_le_mul_of_nonneg_left (add_le_add (by classical
        exact Finset.le_sup' (fun k ↦ ∑ i, q k (x i)) hj₀) hU_mean) (exp_pos _).le).trans_eq
        (by ring)
  have hdv := Measure.integral_mul_le_entropy_add_mul_log_integral_exp (μ := ν)
    (g := fun x ↦ exp (c * Z x)) (W := fun x ↦ 2 * U x) (ae_of_all _ fun _ ↦ (exp_pos _).le)
    hexpZ_int (integrable_exp_mul_of_bdd ν hZ_mb.1 hZ_mb.2 c).2
    (integrable_exp_mul_of_bdd ν hU_mb.1 hU_mb.2 2).1
    (by simpa only [mul_left_comm, mul_comm (2 * U _)] using hexpZU_int.const_mul 2)
  rw [show ∫ x, (2 * U x) * exp (c * Z x) ∂ν = 2 * ∫ x, exp (c * Z x) * U x ∂ν by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)] at hdv
  have hsb2 : log (∫ x, exp (2 * U x) ∂ν) ≤ 2 * exp (2 * Q) * ∫ x, U x ∂ν :=
    (selfBounding_log_mgf_le P hs hq_meas hQ hq_nn hq_le (by norm_num)).trans <|
      mul_le_mul_of_nonneg_right (by
        rw [show (exp (Q * 2) - 1) / Q = 2 * ((exp (2 * Q) - 1) / (2 * Q)) by
          rw [mul_comm Q 2]; field_simp]
        exact mul_le_mul_of_nonneg_left (exp_sub_one_div_le_exp (by positivity)) zero_le_two) hEU_nn
  change ν.entropy (fun x ↦ exp (c * Z x)) ≤
    (2 * exp (2 * Q) + 2) * (∫ x, U x ∂ν) * ∫ x, exp (c * Z x) ∂ν
  linarith [mul_le_mul_of_nonneg_left hsb2
    (integral_nonneg (μ := ν) fun x ↦ (exp_pos (c * Z x)).le)]

/-- Finite-class product-space upper-tail Talagrand Bennett inequality. -/
theorem talagrand_upper_bennett_finset_pi {n : ℕ} {S ι : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → S → ℝ} {a t : ℝ}
    (hf_meas : ∀ j ∈ s, Measurable (f j)) (ha : 0 < a) (hf_bdd : ∀ j ∈ s, ∀ y, |f j y| ≤ a)
    (hV : 0 < ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, s.sup' hs (fun j ↦ ∑ i, f j (y i)) ∂Measure.pi P + t ≤
      s.sup' hs fun j ↦ ∑ i, f j (x i)} ≤ exp (-(1 / 64) * (t / a) *
        log (1 + t * a / ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, mul_zero, zero_mul, exp_zero]; exact measureReal_le_one
  set ν : Measure (Fin n → S) := Measure.pi P
  set Z : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, f j (x i)
  set V : ℝ := ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂ν
  have hZ_mb := sup'_sum_meas_bdd (n := n) s hs hf_meas hf_bdd
  have hW_mb := sup'_sum_nn_meas_bdd (n := n) s hs (fun j hj ↦ (hf_meas j hj).pow_const 2)
    (fun _ _ _ ↦ sq_nonneg _) (fun j hj y ↦ sq_le_sq_of_abs_le (hf_bdd j hj y))
  have hent (u : ℝ) (hu : 0 < u) : ν.entropy (fun x ↦ exp (u * Z x)) ≤
      8 * u ^ 2 * exp (4 * a * u) * V * ∫ x, exp (u * Z x) ∂ν := by
    let q : ι → S → ℝ := fun j y ↦ phiNeg (2 * u * |f j y|)
    have hqm (j : ι) (hj : j ∈ s) : Measurable (q j) :=
      measurable_phiNeg.comp ((continuous_abs.measurable.comp (hf_meas j hj)).const_mul (2 * u))
    have hqle (j : ι) (hj : j ∈ s) (y : S) : q j y ≤ phiNeg (2 * a * u) :=
      phiNeg_mono (by positivity) (by nlinarith [hf_bdd j hj y])
    have hm := talagrand_entropy_master_finset_pi P hs hf_meas hf_bdd hqm
      (phiNeg_pos (by positivity)) (fun _ _ _ ↦ phiNeg_nonneg _) hqle fun j hj x i y' hsup hlt ↦ by
        set Δ := Z x - Z (Function.update x i y'); have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
        have hΔ_le := sup'_sub_update_le hs hj x i y' hsup
        rw [show (exp (u * Z x) - exp (u * Z (Function.update x i y'))) * (u * Δ) =
          exp (u * Z x) * ((u * Δ) * (1 - exp (-(u * Δ)))) by
            rw [show exp (u * Z (Function.update x i y')) = exp (u * Z x) * exp (-(u * Δ)) by
              rw [← exp_add]; congr 1; dsimp only [Δ]; ring]; ring]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have h3 := convexOn_phiNeg.2 (mem_univ (2 * u * |f j (x i)|)) (mem_univ (2 * u * |f j y'|))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul, show 1 / 2 * (2 * u * |f j (x i)|) + 1 / 2 * (2 * u * |f j y'|) =
          u * (|f j (x i)| + |f j y'|) by ring] at h3
        dsimp only [q]; linarith [phiNeg_mono (show 0 ≤ u * Δ by positivity)
            (show u * Δ ≤ u * (|f j (x i)| + |f j y'|) by nlinarith),
          mul_one_sub_exp_neg_le_two_phiNeg (show 0 ≤ u * Δ by positivity)]
    have hU_mb := sup'_sum_nn_meas_bdd (n := n) s hs hqm (fun _ _ _ ↦ phiNeg_nonneg _) hqle
    have hEU_le : ∫ x, s.sup' hs (fun j ↦ ∑ i, q j (x i)) ∂ν ≤ 2 * u ^ 2 * V := by
      rw [← integral_const_mul]; refine integral_mono (integrable_of_abs_le_const hU_mb.1 hU_mb.2)
        ((integrable_of_abs_le_const hW_mb.1 hW_mb.2).const_mul _) fun x ↦
        (Finset.sup'_le_iff hs _).mpr fun j hj ↦ ?_
      have hqsq (y : S) : q j y ≤ 2 * u ^ 2 * (f j y) ^ 2 := by
        have h1 := phiNeg_le_half_sq (show 0 ≤ 2 * u * |f j y| by positivity)
        rw [mul_pow, sq_abs] at h1; linarith
      exact ((Finset.sum_le_sum fun i _ ↦ hqsq (x i)).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ∑ i, (f k (x i)) ^ 2) hj)
          (by positivity))
    have hEU_nn : 0 ≤ ∫ x, s.sup' hs (fun j ↦ ∑ i, q j (x i)) ∂ν :=
      integral_nonneg fun x ↦ sup'_sum_nonneg (g := q) s hs (fun _ _ _ ↦ phiNeg_nonneg _) x
    have h2Q : 2 * exp (2 * phiNeg (2 * a * u)) + 2 ≤ 4 * exp (4 * a * u) := by
      linarith [exp_le_exp.mpr (show 2 * phiNeg (2 * a * u) ≤ 4 * a * u by
        linarith [phiNeg_le_self (show 0 ≤ 2 * a * u by positivity)]),
        one_le_exp (show 0 ≤ 4 * a * u by positivity)]
    exact hm.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul h2Q hEU_le hEU_nn (by positivity)).trans_eq (by ring))
      (integral_nonneg fun _ ↦ (exp_pos _).le))
  set w : ℝ := t * a / (4 * V); have hw : 0 < w := by positivity
  set lam : ℝ := log (1 + w) / (8 * a)
  have hlam : 0 < lam := div_pos (log_pos (by linarith)) (by positivity)
  have hherbst := herbst_of_entropy_le (μ := ν) hZ_mb.1 hZ_mb.2 hlam
    (F := fun u ↦ (2 * V / a) * exp (4 * a * u)) (F' := fun u ↦ 8 * V * exp (4 * a * u))
    (by fun_prop) (fun u _ ↦
      ((((hasDerivAt_id u).const_mul (4 * a)).exp).const_mul (2 * V / a)).congr_deriv
        (by simp only [id_eq]; field_simp [ha.ne']; ring))
    (fun u hu ↦ (hent u hu.1).trans_eq (by ring))
  simp only [mul_zero, exp_zero] at hherbst
  have hmgf : log (∫ x, exp (lam * Z x) ∂ν) ≤
      lam * ∫ x, Z x ∂ν + V / (2 * a ^ 2) * bennettPhi (8 * a * lam) := by
    have hm := mul_exp_sub_one_le_bennettPhi_two (show 0 ≤ 4 * a * lam by positivity)
    rw [show 2 * (4 * a * lam) = 8 * a * lam by ring] at hm
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ V / (2 * a ^ 2) by positivity),
      show lam * ((2 * V / a) * exp (4 * a * lam) - (2 * V / a) * 1) =
        V / (2 * a ^ 2) * ((4 * a * lam) * (exp (4 * a * lam) - 1)) by field_simp [ha.ne']; ring]
  refine (measureReal_ge_le_of_log_mgf hZ_mb.1 hZ_mb.2 hlam hmgf).trans (exp_le_exp.mpr ?_)
  have h8 : 8 * a * lam = log (1 + w) := mul_div_cancel₀ _ (by positivity)
  rw [show V / (2 * a ^ 2) * bennettPhi (8 * a * lam) - lam * t =
      -(V / (2 * a ^ 2)) * (log (1 + w) * w - bennettPhi (log (1 + w))) by
      rw [show lam * t = (8 * a * lam) * t / (8 * a) by field_simp [ha.ne'], h8]
      dsimp only [w]; field_simp [ha.ne', hV.ne']; ring,
    mul_sub_bennettPhi_log_one_add (by linarith : (-1 : ℝ) < w)]
  linarith [show V / (2 * a ^ 2) * (w * log (1 + w) / 2) = t / (16 * a) * log (1 + w) by
      dsimp only [w]; field_simp [ha.ne', hV.ne']; ring,
    mul_le_mul_of_nonneg_left (half_mul_log_one_add_le_bennettRate hw.le)
      (show 0 ≤ V / (2 * a ^ 2) by positivity),
    mul_le_mul_of_nonneg_left ((show w = (t * a / V) / 4 by dsimp only [w]; ring) ▸
      log_one_add_div_four_ge (show 0 ≤ t * a / V by positivity))
      (show 0 ≤ t / (16 * a) by positivity),
    show t / (16 * a) * (log (1 + t * a / V) / 4) = 1 / 64 * (t / a) * log (1 + t * a / V) by ring]

/-- Finite-class product-space lower-tail Talagrand Bernstein inequality. -/
theorem talagrand_lower_bernstein_finset_pi {n : ℕ} {S ι : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → S → ℝ} {a t : ℝ}
    (hf_meas : ∀ j ∈ s, Measurable (f j)) (ha : 0 < a) (hf_bdd : ∀ j ∈ s, ∀ y, |f j y| ≤ a)
    (ht : 0 ≤ t) :
    (Measure.pi P).real {x | s.sup' hs (fun j ↦ ∑ i, f j (x i)) ≤
      ∫ y, s.sup' hs (fun j ↦ ∑ i, f j (y i)) ∂Measure.pi P - t} ≤ exp (-(1 / 128) *
        (t ^ 2 / (∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P + a * t))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
      exp_zero]; exact measureReal_le_one
  set ν : Measure (Fin n → S) := Measure.pi P
  set Z : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, f j (x i)
  set V : ℝ := ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂ν
  have hV_nn : 0 ≤ V := integral_nonneg fun x ↦
    sup'_sum_nonneg (g := fun j y ↦ (f j y) ^ 2) s hs (fun _ _ _ ↦ sq_nonneg _) x
  have hZ_mb := sup'_sum_meas_bdd (n := n) s hs hf_meas hf_bdd
  have hZ_neg_bdd (x : Fin n → S) : |(-Z) x| ≤ n * a := by
    rw [Pi.neg_apply, abs_neg]; exact hZ_mb.2 x
  have hexp_quarter : exp (1 / 4 : ℝ) ≤ 2 := by
    have h2 : exp (1 / 4 : ℝ) * exp (-(1 / 4 : ℝ)) = 1 := by rw [← exp_add]; norm_num
    nlinarith [add_one_le_exp (-(1 / 4 : ℝ)), exp_pos (1 / 4 : ℝ)]
  have hent (u : ℝ) (hu_pos : 0 < u) (hu_le : u ≤ 1 / (8 * a)) :
      ν.entropy (fun x ↦ exp (u * (-Z) x)) ≤ 32 * u ^ 2 * V * ∫ x, exp (u * (-Z) x) ∂ν := by
    rw [show (fun x ↦ exp (u * (-Z) x)) = fun x ↦ exp ((-u) * Z x) from
      funext fun x ↦ by simp only [Pi.neg_apply]; ring_nf]
    let q : ι → S → ℝ := fun j y ↦ 4 * u ^ 2 * (f j y) ^ 2
    have hqm (j : ι) (hj : j ∈ s) : Measurable (q j) := ((hf_meas j hj).pow_const 2).const_mul _
    have hqle (j : ι) (hj : j ∈ s) (y : S) : q j y ≤ 4 * u ^ 2 * a ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le (hf_bdd j hj y)) (by positivity)
    have hm := talagrand_entropy_master_finset_pi P hs hf_meas hf_bdd hqm
      (by positivity) (fun _ _ _ ↦ by positivity) hqle fun j hj x i y' hsup hlt ↦ by
        set Δ := Z x - Z (Function.update x i y'); have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
        have hΔ_le := sup'_sub_update_le hs hj x i y' hsup
        have huΔ_le : u * Δ ≤ 1 / 4 := by
          have := mul_le_mul hu_le (show Δ ≤ 2 * a by linarith [hf_bdd j hj (x i), hf_bdd j hj y'])
            hΔ_pos.le (by positivity)
          linarith [show (1 / (8 * a)) * (2 * a) = 1 / 4 by field_simp [ha.ne']; ring]
        rw [show (exp ((-u) * Z x) - exp ((-u) * Z (Function.update x i y'))) * ((-u) * Δ) =
          exp ((-u) * Z x) * ((exp (u * Δ) - 1) * (u * Δ)) by
            rw [show exp ((-u) * Z (Function.update x i y')) = exp ((-u) * Z x) * exp (u * Δ) by
              rw [← exp_add]; congr 1; dsimp only [Δ]; ring]; ring]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have hexp_s : exp (u * Δ) - 1 ≤ 2 * (u * Δ) := by
          linarith [(div_le_iff₀ (show 0 < u * Δ by positivity)).mp
            ((exp_sub_one_div_le_exp (by positivity)).trans
              ((exp_le_exp.mpr huΔ_le).trans hexp_quarter))]
        have hΔsq : Δ ^ 2 ≤ 2 * ((f j (x i)) ^ 2 + (f j y') ^ 2) := by
          nlinarith [pow_le_pow_left₀ hΔ_pos.le hΔ_le 2,
            sq_nonneg (|f j (x i)| - |f j y'|), sq_abs (f j (x i)), sq_abs (f j y')]
        dsimp only [q]; nlinarith [mul_le_mul_of_nonneg_right hexp_s (show 0 ≤ u * Δ by positivity)]
    have hU_eq : ∫ x, s.sup' hs (fun j ↦ ∑ i, q j (x i)) ∂ν = 4 * u ^ 2 * V := by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ le_antisymm
        ((Finset.sup'_le_iff hs _).mpr fun j hj ↦ ?_) ?_)
      · rw [show ∑ i, q j (x i) = 4 * u ^ 2 * ∑ i, (f j (x i)) ^ 2 by rw [← Finset.mul_sum]]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ∑ i, (f k (x i)) ^ 2) hj)
          (by positivity)
      · obtain ⟨j₀, hj₀, hsup⟩ := s.exists_mem_eq_sup' hs fun j ↦ ∑ i, (f j (x i)) ^ 2
        dsimp only; rw [hsup, Finset.mul_sum]; exact Finset.le_sup' (fun k ↦ ∑ i, q k (x i)) hj₀
    rw [hU_eq] at hm
    have h2Q : 2 * (4 * u ^ 2 * a ^ 2) ≤ 1 / 4 := by
      have h1 := (mul_le_mul_of_nonneg_left hu_le ha.le).trans_eq
        (by field_simp [ha.ne'] : a * (1 / (8 * a)) = 1 / 8)
      nlinarith [show 0 ≤ a * u by positivity]
    refine hm.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ (exp_pos _).le))
    nlinarith [(exp_le_exp.mpr h2Q).trans hexp_quarter, show 0 ≤ 4 * u ^ 2 * V by positivity]
  set D : ℝ := 64 * V + 8 * a * t; have hD : 0 < D := by positivity
  set lam : ℝ := t / D; have hlam_pos : 0 < lam := div_pos ht_pos hD
  have hlam_le : lam ≤ 1 / (8 * a) := by
    rw [div_le_div_iff₀ hD (by positivity)]; dsimp only [D]; nlinarith
  have hherbst := herbst_of_entropy_le (μ := ν) hZ_mb.1.neg hZ_neg_bdd hlam_pos
    (F := fun u ↦ 32 * V * u) (F' := fun _ ↦ 32 * V) (by fun_prop)
    (fun u _ ↦ ((hasDerivAt_id u).const_mul (32 * V)).congr_deriv (by ring))
    (fun u hu ↦ (hent u hu.1 (hu.2.trans hlam_le)).trans_eq (by ring))
  simp only [mul_zero, sub_zero] at hherbst
  have hmgf : log (∫ x, exp (lam * (-Z) x) ∂ν) ≤ lam * ∫ x, (-Z) x ∂ν + 32 * V * lam ^ 2 := by
    linarith [show lam * (∫ x, (-Z) x ∂ν + 32 * V * lam) =
      lam * ∫ x, (-Z) x ∂ν + 32 * V * lam ^ 2 by ring]
  rw [show {x | Z x ≤ ∫ y, Z y ∂ν - t} = {x | ∫ y, (-Z) y ∂ν + t ≤ (-Z) x} by
    ext x; simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg]
    constructor <;> intro h <;> linarith]
  refine (measureReal_ge_le_of_log_mgf hZ_mb.1.neg hZ_neg_bdd hlam_pos hmgf).trans
    (exp_le_exp.mpr ?_)
  have hVa : 0 < V + a * t := by positivity
  rw [show -(1 / 128) * (t ^ 2 / (V + a * t)) = -(t ^ 2 / (128 * (V + a * t))) by
      field_simp [hVa.ne'],
    show 32 * V * lam ^ 2 - lam * t = -(t ^ 2 * (32 * V + 8 * a * t) / D ^ 2) by
      dsimp only [lam, D]; field_simp [hD.ne']; ring,
    neg_le_neg_iff, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hD)]
  dsimp only [D]; exact (mul_le_mul_of_nonneg_left
    (show (64 * V + 8 * a * t) ^ 2 ≤ (32 * V + 8 * a * t) * (128 * (V + a * t)) by
      nlinarith [sq_nonneg V, sq_nonneg (a * t), show 0 ≤ V * (a * t) by positivity])
    (sq_nonneg t)).trans_eq' (by ring) |>.trans_eq (by ring)

/-- Finite-class product-space lower-tail Talagrand Bennett inequality. -/
theorem talagrand_lower_bennett_finset_pi {n : ℕ} {S ι : Type*} [MeasurableSpace S]
    (P : Fin n → Measure S) [∀ i, IsProbabilityMeasure (P i)]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → S → ℝ} {a t : ℝ}
    (hf_meas : ∀ j ∈ s, Measurable (f j)) (ha : 0 < a) (hf_bdd : ∀ j ∈ s, ∀ y, |f j y| ≤ a)
    (hV : 0 < ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | s.sup' hs (fun j ↦ ∑ i, f j (x i)) ≤
      ∫ y, s.sup' hs (fun j ↦ ∑ i, f j (y i)) ∂Measure.pi P - t} ≤ 2 * exp (-(1 / 10368) * (t / a) *
        log (1 + t * a / ∫ x, s.sup' hs (fun j ↦ ∑ i, (f j (x i)) ^ 2) ∂Measure.pi P)) := by
  set ν : Measure (Fin n → S) := Measure.pi P
  set Z : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, f j (x i)
  set W : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, (f j (x i)) ^ 2
  set V : ℝ := ∫ x, W x ∂ν; set u : ℝ := t * a / V
  by_cases hu80 : u ≤ 80
  · have hbern := talagrand_lower_bernstein_finset_pi P hs hf_meas ha hf_bdd ht
    have hlog_le : log (1 + u) ≤ u := by
      linarith [log_le_sub_one_of_pos (show 0 < 1 + u by positivity)]
    have h1 : (t / a) * log (1 + u) ≤ t ^ 2 / V :=
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq
        (by dsimp only [u]; field_simp [ha.ne', hV.ne'])
    have h2 := div_le_div_of_nonneg_left (sq_nonneg t) (show 0 < V + a * t by positivity)
      (show V + a * t ≤ 81 * V by
        have : a * t = V * u := by dsimp only [u]; field_simp [hV.ne']
        nlinarith)
    have he := exp_le_exp.mpr (show -(1 / 128) * (t ^ 2 / (V + a * t)) ≤
        -(1 / 10368) * (t / a) * log (1 + u) by
      linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 10368),
        show (1 / 10368 : ℝ) * (t ^ 2 / V) = (1 / 128) * (t ^ 2 / (81 * V)) by ring,
        mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 128)])
    linarith [hbern.trans he, exp_pos (-(1 / 10368) * (t / a) * log (1 + u))]
  · push Not at hu80
    have ht_pos : 0 < t := by
      by_contra hle; push Not at hle; simp [u, le_antisymm hle ht] at hu80; linarith
    have hlog_pos : 0 < log (1 + u) := log_pos (by linarith)
    obtain ⟨h4log, hqlog⟩ := four_mul_log_and_quarter_log_of_gt hu80
    set τ : ℝ := a / log (1 + u); have hτ_pos : 0 < τ := div_pos ha hlog_pos
    let g : ι → S → ℝ := fun j y ↦ if |f j y| ≤ τ then f j y else 0
    let h : ι → S → ℝ := fun j y ↦ if |f j y| ≤ τ then 0 else |f j y|
    have hfa (j : ι) (hj : j ∈ s) : Measurable fun y ↦ |f j y| :=
      continuous_abs.measurable.comp (hf_meas j hj)
    have hg_m (j : ι) (hj : j ∈ s) : Measurable (g j) :=
      (hf_meas j hj).ite (measurableSet_le (hfa j hj) measurable_const) measurable_const
    have hh_m (j : ι) (hj : j ∈ s) : Measurable (h j) :=
      measurable_const.ite (measurableSet_le (hfa j hj) measurable_const) (hfa j hj)
    have hg_bdd (j : ι) (y : S) : |g j y| ≤ τ := by
      dsimp only [g]; split_ifs with hle; exacts [hle, by rw [abs_zero]; exact hτ_pos.le]
    have hh_nn (j : ι) (y : S) : 0 ≤ h j y := by
      dsimp only [h]; split_ifs; exacts [le_rfl, abs_nonneg _]
    have hh_le (j : ι) (hj : j ∈ s) (y : S) : h j y ≤ a := by
      dsimp only [h]; split_ifs; exacts [ha.le, hf_bdd j hj y]
    set Zg : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, g j (x i)
    set H : (Fin n → S) → ℝ := fun x ↦ s.sup' hs fun j ↦ ∑ i, h j (x i)
    have hZ_mb := sup'_sum_meas_bdd (n := n) s hs hf_meas hf_bdd
    have hZg_mb := sup'_sum_meas_bdd (n := n) s hs hg_m (fun j _ y ↦ hg_bdd j y)
    have hH_mb := sup'_sum_nn_meas_bdd (n := n) s hs hh_m (fun j _ y ↦ hh_nn j y) hh_le
    have hW_mb := sup'_sum_nn_meas_bdd (n := n) s hs (fun j hj ↦ (hf_meas j hj).pow_const 2)
      (fun _ _ _ ↦ sq_nonneg _) (fun j hj y ↦ sq_le_sq_of_abs_le (hf_bdd j hj y))
    have hsup_le (p q : ι → S → ℝ) (hpq : ∀ j y, |p j y - q j y| ≤ h j y) (x : Fin n → S) :
        (s.sup' hs fun j ↦ ∑ i, p j (x i)) ≤ (s.sup' hs fun j ↦ ∑ i, q j (x i)) + H x :=
      (Finset.sup'_le_iff hs _).mpr fun j hj ↦ by
        have h1 : ∑ i, p j (x i) - ∑ i, q j (x i) ≤ ∑ i, h j (x i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hpq j (x i))
        linarith [Finset.le_sup' (fun k ↦ ∑ i, q k (x i)) hj,
          Finset.le_sup' (fun k ↦ ∑ i, h k (x i)) hj]
    have hfg (j : ι) (y : S) : |f j y - g j y| = h j y := by dsimp only [g, h]; split_ifs <;> simp
    have hmean_Z : ∫ x, Z x ∂ν ≤ ∫ x, Zg x ∂ν + ∫ x, H x ∂ν :=
      (integral_mono (integrable_of_abs_le_const hZ_mb.1 hZ_mb.2)
        ((integrable_of_abs_le_const hZg_mb.1 hZg_mb.2).add
          (integrable_of_abs_le_const hH_mb.1 hH_mb.2))
        fun x ↦ hsup_le f g (fun j y ↦ (hfg j y).le) x).trans_eq
        (integral_add (integrable_of_abs_le_const hZg_mb.1 hZg_mb.2)
          (integrable_of_abs_le_const hH_mb.1 hH_mb.2))
    have hmean_H : ∫ x, H x ∂ν ≤ V / τ := by
      rw [show V / τ = ∫ x, W x / τ ∂ν by rw [integral_div]]
      refine integral_mono (integrable_of_abs_le_const hH_mb.1 hH_mb.2)
        ((integrable_of_abs_le_const hW_mb.1 hW_mb.2).div_const τ) fun x ↦
        (Finset.sup'_le_iff hs _).mpr fun j hj ↦ ?_
      have hh_sq (y : S) : h j y ≤ (f j y) ^ 2 / τ := by
        dsimp only [h]; split_ifs with hle; · positivity
        push Not at hle; rw [le_div_iff₀ hτ_pos, ← sq_abs]; nlinarith [abs_nonneg (f j y)]
      exact ((Finset.sum_le_sum fun i _ ↦ hh_sq (x i)).trans_eq (Finset.sum_div ..).symm).trans
        (div_le_div_of_nonneg_right (Finset.le_sup' (fun k ↦ ∑ i, (f k (x i)) ^ 2) hj) hτ_pos.le)
    have hVτ_le : V / τ ≤ t / 4 := by
      rw [show V / τ = V * log (1 + u) / a by dsimp only [τ]; field_simp [ha.ne', hlog_pos.ne'],
        div_le_iff₀ ha]
      have htu : t * a = V * u := by dsimp only [u]; field_simp [hV.ne']
      nlinarith
    have hsub : {x | Z x ≤ ∫ y, Z y ∂ν - t} ⊆
        {x | Zg x ≤ ∫ y, Zg y ∂ν - t / 4} ∪ {x | ∫ y, H y ∂ν + t / 4 ≤ H x} := by
      intro x hx; simp only [mem_union, mem_ofPred_eq] at hx ⊢; by_contra hnot; push Not at hnot
      linarith [hsup_le g f (fun j y ↦ by rw [abs_sub_comm, hfg]) x, hmean_Z, hmean_H, hVτ_le]
    have hpos_prod : 0 ≤ (t / a) * log (1 + u) := by positivity
    have hterm1 : ν.real {x | Zg x ≤ ∫ y, Zg y ∂ν - t / 4} ≤
        exp (-(1 / 10368) * (t / a) * log (1 + u)) := by
      refine (talagrand_lower_bernstein_finset_pi P hs hg_m hτ_pos (fun j _ y ↦ hg_bdd j y)
        (by positivity)).trans (exp_le_exp.mpr ?_)
      have hWg_mb := sup'_sum_nn_meas_bdd (n := n) s hs (fun j hj ↦ (hg_m j hj).pow_const 2)
        (fun _ _ _ ↦ sq_nonneg _) (fun j _ y ↦ sq_le_sq_of_abs_le (hg_bdd j y))
      have hVg_le : ∫ x, s.sup' hs (fun j ↦ ∑ i, (g j (x i)) ^ 2) ∂ν ≤ V :=
        integral_mono (integrable_of_abs_le_const hWg_mb.1 hWg_mb.2)
          (integrable_of_abs_le_const hW_mb.1 hW_mb.2) fun x ↦ (Finset.sup'_le_iff hs _).mpr
          fun j hj ↦ (Finset.sum_le_sum fun i _ ↦ by
            dsimp only [g]; split_ifs; exacts [le_rfl, by simp [sq_nonneg]]).trans
              (Finset.le_sup' (fun k ↦ ∑ i, (f k (x i)) ^ 2) hj)
      set Vg := ∫ x, s.sup' hs (fun j ↦ ∑ i, (g j (x i)) ^ 2) ∂ν
      have hVg_nn : 0 ≤ Vg := integral_nonneg fun x ↦
        sup'_sum_nonneg (g := fun j y ↦ (g j y) ^ 2) s hs (fun _ _ _ ↦ sq_nonneg _) x
      have hquot : (1 / 8) * (t / a) * log (1 + u) ≤ (t / 4) ^ 2 / (Vg + τ * (t / 4)) :=
        calc (1 / 8) * (t / a) * log (1 + u) = (t / 4) ^ 2 / (τ * t / 2) := by
              dsimp only [τ]; field_simp [ha.ne', hlog_pos.ne', ht_pos.ne']; ring
          _ ≤ (t / 4) ^ 2 / (Vg + τ * (t / 4)) := div_le_div_of_nonneg_left (sq_nonneg _)
              (by positivity) (by linarith [(div_le_iff₀ hτ_pos).mp hVτ_le])
      linarith
    have hterm2 : ν.real {x | ∫ y, H y ∂ν + t / 4 ≤ H x} ≤
        exp (-(1 / 10368) * (t / a) * log (1 + u)) := by
      refine (selfBounding_tail_le P hs hh_m ha (fun j _ y ↦ hh_nn j y) hh_le
        (div_pos hV hτ_pos) hmean_H (by positivity)).trans (exp_le_exp.mpr ?_)
      rw [show (t / 4) / (V / τ) = u / (4 * log (1 + u)) by
            dsimp only [τ, u]; field_simp [ha.ne', hV.ne', hlog_pos.ne'],
        show (t / 4) / (2 * a) = t / (8 * a) by ring]
      linarith [mul_le_mul_of_nonneg_left hqlog (show 0 ≤ t / (8 * a) by positivity),
        show t / (8 * a) * (log (1 + u) / 4) = 1 / 32 * (t / a) * log (1 + u) by ring]
    linarith [(measureReal_mono (μ := ν) hsub).trans (measureReal_union_le _ _)]
end TalagrandFinitePi

end ProbabilityTheory
