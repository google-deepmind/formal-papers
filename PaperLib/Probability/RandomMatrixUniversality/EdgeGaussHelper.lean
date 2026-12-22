module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLindebergCore

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Analytic Resolvent-Bridge and 1-Step Killing Helpers for Edge Gaussian Comparison

Under standard Lean axioms, analytical helpers supporting `EdgeGaussCompare`:

1. `norm_integral_le_of_good_bad` and `abs_integral_le_of_good_bad`: good/bad event split for
   Bochner integrals over probability spaces.
2. `im_resolventTransform_semicircleReal_le_two_sqrt_add`, `rankTwo_resolvent_stability_all`,
   and `localLaw_vertical_perturb_bounds`: edge semicircle imaginary-part bound near `2`, global
   rank-2 resolvent stability, and vertical extension from `η₁` to `η₂` under rank-2 updates.
3. `edgeGauss_integrable_pow_of_ae_abs_le`, `good_event_compl_le`, `good_pert_two_coord`,
   `integrable_q1_mul_green`, and `norm_integral_deriv_edgeCutoff_mul_green_le`: 1-step
   resolvent/cumulant killing helpers for `E[q'(X) G_{ij}]`.
-/

public section
noncomputable section

open Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped BigOperators ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

private local instance matrixComplexNormedAlgebraReal (N : ℕ) :
    NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Good/bad event integral split -/

section GoodBadSplit

/-- Good/bad event split for Bochner integrals over a probability space. -/
theorem norm_integral_le_of_good_bad {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure α} [IsProbabilityMeasure P] {Good : Set α} {f : α → E}
    {Cg Cb p_bad : ℝ} (hCg : 0 ≤ Cg) (hCb : 0 ≤ Cb) (hbad : P.real Goodᶜ ≤ p_bad)
    (hg : ∀ x ∈ Good, ‖f x‖ ≤ Cg) (hb : ∀ x, ‖f x‖ ≤ Cb) :
    ‖∫ x, f x ∂P‖ ≤ Cg + Cb * p_bad := by
  let dom : α → ℝ := fun x ↦ Cg + (toMeasurable P Goodᶜ).indicator (fun _ ↦ Cb) x
  have hdom_int : Integrable dom P :=
    (integrable_const Cg).add
      ((integrable_const Cb).indicator (measurableSet_toMeasurable P Goodᶜ))
  have hpt (x : α) : ‖f x‖ ≤ dom x := by
    dsimp only [dom]; by_cases hx : x ∈ Good
    · linarith [hg x hx, Set.indicator_nonneg (s := toMeasurable P Goodᶜ)
        (f := fun _ ↦ Cb) (fun _ _ ↦ hCb) x]
    · rw [Set.indicator_of_mem (subset_toMeasurable P Goodᶜ hx)]; linarith [hb x]
  refine (norm_integral_le_of_norm_le hdom_int (.of_forall hpt)).trans ?_
  dsimp only [dom]
  rw [integral_add (integrable_const Cg)
      ((integrable_const Cb).indicator (measurableSet_toMeasurable P Goodᶜ)),
    integral_const, probReal_univ, one_smul,
    integral_indicator_const Cb (measurableSet_toMeasurable P Goodᶜ), smul_eq_mul,
    Measure.real_def, measure_toMeasurable, ← Measure.real_def]
  nlinarith

/-- Real absolute-value specialization of `norm_integral_le_of_good_bad`. -/
theorem abs_integral_le_of_good_bad {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {Good : Set α} {f : α → ℝ} {Cg Cb p_bad : ℝ}
    (hCg : 0 ≤ Cg) (hCb : 0 ≤ Cb) (hbad : P.real Goodᶜ ≤ p_bad)
    (hg : ∀ x ∈ Good, |f x| ≤ Cg) (hb : ∀ x, |f x| ≤ Cb) :
    |∫ x, f x ∂P| ≤ Cg + Cb * p_bad := by
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_of_good_bad (E := ℝ) hCg hCb hbad hg hb

end GoodBadSplit

/-! ### 2. Semicircle edge bound, global rank-2 stability, and vertical perturbation bridge -/

section ResolventBridge

/-- **Semicircle edge bound on both sides of `2`**: for `|E - 2| ≤ κ`, `0 ≤ κ ≤ 1`,
`0 < η ≤ 1`, `Im m_sc(E + i η) ≤ 2 * √(κ + η)`. -/
theorem im_resolventTransform_semicircleReal_le_two_sqrt_add {E κ η : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hE : |E - 2| ≤ κ) (hη : 0 < η) (hη1 : η ≤ 1) :
    (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im ≤
      2 * Real.sqrt (κ + η) := by
  set z : ℂ := ⟨E, η⟩; set m := resolventTransform (semicircleReal 0 1) z
  set w : ℂ := 2 * m + z
  have hsq : w ^ 2 = z ^ 2 - 4 := by
    linear_combination
      4 * resolventTransform_semicircleReal_sq_add_mul_add_one (z := z) hη
  have hw_norm : ‖w‖ ^ 2 ≤ 6 * (κ + η) := by
    have h1 : ‖w‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
      rw [← norm_pow, hsq, show z ^ 2 - 4 = (z - 2) * (z + 2) by ring, norm_mul]
    have hz1 : ‖z - 2‖ ≤ κ + η := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      have hre : |(z - 2).re| ≤ κ := by simpa [z] using hE
      have him : |(z - 2).im| = η := by simp [z, abs_of_pos hη]
      linarith)
    have hz2 : ‖z + 2‖ ≤ 6 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      have hre : |(z + 2).re| ≤ 5 := by
        obtain ⟨hlo, hhi⟩ := abs_le.mp hE
        simp only [Complex.add_re, Complex.re_ofNat, z, abs_le]; constructor <;> linarith
      have him : |(z + 2).im| ≤ 1 := by simp [z, abs_of_pos hη, hη1]
      linarith)
    rw [h1]; nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
  have h2m : 2 * m.im ≤ ‖w‖ :=
    (by simp [w, z]; linarith : 2 * m.im ≤ w.im).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  have hw_le : ‖w‖ ≤ 3 * Real.sqrt (κ + η) := by
    rw [← Real.sqrt_sq (norm_nonneg w)]
    refine (Real.sqrt_le_sqrt hw_norm).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have h6 : Real.sqrt 6 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
    exact mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
  change m.im ≤ _; linarith [Real.sqrt_nonneg (κ + η)]

private lemma isHermitian_smul_symmElem {N : ℕ} (i j : Fin N) (t : ℝ) :
    (t • Matrix.symmElementary i j).IsHermitian := by
  have hB := Matrix.isHermitian_symmElementary i j
  ext a b
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using
    congr_arg ((t : ℂ) * ·) (congr_fun (congr_fun hB a) b)

private lemma norm_mul_symmElem_mul_le {N : ℕ} (i j a b : Fin N)
    (X Y : Matrix (Fin N) (Fin N) ℂ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hX : ∀ c ∈ ({i, j} : Finset (Fin N)), ‖X a c‖ ≤ C₁)
    (hY : ∀ c ∈ ({i, j} : Finset (Fin N)), ‖Y c b‖ ≤ C₂) :
    ‖(X * Matrix.symmElementary i j * Y) a b‖ ≤ 2 * C₁ * C₂ := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hsum_eq : ∑ c : Fin N, X a c * (Matrix.symmElementary i j * Y) c b =
      ∑ c ∈ ({i, j} : Finset (Fin N)), X a c * (Matrix.symmElementary i j * Y) c b :=
    (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
      rw [symmElementary_mul_apply, ite_eq_right (fun h ↦ hc (by simp [h])),
        ite_eq_right (fun h ↦ hc (by simp [h])), mul_zero]).symm
  rw [hsum_eq]
  have hcard : (({i, j} : Finset (Fin N)).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  calc ‖∑ c ∈ ({i, j} : Finset (Fin N)), X a c * (Matrix.symmElementary i j * Y) c b‖
      ≤ ∑ c ∈ ({i, j} : Finset (Fin N)), ‖X a c * (Matrix.symmElementary i j * Y) c b‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _c ∈ ({i, j} : Finset (Fin N)), (C₁ * C₂) := Finset.sum_le_sum fun c hc ↦ by
        rw [norm_mul, symmElementary_mul_apply]
        refine mul_le_mul (hX c hc) ?_ (norm_nonneg _) hC₁
        split_ifs
        · exact hY j (by simp)
        · exact hY i (by simp)
        · rw [norm_zero]; exact hC₂
    _ = (({i, j} : Finset (Fin N)).card : ℝ) * (C₁ * C₂) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (C₁ * C₂) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hC₁ hC₂)
    _ = 2 * C₁ * C₂ := by ring

/-- **Global rank-2 resolvent stability**: if `‖(A - z • 1)⁻¹ a b‖ ≤ K` for all `a, b`
and `2 * |t| * K ≤ 1 / 2`, then `‖(A + t • symmElementary i j - z • 1)⁻¹ a b‖ ≤ 2 * K`
and the entrywise shift is at most `4 * |t| * K ^ 2`. -/
theorem rankTwo_resolvent_stability_all {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i j : Fin N) {z : ℂ} (hz : z.im ≠ 0) {K t : ℝ} (hK : 0 ≤ K)
    (hG0 : ∀ a b : Fin N, ‖(A - z • 1)⁻¹ a b‖ ≤ K) (htK : 2 * |t| * K ≤ 1 / 2) :
    (∀ a b : Fin N, ‖(A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b‖ ≤ 2 * K) ∧
    (∀ a b : Fin N,
      ‖(A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b - (A - z • 1)⁻¹ a b‖ ≤
        4 * |t| * K ^ 2) := by
  set B := Matrix.symmElementary i j
  set G0 := (A - z • 1)⁻¹; set Gt := (A + t • B - z • 1)⁻¹
  have htB : (t • B).IsHermitian := isHermitian_smul_symmElem i j t
  have hAt : (A + t • B).IsHermitian := hA.add htB
  have hloc := (rankTwo_resolvent_stability hA i j hz hK (fun a _ b _ ↦ hG0 a b) htK).1
  have hresL : Gt - G0 = -(t • (G0 * B * Gt)) := by
    simpa [Gt, G0, Matrix.mul_smul, Matrix.smul_mul] using hA.inv_add_sub_smul_one_sub htB hz
  have hresR : Gt - G0 = -(t • (Gt * B * G0)) := by
    have h := hAt.inv_add_sub_smul_one_sub (isHermitian_smul_symmElem i j (-t)) hz
    have hadd : A + t • B + (-t) • B = A := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [hadd] at h
    have h' : G0 - Gt = t • (Gt * B * G0) := by
      simpa [Gt, G0, Matrix.mul_smul, Matrix.smul_mul, neg_smul] using h
    rw [← neg_sub G0 Gt, h']
  have hrow (a : Fin N) (ha : a ∈ ({i, j} : Finset (Fin N))) (b : Fin N) :
      ‖Gt a b‖ ≤ 2 * K := by
    have hdiff : ‖Gt a b - G0 a b‖ ≤ 4 * |t| * K ^ 2 := by
      have hpt : Gt a b - G0 a b = -(t • ((Gt * B * G0) a b)) := by
        simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply] using
          congr_fun (congr_fun hresR a) b
      rw [hpt, norm_neg, norm_smul, Real.norm_eq_abs]
      have hp := norm_mul_symmElem_mul_le i j a b Gt G0 (by positivity) hK
        (fun c hc ↦ hloc a ha c hc) (fun c _ ↦ hG0 c b)
      exact (mul_le_mul_of_nonneg_left hp (abs_nonneg t)).trans_eq (by ring)
    have htri : ‖Gt a b‖ ≤ ‖G0 a b‖ + ‖Gt a b - G0 a b‖ := by
      simpa [add_comm] using norm_le_insert' (Gt a b) (G0 a b)
    nlinarith [hG0 a b]
  have hdiff_all (a b : Fin N) : ‖Gt a b - G0 a b‖ ≤ 4 * |t| * K ^ 2 := by
    have hpt : Gt a b - G0 a b = -(t • ((G0 * B * Gt) a b)) := by
      simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply] using
        congr_fun (congr_fun hresL a) b
    rw [hpt, norm_neg, norm_smul, Real.norm_eq_abs]
    have hp := norm_mul_symmElem_mul_le i j a b G0 Gt hK (by positivity)
      (fun c _ ↦ hG0 a c) (fun c hc ↦ hrow c hc b)
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg t)).trans_eq (by ring)
  refine ⟨fun a b ↦ ?_, hdiff_all⟩
  have htri : ‖Gt a b‖ ≤ ‖G0 a b‖ + ‖Gt a b - G0 a b‖ := by
    simpa [add_comm] using norm_le_insert' (Gt a b) (G0 a b)
  nlinarith [hG0 a b, hdiff_all a b]

/-- **Vertical extension + 2-coordinate perturbation bridge**: from an entrywise local law at
`η₁` with error `δ₁` (`|E - 2| ≤ κ ≤ 1/2`), vertical descent to `0 < η₂ ≤ η₁ ≤ 1` and two
rank-2 shifts (`|u₁|, |u₂| ≤ 2 * B`, `50 * B ≤ 1 / 2`) yields error `Λ` and norm `≤ 3`. -/
theorem localLaw_vertical_perturb_bounds {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E κ η₁ η₂ δ₁ B u₁ u₂ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2) (hE : |E - 2| ≤ κ) (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁)
    (hη₁1 : η₁ ≤ 1) (hδ₁0 : 0 ≤ δ₁) (hB0 : 0 ≤ B) (hB : 50 * B ≤ 1 / 2)
    (hu₁ : |u₁| ≤ 2 * B) (hu₂ : |u₂| ≤ 2 * B) (i₁ j₁ i₂ j₂ : Fin N)
    (hLL : ∀ a b : Fin N,
      ‖(A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E, η₁⟩ else 0)‖ ≤ δ₁)
    (hΛ : 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 1 / 2) :
    let z₂ : ℂ := ⟨E, η₂⟩
    let A' :=
      A + u₁ • Matrix.symmElementary i₁ j₁ + u₂ • Matrix.symmElementary i₂ j₂
    let G := (A' - z₂ • 1)⁻¹
    let Λ := 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B
    (∀ a b : Fin N,
      ‖G a b - (if a = b then resolventTransform (semicircleReal 0 1) z₂ else 0)‖ ≤ Λ) ∧
    (∀ a b : Fin N, ‖G a b‖ ≤ 3) ∧
    (∀ a : Fin N, |(G a a).im| ≤ Λ) ∧
    (∀ a b : Fin N, a ≠ b → ‖G a b‖ ≤ Λ) := by
  intro z₂ A' G Λ
  have hη₁ : 0 < η₁ := hη₂.trans_le hη
  have hE0 : 0 < E := by obtain ⟨hlo, _⟩ := abs_le.mp hE; linarith
  have hE3 : E ≤ 3 := by obtain ⟨_, hhi⟩ := abs_le.mp hE; linarith
  have hratio : 1 ≤ η₁ / η₂ := (one_le_div hη₂).mpr hη
  set z₁ : ℂ := ⟨E, η₁⟩
  set G₁ := (A - z₁ • 1)⁻¹; set G₂ := (A - z₂ • 1)⁻¹
  set m₁ := resolventTransform (semicircleReal 0 1) z₁
  set m₂ := resolventTransform (semicircleReal 0 1) z₂
  set Λ₀ : ℝ := 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁)
  have hm₁_im : m₁.im ≤ 2 * Real.sqrt (κ + η₁) :=
    im_resolventTransform_semicircleReal_le_two_sqrt_add hκ0 (by linarith) hE hη₁ hη₁1
  have hG₁_im (a : Fin N) : (G₁ a a).im ≤ 2 * Real.sqrt (κ + η₁) + δ₁ := by
    have hab := Complex.abs_im_le_norm (G₁ a a - m₁); rw [Complex.sub_im] at hab
    have h1 := ((le_abs_self _).trans hab).trans (by simpa [G₁, m₁] using hLL a a); linarith
  have hG₂_sub_G₁ (a b : Fin N) :
      ‖G₂ a b - G₁ a b‖ ≤ (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) := by
    refine (norm_inv_sub_smul_one_sub_vertical_le hA E hη₂ hη a b).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hb_nn : 0 ≤ (G₁ b b).im :=
      (hA.im_inv_sub_smul_one_apply_self_pos (z := z₁) hη₁ b).le
    have hprod : (G₁ a a).im * (G₁ b b).im ≤ (2 * Real.sqrt (κ + η₁) + δ₁) ^ 2 := by
      rw [sq]; exact mul_le_mul (hG₁_im a) (hG₁_im b) hb_nn (by positivity)
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hm_sub : ‖m₁ - m₂‖ ≤ 2 * Real.sqrt (κ + η₁) :=
    (norm_resolventTransform_semicircleReal_vertical_sub_le hE0 hE3 hη₂ hη hη₁1).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two)
  have hG₂_err (a b : Fin N) : ‖G₂ a b - (if a = b then m₂ else 0)‖ ≤ Λ₀ := by
    have hbase_nn : 0 ≤ 2 * Real.sqrt (κ + η₁) + δ₁ := by positivity
    by_cases hab : a = b
    · subst hab; simp only [ite_true]
      rw [show G₂ a a - m₂ =
        (G₂ a a - G₁ a a) + ((G₁ a a - m₁) + (m₁ - m₂)) by ring]
      have h1 := (norm_add_le _ _).trans (add_le_add (hG₂_sub_G₁ a a)
        ((norm_add_le _ _).trans (add_le_add (by simpa [G₁, m₁] using hLL a a) hm_sub)))
      have h2 := le_mul_of_one_le_left hbase_nn hratio
      dsimp only [Λ₀]; linarith
    · simp only [hab, ite_false, sub_zero]
      rw [show G₂ a b = (G₂ a b - G₁ a b) + G₁ a b by ring]
      have h1 := (norm_add_le _ _).trans
        (add_le_add (hG₂_sub_G₁ a b) (by simpa [G₁, hab] using hLL a b))
      have h3 : δ₁ ≤ 2 * Real.sqrt (κ + η₁) + δ₁ := by
        linarith [Real.sqrt_nonneg (κ + η₁)]
      have h2 := h3.trans (le_mul_of_one_le_left hbase_nn hratio)
      dsimp only [Λ₀]; linarith [mul_nonneg (zero_le_one.trans hratio) hbase_nn]
  have hG₂_norm (a b : Fin N) : ‖G₂ a b‖ ≤ 3 / 2 := by
    have htri : ‖G₂ a b‖ ≤
        ‖if a = b then m₂ else 0‖ + ‖G₂ a b - (if a = b then m₂ else 0)‖ := by
      simpa [add_comm] using norm_le_insert' (G₂ a b) (if a = b then m₂ else 0)
    have hm_le : ‖if a = b then m₂ else 0‖ ≤ 1 := by
      split_ifs
      · exact (tw_norm_resTrans_sc_lt_one₁ (z := z₂) hη₂).le
      · simp
    linarith [hG₂_err a b]
  set A₁ := A + u₁ • Matrix.symmElementary i₁ j₁
  have hA₁ : A₁.IsHermitian := hA.add (isHermitian_smul_symmElem i₁ j₁ u₁)
  have hz₂_ne : z₂.im ≠ 0 := by simp [z₂, hη₂.ne']
  have hst1 := rankTwo_resolvent_stability_all hA i₁ j₁ (z := z₂) hz₂_ne
    (K := 3 / 2) (t := u₁) (by norm_num) hG₂_norm (by linarith)
  have hG₁'_norm (a b : Fin N) : ‖(A₁ - z₂ • 1)⁻¹ a b‖ ≤ 2 := by
    have htri : ‖(A₁ - z₂ • 1)⁻¹ a b‖ ≤
        ‖G₂ a b‖ + ‖(A₁ - z₂ • 1)⁻¹ a b - G₂ a b‖ := by
      simpa [add_comm] using norm_le_insert' ((A₁ - z₂ • 1)⁻¹ a b) (G₂ a b)
    nlinarith [hG₂_norm a b, hst1.2 a b]
  have hst2 := rankTwo_resolvent_stability_all hA₁ i₂ j₂ (z := z₂) hz₂_ne
    (K := 2) (t := u₂) zero_le_two hG₁'_norm (by linarith)
  have hG_diff (a b : Fin N) : ‖G a b - G₂ a b‖ ≤ 50 * B := by
    rw [show G a b - G₂ a b =
      (G a b - (A₁ - z₂ • 1)⁻¹ a b) + ((A₁ - z₂ • 1)⁻¹ a b - G₂ a b) by ring]
    have h1 := (hst2.2 a b).trans (by nlinarith : 4 * |u₂| * 2 ^ 2 ≤ 32 * B)
    have h2 := (hst1.2 a b).trans (by nlinarith : 4 * |u₁| * (3 / 2) ^ 2 ≤ 18 * B)
    exact (norm_add_le _ _).trans (by linarith)
  have hG_err (a b : Fin N) : ‖G a b - (if a = b then m₂ else 0)‖ ≤ Λ := by
    rw [show G a b - (if a = b then m₂ else 0) =
      (G a b - G₂ a b) + (G₂ a b - (if a = b then m₂ else 0)) by ring]
    exact (norm_add_le _ _).trans (by dsimp only [Λ]; linarith [hG_diff a b, hG₂_err a b])
  refine ⟨hG_err, fun a b ↦ ?_, fun a ↦ ?_, fun a b hab ↦ by simpa [hab] using hG_err a b⟩
  · have htri : ‖G a b‖ ≤ ‖G₂ a b‖ + ‖G a b - G₂ a b‖ := by
      simpa [add_comm] using norm_le_insert' (G a b) (G₂ a b)
    linarith [hG₂_norm a b, hG_diff a b]
  · have hA' : A'.IsHermitian := hA₁.add (isHermitian_smul_symmElem i₂ j₂ u₂)
    have him_nn : 0 ≤ (G a a).im := by
      simpa [G] using (hA'.im_inv_sub_smul_one_apply_self_pos (z := z₂) hη₂ a).le
    rw [abs_of_nonneg him_nn]
    have hG₂_im_le : (G₂ a a).im ≤ (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) :=
      (im_inv_sub_smul_one_le_vertical hA E hη₂ hη a).trans
        (mul_le_mul_of_nonneg_left (hG₁_im a) (by positivity))
    have him_diff : (G a a).im - (G₂ a a).im ≤ 50 * B := by
      have hab := Complex.abs_im_le_norm (G a a - G₂ a a)
      rw [Complex.sub_im] at hab; exact ((le_abs_self _).trans hab).trans (hG_diff a a)
    have hnn : 0 ≤ (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) := by positivity
    dsimp only [Λ]; linarith

end ResolventBridge

/-! ### 3. 1-step resolvent/cumulant killing of `E[q'(X) G_{ij}]` -/

section OneStepResolventKilling

/-- Integrability of `|t| ^ k` and `t ^ k` for an a.e. bounded probability measure on `ℝ`. -/
theorem edgeGauss_integrable_pow_of_ae_abs_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {B : ℝ} (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k) ρ ∧ Integrable (fun t : ℝ ↦ t ^ k) ρ := by
  have h1 : Integrable (fun t : ℝ ↦ |t| ^ k) ρ :=
    Integrable.of_bound (continuous_abs.pow k).aestronglyMeasurable (B ^ k)
      (by filter_upwards [hρB] with t ht
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) ht k)
  exact ⟨h1, h1.mono' (continuous_pow k).aestronglyMeasurable
    (.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_pow])⟩

private lemma complex_taylor1_rem_bound {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {B M t : ℝ}
    (hB : 0 ≤ B) (ht : |t| ≤ B) (hM : ∀ s ∈ Icc (-B) B, ‖iteratedDeriv 2 g s‖ ≤ M) :
    ‖g t - (g 0 + (t : ℂ) * deriv g 0)‖ ≤ M * t ^ 2 := by
  have hsub (s : ℝ) (hs : s ∈ uIoo (0 : ℝ) t) : s ∈ Icc (-B) B := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp ht
    exact ⟨(le_min (by linarith) hlo).trans hs.1.le, hs.2.le.trans (max_le hB hhi)⟩
  have hproj (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      |L (g t - (g 0 + (t : ℂ) * deriv g 0))| ≤ M * t ^ 2 / 2 := by
    have hcd : ContDiff ℝ 2 (fun u ↦ L (g u)) := L.contDiff.comp hg
    have hd0 : deriv (fun u ↦ L (g u)) 0 = L (deriv g 0) :=
      (L.hasFDerivAt.comp_hasDerivAt 0 ((hg.differentiable (by norm_num) 0).hasDerivAt)).deriv
    have hd2 (s : ℝ) : iteratedDeriv 2 (fun u ↦ L (g u)) s = L (iteratedDeriv 2 g s) := by
      simpa [Function.comp_def] using
        L.iteratedDeriv_comp_left (hg.contDiffAt (x := s)) (i := 2) (by norm_num)
    have h1 := TauCeti.abs_sub_taylorWithinEval_le (f := fun u ↦ L (g u)) (n := 1) (x₀ := 0)
      (x := t) (M := M) (fun s _ ↦ hcd.contDiffAt) fun s hs ↦ by
        rw [hd2 s]; exact (hL _).trans (hM s (hsub s hs))
    have htay : taylorWithinEval (fun u ↦ L (g u)) 1 Set.univ 0 t =
        L (g 0) + t * L (deriv g 0) := by
      simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDeriv_one, hd0,
        smul_eq_mul, mul_comm]
    rw [htay, sub_zero, sq_abs] at h1; norm_num [Nat.factorial] at h1
    have hmap : L (g t - (g 0 + (t : ℂ) * deriv g 0)) =
        L (g t) - (L (g 0) + t * L (deriv g 0)) := by
      rw [map_sub, map_add,
        show (t : ℂ) * deriv g 0 = t • deriv g 0 from (Complex.real_smul ..).symm,
        map_smul, smul_eq_mul]
    rwa [hmap]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    have hre := hproj Complex.reCLM Complex.abs_re_le_norm
    have him := hproj Complex.imCLM Complex.abs_im_le_norm
    change |(g t - (g 0 + (t : ℂ) * deriv g 0)).re| ≤ _ at hre
    change |(g t - (g 0 + (t : ℂ) * deriv g 0)).im| ≤ _ at him
    linarith)

private lemma norm_integral_complex_taylor1_mul {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {B M : ℝ} (hB : 0 ≤ B)
    (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) (hmean : ∫ t, t ∂ρ = 0)
    (hM : ∀ s ∈ Icc (-B) B, ‖iteratedDeriv 2 g s‖ ≤ M) :
    ‖∫ t, (t : ℂ) * g t ∂ρ - ((∫ t, t ^ 2 ∂ρ : ℝ) : ℂ) * deriv g 0‖ ≤
      M * ∫ t, |t| ^ 3 ∂ρ := by
  let R : ℝ → ℂ := fun t ↦ g t - (g 0 + (t : ℂ) * deriv g 0)
  have hR_cont : Continuous R :=
    hg.continuous.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hRb (t : ℝ) (ht : |t| ≤ B) : ‖(t : ℂ) * R t‖ ≤ M * |t| ^ 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |t| * ‖R t‖ ≤ |t| * (M * t ^ 2) :=
          mul_le_mul_of_nonneg_left (complex_taylor1_rem_bound hg hB ht hM) (abs_nonneg t)
      _ = M * |t| ^ 3 := by rw [← sq_abs t]; ring
  have hint_t1 : Integrable (fun t : ℝ ↦ (t : ℂ) * g 0) ρ :=
    ((Complex.ofRealCLM.integrable_comp (edgeGauss_integrable_pow_of_ae_abs_le hρB 1).2).mul_const
      (g 0)).congr (.of_forall fun t ↦ by simp)
  have hint_t2 : Integrable (fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) * deriv g 0)) ρ :=
    ((Complex.ofRealCLM.integrable_comp (edgeGauss_integrable_pow_of_ae_abs_le hρB 2).2).mul_const
      (deriv g 0)).congr (.of_forall fun t ↦ by simp [sq, mul_assoc])
  have hint_t12 :
      Integrable (fun t : ℝ ↦ (t : ℂ) * g 0 + (t : ℂ) * ((t : ℂ) * deriv g 0)) ρ :=
    hint_t1.add hint_t2
  have hint_tR : Integrable (fun t : ℝ ↦ (t : ℂ) * R t) ρ :=
    Integrable.mono' (((edgeGauss_integrable_pow_of_ae_abs_le hρB 3).1).const_mul M)
      (Continuous.mul Complex.continuous_ofReal hR_cont).aestronglyMeasurable
      (by filter_upwards [hρB] with t ht; exact hRb t ht)
  have hsplit : (fun t : ℝ ↦ (t : ℂ) * g t) =
      fun t : ℝ ↦ (t : ℂ) * R t + ((t : ℂ) * g 0 + (t : ℂ) * ((t : ℂ) * deriv g 0)) :=
    funext fun t ↦ by dsimp only [R]; ring
  have h0 : ∫ t, (t : ℂ) * g 0 ∂ρ = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, hmean, Complex.ofReal_zero, zero_mul]
  have h2 : ∫ t, (t : ℂ) * ((t : ℂ) * deriv g 0) ∂ρ =
      ((∫ t, t ^ 2 ∂ρ : ℝ) : ℂ) * deriv g 0 := by
    rw [show (fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) * deriv g 0)) =
      fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) * deriv g 0 from funext fun t ↦ by push_cast; ring,
      integral_mul_const, integral_complex_ofReal]
  rw [hsplit, integral_add hint_tR hint_t12, integral_add hint_t1 hint_t2, h0, h2,
    zero_add, add_sub_cancel_right]
  have hbd := norm_integral_le_of_norm_le
    (((edgeGauss_integrable_pow_of_ae_abs_le hρB 3).1).const_mul M)
    (by filter_upwards [hρB] with t ht; exact hRb t ht)
  rwa [integral_const_mul] at hbd

private lemma norm_integral_complex_taylor1_sub {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h) {B M : ℝ} (hB : 0 ≤ B)
    (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) (hmean : ∫ t, t ∂ρ = 0)
    (hM : ∀ s ∈ Icc (-B) B, ‖iteratedDeriv 2 h s‖ ≤ M) :
    ‖∫ t, h t ∂ρ - h 0‖ ≤ M * ∫ t, t ^ 2 ∂ρ := by
  let R : ℝ → ℂ := fun t ↦ h t - (h 0 + (t : ℂ) * deriv h 0)
  have hR_cont : Continuous R :=
    hh.continuous.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hint_t : Integrable (fun t : ℝ ↦ (t : ℂ) * deriv h 0) ρ :=
    ((Complex.ofRealCLM.integrable_comp (edgeGauss_integrable_pow_of_ae_abs_le hρB 1).2).mul_const
      (deriv h 0)).congr (.of_forall fun t ↦ by simp)
  have hint_0t : Integrable (fun t : ℝ ↦ h 0 + (t : ℂ) * deriv h 0) ρ :=
    (integrable_const (h 0)).add hint_t
  have hint_R : Integrable R ρ :=
    Integrable.mono' (((edgeGauss_integrable_pow_of_ae_abs_le hρB 2).2).const_mul M)
      hR_cont.aestronglyMeasurable
      (by filter_upwards [hρB] with t ht; exact complex_taylor1_rem_bound hh hB ht hM)
  have hsplit : h = fun t : ℝ ↦ R t + (h 0 + (t : ℂ) * deriv h 0) :=
    funext fun t ↦ by dsimp only [R]; ring
  have h0 : ∫ t, (t : ℂ) * deriv h 0 ∂ρ = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, hmean, Complex.ofReal_zero, zero_mul]
  rw [show ∫ t, h t ∂ρ = ∫ t, (R t + (h 0 + (t : ℂ) * deriv h 0)) ∂ρ from
      congr_arg (integral ρ) hsplit,
    integral_add hint_R hint_0t, integral_add (integrable_const (h 0)) hint_t,
    integral_const, probReal_univ, one_smul, h0, add_zero, add_sub_cancel_right]
  have hbd := norm_integral_le_of_norm_le
    (((edgeGauss_integrable_pow_of_ae_abs_le hρB 2).2).const_mul M)
    (by filter_upwards [hρB] with t ht; exact complex_taylor1_rem_bound hh hB ht hM)
  rwa [integral_const_mul] at hbd

private lemma deriv_and_iteratedDeriv_two_ofReal_mul {φ : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (s : ℝ) :
    deriv (fun t ↦ ((φ t : ℝ) : ℂ) * ψ t) s =
      ((deriv φ s : ℝ) : ℂ) * ψ s + ((φ s : ℝ) : ℂ) * deriv ψ s ∧
    iteratedDeriv 2 (fun t ↦ ((φ t : ℝ) : ℂ) * ψ t) s =
      ((iteratedDeriv 2 φ s : ℝ) : ℂ) * ψ s + 2 * ((deriv φ s : ℝ) : ℂ) * deriv ψ s +
        ((φ s : ℝ) : ℂ) * iteratedDeriv 2 ψ s := by
  have hdφ (u : ℝ) : HasDerivAt (fun t ↦ ((φ t : ℝ) : ℂ)) ((deriv φ u : ℝ) : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((hφ.differentiable (by norm_num) u).hasDerivAt)
  have hdψ (u : ℝ) : HasDerivAt ψ (deriv ψ u) u :=
    (hψ.differentiable (by norm_num) u).hasDerivAt
  have hd1 (u : ℝ) : deriv (fun t ↦ ((φ t : ℝ) : ℂ) * ψ t) u =
      ((deriv φ u : ℝ) : ℂ) * ψ u + ((φ u : ℝ) : ℂ) * deriv ψ u :=
    ((hdφ u).mul (hdψ u)).deriv
  refine ⟨hd1 s, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t ↦ ((φ t : ℝ) : ℂ) * ψ t) =
    fun u ↦ ((deriv φ u : ℝ) : ℂ) * ψ u + ((φ u : ℝ) : ℂ) * deriv ψ u from funext hd1]
  have h1φ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ s) s := by
    have h := (hφ.differentiable_iteratedDeriv 1 (by norm_num) s).hasDerivAt
    rw [iteratedDeriv_one] at h; simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hddφ :
      HasDerivAt (fun u ↦ ((deriv φ u : ℝ) : ℂ)) ((iteratedDeriv 2 φ s : ℝ) : ℂ) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1φ
  have hddψ : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ s) s := by
    have h := (hψ.differentiable_iteratedDeriv 1 (by norm_num) s).hasDerivAt
    rw [iteratedDeriv_one] at h; simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have htot := ((hddφ.mul (hdψ s)).add ((hdφ s).mul hddψ)).deriv
  change deriv (fun u ↦
    ((deriv φ u : ℝ) : ℂ) * ψ u + ((φ u : ℝ) : ℂ) * deriv ψ u) s = _ at htot
  rw [htot]; ring

private lemma norm_iteratedDeriv_two_ofReal_mul_le {φ : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) {s a0 a1 a2 b0 b1 b2 : ℝ}
    (ha0 : |φ s| ≤ a0) (ha1 : |deriv φ s| ≤ a1) (ha2 : |iteratedDeriv 2 φ s| ≤ a2)
    (hb0 : ‖ψ s‖ ≤ b0) (hb1 : ‖deriv ψ s‖ ≤ b1)
    (hb2 : ‖iteratedDeriv 2 ψ s‖ ≤ b2) :
    ‖iteratedDeriv 2 (fun t ↦ ((φ t : ℝ) : ℂ) * ψ t) s‖ ≤
      a2 * b0 + 2 * a1 * b1 + a0 * b2 := by
  have ha0' : 0 ≤ a0 := (abs_nonneg _).trans ha0
  have ha1' : 0 ≤ a1 := (abs_nonneg _).trans ha1
  have ha2' : 0 ≤ a2 := (abs_nonneg _).trans ha2
  rw [(deriv_and_iteratedDeriv_two_ofReal_mul hφ hψ s).2]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ha2 hb0 (norm_nonneg _) ha2'
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by simp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha1 zero_le_two) hb1 (norm_nonneg _) (by positivity)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ha0 hb2 (norm_nonneg _) ha0'

private lemma resolvent_entry_deriv_one_two {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i k a b : Fin N) {z : ℂ} (hz : z.im ≠ 0) (s : ℝ) :
    let B := Matrix.symmElementary i k
    let G := (A + s • B - z • 1)⁻¹
    deriv (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ a b) s =
      -(if i = k then G a i * G i b else G a i * G k b + G a k * G i b) ∧
    iteratedDeriv 2 (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ a b) s =
      2 * (G * B * G * B * G) a b := by
  intro B G
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary i k
  have h1 := Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 1 s a b
  have h2 := Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 2 s a b
  simp only [Matrix.perturbedResolvent_def, iteratedDeriv_one, pow_one, Nat.factorial_one,
    Nat.cast_one, mul_one, neg_mul, one_mul] at h1
  simp only [Matrix.perturbedResolvent_def, pow_two, Nat.factorial_two, Nat.cast_ofNat,
    neg_one_mul, neg_neg, one_mul, Matrix.mul_assoc] at h2
  refine ⟨?_, by simpa [G, B, Matrix.mul_assoc] using h2⟩
  rw [h1]; congr 1; rw [Matrix.mul_apply]
  by_cases hik : i = k
  · subst hik; rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [show (B * G) i b = (Matrix.symmElementary i i * G) i b from rfl,
        symmElementary_mul_apply]; simp only [ite_true]; rfl
    · intro c _ hci
      rw [show (B * G) c b = (Matrix.symmElementary i i * G) c b from rfl,
        symmElementary_mul_apply]; simp [hci]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [ite_eq_right hik]
    have hsub : ∑ c : Fin N, G a c * (B * G) c b =
        ∑ c ∈ ({i, k} : Finset (Fin N)), G a c * (B * G) c b :=
      (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
        rw [show (B * G) c b = (Matrix.symmElementary i k * G) c b from rfl,
          symmElementary_mul_apply, ite_eq_right (fun h ↦ hc (by simp [h])),
          ite_eq_right (fun h ↦ hc (by simp [h])), mul_zero]).symm
    change ∑ c : Fin N, G a c * (B * G) c b = _
    rw [hsub, Finset.sum_pair hik,
      show (B * G) i b = (Matrix.symmElementary i k * G) i b from rfl,
      show (B * G) k b = (Matrix.symmElementary i k * G) k b from rfl,
      symmElementary_mul_apply, symmElementary_mul_apply]
    simp only [ite_true, Ne.symm hik, ite_false]

private lemma norm_resolvent_deriv_one_two_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i k a j : Fin N) {z : ℂ} (hz : z.im ≠ 0) (s : ℝ) {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hG_all : ∀ u v : Fin N, ‖(A + s • Matrix.symmElementary i k - z • 1)⁻¹ u v‖ ≤ K)
    (hG_j : ∀ c ∈ ({i, k} : Finset (Fin N)),
      ‖(A + s • Matrix.symmElementary i k - z • 1)⁻¹ c j‖ ≤ M) :
    ‖deriv (fun t : ℝ ↦
      (A + t • Matrix.symmElementary i k - z • 1)⁻¹ a j) s‖ ≤ 2 * K * M ∧
    ‖iteratedDeriv 2 (fun t : ℝ ↦
      (A + t • Matrix.symmElementary i k - z • 1)⁻¹ a j) s‖ ≤ 8 * K ^ 2 * M := by
  set Gs := (A + s • Matrix.symmElementary i k - z • 1)⁻¹
  have hder := resolvent_entry_deriv_one_two hA i k a j hz s
  constructor
  · rw [hder.1, norm_neg]; split_ifs
    · rw [norm_mul]
      have h1 := mul_le_mul (hG_all a i) (hG_j i (by simp)) (norm_nonneg _) hK; nlinarith
    · refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      have h1 := mul_le_mul (hG_all a i) (hG_j k (by simp)) (norm_nonneg _) hK
      have h2 := mul_le_mul (hG_all a k) (hG_j i (by simp)) (norm_nonneg _) hK
      linarith
  · rw [hder.2, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
    have hX (c : Fin N) (_ : c ∈ ({i, k} : Finset (Fin N))) :
        ‖(Gs * Matrix.symmElementary i k * Gs) a c‖ ≤ 2 * K ^ 2 :=
      (norm_mul_symmElem_mul_le i k a c Gs Gs hK hK
        (fun u _ ↦ hG_all a u) (fun u _ ↦ hG_all u c)).trans_eq (by ring)
    have h2 := norm_mul_symmElem_mul_le i k a j (Gs * Matrix.symmElementary i k * Gs) Gs
      (by positivity) hM hX hG_j
    linarith

private lemma contDiff_deriv_edgeCutoff_comp {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i k : Fin N) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ 2 (fun t : ℝ ↦
      deriv twEdgeCut₁ (edgeResolventInt (A + t • Matrix.symmElementary i k) E₁ E₂ η)) := by
  have hq : ContDiff ℝ 2 (deriv twEdgeCut₁) :=
    (tw_cd_edgeCut₁.of_le (by norm_num : ((2 : ℕ) + 1 : WithTop ℕ∞) ≤ 5)).deriv'
  exact hq.comp
    ((contDiff_edgeResolventInt hA (Matrix.isHermitian_symmElementary i k) E₁ E₂ hη).of_le
      (by simp))

private lemma phi_deriv_bounds {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i k : Fin N) (E₁ E₂ : ℝ) {η Cq M1 M2 : ℝ} (hη : 0 < η)
    (hCq : 1 ≤ Cq)
    (hCq_bd : ∀ r ≤ 5, ∀ u : ℝ, |iteratedDeriv r twEdgeCut₁ u| ≤ Cq) (s : ℝ)
    (hX1 : |iteratedDeriv 1 (fun t : ℝ ↦
      edgeResolventInt (A + t • Matrix.symmElementary i k) E₁ E₂ η) s| ≤ M1)
    (hX2 : |iteratedDeriv 2 (fun t : ℝ ↦
      edgeResolventInt (A + t • Matrix.symmElementary i k) E₁ E₂ η) s| ≤ M2) :
    let φ := fun t : ℝ ↦ deriv twEdgeCut₁
      (edgeResolventInt (A + t • Matrix.symmElementary i k) E₁ E₂ η)
    |φ s| ≤ Cq ∧ |deriv φ s| ≤ Cq * M1 ∧
      |iteratedDeriv 2 φ s| ≤ Cq * (M1 ^ 2 + M2) := by
  intro φ
  set X := fun t : ℝ ↦ edgeResolventInt (A + t • Matrix.symmElementary i k) E₁ E₂ η
  have hX_cd : ContDiff ℝ 5 X :=
    (contDiff_edgeResolventInt hA (Matrix.isHermitian_symmElementary i k) E₁ E₂ hη).of_le
      (by simp)
  have hd1 (u : ℝ) : deriv φ u = iteratedDeriv 2 twEdgeCut₁ (X u) * iteratedDeriv 1 X u := by
    have hq : HasDerivAt (deriv twEdgeCut₁) (iteratedDeriv 2 twEdgeCut₁ (X u)) (X u) := by
      have h := (tw_cd_edgeCut₁.differentiable_iteratedDeriv 1 (by norm_num) (X u)).hasDerivAt
      rw [iteratedDeriv_one] at h; simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
    have hx : HasDerivAt X (iteratedDeriv 1 X u) u := by
      rw [iteratedDeriv_one]; exact (hX_cd.differentiable (by norm_num) u).hasDerivAt
    exact (hq.comp u hx).deriv
  have hd2 : iteratedDeriv 2 φ s =
      iteratedDeriv 3 twEdgeCut₁ (X s) * iteratedDeriv 1 X s ^ 2 +
        iteratedDeriv 2 twEdgeCut₁ (X s) * iteratedDeriv 2 X s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv φ =
      fun u ↦ iteratedDeriv 2 twEdgeCut₁ (X u) * iteratedDeriv 1 X u from funext hd1]
    have hq2 : HasDerivAt (fun u ↦ iteratedDeriv 2 twEdgeCut₁ (X u))
        (iteratedDeriv 3 twEdgeCut₁ (X s) * iteratedDeriv 1 X s) s := by
      have h1 : HasDerivAt (iteratedDeriv 2 twEdgeCut₁)
          (iteratedDeriv 3 twEdgeCut₁ (X s)) (X s) := by
        have h :=
          (tw_cd_edgeCut₁.differentiable_iteratedDeriv 2 (by norm_num) (X s)).hasDerivAt
        simpa [iteratedDeriv_succ] using h
      have h2 : HasDerivAt X (iteratedDeriv 1 X s) s := by
        rw [iteratedDeriv_one]; exact (hX_cd.differentiable (by norm_num) s).hasDerivAt
      exact h1.comp s h2
    have hx2 : HasDerivAt (iteratedDeriv 1 X) (iteratedDeriv 2 X s) s := by
      have h := (hX_cd.differentiable_iteratedDeriv 1 (by norm_num) s).hasDerivAt
      simpa [iteratedDeriv_succ] using h
    have htot := (hq2.mul hx2).deriv
    change deriv (fun u ↦ iteratedDeriv 2 twEdgeCut₁ (X u) * iteratedDeriv 1 X u) s = _ at htot
    rw [htot]; ring
  refine ⟨by simpa [φ, iteratedDeriv_one] using hCq_bd 1 (by norm_num) _, ?_, ?_⟩
  · rw [hd1 s, abs_mul]
    exact mul_le_mul (hCq_bd 2 (by norm_num) _) hX1 (abs_nonneg _) (by positivity)
  · rw [hd2]
    have ht1 : |iteratedDeriv 3 twEdgeCut₁ (X s) * iteratedDeriv 1 X s ^ 2| ≤ Cq * M1 ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hCq_bd 3 (by norm_num) _) (pow_le_pow_left₀ (abs_nonneg _) hX1 2)
        (sq_nonneg _) (by positivity)
    have ht2 : |iteratedDeriv 2 twEdgeCut₁ (X s) * iteratedDeriv 2 X s| ≤ Cq * M2 := by
      rw [abs_mul]; exact mul_le_mul (hCq_bd 2 (by norm_num) _) hX2 (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by nlinarith)

private lemma phi_psi_good_bounds {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hreal : ∀ a b, (A a b).im = 0)
    (i j k : Fin N) (hij : i ≠ j) (hkj : k ≠ j) (E₁ E₂ E : ℝ)
    (hE : E ∈ ({E₁, E₂} : Finset ℝ)) {η₂ Ψ Cq : ℝ}
    (hη₂ : 0 < η₂) (hΨ0 : 0 < Ψ) (hΨ1 : 13 * Ψ ≤ 1 / 2) (hCq : 1 ≤ Cq)
    (hCq_bd : ∀ r ≤ 5, ∀ u : ℝ, |iteratedDeriv r twEdgeCut₁ u| ≤ Cq) (s : ℝ)
    (hGs : ∀ E' ∈ ({E₁, E₂} : Finset ℝ),
      let G := (A + s • Matrix.symmElementary i k - (⟨E', η₂⟩ : ℂ) • 1)⁻¹
      (∀ a b : Fin N, ‖G a b‖ ≤ 3) ∧ (∀ a : Fin N, |(G a a).im| ≤ 13 * Ψ) ∧
      (∀ a b : Fin N, a ≠ b → ‖G a b‖ ≤ 13 * Ψ)) :
    let φ := fun t : ℝ ↦ deriv twEdgeCut₁
      (edgeResolventInt (A + t • Matrix.symmElementary i k) E₁ E₂ η₂)
    |φ s| ≤ Cq ∧ |deriv φ s| ≤ 35100 * Cq * Ψ ∧
    ∀ a : Fin N, a ≠ j →
      ‖iteratedDeriv 2 (fun t : ℝ ↦ ((φ t : ℝ) : ℂ) *
        (A + t • Matrix.symmElementary i k - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a j) s‖ ≤
        (2.1 * 10 ^ 9) * Cq * Ψ := by
  intro φ
  have hz_ne : ((⟨E, η₂⟩ : ℂ)).im ≠ 0 := by simp [hη₂.ne']
  have hBk : (Matrix.symmElementary i k).IsHermitian := Matrix.isHermitian_symmElementary i k
  have hX_bd : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      |iteratedDeriv r (fun t : ℝ ↦ edgeResolventInt
        (A + t • Matrix.symmElementary i k) E₁ E₂ η₂) s| ≤ 35100 * Ψ := by
    have h1 := (abs_iteratedDeriv_edgeResolventInt_le_of_small hA hreal i k hη₂
      (K := 3) (Λ := 13 * Ψ) (t := s) (by norm_num) (by positivity) (hΨ1.trans (by norm_num))
      fun E' hE' ↦ ⟨fun a _ b _ ↦ (hGs E' hE').1 a b, fun a _ ↦ (hGs E' hE').2.1 a,
        fun hik ↦ (hGs E' hE').2.2 i k hik⟩).1
    intro r hr1 hr4; linarith [h1 r hr1 hr4]
  obtain ⟨hφ0, hφ1, hφ2⟩ := phi_deriv_bounds hA i k E₁ E₂ hη₂ hCq hCq_bd s
    (hX_bd 1 le_rfl (by norm_num)) (hX_bd 2 (by norm_num) (by norm_num))
  refine ⟨hφ0, by linarith, fun a haj ↦ ?_⟩
  obtain ⟨hGs_all, _, hGs_off⟩ := hGs E hE
  obtain ⟨hψ1, hψ2⟩ := norm_resolvent_deriv_one_two_le hA i k a j hz_ne s (by norm_num)
    (by positivity) hGs_all fun c hc ↦ hGs_off c j (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption)
  have hψcd : ContDiff ℝ 2 (fun t : ℝ ↦
      (A + t • Matrix.symmElementary i k - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a j) := by
    simpa only [Matrix.perturbedResolvent_def] using
      (Matrix.contDiff_perturbedResolvent_apply hA hBk hz_ne a j).of_le (by simp)
  have hcomb := norm_iteratedDeriv_two_ofReal_mul_le
    (contDiff_deriv_edgeCutoff_comp hA i k E₁ E₂ hη₂) hψcd hφ0 hφ1 hφ2
    (hGs_off a j haj) hψ1 hψ2
  have hΨ26 : Ψ ≤ 1 / 26 := by linarith
  have hΨsq : Ψ ^ 2 ≤ (1 / 26) * Ψ := by nlinarith
  have hΨcb : Ψ ^ 3 ≤ (1 / 26) ^ 2 * Ψ := by
    have : Ψ ^ 3 = Ψ * Ψ ^ 2 := by ring
    nlinarith [sq_nonneg Ψ]
  have h1 : Cq * ((35100 * Ψ) ^ 2 + 35100 * Ψ) * (13 * Ψ) ≤ (2 * 10 ^ 9) * Cq * Ψ := by
    have hmul : ((35100 * Ψ) ^ 2 + 35100 * Ψ) * (13 * Ψ) ≤ (2 * 10 ^ 9) * Ψ := by
      have : ((35100 * Ψ) ^ 2 + 35100 * Ψ) * (13 * Ψ) =
          35100 ^ 2 * 13 * Ψ ^ 3 + 35100 * 13 * Ψ ^ 2 := by ring
      nlinarith
    calc Cq * ((35100 * Ψ) ^ 2 + 35100 * Ψ) * (13 * Ψ)
        = Cq * (((35100 * Ψ) ^ 2 + 35100 * Ψ) * (13 * Ψ)) := by ring
      _ ≤ Cq * ((2 * 10 ^ 9) * Ψ) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 * 10 ^ 9) * Cq * Ψ := by ring
  have h2 : 2 * (Cq * (35100 * Ψ)) * (2 * 3 * (13 * Ψ)) ≤ (6 * 10 ^ 6) * Cq * Ψ := by
    have hmul : 2 * (35100 * Ψ) * (2 * 3 * (13 * Ψ)) ≤ (6 * 10 ^ 6) * Ψ := by nlinarith
    calc 2 * (Cq * (35100 * Ψ)) * (2 * 3 * (13 * Ψ))
        = Cq * (2 * (35100 * Ψ) * (2 * 3 * (13 * Ψ))) := by ring
      _ ≤ Cq * ((6 * 10 ^ 6) * Ψ) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (6 * 10 ^ 6) * Cq * Ψ := by ring
  have h3 : Cq * (8 * (3 : ℝ) ^ 2 * (13 * Ψ)) = 936 * Cq * Ψ := by ring
  have hnn : 0 ≤ Cq * Ψ := by positivity
  linarith only [hcomb, h1, h2, h3, hnn]

private lemma phi_psi_det_bounds {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i j k : Fin N) (E₁ E₂ E : ℝ) {η₂ Cq : ℝ} (hη₂ : 0 < η₂)
    (hCq : 1 ≤ Cq)
    (hCq_bd : ∀ r ≤ 5, ∀ u : ℝ, |iteratedDeriv r twEdgeCut₁ u| ≤ Cq) (s : ℝ) :
    let φ := fun t : ℝ ↦ deriv twEdgeCut₁
      (edgeResolventInt (A + t • Matrix.symmElementary i k) E₁ E₂ η₂)
    |φ s| ≤ Cq ∧ |deriv φ s| ≤ 2 * Cq * η₂⁻¹ ∧
    ∀ a : Fin N,
      ‖(A + s • Matrix.symmElementary i k -
        (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a j‖ ≤ η₂⁻¹ ∧
      ‖deriv (fun t : ℝ ↦
        (A + t • Matrix.symmElementary i k - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a j) s‖ ≤
          2 * η₂⁻¹ ^ 2 ∧
      ‖iteratedDeriv 2 (fun t : ℝ ↦ ((φ t : ℝ) : ℂ) *
        (A + t • Matrix.symmElementary i k - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a j) s‖ ≤
        28 * Cq * η₂⁻¹ ^ 3 := by
  intro φ
  have hz_ne : ((⟨E, η₂⟩ : ℂ)).im ≠ 0 := by simp [hη₂.ne']
  have hBk : (Matrix.symmElementary i k).IsHermitian := Matrix.isHermitian_symmElementary i k
  have hX1 := abs_iteratedDeriv_edgeResolventInt_le_det hA i k E₁ E₂ hη₂ (k := 1) le_rfl s
  have hX2 := abs_iteratedDeriv_edgeResolventInt_le_det hA i k E₁ E₂ hη₂ (k := 2)
    (by norm_num) s
  norm_num [Nat.factorial] at hX1 hX2
  obtain ⟨hφ0, hφ1, hφ2⟩ := phi_deriv_bounds hA i k E₁ E₂ hη₂ hCq hCq_bd s
    (by simpa [iteratedDeriv_one] using hX1) hX2
  refine ⟨hφ0, by linarith, fun a ↦ ?_⟩
  have hG (u v : Fin N) :
      ‖(A + s • Matrix.symmElementary i k -
        (⟨E, η₂⟩ : ℂ) • 1)⁻¹ u v‖ ≤ η₂⁻¹ := by
    have hHerm := hA.add (isHermitian_smul_symmElem i k s)
    simpa [abs_of_pos hη₂] using
      hHerm.norm_inv_sub_smul_one_apply_le (z := ⟨E, η₂⟩) hz_ne u v
  obtain ⟨hψ1, hψ2⟩ := norm_resolvent_deriv_one_two_le hA i k a j hz_ne s (by positivity)
    (by positivity) hG (fun c _ ↦ hG c j)
  have hψcd : ContDiff ℝ 2 (fun t : ℝ ↦
      (A + t • Matrix.symmElementary i k - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a j) := by
    simpa only [Matrix.perturbedResolvent_def] using
      (Matrix.contDiff_perturbedResolvent_apply hA hBk hz_ne a j).of_le (by simp)
  have hcomb := norm_iteratedDeriv_two_ofReal_mul_le
    (contDiff_deriv_edgeCutoff_comp hA i k E₁ E₂ hη₂) hψcd hφ0 hφ1 hφ2 (hG a j) hψ1 hψ2
  refine ⟨hG a j, by nlinarith, hcomb.trans_eq (by ring)⟩

/-- Measure of the complement of the bounded + local-law good event on `{E₁, E₂}`. -/
theorem good_event_compl_le {N : ℕ} {B η₁ δ₁ p_bad : ℝ} {E₁ E₂ : ℝ}
    {ν : GoeUpTri N → Measure ℝ} [∀ q, IsProbabilityMeasure (ν q)]
    (hνB : ∀ q, ∀ᵐ t ∂(ν q), |t| ≤ B)
    (hSLL : (Measure.pi ν).real {x | ¬ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
          else 0)‖ ≤ δ₁} ≤ p_bad) :
    (Measure.pi ν).real {x | (∀ q : GoeUpTri N, |x q| ≤ B) ∧
      ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
        ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
            else 0)‖ ≤ δ₁}ᶜ ≤ p_bad := by
  have hsub : {x | (∀ q : GoeUpTri N, |x q| ≤ B) ∧
      ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
        ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
            else 0)‖ ≤ δ₁}ᶜ ⊆
      {x | ¬ ∀ q : GoeUpTri N, |x q| ≤ B} ∪
      {x | ¬ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
        ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
            else 0)‖ ≤ δ₁} := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    exact not_and_or.mp hx
  have hB0_meas : (Measure.pi ν).real {x | ¬ ∀ q : GoeUpTri N, |x q| ≤ B} = 0 := by
    have hae : ∀ᵐ x ∂Measure.pi ν, ∀ q : GoeUpTri N, |x q| ≤ B :=
      ae_all_iff.mpr fun q ↦ (measurePreserving_eval ν q).quasiMeasurePreserving.ae (hνB q)
    rw [Measure.real_def, ae_iff.mp hae]; simp
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Local-law resolvent bounds at `η₂` after zeroing coordinate `p` and updating `q` to `s`. -/
theorem good_pert_two_coord {N : ℕ} {B κ η₁ η₂ δ₁ Ψ : ℝ} {E₁ E₂ : ℝ}
    (hB0 : 0 ≤ B) (hB : 50 * B ≤ 1 / 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (hη₁1 : η₁ ≤ 1)
    (hδ₁0 : 0 ≤ δ₁) (hΨ1 : 13 * Ψ ≤ 1 / 2)
    (hΛΨ : 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ)
    (hE₁ : |E₁ - 2| ≤ κ) (hE₂ : |E₂ - 2| ≤ κ)
    {x : GoeUpTri N → ℝ} (hxB : ∀ q : GoeUpTri N, |x q| ≤ B)
    (hxLL : ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩ else 0)‖ ≤ δ₁)
    (p q : GoeUpTri N) {s : ℝ} (hs : |s| ≤ B)
    (E' : ℝ) (hE' : E' ∈ ({E₁, E₂} : Finset ℝ)) :
    let M := symmMatrixOfCoords (Function.update (Function.update x p 0) q s)
    let G := (M - (⟨E', η₂⟩ : ℂ) • 1)⁻¹
    (∀ a b : Fin N, ‖G a b -
      (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₂⟩
        else 0)‖ ≤ 13 * Ψ) ∧
    (∀ a b : Fin N, ‖G a b‖ ≤ 3) ∧ (∀ a : Fin N, |(G a a).im| ≤ 13 * Ψ) ∧
    (∀ a b : Fin N, a ≠ b → ‖G a b‖ ≤ 13 * Ψ) := by
  intro M G
  have hE'κ : |E' - 2| ≤ κ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE'
    rcases hE' with rfl | rfl <;> assumption
  have hM_eq : M = symmMatrixOfCoords x + (-x p) • Matrix.symmElementary p.val.1 p.val.2 +
      (s - (Function.update x p 0) q) • Matrix.symmElementary q.val.1 q.val.2 := by
    have h1 : symmMatrixOfCoords (Function.update x p 0) =
        symmMatrixOfCoords x + (-x p) • Matrix.symmElementary p.val.1 p.val.2 := by
      have hx0 := symmMatrixOfCoords_update x p (x p); rw [Function.update_eq_self] at hx0
      rw [hx0, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    have h2 : M = symmMatrixOfCoords (Function.update x p 0) +
        (s - (Function.update x p 0) q) • Matrix.symmElementary q.val.1 q.val.2 := by
      have h2a := symmMatrixOfCoords_update (Function.update x p 0) q s
      have h2b := symmMatrixOfCoords_update (Function.update x p 0) q ((Function.update x p 0) q)
      rw [Function.update_eq_self] at h2b
      dsimp only [M]; rw [h2a, h2b, add_assoc, ← add_smul]; congr 2; ring
    rw [h2, h1]
  have hu1 : |-x p| ≤ 2 * B := by rw [abs_neg]; linarith [hxB p]
  have hu2 : |s - (Function.update x p 0) q| ≤ 2 * B := by
    have hq_le : |(Function.update x p 0) q| ≤ B := by
      by_cases h : q = p
      · rw [h, Function.update_self, abs_zero]; exact hB0
      · rw [Function.update_of_ne h]; exact hxB q
    exact (abs_sub _ _).trans (by linarith)
  have hbr := localLaw_vertical_perturb_bounds (symmMatrixOfCoords_isHermitian x) hκ0 hκ1 hE'κ
    hη₂ hη hη₁1 hδ₁0 hB0 hB hu1 hu2 p.val.1 p.val.2 q.val.1 q.val.2 (hxLL E' hE')
    (hΛΨ.trans hΨ1)
  dsimp only [G]; rw [hM_eq]
  exact ⟨fun a b ↦ (hbr.1 a b).trans hΛΨ, hbr.2.1, fun a ↦ (hbr.2.2.1 a).trans hΛΨ,
    fun a b hab ↦ (hbr.2.2.2 a b hab).trans hΛΨ⟩

/-- Continuity and integrability of `q'(X(A)) * G_{ab}(A)` where `A` zeros coordinate `p`. -/
theorem integrable_q1_mul_green {N : ℕ} (p : GoeUpTri N) (E₁ E₂ E : ℝ)
    {η₂ Cq : ℝ} (hη₂ : 0 < η₂) (hCq : 1 ≤ Cq)
    (hCq_bd : ∀ r ≤ 5, ∀ u : ℝ, |iteratedDeriv r twEdgeCut₁ u| ≤ Cq)
    (P : Measure (GoeUpTri N → ℝ)) [IsProbabilityMeasure P] (a b : Fin N) :
    let A (x : GoeUpTri N → ℝ) := symmMatrixOfCoords (Function.update x p 0)
    Continuous (fun x : GoeUpTri N → ℝ ↦
      deriv twEdgeCut₁ (edgeResolventInt (A x) E₁ E₂ η₂)) ∧
    Continuous (fun x : GoeUpTri N → ℝ ↦ (A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a b) ∧
    Integrable (fun x : GoeUpTri N → ℝ ↦
      ((deriv twEdgeCut₁ (edgeResolventInt (A x) E₁ E₂ η₂) : ℝ) : ℂ) *
        (A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a b) P := by
  intro A
  have hA_cont : Continuous (fun x : GoeUpTri N → ℝ ↦ Function.update x p 0) :=
    continuous_pi fun q ↦ by
      by_cases hq : q = p
      · subst hq; simpa using continuous_const
      · simp_rw [Function.update_of_ne hq]; exact continuous_apply q
  have hq1_cont : Continuous (fun x ↦
      deriv twEdgeCut₁ (edgeResolventInt (A x) E₁ E₂ η₂)) :=
    (tw_cd_edgeCut₁.continuous_deriv (by norm_num)).comp
      ((continuous_edgeResolventInt_coords E₁ E₂ hη₂.ne').comp hA_cont)
  have hG_cont : Continuous (fun x ↦ (A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a b) :=
    ((continuous_apply b).comp ((continuous_apply a).comp
      ((continuous_symmMatrixOfCoords_inv hη₂.ne').comp (hA_cont.prodMk continuous_const))))
  refine ⟨hq1_cont, hG_cont, Integrable.of_bound ((Complex.continuous_ofReal.comp hq1_cont).mul
    hG_cont).aestronglyMeasurable (Cq * η₂⁻¹) (.of_forall fun x ↦ ?_)⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |deriv twEdgeCut₁ (edgeResolventInt (A x) E₁ E₂ η₂)| ≤ Cq := by
    simpa [iteratedDeriv_one] using hCq_bd 1 (by norm_num) _
  have h2 : ‖(A x - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ a b‖ ≤ η₂⁻¹ := by
    simpa [abs_of_pos hη₂] using
      (symmMatrixOfCoords_isHermitian _).norm_inv_sub_smul_one_apply_le (z := ⟨E, η₂⟩)
        (by simp [hη₂.ne']) a b
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

private lemma norm_deriv_g_sub_neg_m_h_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hreal : ∀ a b, (A a b).im = 0)
    (i j k : Fin N) (hp_ne : i ≠ j) (hkj : k ≠ j) (E₁ E₂ E : ℝ)
    (hE : E ∈ ({E₁, E₂} : Finset ℝ)) {η₂ Cq : ℝ} (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1)
    (hCq : 1 ≤ Cq) (hCq_bd : ∀ r ≤ 5, ∀ u : ℝ, |iteratedDeriv r twEdgeCut₁ u| ≤ Cq) :
    let z : ℂ := ⟨E, η₂⟩
    let m := resolventTransform (semicircleReal 0 1) z
    let φ (t : ℝ) := deriv twEdgeCut₁
      (edgeResolventInt (A + t • Matrix.symmElementary i k) E₁ E₂ η₂)
    let g (t : ℝ) : ℂ := ((φ t : ℝ) : ℂ) * (A + t • Matrix.symmElementary i k - z • 1)⁻¹ k j
    let h0 : ℂ := ((φ 0 : ℝ) : ℂ) * (A - z • 1)⁻¹ i j
    (‖deriv g 0 - (-m * h0)‖ ≤ 5 * Cq * η₂⁻¹ ^ 3) ∧
    (∀ Ψ : ℝ, 0 < Ψ → 13 * Ψ ≤ 1 / 2 →
      (∀ E' ∈ ({E₁, E₂} : Finset ℝ),
        let G := (A - (⟨E', η₂⟩ : ℂ) • 1)⁻¹
        (∀ a b : Fin N, ‖G a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₂⟩
            else 0)‖ ≤ 13 * Ψ) ∧
        (∀ a b : Fin N, ‖G a b‖ ≤ 3) ∧ (∀ a : Fin N, |(G a a).im| ≤ 13 * Ψ) ∧
        (∀ a b : Fin N, a ≠ b → ‖G a b‖ ≤ 13 * Ψ)) →
      ‖deriv g 0 - (-m * h0)‖ ≤ (5 * 10 ^ 5) * Cq * Ψ ^ 2) := by
  intro z m φ g h0
  have hz_ne : z.im ≠ 0 := by simp [z, hη₂.ne']
  have hBk : (Matrix.symmElementary i k).IsHermitian := Matrix.isHermitian_symmElementary i k
  have hm_norm : ‖m‖ ≤ 1 := (tw_norm_resTrans_sc_lt_one₁ (z := z) hη₂).le
  have hη₂_inv1 : 1 ≤ η₂⁻¹ := (one_le_inv₀ hη₂).mpr hη₂1
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_deriv_edgeCutoff_comp hA i k E₁ E₂ hη₂
  have hψ_cd : ContDiff ℝ 2 (fun t : ℝ ↦
      (A + t • Matrix.symmElementary i k - z • 1)⁻¹ k j) := by
    simpa only [Matrix.perturbedResolvent_def] using
      (Matrix.contDiff_perturbedResolvent_apply hA hBk hz_ne k j).of_le (by simp)
  have hdg := (deriv_and_iteratedDeriv_two_ofReal_mul hφ_cd hψ_cd 0).1
  constructor
  · obtain ⟨hφ0, hφ1, hψ_all⟩ := phi_psi_det_bounds hA i j k E₁ E₂ E hη₂ hCq hCq_bd 0
    refine (norm_sub_le _ _).trans ?_; rw [hdg, norm_mul, norm_neg]
    have hg1 : ‖((deriv φ 0 : ℝ) : ℂ) *
        (A + (0 : ℝ) • Matrix.symmElementary i k - z • 1)⁻¹ k j +
        ((φ 0 : ℝ) : ℂ) * deriv (fun t : ℝ ↦
          (A + t • Matrix.symmElementary i k - z • 1)⁻¹ k j) 0‖ ≤
          4 * Cq * η₂⁻¹ ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have ha := mul_le_mul hφ1 (hψ_all k).1 (norm_nonneg _) (by positivity)
      have hb := mul_le_mul hφ0 (hψ_all k).2.1 (norm_nonneg _) (by positivity)
      nlinarith
    have hh0 : ‖m‖ * ‖h0‖ ≤ Cq * η₂⁻¹ := by
      dsimp only [h0]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hG0 := (hψ_all i).1; simp only [zero_smul, add_zero] at hG0
      have h1 := mul_le_mul hm_norm
        (mul_le_mul hφ0 hG0 (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
      linarith
    have hη₂_inv_le2 : η₂⁻¹ ^ 2 ≤ η₂⁻¹ ^ 3 := by nlinarith [sq_nonneg η₂⁻¹]
    have hη₂_inv_le3 : η₂⁻¹ ≤ η₂⁻¹ ^ 3 := by nlinarith [sq_nonneg η₂⁻¹]
    nlinarith [show 0 ≤ Cq by positivity]
  · intro Ψ hΨ0 hΨ1 hGs
    set G0 := (A - z • 1)⁻¹
    have hp0 := hGs E hE
    have hpp := phi_psi_good_bounds hA hreal i j k hp_ne hkj E₁ E₂ E hE hη₂ hΨ0 hΨ1 hCq
      hCq_bd 0 fun E' hE' ↦ by
        have hp := hGs E' hE'; simpa [zero_smul, add_zero] using ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
    have hdψ := (resolvent_entry_deriv_one_two hA i k k j hz_ne 0).1
    simp only [zero_smul, add_zero] at hdψ
    rw [hdg]; dsimp only [h0]; rw [hdψ]; simp only [zero_smul, add_zero]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl]
      rw [show ((deriv φ 0 : ℝ) : ℂ) * G0 i j +
          ((φ 0 : ℝ) : ℂ) * -(G0 i i * G0 i j) - -m * (((φ 0 : ℝ) : ℂ) * G0 i j) =
          ((deriv φ 0 : ℝ) : ℂ) * G0 i j -
            ((φ 0 : ℝ) : ℂ) * ((G0 i i - m) * G0 i j) by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have ht1 := mul_le_mul hpp.2.1 (hp0.2.2.2 i j hp_ne) (norm_nonneg _) (by positivity)
      have ht2 := mul_le_mul hpp.1 (mul_le_mul (by simpa [G0] using hp0.1 i i)
        (hp0.2.2.2 i j hp_ne) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      nlinarith [show 0 ≤ Cq * Ψ ^ 2 by positivity]
    · rw [ite_eq_right hik]
      rw [show ((deriv φ 0 : ℝ) : ℂ) * G0 k j +
          ((φ 0 : ℝ) : ℂ) * -(G0 k i * G0 k j + G0 k k * G0 i j) -
          -m * (((φ 0 : ℝ) : ℂ) * G0 i j) = (((deriv φ 0 : ℝ) : ℂ) * G0 k j -
            ((φ 0 : ℝ) : ℂ) * ((G0 k k - m) * G0 i j)) -
            ((φ 0 : ℝ) : ℂ) * (G0 k i * G0 k j) by ring]
      have hA1 : ‖((deriv φ 0 : ℝ) : ℂ) * G0 k j -
          ((φ 0 : ℝ) : ℂ) * ((G0 k k - m) * G0 i j)‖ ≤
          (35100 * 13 + 169) * Cq * Ψ ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have ht1 := mul_le_mul hpp.2.1 (hp0.2.2.2 k j hkj) (norm_nonneg _) (by positivity)
        have ht2 := mul_le_mul hpp.1 (mul_le_mul (by simpa [G0] using hp0.1 k k)
          (hp0.2.2.2 i j hp_ne) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        linarith only [ht1, ht2]
      have hA2 : ‖((φ 0 : ℝ) : ℂ) * (G0 k i * G0 k j)‖ ≤ 169 * Cq * Ψ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have ht3 := mul_le_mul hpp.1 (mul_le_mul (hp0.2.2.2 k i (Ne.symm hik))
          (hp0.2.2.2 k j hkj) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        linarith only [ht3]
      have htot := (norm_sub_le _ _).trans (add_le_add hA1 hA2)
      have hnn : 0 ≤ Cq * Ψ ^ 2 := by positivity
      linarith only [htot, hnn]

private lemma norm_integral_deriv_edgeCutoff_mul_green_k_step {N : ℕ} (hN : 1 ≤ N)
    {c₂ B κ η₁ η₂ δ₁ Ψ m₃_c p_bad : ℝ} (hc₂ : 0 < c₂)
    (hB0 : 0 ≤ B) (hB : 50 * B ≤ 1 / 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (hη₁1 : η₁ ≤ 1)
    (hδ₁0 : 0 ≤ δ₁) (hΨ0 : 0 < Ψ) (hΨ1 : 13 * Ψ ≤ 1 / 2)
    (hΛΨ : 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ)
    (hm₃_c : 0 ≤ m₃_c) (hp_bad : 0 ≤ p_bad)
    (E₁ E₂ E : ℝ) (hE₁ : |E₁ - 2| ≤ κ) (hE₂ : |E₂ - 2| ≤ κ)
    (hE : E ∈ ({E₁, E₂} : Finset ℝ))
    (ν : GoeUpTri N → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)]
    (hνB : ∀ q, ∀ᵐ t ∂(ν q), |t| ≤ B) (hmean : ∀ q, ∫ t, t ∂(ν q) = 0)
    (hvar_ub : ∀ q, ∫ t, t ^ 2 ∂(ν q) ≤ c₂ / (N : ℝ))
    (hm3_ub : ∀ q, ∫ t, |t| ^ 3 ∂(ν q) ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2))
    (hSLL : (Measure.pi ν).real {x | ¬ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
          else 0)‖ ≤ δ₁} ≤ p_bad)
    (p : GoeUpTri N) (hp_ne : p.val.1 ≠ p.val.2)
    {Cq : ℝ} (hCq : 1 ≤ Cq)
    (hCq_bd : ∀ r ≤ 5, ∀ u : ℝ, |iteratedDeriv r twEdgeCut₁ u| ≤ Cq)
    (k : Fin N) (hkj : k ≠ p.val.2) :
    let P := Measure.pi ν
    let A (x : GoeUpTri N → ℝ) := symmMatrixOfCoords (Function.update x p 0)
    let z : ℂ := ⟨E, η₂⟩
    let m := resolventTransform (semicircleReal 0 1) z
    let q1 (x : GoeUpTri N → ℝ) := deriv twEdgeCut₁ (edgeResolventInt (A x) E₁ E₂ η₂)
    let qk : GoeUpTri N :=
      if h : p.val.1 ≤ k then ⟨(p.val.1, k), h⟩ else ⟨(k, p.val.1), le_of_not_ge h⟩
    let vk : ℝ := ∫ t, t ^ 2 ∂(ν qk)
    Integrable (fun x ↦ A x p.val.1 k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k p.val.2)) P ∧
    ‖∫ x, A x p.val.1 k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k p.val.2) ∂P -
      (-m * (vk : ℂ)) * ∫ x, ((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ p.val.1 p.val.2 ∂P‖ ≤
      (3 * 10 ^ 9) * Cq * (c₂ + m₃_c + 1) ^ 2 *
        ((N : ℝ)⁻¹ * Ψ ^ 2 + (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ + (N : ℝ) ^ (-(2 : ℝ)) +
          (N : ℝ)⁻¹ * η₂⁻¹ ^ 3 * p_bad) := by
  intro P A z m q1 qk vk
  set i := p.val.1; set j := p.val.2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hz_ne : z.im ≠ 0 := by simp [z, hη₂.ne']
  have hm_norm : ‖m‖ ≤ 1 := (tw_norm_resTrans_sc_lt_one₁ (z := z) hη₂).le
  have hqk_ne : qk ≠ p := by
    intro heq; have h1 := congr_arg (fun r : GoeUpTri N ↦ r.val) heq
    dsimp only [qk] at h1; split_ifs at h1 with hik
    · exact hkj (congr_arg Prod.snd h1)
    · exact hp_ne (congr_arg Prod.snd h1)
  have hA_ik (x : GoeUpTri N → ℝ) : A x i k = (x qk : ℂ) := by
    dsimp only [A, qk]; split_ifs with hik
    · rw [symmMatrixOfCoords_apply_of_le _ hik,
        Function.update_of_ne (by simpa [qk, hik] using hqk_ne)]
    · rw [symmMatrixOfCoords_apply_of_gt _ (lt_of_not_ge hik),
        Function.update_of_ne (by simpa [qk, hik] using hqk_ne)]
  have hsymm_pk : Matrix.symmElementary qk.val.1 qk.val.2 = Matrix.symmElementary i k := by
    dsimp only [qk]; split_ifs
    · rfl
    · exact Matrix.symmElementary_comm k i
  have hAk_upd (x : GoeUpTri N → ℝ) (t : ℝ) :
      A (Function.update x qk t) =
        symmMatrixOfCoords (Function.update (Function.update x p 0) qk 0) +
          t • Matrix.symmElementary i k := by
    dsimp only [A]; rw [Function.update_comm hqk_ne, symmMatrixOfCoords_update, hsymm_pk]
  have hAk_eq (x : GoeUpTri N → ℝ) (t : ℝ) :
      symmMatrixOfCoords (Function.update (Function.update x p 0) qk t) =
        symmMatrixOfCoords (Function.update (Function.update x p 0) qk 0) +
          t • Matrix.symmElementary i k := by rw [symmMatrixOfCoords_update, hsymm_pk]
  have hqG (a b : Fin N) := integrable_q1_mul_green p E₁ E₂ E hη₂ hCq hCq_bd P a b
  have hq1_bd (x : GoeUpTri N → ℝ) : |q1 x| ≤ Cq := by
    simpa [q1, iteratedDeriv_one] using hCq_bd 1 (by norm_num) _
  have hG_A_bd (x : GoeUpTri N → ℝ) (a b : Fin N) :
      ‖(A x - z • 1)⁻¹ a b‖ ≤ η₂⁻¹ := by
    simpa [z, abs_of_pos hη₂] using
      (symmMatrixOfCoords_isHermitian _).norm_inv_sub_smul_one_apply_le (z := z) hz_ne a b
  have hint_k :
      Integrable (fun x ↦ A x i k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k j)) P := by
    have hmeas : Measurable (fun x : GoeUpTri N → ℝ ↦
        A x i k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k j)) := by
      simp_rw [hA_ik]
      exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply qk)).mul
        ((Complex.continuous_ofReal.comp (hqG k j).1).measurable.mul (hqG k j).2.1.measurable)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (B * (Cq * η₂⁻¹)) ?_
    filter_upwards [(measurePreserving_eval ν qk).quasiMeasurePreserving.ae (hνB qk)] with x hx
    rw [hA_ik x, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul hx (mul_le_mul (hq1_bd x) (hG_A_bd x k j) (norm_nonneg _) (by positivity))
      (by positivity) hB0
  refine ⟨hint_k, ?_⟩
  set Good : Set (GoeUpTri N → ℝ) := {x | (∀ q : GoeUpTri N, |x q| ≤ B) ∧
    ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩ else 0)‖ ≤ δ₁}
  have hGood_bad : P.real Goodᶜ ≤ p_bad := good_event_compl_le hνB hSLL
  let Ak (x : GoeUpTri N → ℝ) :=
    symmMatrixOfCoords (Function.update (Function.update x p 0) qk 0)
  let φ (x : GoeUpTri N → ℝ) (t : ℝ) : ℝ :=
    deriv twEdgeCut₁ (edgeResolventInt (Ak x + t • Matrix.symmElementary i k) E₁ E₂ η₂)
  let g (x : GoeUpTri N → ℝ) (t : ℝ) : ℂ :=
    ((φ x t : ℝ) : ℂ) * (Ak x + t • Matrix.symmElementary i k - z • 1)⁻¹ k j
  let h (x : GoeUpTri N → ℝ) (t : ℝ) : ℂ :=
    ((φ x t : ℝ) : ℂ) * (Ak x + t • Matrix.symmElementary i k - z • 1)⁻¹ i j
  have hBk : (Matrix.symmElementary i k).IsHermitian := Matrix.isHermitian_symmElementary i k
  have hφ_cd (x : GoeUpTri N → ℝ) : ContDiff ℝ 2 (φ x) :=
    contDiff_deriv_edgeCutoff_comp (symmMatrixOfCoords_isHermitian _) i k E₁ E₂ hη₂
  have hψ_cd (x : GoeUpTri N → ℝ) (a : Fin N) :
      ContDiff ℝ 2 (fun t : ℝ ↦
        (Ak x + t • Matrix.symmElementary i k - z • 1)⁻¹ a j) := by
    simpa only [Matrix.perturbedResolvent_def] using
      (Matrix.contDiff_perturbedResolvent_apply (symmMatrixOfCoords_isHermitian _)
        hBk hz_ne a j).of_le (by simp)
  have hg_cd (x : GoeUpTri N → ℝ) : ContDiff ℝ 2 (g x) :=
    (Complex.ofRealCLM.contDiff.comp (hφ_cd x)).mul (hψ_cd x k)
  have hh_cd (x : GoeUpTri N → ℝ) : ContDiff ℝ 2 (h x) :=
    (Complex.ofRealCLM.contDiff.comp (hφ_cd x)).mul (hψ_cd x i)
  have hrem_good (x : GoeUpTri N → ℝ) (hx : x ∈ Good) :
      ‖deriv (g x) 0 - (-m * h x 0)‖ ≤ (5 * 10 ^ 5) * Cq * Ψ ^ 2 := by
    have hreal_Ak (a b : Fin N) : (Ak x a b).im = 0 :=
      (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_symmMatrixOfCoords N) _ a b
    have h1 := (norm_deriv_g_sub_neg_m_h_le (symmMatrixOfCoords_isHermitian _) hreal_Ak i j k
      hp_ne hkj E₁ E₂ E hE hη₂ (hη.trans hη₁1) hCq hCq_bd).2 Ψ hΨ0 hΨ1 fun E' hE' ↦
        good_pert_two_coord hB0 hB hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ1 hΛΨ hE₁ hE₂ hx.1 hx.2 p qk
          (s := 0) (by rw [abs_zero]; exact hB0) E' hE'
    simpa [g, h, φ, Ak, zero_smul, add_zero] using h1
  have hrem_det (x : GoeUpTri N → ℝ) :
      ‖deriv (g x) 0 - (-m * h x 0)‖ ≤ 5 * Cq * η₂⁻¹ ^ 3 := by
    have hreal_Ak (a b : Fin N) : (Ak x a b).im = 0 :=
      (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_symmMatrixOfCoords N) _ a b
    have h1 := (norm_deriv_g_sub_neg_m_h_le (symmMatrixOfCoords_isHermitian _) hreal_Ak i j k
      hp_ne hkj E₁ E₂ E hE hη₂ (hη.trans hη₁1) hCq hCq_bd).1
    simpa [g, h, φ, Ak, zero_smul, add_zero] using h1
  have hν_upd : Function.update ν qk (ν qk) = ν := Function.update_eq_self qk ν
  let f1 : (GoeUpTri N → ℝ) → ℂ :=
    fun x ↦ A x i k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k j)
  let f2 : (GoeUpTri N → ℝ) → ℂ := fun x ↦ ((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ i j
  have hf1_int : Integrable f1 (Measure.pi (Function.update ν qk (ν qk))) := by
    rw [hν_upd]; exact hint_k
  have hf2_int : Integrable f2 (Measure.pi (Function.update ν qk (ν qk))) := by
    rw [hν_upd]; exact (hqG i j).2.2
  have hpt_g (x : GoeUpTri N → ℝ) (t : ℝ) :
      f1 (Function.update x qk t) = (t : ℂ) * g x t := by
    dsimp only [f1, g, φ, q1]; rw [hA_ik, Function.update_self, hAk_upd x t]
  have hpt_h (x : GoeUpTri N → ℝ) (t : ℝ) : f2 (Function.update x qk t) = h x t := by
    dsimp only [f2, h, φ, q1]; rw [hAk_upd x t]
  have hI_k : ∫ x, f1 x ∂P = ∫ x, (∫ t, (t : ℂ) * g x t ∂(ν qk)) ∂P := by
    have h1 := integral_pi_update_eq_integral_integral (F := f1) ν qk (ν qk) hf1_int
    rw [hν_upd] at h1; rw [h1]
    exact integral_congr_ae (.of_forall fun x ↦
      integral_congr_ae (.of_forall fun t ↦ hpt_g x t))
  have hW_k : ∫ x, f2 x ∂P = ∫ x, (∫ t, h x t ∂(ν qk)) ∂P := by
    have h1 := integral_pi_update_eq_integral_integral (F := f2) ν qk (ν qk) hf2_int
    rw [hν_upd] at h1; rw [h1]
    exact integral_congr_ae (.of_forall fun x ↦
      integral_congr_ae (.of_forall fun t ↦ hpt_h x t))
  have hint_in1 : Integrable (fun x ↦ ∫ t, (t : ℂ) * g x t ∂(ν qk)) P :=
    (((measurePreserving_update_prod_pi_replace ν qk (ν qk)).integrable_comp_of_integrable
      hf1_int).integral_prod_left).congr (.of_forall fun x ↦
      integral_congr_ae (.of_forall fun t ↦ hpt_g x t))
  have hint_in2 : Integrable (fun x ↦ ∫ t, h x t ∂(ν qk)) P :=
    (((measurePreserving_update_prod_pi_replace ν qk (ν qk)).integrable_comp_of_integrable
      hf2_int).integral_prod_left).congr (.of_forall fun x ↦
      integral_congr_ae (.of_forall fun t ↦ hpt_h x t))
  change ‖∫ x, f1 x ∂P - (-m * (vk : ℂ)) * ∫ x, f2 x ∂P‖ ≤ _
  rw [hI_k, hW_k, ← integral_const_mul, ← integral_sub hint_in1 (hint_in2.const_mul _)]
  have hvk_nn : 0 ≤ vk := integral_nonneg fun _ ↦ sq_nonneg _
  have hvk_ub : vk ≤ c₂ / (N : ℝ) := hvar_ub qk
  have hsplit_tri (x : GoeUpTri N → ℝ) :
      ‖(∫ t, (t : ℂ) * g x t ∂(ν qk)) - (-m * (vk : ℂ)) * ∫ t, h x t ∂(ν qk)‖ ≤
        ‖(∫ t, (t : ℂ) * g x t ∂(ν qk)) - (vk : ℂ) * deriv (g x) 0‖ +
        vk * ‖deriv (g x) 0 - (-m * h x 0)‖ +
        vk * ‖∫ t, h x t ∂(ν qk) - h x 0‖ := by
    rw [show (∫ t, (t : ℂ) * g x t ∂(ν qk)) - (-m * (vk : ℂ)) * ∫ t, h x t ∂(ν qk) =
        ((∫ t, (t : ℂ) * g x t ∂(ν qk)) - (vk : ℂ) * deriv (g x) 0) +
        (vk : ℂ) * (deriv (g x) 0 - (-m * h x 0)) -
        (-m * (vk : ℂ)) * (∫ t, h x t ∂(ν qk) - h x 0) by ring]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hvk_nn]
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hvk_nn]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hvk_nn hm_norm) (norm_nonneg _)
  set cM : ℝ := (c₂ + m₃_c + 1) ^ 2
  have hc_le1 : m₃_c ≤ cM := by dsimp only [cM]; nlinarith
  have hc_le2 : c₂ ≤ cM := by dsimp only [cM]; nlinarith
  have hc_le3 : c₂ ^ 2 ≤ cM := by dsimp only [cM]; nlinarith
  have hNsq : (N : ℝ)⁻¹ ^ 2 = (N : ℝ) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hNpos.le, Real.rpow_two, inv_pow]
  set Cg := (3 * 10 ^ 9) * Cq * cM *
    ((N : ℝ)⁻¹ * Ψ ^ 2 + (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ + (N : ℝ) ^ (-(2 : ℝ)))
  set Cb := 100 * Cq * cM * (N : ℝ)⁻¹ * η₂⁻¹ ^ 3
  refine (norm_integral_le_of_good_bad (Good := Good) (Cg := Cg) (Cb := Cb) (p_bad := p_bad)
    (by positivity) (by positivity) hGood_bad (fun x hx ↦ ?_) (fun x ↦ ?_)).trans ?_
  · have hreal_Ak (a b : Fin N) : (Ak x a b).im = 0 :=
      (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_symmMatrixOfCoords N) _ a b
    have hpp (s : ℝ) (hs : s ∈ Icc (-B) B) :=
      phi_psi_good_bounds (symmMatrixOfCoords_isHermitian _) hreal_Ak i j k hp_ne hkj
        E₁ E₂ E hE hη₂ hΨ0 hΨ1 hCq hCq_bd s fun E' hE' ↦ by
          have hp := good_pert_two_coord hB0 hB hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ1
            hΛΨ hE₁ hE₂ hx.1 hx.2 p qk (s := s) (abs_le.mpr hs) E' hE'
          rw [← hAk_eq x s]; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
    have hp1 := norm_integral_complex_taylor1_mul (hg_cd x) hB0 (hνB qk) (hmean qk)
      (fun s hs ↦ (hpp s hs).2.2 k hkj)
    have hp3 := norm_integral_complex_taylor1_sub (hh_cd x) hB0 (hνB qk) (hmean qk)
      (fun s hs ↦ (hpp s hs).2.2 i hp_ne)
    have ht1 : ‖(∫ t, (t : ℂ) * g x t ∂(ν qk)) - (vk : ℂ) * deriv (g x) 0‖ ≤
        (2.1 * 10 ^ 9) * Cq * cM * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ) :=
      calc _ ≤ (2.1 * 10 ^ 9 * Cq * Ψ) * (m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2)) :=
            hp1.trans (mul_le_mul_of_nonneg_left (hm3_ub qk) (by positivity))
        _ = m₃_c * ((2.1 * 10 ^ 9) * Cq * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ)) := by ring
        _ ≤ cM * ((2.1 * 10 ^ 9) * Cq * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ)) :=
            mul_le_mul_of_nonneg_right hc_le1 (by positivity)
        _ = _ := by ring
    have ht2 : vk * ‖deriv (g x) 0 - (-m * h x 0)‖ ≤
        (5 * 10 ^ 5) * Cq * cM * ((N : ℝ)⁻¹ * Ψ ^ 2) :=
      calc _ ≤ (c₂ / (N : ℝ)) * ((5 * 10 ^ 5) * Cq * Ψ ^ 2) :=
            mul_le_mul hvk_ub (hrem_good x hx) (norm_nonneg _) (by positivity)
        _ = c₂ * ((5 * 10 ^ 5) * Cq * ((N : ℝ)⁻¹ * Ψ ^ 2)) := by rw [div_eq_mul_inv]; ring
        _ ≤ cM * ((5 * 10 ^ 5) * Cq * ((N : ℝ)⁻¹ * Ψ ^ 2)) :=
            mul_le_mul_of_nonneg_right hc_le2 (by positivity)
        _ = _ := by ring
    have ht3 : vk * ‖∫ t, h x t ∂(ν qk) - h x 0‖ ≤
        (2.1 * 10 ^ 9) * Cq * cM * (N : ℝ) ^ (-(2 : ℝ)) := by
      have hΨ1' : Ψ ≤ 1 := by linarith only [hΨ1]
      calc _ ≤ (c₂ / (N : ℝ)) * ((2.1 * 10 ^ 9 * Cq * Ψ) * (c₂ / (N : ℝ))) :=
            mul_le_mul hvk_ub (hp3.trans (mul_le_mul_of_nonneg_left hvk_ub (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = (c₂ ^ 2 * Ψ) * ((2.1 * 10 ^ 9) * Cq * (N : ℝ)⁻¹ ^ 2) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (cM * 1) * ((2.1 * 10 ^ 9) * Cq * (N : ℝ)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hc_le3 hΨ1' hΨ0.le (by positivity)) (by positivity)
        _ = (2.1 * 10 ^ 9) * Cq * cM * (N : ℝ) ^ (-(2 : ℝ)) := by rw [mul_one, hNsq]; ring
    refine (hsplit_tri x).trans ?_; dsimp only [Cg]
    have ha : 0 ≤ Cq * cM * ((N : ℝ)⁻¹ * Ψ ^ 2) := by positivity
    have hb : 0 ≤ Cq * cM * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ) := by positivity
    have hc : 0 ≤ Cq * cM * (N : ℝ) ^ (-(2 : ℝ)) := by positivity
    linarith only [ht1, ht2, ht3, ha, hb, hc]
  · have hp1 := norm_integral_complex_taylor1_mul (hg_cd x) hB0 (hνB qk) (hmean qk)
      (fun s _ ↦ ((phi_psi_det_bounds (symmMatrixOfCoords_isHermitian _) i j k E₁ E₂ E
        hη₂ hCq hCq_bd s).2.2 k).2.2)
    have hp3 := norm_integral_complex_taylor1_sub (hh_cd x) hB0 (hνB qk) (hmean qk)
      (fun s _ ↦ ((phi_psi_det_bounds (symmMatrixOfCoords_isHermitian _) i j k E₁ E₂ E
        hη₂ hCq hCq_bd s).2.2 i).2.2)
    have hN32 : (N : ℝ) ^ (-(3 : ℝ) / 2) ≤ (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hNinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have ht1 : ‖(∫ t, (t : ℂ) * g x t ∂(ν qk)) - (vk : ℂ) * deriv (g x) 0‖ ≤
        28 * Cq * cM * (N : ℝ)⁻¹ * η₂⁻¹ ^ 3 :=
      calc _ ≤ (28 * Cq * η₂⁻¹ ^ 3) * (m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2)) :=
            hp1.trans (mul_le_mul_of_nonneg_left (hm3_ub qk) (by positivity))
        _ ≤ (28 * Cq * η₂⁻¹ ^ 3) * (cM * (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hc_le1 hN32 (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    have ht2 : vk * ‖deriv (g x) 0 - (-m * h x 0)‖ ≤
        5 * Cq * cM * (N : ℝ)⁻¹ * η₂⁻¹ ^ 3 :=
      calc _ ≤ (c₂ * (N : ℝ)⁻¹) * (5 * Cq * η₂⁻¹ ^ 3) :=
            mul_le_mul (by rw [← div_eq_mul_inv]; exact hvk_ub) (hrem_det x)
              (norm_nonneg _) (by positivity)
        _ ≤ (cM * (N : ℝ)⁻¹) * (5 * Cq * η₂⁻¹ ^ 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_le2 (by positivity)) (by positivity)
        _ = _ := by ring
    have ht3 : vk * ‖∫ t, h x t ∂(ν qk) - h x 0‖ ≤
        28 * Cq * cM * (N : ℝ)⁻¹ * η₂⁻¹ ^ 3 :=
      calc _ ≤ (c₂ * (N : ℝ)⁻¹) * ((28 * Cq * η₂⁻¹ ^ 3) * (c₂ * (N : ℝ)⁻¹)) :=
            mul_le_mul (by rw [← div_eq_mul_inv]; exact hvk_ub)
              (hp3.trans (mul_le_mul_of_nonneg_left
                (by rw [← div_eq_mul_inv]; exact hvk_ub) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = (c₂ ^ 2 * (N : ℝ)⁻¹) * (28 * Cq * (N : ℝ)⁻¹ * η₂⁻¹ ^ 3) := by ring
        _ ≤ (cM * 1) * (28 * Cq * (N : ℝ)⁻¹ * η₂⁻¹ ^ 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hc_le3 hNinv1 (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    refine (hsplit_tri x).trans ?_; dsimp only [Cb]
    have hnn : 0 ≤ Cq * cM * (N : ℝ)⁻¹ * η₂⁻¹ ^ 3 := by positivity
    linarith only [ht1, ht2, ht3, hnn]
  · dsimp only [Cg, Cb]
    have hnn : 0 ≤ Cq * cM * ((N : ℝ)⁻¹ * η₂⁻¹ ^ 3 * p_bad) := by positivity
    linarith only [hnn]

/-- **1-step resolvent/cumulant killing of `E[q'(X(A)) G_{ij}(A)]`**: using the resolvent
identity and `1 < ‖z + m_sc(z)‖`, reduces the leading `O(Ψ)` bound to
`O(Ψ^2 + N^(-1/2) Ψ + N^(-1))`. -/
theorem norm_integral_deriv_edgeCutoff_mul_green_le {N : ℕ} (hN : 1 ≤ N)
    {c₂ c₃ B κ η₁ η₂ δ₁ Ψ m₃_c p_bad : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (hB0 : 0 ≤ B) (hB : 50 * B ≤ 1 / 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (hη₁1 : η₁ ≤ 1)
    (hδ₁0 : 0 ≤ δ₁) (hΨ0 : 0 < Ψ) (hΨ1 : 13 * Ψ ≤ 1 / 2)
    (hΛΨ : 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ)
    (hm₃_c : 0 ≤ m₃_c) (hp_bad : 0 ≤ p_bad)
    (E₁ E₂ E : ℝ) (hE₁ : |E₁ - 2| ≤ κ) (hE₂ : |E₂ - 2| ≤ κ)
    (hE : E ∈ ({E₁, E₂} : Finset ℝ))
    (ν : GoeUpTri N → Measure ℝ) [∀ q, IsProbabilityMeasure (ν q)]
    (hνB : ∀ q, ∀ᵐ t ∂(ν q), |t| ≤ B) (hmean : ∀ q, ∫ t, t ∂(ν q) = 0)
    (hvar_ub : ∀ q, ∫ t, t ^ 2 ∂(ν q) ≤ c₂ / (N : ℝ))
    (hm3_ub : ∀ q, ∫ t, |t| ^ 3 ∂(ν q) ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2))
    (hrow : ∀ i : Fin N, |∑ k : Fin N,
      (∫ t, t ^ 2 ∂(ν (if h : i ≤ k then ⟨(i, k), h⟩
        else ⟨(k, i), le_of_not_ge h⟩))) - 1| ≤ c₃ / (N : ℝ))
    (hSLL : (Measure.pi ν).real {x | ¬ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
          else 0)‖ ≤ δ₁} ≤ p_bad)
    (p : GoeUpTri N) (hp_ne : p.val.1 ≠ p.val.2)
    {Cq : ℝ} (hCq : 1 ≤ Cq)
    (hCq_bd : ∀ r ≤ 5, ∀ u : ℝ, |iteratedDeriv r twEdgeCut₁ u| ≤ Cq) :
    let P := Measure.pi ν
    let A (x : GoeUpTri N → ℝ) := symmMatrixOfCoords (Function.update x p 0)
    let z : ℂ := ⟨E, η₂⟩
    ‖∫ x, ((deriv twEdgeCut₁ (edgeResolventInt (A x) E₁ E₂ η₂) : ℝ) : ℂ) *
        (A x - z • 1)⁻¹ p.val.1 p.val.2 ∂P‖ ≤
      (4 * 10 ^ 9) * Cq * (c₂ + c₃ + m₃_c + 1) ^ 2 *
        (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad) := by
  intro P A z
  set i := p.val.1; set j := p.val.2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hη₂_inv1 : 1 ≤ η₂⁻¹ := (one_le_inv₀ hη₂).mpr (hη.trans hη₁1)
  have hη₂_inv_le3 : η₂⁻¹ ≤ η₂⁻¹ ^ 3 := by nlinarith [sq_nonneg η₂⁻¹]
  have hz_ne : z.im ≠ 0 := by simp [z, hη₂.ne']
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_norm : ‖m‖ ≤ 1 := (tw_norm_resTrans_sc_lt_one₁ (z := z) hη₂).le
  set q1 : (GoeUpTri N → ℝ) → ℝ := fun x ↦
    deriv twEdgeCut₁ (edgeResolventInt (A x) E₁ E₂ η₂)
  set W : ℂ := ∫ x, ((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ i j ∂P
  set Good : Set (GoeUpTri N → ℝ) := {x | (∀ q : GoeUpTri N, |x q| ≤ B) ∧
    ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩ else 0)‖ ≤ δ₁}
  have hGood_bad : P.real Goodᶜ ≤ p_bad := good_event_compl_le hνB hSLL
  have hq1_bd (x : GoeUpTri N → ℝ) : |q1 x| ≤ Cq := by
    simpa [q1, iteratedDeriv_one] using hCq_bd 1 (by norm_num) _
  have hG_A_bd (x : GoeUpTri N → ℝ) (a b : Fin N) :
      ‖(A x - z • 1)⁻¹ a b‖ ≤ η₂⁻¹ := by
    simpa [z, abs_of_pos hη₂] using
      (symmMatrixOfCoords_isHermitian _).norm_inv_sub_smul_one_apply_le (z := z) hz_ne a b
  let pk (k : Fin N) : GoeUpTri N :=
    if h : i ≤ k then ⟨(i, k), h⟩ else ⟨(k, i), le_of_not_ge h⟩
  have hW_bd : ‖W‖ ≤ 13 * Cq * Ψ + Cq * η₂⁻¹ * p_bad := by
    refine norm_integral_le_of_good_bad (by positivity) (by positivity) hGood_bad
      (fun x hx ↦ ?_) (fun x ↦ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hG := good_pert_two_coord hB0 hB hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ1
        hΛΨ hE₁ hE₂ hx.1 hx.2 p (pk i) (s := (Function.update x p 0) (pk i)) (by
          by_cases h : pk i = p
          · rw [h, Function.update_self, abs_zero]; exact hB0
          · rw [Function.update_of_ne h]; exact hx.1 _) E hE
      rw [Function.update_eq_self] at hG
      exact (mul_le_mul (hq1_bd x) (hG.2.2.2 i j hp_ne) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hq1_bd x) (hG_A_bd x i j) (norm_nonneg _) (by positivity)
  have hres_id (x : GoeUpTri N → ℝ) :
      z * (A x - z • 1)⁻¹ i j =
        ∑ k ∈ Finset.univ.erase j, A x i k * (A x - z • 1)⁻¹ k j := by
    have hunit : IsUnit (A x - z • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp
      ((symmMatrixOfCoords_isHermitian _).isUnit_sub_smul_one_of_im_ne_zero hz_ne)
    have hmul : ((A x - z • 1) * (A x - z • 1)⁻¹) i j = 0 := by
      rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_apply_ne hp_ne]
    rw [Matrix.mul_apply] at hmul
    have hpt (k : Fin N) : (A x - z • 1) i k * (A x - z • 1)⁻¹ k j =
        A x i k * (A x - z • 1)⁻¹ k j -
          (if i = k then z * (A x - z • 1)⁻¹ k j else 0) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hmul
    have hAj : A x i j = 0 := by
      dsimp only [A]; rw [symmMatrixOfCoords_apply_of_le _ p.property]
      change ((Function.update x p 0 p : ℝ) : ℂ) = 0; simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hAj, zero_mul, zero_add] at hmul
    exact (sub_eq_zero.mp hmul).symm
  set v : Fin N → ℝ := fun k ↦ ∫ t, t ^ 2 ∂(ν (pk k))
  have hv_nn (k : Fin N) : 0 ≤ v k := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_ub (k : Fin N) : v k ≤ c₂ / (N : ℝ) := hvar_ub (pk k)
  set cM : ℝ := (c₂ + m₃_c + 1) ^ 2
  have hk_step (k : Fin N) (hkj : k ≠ j) :=
    norm_integral_deriv_edgeCutoff_mul_green_k_step hN hc₂ hB0 hB hκ0 hκ1 hη₂ hη hη₁1
      hδ₁0 hΨ0 hΨ1 hΛΨ hm₃_c hp_bad E₁ E₂ E hE₁ hE₂ hE ν hνB hmean hvar_ub hm3_ub
      hSLL p hp_ne hCq hCq_bd k hkj
  have hzW_eq : z * W = ∑ k ∈ Finset.univ.erase j,
      ∫ x, A x i k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k j) ∂P := by
    rw [show z * W = ∫ x, z * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ i j) ∂P from
      (integral_const_mul z _).symm,
      ← integral_finsetSum _ fun k hk ↦ (hk_step k (Finset.mem_erase.mp hk).1).1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    calc z * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ i j)
        = ((q1 x : ℝ) : ℂ) * (z * (A x - z • 1)⁻¹ i j) := by ring
      _ = ((q1 x : ℝ) : ℂ) *
            ∑ k ∈ Finset.univ.erase j, A x i k * (A x - z • 1)⁻¹ k j := by rw [hres_id x]
      _ = ∑ k ∈ Finset.univ.erase j,
            A x i k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  set S_row : ℝ := ∑ k ∈ Finset.univ.erase j, v k
  set S_bd : ℝ :=
    Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad
  have hsum_diff : ‖z * W - (-m * (S_row : ℂ)) * W‖ ≤ (3 * 10 ^ 9) * Cq * cM * S_bd := by
    have hrew : z * W - (-m * (S_row : ℂ)) * W =
        ∑ k ∈ Finset.univ.erase j,
          (∫ x, A x i k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k j) ∂P -
            (-m * (v k : ℂ)) * W) := by
      rw [hzW_eq, Finset.sum_sub_distrib]; congr 1
      dsimp only [S_row]; rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hrew]
    have hcard_le : ((Finset.univ.erase j : Finset (Fin N)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast
        (Finset.card_erase_le.trans (by simp : (Finset.univ : Finset (Fin N)).card ≤ N))
    calc ‖∑ k ∈ Finset.univ.erase j, _‖
        ≤ ∑ k ∈ Finset.univ.erase j,
            ‖∫ x, A x i k * (((q1 x : ℝ) : ℂ) * (A x - z • 1)⁻¹ k j) ∂P -
              (-m * (v k : ℂ)) * W‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase j,
            ((3 * 10 ^ 9) * Cq * cM *
              ((N : ℝ)⁻¹ * Ψ ^ 2 + (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ +
                (N : ℝ) ^ (-(2 : ℝ)) + (N : ℝ)⁻¹ * η₂⁻¹ ^ 3 * p_bad)) :=
          Finset.sum_le_sum fun k hk ↦ (hk_step k (Finset.mem_erase.mp hk).1).2
      _ = ((Finset.univ.erase j : Finset (Fin N)).card : ℝ) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (3 * 10 ^ 9) * Cq * cM * S_bd := by
          have hN1' : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
          have hN2 : (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            calc (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2)
                = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by rw [Real.rpow_one]
              _ = (N : ℝ) ^ ((1 : ℝ) + -(3 : ℝ) / 2) := (Real.rpow_add hNpos _ _).symm
              _ = (N : ℝ) ^ (-(1 : ℝ) / 2) := by ring_nf
          have hN3 : (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) = (N : ℝ)⁻¹ := by
            calc (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ))
                = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) := by rw [Real.rpow_one]
              _ = (N : ℝ) ^ ((1 : ℝ) + -(2 : ℝ)) := (Real.rpow_add hNpos _ _).symm
              _ = (N : ℝ)⁻¹ := by
                  rw [show (1 : ℝ) + -(2 : ℝ) = -1 by ring, Real.rpow_neg_one]
          dsimp only [S_bd]
          linear_combination ((3 * 10 ^ 9) * Cq * cM * Ψ ^ 2) * hN1' +
            ((3 * 10 ^ 9) * Cq * cM * Ψ) * hN2 + ((3 * 10 ^ 9) * Cq * cM) * hN3 +
            ((3 * 10 ^ 9) * Cq * cM * η₂⁻¹ ^ 3 * p_bad) * hN1'
  have hSrow_sub : |1 - S_row| ≤ (c₂ + c₃) / (N : ℝ) := by
    have htot : ∑ k : Fin N, v k = v j + S_row :=
      (Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)).symm
    rw [show 1 - S_row = v j - (∑ k : Fin N, v k - 1) by linarith only [htot]]
    refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (hv_nn j)]
    have h1 := hv_ub j; have h2 := hrow i; linarith only [h1, h2, add_div c₂ c₃ (N : ℝ)]
  set cT : ℝ := (c₂ + c₃ + m₃_c + 1) ^ 2
  have hrow_term : ‖(m * ((1 - S_row : ℝ) : ℂ)) * W‖ ≤ Cq * cT * S_bd := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hW_simp : ‖W‖ ≤ Cq * (1 + η₂⁻¹ ^ 3 * p_bad) := by
      have h13 : 13 * Cq * Ψ ≤ Cq := by nlinarith only [hΨ1, hCq]
      have h3 : Cq * η₂⁻¹ * p_bad ≤ Cq * η₂⁻¹ ^ 3 * p_bad :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη₂_inv_le3 (by positivity)) hp_bad
      linarith only [hW_bd, h13, h3]
    have hNinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have hcc : c₂ + c₃ ≤ cT := by dsimp only [cT]; nlinarith only [hc₂, hc₃, hm₃_c]
    have h1 : ‖m‖ * |1 - S_row| * ‖W‖ ≤
        Cq * cT * ((N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad) :=
      calc ‖m‖ * |1 - S_row| * ‖W‖
          ≤ 1 * ((c₂ + c₃) / (N : ℝ)) * (Cq * (1 + η₂⁻¹ ^ 3 * p_bad)) :=
            mul_le_mul (mul_le_mul hm_norm hSrow_sub (abs_nonneg _) zero_le_one) hW_simp
              (norm_nonneg _) (by positivity)
        _ = Cq * (c₂ + c₃) * ((N : ℝ)⁻¹ + (N : ℝ)⁻¹ * (η₂⁻¹ ^ 3 * p_bad)) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ Cq * cT * ((N : ℝ)⁻¹ + 1 * (η₂⁻¹ ^ 3 * p_bad)) := by gcongr
        _ = Cq * cT * ((N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad) := by rw [one_mul]
    have h2 : (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad ≤ S_bd := by
      dsimp only [S_bd]; have : 0 ≤ Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ := by positivity
      linarith only [this]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hle_zm : ‖W‖ ≤ ‖(z + m) * W‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg W)
      (goe_one_lt_norm_add_resTrans_semicircleReal (z := z) hη₂).le
  have hc_mono : cM ≤ cT := by dsimp only [cM, cT]; nlinarith only [hc₂, hc₃, hm₃_c]
  have hA_le : ‖z * W - (-m * (S_row : ℂ)) * W‖ ≤ (3 * 10 ^ 9) * Cq * cT * S_bd :=
    hsum_diff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc_mono (by positivity)) (by dsimp only [S_bd]; positivity))
  have hzm_W : (z + m) * W =
      (z * W - (-m * (S_row : ℂ)) * W) + (m * ((1 - S_row : ℝ) : ℂ)) * W := by push_cast; ring
  have htot := (hle_zm.trans (by rw [hzm_W]; exact norm_add_le _ _)).trans
    (add_le_add hA_le hrow_term)
  have hnn : 0 ≤ Cq * cT * S_bd := by dsimp only [cT, S_bd]; positivity
  linarith only [htot, hnn]

end OneStepResolventKilling

end ProbabilityTheory
