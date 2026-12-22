module

public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonicUnit

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Complex Multiple Polylogarithms, Nielsen Polylogarithms, and Circular Integrals

Complex multiple polylogarithms (`MultipleZeta.multiplePolylog`), Nielsen polylogarithms
(`MultipleZeta.nielsenPolylog`), bridges to `MultipleZeta.polylog` and `TauCeti.Polylog.polylog`,
the logarithmic power identity, and circular and radial exponential derivative/integral recurrences.

## Main declarations

- `MultipleZeta.multiplePolylog`, `MultipleZeta.multiplePolylog_singleton_ofReal`,
  `MultipleZeta.multiplePolylog_singleton_eq_tauCeti`,
  `MultipleZeta.multiplePolylog_cons_replicate_one`, `MultipleZeta.nielsenPolylog`
- `MultipleZeta.multiplePolylog_replicate_one`,
  `MultipleZeta.hasDerivAt_multiplePolylog_replicate_one`,
  `MultipleZeta.hasDerivAt_multiplePolylog_cons_replicate_one`,
  `MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one`,
  `MultipleZeta.hasDerivAt_multiplePolylog_exp_I_mul`,
  `MultipleZeta.hasDerivAt_multiplePolylog_two_exp_I_mul`,
  `MultipleZeta.multiplePolylog_two_exp_I_mul_sub_zeta`,
  `MultipleZeta.hasDerivAt_multiplePolylog_ofReal_cons_replicate_one`,
  `MultipleZeta.hasDerivAt_multiplePolylog_exp_neg`,
  `MultipleZeta.multiplePolylog_two_exp_neg_sub_zeta`
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset Set
open scoped Topology

section ComplexMultiplePolylog

/-- Complex multiple polylogarithm $\mathrm{Li}_{s_1, \dots, s_k}(z)$, with
$\mathrm{Li}_{\varnothing}(z) = 1$. -/
noncomputable def multiplePolylog (s : List ℕ) (z : ℂ) : ℂ :=
  match s with
  | [] => 1
  | a :: rest => ∑' n : {n : Fin (a :: rest).length → ℕ // StrictAnti n},
      z ^ (n.val 0 + 1) * ∏ i : Fin (a :: rest).length, (1 / ((n.val i + 1 : ℂ) ^ (a :: rest)[i]))

/-- Explicit series definition of `MultipleZeta.multiplePolylog`. -/
theorem multiplePolylog_def (s : List ℕ) (z : ℂ) :
    multiplePolylog s z = match s with
      | [] => 1
      | a :: rest => ∑' n : {n : Fin (a :: rest).length → ℕ // StrictAnti n},
          z ^ (n.val 0 + 1) *
            ∏ i : Fin (a :: rest).length, (1 / ((n.val i + 1 : ℂ) ^ (a :: rest)[i])) := rfl

/-- At the empty index list, $\mathrm{Li}_{\varnothing}(z) = 1$. -/
@[simp, grind =] theorem multiplePolylog_nil (z : ℂ) : multiplePolylog [] z = 1 := rfl

/-- At $z = 0$ and nonempty $a :: \mathrm{rest}$, $\mathrm{Li}_{a, \mathrm{rest}}(0) = 0$. -/
@[simp, grind =] theorem multiplePolylog_zero (a : ℕ) (rest : List ℕ) :
    multiplePolylog (a :: rest) 0 = 0 := by
  rw [multiplePolylog_def]; simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero]

/-- At $z = 1$, $\mathrm{Li}_s(1) = (\zeta(s) : \mathbb{C})$. -/
@[simp, grind =] theorem multiplePolylog_one (s : List ℕ) :
    multiplePolylog s 1 = (multipleZeta s : ℂ) := by
  cases s with
  | nil => simp
  | cons a rest =>
    rw [multiplePolylog_def, multipleZeta_def, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by
      simp only [one_pow, one_mul, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast]

/-- In depth $1$, $\mathrm{Li}_a(z) = \sum_{n=0}^\infty z^{n+1} / (n+1)^a$. -/
@[simp, grind =] theorem multiplePolylog_singleton (a : ℕ) (z : ℂ) :
    multiplePolylog [a] z = ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ a) := by
  rw [multiplePolylog_def]; dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← strictAntiFinOneEquiv.tsum_eq]; refine tsum_congr fun n ↦ ?_; rw [Fin.prod_univ_one]
  simp only [strictAntiFinOneEquiv_apply, Fin.isValue, Fin.getElem_fin, Fin.val_zero,
    List.getElem_cons_zero, mul_one_div]

/-- Series formula for `multiplePolylog` on a nonempty index list $a :: \mathrm{rest}$. -/
theorem multiplePolylog_cons (a : ℕ) (rest : List ℕ) (z : ℂ) :
    multiplePolylog (a :: rest) z = ∑' n : {n : Fin (a :: rest).length → ℕ // StrictAnti n},
      z ^ (n.val 0 + 1) *
        ∏ i : Fin (a :: rest).length, (1 / ((n.val i + 1 : ℂ) ^ (a :: rest)[i])) := rfl

/-- Schwarz reflection symmetry: $\mathrm{Li}_s(\overline{z}) = \overline{\mathrm{Li}_s(z)}$. -/
@[simp] theorem multiplePolylog_conj (s : List ℕ) (z : ℂ) :
    multiplePolylog s (starRingEnd ℂ z) = starRingEnd ℂ (multiplePolylog s z) := by
  cases s with
  | nil => simp
  | cons a rest =>
    rw [multiplePolylog_cons, multiplePolylog_cons, Complex.conj_tsum]
    exact tsum_congr fun n ↦ by
      simp only [map_mul, map_pow, map_prod, map_div₀, map_one, map_add, map_natCast]

/-- On real arguments, depth-$1$ `multiplePolylog` coincides with `MultipleZeta.polylog`. -/
theorem multiplePolylog_singleton_ofReal (a : ℕ) (x : ℝ) :
    multiplePolylog [a] (x : ℂ) = (polylog a x : ℂ) := by
  rw [multiplePolylog_singleton, polylog_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

private lemma norm_nat_add_one_complex (n : ℕ) : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
  rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma multipleHarmonicUnit_div_le_two_pow (n r : ℕ) :
    multipleHarmonicUnit n r / (n + 1 : ℝ) ≤ 2 ^ r :=
  (multipleHarmonicUnit_div_le_boundedAntitoneSum n r).trans
    ((boundedAntitoneSum_le r n).trans (div_le_self (by positivity)
      (Real.sqrt_one.symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])))))

/-- Absolute summability of $\sum_{n=0}^\infty H_n^{[r]} z^{n+1} / (n+1)^k$ when
$(k \ge 2 \wedge \|z\| \le 1) \vee (k \ge 1 \wedge \|z\| < 1)$. -/
theorem summable_norm_multipleHarmonicUnit_mul_pow_div_pow {k : ℕ} {z : ℂ}
    (hkz : (2 ≤ k ∧ ‖z‖ ≤ 1) ∨ (1 ≤ k ∧ ‖z‖ < 1)) (r : ℕ) :
    Summable (fun n : ℕ ↦
      ‖(multipleHarmonicUnit n r : ℂ) * z ^ (n + 1) / ((n + 1 : ℂ) ^ k)‖) := by
  rcases hkz with ⟨hk, hz⟩ | ⟨hk, hz⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_multipleHarmonicUnit_div_pow hk r)
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (multipleHarmonicUnit_nonneg n r), norm_nat_add_one_complex]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (multipleHarmonicUnit_nonneg n r) (pow_le_one₀ (norm_nonneg z) hz))
      (by positivity)
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective
        (add_left_injective 1)).mul_left (2 ^ r : ℝ))
    have hpow_ge : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ k := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hk
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (multipleHarmonicUnit_nonneg n r), norm_nat_add_one_complex,
      mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left (multipleHarmonicUnit_nonneg n r) (by positivity) hpow_ge).trans
        (multipleHarmonicUnit_div_le_two_pow n r)) (pow_nonneg (norm_nonneg z) _)

/-- Complex summability of $\sum_{n=0}^\infty H_n^{[r]} z^{n+1} / (n+1)^k$ when
$(k \ge 2 \wedge \|z\| \le 1) \vee (k \ge 1 \wedge \|z\| < 1)$. -/
theorem summable_multipleHarmonicUnit_mul_pow_div_pow {k : ℕ} {z : ℂ}
    (hkz : (2 ≤ k ∧ ‖z‖ ≤ 1) ∨ (1 ≤ k ∧ ‖z‖ < 1)) (r : ℕ) :
    Summable (fun n : ℕ ↦ (multipleHarmonicUnit n r : ℂ) * z ^ (n + 1) / ((n + 1 : ℂ) ^ k)) :=
  (summable_norm_multipleHarmonicUnit_mul_pow_div_pow hkz r).of_norm

private def strictAntiSuccEquiv (r : ℕ) :
    {m : Fin (r + 1) → ℕ // StrictAnti m} ≃ Σ n : ℕ, {k : Fin r → Fin n // StrictAnti k} where
  toFun m := ⟨m.val 0, ⟨fun i ↦ ⟨m.val i.succ, m.property (Fin.succ_pos i)⟩,
    fun _ _ hij ↦ m.property (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i ↦ (p.2.val i).val), fun i₁ i₂ ↦ by
    refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
    · exact (lt_irrefl _ hi).elim
    · simp
    · exact (not_lt_of_ge (Fin.zero_le _) hi).elim
    · simp only [Fin.cons_succ]; exact p.2.property (Fin.succ_lt_succ_iff.mp hi)⟩
  left_inv _ := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

/-- Nielsen single-sum expansion: for $(k \ge 2 \wedge \|z\| \le 1) \vee
(k \ge 1 \wedge \|z\| < 1)$,
$\mathrm{Li}_{k, \{1\}^r}(z) = \sum_{n=0}^\infty H_n^{[r]} z^{n+1} / (n + 1)^k$. -/
theorem multiplePolylog_cons_replicate_one {k : ℕ} {z : ℂ}
    (hkz : (2 ≤ k ∧ ‖z‖ ≤ 1) ∨ (1 ≤ k ∧ ‖z‖ < 1)) (r : ℕ) :
    multiplePolylog (k :: List.replicate r 1) z =
      ∑' n : ℕ, (multipleHarmonicUnit n r : ℂ) * z ^ (n + 1) / ((n + 1 : ℂ) ^ k) := by
  have hlen : (k :: List.replicate r 1).length = r + 1 := by simp
  let e1 : {m : Fin (r + 1) → ℕ // StrictAnti m} ≃
      {m : Fin (k :: List.replicate r 1).length → ℕ // StrictAnti m} :=
    ⟨fun m ↦ ⟨fun i ↦ m.val (i.cast hlen), fun _ _ hij ↦ m.property hij⟩,
     fun m ↦ ⟨fun i ↦ m.val
         (i.cast hlen.symm), fun _ _ hij ↦ m.property hij⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g : (Σ n : ℕ, {m : Fin r → Fin n // StrictAnti m}) → ℂ := fun p ↦
    z ^ (p.1 + 1) * ((1 / ((p.1 + 1 : ℂ) ^ k)) * ∏ i : Fin r, (1 / (((p.2.val i : ℕ) + 1 : ℂ))))
  have hrewrite : multiplePolylog (k :: List.replicate r 1) z = ∑' p, g p := by
    rw [multiplePolylog_cons, ← e1.tsum_eq, ← (strictAntiSuccEquiv r).symm.tsum_eq]
    refine tsum_congr fun p ↦ ?_; dsimp only [g, Function.comp_apply]
    change z ^ (p.1 + 1) * _ = _; congr 1
    rw [← (finCongr hlen.symm).prod_comp, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) rfl (prod_congr rfl fun i _ ↦ ?_)
    simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, Fin.val_succ,
      List.getElem_cons_succ, List.getElem_replicate, pow_one]; rfl
  have hnorm_sum : Summable (fun p ↦ ‖g p‖) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable,
        (summable_norm_multipleHarmonicUnit_mul_pow_div_pow hkz r).congr fun n ↦ ?_⟩
    rw [tsum_fintype]
    simp_rw [show ∀ m : {m : Fin r → Fin n // StrictAnti m}, ‖g ⟨n, m⟩‖ =
        (‖z‖ ^ (n + 1) / ((n + 1 : ℝ) ^ k)) * ∏ i : Fin r, (1 / ((m.val i : ℕ) + 1 : ℝ))
      from fun m ↦ by
        dsimp only [g]; rw [norm_mul, norm_mul, norm_pow, norm_div, norm_one, norm_pow, norm_prod,
          norm_nat_add_one_complex, ← mul_assoc, mul_one_div]
        exact congrArg _ (prod_congr rfl fun _ _ ↦ by
          rw [norm_div, norm_one, norm_nat_add_one_complex])]
    rw [← mul_sum, ← multipleHarmonicUnit_eq_sum_strictAnti, norm_div, norm_mul, norm_pow,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (multipleHarmonicUnit_nonneg n r),
      norm_nat_add_one_complex]; ring
  rw [hrewrite, hnorm_sum.of_norm.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun n ↦ ?_; rw [tsum_fintype]; dsimp only [g]
  rw [← mul_sum, ← mul_sum, multipleHarmonicUnit_eq_sum_strictAnti n r]; push_cast; ring

private lemma image_exp_neg_Ioi : (fun u : ℝ ↦ Real.exp (-u)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
      by rw [neg_neg, Real.exp_log h0]⟩⟩

private lemma hasDerivWithinAt_exp_neg_Ioi : ∀ u ∈ Set.Ioi (0 : ℝ),
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Set.Ioi 0) u :=
  fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt

private lemma integrableOn_exp_neg_mul_pow (m : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ m) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)

private lemma integral_Ioi_pow_mul_exp_neg_mul_real (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(b * u))) = (Nat.factorial k : ℝ) / b ^ (k + 1) := by
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ by
      dsimp only; rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹), mul_assoc,
        inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm] :
      EqOn _ (fun u : ℝ ↦ (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k)) (Ioi 0)),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb,
    mul_zero, smul_eq_mul, show (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k.factorial : ℝ) by
      simpa only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using
        (Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)).symm,
    pow_succ, div_eq_mul_inv, mul_inv]; ring

/-- For $k \ge 0$ and $\|z\| \le 1$, $\mathrm{Li}_{k+2}(z)$ coincides with
`TauCeti.Polylog.polylog (k + 2 : ℕ) z`. -/
theorem multiplePolylog_singleton_add_two_eq_tauCeti (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    multiplePolylog [k + 2] z = TauCeti.Polylog.polylog ((k + 2 : ℕ) : ℤ) z := by
  rw [TauCeti.Polylog.polylog_nat_add_two, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← image_exp_neg_Ioi,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  let G : ℕ → ℝ → ℂ := fun n u ↦
    (z ^ (n + 1) / (n + 1 : ℂ)) * (((u ^ k * Real.exp (-((n + 1 : ℝ) * u)) : ℝ) : ℂ))
  have hcongr : EqOn
      (fun u : ℝ ↦ |-Real.exp (-u)| • (((-Real.log (Real.exp (-u)) : ℝ) : ℂ) ^ k *
        (-Complex.log (1 - (Real.exp (-u) : ℂ) * z)) / (Real.exp (-u) : ℂ)))
      (fun u : ℝ ↦ ∑' n : ℕ, G n u) (Ioi 0) := fun u hu ↦ by
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hnorm_lt : ‖(Real.exp (-u) : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
      exact (mul_le_of_le_one_right hexp_pos.le hz).trans_lt
        (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu]))
    have hlog := (TauCeti.Polylog.hasSum_polylog_one hnorm_lt).tsum_eq
    rw [TauCeti.Polylog.polylog_one] at hlog; dsimp only [G]
    rw [abs_neg, abs_of_pos hexp_pos, Real.log_exp, neg_neg, Complex.real_smul,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hexp_pos.ne'), ← hlog, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [mul_pow, show (Real.exp (-u) : ℂ) ^ (n + 1) = (Real.exp (-((n + 1 : ℝ) * u)) : ℂ) by
      rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring]; push_cast; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hG_int : ∀ n : ℕ, MeasureTheory.IntegrableOn (G n) (Ioi 0) := fun n ↦ by
    have hb : (0 : ℝ) < n + 1 := by positivity
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb).mpr
      (by simpa only [mul_zero] using integrableOn_exp_neg_mul_pow k)
    refine ((MeasureTheory.IntegrableOn.congr_fun (hcomp.const_mul ((n + 1 : ℝ) ^ k)⁻¹)
      (fun u _ ↦ ?_) measurableSet_Ioi).ofReal).const_mul _
    change ((n + 1 : ℝ) ^ k)⁻¹ * (Real.exp (-((n + 1 : ℝ) * u)) * ((n + 1 : ℝ) * u) ^ k) =
      u ^ k * Real.exp (-((n + 1 : ℝ) * u))
    rw [mul_pow, ← mul_assoc, mul_comm (((n + 1 : ℝ) ^ k)⁻¹), mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm]
  have hG_sum : Summable fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖G n u‖ := by
    simp_rw [show ∀ n : ℕ, (∫ u in Ioi (0 : ℝ), ‖G n u‖) =
        (Nat.factorial k : ℝ) * (‖z‖ ^ (n + 1) / ((n + 1 : ℝ) ^ (k + 2))) from fun n ↦ by
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ by
          dsimp only [G]; rw [norm_mul, norm_div, norm_pow, norm_nat_add_one_complex,
            Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le k)
              (Real.exp_pos _).le)] : EqOn _
          (fun u ↦ (‖z‖ ^ (n + 1) / (n + 1 : ℝ)) *
            (u ^ k * Real.exp (-((n + 1 : ℝ) * u)))) (Ioi 0)),
        MeasureTheory.integral_const_mul, integral_Ioi_pow_mul_exp_neg_mul_real k hn_pos,
        pow_succ' (n + 1 : ℝ) (k + 1)]; field_simp [hn_pos.ne']]
    exact (summable_polylog_of_abs_le_one (k := k + 2) (by omega)
      (by rwa [abs_of_nonneg (norm_nonneg z)])).mul_left (Nat.factorial k : ℝ)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum, ← tsum_mul_left,
    multiplePolylog_singleton]
  refine (tsum_congr fun n ↦ ?_).symm; dsimp only [G]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
    integral_Ioi_pow_mul_exp_neg_mul_real k (by positivity : (0 : ℝ) < n + 1)]
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  push_cast; rw [pow_succ' (n + 1 : ℂ) (k + 1)]; field_simp [hfac, hn]

/-- On $\{|z| < 1\}$, depth-$1$ `multiplePolylog` coincides with `TauCeti.Polylog.polylog`. -/
theorem multiplePolylog_singleton_eq_tauCeti {a : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    multiplePolylog [a] z = TauCeti.Polylog.polylog (a : ℤ) z := by
  rcases a with _ | _ | k
  · rw [multiplePolylog_singleton, Nat.cast_zero, TauCeti.Polylog.polylog_zero_weight]
    simp_rw [pow_zero, div_one, pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
  · rw [multiplePolylog_singleton, Nat.cast_one]
    simpa only [zero_add, pow_one] using (TauCeti.Polylog.hasSum_polylog_one hz).tsum_eq
  · exact multiplePolylog_singleton_add_two_eq_tauCeti k hz.le

/-- Nielsen generalized polylogarithm $S_{n, p}(z) = \mathrm{Li}_{n + 1, \{1\}^{p - 1}}(z)$ for
$p \ge 1$, with $S_{n, 0}(z) = 0$. -/
noncomputable def nielsenPolylog (n p : ℕ) (z : ℂ) : ℂ :=
  match p with
  | 0 => 0
  | p' + 1 => multiplePolylog ((n + 1) :: List.replicate p' 1) z

/-- Explicit definition of `MultipleZeta.nielsenPolylog`. -/
theorem nielsenPolylog_def (n p : ℕ) (z : ℂ) :
    nielsenPolylog n p z = match p with
      | 0 => 0
      | p' + 1 => multiplePolylog ((n + 1) :: List.replicate p' 1) z := rfl

/-- At $p = 0$, $S_{n, 0}(z) = 0$. -/
@[simp, grind =] theorem nielsenPolylog_zero_right (n : ℕ) (z : ℂ) : nielsenPolylog n 0 z = 0 := rfl

/-- At $p + 1$, $S_{n, p+1}(z) = \mathrm{Li}_{n + 1, \{1\}^p}(z)$. -/
@[simp, grind =] theorem nielsenPolylog_succ_right (n p : ℕ) (z : ℂ) :
    nielsenPolylog n (p + 1) z = multiplePolylog ((n + 1) :: List.replicate p 1) z := rfl

/-- At $p = 1$, $S_{n, 1}(z) = \mathrm{Li}_{n + 1}(z)$. -/
@[simp, grind =] theorem nielsenPolylog_one_right (n : ℕ) (z : ℂ) :
    nielsenPolylog n 1 z = multiplePolylog [n + 1] z := rfl

/-- At $z = 0$, $S_{n, p}(0) = 0$. -/
@[simp, grind =] theorem nielsenPolylog_zero (n p : ℕ) : nielsenPolylog n p 0 = 0 := by
  cases p <;> simp

end ComplexMultiplePolylog

section DerivativesAndCircularIntegrals

private lemma multipleHarmonicUnit_le_two_pow_mul (n r : ℕ) :
    multipleHarmonicUnit n r ≤ 2 ^ r * (n + 1 : ℝ) :=
  (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp (multipleHarmonicUnit_div_le_two_pow n r)

private lemma summable_mul_nat_add_one_geom {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * R ^ n) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := R) (by rwa [Real.norm_of_nonneg hR0])
  have h2 : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * R ^ (n + 1)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      h.summable.comp_injective (add_left_injective 1)
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · exact (summable_nat_add_iff 1).mp (by simp [zero_pow (Nat.succ_ne_zero _)])
  · exact (h2.mul_left R⁻¹).congr fun n ↦ by
      rw [pow_succ', ← mul_assoc, mul_comm R⁻¹ (n + 1 : ℝ), mul_assoc,
        inv_mul_cancel_left₀ hRpos.ne']

private lemma hasDerivAt_tsum_multipleHarmonicUnit {k : ℕ} (hk : 1 ≤ k) (r : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasDerivAt
      (fun w : ℂ ↦ ∑' n : ℕ, (multipleHarmonicUnit n r : ℂ) * w ^ (n + 1) / ((n + 1 : ℂ) ^ k))
      (∑' n : ℕ, (multipleHarmonicUnit n r : ℂ) * z ^ n / ((n + 1 : ℂ) ^ (k - 1))) z := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R)
    (g := fun n w ↦ (multipleHarmonicUnit n r : ℂ) * w ^ (n + 1) / ((n + 1 : ℂ) ^ k))
    (g' := fun n w ↦ (multipleHarmonicUnit n r : ℂ) * w ^ n / ((n + 1 : ℂ) ^ (k - 1)))
    ((summable_mul_nat_add_one_geom hR0.le hR1).mul_left (2 ^ r : ℝ))
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n w _ ↦ ?_) (fun n w hw ↦ ?_) (Metric.mem_ball_self hR0) ?_
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith)
  · refine (((hasDerivAt_pow (n + 1) w).const_mul (multipleHarmonicUnit n r : ℂ)).div_const
      ((n + 1 : ℂ) ^ k)).congr_deriv ?_
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    push_cast; field_simp [hn]
  · have hwR : ‖w‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (multipleHarmonicUnit_nonneg n r), norm_nat_add_one_complex]
    have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (k - 1) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (div_le_self (mul_nonneg (multipleHarmonicUnit_nonneg n r)
        (pow_nonneg (norm_nonneg w) n)) h1n).trans
      ((mul_le_mul (multipleHarmonicUnit_le_two_pow_mul n r)
        (pow_le_pow_left₀ (norm_nonneg w) hwR.le n)
        (pow_nonneg (norm_nonneg w) n) (by positivity)).trans_eq (by ring))
  · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div]; exact summable_zero

/-- Derivative of the repeated-unit multiple polylogarithm on $\{|z| < 1\}$:
$\frac{d}{dz} \mathrm{Li}_{\{1\}^{r+1}}(z) = \mathrm{Li}_{\{1\}^r}(z) / (1 - z)$. -/
theorem hasDerivAt_multiplePolylog_replicate_one (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ multiplePolylog (List.replicate (r + 1) 1) w)
      (multiplePolylog (List.replicate r 1) z / (1 - z)) z := by
  have heq : (fun w : ℂ ↦ multiplePolylog (List.replicate (r + 1) 1) w) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ ∑' n : ℕ, (multipleHarmonicUnit n r : ℂ) * w ^ (n + 1) / ((n + 1 : ℂ) ^ 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    rw [List.replicate_succ]
    exact multiplePolylog_cons_replicate_one (Or.inr ⟨le_rfl, mem_ball_zero_iff.mp hw⟩) r
  refine ((hasDerivAt_tsum_multipleHarmonicUnit le_rfl r hz).congr_of_eventuallyEq
    heq).congr_deriv ?_
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
  refine (eq_div_iff h1z).mpr ?_; simp only [Nat.sub_self, pow_zero, div_one]
  have hsum : Summable (fun n : ℕ ↦ (multipleHarmonicUnit n r : ℂ) * z ^ n) := by
    refine Summable.of_norm_bounded
      ((summable_mul_nat_add_one_geom (norm_nonneg z) hz).mul_left (2 ^ r : ℝ)) fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (multipleHarmonicUnit_nonneg n r), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (multipleHarmonicUnit_le_two_pow_mul n r)
      (pow_nonneg (norm_nonneg z) n)
  rw [mul_sub, mul_one, ← tsum_mul_right, ← hsum.tsum_sub (hsum.mul_right z)]
  cases r with
  | zero =>
    rw [List.replicate_zero, multiplePolylog_nil]
    simp_rw [multipleHarmonicUnit_zero_right, Complex.ofReal_one, one_mul]
    rw [(summable_geometric_of_norm_lt_one hz).tsum_sub
        ((summable_geometric_of_norm_lt_one hz).mul_right z),
      tsum_mul_right, tsum_geometric_of_norm_lt_one hz]; field_simp [h1z]
  | succ r =>
    rw [List.replicate_succ, multiplePolylog_cons_replicate_one (Or.inr ⟨le_rfl, hz⟩) r]
    have hsum_succ : Summable (fun n : ℕ ↦ (multipleHarmonicUnit n (r + 1) : ℂ) * z ^ (n + 1)) :=
      (hsum.mul_right z).congr fun n ↦ by ring
    have hsplit : (∑' n : ℕ, ((multipleHarmonicUnit n (r + 1) : ℂ) * z ^ n -
        (multipleHarmonicUnit n (r + 1) : ℂ) * z ^ n * z)) =
        (∑' n : ℕ, (multipleHarmonicUnit (n + 1) (r + 1) : ℂ) * z ^ (n + 1)) -
          (∑' n : ℕ, (multipleHarmonicUnit n (r + 1) : ℂ) * z ^ (n + 1)) := by
      rw [hsum.tsum_sub (hsum.mul_right z), hsum.tsum_eq_zero_add,
        multipleHarmonicUnit_zero_left_succ, Complex.ofReal_zero, zero_mul, zero_add]
      exact congrArg _ (tsum_congr fun n ↦ by ring)
    rw [hsplit, ← ((summable_nat_add_iff 1).mpr hsum).tsum_sub hsum_succ]
    exact tsum_congr fun n ↦ by rw [multipleHarmonicUnit_succ_succ]; push_cast; ring

/-- Logarithmic power identity: for $r \in \mathbb{N}$ and $\|z\| < 1$,
$\mathrm{Li}_{\{1\}^r}(z) = (-\log(1 - z))^r / r!$. -/
theorem multiplePolylog_replicate_one (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    multiplePolylog (List.replicate r 1) z = (-Complex.log (1 - z)) ^ r / (r.factorial : ℂ) := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    let F : ℂ → ℂ := fun w ↦ multiplePolylog (List.replicate (r + 1) 1) w -
      (-Complex.log (1 - w)) ^ (r + 1) / ((r + 1).factorial : ℂ)
    have hF_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F 0 w := fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h1w_slit : 1 - w ∈ Complex.slitPlane := Or.inl (by
        simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w])
      have h1w_ne : (1 : ℂ) - w ≠ 0 := Complex.slitPlane_ne_zero h1w_slit
      have hd_log : HasDerivAt (fun u : ℂ ↦ -Complex.log (1 - u)) (1 / (1 - w)) w :=
        (((Complex.hasDerivAt_log h1w_slit).comp w
          ((hasDerivAt_id w).const_sub 1)).neg).congr_deriv (by field_simp [h1w_ne])
      have hd2 : HasDerivAt
          (fun u : ℂ ↦ (-Complex.log (1 - u)) ^ (r + 1) / ((r + 1).factorial : ℂ))
          ((-Complex.log (1 - w)) ^ r / (r.factorial : ℂ) / (1 - w)) w := by
        refine ((hd_log.pow (r + 1)).div_const ((r + 1).factorial : ℂ)).congr_deriv ?_
        have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hr1, hfac, h1w_ne]
      exact ((hasDerivAt_multiplePolylog_replicate_one r hw1).sub hd2).congr_deriv
        (by rw [ih hw1, sub_self])
    have hF_const : F z = F 0 :=
      (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
        (fun w hw ↦ (hF_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by
          rw [(hF_deriv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (Metric.isOpen_ball.uniqueDiffWithinAt hw)]; ext; simp)
        (mem_ball_zero_iff.mpr hz) (Metric.mem_ball_self zero_lt_one)
    refine sub_eq_zero.mp (hF_const.trans ?_)
    dsimp only [F]; rw [List.replicate_succ, multiplePolylog_zero, sub_zero, Complex.log_one,
      neg_zero, zero_pow (Nat.succ_ne_zero r), zero_div, sub_self]

/-- Complex derivative of $\mathrm{Li}_{k+1, \{1\}^r}(z)$ on $\{0 < |z| < 1\}$ for $k \ge 1$:
$\frac{d}{dz} \mathrm{Li}_{k+1, \{1\}^r}(z) = \mathrm{Li}_{k, \{1\}^r}(z) / z$. -/
theorem hasDerivAt_multiplePolylog_cons_replicate_one {k : ℕ} (hk : 1 ≤ k) (r : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ multiplePolylog ((k + 1) :: List.replicate r 1) w)
      (multiplePolylog (k :: List.replicate r 1) z / z) z := by
  have heq : (fun w : ℂ ↦ multiplePolylog ((k + 1) :: List.replicate r 1) w) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ ∑' n : ℕ, (multipleHarmonicUnit n r : ℂ) * w ^ (n + 1) /
        ((n + 1 : ℂ) ^ (k + 1))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact multiplePolylog_cons_replicate_one (Or.inr ⟨by omega, mem_ball_zero_iff.mp hw⟩) r
  refine ((hasDerivAt_tsum_multipleHarmonicUnit (by omega : 1 ≤ k + 1) r hz).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [Nat.add_sub_cancel, multiplePolylog_cons_replicate_one (Or.inr ⟨hk, hz⟩) r, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  have hn : ((n + 1 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast Nat.succ_ne_zero n)
  field_simp [hz0, hn]; ring

/-- Real-interval derivative of $x \mapsto \mathrm{Li}_{k+1, \{1\}^r}(x)$ on
$(-1, 1) \setminus \{0\}$ for $k \ge 1$. -/
theorem hasDerivAt_multiplePolylog_ofReal_cons_replicate_one {k : ℕ} (hk : 1 ≤ k) (r : ℕ) {x : ℝ}
    (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ multiplePolylog ((k + 1) :: List.replicate r 1) (t : ℂ))
      (multiplePolylog (k :: List.replicate r 1) (x : ℂ) / (x : ℂ)) x := by
  have hz : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  simpa only [Function.comp_def] using (hasDerivAt_multiplePolylog_cons_replicate_one hk r hz
    (Complex.ofReal_ne_zero.mpr hx0)).comp_ofReal

/-- Continuity of $\mathrm{Li}_{k, \{1\}^r}(z)$ on $\{|z| \le 1\}$ for $k \ge 2$. -/
theorem continuousOn_multiplePolylog_cons_replicate_one {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ContinuousOn (multiplePolylog (k :: List.replicate r 1)) (Metric.closedBall 0 1) := by
  refine ContinuousOn.congr ?_ (fun z hz ↦
    multiplePolylog_cons_replicate_one (Or.inl ⟨hk, mem_closedBall_zero_iff.mp hz⟩) r)
  refine continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun z : ℂ ↦
      (multipleHarmonicUnit n r : ℂ) * z ^ (n + 1) / ((n + 1 : ℂ) ^ k)).continuousOn)
    (summable_multipleHarmonicUnit_div_pow hk r) fun n z hz ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (multipleHarmonicUnit_nonneg n r), norm_nat_add_one_complex]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (multipleHarmonicUnit_nonneg n r)
      (pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz))) (by positivity)

/-- Circular angular derivative for $k \ge 2$:
$\frac{d}{d\theta} \mathrm{Li}_{k+1, \{1\}^r}(e^{i\theta}) =
  i\,\mathrm{Li}_{k, \{1\}^r}(e^{i\theta})$. -/
theorem hasDerivAt_multiplePolylog_exp_I_mul {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ multiplePolylog ((k + 1) :: List.replicate r 1) (Complex.exp (Complex.I * t)))
      (Complex.I * multiplePolylog (k :: List.replicate r 1) (Complex.exp (Complex.I * θ))) θ := by
  have hfun : (fun t : ℝ ↦
        multiplePolylog ((k + 1) :: List.replicate r 1) (Complex.exp (Complex.I * t))) =
      fun t : ℝ ↦ ∑' n : ℕ, (multipleHarmonicUnit n r : ℂ) *
        (Complex.exp (Complex.I * t)) ^ (n + 1) / ((n + 1 : ℂ) ^ (k + 1)) :=
    funext fun _ ↦ multiplePolylog_cons_replicate_one
      (Or.inl ⟨by omega, by rw [Complex.norm_exp_I_mul_ofReal]⟩) r
  rw [hfun, multiplePolylog_cons_replicate_one
    (Or.inl ⟨hk, by rw [Complex.norm_exp_I_mul_ofReal]⟩) r, ← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected (t := (Set.univ : Set ℝ))
    (g := fun n (t : ℝ) ↦ (multipleHarmonicUnit n r : ℂ) *
      (Complex.exp (Complex.I * t)) ^ (n + 1) / ((n + 1 : ℂ) ^ (k + 1)))
    (g' := fun n (t : ℝ) ↦ Complex.I * ((multipleHarmonicUnit n r : ℂ) *
      (Complex.exp (Complex.I * t)) ^ (n + 1) / ((n + 1 : ℂ) ^ k)))
    (summable_multipleHarmonicUnit_div_pow hk r) isOpen_univ isPreconnected_univ
    (fun n t _ ↦ ?_) (fun n t _ ↦ ?_) (Set.mem_univ θ)
    (summable_multipleHarmonicUnit_mul_pow_div_pow
      (Or.inl ⟨by omega, by rw [Complex.norm_exp_I_mul_ofReal]⟩) r) (Set.mem_univ θ)
  · have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * u))
        (Complex.I * Complex.exp (Complex.I * t)) t := by
      simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp
    refine (((hexp.pow (n + 1)).const_mul (multipleHarmonicUnit n r : ℂ)).div_const
      ((n + 1 : ℂ) ^ (k + 1))).congr_deriv ?_
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    simp only [Nat.add_sub_cancel, pow_succ (Complex.exp (Complex.I * t)) n,
      pow_succ' (n + 1 : ℂ) k]; push_cast; field_simp [hn]
  · rw [norm_mul, Complex.norm_I, one_mul, norm_div, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (multipleHarmonicUnit_nonneg n r),
      Complex.norm_exp_I_mul_ofReal, one_pow, mul_one, norm_nat_add_one_complex]

private lemma one_sub_mul_exp_I_mul_mem_slitPlane {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    1 - (ρ : ℂ) * Complex.exp (Complex.I * t) ∈ Complex.slitPlane := by
  by_cases hre : 0 < (1 - (ρ : ℂ) * Complex.exp (Complex.I * t)).re
  · exact Or.inl hre
  · have hcos : 1 ≤ ρ * Real.cos t := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      rw [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re] at hre; linarith
    have hcos_eq : Real.cos t = 1 := by
      rcases le_or_gt 0 (Real.cos t) with h | h <;> nlinarith [Real.cos_le_one t]
    have hsin : Real.sin t = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq t, hcos_eq])
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (Complex.ext
      (by rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, hcos_eq])
      (by rw [Complex.exp_ofReal_mul_I_im, Complex.one_im, hsin]) :
      Complex.exp ((t : ℂ) * Complex.I) = 1)
    have ht_eq : t = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk) :
        (t : ℂ) = (k : ℂ) * (2 * Real.pi : ℂ))
    rcases ht with ⟨h0, h2pi⟩; rw [ht_eq] at h0 h2pi
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith [Real.pi_pos])
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
    omega

/-- Circular angular derivative at weight $2$: for $r \in \mathbb{N}$ and $\theta \in (0, 2\pi)$,
$\frac{d}{d\theta} \mathrm{Li}_{2, \{1\}^r}(e^{i\theta}) =
  i (-\log(1 - e^{i\theta}))^{r+1} / (r + 1)!$. -/
theorem hasDerivAt_multiplePolylog_two_exp_I_mul (r : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    HasDerivAt (fun t : ℝ ↦ multiplePolylog (2 :: List.replicate r 1) (Complex.exp (Complex.I * t)))
      (Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * θ))) ^ (r + 1) /
        ((r + 1).factorial : ℂ)) θ := by
  let ρ : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  let F : ℕ → ℝ → ℂ := fun m t ↦
    multiplePolylog (2 :: List.replicate r 1) ((ρ m : ℂ) * Complex.exp (Complex.I * t))
  let F' : ℕ → ℝ → ℂ := fun m t ↦
    Complex.I * (-Complex.log (1 - (ρ m : ℂ) * Complex.exp (Complex.I * t))) ^ (r + 1) /
      ((r + 1).factorial : ℂ)
  have hρ : ∀ m : ℕ, 0 < ρ m ∧ ρ m < 1 := fun m ↦ by
    dsimp only [ρ]; have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨by rw [sub_pos, div_lt_one (by positivity)]; linarith,
      by rw [sub_lt_self_iff]; positivity⟩
  have hρ_lim : Tendsto ρ atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
  let a : ℝ := θ / 2; let b : ℝ := (θ + 2 * Real.pi) / 2
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun t ht ↦
    ⟨by dsimp only [a] at ht; linarith [hθ.1, ht.1], by dsimp only [b] at ht; linarith [hθ.2, ht.2]⟩
  have hderiv_F : ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioo a b → HasDerivAt (F m) (F' m t) t := fun m t _ ↦ by
    have ⟨hρ0, hρ1⟩ := hρ m
    have hnorm : ‖(ρ m : ℂ) * Complex.exp (Complex.I * t)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]; exact hρ1
    have hρC : (ρ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    have hne : (ρ m : ℂ) * Complex.exp (Complex.I * t) ≠ 0 :=
      mul_ne_zero hρC (Complex.exp_ne_zero _)
    have hcexp : HasDerivAt (fun u : ℝ ↦ (ρ m : ℂ) * Complex.exp (Complex.I * u))
        ((ρ m : ℂ) * (Complex.I * Complex.exp (Complex.I * t))) t :=
      (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp.const_mul
        (ρ m : ℂ)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring)
    refine ((hasDerivAt_multiplePolylog_cons_replicate_one (k := 1) le_rfl r hnorm hne).comp t
      hcexp).congr_deriv ?_
    dsimp only [F']; rw [← List.replicate_succ, multiplePolylog_replicate_one (r + 1) hnorm]
    field_simp [hne, hρC]
  have hF'_unif : TendstoUniformlyOn F'
      (fun t ↦ Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (r + 1) /
        ((r + 1).factorial : ℂ)) atTop (Set.Ioo a b) := by
    let H : ℝ × ℝ → ℂ := fun p ↦ Complex.I *
      (-Complex.log (1 - (p.1 : ℂ) * Complex.exp (Complex.I * p.2))) ^ (r + 1) /
      ((r + 1).factorial : ℂ)
    have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) := fun p hp ↦
      ((((ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ 1 - (q.1 : ℂ) * Complex.exp (Complex.I * q.2))
        (Complex.hasDerivAt_log (one_sub_mul_exp_I_mul_mem_slitPlane hp.1.1 hp.1.2
          (hIcc_sub hp.2))).continuousAt (by fun_prop)).neg.pow (r + 1)).const_mul
        Complex.I).div_const _).continuousWithinAt
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont) ε hε
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hρ_lim δ hδ_pos)]
      with m hm t ht
    simpa [H, F'] using hδ (1, t) ⟨⟨zero_le_one, le_rfl⟩, ⟨ht.1.le, ht.2.le⟩⟩
      (ρ m, t) ⟨⟨(hρ m).1.le, (hρ m).2.le⟩, ⟨ht.1.le, ht.2.le⟩⟩
      (by rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm])
  have hF_pt : ∀ t ∈ Set.Ioo a b, Tendsto (fun m : ℕ ↦ F m t) atTop
      (𝓝 (multiplePolylog (2 :: List.replicate r 1) (Complex.exp (Complex.I * t)))) := fun t _ ↦ by
    have hlim : Tendsto (fun m : ℕ ↦ (ρ m : ℂ) * Complex.exp (Complex.I * t)) atTop
        (𝓝 (Complex.exp (Complex.I * t))) := by
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.tendsto 1).comp hρ_lim).mul_const (Complex.exp (Complex.I * t))
    exact ((continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl r) _
      (by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Filter.Eventually.of_forall fun m ↦ by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ m).1.le, Complex.norm_exp_I_mul_ofReal, mul_one]
          exact (hρ m).2.le))
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hF'_unif
    (Filter.Eventually.of_forall hderiv_F) hF_pt
    ⟨by dsimp only [a]; linarith [hθ.1], by dsimp only [b]; linarith [hθ.2]⟩

private lemma intervalIntegrable_abs_log_scaled_pow (m : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ |Real.log (u * (2 * Real.pi)⁻¹)| ^ m)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  have h01 : IntervalIntegrable (fun u : ℝ ↦ |Real.log u| ^ m) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, ← image_exp_neg_Ioi,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
    exact (integrableOn_exp_neg_mul_pow m).congr_fun (fun u hu ↦ by
      simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u)), Real.log_exp,
        abs_of_nonneg (Set.mem_Ioi.mp hu).le]) measurableSet_Ioi
  simpa only [zero_div, div_inv_eq_mul, zero_mul, one_mul] using
    h01.comp_mul_right (c := (2 * Real.pi)⁻¹)

private lemma norm_one_sub_exp_I_mul_eq (t : ℝ) :
    ‖1 - Complex.exp (Complex.I * t)‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖1 - Complex.exp (Complex.I * t)‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    rw [hcos, show Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) by
      simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2), mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * t)), abs_nonneg (Real.sin (t / 2))]

private lemma intervalIntegrable_log_one_sub_exp_I_mul_pow (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ m)
      MeasureTheory.volume 0 θ := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  suffices hfull : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ m)
      (Set.Ioo (0 : ℝ) (2 * Real.pi)) from
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hθ.1).mpr
      (hfull.mono_set (Set.Ioo_subset_Ioo_right hθ.2))
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ ↦ (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ m)
      (MeasureTheory.volume.restrict (Set.Ioo 0 (2 * Real.pi))) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦
      ((ContinuousAt.comp (f := fun u : ℝ ↦ 1 - Complex.exp (Complex.I * u))
        (Complex.hasDerivAt_log (by simpa only [Complex.ofReal_one, one_mul] using
          one_sub_mul_exp_I_mul_mem_slitPlane zero_le_one le_rfl ht)).continuousAt
        (by fun_prop)).neg.pow m).continuousWithinAt) measurableSet_Ioo
  have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le h2pi_pos.le).mp
    (intervalIntegrable_abs_log_scaled_pow m)
  have h2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le h2pi_pos.le).mp (by
    have hs := (intervalIntegrable_abs_log_scaled_pow m).comp_sub_left (2 * Real.pi)
    rw [sub_zero, sub_self] at hs; exact hs.symm : IntervalIntegrable
      (fun t : ℝ ↦ |Real.log ((2 * Real.pi - t) * (2 * Real.pi)⁻¹)| ^ m)
      MeasureTheory.volume 0 (2 * Real.pi))
  refine ((((MeasureTheory.integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (C := (1 + Real.pi) ^ m)).add h1).add h2).const_mul ((3 : ℝ) ^ m)).mono' hmeas
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hlow : min (t * (2 * Real.pi)⁻¹) ((2 * Real.pi - t) * (2 * Real.pi)⁻¹) ≤
      2 * Real.sin (t / 2) := by
    rcases le_or_gt (t / 2) (Real.pi / 2) with hle | hgt
    · have h := Real.mul_le_sin (by linarith [ht.1]) hle
      have h4 : (2 / Real.pi) * (t / 2) = 2 * (t * (2 * Real.pi)⁻¹) := by
        field_simp [Real.pi_ne_zero]
      exact (min_le_left _ _).trans (by nlinarith [mul_pos ht.1 (inv_pos.mpr h2pi_pos)])
    · have h := Real.mul_le_sin (x := Real.pi - t / 2) (by linarith [ht.2]) (by linarith)
      rw [Real.sin_pi_sub] at h
      have h4 : (2 / Real.pi) * (Real.pi - t / 2) = 2 * ((2 * Real.pi - t) * (2 * Real.pi)⁻¹) := by
        field_simp [Real.pi_ne_zero]
      exact (min_le_right _ _).trans
        (by nlinarith [mul_pos (by linarith [ht.2] : 0 < 2 * Real.pi - t) (inv_pos.mpr h2pi_pos)])
  let A := 1 + Real.pi; let B := |Real.log (t * (2 * Real.pi)⁻¹)|
  let C := |Real.log ((2 * Real.pi - t) * (2 * Real.pi)⁻¹)|
  have hlog_re : |Real.log (2 * Real.sin (t / 2))| ≤ 1 + B + C := by
    have hm_pos : 0 < min (t * (2 * Real.pi)⁻¹) ((2 * Real.pi - t) * (2 * Real.pi)⁻¹) :=
      lt_min (mul_pos ht.1 (inv_pos.mpr h2pi_pos))
        (mul_pos (by linarith [ht.2]) (inv_pos.mpr h2pi_pos))
    have hhi : Real.log (2 * Real.sin (t / 2)) ≤ 1 :=
      (Real.log_le_log (by positivity) (by linarith [Real.sin_le_one (t / 2)] :
          2 * Real.sin (t / 2) ≤ 2)).trans (by linarith [Real.log_le_sub_one_of_pos two_pos])
    have hlo : -(B + C) ≤ Real.log (2 * Real.sin (t / 2)) := by
      refine le_trans ?_ (Real.log_le_log hm_pos hlow); dsimp only [B, C]
      rcases min_cases (t * (2 * Real.pi)⁻¹) ((2 * Real.pi - t) * (2 * Real.pi)⁻¹) with
        ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq] <;>
        linarith [neg_abs_le (Real.log (t * (2 * Real.pi)⁻¹)),
          neg_abs_le (Real.log ((2 * Real.pi - t) * (2 * Real.pi)⁻¹)),
          abs_nonneg (Real.log (t * (2 * Real.pi)⁻¹)),
          abs_nonneg (Real.log ((2 * Real.pi - t) * (2 * Real.pi)⁻¹))]
    rw [abs_le]; constructor <;> linarith [(abs_nonneg _ : 0 ≤ B), (abs_nonneg _ : 0 ≤ C)]
  have hbase : ‖Complex.log (1 - Complex.exp (Complex.I * t))‖ ≤ A + B + C := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (1 - Complex.exp (Complex.I * t)))
    rw [Complex.log_re, Complex.log_im, norm_one_sub_exp_I_mul_eq, abs_of_pos hsin_pos] at h1
    linarith [hlog_re, Complex.abs_arg_le_pi (1 - Complex.exp (Complex.I * t))]
  have hM : A + B + C ≤ 3 * max A (max B C) := by
    linarith [le_max_left A (max B C), (le_max_left B C).trans (le_max_right A (max B C)),
      (le_max_right B C).trans (le_max_right A (max B C))]
  have hpow : (max A (max B C)) ^ m ≤ A ^ m + B ^ m + C ^ m := by
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := abs_nonneg _; have hC : 0 ≤ C := abs_nonneg _
    rcases max_cases A (max B C) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [pow_nonneg hB m, pow_nonneg hC m]
    · rw [h]; rcases max_cases B C with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;>
        linarith [pow_nonneg hA m, pow_nonneg hB m, pow_nonneg hC m]
  rw [norm_pow, norm_neg]
  exact (pow_le_pow_left₀ (norm_nonneg _) hbase m).trans
    ((pow_le_pow_left₀ (by positivity) hM m).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left hpow (by positivity))))

/-- Circular integral identity at weight $2$: for $r \in \mathbb{N}$ and $\theta \in [0, 2\pi]$,
$\mathrm{Li}_{2, \{1\}^r}(e^{i\theta}) - \zeta(2, \{1\}^r) =
  \int_0^\theta \frac{i (-\log(1 - e^{it}))^{r+1}}{(r + 1)!}\,dt$. -/
theorem multiplePolylog_two_exp_I_mul_sub_zeta (r : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    multiplePolylog (2 :: List.replicate r 1) (Complex.exp (Complex.I * θ)) -
        (multipleZeta (2 :: List.replicate r 1) : ℂ) =
      ∫ t in (0 : ℝ)..θ,
        Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (r + 1) /
          ((r + 1).factorial : ℂ) := by
  let F : ℝ → ℂ := fun t ↦ multiplePolylog (2 :: List.replicate r 1) (Complex.exp (Complex.I * t))
  rw [← (by simp [F] : F 0 = (multipleZeta (2 :: List.replicate r 1) : ℂ))]
  have hF_cont : ContinuousOn F (Set.Icc 0 θ) :=
    (continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl r).comp
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * t)).continuousOn
      (fun t _ ↦ by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1 hF_cont
    (fun t ht ↦ hasDerivAt_multiplePolylog_two_exp_I_mul r ⟨ht.1, ht.2.trans_le hθ.2⟩)
    (((intervalIntegrable_log_one_sub_exp_I_mul_pow (r + 1) hθ).const_mul Complex.I).div_const
      _)).symm

/-- Radial real-exponential derivative for $k \ge 1$ and $t > 0$:
$\frac{d}{du} \mathrm{Li}_{k+1, \{1\}^r}(e^{-u})\big|_{u=t} = -\mathrm{Li}_{k, \{1\}^r}(e^{-t})$. -/
theorem hasDerivAt_multiplePolylog_exp_neg {k : ℕ} (hk : 1 ≤ k) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦ multiplePolylog ((k + 1) :: List.replicate r 1) (Real.exp (-u) : ℂ))
      (-multiplePolylog (k :: List.replicate r 1) (Real.exp (-t) : ℂ)) t := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have habs : |Real.exp (-t)| < 1 := by rwa [abs_of_pos hexp_pos]
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t :=
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  refine ((hasDerivAt_multiplePolylog_ofReal_cons_replicate_one hk r habs hexp_pos.ne').scomp t
    hd_exp).congr_deriv ?_
  have hne : (Real.exp (-t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp_pos.ne'
  rw [Complex.real_smul, Complex.ofReal_neg]; field_simp [hne]

private lemma intervalIntegrable_log_one_sub_exp_neg_pow (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ ↦ (-Real.log (1 - Real.exp (-u))) ^ m)
      MeasureTheory.volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  have himg : (fun u : ℝ ↦ Real.exp (-u)) '' Set.Ioo (0 : ℝ) t = Set.Ioo (Real.exp (-t)) 1 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨u, ⟨hu0, hut⟩, hx⟩ ↦ hx ▸ ⟨Real.exp_lt_exp.mpr (by linarith),
        Real.exp_lt_one_iff.mpr (by linarith)⟩,
      fun ⟨hx1, hx2⟩ ↦ ?_⟩
    have hx_pos : 0 < x := (Real.exp_pos (-t)).trans hx1
    refine ⟨-Real.log x, ⟨neg_pos.mpr (Real.log_neg hx_pos hx2), ?_⟩,
      by rw [neg_neg, Real.exp_log hx_pos]⟩
    have hlog := Real.log_lt_log (Real.exp_pos (-t)) hx1
    rw [Real.log_exp] at hlog; linarith
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ ↦ (-Real.log (1 - Real.exp (-u))) ^ m)
      (MeasureTheory.volume.restrict (Set.Ioo 0 t)) :=
    ContinuousOn.aestronglyMeasurable (fun u hu ↦ by
      have hpos : 0 < 1 - Real.exp (-u) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hu.1]))
      have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (1 - Real.exp (-x))) u :=
        ContinuousAt.comp (f := fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.continuousAt_log hpos.ne')
          (by fun_prop)
      exact (hlog.neg.pow m).continuousWithinAt) measurableSet_Ioo
  have hdom : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ Real.exp (-u) * (-Real.log (1 - Real.exp (-u))) ^ m) (Set.Ioo 0 t) := by
    have h01 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (-Real.log (1 - x)) ^ m) (Set.Ioo 0 1) := by
      have h1 : MeasureTheory.IntegrableOn (fun y : ℝ ↦ (-Real.log y) ^ m) (Set.Ioo 0 1) := by
        rw [← image_exp_neg_Ioi,
          MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
            hasDerivWithinAt_exp_neg_Ioi (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
        exact (integrableOn_exp_neg_mul_pow m).congr_fun (fun u _ ↦ by
          simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u)), Real.log_exp, neg_neg])
          measurableSet_Ioi
      have himg1 : (fun x : ℝ ↦ 1 - x) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
        ext y; simp only [Set.mem_image, Set.mem_Ioo]
        exact ⟨fun ⟨x, ⟨h0, h1⟩, hy⟩ ↦ hy ▸ ⟨by linarith, by linarith⟩,
          fun ⟨h0, h1⟩ ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
      have hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Set.Ioo 0 1) x := fun x _ ↦
        (((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt
      rw [← himg1, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioo hd1 (fun _ _ _ _ h ↦ by linarith)] at h1
      exact h1.congr_fun (fun x _ ↦ by simp) measurableSet_Ioo
    have hsub_int : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (-Real.log (1 - x)) ^ m)
        ((fun u : ℝ ↦ Real.exp (-u)) '' Set.Ioo (0 : ℝ) t) := by
      rw [himg]; exact h01.mono_set (Set.Ioo_subset_Ioo_left (Real.exp_pos (-t)).le)
    have hde : ∀ u ∈ Set.Ioo (0 : ℝ) t,
        HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Set.Ioo 0 t) u :=
      fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt
    rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hde (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))] at hsub_int
    exact hsub_int.congr_fun (fun u _ ↦ by
      simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u))]) measurableSet_Ioo
  refine (hdom.const_mul (Real.exp t)).mono' hmeas
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hu.1]))
  have hlog_nn : 0 ≤ -Real.log (1 - Real.exp (-u)) :=
    neg_nonneg.mpr (Real.log_nonpos h1.le (by linarith [Real.exp_pos (-u)]))
  rw [Real.norm_of_nonneg (pow_nonneg hlog_nn m), ← mul_assoc]
  have hmul_ge : (1 : ℝ) ≤ Real.exp t * Real.exp (-u) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hu.2])
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul_ge (pow_nonneg hlog_nn m)

/-- Radial real-exponential integral identity at weight $2$: for $r \in \mathbb{N}$ and $t \ge 0$,
$\mathrm{Li}_{2, \{1\}^r}(e^{-t}) - \zeta(2, \{1\}^r) =
  -\int_0^t \frac{(-\log(1 - e^{-u}))^{r+1}}{(r + 1)!}\,du$. -/
theorem multiplePolylog_two_exp_neg_sub_zeta (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    multiplePolylog (2 :: List.replicate r 1) (Real.exp (-t) : ℂ) -
        (multipleZeta (2 :: List.replicate r 1) : ℂ) =
      -∫ u in (0 : ℝ)..t,
        (((-Real.log (1 - Real.exp (-u))) ^ (r + 1) / ((r + 1).factorial : ℝ) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun u ↦ multiplePolylog (2 :: List.replicate r 1) (Real.exp (-u) : ℂ)
  rw [← (by simp [F] : F 0 = (multipleZeta (2 :: List.replicate r 1) : ℂ)),
    ← intervalIntegral.integral_neg]
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    (continuousOn_multiplePolylog_cons_replicate_one (k := 2) le_rfl r).comp
      (Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u))).continuousOn
      (fun u hu ↦ by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by linarith [hu.1]))
  have hF_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) t, HasDerivAt F
      (-(((-Real.log (1 - Real.exp (-u))) ^ (r + 1) / ((r + 1).factorial : ℝ) : ℝ) : ℂ)) u :=
    fun u hu ↦ by
      refine (hasDerivAt_multiplePolylog_exp_neg (k := 1) le_rfl r hu.1).congr_deriv ?_
      have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
      have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu.1)
      have hnorm : ‖(Real.exp (-u) : ℂ)‖ < 1 := by
        rwa [Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
      rw [← List.replicate_succ, multiplePolylog_replicate_one (r + 1) hnorm]
      have hsub_pos : 0 < 1 - Real.exp (-u) := sub_pos.mpr hexp_lt
      have hlog : Complex.log (1 - (Real.exp (-u) : ℂ)) = (Real.log (1 - Real.exp (-u)) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log hsub_pos.le]
      rw [hlog]; push_cast; rfl
  have hint : IntervalIntegrable (fun u : ℝ ↦
      -(((-Real.log (1 - Real.exp (-u))) ^ (r + 1) / ((r + 1).factorial : ℝ) : ℝ) : ℂ))
      MeasureTheory.volume 0 t := by
    have hr := (intervalIntegrable_log_one_sub_exp_neg_pow (r + 1) ht).div_const
      ((r + 1).factorial : ℝ)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hr).ofReal)).neg
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hint).symm

end DerivativesAndCircularIntegrals

end MultipleZeta
