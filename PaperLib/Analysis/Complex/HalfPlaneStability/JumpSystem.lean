module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
public import PaperLib.Combinatorics.Matroid.JumpSystem
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Jump-System, Same-Phase, and Binomial Classification Theorems for Half-Plane Stability

Combinatorial structure theorems for multivariate upper-half-plane stable polynomials
(`MvPolynomial.IsHalfPlaneStable`), proved via an elementary univariate Vieta reciprocal-root-sum
argument (without Grace--Walsh--Szegő convolution):

1. **Brändén's jump-system theorem**: for `[Fintype ι]`,
   `PaperLib.MvPolynomial.exponentSupportInt f` is a jump system.
2. **Choe--Oxley--Sokal--Wagner same-phase theorem**: for arbitrary `ι`, any two nonzero
   coefficients of a homogeneous half-plane stable polynomial are positive real multiples.
3. **Coprime stable binomial classification**: exact `iff` and set-form characterization of
   half-plane stable binomials `monomial α cα + monomial β cβ` with disjoint supports and `α ≠ β`.

## Main declarations

* Support calculus: `mem_support_multiPDeriv_iff`, `mem_support_coordInvert_iff`.
* Brändén's jump-system theorem: `IsHalfPlaneStable.isJumpSystem_exponentSupportInt`,
  `IsHalfPlaneStable.exchange_of_isHomogeneous`.
* Same-phase theorem: `isHalfPlaneStable_linear_two_iff`,
  `IsHalfPlaneStable.same_phase_of_isHomogeneous_one`,
  `IsHalfPlaneStable.exists_pos_real_coeff_eq_mul`, `IsHalfPlaneStable.arg_coeff_eq_arg_coeff`,
  `IsHalfPlaneStable.exists_unit_coeff_eq_pos_mul`.
* Stable binomial classification: `IsHalfPlaneStable.binomial_l1Dist_le_two`,
  `isHalfPlaneStable_C_add_C_mul_X_iff`, `isHalfPlaneStable_C_add_C_mul_X_mul_X_iff`,
  `isHalfPlaneStable_coprime_binomial_iff`, `IsHalfPlaneStable.coprime_binomial_classification`.
* Witnesses & sharpness counterexamples: `isHalfPlaneStable_X_sq_sub_one_finTwo`,
  `not_isHalfPlaneStable_X_mul_X_add_one_finTwo`, `not_isHalfPlaneStable_X_cube_add_one_finTwo`,
  `isJumpSystem_witness_finTwo`, `same_phase_witness_finTwo`.
-/

public section

open Filter Set
open scoped Topology

namespace MvPolynomial

/-! ### Univariate Vieta Reciprocal-Root-Sum and Sector Asymptotic Helpers -/

section VietaHelpers

private lemma eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl (by simp [h])

private lemma im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

private lemma re_multiset_sum (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

private lemma vieta_prod_sub (s : Multiset ℂ) (hs : ∀ r ∈ s, r ≠ 0) :
    let P : Polynomial ℂ := (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod
    P.coeff 0 ≠ 0 ∧ P.coeff 1 / P.coeff 0 = -(s.map (·⁻¹)).sum ∧
      2 * (P.coeff 2 / P.coeff 0) = (s.map (·⁻¹)).sum ^ 2 - (s.map fun r ↦ (r⁻¹) ^ 2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨hp0, h1, h2⟩ := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    set P : Polynomial ℂ := (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod
    have hcoeff : ∀ k, ((Polynomial.X - Polynomial.C a) * P).coeff k =
        (if k = 0 then 0 else P.coeff (k - 1)) - a * P.coeff k := fun k ↦ by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ n => simp [Polynomial.coeff_X_mul]
    have h0' : ((Polynomial.X - Polynomial.C a) * P).coeff 0 = -a * P.coeff 0 := by
      rw [hcoeff 0]; simp
    have h1' : ((Polynomial.X - Polynomial.C a) * P).coeff 1 = P.coeff 0 - a * P.coeff 1 := by
      rw [hcoeff 1]; simp
    have h2' : ((Polynomial.X - Polynomial.C a) * P).coeff 2 = P.coeff 1 - a * P.coeff 2 := by
      rw [hcoeff 2]; simp
    dsimp only
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_cons, Multiset.sum_cons, h0', h1', h2']
    have hne : -a * P.coeff 0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hp0
    have h1m : P.coeff 1 = -(s.map (·⁻¹)).sum * P.coeff 0 := (div_eq_iff hp0).mp h1
    have h2m : P.coeff 2 =
        2⁻¹ * ((s.map (·⁻¹)).sum ^ 2 - (s.map fun r ↦ (r⁻¹) ^ 2).sum) * P.coeff 0 := by
      rw [← mul_div_assoc] at h2
      linear_combination (2⁻¹ : ℂ) * (div_eq_iff hp0).mp h2
    refine ⟨hne, ?_, ?_⟩
    · rw [div_eq_iff hne, h1m]
      field_simp [ha]; ring
    · rw [← mul_div_assoc, div_eq_iff hne, h1m, h2m]
      field_simp [ha]; ring

private lemma vieta_inv_roots {p : Polynomial ℂ} (hp0 : p.coeff 0 ≠ 0) :
    (p.roots.map (·⁻¹)).sum = -(p.coeff 1 / p.coeff 0) ∧
      (p.roots.map fun r ↦ (r⁻¹) ^ 2).sum =
        (p.coeff 1 / p.coeff 0) ^ 2 - 2 * (p.coeff 2 / p.coeff 0) := by
  have hroots : ∀ r ∈ p.roots, r ≠ 0 := fun r hr h0 ↦ hp0 <| by
    have := Polynomial.isRoot_of_mem_roots hr
    rwa [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at this
  obtain ⟨hP0, h1, h2⟩ := vieta_prod_sub p.roots hroots
  set P := (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦
    hp0 (by rw [h0, Polynomial.coeff_zero])
  have hrat : ∀ k, p.coeff k / p.coeff 0 = P.coeff k / P.coeff 0 := fun k ↦ by
    have hsp := (IsAlgClosed.splits p).eq_prod_roots
    rw [show p.coeff k = p.leadingCoeff * P.coeff k by
        conv_lhs => rw [hsp]; rw [Polynomial.coeff_C_mul],
      show p.coeff 0 = p.leadingCoeff * P.coeff 0 by
        conv_lhs => rw [hsp]; rw [Polynomial.coeff_C_mul],
      mul_div_mul_left _ _ hlc]
  rw [hrat 1, hrat 2]
  exact ⟨by rw [h1, neg_neg], by rw [h1, neg_sq, h2]; ring⟩

private lemma exists_pow_mul_coeff_zero_ne :
    ∀ {q : Polynomial ℂ}, q ≠ 0 →
      ∃ (m : ℕ) (q₁ : Polynomial ℂ), q = Polynomial.X ^ m * q₁ ∧ q₁.coeff 0 ≠ 0 := by
  intro q; induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    intro hq; by_cases h0 : q.coeff 0 ≠ 0
    · exact ⟨0, q, by simp, h0⟩
    · push Not at h0; obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h0
      have hr_ne : r ≠ 0 := fun h ↦ hq (by rw [hr, h, mul_zero])
      obtain ⟨m, q₁, hmq, hq1⟩ := ih r.natDegree
        (by rw [← hn, hr, Polynomial.natDegree_X_mul hr_ne]; omega) rfl hr_ne
      exact ⟨m + 1, q₁, by rw [hr, hmq, pow_succ', mul_assoc], hq1⟩

private lemma exp_sector_step {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 2 * k + 1 < 4 * m) :
    let u : ℂ := Complex.exp ((((2 * (k : ℝ) + 1) * Real.pi / (4 * m : ℝ) : ℝ) : ℂ) * Complex.I)
    0 < u.im ∧ u ^ m = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * Complex.I ^ k := by
  refine ⟨?_, ?_⟩
  · rw [Complex.exp_ofReal_mul_I_im]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * m)]
    have hlt : (2 * (k : ℝ) + 1) < 4 * (m : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  · rw [← Complex.exp_natCast_mul]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmul : (m : ℂ) * ((((2 * (k : ℝ) + 1) * Real.pi / (4 * m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) + (k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast; field_simp [hm0]; ring
    rw [hmul, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]

private lemma sector_im_nonneg_contradiction {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ u : ℂ, 0 < u.im → 0 ≤ (c * u ^ m).im) : False := by
  set w : ℂ := c * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  have hs : ∀ k, 2 * k + 1 < 4 * m → 0 ≤ (w * Complex.I ^ k).im := fun k hk ↦ by
    obtain ⟨hu, hpow⟩ := exp_sector_step (by omega) k hk
    have := h _ hu; rwa [hpow, ← mul_assoc] at this
  have h0 : 0 ≤ w.im := by simpa using hs 0 (by omega)
  have h1 : 0 ≤ w.re := by simpa [Complex.mul_im] using hs 1 (by omega)
  have h2 : 0 ≤ -w.im := by simpa [Complex.I_sq] using hs 2 (by omega)
  have h3 : 0 ≤ -w.re := by
    have := hs 3 (by omega)
    rw [show Complex.I ^ 3 = -Complex.I by ring_nf; simp, mul_neg] at this
    simpa [Complex.mul_im] using this
  have hw0 : w = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  exact mul_ne_zero hc (Complex.exp_ne_zero _) hw0

private lemma sector_im_eq_zero_contradiction {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ u : ℂ, 0 < u.im → (c * u ^ m).im = 0) : False := by
  set w : ℂ := c * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  have hs : ∀ k, 2 * k + 1 < 4 * m → (w * Complex.I ^ k).im = 0 := fun k hk ↦ by
    obtain ⟨hu, hpow⟩ := exp_sector_step (by omega) k hk
    have := h _ hu; rwa [hpow, ← mul_assoc] at this
  have hw0 : w = 0 := Complex.ext
    (by simpa [Complex.mul_im] using hs 1 (by omega)) (by simpa using hs 0 (by omega))
  exact mul_ne_zero hc (Complex.exp_ne_zero _) hw0

private lemma im_pos_inv_nat_add_one_mul {u : ℂ} (hu : 0 < u.im) (n : ℕ) :
    0 < (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * u).im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos (inv_pos.mpr (by positivity)) hu

private lemma tendsto_scaled_ratio_im {A Q Q₁ : Polynomial ℂ} (hA0 : A.eval 0 ≠ 0)
    (m : ℕ) (hQ : Q = Polynomial.X ^ m * Q₁) (c u : ℂ) :
    let v : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * u
    (∀ᶠ n in atTop, A.eval (v n) ≠ 0) ∧
      (∀ n, (c * (Q.eval (v n) / A.eval (v n))).im =
        (((n : ℝ) + 1)⁻¹) ^ m * (c * (Q₁.eval (v n) / A.eval (v n)) * u ^ m).im) ∧
      Tendsto (fun n ↦ (c * (Q₁.eval (v n) / A.eval (v n)) * u ^ m).im) atTop
        (𝓝 (c * (Q₁.eval 0 / A.eval 0) * u ^ m).im) := by
  let v : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * u
  have hv : Tendsto v atTop (𝓝 (0 : ℂ)) := by
    have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [v] using ((Complex.continuous_ofReal.tendsto 0).comp hr).mul_const u
  have hA := (A.continuous.tendsto 0).comp hv
  refine ⟨hA.eventually_ne hA0, fun n ↦ ?_,
    (Complex.continuous_im.tendsto _).comp
      ((tendsto_const_nhds.mul (((Q₁.continuous.tendsto 0).comp hv).div hA hA0)).mul_const _)⟩
  have hscale : c * (Q.eval (v n) / A.eval (v n)) =
      (((((n : ℝ) + 1)⁻¹) ^ m : ℝ) : ℂ) * (c * (Q₁.eval (v n) / A.eval (v n)) * u ^ m) := by
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    dsimp [v]; rw [mul_pow]; push_cast; ring
  rw [hscale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private noncomputable def finTwoCoeffPoly (g : MvPolynomial (Fin 2) ℂ) (r : ℕ) : Polynomial ℂ :=
  ∑ m ∈ g.support, if m 0 = r then Polynomial.C (g.coeff m) * Polynomial.X ^ (m 1) else 0

private lemma eval_finTwoCoeffPoly (g : MvPolynomial (Fin 2) ℂ) (r : ℕ) (v : ℂ) :
    (finTwoCoeffPoly g r).eval v = (coordSlice (0 : Fin 2) ![0, v] g).coeff r := by
  classical
  rw [finTwoCoeffPoly, Polynomial.eval_finsetSum]
  conv_rhs => rw [g.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmon : coordSlice (0 : Fin 2) ![0, v] (monomial m (g.coeff m)) =
      Polynomial.C (g.coeff m * v ^ (m 1)) * Polynomial.X ^ (m 0) := by
    rw [coordSlice_def, aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow]; ring
  rw [hmon, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m 0 = r
  · subst hm; simp
  · simp [hm, Ne.symm hm]

private lemma coeff_finTwoCoeffPoly (g : MvPolynomial (Fin 2) ℂ) (r s : ℕ) :
    (finTwoCoeffPoly g r).coeff s = g.coeff (Finsupp.single 0 r + Finsupp.single 1 s) := by
  classical
  rw [finTwoCoeffPoly, Polynomial.finsetSum_coeff]
  set m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 r + Finsupp.single 1 s
  have hiff : ∀ m : Fin 2 →₀ ℕ, m 0 = r ∧ m 1 = s ↔ m = m₀ := fun m ↦
    ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [m₀, h0, h1], fun h ↦ by subst h; simp [m₀]⟩
  have hterm : ∀ m ∈ g.support,
      (if m 0 = r then Polynomial.C (g.coeff m) * Polynomial.X ^ (m 1) else 0).coeff s =
        if m = m₀ then g.coeff m else 0 := fun m _ ↦ by
    by_cases h0 : m 0 = r
    · simp only [h0, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
      by_cases h1 : m 1 = s
      · obtain rfl := (hiff m).mp ⟨h0, h1⟩; simp [m₀]
      · simp [Ne.symm h1, show m ≠ m₀ from fun h ↦ h1 ((hiff m).mpr h).2]
    · simp [h0, show m ≠ m₀ from fun h ↦ h0 ((hiff m).mpr h).1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' g.support m₀]
  by_cases hmem : m₀ ∈ g.support
  · exact ite_eq_left hmem
  · rw [ite_eq_right hmem]; exact (notMem_support_iff.mp hmem).symm

private theorem no_stable_finTwo_with_gap {g : MvPolynomial (Fin 2) ℂ}
    (hg : g.IsHalfPlaneStable) (hpd : (pderiv (0 : Fin 2) g).IsHalfPlaneStable)
    (h0 : g.coeff 0 ≠ 0) (h1 : g.coeff (Finsupp.single 0 1) = 0)
    (h11 : g.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0)
    (h2 : g.coeff (Finsupp.single 0 2) = 0) : False := by
  let A := finTwoCoeffPoly g 0; let B := finTwoCoeffPoly g 1; let C := finTwoCoeffPoly g 2
  let pv : ℂ → Polynomial ℂ := fun v ↦ coordSlice (0 : Fin 2) ![0, v] g
  have hA0 : A.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_finTwoCoeffPoly]; simpa using h0
  have hB0 : B.coeff 0 = 0 := by rw [coeff_finTwoCoeffPoly]; simpa using h1
  have hB1 : B.coeff 1 = 0 := by rw [coeff_finTwoCoeffPoly]; exact h11
  have hC0 : C.coeff 0 = 0 := by rw [coeff_finTwoCoeffPoly]; simpa using h2
  have hstab : ∀ {v : ℂ}, 0 < v.im → (pv v).IsHalfPlaneStable := fun hv ↦
    hg.coordSlice 0 fun j hj ↦ by fin_cases j <;> simp_all
  have hroots_ne : ∀ {v : ℂ}, 0 < v.im → (pv v).roots ≠ 0 := by
    intro v hv h0
    have hdeg0 : (pv v).natDegree = 0 := by
      have := (IsAlgClosed.splits (pv v)).natDegree_eq_card_roots
      rwa [h0, Multiset.card_zero] at this
    have hev : (pv v).derivative.eval Complex.I = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C, Polynomial.eval_zero]
    rw [eval_derivative_coordSlice] at hev
    exact hpd.eval_ne_zero (z := Function.update ![0, v] 0 Complex.I)
      (fun j ↦ by fin_cases j <;> simp [hv]) hev
  have hinv_im : ∀ {v : ℂ}, 0 < v.im → ∀ r ∈ (pv v).roots, 0 ≤ (r⁻¹).im := fun hv r hr ↦ by
    rw [Complex.inv_im]
    exact div_nonneg (neg_nonneg.mpr ((hstab hv).im_le_zero_of_mem_roots hr))
      (Complex.normSq_nonneg r)
  by_cases hB : B ≠ 0
  · obtain ⟨m, B₁, hBm, hB1_ne⟩ := exists_pow_mul_coeff_zero_ne hB
    have hm2 : 2 ≤ m := by
      by_contra hlt; push Not at hlt; interval_cases m
      · rw [pow_zero, one_mul] at hBm; exact hB1_ne (hBm ▸ hB0)
      · rw [pow_one] at hBm
        exact hB1_ne ((by rw [hBm, Polynomial.coeff_X_mul] : B.coeff 1 = _) ▸ hB1)
    have hB10 : B₁.eval 0 ≠ 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
    refine sector_im_nonneg_contradiction
      (mul_ne_zero (by norm_num : (-1 : ℂ) ≠ 0) (div_ne_zero hB10 hA0)) hm2 fun u hu ↦ ?_
    obtain ⟨hA_ev, hsc, hlim⟩ := tendsto_scaled_ratio_im hA0 m hBm (-1) u
    refine ge_of_tendsto hlim (hA_ev.mono fun n hAn ↦ ?_)
    let vn : ℂ := ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * u
    have hc0 : (pv vn).coeff 0 ≠ 0 := by rwa [← eval_finTwoCoeffPoly]
    have hv1 := (vieta_inv_roots hc0).1
    rw [← eval_finTwoCoeffPoly, ← eval_finTwoCoeffPoly] at hv1
    have him : 0 ≤ (-1 * (B.eval vn / A.eval vn)).im := by
      rw [neg_one_mul, ← hv1, im_multiset_sum, Multiset.map_map]
      refine Multiset.sum_nonneg fun x hx ↦ ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact hinv_im (im_pos_inv_nat_add_one_mul hu n) r hr
    rw [show (-1 * (B.eval vn / A.eval vn)).im = _ from hsc n] at him
    exact nonneg_of_mul_nonneg_right him (by positivity)
  · push Not at hB
    have hsq : ∀ {v : ℂ}, 0 < v.im → A.eval v ≠ 0 →
        (-2 * (C.eval v / A.eval v)).im = 0 ∧ 0 < (-2 * (C.eval v / A.eval v)).re := by
      intro v hv hAv
      have hc0 : (pv v).coeff 0 ≠ 0 := by rwa [← eval_finTwoCoeffPoly]
      have hc1 : (pv v).coeff 1 = 0 := by
        rw [← eval_finTwoCoeffPoly, show finTwoCoeffPoly g 1 = B from rfl, hB,
          Polynomial.eval_zero]
      obtain ⟨hv1, hv2⟩ := vieta_inv_roots hc0
      have hsum_im0 : ((pv v).roots.map fun w ↦ (w⁻¹).im).sum = 0 := by
        have h := im_multiset_sum ((pv v).roots.map (·⁻¹))
        rw [Multiset.map_map] at h
        change ((pv v).roots.map (Complex.im ∘ (·⁻¹))).sum = 0
        rw [← h, hv1, hc1, zero_div, neg_zero, Complex.zero_im]
      have hrim0 : ∀ r ∈ (pv v).roots, (r⁻¹).im = 0 := fun r hr ↦
        Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (fun x hx ↦ by
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx; exact hinv_im hv w hw)
          hsum_im0 (r⁻¹).im (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
      have hsq_eq : ((pv v).roots.map fun r ↦ (r⁻¹) ^ 2).sum = -2 * (C.eval v / A.eval v) := by
        rw [hv2, hc1, zero_div, sq, mul_zero, zero_sub, ← eval_finTwoCoeffPoly,
          ← eval_finTwoCoeffPoly]
        change -(2 * (C.eval v / A.eval v)) = _; ring
      have hpos_r : ∀ r ∈ (pv v).roots, 0 < ((r⁻¹) ^ 2).re := fun r hr ↦ by
        have hr0 : r ≠ 0 := fun h0 ↦ hc0 <| by
          have := Polynomial.isRoot_of_mem_roots hr
          rwa [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at this
        simp only [sq, Complex.mul_re, hrim0 r hr, mul_zero, sub_zero]
        exact mul_self_pos.mpr fun hre ↦ inv_ne_zero hr0 (Complex.ext hre (hrim0 r hr))
      rw [← hsq_eq, im_multiset_sum, re_multiset_sum, Multiset.map_map, Multiset.map_map]
      refine ⟨Multiset.sum_eq_zero fun x hx ↦ ?_, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        simp [Function.comp_apply, sq, Complex.mul_im, hrim0 r hr]
      · obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero (hroots_ne hv)
        exact lt_of_lt_of_le (hpos_r r₀ hr₀) (Multiset.single_le_sum (fun x hx ↦ by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx; exact (hpos_r r hr).le)
          _ (Multiset.mem_map.mpr ⟨r₀, hr₀, rfl⟩))
    by_cases hC : C = 0
    · obtain ⟨n, hAn⟩ := (tendsto_scaled_ratio_im (Q := 1) (Q₁ := 1) hA0 0
        (by simp) 1 Complex.I).1.exists
      have hpos := (hsq (im_pos_inv_nat_add_one_mul (by simp) n) hAn).2
      rw [hC, Polynomial.eval_zero, zero_div, mul_zero, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    · obtain ⟨m, C₁, hCm, hC1_ne⟩ := exists_pow_mul_coeff_zero_ne hC
      have hm1 : 1 ≤ m := by
        by_contra hlt; push Not at hlt
        obtain rfl : m = 0 := by omega
        rw [pow_zero, one_mul] at hCm; exact hC1_ne (hCm ▸ hC0)
      have hC10 : C₁.eval 0 ≠ 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
      refine sector_im_eq_zero_contradiction
        (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) (div_ne_zero hC10 hA0)) hm1 fun u hu ↦ ?_
      obtain ⟨hA_ev, hsc, hlim⟩ := tendsto_scaled_ratio_im hA0 m hCm (-2) u
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hA_ev.mono fun n hAn ↦ ?_))
      have him0 := (hsq (im_pos_inv_nat_add_one_mul hu n) hAn).1
      rw [hsc n] at him0; exact ((mul_eq_zero.mp him0).resolve_left (by positivity)).symm

end VietaHelpers

/-! ### Support Calculus for `multiPDeriv`, `coordInvert`, and Box Truncation -/

section SupportCalculus

variable {ι : Type*}

private lemma finsupp_sub_add_single {m : ι →₀ ℕ} {k : ι} {r : ℕ} (hk : r ≤ m k) :
    (m - Finsupp.single k r) + Finsupp.single k r = m := by
  classical
  ext i; by_cases hik : i = k
  · subst hik; simp [Nat.sub_add_cancel hk]
  · simp [hik]

private lemma finsupp_eq_single_of_apply_eq_degree {m : ι →₀ ℕ} {k : ι} {r : ℕ}
    (hk : m k = r) (hdeg : m.degree = r) : m = Finsupp.single k r := by
  have hadd := finsupp_sub_add_single hk.ge
  have hd : (m - Finsupp.single k r).degree = 0 := by
    have := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single, hdeg] at this; omega
  rw [← hadd, (Finsupp.degree_eq_zero_iff _).mp hd, zero_add]

private lemma finsupp_degree_one_iff {m : ι →₀ ℕ} :
    m.degree = 1 ↔ ∃ k, m = Finsupp.single k 1 := by
  refine ⟨fun hm ↦ ?_, by rintro ⟨k, rfl⟩; exact Finsupp.degree_single k 1⟩
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr
    (show m ≠ 0 from fun h ↦ by rw [h, map_zero] at hm; omega)
  have hmk : 1 ≤ m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  have hle : m k ≤ 1 := hm ▸ Finsupp.le_degree k m
  exact ⟨k, finsupp_eq_single_of_apply_eq_degree (by omega) hm⟩

private lemma finsupp_degree_two_iff {m : ι →₀ ℕ} :
    m.degree = 2 ↔ ∃ i j, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  refine ⟨fun hm ↦ ?_,
    by rintro ⟨i, j, rfl⟩; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]⟩
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
    (show m ≠ 0 from fun h ↦ by rw [h, map_zero] at hm; omega)
  have hi1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hadd := finsupp_sub_add_single hi1
  have hd : (m - Finsupp.single i 1).degree = 1 := by
    have hdeg := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single, hm] at hdeg; omega
  obtain ⟨j, hj⟩ := finsupp_degree_one_iff.mp hd
  exact ⟨i, j, by rw [← hadd, hj, add_comm]⟩

/-- Over `ℂ`, a multi-index partial derivative `multiPDeriv γ f` is supported precisely at the
shifted exponents `m` with `m + γ ∈ f.support`. -/
theorem mem_support_multiPDeriv_iff (γ : ι →₀ ℕ) (f : MvPolynomial ι ℂ) (m : ι →₀ ℕ) :
    m ∈ (multiPDeriv γ f).support ↔ m + γ ∈ f.support := by
  rw [mem_support_iff, mem_support_iff, coeff_multiPDeriv, nsmul_eq_mul, mul_ne_zero_iff]
  have hpos : 0 < ∏ i ∈ γ.support, (m i + γ i).descFactorial (γ i) :=
    Finset.prod_pos fun i _ ↦ by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact mul_pos (Nat.factorial_pos (γ i)) (Nat.choose_pos (Nat.le_add_left (γ i) (m i)))
  exact and_iff_right (Nat.cast_ne_zero.mpr hpos.ne')

/-- For `f.degreeOf i ≤ d`, signed coordinate inversion reflects the monomial support in coordinate
`i` via `m ↦ m.update i (d - m i)`. -/
theorem mem_support_coordInvert_iff {f : MvPolynomial ι ℂ} {i : ι} {d : ℕ}
    (hd : f.degreeOf i ≤ d) (m : ι →₀ ℕ) :
    m ∈ (coordInvert i d f).support ↔ m i ≤ d ∧ m.update i (d - m i) ∈ f.support := by
  rw [mem_support_iff, coeff_coordInvert hd]
  by_cases hmd : m i ≤ d <;> simp [hmd, mem_support_iff]

private noncomputable def flipOn [DecidableEq ι] (S : Finset ι) (d : ι → ℕ)
    (m : ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.onFinset (S ∪ m.support) (fun i ↦ if i ∈ S then d i - m i else m i) fun i hi ↦ by
    by_cases hS : i ∈ S
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by simpa [hS] using hi))

private lemma flipOn_apply [DecidableEq ι] (S : Finset ι) (d : ι → ℕ) (m : ι →₀ ℕ) (i : ι) :
    flipOn S d m i = if i ∈ S then d i - m i else m i := rfl

private lemma flipOn_flipOn [DecidableEq ι] {S : Finset ι} {d : ι → ℕ} {m : ι →₀ ℕ}
    (hm : ∀ i ∈ S, m i ≤ d i) : flipOn S d (flipOn S d m) = m := by
  ext i; by_cases hi : i ∈ S
  · simp [flipOn_apply, hi, Nat.sub_sub_self (hm i hi)]
  · simp [flipOn_apply, hi]

private lemma exists_stable_invert_subset [DecidableEq ι] {f : MvPolynomial ι ℂ}
    (hf : f.IsHalfPlaneStable) (S : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ S, f.degreeOf i ≤ d i) :
    ∃ g : MvPolynomial ι ℂ, g.IsHalfPlaneStable ∧
      ∀ m : ι →₀ ℕ, m ∈ g.support ↔ (∀ i ∈ S, m i ≤ d i) ∧ flipOn S d m ∈ f.support := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, fun m ↦ by simp [show flipOn ∅ d m = m by ext i; simp [flipOn_apply]]⟩
  | insert i S hi ih =>
    obtain ⟨g, hg, hsupp⟩ := ih fun j hj ↦ hd j (Finset.mem_insert_of_mem hj)
    have hdeg : g.degreeOf i ≤ d i := degreeOf_eq_sup i g ▸ Finset.sup_le fun m hm ↦ by
      rw [show m i = flipOn S d m i by simp [flipOn_apply, hi]]
      exact (monomial_le_degreeOf i ((hsupp m).mp hm).2).trans (hd i (Finset.mem_insert_self i S))
    refine ⟨coordInvert i (d i) g, hg.coordInvert hdeg, fun m ↦ ?_⟩
    have hupd : flipOn S d (m.update i (d i - m i)) = flipOn (insert i S) d m := by
      ext j; by_cases hji : j = i
      · subst hji; simp [flipOn_apply, hi]
      · simp [flipOn_apply, hji]
    rw [mem_support_coordInvert_iff hdeg, hsupp, hupd]
    exact ⟨fun ⟨hmi, hS, hfmem⟩ ↦ ⟨fun j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ hmi)
      (fun hjS ↦ by simpa [show j ≠ i from fun h ↦ hi (h ▸ hjS)] using hS j hjS), hfmem⟩,
      fun ⟨hAll, hfmem⟩ ↦ ⟨hAll i (Finset.mem_insert_self i S), fun j hjS ↦ by
        simpa [show j ≠ i from fun h ↦ hi (h ▸ hjS)] using hAll j (Finset.mem_insert_of_mem hjS),
        hfmem⟩⟩

private lemma exists_stable_box_truncate {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable)
    {u : ι →₀ ℕ} (hm₀ : ∃ m₀ ∈ f.support, ∀ i, m₀ i ≤ u i) :
    ∃ h : MvPolynomial ι ℂ, h.IsHalfPlaneStable ∧
      ∀ m : ι →₀ ℕ, m ∈ h.support ↔ (∀ i, m i ≤ u i) ∧ m ∈ f.support := by
  classical
  let S : Finset ι := f.vars ∪ u.support
  have hS_f : ∀ m ∈ f.support, ∀ i, i ∉ S → m i = 0 := fun m hm i hi ↦ by
    by_contra hne
    exact hi (Finset.mem_union_left _
      ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩))
  let d : ι → ℕ := fun i ↦ max (f.degreeOf i) (u i)
  obtain ⟨g₁, hg₁, hsupp₁⟩ := exists_stable_invert_subset hf S d fun _ _ ↦ le_max_left _ _
  let γ : ι →₀ ℕ := Finsupp.onFinset S (fun i ↦ if i ∈ S then d i - u i else 0) fun i hi ↦ by
    by_contra h; rw [ite_eq_right h] at hi; exact hi rfl
  let g₂ : MvPolynomial ι ℂ := multiPDeriv γ g₁
  have hflip : ∀ {m : ι →₀ ℕ}, (∀ i, m i ≤ u i) → flipOn S d (m + γ) = flipOn S u m := by
    intro m hle; ext i; by_cases hi : i ∈ S
    · simp only [flipOn_apply, hi, ↓reduceIte, add_apply, γ, Finsupp.onFinset_apply]
      have hmi := hle i; have hud : u i ≤ d i := le_max_right _ _; omega
    · simp [flipOn_apply, hi, γ]
  have hsupp₂ : ∀ m : ι →₀ ℕ, m ∈ g₂.support ↔
      (∀ i, m i ≤ u i) ∧ flipOn S u m ∈ f.support := fun m ↦ by
    rw [mem_support_multiPDeriv_iff, hsupp₁]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hle, h2⟩ ↦ ⟨fun i hi ↦ ?_, hflip hle ▸ h2⟩⟩
    · have hle : ∀ i, m i ≤ u i := fun i ↦ by
        by_cases hi : i ∈ S
        · have hadd := h1 i hi; have hud : u i ≤ d i := le_max_right _ _
          simp only [add_apply, γ, Finsupp.onFinset_apply, hi, ↓reduceIte] at hadd
          omega
        · have hm0 := hS_f _ h2 i hi
          simp only [flipOn_apply, hi, ↓reduceIte, add_apply, γ, Finsupp.onFinset_apply,
            add_zero] at hm0; omega
      exact ⟨hle, hflip hle ▸ h2⟩
    · simp only [add_apply, γ, Finsupp.onFinset_apply, hi, ↓reduceIte]
      have hmi := hle i; have hud : u i ≤ d i := le_max_right _ _; omega
  have hg₂_ne : g₂ ≠ 0 := by
    obtain ⟨m₀, hm₀f, hm₀le⟩ := hm₀; intro h0
    have hmem : flipOn S u m₀ ∈ g₂.support := (hsupp₂ _).mpr
      ⟨fun i ↦ by by_cases hi : i ∈ S <;> simp [flipOn_apply, hi, hm₀le i],
        by rwa [flipOn_flipOn fun i _ ↦ hm₀le i]⟩
    rw [h0, support_zero] at hmem; exact Finset.notMem_empty _ hmem
  have hg₂ := (hg₁.multiPDeriv_eq_zero_or_isHalfPlaneStable γ).resolve_left hg₂_ne
  obtain ⟨h, hh, hsupp_h⟩ := exists_stable_invert_subset hg₂ S u fun i _ ↦
    degreeOf_eq_sup i g₂ ▸ Finset.sup_le fun m hm ↦ ((hsupp₂ m).mp hm).1 i
  refine ⟨h, hh, fun m ↦ ?_⟩
  rw [hsupp_h, hsupp₂]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨hle, hfmem⟩ ↦
    ⟨fun i _ ↦ hle i, fun i ↦ by by_cases hi : i ∈ S <;> simp [flipOn_apply, hi, hle i],
      by rwa [flipOn_flipOn fun i _ ↦ hle i]⟩⟩
  have hle : ∀ i, m i ≤ u i := fun i ↦ by
    by_cases hi : i ∈ S
    · exact h1 i hi
    · simpa [flipOn_apply, hi] using h2 i
  exact ⟨hle, by rwa [flipOn_flipOn fun i _ ↦ hle i] at h3⟩

private lemma pderiv_zero_rename_collapse [DecidableEq ι] (k : ι) (h : MvPolynomial ι ℂ) :
    pderiv (0 : Fin 2) (MvPolynomial.rename (fun i ↦ if i = k then (0 : Fin 2) else 1) h) =
      MvPolynomial.rename (fun i ↦ if i = k then (0 : Fin 2) else 1) (pderiv k h) := by
  induction h using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ i hp =>
    by_cases hik : i = k
    · subst hik; simp [hp]
    · simp [hp, hik, pderiv_X_of_ne hik, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]

private lemma mapDomain_collapse_apply_zero [DecidableEq ι] (k : ι) (m : ι →₀ ℕ) :
    m.mapDomain (fun i ↦ if i = k then (0 : Fin 2) else 1) 0 = m k := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i a m _ _ ih =>
    rw [Finsupp.mapDomain_add, add_apply, Finsupp.mapDomain_single, ih, add_apply]
    by_cases hik : i = k <;> simp [hik]

private lemma coeff_rename_collapse [DecidableEq ι] (k : ι) (h : MvPolynomial ι ℂ)
    (n : Fin 2 →₀ ℕ) :
    (MvPolynomial.rename (fun i ↦ if i = k then (0 : Fin 2) else 1) h).coeff n =
      ∑ m ∈ h.support,
        if m.mapDomain (fun i ↦ if i = k then (0 : Fin 2) else 1) = n then h.coeff m else 0 := by
  conv_lhs => rw [h.as_sum, map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [rename_monomial, coeff_monomial]; exact if_congr eq_comm rfl rfl

private lemma eq_single_of_mapDomain_collapse [DecidableEq ι] {k : ι} {m : ι →₀ ℕ} {r : ℕ}
    (h : m.mapDomain (fun i ↦ if i = k then (0 : Fin 2) else 1) = Finsupp.single 0 r) :
    m = Finsupp.single k r :=
  finsupp_eq_single_of_apply_eq_degree
    (by have := DFunLike.congr_fun h 0; simpa [mapDomain_collapse_apply_zero] using this)
    (by rw [← Finsupp.degree_mapDomain (fun i ↦ if i = k then (0 : Fin 2) else 1), h,
      Finsupp.degree_single])

private lemma exists_of_mapDomain_collapse_add [DecidableEq ι] {k : ι} {m : ι →₀ ℕ}
    (h : m.mapDomain (fun i ↦ if i = k then (0 : Fin 2) else 1) =
      Finsupp.single 0 1 + Finsupp.single 1 1) :
    ∃ j, m = Finsupp.single k 1 + Finsupp.single j 1 := by
  have hk : m k = 1 := by
    have := DFunLike.congr_fun h 0; simpa [mapDomain_collapse_apply_zero] using this
  have hdeg : m.degree = 2 := by
    rw [← Finsupp.degree_mapDomain (fun i ↦ if i = k then (0 : Fin 2) else 1), h, map_add]; simp
  have hadd := finsupp_sub_add_single hk.ge
  have hd : (m - Finsupp.single k 1).degree = 1 := by
    have := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single, hdeg] at this; omega
  obtain ⟨j, hj⟩ := finsupp_degree_one_iff.mp hd
  exact ⟨j, by rw [← hadd, hj, add_comm]⟩

end SupportCalculus

/-! ### Brändén's Jump-System Theorem -/

section BrandenJumpSystem

open PaperLib.Combinatorics (IsJumpSystem finsuppToInt coordReflect stepSet)
open PaperLib.MvPolynomial (exponentSupportInt mem_exponentSupportInt_iff
  finsuppToInt_mem_exponentSupportInt_iff exchange_of_isJumpSystem_isHomogeneous)

private lemma two_step_from_zero {ι : Type*} {g : MvPolynomial ι ℂ} (hg : g.IsHalfPlaneStable)
    {β' : ι →₀ ℕ} (h0g : (0 : ι →₀ ℕ) ∈ g.support) (hβ'g : β' ∈ g.support)
    {k : ι} (hk : 1 ≤ β' k) :
    Finsupp.single k 1 ∈ g.support ∨
      ∃ j : ι, (∀ i, (Finsupp.single k 1 + Finsupp.single j 1 : ι →₀ ℕ) i ≤ β' i) ∧
        Finsupp.single k 1 + Finsupp.single j 1 ∈ g.support := by
  classical
  by_cases h1 : Finsupp.single k 1 ∈ g.support
  · exact Or.inl h1
  right; by_contra hno; push Not at hno
  obtain ⟨h, hh, hsupp_h⟩ := exists_stable_box_truncate hg ⟨0, h0g, fun _ ↦ Nat.zero_le _⟩
  have h0h : h.coeff 0 ≠ 0 := by
    rw [← mem_support_iff, hsupp_h]; exact ⟨fun _ ↦ Nat.zero_le _, h0g⟩
  have h1h : h.coeff (Finsupp.single k 1) = 0 :=
    notMem_support_iff.mp fun hm ↦ h1 ((hsupp_h _).mp hm).2
  have h2h : ∀ j : ι, h.coeff (Finsupp.single k 1 + Finsupp.single j 1) = 0 := fun j ↦
    notMem_support_iff.mp fun hm ↦ hno j ((hsupp_h _).mp hm).1 ((hsupp_h _).mp hm).2
  have hpdk_ne : pderiv k h ≠ 0 := fun h0 ↦ by
    have hmem : β' - Finsupp.single k 1 ∈ (multiPDeriv (Finsupp.single k 1) h).support := by
      rw [mem_support_multiPDeriv_iff, finsupp_sub_add_single hk]
      exact (hsupp_h β').mpr ⟨fun _ ↦ le_rfl, hβ'g⟩
    rw [multiPDeriv_single_one, h0, support_zero] at hmem; exact Finset.notMem_empty _ hmem
  have hpdk := (hh.pderiv_eq_zero_or_isHalfPlaneStable k).resolve_left hpdk_ne
  let φ : ι → Fin 2 := fun i ↦ if i = k then 0 else 1
  let g₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.rename φ h
  have hzero : ∀ n, (∀ m, m.mapDomain φ = n → h.coeff m = 0) → g₂.coeff n = 0 := fun n hvan ↦ by
    rw [coeff_rename_collapse]
    exact Finset.sum_eq_zero fun m _ ↦ by
      split_ifs with hm
      · exact hvan m hm
      · rfl
  have hg₂_0 : g₂.coeff 0 ≠ 0 := by
    rw [coeff_rename_collapse, Finset.sum_eq_single (0 : ι →₀ ℕ)]
    · simpa using h0h
    · intro m _ hm0; exact ite_eq_right fun hmap ↦ hm0 (by
        simpa using eq_single_of_mapDomain_collapse (r := 0) (by simpa using hmap))
    · exact fun h0not ↦ absurd (mem_support_iff.mpr h0h) h0not
  refine no_stable_finTwo_with_gap (hh.rename φ)
    (by rw [show pderiv 0 g₂ = MvPolynomial.rename φ (pderiv k h) from
      pderiv_zero_rename_collapse k h]; exact hpdk.rename φ) hg₂_0
    (hzero _ fun m hm ↦ eq_single_of_mapDomain_collapse hm ▸ h1h)
    (hzero _ fun m hm ↦ by obtain ⟨j, rfl⟩ := exists_of_mapDomain_collapse_add hm; exact h2h j)
    (hzero _ fun m hm ↦ by
      rw [eq_single_of_mapDomain_collapse hm, show Finsupp.single k 2 =
        Finsupp.single k 1 + Finsupp.single k 1 by ext i; by_cases hik : i = k <;> simp [hik]]
      exact h2h k)

/-- **Brändén's jump-system theorem.** For any finite index type `ι` and any half-plane stable
polynomial `f : MvPolynomial ι ℂ`, the integer exponent support
`PaperLib.MvPolynomial.exponentSupportInt f` is a jump system
(`PaperLib.Combinatorics.IsJumpSystem`). -/
theorem IsHalfPlaneStable.isJumpSystem_exponentSupportInt {ι : Type*} [Fintype ι]
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) :
    PaperLib.Combinatorics.IsJumpSystem (PaperLib.MvPolynomial.exponentSupportInt f) := by
  classical
  rw [PaperLib.Combinatorics.isJumpSystem_iff]
  rintro a ha b hb σ hσ
  obtain ⟨α, hαc, rfl⟩ := mem_exponentSupportInt_iff.mp ha
  obtain ⟨β, hβc, rfl⟩ := mem_exponentSupportInt_iff.mp hb
  have hα : α ∈ f.support := mem_support_iff.mpr hαc
  have hβ : β ∈ f.support := mem_support_iff.mpr hβc
  let S : Finset ι := Finset.univ.filter fun i ↦ β i < α i
  let d : ι → ℕ := fun i ↦ f.degreeOf i
  obtain ⟨f₁, hf₁, hsupp₁⟩ := exists_stable_invert_subset hf S d fun _ _ ↦ le_rfl
  let shift : ι → ℤ := fun i ↦ if i ∈ S then (d i : ℤ) else 0
  let T : (ι → ℤ) → (ι → ℤ) := fun x ↦ coordReflect (· ∈ S) x + shift
  have hT_invol : ∀ x, T (T x) = x := fun x ↦ by
    funext i; by_cases hi : i ∈ S <;> simp [T, shift, hi]
  have hT_add : ∀ x y, T (x + y) = T x + coordReflect (· ∈ S) y := fun x y ↦ by
    dsimp [T]; rw [PaperLib.Combinatorics.coordReflect_add]; abel
  have hT_flip : ∀ m : ι →₀ ℕ, (∀ i ∈ S, m i ≤ d i) →
      finsuppToInt (flipOn S d m) = T (finsuppToInt m) := fun m hm ↦ by
    funext i; by_cases hi : i ∈ S
    · simp only [PaperLib.Combinatorics.finsuppToInt_apply, flipOn_apply, hi, ↓reduceIte, T,
        Pi.add_apply, PaperLib.Combinatorics.coordReflect_apply, shift,
        Nat.cast_sub (hm i hi)]; ring
    · simp [T, shift, flipOn_apply, hi]
  have hmem_T : ∀ m : ι →₀ ℕ, m ∈ f₁.support →
      T (finsuppToInt m) ∈ exponentSupportInt f := fun m hm ↦ by
    obtain ⟨hle, hmf⟩ := (hsupp₁ m).mp hm
    rw [← hT_flip m hle]
    exact finsuppToInt_mem_exponentSupportInt_iff.mpr (mem_support_iff.mp hmf)
  let α₁ := flipOn S d α; let β₁ := flipOn S d β
  have hαd : ∀ i ∈ S, α i ≤ d i := fun i _ ↦ monomial_le_degreeOf i hα
  have hβd : ∀ i ∈ S, β i ≤ d i := fun i _ ↦ monomial_le_degreeOf i hβ
  have hα₁ : α₁ ∈ f₁.support := (hsupp₁ α₁).mpr
    ⟨fun i hi ↦ by simp [α₁, flipOn_apply, hi], by rwa [flipOn_flipOn hαd]⟩
  have hβ₁ : β₁ ∈ f₁.support := (hsupp₁ β₁).mpr
    ⟨fun i hi ↦ by simp [β₁, flipOn_apply, hi], by rwa [flipOn_flipOn hβd]⟩
  have hle₁ : ∀ i, α₁ i ≤ β₁ i := fun i ↦ by
    by_cases hi : i ∈ S
    · have := (Finset.mem_filter.mp hi).2; have := hαd i hi
      simp only [α₁, β₁, flipOn_apply, hi, ↓reduceIte]; omega
    · simp [α₁, β₁, flipOn_apply, hi, show α i ≤ β i by simpa [S] using hi]
  have hstep_T : ∀ x y, stepSet (T x) (T y) = coordReflect (· ∈ S) '' stepSet x y := fun x y ↦ by
    dsimp [T]
    rw [PaperLib.Combinatorics.stepSet_add_right, PaperLib.Combinatorics.stepSet_coordReflect]
  let σ' := coordReflect (· ∈ S) σ
  have hσ'_mem : σ' ∈ stepSet (finsuppToInt α₁) (finsuppToInt β₁) := by
    rw [hT_flip α hαd, hT_flip β hβd, hstep_T]; exact ⟨σ, hσ, rfl⟩
  obtain ⟨k, hσk⟩ := PaperLib.Combinatorics.mem_stepSet_iff_exists_single.mp hσ'_mem
  have ⟨hk_lt, hσ'_eq⟩ : α₁ k < β₁ k ∧ σ' = Pi.single k 1 := by
    rcases hσk with ⟨hlt, heq⟩ | ⟨hlt, _⟩
    · exact ⟨by simpa [PaperLib.Combinatorics.finsuppToInt_apply] using hlt, heq⟩
    · exfalso; have := hle₁ k
      simp only [PaperLib.Combinatorics.finsuppToInt_apply] at hlt; omega
  have h0g : (0 : ι →₀ ℕ) ∈ (multiPDeriv α₁ f₁).support := by
    rw [mem_support_multiPDeriv_iff, zero_add]; exact hα₁
  have hg := (hf₁.multiPDeriv_eq_zero_or_isHalfPlaneStable α₁).resolve_left fun h0 ↦ by
    rw [h0, support_zero] at h0g; exact Finset.notMem_empty _ h0g
  let β' : ι →₀ ℕ := β₁ - α₁
  have hβ'g : β' ∈ (multiPDeriv α₁ f₁).support := by
    rw [mem_support_multiPDeriv_iff]
    rwa [show β' + α₁ = β₁ by ext i; exact Nat.sub_add_cancel (hle₁ i)]
  have hσ_back := PaperLib.Combinatorics.coordReflect_coordReflect (· ∈ S) σ
  have hk_pos : 1 ≤ β' k := by simp only [β', Finsupp.tsub_apply]; omega
  rcases two_step_from_zero hg h0g hβ'g hk_pos with h1 | ⟨j, hjle, h2⟩
  · left
    have hback := hmem_T _ (by rwa [mem_support_multiPDeriv_iff, add_comm] at h1)
    rwa [PaperLib.Combinatorics.finsuppToInt_add, PaperLib.Combinatorics.finsuppToInt_single,
      Nat.cast_one, ← hσ'_eq, hT_flip α hαd, hT_add, hT_invol, hσ_back] at hback
  · right
    have hmem2 : α₁ + Finsupp.single k 1 + Finsupp.single j 1 ∈ f₁.support := by
      rwa [mem_support_multiPDeriv_iff, show Finsupp.single k 1 + Finsupp.single j 1 + α₁ =
        α₁ + Finsupp.single k 1 + Finsupp.single j 1 by abel] at h2
    refine ⟨coordReflect (· ∈ S) (Pi.single j 1), ?_, ?_⟩
    · have hτ' : Pi.single j (1 : ℤ) ∈
          stepSet (T (finsuppToInt α + σ)) (T (finsuppToInt β)) := by
        rw [hT_add, ← hT_flip α hαd, ← hT_flip β hβd,
          PaperLib.Combinatorics.piSingle_one_mem_stepSet_iff]
        have hbj := hjle j; simp only [add_apply, β', Finsupp.tsub_apply] at hbj
        simp only [Pi.add_apply, PaperLib.Combinatorics.finsuppToInt_apply]
        change ((α₁ j : ℤ) + σ' j) < (β₁ j : ℤ); rw [hσ'_eq]
        by_cases hjk : j = k
        · subst hjk; simp only [Finsupp.single_eq_same] at hbj; simp only [Pi.single_eq_same]
          have := hle₁ j; omega
        · simp only [Finsupp.single_eq_of_ne hjk, Finsupp.single_eq_same, zero_add] at hbj
          simp only [Pi.single_eq_of_ne hjk, add_zero]; have := hle₁ j; omega
      rw [show stepSet (finsuppToInt α + σ) (finsuppToInt β) =
          coordReflect (· ∈ S) '' stepSet (T (finsuppToInt α + σ)) (T (finsuppToInt β)) by
        rw [← hstep_T, hT_invol, hT_invol]]
      exact ⟨Pi.single j 1, hτ', rfl⟩
    · have hback := hmem_T _ hmem2
      rwa [PaperLib.Combinatorics.finsuppToInt_add, PaperLib.Combinatorics.finsuppToInt_add,
        PaperLib.Combinatorics.finsuppToInt_single, PaperLib.Combinatorics.finsuppToInt_single,
        Nat.cast_one, ← hσ'_eq, hT_flip α hαd, hT_add, hT_add, hT_invol, hσ_back] at hback

/-- M-convex exchange property for homogeneous half-plane stable polynomials over an arbitrary
index type `ι` (without `[Fintype ι]`). -/
theorem IsHalfPlaneStable.exchange_of_isHomogeneous {ι : Type*} {f : MvPolynomial ι ℂ} {d : ℕ}
    (hf : f.IsHalfPlaneStable) (hdeg : f.IsHomogeneous d) {α β : ι →₀ ℕ}
    (hα : α ∈ f.support) (hβ : β ∈ f.support) {i : ι} (hi : β i < α i) :
    ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ f.support := by
  classical
  obtain ⟨g, hgf⟩ := exists_rename_eq_of_vars_subset_range f ((↑) : f.vars → ι)
    Subtype.val_injective (by simp)
  have hg := (isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective g).mp (hgf.symm ▸ hf)
  have hg_deg := (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).mp (hgf.symm ▸ hdeg)
  have hsupp_eq : f.support = g.support.image (Finsupp.mapDomain Subtype.val) :=
    (congrArg support hgf.symm).trans (support_rename_of_injective Subtype.val_injective)
  obtain ⟨α', hα', hα_eq⟩ := Finset.mem_image.mp (hsupp_eq ▸ hα)
  obtain ⟨β', hβ', hβ_eq⟩ := Finset.mem_image.mp (hsupp_eq ▸ hβ)
  let i' : f.vars := ⟨i, (mem_vars_iff_mem_support i).mpr
    ⟨α, hα, Finsupp.mem_support_iff.mpr (by omega)⟩⟩
  have hα_val : ∀ k : f.vars, α' k = α k := fun k ↦ by
    rw [← hα_eq, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  have hβ_val : ∀ k : f.vars, β' k = β k := fun k ↦ by
    rw [← hβ_eq, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  have hi' : finsuppToInt β' i' < finsuppToInt α' i' := by
    simp only [PaperLib.Combinatorics.finsuppToInt_apply, hα_val, hβ_val]; exact_mod_cast hi
  obtain ⟨j', hj', hmem'⟩ := exchange_of_isJumpSystem_isHomogeneous hg_deg
    hg.isJumpSystem_exponentSupportInt
    (finsuppToInt_mem_exponentSupportInt_iff.mpr (mem_support_iff.mp hα'))
    (finsuppToInt_mem_exponentSupportInt_iff.mpr (mem_support_iff.mp hβ')) hi'
  have hj_lt : α j'.val < β j'.val := by
    simp only [PaperLib.Combinatorics.finsuppToInt_apply, hα_val, hβ_val] at hj'
    exact_mod_cast hj'
  have hji' : j' ≠ i' := fun heq ↦ by
    have : α i < β i := by simpa [heq, i'] using hj_lt
    omega
  have hα'i : 1 ≤ α' i' := by rw [hα_val i']; change 1 ≤ α i; omega
  have heq' : finsuppToInt (α' - Finsupp.single i' 1 + Finsupp.single j' 1) =
      finsuppToInt α' - Pi.single i' 1 + Pi.single j' 1 := by
    funext k; by_cases hki : k = i'
    · subst hki; simp [hji'.symm, Nat.cast_sub hα'i]
    · by_cases hkj : k = j'
      · subst hkj; simp [hji']
      · simp [hki, hkj]
  rw [← heq', finsuppToInt_mem_exponentSupportInt_iff, ← mem_support_iff] at hmem'
  have hsub_add : (α' - Finsupp.single i' 1).mapDomain Subtype.val + Finsupp.single i 1 = α := by
    rw [← Finsupp.mapDomain_single (a := i') (b := 1) (f := Subtype.val), ← Finsupp.mapDomain_add,
      finsupp_sub_add_single hα'i, hα_eq]
  have hsub : (α' - Finsupp.single i' 1).mapDomain Subtype.val = α - Finsupp.single i 1 := by
    ext k; have := DFunLike.congr_fun hsub_add k
    simp only [add_apply] at this; simp only [Finsupp.tsub_apply]; omega
  refine ⟨j'.val, hj_lt, ?_⟩
  rw [hsupp_eq]
  refine Finset.mem_image.mpr ⟨_, hmem', ?_⟩
  rw [Finsupp.mapDomain_add, hsub, Finsupp.mapDomain_single]

end BrandenJumpSystem

/-! ### Choe--Oxley--Sokal--Wagner Same-Phase Theorem -/

section SamePhase

variable {ι : Type*}

/-- Exact characterization of half-plane stability for a two-variable linear form
`C c₁ * X i + C c₂ * X j` (`i ≠ j`, `c₁ ≠ 0`, `c₂ ≠ 0`): the ratio `c₁ / c₂` must be a strictly
positive real number. -/
theorem isHalfPlaneStable_linear_two_iff {i j : ι} (hij : i ≠ j) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (C c₁ * X i + C c₂ * X j : MvPolynomial ι ℂ).IsHalfPlaneStable ↔
      (c₁ / c₂).im = 0 ∧ 0 < (c₁ / c₂).re := by
  classical
  set q : ℂ := c₁ / c₂
  have hq : q ≠ 0 := div_ne_zero hc₁ hc₂
  refine ⟨fun hst ↦ ?_, fun ⟨hq_im, hq_re⟩ ↦ ?_⟩
  · have him_nn : ∀ w : ℂ, 0 < w.im → 0 ≤ (q * w).im := fun w hw ↦ by
      by_contra hlt; push Not at hlt
      let z : ι → ℂ := fun k ↦ if k = i then w else if k = j then -(q * w) else Complex.I
      have hne := hst.eval_ne_zero (z := z) fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [z, hw]
        · by_cases hkj : k = j
          · subst hkj; simp only [z, hij.symm, ↓reduceIte, Complex.neg_im]; linarith
          · simp [z, hki, hkj]
      simp only [map_add, map_mul, eval_C, eval_X, z, ↓reduceIte, hij.symm] at hne
      exact hne (by dsimp [q]; field_simp [hc₂]; ring)
    have hq_im : q.im = 0 := by
      by_contra hne
      have hge := him_nn ((-(q.re + 1) / q.im : ℝ) + Complex.I) (by simp)
      have hcalc : (q * ((-(q.re + 1) / q.im : ℝ) + Complex.I)).im = -1 := by
        simp [Complex.mul_im]; field_simp [hne]; ring
      linarith
    have hq_re_nn : 0 ≤ q.re := by simpa [Complex.mul_im] using him_nn Complex.I (by simp)
    exact ⟨hq_im, lt_of_le_of_ne hq_re_nn fun h0 ↦ hq (Complex.ext h0.symm hq_im)⟩
  · refine isHalfPlaneStable_iff_forall.mpr fun z hz hzero ↦ ?_
    simp only [map_add, map_mul, eval_C, eval_X] at hzero
    have hc1 : c₁ = (q.re : ℂ) * c₂ := by rw [← eq_ofReal_re hq_im, div_mul_cancel₀ c₁ hc₂]
    have hsum0 : (q.re : ℂ) * z i + z j = 0 :=
      (mul_eq_zero.mp (by rw [hc1] at hzero; linear_combination hzero :
        c₂ * ((q.re : ℂ) * z i + z j) = 0)).resolve_left hc₂
    have him := congrArg Complex.im hsum0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at him
    linarith [mul_pos hq_re (hz i), hz j]

private lemma monomial_single_one (k : ι) (c : ℂ) :
    monomial (Finsupp.single k 1) c = C c * X k := by rw [X, C_mul_monomial, mul_one]

private lemma single_one_ne_single_one {i j : ι} (hij : i ≠ j) :
    Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun h ↦ by
  have := DFunLike.congr_fun h i; simp [hij] at this

/-- Degree-1 same-phase lemma: for any homogeneous degree-1 half-plane stable polynomial `f`,
any two nonzero coefficients are positive real multiples of one another. -/
theorem IsHalfPlaneStable.same_phase_of_isHomogeneous_one {f : MvPolynomial ι ℂ}
    (hf : f.IsHalfPlaneStable) (hdeg : f.IsHomogeneous 1) {i j : ι}
    (hi : f.coeff (Finsupp.single i 1) ≠ 0) (hj : f.coeff (Finsupp.single j 1) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ f.coeff (Finsupp.single i 1) = (r : ℂ) * f.coeff (Finsupp.single j 1) := by
  classical
  by_cases hij : i = j
  · subst hij; exact ⟨1, one_pos, by simp⟩
  let S : Finset ι := (f.vars.erase i).erase j
  let g : MvPolynomial ι ℂ := subsetSpecialize S (fun _ ↦ 0) f
  have heval : ∀ z : ι → ℂ, eval z g =
      f.coeff (Finsupp.single i 1) * z i + f.coeff (Finsupp.single j 1) * z j := fun z ↦ by
    rw [eval_subsetSpecialize]; conv_lhs => rw [f.as_sum, map_sum]
    have hterm : ∀ m ∈ f.support,
        eval (fun k ↦ if k ∈ S then 0 else z k) (monomial m (f.coeff m)) =
          if m = Finsupp.single i 1 then f.coeff (Finsupp.single i 1) * z i
          else if m = Finsupp.single j 1 then f.coeff (Finsupp.single j 1) * z j else 0 := by
      intro m hm
      obtain ⟨k, rfl⟩ := finsupp_degree_one_iff.mp
        (by by_contra hne; exact mem_support_iff.mp hm (hdeg.coeff_eq_zero hne))
      rw [monomial_single_one, map_mul, eval_C, eval_X]
      by_cases hki : k = i
      · subst hki; simp [S]
      · by_cases hkj : k = j
        · subst hkj; simp [S, single_one_ne_single_one hki]
        · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr
            ⟨hki, (mem_vars_iff_mem_support k).mpr ⟨Finsupp.single k 1, hm, by simp⟩⟩⟩
          simp [hkS, single_one_ne_single_one hki, single_one_ne_single_one hkj]
    rw [Finset.sum_congr rfl hterm]
    have hne := single_one_ne_single_one hij
    rw [← Finset.add_sum_erase _ _ (mem_support_iff.mpr hi), ite_eq_left rfl,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, mem_support_iff.mpr hj⟩),
      ite_eq_right hne.symm, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
    intro m hm
    have hm1 := Finset.mem_erase.mp hm; have hm2 := Finset.mem_erase.mp hm1.2
    simp [hm1.1, hm2.1]
  have hg_ne : g ≠ 0 := fun h0 ↦ hi <| by
    have hev := heval (fun k ↦ if k = i then 1 else 0)
    simp only [h0, map_zero, ↓reduceIte, mul_one, ite_eq_right (Ne.symm hij), mul_zero,
      add_zero] at hev
    exact hev.symm
  have hg_stab : g.IsHalfPlaneStable := by
    have h0 := hf.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable S (fun _ ↦ 0)
    exact (show g = 0 ∨ g.IsHalfPlaneStable by simpa [g] using h0).resolve_left hg_ne
  have hlin : (C (f.coeff (Finsupp.single i 1)) * X i +
      C (f.coeff (Finsupp.single j 1)) * X j).IsHalfPlaneStable :=
    isHalfPlaneStable_iff_forall.mpr fun z hz ↦ by
      simpa [heval z] using hg_stab.eval_ne_zero hz
  obtain ⟨hqim, hqre⟩ := (isHalfPlaneStable_linear_two_iff hij hi hj).mp hlin
  exact ⟨(f.coeff (Finsupp.single i 1) / f.coeff (Finsupp.single j 1)).re, hqre, by
    rw [← eq_ofReal_re hqim, div_mul_cancel₀ _ hj]⟩

/-- **Choe--Oxley--Sokal--Wagner same-phase theorem.** For an arbitrary index type `ι` (without
`[Fintype ι]`), if `f : MvPolynomial ι ℂ` is homogeneous of degree `d` and half-plane stable, then
any two nonzero coefficients of `f` are positive real multiples of one another. -/
theorem IsHalfPlaneStable.exists_pos_real_coeff_eq_mul {f : MvPolynomial ι ℂ} {d : ℕ}
    (hf : f.IsHalfPlaneStable) (hdeg : f.IsHomogeneous d) {α β : ι →₀ ℕ}
    (hα : α ∈ f.support) (hβ : β ∈ f.support) :
    ∃ r : ℝ, 0 < r ∧ f.coeff α = (r : ℂ) * f.coeff β := by
  classical
  have hweight : ∀ u : ι →₀ ℕ, u ∈ f.support → u.degree = d := fun u hu ↦ by
    rw [Finsupp.degree_eq_weight_one]; exact hdeg (mem_support_iff.mp hu)
  suffices ∀ n : ℕ, ∀ α β : ι →₀ ℕ, α ∈ f.support → β ∈ f.support → (α - β).degree = n →
      ∃ r : ℝ, 0 < r ∧ f.coeff α = (r : ℂ) * f.coeff β from this _ α β hα hβ rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β hα hβ hn
    by_cases hαβ : α = β
    · subst hαβ; exact ⟨1, one_pos, by simp⟩
    obtain ⟨i, hi⟩ : ∃ i, β i < α i := by
      by_contra hle; push Not at hle
      have hadd : (β - α) + α = β := by ext k; exact Nat.sub_add_cancel (hle k)
      have hd : (β - α).degree = 0 := by
        have := congrArg Finsupp.degree hadd
        rw [map_add, hweight α hα, hweight β hβ] at this; omega
      exact hαβ (by rw [← hadd, (Finsupp.degree_eq_zero_iff _).mp hd, zero_add])
    obtain ⟨j, hj, hα'_mem⟩ := hf.exchange_of_isHomogeneous hdeg hα hβ hi
    let γ : ι →₀ ℕ := α - Finsupp.single i 1
    let α' : ι →₀ ℕ := γ + Finsupp.single j 1
    have hji : j ≠ i := by rintro rfl; omega
    have hγα : Finsupp.single i 1 + γ = α := by
      rw [add_comm]; exact finsupp_sub_add_single (by omega)
    have hγα' : Finsupp.single j 1 + γ = α' := add_comm _ _
    have hlt : (α' - β).degree < n := by
      have hdiff : (α' - β) + Finsupp.single i 1 = α - β := by
        ext k; by_cases hki : k = i
        · subst hki; simp [α', γ, hji.symm]; omega
        · by_cases hkj : k = j
          · subst hkj; simp [α', γ, hji]; omega
          · simp [α', γ, hki, hkj]
      have := congrArg Finsupp.degree hdiff
      rw [map_add, Finsupp.degree_single, hn] at this; omega
    let g := multiPDeriv γ f
    have hg_i : g.coeff (Finsupp.single i 1) ≠ 0 := by
      rw [← mem_support_iff, mem_support_multiPDeriv_iff, hγα]; exact hα
    have hg_j : g.coeff (Finsupp.single j 1) ≠ 0 := by
      rw [← mem_support_iff, mem_support_multiPDeriv_iff, hγα']; exact hα'_mem
    have hg_stab := (hf.multiPDeriv_eq_zero_or_isHalfPlaneStable γ).resolve_left fun h0 ↦
      hg_i (by simp [g, h0])
    have hg_deg : g.IsHomogeneous 1 := fun m hm ↦ by
      have hm_d := hweight (m + γ)
        ((mem_support_multiPDeriv_iff γ f m).mp (mem_support_iff.mpr hm))
      have hγ_d : γ.degree + 1 = d := by
        rw [← hweight α hα, ← hγα, map_add, Finsupp.degree_single]; omega
      rw [map_add] at hm_d
      rw [show (1 : ι → ℕ) = fun _ ↦ 1 from rfl, ← Finsupp.degree_eq_weight_one]; omega
    obtain ⟨r₁, hr₁, hcoeff_eq⟩ := hg_stab.same_phase_of_isHomogeneous_one hg_deg hg_i hg_j
    rw [coeff_multiPDeriv, coeff_multiPDeriv, hγα, hγα', nsmul_eq_mul, nsmul_eq_mul] at hcoeff_eq
    have hpos : ∀ u : ι →₀ ℕ, 0 < ∏ k ∈ γ.support, (u k + γ k).descFactorial (γ k) := fun u ↦
      Finset.prod_pos fun k _ ↦ by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact mul_pos (Nat.factorial_pos _) (Nat.choose_pos (Nat.le_add_left _ _))
    set c₁ := ∏ k ∈ γ.support, ((Finsupp.single i 1) k + γ k).descFactorial (γ k)
    set c₂ := ∏ k ∈ γ.support, ((Finsupp.single j 1) k + γ k).descFactorial (γ k)
    have hc₁ : 0 < c₁ := hpos _; have hc₂ : 0 < c₂ := hpos _
    have hstep : f.coeff α = ((r₁ * (c₂ : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) * f.coeff α' := by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hc₁.ne']; linear_combination hcoeff_eq
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := ih _ hlt α' β hα'_mem hβ rfl
    exact ⟨r₁ * (c₂ : ℝ) / (c₁ : ℝ) * r₂, by positivity, by rw [hstep, hr₂_eq]; push_cast; ring⟩

/-- All nonzero coefficients of a homogeneous half-plane stable polynomial share the same complex
argument. -/
theorem IsHalfPlaneStable.arg_coeff_eq_arg_coeff {f : MvPolynomial ι ℂ} {d : ℕ}
    (hf : f.IsHalfPlaneStable) (hdeg : f.IsHomogeneous d) {α β : ι →₀ ℕ}
    (hα : α ∈ f.support) (hβ : β ∈ f.support) :
    Complex.arg (f.coeff α) = Complex.arg (f.coeff β) := by
  obtain ⟨r, hr, heq⟩ := hf.exists_pos_real_coeff_eq_mul hdeg hα hβ
  rw [heq, Complex.arg_ofReal_mul hr]

/-- Every homogeneous half-plane stable polynomial has a common unit-modulus phase `u` such that
every nonzero coefficient is a strictly positive real multiple of `u`. -/
theorem IsHalfPlaneStable.exists_unit_coeff_eq_pos_mul {f : MvPolynomial ι ℂ} {d : ℕ}
    (hf : f.IsHalfPlaneStable) (hdeg : f.IsHomogeneous d) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ m ∈ f.support, ∃ r : ℝ, 0 < r ∧ f.coeff m = (r : ℂ) * u := by
  obtain ⟨m₀, hm₀⟩ := Finset.ne_empty_iff_nonempty.mp fun hemp ↦
    hf.ne_zero (support_eq_empty.mp hemp)
  have hpos : 0 < ‖f.coeff m₀‖ := norm_pos_iff.mpr (mem_support_iff.mp hm₀)
  refine ⟨f.coeff m₀ / (‖f.coeff m₀‖ : ℂ), by simp [div_self hpos.ne'], fun m hm ↦ ?_⟩
  obtain ⟨r, hr, heq⟩ := hf.exists_pos_real_coeff_eq_mul hdeg hm hm₀
  refine ⟨r * ‖f.coeff m₀‖, mul_pos hr hpos, ?_⟩
  rw [heq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']

end SamePhase

/-! ### Coprime Stable Binomial Classification -/

section BinomialClassification

variable {ι : Type*}

/-- For any half-plane stable binomial `monomial α cα + monomial β cβ` (`cα ≠ 0`, `cβ ≠ 0`) over
a finite index type `ι`, the integer `ℓ¹` distance between `α` and `β` is at most `2`. -/
theorem IsHalfPlaneStable.binomial_l1Dist_le_two [Fintype ι] {α β : ι →₀ ℕ} {cα cβ : ℂ}
    (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    (h : (monomial α cα + monomial β cβ).IsHalfPlaneStable) :
    PaperLib.Combinatorics.l1DistInt (PaperLib.Combinatorics.finsuppToInt α)
      (PaperLib.Combinatorics.finsuppToInt β) ≤ 2 :=
  (PaperLib.MvPolynomial.isJumpSystem_exponentSupportInt_binomial_iff hcα hcβ).mp
    h.isJumpSystem_exponentSupportInt

/-- Exact characterization of half-plane stability for an affine monomial `C c₀ + C c₁ * X i`
(`c₁ ≠ 0`). -/
theorem isHalfPlaneStable_C_add_C_mul_X_iff (i : ι) {c₀ c₁ : ℂ} (hc₁ : c₁ ≠ 0) :
    (C c₀ + C c₁ * X i : MvPolynomial ι ℂ).IsHalfPlaneStable ↔ (-c₀ / c₁).im ≤ 0 := by
  refine ⟨fun hst ↦ (Polynomial.isHalfPlaneStable_linear_iff hc₁).mp
      (Polynomial.isHalfPlaneStable_iff_forall.mpr fun w hw h0 ↦ ?_), fun him ↦ ?_⟩
  · have hev := hst.eval_ne_zero (z := fun _ ↦ w) (fun _ ↦ hw)
    simp only [map_add, map_mul, eval_C, eval_X] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at h0
    exact hev h0
  · refine isHalfPlaneStable_iff_forall.mpr fun z hz h0 ↦ ?_
    have hne := ((Polynomial.isHalfPlaneStable_linear_iff hc₁).mpr him).eval_ne_zero (hz i)
    simp only [map_add, map_mul, eval_C, eval_X] at h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hne
    exact hne h0

/-- Exact characterization of half-plane stability for a degree-2 constant-plus-monomial binomial
`C c₀ + C c₁ * X i * X j` (`c₀ ≠ 0`, `c₁ ≠ 0`), valid for both `i = j` and `i ≠ j`. -/
theorem isHalfPlaneStable_C_add_C_mul_X_mul_X_iff (i j : ι) {c₀ c₁ : ℂ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    (C c₀ + C c₁ * X i * X j : MvPolynomial ι ℂ).IsHalfPlaneStable ↔
      (c₀ / c₁).im = 0 ∧ (c₀ / c₁).re < 0 := by
  set q : ℂ := c₀ / c₁
  have hq : q ≠ 0 := div_ne_zero hc₀ hc₁
  refine ⟨fun hst ↦ ?_, fun ⟨hq_im, hq_re⟩ ↦ ?_⟩
  · let p : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C q
    have hdeg : p.degree ≠ 0 := by
      have : p.degree = 2 := by
        dsimp [p]; rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · simp
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
      rw [this]; decide
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root p hdeg
    have hw_sq : w ^ 2 + q = 0 := by simpa [p, Polynomial.IsRoot.def] using hw
    have hw_ne : w ≠ 0 := fun h0 ↦ hq (by simpa [h0] using hw_sq)
    have hdiag : ∀ t : ℂ, 0 < t.im → t ^ 2 + q ≠ 0 := fun t ht h0 ↦ by
      have hev := hst.eval_ne_zero (z := fun _ ↦ t) (fun _ ↦ ht)
      simp only [map_add, map_mul, eval_C, eval_X] at hev
      exact hev (by
        have h1 : c₁ * (t ^ 2 + q) = 0 := by rw [h0, mul_zero]
        dsimp [q] at h1; field_simp [hc₁] at h1; linear_combination h1)
    have hw_im : w.im = 0 := by
      rcases lt_trichotomy w.im 0 with hlt | heq | hgt
      · exact absurd (by simpa [neg_sq] using hw_sq) (hdiag (-w) (by simp [hlt]))
      · exact heq
      · exact absurd hw_sq (hdiag w hgt)
    have hq_eq : q = ((-(w.re ^ 2) : ℝ) : ℂ) := by
      rw [eq_neg_of_add_eq_zero_right hw_sq, eq_ofReal_re hw_im]; push_cast; rfl
    rw [hq_eq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, neg_lt_zero.mpr (sq_pos_of_ne_zero fun h0 ↦ hw_ne (Complex.ext h0 hw_im))⟩
  · refine isHalfPlaneStable_iff_forall.mpr fun z hz h0 ↦ ?_
    simp only [map_add, map_mul, eval_C, eval_X] at h0
    have hzi_ne : z i ≠ 0 := fun heq ↦ by
      have := hz i; rw [heq, Complex.zero_im] at this; exact lt_irrefl 0 this
    have hc0 : c₀ = (-((-q.re : ℝ) : ℂ)) * c₁ := by
      rw [← Complex.ext (by simp) (by simp [hq_im] : q.im = (-((-q.re : ℝ) : ℂ)).im),
        div_mul_cancel₀ c₀ hc₁]
    have hprod : z i * z j = ((-q.re : ℝ) : ℂ) := by
      rw [hc0] at h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0 :
        c₁ * (z i * z j - ((-q.re : ℝ) : ℂ)) = 0)).resolve_left hc₁)
    have hzj : z j = ((-q.re : ℝ) : ℂ) * (z i)⁻¹ := by
      rw [← hprod, mul_comm (z i) (z j), mul_assoc, mul_inv_cancel₀ hzi_ne, mul_one]
    have him : (z j).im < 0 := by
      rw [hzj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im]
      exact mul_neg_of_pos_of_neg (neg_pos.mpr hq_re)
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr (hz i)) (Complex.normSq_pos.mpr hzi_ne))
    exact lt_irrefl 0 ((hz j).trans him)

private lemma div_im_eq_zero_and_re_lt_zero_symm {a b : ℂ} :
    (a / b).im = 0 ∧ (a / b).re < 0 ↔ (b / a).im = 0 ∧ (b / a).re < 0 := by
  have fwd : ∀ {x y : ℂ}, (x / y).im = 0 ∧ (x / y).re < 0 → (y / x).im = 0 ∧ (y / x).re < 0 := by
    intro x y ⟨him, hre⟩
    rw [show y / x = (x / y)⁻¹ from (inv_div x y).symm, eq_ofReal_re him, ← Complex.ofReal_inv]
    exact ⟨by simp, by simpa using inv_lt_zero.mpr hre⟩
  exact ⟨fwd, fwd⟩

private lemma coprime_binomial_degree_sum_le_two {α β : ι →₀ ℕ} {cα cβ : ℂ}
    (hdisj : Disjoint α.support β.support) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    (h : (monomial α cα + monomial β cβ).IsHalfPlaneStable) :
    α.degree + β.degree ≤ 2 := by
  classical
  let s : Finset ι := α.support ∪ β.support
  let α' : s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦ α k.val
  let β' : s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦ β k.val
  have hmap : ∀ (u : ι →₀ ℕ), u.support ⊆ s →
      (Finsupp.equivFunOnFinite.symm fun k : s ↦ u k.val).mapDomain Subtype.val = u :=
    fun u hu ↦ by
      ext k; by_cases hk : k ∈ s
      · rw [show k = (⟨k, hk⟩ : s).val from rfl,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective]; simp
      · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rwa [Subtype.range_coe])]
        exact (Finsupp.notMem_support_iff.mp fun h' ↦ hk (hu h')).symm
  have hα_map : α'.mapDomain Subtype.val = α := hmap α Finset.subset_union_left
  have hβ_map : β'.mapDomain Subtype.val = β := hmap β Finset.subset_union_right
  have hren : MvPolynomial.rename ((↑) : s → ι) (monomial α' cα + monomial β' cβ) =
      monomial α cα + monomial β cβ := by
    rw [map_add, rename_monomial, rename_monomial, hα_map, hβ_map]
  have hle := ((isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective _).mp
    (hren.symm ▸ h)).binomial_l1Dist_le_two hcα hcβ
  have hterm : ∀ k : s, ((α' k : ℤ) - (β' k : ℤ)).natAbs = α' k + β' k := fun k ↦ by
    have : α' k = 0 ∨ β' k = 0 := by
      by_contra hboth; push Not at hboth
      exact Finset.disjoint_left.mp hdisj
        (Finsupp.mem_support_iff.mpr (by simpa [α'] using hboth.1))
        (Finsupp.mem_support_iff.mpr (by simpa [β'] using hboth.2))
    rcases this with h0 | h0 <;> simp [h0]
  rw [PaperLib.Combinatorics.l1DistInt_def, PaperLib.Combinatorics.l1NormInt_def] at hle
  simp only [Pi.sub_apply, PaperLib.Combinatorics.finsuppToInt_apply, hterm,
    Finset.sum_add_distrib] at hle
  have hdeg : ∀ (u' : s →₀ ℕ) (u : ι →₀ ℕ), u'.mapDomain Subtype.val = u →
      ∑ k : s, u' k = u.degree := fun u' u hu ↦ by
    rw [← Finsupp.degree_eq_sum, ← hu, Finsupp.degree_mapDomain]
  rwa [hdeg α' α hα_map, hdeg β' β hβ_map] at hle

/-- **Complete classification of coprime half-plane stable binomials (`iff` form).**
For an arbitrary index type `ι` (without `[Fintype ι]`), distinct exponents `α ≠ β` with disjoint
supports, and nonzero coefficients `cα, cβ : ℂ`, the binomial `monomial α cα + monomial β cβ` is
half-plane stable if and only if it belongs to one of three explicit families:
1. affine degree-1 (`{0, e_i}`) with root in the closed lower half-plane;
2. homogeneous degree-1 (`{e_i, e_j}`, `i ≠ j`) with strictly positive real coefficient ratio;
3. quadratic constant-plus-monomial (`{0, e_i + e_j}`, including `i = j`) with strictly negative
   real coefficient ratio. -/
theorem isHalfPlaneStable_coprime_binomial_iff {α β : ι →₀ ℕ} {cα cβ : ℂ}
    (hdisj : Disjoint α.support β.support) (hαβ : α ≠ β) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0) :
    (monomial α cα + monomial β cβ).IsHalfPlaneStable ↔
      (∃ i, (α = 0 ∧ β = Finsupp.single i 1 ∧ (-cα / cβ).im ≤ 0) ∨
            (α = Finsupp.single i 1 ∧ β = 0 ∧ (-cβ / cα).im ≤ 0)) ∨
      (∃ i j, i ≠ j ∧ α = Finsupp.single i 1 ∧ β = Finsupp.single j 1 ∧
        (cα / cβ).im = 0 ∧ 0 < (cα / cβ).re) ∨
      (∃ i j, ((α = 0 ∧ β = Finsupp.single i 1 + Finsupp.single j 1) ∨
               (α = Finsupp.single i 1 + Finsupp.single j 1 ∧ β = 0)) ∧
        (cα / cβ).im = 0 ∧ (cα / cβ).re < 0) := by
  have hmon2 : ∀ (i j : ι) (c : ℂ),
      monomial (Finsupp.single i 1 + Finsupp.single j 1) c = C c * X i * X j := fun i j c ↦ by
    rw [show monomial (Finsupp.single i 1 + Finsupp.single j 1) c =
        monomial (Finsupp.single i 1) c * monomial (Finsupp.single j 1) 1 by
        rw [monomial_mul_monomial, mul_one],
      monomial_single_one i c, monomial_single_one j 1, map_one, one_mul]
  constructor
  · intro hst
    have hsum := coprime_binomial_degree_sum_le_two hdisj hcα hcβ hst
    rcases (by omega : α.degree = 0 ∨ α.degree = 1 ∨ α.degree = 2) with ha0 | ha1 | ha2 <;>
      rcases (by omega : β.degree = 0 ∨ β.degree = 1 ∨ β.degree = 2) with hb0 | hb1 | hb2
    · exact absurd (((Finsupp.degree_eq_zero_iff α).mp ha0).trans
        ((Finsupp.degree_eq_zero_iff β).mp hb0).symm) hαβ
    · have ha := (Finsupp.degree_eq_zero_iff α).mp ha0
      obtain ⟨i, hb⟩ := finsupp_degree_one_iff.mp hb1
      rw [ha, hb, monomial_zero', monomial_single_one] at hst
      exact Or.inl ⟨i, Or.inl ⟨ha, hb, (isHalfPlaneStable_C_add_C_mul_X_iff i hcβ).mp hst⟩⟩
    · have ha := (Finsupp.degree_eq_zero_iff α).mp ha0
      obtain ⟨i, j, hb⟩ := finsupp_degree_two_iff.mp hb2
      rw [ha, hb, monomial_zero', hmon2] at hst
      obtain ⟨him, hre⟩ := (isHalfPlaneStable_C_add_C_mul_X_mul_X_iff i j hcα hcβ).mp hst
      exact Or.inr (Or.inr ⟨i, j, Or.inl ⟨ha, hb⟩, him, hre⟩)
    · have hb := (Finsupp.degree_eq_zero_iff β).mp hb0
      obtain ⟨i, ha⟩ := finsupp_degree_one_iff.mp ha1
      rw [ha, hb, monomial_zero', monomial_single_one, add_comm] at hst
      exact Or.inl ⟨i, Or.inr ⟨ha, hb, (isHalfPlaneStable_C_add_C_mul_X_iff i hcα).mp hst⟩⟩
    · obtain ⟨i, ha⟩ := finsupp_degree_one_iff.mp ha1
      obtain ⟨j, hb⟩ := finsupp_degree_one_iff.mp hb1
      have hij : i ≠ j := fun h ↦ hαβ (by rw [ha, hb, h])
      rw [ha, hb, monomial_single_one, monomial_single_one] at hst
      obtain ⟨him, hre⟩ := (isHalfPlaneStable_linear_two_iff hij hcα hcβ).mp hst
      exact Or.inr (Or.inl ⟨i, j, hij, ha, hb, him, hre⟩)
    · omega
    · have hb := (Finsupp.degree_eq_zero_iff β).mp hb0
      obtain ⟨i, j, ha⟩ := finsupp_degree_two_iff.mp ha2
      rw [ha, hb, monomial_zero', hmon2, add_comm] at hst
      obtain ⟨him', hre'⟩ := div_im_eq_zero_and_re_lt_zero_symm.mpr
        ((isHalfPlaneStable_C_add_C_mul_X_mul_X_iff i j hcβ hcα).mp hst)
      exact Or.inr (Or.inr ⟨i, j, Or.inr ⟨ha, hb⟩, him', hre'⟩)
    · omega
    · omega
  · rintro (⟨i, ⟨rfl, rfl, him⟩ | ⟨rfl, rfl, him⟩⟩ |
        ⟨i, j, hij, rfl, rfl, him, hre⟩ |
        ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, him, hre⟩)
    · rw [monomial_zero', monomial_single_one]
      exact (isHalfPlaneStable_C_add_C_mul_X_iff i hcβ).mpr him
    · rw [monomial_zero', monomial_single_one, add_comm]
      exact (isHalfPlaneStable_C_add_C_mul_X_iff i hcα).mpr him
    · rw [monomial_single_one, monomial_single_one]
      exact (isHalfPlaneStable_linear_two_iff hij hcα hcβ).mpr ⟨him, hre⟩
    · rw [monomial_zero', hmon2]
      exact (isHalfPlaneStable_C_add_C_mul_X_mul_X_iff i j hcα hcβ).mpr ⟨him, hre⟩
    · rw [monomial_zero', hmon2, add_comm]
      exact (isHalfPlaneStable_C_add_C_mul_X_mul_X_iff i j hcβ hcα).mpr
        (div_im_eq_zero_and_re_lt_zero_symm.mp ⟨him, hre⟩)

/-- **Set-form classification of coprime half-plane stable binomials.**
Direct reformulation of `isHalfPlaneStable_coprime_binomial_iff` stating the unordered exponent
pair `{α, β}` together with the exact coefficient ratio constraints. -/
theorem IsHalfPlaneStable.coprime_binomial_classification {α β : ι →₀ ℕ} {cα cβ : ℂ}
    (hdisj : Disjoint α.support β.support) (hαβ : α ≠ β) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    (h : (monomial α cα + monomial β cβ).IsHalfPlaneStable) :
    (∃ i, ({α, β} : Set (ι →₀ ℕ)) = {0, Finsupp.single i 1} ∧
      (α = 0 → (-cα / cβ).im ≤ 0) ∧ (β = 0 → (-cβ / cα).im ≤ 0)) ∨
    (∃ i j, i ≠ j ∧ ({α, β} : Set (ι →₀ ℕ)) = {Finsupp.single i 1, Finsupp.single j 1} ∧
      (cα / cβ).im = 0 ∧ 0 < (cα / cβ).re) ∨
    (∃ i j, ({α, β} : Set (ι →₀ ℕ)) = {0, Finsupp.single i 1 + Finsupp.single j 1} ∧
      (cα / cβ).im = 0 ∧ (cα / cβ).re < 0) := by
  rcases (isHalfPlaneStable_coprime_binomial_iff hdisj hαβ hcα hcβ).mp h with
    ⟨i, ⟨rfl, rfl, him⟩ | ⟨rfl, rfl, him⟩⟩ |
    ⟨i, j, hij, rfl, rfl, him, hre⟩ |
    ⟨i, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, him, hre⟩
  · exact Or.inl ⟨i, rfl, fun _ ↦ him,
      fun h0 ↦ absurd h0 (Finsupp.single_ne_zero.mpr one_ne_zero)⟩
  · exact Or.inl ⟨i, Set.pair_comm _ _,
      fun h0 ↦ absurd h0 (Finsupp.single_ne_zero.mpr one_ne_zero), fun _ ↦ him⟩
  · exact Or.inr (Or.inl ⟨i, j, hij, rfl, him, hre⟩)
  · exact Or.inr (Or.inr ⟨i, j, rfl, him, hre⟩)
  · exact Or.inr (Or.inr ⟨i, j, Set.pair_comm _ _, him, hre⟩)

end BinomialClassification

/-! ### Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive witness for the diagonal `i = j` case of the binomial classification:
`X 0 ^ 2 - 1` is half-plane stable on `Fin 2`. -/
theorem isHalfPlaneStable_X_sq_sub_one_finTwo :
    (X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℂ).IsHalfPlaneStable := by
  have heq : (X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℂ) =
      C (-1 : ℂ) + C (1 : ℂ) * X 0 * X 0 := by simp [sq]; ring
  rw [heq, isHalfPlaneStable_C_add_C_mul_X_mul_X_iff 0 0 (by norm_num) one_ne_zero]; simp

/-- Sharp sign counterexample: `X 0 * X 1 + 1` has jump-system exponent support (`d₁ = 2`), yet
is NOT half-plane stable because `c₀ / c₁ = 1 > 0`. -/
theorem not_isHalfPlaneStable_X_mul_X_add_one_finTwo :
    ¬ (X (0 : Fin 2) * X 1 + 1 : MvPolynomial (Fin 2) ℂ).IsHalfPlaneStable := by
  have heq : (X (0 : Fin 2) * X 1 + 1 : MvPolynomial (Fin 2) ℂ) =
      C (1 : ℂ) + C (1 : ℂ) * X 0 * X 1 := by simp; ring
  rw [heq, isHalfPlaneStable_C_add_C_mul_X_mul_X_iff 0 1 one_ne_zero one_ne_zero]; simp

/-- Sharp degree counterexample via `binomial_l1Dist_le_two`: `X 0 ^ 3 + 1` is NOT half-plane
stable because `d₁(0, 3 e₀) = 3 > 2`. -/
theorem not_isHalfPlaneStable_X_cube_add_one_finTwo :
    ¬ (X (0 : Fin 2) ^ 3 + 1 : MvPolynomial (Fin 2) ℂ).IsHalfPlaneStable := by
  intro hst
  rw [show (X (0 : Fin 2) ^ 3 + 1 : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 3) 1 + monomial 0 1 by rw [X_pow_eq_monomial]; rfl] at hst
  have hle := hst.binomial_l1Dist_le_two one_ne_zero one_ne_zero
  rw [PaperLib.Combinatorics.finsuppToInt_zero, PaperLib.Combinatorics.finsuppToInt_single,
    PaperLib.Combinatorics.l1DistInt_comm, PaperLib.Combinatorics.l1DistInt_zero_left,
    PaperLib.Combinatorics.l1NormInt_single] at hle
  omega

/-- Positive witness of Brändén's jump-system theorem on `X 0 * X 1 - 1`. -/
theorem isJumpSystem_witness_finTwo :
    PaperLib.Combinatorics.IsJumpSystem
      (PaperLib.MvPolynomial.exponentSupportInt
        (X (0 : Fin 2) * X 1 - 1 : MvPolynomial (Fin 2) ℂ)) :=
  isHalfPlaneStable_X_mul_X_sub_one_finTwo.isJumpSystem_exponentSupportInt

/-- Positive witness of the same-phase theorem on `X 0 + X 1`. -/
theorem same_phase_witness_finTwo :
    let f : MvPolynomial (Fin 2) ℂ := X 0 + X 1
    f.IsHalfPlaneStable ∧ f.IsHomogeneous 1 ∧
      ∃ r : ℝ, 0 < r ∧ f.coeff (Finsupp.single 0 1) = (r : ℂ) * f.coeff (Finsupp.single 1 1) := by
  have hdeg : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ (0 : Fin 2)).add (isHomogeneous_X ℂ (1 : Fin 2))
  refine ⟨isHalfPlaneStable_X_add_X_finTwo, hdeg,
    isHalfPlaneStable_X_add_X_finTwo.exists_pos_real_coeff_eq_mul hdeg ?_ ?_⟩
  · rw [mem_support_iff]; simp [coeff_X, single_one_ne_single_one (by decide : (0 : Fin 2) ≠ 1)]
  · rw [mem_support_iff]; simp [coeff_X, single_one_ne_single_one (by decide : (1 : Fin 2) ≠ 0)]

end Witnesses

end MvPolynomial
