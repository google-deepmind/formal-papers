module

public import PaperLib.Analysis.Interlacing.Obreschkoff
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Wagner's Lemma, Brändén–Saud Interlacing, and Brändén's $2 \times 2$ Matrix Theorem

Complex upper-half-plane characterizations of Brändén interlacing, Wagner's lemma for positive
linear combinations and $X$-shifts of nonpositive real-rooted polynomials, the Brändén–Saud
minus-sign interlacing lemma, and Brändén's $2 \times 2$ polynomial-matrix interlacing
preservation theorem.

## Main declarations

- Nonpositive real-rooted & upper-half-plane characterizations (`IsNonposRealRooted.coeff_nonneg`,
  `IsNonposRealRooted.of_dvd`, `BrandenInterlaces.isNonposRealRooted_left`,
  `splits_of_aeval_complex_ne_zero`, `im_div_nonpos_of_brandenInterlaces`,
  `brandenInterlaces_of_im_div_nonpos`, `brandenInterlaces_iff_im_div_nonpos`)
- Wagner's lemma (`BrandenInterlaces.linearCombination_right`,
  `BrandenInterlaces.linearCombination_left`, `brandenInterlaces_X_mul_right_iff`,
  `BrandenInterlaces.X_mul_right`, `brandenInterlaces_of_brandenInterlaces_X_mul_right`,
  `BrandenInterlaces.linearCombination_between`,
  `BrandenInterlaces.linearCombination_between_left`,
  `BrandenInterlaces.linearCombination_between_right`,
  `isPosLeadRealRooted_linearCombination_of_brandenInterlaces_left`,
  `isNonposRealRooted_linearCombination_of_brandenInterlaces_left`,
  `isPosLeadRealRooted_linearCombination_of_brandenInterlaces_right`,
  `isNonposRealRooted_linearCombination_of_brandenInterlaces_right`,
  `isNonposRealRooted_linearCombination_of_brandenInterlaces`,
  `isNonposRealRooted_add_linear_mul_of_brandenInterlaces`)
- Brändén–Saud minus-sign interlacing lemma and add-right companion
  (`BrandenInterlaces.sub_X_mul`, `BrandenInterlaces.sub_X_mul_of_monic`,
  `BrandenInterlaces.sub_X_mul_isPosLeadRealRooted`,
  `BrandenInterlaces.sub_X_mul_isNonposRealRooted`, `BrandenInterlaces.sub_X_mul_left`,
  `BrandenInterlaces.sub_X_mul_right`, `brandenInterlaces_of_add_right`,
  `isPosLeadRealRooted_of_brandenInterlaces_add_right`,
  `brandenInterlaces_right_of_add_right`, `brandenInterlaces_of_brandenInterlaces_add_X_mul`,
  `isNonposRealRooted_of_brandenInterlaces_add_X_mul`,
  `brandenInterlaces_X_mul_of_brandenInterlaces_add_X_mul`,
  `brandenInterlaces_left_of_brandenInterlaces_add_X_mul`,
  `brandenInterlaces_of_brandenInterlaces_add_X_mul_of_isNonposRealRooted`)
- Brändén's $2 \times 2$ matrix interlacing preservation theorem
  (`brandenInterlaces_of_splits_linear_mul_add`, `brandenInterlaces_row_of_col`,
  `brandenInterlaces_matrix_mul_of_row`, `brandenInterlaces_matrix_mul`,
  `brandenInterlaces_matrix_mul_fst`, `brandenInterlaces_matrix_mul_snd`,
  `brandenInterlaces_matrix_mul_interlaces`)
-/

@[expose] public section

namespace Polynomial

/-! ### Nonpositive real-rooted and complex upper-half-plane helpers -/

section UpperHalfPlane

/-- Every nonpositive real-rooted polynomial has nonnegative coefficients. -/
lemma IsNonposRealRooted.coeff_nonneg {f : ℝ[X]} (hf : f.IsNonposRealRooted) (k : ℕ) :
    0 ≤ f.coeff k := by
  have hprod : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) →
      ∀ n, 0 ≤ (s.map fun r ↦ X - C r).prod.coeff n := by
    intro s hs; induction s using Multiset.induction_on with
    | empty =>
      intro n; rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> norm_num
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine coeff_mul_nonneg (fun n ↦ ?_) (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
      have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a t)
      rw [coeff_sub, coeff_X, coeff_C]; split_ifs <;> linarith
  rw [hf.splits.eq_prod_roots]
  refine coeff_mul_nonneg (fun n ↦ ?_) (hprod f.roots fun r hr ↦ hf.root_le_zero hr) k
  rw [coeff_C]; split_ifs <;> [exact hf.leadingCoeff_pos.le; exact le_rfl]

/-- A divisor with positive leading coefficient of a nonpositive real-rooted polynomial is
nonpositive real-rooted. -/
lemma IsNonposRealRooted.of_dvd {f g : ℝ[X]} (hg : g.IsNonposRealRooted) (hfg : f ∣ g)
    (hf : 0 < f.leadingCoeff) : f.IsNonposRealRooted := by
  have hfpos := isPosLeadRealRooted_of_dvd hg.1 hfg hf
  refine ⟨hfpos, fun r hr ↦ hg.root_le_zero ((mem_roots hg.ne_zero).mpr ?_)⟩
  rcases hfg with ⟨q, rfl⟩
  rw [IsRoot.def, eval_mul, (mem_roots hfpos.ne_zero).mp hr, zero_mul]

/-- Any nonzero polynomial interlacing a nonpositive real-rooted polynomial on the left is itself
nonpositive real-rooted. -/
lemma BrandenInterlaces.isNonposRealRooted_left {f g : ℝ[X]} (hf : f.IsNonposRealRooted)
    (h : g.BrandenInterlaces f) (hg0 : g ≠ 0) : g.IsNonposRealRooted := by
  rcases h with ⟨rfl, _⟩ | ⟨hf0, _⟩ | ⟨hg, _, hint⟩
  · exact (hg0 rfl).elim
  · exact (hf.ne_zero hf0).elim
  · refine ⟨hg, fun r hr ↦ ?_⟩
    rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr hr) with ⟨i, hi, rfl⟩
    have hi' : i < f.sortedRootsDesc.length := by have := hint.1; omega
    exact (hint.2.1 i hi hi').trans
      (hf.root_le_zero (mem_sortedRootsDesc.mp (List.getElem_mem hi')))

private lemma aeval_complex_ne_zero_of_splits_of_im_pos {p : ℝ[X]} (hp0 : p ≠ 0)
    (hp : p.Splits) {z : ℂ} (hz : 0 < z.im) : aeval z p ≠ 0 := by
  rw [hp.eq_prod_roots, map_mul, map_multiset_prod, aeval_C]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0))
    (Multiset.prod_ne_zero fun h0 ↦ ?_)
  rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩
  rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
  simp only [map_sub, aeval_X, aeval_C] at hq0
  have := congrArg Complex.im hq0; simp at this; linarith

private lemma aeval_complex_ofReal (p : ℝ[X]) (r : ℝ) :
    aeval (r : ℂ) p = ((Polynomial.eval r p : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ => simp

private lemma aeval_complex_conj (p : ℝ[X]) (z : ℂ) :
    aeval (starRingEnd ℂ z) p = starRingEnd ℂ (aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | monomial _ _ => simp

private lemma ofReal_mul_im (c : ℝ) (z : ℂ) : ((c : ℂ) * z).im = c * z.im := by simp

private lemma ofReal_mul_re (c : ℝ) (z : ℂ) : ((c : ℂ) * z).re = c * z.re := by simp

private lemma algebraMap_real_complex (r : ℝ) : (algebraMap ℝ ℂ) r = (r : ℂ) := rfl

private lemma analyticOnNhd_aeval_complex (p : ℝ[X]) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ aeval z p) Set.univ := by
  have heq : (fun z : ℂ ↦ aeval z p) = fun z ↦ eval z (p.map (algebraMap ℝ ℂ)) := by
    funext z; rw [aeval_def, eval₂_eq_eval_map]
  rw [heq]; exact AnalyticOnNhd.eval_polynomial _

private lemma eq_zero_of_eventually_aeval_eq_zero {p : ℝ[X]} {z₀ : ℂ}
    (hev : (fun z ↦ aeval z p) =ᶠ[nhds z₀] fun _ ↦ 0) : p = 0 := by
  have hall := (analyticOnNhd_aeval_complex p).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ z₀) hev
  exact Polynomial.funext fun x ↦ by
    rw [eval_zero]
    exact Complex.ofReal_eq_zero.mp
      (by rw [← aeval_complex_ofReal p x]; exact hall (Set.mem_univ _))

private lemma im_inv_nonneg_of_im_nonpos {w : ℂ} (hw : w.im ≤ 0) : 0 ≤ w⁻¹.im := by
  rw [Complex.inv_im]; exact div_nonneg (neg_nonneg.mpr hw) (Complex.normSq_nonneg _)

private lemma im_inv_nonpos_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) : w⁻¹.im ≤ 0 := by
  rw [Complex.inv_im]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (Complex.normSq_nonneg _)

private lemma coeff_linear_nonneg {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (k : ℕ) :
    0 ≤ (C lam * X + C mu).coeff k := by
  cases k with | zero => simp [hmu] | succ m => cases m <;> simp [hlam]

private lemma coeff_linearCombination_nonneg {f g : ℝ[X]} (hf : f.IsNonposRealRooted)
    (hg : g.IsNonposRealRooted) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ k, 0 ≤ (C α * f + C β * g).coeff k :=
  coeff_add_nonneg (fun k ↦ by rw [coeff_C_mul]; exact mul_nonneg hα (hf.coeff_nonneg k))
    (fun k ↦ by rw [coeff_C_mul]; exact mul_nonneg hβ (hg.coeff_nonneg k))

/-- A nonzero real polynomial with no roots in the open upper half-plane splits over `ℝ`. -/
theorem splits_of_aeval_complex_ne_zero {f : ℝ[X]} (hf0 : f ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → aeval z f ≠ 0) : f.Splits := by
  suffices ∀ n (p : ℝ[X]), p.natDegree = n → p ≠ 0 →
      (∀ z : ℂ, 0 < z.im → aeval z p ≠ 0) → p.Splits from this f.natDegree f rfl hf0 h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hn hp0 hp
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Splits.of_natDegree_eq_zero hn
    · have hdeg : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [degree_map_eq_of_injective Complex.ofReal_injective, degree_eq_natDegree hp0, hn]
        exact_mod_cast hpos.ne'
      rcases IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) hdeg with ⟨z, hz⟩
      have hzp : aeval z p = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
      have hzim : z.im = 0 := by
        rcases lt_trichotomy z.im 0 with hlt | heq | hgt
        · exact (hp (starRingEnd ℂ z) (by simp [hlt])
            (by rw [aeval_complex_conj, hzp, map_zero])).elim
        · exact heq
        · exact (hp z hgt hzp).elim
      have hroot : p.eval z.re = 0 := Complex.ofReal_eq_zero.mp <| by
        rw [← aeval_complex_ofReal, show (z.re : ℂ) = z from Complex.ext rfl (by simp [hzim]), hzp]
      rcases dvd_iff_isRoot.mpr hroot with ⟨q, hpq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [hpq, h0, mul_zero])
      have hqdeg : q.natDegree < n := by
        have := congrArg natDegree hpq
        rw [natDegree_mul (X_sub_C_ne_zero z.re) hq0, natDegree_X_sub_C, hn] at this; omega
      rw [hpq]
      exact (Splits.X_sub_C z.re).mul (ih q.natDegree hqdeg q rfl hq0
        fun w hw hqw ↦ hp w hw (by rw [hpq, map_mul, hqw, mul_zero]))

private lemma eq_X_sub_C_mul_prod_erase {g : ℝ[X]} (hg : g.Splits)
    (i : Fin g.sortedRootsDesc.length) :
    g = (X - C g.sortedRootsDesc[i.val]) *
      (C g.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X - C g.sortedRootsDesc[j.val])) := by
  have hprod : g = C g.leadingCoeff *
      ∏ j : Fin g.sortedRootsDesc.length, (X - C g.sortedRootsDesc[j.val]) := by
    conv_lhs => rw [hg.eq_prod_roots, ← coe_sortedRootsDesc g]
    simp only [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 2; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  conv_lhs => rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

private lemma eval_derivative_sortedRootsDesc {g : ℝ[X]} (hg : g.Splits)
    (i : Fin g.sortedRootsDesc.length) :
    g.derivative.eval g.sortedRootsDesc[i.val] = g.leadingCoeff *
      ∏ j ∈ Finset.univ.erase i, (g.sortedRootsDesc[i.val] - g.sortedRootsDesc[j.val]) := by
  have hd := congrArg derivative (eq_X_sub_C_mul_prod_erase hg i)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
  simp [hd, eval_prod]

private lemma not_common_root_of_isCoprime {f g : ℝ[X]} (hcop : IsCoprime f g) (r : ℝ)
    (hf : f.eval r = 0) (hg : g.eval r = 0) : False := by
  rcases hcop with ⟨u, v, huv⟩
  have h1 := congrArg (fun p : ℝ[X] ↦ p.eval r) huv; simp [hf, hg] at h1

private lemma natDegree_eq_zero_of_isCoprime_of_eq_C_mul {f g : ℝ[X]} (hcop : IsCoprime f g)
    {t : ℝ} (hfeq : f = C t * g) : g.natDegree = 0 :=
  natDegree_eq_zero_of_isUnit <| by
    rcases hcop with ⟨u, v, huv⟩
    exact isUnit_iff_exists_inv.mpr ⟨u * C t + v, by rw [← huv, hfeq]; ring⟩

private lemma im_div_neg_or_pos_real_of_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    {z : ℂ} (hz : 0 < z.im) :
    (aeval z f / aeval z g).im < 0 ∨
      ((aeval z f / aeval z g).im = 0 ∧ 0 < (aeval z f / aeval z g).re) := by
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hf hg with
    ⟨d, f₀, g₀, hd, hf₀, hg₀, hcop, rfl, rfl⟩
  have h₀ := (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp h
  rw [map_mul, map_mul, mul_div_mul_left _ _
    (aeval_complex_ne_zero_of_splits_of_im_pos hd.ne_zero hd.splits hz)]
  have hint := h₀.hasInterlacingRoots hf₀.ne_zero hg₀.ne_zero
  rcases Nat.eq_zero_or_pos g₀.natDegree with hdeg0 | hdeg_pos
  · have hfd0 : f₀.natDegree = 0 := by
      rcases hint.natDegree_eq_or_succ hf₀.splits hg₀.splits with h1 | h1 <;> omega
    rw [eq_C_of_natDegree_eq_zero hfd0, eq_C_of_natDegree_eq_zero hdeg0]
    simp only [aeval_C, algebraMap_real_complex, ← Complex.ofReal_div]
    exact Or.inr ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]
      exact div_pos (by simpa [leadingCoeff, hfd0] using hf₀.leadingCoeff_pos)
        (by simpa [leadingCoeff, hdeg0] using hg₀.leadingCoeff_pos)⟩
  · left
    have him_ne : ∀ w : ℂ, 0 < w.im → (aeval w f₀ / aeval w g₀).im ≠ 0 := fun w hw him0 ↦ by
      set q := aeval w f₀ / aeval w g₀
      have hg_ne := aeval_complex_ne_zero_of_splits_of_im_pos hg₀.ne_zero hg₀.splits hw
      have hlin_ne : f₀ - C q.re * g₀ ≠ 0 := fun h0 ↦
        by have := natDegree_eq_zero_of_isCoprime_of_eq_C_mul hcop (sub_eq_zero.mp h0); omega
      have hsp := splits_linearCombination_of_brandenInterlaces hf₀ hg₀ h₀ 1 (-q.re)
      exact aeval_complex_ne_zero_of_splits_of_im_pos hlin_ne
        (by simpa [sub_eq_add_neg, map_neg] using hsp) hw (by
          rw [map_sub, map_mul, aeval_C, algebraMap_real_complex,
            show (q.re : ℂ) = q from Complex.ext rfl (by simp [him0]), div_mul_cancel₀ _ hg_ne,
            sub_self])
    have hnd := hint.nodup_right_of_isCoprime hf₀.ne_zero hg₀.ne_zero hcop
    have h0lt : 0 < g₀.sortedRootsDesc.length :=
      (length_sortedRootsDesc_of_splits hg₀.splits).symm ▸ hdeg_pos
    set r := g₀.sortedRootsDesc[0]
    set q := C g₀.leadingCoeff *
      ∏ j ∈ Finset.univ.erase (⟨0, h0lt⟩ : Fin g₀.sortedRootsDesc.length),
        (X - C g₀.sortedRootsDesc[j.val])
    have hfr_pos : 0 < f₀.eval r := by
      simpa using eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime
        hf₀ hg₀ hcop h₀ h0lt
    have hqr_pos : 0 < q.eval r := by
      rw [show q.eval r = g₀.derivative.eval r by
        rw [eval_derivative_sortedRootsDesc hg₀.splits ⟨0, h0lt⟩]; simp [q, r, eval_prod]]
      simpa using eval_derivative_sortedRootsDesc_sign_pos hg₀ hnd h0lt
    let φ : ℝ → ℂ := fun ε ↦ aeval ((r : ℂ) + (ε : ℂ) * Complex.I) f₀ /
      (Complex.I * aeval ((r : ℂ) + (ε : ℂ) * Complex.I) q)
    have hcont : ContinuousAt φ 0 := by
      have hm : ContinuousAt (fun ε : ℝ ↦ (r : ℂ) + (ε : ℂ) * Complex.I) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact (f₀.continuous_aeval.continuousAt.comp hm).div
        (continuousAt_const.mul (q.continuous_aeval.continuousAt.comp hm))
        (by simp [aeval_complex_ofReal, Complex.I_ne_zero, hqr_pos.ne'])
    have hφ0_im : (φ 0).im < 0 := by
      rw [show φ 0 = ((f₀.eval r / q.eval r : ℝ) : ℂ) * Complex.I⁻¹ by
        simp only [φ, Complex.ofReal_zero, zero_mul, add_zero, aeval_complex_ofReal]
        push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hqr_pos.ne'],
        ofReal_mul_im, Complex.inv_I, Complex.neg_im, Complex.I_im]
      linarith [div_pos hfr_pos hqr_pos]
    rcases (((Complex.continuous_im.continuousAt.comp hcont).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually
        (Iio_mem_nhds hφ0_im) |>.and self_mem_nhdsWithin).exists with ⟨ε, hφε, hε⟩
    have hε_pos : (0 : ℝ) < ε := hε
    set z₀ : ℂ := (r : ℂ) + (ε : ℂ) * Complex.I
    have hz₀_neg : (aeval z₀ f₀ / aeval z₀ g₀).im < 0 := by
      have hge : aeval z₀ g₀ = (ε : ℂ) * (Complex.I * aeval z₀ q) := by
        rw [eq_X_sub_C_mul_prod_erase hg₀.splits ⟨0, h0lt⟩, map_mul, map_sub, aeval_X, aeval_C,
          algebraMap_real_complex]; simp only [z₀, r, q, add_sub_cancel_left]; ring
      rw [show aeval z₀ f₀ / aeval z₀ g₀ = ((ε⁻¹ : ℝ) : ℂ) * φ ε by
        rw [hge]; dsimp only [φ, z₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hε_pos.ne'],
        ofReal_mul_im]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hε_pos) hφε
    by_contra hnot; push Not at hnot
    have hz_pos : 0 < (aeval z f₀ / aeval z g₀).im := lt_of_le_of_ne hnot (him_ne z hz).symm
    let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * z₀ + (t : ℂ) * z
    have hγ_im : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).im := fun t ⟨ht0, ht1⟩ ↦ by
      simp only [γ, Complex.add_im, ofReal_mul_im, z₀, Complex.ofReal_im, zero_add,
        Complex.I_im, mul_one]
      rcases eq_or_lt_of_le ht0 with rfl | _ <;> nlinarith
    have hγc : Continuous γ :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add (Complex.continuous_ofReal.mul continuous_const)
    have hcont_ψ : ContinuousOn (fun t ↦ (aeval (γ t) f₀ / aeval (γ t) g₀).im) (Set.Icc 0 1) :=
      Complex.continuous_im.comp_continuousOn ((f₀.continuous_aeval.comp hγc).continuousOn.div
        (g₀.continuous_aeval.comp hγc).continuousOn fun t ht ↦
          aeval_complex_ne_zero_of_splits_of_im_pos hg₀.ne_zero hg₀.splits (hγ_im t ht))
    rcases intermediate_value_Icc zero_le_one hcont_ψ (show (0 : ℝ) ∈ Set.Icc
        ((aeval (γ 0) f₀ / aeval (γ 0) g₀).im) ((aeval (γ 1) f₀ / aeval (γ 1) g₀).im) by
      simp only [γ, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        add_zero, sub_self, zero_add]; exact ⟨hz₀_neg.le, hz_pos.le⟩) with ⟨t, ht, hzero⟩
    exact him_ne (γ t) (hγ_im t ht) hzero

/-- If `f ≪ g` for positive-leading real-rooted polynomials `f, g`, then `Im(f(z) / g(z)) ≤ 0`
throughout the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem im_div_nonpos_of_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    {z : ℂ} (hz : 0 < z.im) : (aeval z f / aeval z g).im ≤ 0 :=
  (im_div_neg_or_pos_real_of_brandenInterlaces hf hg h hz).elim le_of_lt fun h0 ↦ h0.1.le

/-- Converse upper-half-plane criterion for `BrandenInterlaces`: if `f, g` are positive-leading
real-rooted and `Im(f(z) / g(z)) ≤ 0` for all `z : ℂ` with `0 < z.im`, then `f ≪ g`. -/
theorem brandenInterlaces_of_im_div_nonpos {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (him : ∀ z : ℂ, 0 < z.im → (aeval z f / aeval z g).im ≤ 0) : f.BrandenInterlaces g := by
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hf hg with
    ⟨d, f₀, g₀, hd, hf₀, hg₀, hcop, rfl, rfl⟩
  rw [brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd]
  have him₀ : ∀ z : ℂ, 0 < z.im → (aeval z f₀ / aeval z g₀).im ≤ 0 := fun z hz ↦ by
    have h1 := him z hz
    rwa [map_mul, map_mul, mul_div_mul_left _ _
      (aeval_complex_ne_zero_of_splits_of_im_pos hd.ne_zero hd.splits hz)] at h1
  by_cases hdeg0 : f₀.natDegree = 0 ∧ g₀.natDegree = 0
  · have := length_sortedRootsDesc_of_splits hf₀.splits
    have := length_sortedRootsDesc_of_splits hg₀.splits
    exact Or.inr (Or.inr ⟨hf₀, hg₀, Or.inl (by omega), fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩)
  have him_lt : ∀ z : ℂ, 0 < z.im → (aeval z f₀ / aeval z g₀).im < 0 := fun z₀ hz₀ ↦ by
    refine lt_of_le_of_ne (him₀ z₀ hz₀) fun him_eq ↦ ?_
    let q : ℂ → ℂ := fun z ↦ aeval z f₀ / aeval z g₀
    have hg₀_ne := aeval_complex_ne_zero_of_splits_of_im_pos hg₀.ne_zero hg₀.splits hz₀
    have hq_an : AnalyticAt ℂ q z₀ :=
      (analyticOnNhd_aeval_complex f₀ z₀ (Set.mem_univ _)).div
        (analyticOnNhd_aeval_complex g₀ z₀ (Set.mem_univ _)) hg₀_ne
    have hnot_const : ¬ (∀ᶠ z in nhds z₀, q z = q z₀) := fun hconst ↦ hdeg0 <| by
      have hqre : ((q z₀).re : ℂ) = q z₀ := Complex.ext rfl (by simp [q, him_eq])
      have hfeq : f₀ = C (q z₀).re * g₀ := sub_eq_zero.mp <|
        eq_zero_of_eventually_aeval_eq_zero (z₀ := z₀) <|
          (hconst.and (g₀.continuous_aeval.continuousAt.eventually_ne hg₀_ne)).mono
            fun z ⟨hqz, hgz⟩ ↦ by
              simp only [map_sub, map_mul, aeval_C, algebraMap_real_complex, hqre]
              have := congrArg (· * aeval z g₀) hqz
              simp only [q, div_mul_cancel₀ _ hgz] at this; rw [this, sub_self]
      have hgt0 := natDegree_eq_zero_of_isCoprime_of_eq_C_mul hcop hfeq
      exact ⟨by have := hfeq ▸ natDegree_C_mul_le (q z₀).re g₀; omega, hgt0⟩
    have hopen := hq_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hnot_const
    have hU : {z : ℂ | 0 < z.im} ∈ nhds z₀ :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀
    rcases Metric.mem_nhds_iff.mp (hopen (Filter.image_mem_map hU)) with ⟨δ, hδ, hsub⟩
    have hmem : q z₀ + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (q z₀) δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
    rcases hsub hmem with ⟨z, hz_im, hqz⟩
    have := him₀ z hz_im; rw [show aeval z f₀ / aeval z g₀ = q z from rfl, hqz] at this
    simp [q, him_eq] at this; linarith
  have hsplits : ∀ α β : ℝ, (C α * f₀ + C β * g₀).Splits := fun α β ↦ by
    by_cases h0 : C α * f₀ + C β * g₀ = 0
    · rw [h0]; exact Splits.zero
    · refine splits_of_aeval_complex_ne_zero h0 fun z hz hzero ↦ ?_
      have hg₀_ne := aeval_complex_ne_zero_of_splits_of_im_pos hg₀.ne_zero hg₀.splits hz
      rcases eq_or_ne α 0 with rfl | hα
      · simp only [C_0, zero_mul, zero_add] at h0 hzero
        simp only [map_mul, aeval_C, algebraMap_real_complex] at hzero
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr fun hb ↦ h0 (by simp [hb])) hg₀_ne hzero
      · have hdiv : aeval z f₀ / aeval z g₀ = ((-β / α : ℝ) : ℂ) := by
          simp only [map_add, map_mul, aeval_C, algebraMap_real_complex] at hzero
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα, hg₀_ne]; linear_combination hzero
        have := him_lt z hz; rw [hdiv, Complex.ofReal_im] at this; exact lt_irrefl 0 this
  rcases brandenInterlaces_or_of_splits_linearCombination hf₀ hg₀ hsplits with hfg | hgf
  · exact hfg
  · exfalso
    have h1 := im_div_nonpos_of_brandenInterlaces hg₀ hf₀ hgf (z := Complex.I) (by simp)
    have h2 := him_lt Complex.I (by simp)
    have h3 : 0 ≤ (aeval Complex.I f₀ / aeval Complex.I g₀).im := by
      rw [← inv_div]; exact im_inv_nonneg_of_im_nonpos h1
    linarith

/-- Upper-half-plane equivalence for Brändén interlacing: positive-leading real-rooted polynomials
`f, g` satisfy `f ≪ g` iff `Im(f(z) / g(z)) ≤ 0` for all `z : ℂ` with `0 < z.im`. -/
theorem brandenInterlaces_iff_im_div_nonpos {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) :
    f.BrandenInterlaces g ↔ ∀ z : ℂ, 0 < z.im → (aeval z f / aeval z g).im ≤ 0 :=
  ⟨fun h _ hz ↦ im_div_nonpos_of_brandenInterlaces hf hg h hz,
   brandenInterlaces_of_im_div_nonpos hf hg⟩

private lemma im_inv_pos_or_pos_real {w : ℂ} (hw : w.im < 0 ∨ (w.im = 0 ∧ 0 < w.re)) :
    0 < w⁻¹.im ∨ (w⁻¹.im = 0 ∧ 0 < w⁻¹.re) := by
  have hw0 : w ≠ 0 := by rcases hw with h | ⟨_, h⟩ <;> intro h0 <;> simp [h0] at h
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  rcases hw with him | ⟨him, hre⟩
  · exact Or.inl (by rw [Complex.inv_im]; exact div_pos (neg_pos.mpr him) hns)
  · exact Or.inr ⟨by rw [Complex.inv_im, him, neg_zero, zero_div],
      by rw [Complex.inv_re]; exact div_pos hre hns⟩

private lemma leadingCoeff_linearCombination_pos {f g : ℝ[X]}
    (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    0 < (C α * f + C β * g).leadingCoeff := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simpa [leadingCoeff_mul, leadingCoeff_C] using mul_pos (show 0 < β by linarith) hg
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simpa [leadingCoeff_mul, leadingCoeff_C] using mul_pos hα_pos hf
  have hda := natDegree_C_mul (p := f) hα_pos.ne'
  have hdb := natDegree_C_mul (p := g) hβ_pos.ne'
  rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
  · rw [leadingCoeff_add_of_degree_lt (degree_lt_degree (by omega)), leadingCoeff_mul,
      leadingCoeff_C]; exact mul_pos hβ_pos hg
  · have hle : (C α * f + C β * g).natDegree ≤ g.natDegree :=
      (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    have hcp : 0 < (C α * f + C β * g).coeff g.natDegree := by
      rw [coeff_add, coeff_C_mul, coeff_C_mul,
        show f.coeff g.natDegree = f.leadingCoeff by rw [leadingCoeff, heq],
        show g.coeff g.natDegree = g.leadingCoeff from rfl]
      exact add_pos (mul_pos hα_pos hf) (mul_pos hβ_pos hg)
    rwa [leadingCoeff, le_antisymm hle (le_natDegree_of_ne_zero hcp.ne')]
  · rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree (by omega)), leadingCoeff_mul,
      leadingCoeff_C]; exact mul_pos hα_pos hf

end UpperHalfPlane

/-! ### Wagner's lemma -/

section Wagner

private lemma pos_cone_add_ne_zero {w₁ w₂ : ℂ} {α β : ℝ}
    (h1 : 0 < w₁.im ∨ (w₁.im = 0 ∧ 0 < w₁.re)) (h2 : 0 < w₂.im ∨ (w₂.im = 0 ∧ 0 < w₂.re))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    (α : ℂ) * w₁ + (β : ℂ) * w₂ ≠ 0 := fun h0 ↦ by
  have him := congrArg Complex.im h0; have hre := congrArg Complex.re h0
  simp only [Complex.add_im, ofReal_mul_im, Complex.zero_im, Complex.add_re, ofReal_mul_re,
    Complex.zero_re] at him hre
  rcases h1 with _ | ⟨_, _⟩ <;> rcases h2 with _ | ⟨_, _⟩ <;>
    rcases eq_or_lt_of_le hα with rfl | _ <;> rcases eq_or_lt_of_le hβ with rfl | _ <;> nlinarith

private lemma aeval_linearCombination_eq_mul {f g h : ℝ[X]} (α β : ℝ) {z : ℂ}
    (hh : aeval z h ≠ 0) :
    aeval z (C α * f + C β * g) =
      aeval z h * ((α : ℂ) * (aeval z f / aeval z h) + (β : ℂ) * (aeval z g / aeval z h)) := by
  simp only [map_add, map_mul, aeval_C, algebraMap_real_complex]; field_simp [hh]

/-- If `h ≪ f` and `h ≪ g` for positive-leading real-rooted `f, g, h` and `α, β ≥ 0` with
`α + β > 0`, then `α f + β g` is positive-leading real-rooted. -/
theorem isPosLeadRealRooted_linearCombination_of_brandenInterlaces_left {f g h : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hh : h.IsPosLeadRealRooted)
    (h1 : h.BrandenInterlaces f) (h2 : h.BrandenInterlaces g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    (C α * f + C β * g).IsPosLeadRealRooted := by
  have hlead := leadingCoeff_linearCombination_pos hf.leadingCoeff_pos hg.leadingCoeff_pos
    hα hβ hpos
  refine ⟨splits_of_aeval_complex_ne_zero (leadingCoeff_ne_zero.mp hlead.ne') fun z hz ↦ ?_, hlead⟩
  have hh_ne := aeval_complex_ne_zero_of_splits_of_im_pos hh.ne_zero hh.splits hz
  have hw1 := im_inv_pos_or_pos_real (im_div_neg_or_pos_real_of_brandenInterlaces hh hf h1 hz)
  have hw2 := im_inv_pos_or_pos_real (im_div_neg_or_pos_real_of_brandenInterlaces hh hg h2 hz)
  rw [inv_div] at hw1 hw2
  rw [aeval_linearCombination_eq_mul α β hh_ne]
  exact mul_ne_zero hh_ne (pos_cone_add_ne_zero hw1 hw2 hα hβ hpos)

/-- If `h ≪ f` and `h ≪ g` for nonpositive real-rooted `f, g, h` and `α, β ≥ 0` with
`α + β > 0`, then `α f + β g` is nonpositive real-rooted. -/
theorem isNonposRealRooted_linearCombination_of_brandenInterlaces_left {f g h : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hh : h.IsNonposRealRooted)
    (h1 : h.BrandenInterlaces f) (h2 : h.BrandenInterlaces g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    (C α * f + C β * g).IsNonposRealRooted :=
  (isPosLeadRealRooted_linearCombination_of_brandenInterlaces_left hf.1 hg.1 hh.1 h1 h2
    hα hβ hpos).isNonposRealRooted_of_coeff_nonneg (coeff_linearCombination_nonneg hf hg hα hβ)

/-- Wagner's lemma (i): if `h ≪ f` and `h ≪ g` for positive-leading real-rooted `f, g, h`,
then `h ≪ α f + β g` for all `α, β ≥ 0`. -/
theorem BrandenInterlaces.linearCombination_right {f g h : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hh : h.IsPosLeadRealRooted)
    (h1 : h.BrandenInterlaces f) (h2 : h.BrandenInterlaces g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : h.BrandenInterlaces (C α * f + C β * g) := by
  by_cases hpos : 0 < α + β
  · have hcomb := isPosLeadRealRooted_linearCombination_of_brandenInterlaces_left
      hf hg hh h1 h2 hα hβ hpos
    refine brandenInterlaces_of_im_div_nonpos hh hcomb fun z hz ↦ ?_
    have hh_ne := aeval_complex_ne_zero_of_splits_of_im_pos hh.ne_zero hh.splits hz
    have hsum_im : 0 ≤ ((α : ℂ) * (aeval z f / aeval z h) +
        (β : ℂ) * (aeval z g / aeval z h)).im := by
      simp only [Complex.add_im, ofReal_mul_im]
      refine add_nonneg (mul_nonneg hα ?_) (mul_nonneg hβ ?_)
      · rw [← inv_div]
        exact im_inv_nonneg_of_im_nonpos (im_div_nonpos_of_brandenInterlaces hh hf h1 hz)
      · rw [← inv_div]
        exact im_inv_nonneg_of_im_nonpos (im_div_nonpos_of_brandenInterlaces hh hg h2 hz)
    rw [aeval_linearCombination_eq_mul α β hh_ne, div_mul_eq_div_div, div_self hh_ne, one_div]
    exact im_inv_nonpos_of_im_nonneg hsum_im
  · rw [show α = 0 by linarith, show β = 0 by linarith, C_0, zero_mul, zero_mul, add_zero]
    exact brandenInterlaces_zero_right hh

/-- If `f ≪ h` and `g ≪ h` for positive-leading real-rooted `f, g, h` and `α, β ≥ 0` with
`α + β > 0`, then `α f + β g` is positive-leading real-rooted. -/
theorem isPosLeadRealRooted_linearCombination_of_brandenInterlaces_right {f g h : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hh : h.IsPosLeadRealRooted)
    (h1 : f.BrandenInterlaces h) (h2 : g.BrandenInterlaces h)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    (C α * f + C β * g).IsPosLeadRealRooted := by
  have hlead := leadingCoeff_linearCombination_pos hf.leadingCoeff_pos hg.leadingCoeff_pos
    hα hβ hpos
  refine ⟨splits_of_aeval_complex_ne_zero (leadingCoeff_ne_zero.mp hlead.ne') fun z hz ↦ ?_, hlead⟩
  have hh_ne := aeval_complex_ne_zero_of_splits_of_im_pos hh.ne_zero hh.splits hz
  rw [aeval_linearCombination_eq_mul α β hh_ne]
  refine mul_ne_zero hh_ne fun h0 ↦ pos_cone_add_ne_zero
    (w₁ := starRingEnd ℂ (aeval z f / aeval z h)) (w₂ := starRingEnd ℂ (aeval z g / aeval z h))
    (by simp only [Complex.conj_im, Complex.conj_re, Left.neg_pos_iff, neg_eq_zero]
        exact im_div_neg_or_pos_real_of_brandenInterlaces hf hh h1 hz)
    (by simp only [Complex.conj_im, Complex.conj_re, Left.neg_pos_iff, neg_eq_zero]
        exact im_div_neg_or_pos_real_of_brandenInterlaces hg hh h2 hz) hα hβ hpos ?_
  have := congrArg (starRingEnd ℂ) h0; simpa [map_add, map_mul] using this

/-- If `f ≪ h` and `g ≪ h` for nonpositive real-rooted `f, g, h` and `α, β ≥ 0` with
`α + β > 0`, then `α f + β g` is nonpositive real-rooted. -/
theorem isNonposRealRooted_linearCombination_of_brandenInterlaces_right {f g h : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hh : h.IsNonposRealRooted)
    (h1 : f.BrandenInterlaces h) (h2 : g.BrandenInterlaces h)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    (C α * f + C β * g).IsNonposRealRooted :=
  (isPosLeadRealRooted_linearCombination_of_brandenInterlaces_right hf.1 hg.1 hh.1 h1 h2
    hα hβ hpos).isNonposRealRooted_of_coeff_nonneg (coeff_linearCombination_nonneg hf hg hα hβ)

/-- Wagner's lemma (ii): if `f ≪ h` and `g ≪ h` for positive-leading real-rooted `f, g, h`,
then `α f + β g ≪ h` for all `α, β ≥ 0`. -/
theorem BrandenInterlaces.linearCombination_left {f g h : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (hh : h.IsPosLeadRealRooted)
    (h1 : f.BrandenInterlaces h) (h2 : g.BrandenInterlaces h)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : (C α * f + C β * g).BrandenInterlaces h := by
  by_cases hpos : 0 < α + β
  · refine brandenInterlaces_of_im_div_nonpos
      (isPosLeadRealRooted_linearCombination_of_brandenInterlaces_right hf hg hh h1 h2 hα hβ hpos)
      hh fun z hz ↦ ?_
    simp only [map_add, map_mul, aeval_C, algebraMap_real_complex, add_div, mul_div_assoc,
      Complex.add_im, ofReal_mul_im]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hα (im_div_nonpos_of_brandenInterlaces hf hh h1 hz))
      (mul_nonpos_of_nonneg_of_nonpos hβ (im_div_nonpos_of_brandenInterlaces hg hh h2 hz))
  · rw [show α = 0 by linarith, show β = 0 by linarith, C_0, zero_mul, zero_mul, add_zero]
    exact brandenInterlaces_zero_left hh

/-- Wagner's lemma (iii), equivalence form: for nonpositive real-rooted polynomials `f, g`,
`f ≪ g` if and only if `g ≪ X * f`. -/
theorem brandenInterlaces_X_mul_right_iff {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) :
    f.BrandenInterlaces g ↔ g.BrandenInterlaces (X * f) := by
  have hXf := isNonposRealRooted_X_mul hf
  have hroots : (X * f).roots = (0 : ℝ) ::ₘ f.roots := by
    rw [roots_mul (mul_ne_zero X_ne_zero hf.ne_zero), roots_X, Multiset.singleton_add]
  rw [show f.BrandenInterlaces g ↔ f.HasInterlacingRoots g from
      ⟨fun h ↦ h.hasInterlacingRoots hf.ne_zero hg.ne_zero,
       brandenInterlaces_of_hasInterlacingRoots hf.1 hg.1⟩,
    show g.BrandenInterlaces (X * f) ↔ g.HasInterlacingRoots (X * f) from
      ⟨fun h ↦ h.hasInterlacingRoots hg.ne_zero hXf.ne_zero,
       brandenInterlaces_of_hasInterlacingRoots hg.1 hXf.1⟩,
    hasInterlacingRoots_iff_count_ge, hasInterlacingRoots_iff_count_ge, hroots, Multiset.card_cons]
  have hzero : ∀ {p : ℝ[X]}, p.IsNonposRealRooted → ∀ t : ℝ, 0 < t →
      (p.roots.filter fun x ↦ t ≤ x).card = 0 := fun hp _ ht ↦
    Multiset.card_eq_zero.mpr (Multiset.filter_eq_nil.mpr fun r hr _ ↦ by
      linarith [hp.root_le_zero hr])
  have hcons : ∀ t : ℝ, (((0 : ℝ) ::ₘ f.roots).filter fun x ↦ t ≤ x).card =
      if t ≤ 0 then (f.roots.filter fun x ↦ t ≤ x).card + 1
      else (f.roots.filter fun x ↦ t ≤ x).card := fun t ↦ by
    rw [Multiset.filter_cons]; split_ifs <;> simp
  constructor <;> rintro ⟨hcard, hcnt⟩ <;> refine ⟨by omega, fun t ↦ ?_⟩
  · rw [hcons t]; split_ifs with ht
    · have := hcnt t; omega
    · rw [hzero hf t (lt_of_not_ge ht), hzero hg t (lt_of_not_ge ht)]; omega
  · have ht' := hcnt t; rw [hcons t] at ht'; split_ifs at ht' with ht
    · omega
    · rw [hzero hf t (lt_of_not_ge ht), hzero hg t (lt_of_not_ge ht)]; omega

/-- Wagner's lemma (iii), forward direction: `f ≪ g → g ≪ X * f`. -/
theorem BrandenInterlaces.X_mul_right {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (h : f.BrandenInterlaces g) :
    g.BrandenInterlaces (X * f) := (brandenInterlaces_X_mul_right_iff hf hg).mp h

/-- Wagner's lemma (iii), converse direction: `g ≪ X * f → f ≪ g`. -/
theorem brandenInterlaces_of_brandenInterlaces_X_mul_right {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (h : g.BrandenInterlaces (X * f)) :
    f.BrandenInterlaces g := (brandenInterlaces_X_mul_right_iff hf hg).mpr h

/-- Wagner's lemma (iv): if `f ≪ g` for positive-leading real-rooted `f, g` and `α, β ≥ 0`,
then `f ≪ α f + β g ≪ g`. -/
theorem BrandenInterlaces.linearCombination_between {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    f.BrandenInterlaces (C α * f + C β * g) ∧ (C α * f + C β * g).BrandenInterlaces g := by
  by_cases hpos : 0 < α + β
  · exact (brandenInterlaces_linearCombination_of_nonneg hf hg h hα hβ hpos).2
  · rw [show α = 0 by linarith, show β = 0 by linarith, C_0, zero_mul, zero_mul, add_zero]
    exact ⟨brandenInterlaces_zero_right hf, brandenInterlaces_zero_left hg⟩

/-- Single-conclusion projection of Wagner's lemma (iv): `f ≪ α f + β g`. -/
theorem BrandenInterlaces.linearCombination_between_left {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : f.BrandenInterlaces (C α * f + C β * g) :=
  (h.linearCombination_between hf hg hα hβ).1

/-- Single-conclusion projection of Wagner's lemma (iv): `α f + β g ≪ g`. -/
theorem BrandenInterlaces.linearCombination_between_right {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) (h : f.BrandenInterlaces g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : (C α * f + C β * g).BrandenInterlaces g :=
  (h.linearCombination_between hf hg hα hβ).2

/-- If `f ≪ g` for nonpositive real-rooted `f, g` and `α, β ≥ 0` with `α + β > 0`, then
`α f + β g` is nonpositive real-rooted. -/
theorem isNonposRealRooted_linearCombination_of_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (h : f.BrandenInterlaces g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    (C α * f + C β * g).IsNonposRealRooted :=
  (brandenInterlaces_linearCombination_of_nonneg hf.1 hg.1 h hα hβ
    hpos).1.isNonposRealRooted_of_coeff_nonneg (coeff_linearCombination_nonneg hf hg hα hβ)

/-- If `b ≪ a` for nonpositive real-rooted `a, b` and `λ, μ ≥ 0`, then `a + (λ X + μ) b` is
nonpositive real-rooted. -/
theorem isNonposRealRooted_add_linear_mul_of_brandenInterlaces {a b : ℝ[X]}
    (hb : b.IsNonposRealRooted) (ha : a.IsNonposRealRooted) (hba : b.BrandenInterlaces a)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    (a + (C lam * X + C mu) * b).IsNonposRealRooted := by
  have hp := isNonposRealRooted_linearCombination_of_brandenInterlaces hb ha hba hmu zero_le_one
    (by linarith)
  have hpXb := ((brandenInterlaces_self hb.1).X_mul_right hb hb).linearCombination_left hb.1 ha.1
    (isNonposRealRooted_X_mul hb).1 (hba.X_mul_right hb ha) hmu zero_le_one
  convert isNonposRealRooted_linearCombination_of_brandenInterlaces hp
    (isNonposRealRooted_X_mul hb) hpXb zero_le_one hlam (by linarith) using 1
  simp only [C_1, one_mul]; ring

end Wagner

/-! ### Brändén–Saud minus-sign interlacing lemma and add-right companion -/

section BrandenSaud

/-- Brändén–Saud minus-sign interlacing lemma (general leading-coefficient form): if `f, g` are
nonpositive real-rooted with `deg f = deg g + 1`, `g ≪ f`, and `0 < (f - X * g).leadingCoeff`,
then `f - X * g` is nonpositive real-rooted and `g ≪ f - X * g ≪ f`. -/
theorem BrandenInterlaces.sub_X_mul {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted)
    (hdeg : f.natDegree = g.natDegree + 1) (hlead : 0 < (f - X * g).leadingCoeff)
    (h : g.BrandenInterlaces f) :
    (f - X * g).IsNonposRealRooted ∧ g.BrandenInterlaces (f - X * g) ∧
      (f - X * g).BrandenInterlaces f := by
  have hfXg : f.BrandenInterlaces (X * g) := h.X_mul_right hg hf
  have hpos : (f - X * g).IsPosLeadRealRooted := ⟨by
    convert splits_linearCombination_of_brandenInterlaces hf.1 (isNonposRealRooted_X_mul hg).1
      hfXg 1 (-1) using 1; simp [sub_eq_add_neg], hlead⟩
  have hright : (f - X * g).BrandenInterlaces f :=
    brandenInterlaces_of_im_div_nonpos hpos hf.1 fun z hz ↦ by
      have hf_ne := aeval_complex_ne_zero_of_splits_of_im_pos hf.ne_zero hf.splits hz
      have hXg_im : 0 ≤ (aeval z (X * g) / aeval z f).im := by
        rw [← inv_div]; exact im_inv_nonneg_of_im_nonpos
          (im_div_nonpos_of_brandenInterlaces hf.1 (isNonposRealRooted_X_mul hg).1 hfXg hz)
      rw [map_sub, sub_div, div_self hf_ne, Complex.sub_im, Complex.one_im]; linarith
  have hleft : g.BrandenInterlaces (f - X * g) := by
    rcases exists_isCoprime_factor_of_isPosLeadRealRooted hg.1 hf.1 with
      ⟨d, g₀, f₀, hd, hg₀, hf₀, hcop, hg_eq, hf_eq⟩
    have h₀ := (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp (hg_eq ▸ hf_eq ▸ h)
    have hsub_eq : f - X * g = d * (f₀ - X * g₀) := by rw [hf_eq, hg_eq]; ring
    rw [hsub_eq, hg_eq, brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd]
    have hsub₀_lead : 0 < (f₀ - X * g₀).leadingCoeff := by
      rw [hsub_eq, leadingCoeff_mul] at hlead
      exact pos_of_mul_pos_right hlead hd.leadingCoeff_pos.le
    have hdeg₀ : f₀.natDegree = g₀.natDegree + 1 := by
      have := hf_eq ▸ natDegree_mul hd.ne_zero hf₀.ne_zero
      have := hg_eq ▸ natDegree_mul hd.ne_zero hg₀.ne_zero; omega
    have hsub₀_deg : (f₀ - X * g₀).natDegree = g₀.natDegree ∨
        (f₀ - X * g₀).natDegree = g₀.natDegree + 1 := by
      have := ((brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp
        (hsub_eq ▸ hf_eq ▸ hright)).natDegree_eq_or_succ
        (leadingCoeff_ne_zero.mp hsub₀_lead.ne') hf₀.ne_zero; omega
    have hnd := (h₀.hasInterlacingRoots hg₀.ne_zero hf₀.ne_zero).nodup_left_of_isCoprime
      hg₀.ne_zero hf₀.ne_zero hcop
    refine (brandenInterlaces_right_of_eval_sortedRootsDesc_sign hg₀ hnd hsub₀_lead hsub₀_deg
      fun k hk ↦ ?_).2
    have hga : g₀.eval g₀.sortedRootsDesc[k] = 0 :=
      (mem_roots hg₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    simpa [hga] using eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime
      hg₀ hf₀ hcop h₀ hk
  exact ⟨hright.isNonposRealRooted_left hf hpos.ne_zero, hleft, hright⟩

/-- Brändén–Saud minus-sign interlacing lemma (monic form): if `f, g` are monic polynomials with
`deg f = deg g + 1`, all real nonpositive roots, `g ≪ f`, and `0 < (f - X * g).leadingCoeff`,
then `f - X * g` is nonpositive real-rooted and `g ≪ f - X * g ≪ f`. -/
theorem BrandenInterlaces.sub_X_mul_of_monic {f g : ℝ[X]}
    (hf_splits : f.Splits) (hg_splits : g.Splits) (hf_monic : f.Monic) (hg_monic : g.Monic)
    (hf_roots : ∀ r ∈ f.roots, r ≤ 0) (hg_roots : ∀ r ∈ g.roots, r ≤ 0)
    (hdeg : f.natDegree = g.natDegree + 1) (hlead : 0 < (f - X * g).leadingCoeff)
    (h : g.BrandenInterlaces f) :
    (f - X * g).IsNonposRealRooted ∧ g.BrandenInterlaces (f - X * g) ∧
      (f - X * g).BrandenInterlaces f :=
  h.sub_X_mul ⟨⟨hf_splits, hf_monic.leadingCoeff ▸ zero_lt_one⟩, hf_roots⟩
    ⟨⟨hg_splits, hg_monic.leadingCoeff ▸ zero_lt_one⟩, hg_roots⟩ hdeg hlead

/-- Single-conclusion projection: `(f - X * g).IsPosLeadRealRooted`. -/
theorem BrandenInterlaces.sub_X_mul_isPosLeadRealRooted {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted)
    (hdeg : f.natDegree = g.natDegree + 1) (hlead : 0 < (f - X * g).leadingCoeff)
    (h : g.BrandenInterlaces f) : (f - X * g).IsPosLeadRealRooted :=
  (h.sub_X_mul hf hg hdeg hlead).1.1

/-- Single-conclusion projection: `(f - X * g).IsNonposRealRooted`. -/
theorem BrandenInterlaces.sub_X_mul_isNonposRealRooted {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted)
    (hdeg : f.natDegree = g.natDegree + 1) (hlead : 0 < (f - X * g).leadingCoeff)
    (h : g.BrandenInterlaces f) : (f - X * g).IsNonposRealRooted :=
  (h.sub_X_mul hf hg hdeg hlead).1

/-- Single-conclusion projection: `g ≪ f - X * g`. -/
theorem BrandenInterlaces.sub_X_mul_left {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted)
    (hdeg : f.natDegree = g.natDegree + 1) (hlead : 0 < (f - X * g).leadingCoeff)
    (h : g.BrandenInterlaces f) : g.BrandenInterlaces (f - X * g) :=
  (h.sub_X_mul hf hg hdeg hlead).2.1

/-- Single-conclusion projection: `f - X * g ≪ f`. -/
theorem BrandenInterlaces.sub_X_mul_right {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted)
    (hdeg : f.natDegree = g.natDegree + 1) (hlead : 0 < (f - X * g).leadingCoeff)
    (h : g.BrandenInterlaces f) : (f - X * g).BrandenInterlaces f :=
  (h.sub_X_mul hf hg hdeg hlead).2.2

/-- If `f` is positive-leading real-rooted, `0 < g.leadingCoeff`, and `f ≪ f + g`, then `g` is
positive-leading real-rooted and `f ≪ g`. -/
theorem brandenInterlaces_of_add_right {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg_lead : 0 < g.leadingCoeff)
    (h : f.BrandenInterlaces (f + g)) : g.IsPosLeadRealRooted ∧ f.BrandenInterlaces g := by
  have hsum_ne : f + g ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_right h0, leadingCoeff_neg] at hg_lead; linarith [hf.leadingCoeff_pos]
  have hsum : (f + g).IsPosLeadRealRooted := by
    rcases h with ⟨hf0, _⟩ | ⟨hs0, _⟩ | ⟨_, hfg, _⟩ <;>
      [exact (hf.ne_zero hf0).elim; exact (hsum_ne hs0).elim; exact hfg]
  have hg : g.IsPosLeadRealRooted := ⟨by
    convert splits_linearCombination_of_brandenInterlaces hf hsum h (-1) 1 using 1; simp, hg_lead⟩
  refine ⟨hg, brandenInterlaces_of_im_div_nonpos hf hg fun z hz ↦ ?_⟩
  have hf_ne := aeval_complex_ne_zero_of_splits_of_im_pos hf.ne_zero hf.splits hz
  have hsum_im : 0 ≤ (aeval z (f + g) / aeval z f).im := by
    rw [← inv_div]
    exact im_inv_nonneg_of_im_nonpos (im_div_nonpos_of_brandenInterlaces hf hsum h hz)
  have hg_im : 0 ≤ (aeval z g / aeval z f).im := by
    rw [map_add, add_div, div_self hf_ne, Complex.add_im, Complex.one_im] at hsum_im; linarith
  rw [← inv_div]; exact im_inv_nonpos_of_im_nonneg hg_im

/-- Single-conclusion projection: `g.IsPosLeadRealRooted` from `f ≪ f + g`. -/
theorem isPosLeadRealRooted_of_brandenInterlaces_add_right {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg_lead : 0 < g.leadingCoeff)
    (h : f.BrandenInterlaces (f + g)) : g.IsPosLeadRealRooted :=
  (brandenInterlaces_of_add_right hf hg_lead h).1

/-- Single-conclusion projection: `f ≪ g` from `f ≪ f + g`. -/
theorem brandenInterlaces_right_of_add_right {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg_lead : 0 < g.leadingCoeff)
    (h : f.BrandenInterlaces (f + g)) : f.BrandenInterlaces g :=
  (brandenInterlaces_of_add_right hf hg_lead h).2

/-- Companion step for `f ≪ f + X * g`: if `f` is nonpositive real-rooted, `g` has nonnegative
coefficients and positive leading coefficient, and `f ≪ f + X * g`, then `g` is nonpositive
real-rooted, `f ≪ X * g`, and `g ≪ f`. -/
theorem brandenInterlaces_of_brandenInterlaces_add_X_mul {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg_lead : 0 < g.leadingCoeff)
    (hg_coeff : ∀ k, 0 ≤ g.coeff k) (h : f.BrandenInterlaces (f + X * g)) :
    g.IsNonposRealRooted ∧ f.BrandenInterlaces (X * g) ∧ g.BrandenInterlaces f := by
  have hXg_lead : 0 < (X * g).leadingCoeff := by rwa [leadingCoeff_mul, leadingCoeff_X, one_mul]
  rcases brandenInterlaces_of_add_right hf.1 hXg_lead h with ⟨hXg_pos, hfXg⟩
  have hg := (isPosLeadRealRooted_of_dvd hXg_pos (dvd_mul_left g X)
    hg_lead).isNonposRealRooted_of_coeff_nonneg hg_coeff
  exact ⟨hg, hfXg, brandenInterlaces_of_brandenInterlaces_X_mul_right hg hf hfXg⟩

/-- Single-conclusion projection: `g.IsNonposRealRooted` from `f ≪ f + X * g`. -/
theorem isNonposRealRooted_of_brandenInterlaces_add_X_mul {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg_lead : 0 < g.leadingCoeff)
    (hg_coeff : ∀ k, 0 ≤ g.coeff k) (h : f.BrandenInterlaces (f + X * g)) :
    g.IsNonposRealRooted :=
  (brandenInterlaces_of_brandenInterlaces_add_X_mul hf hg_lead hg_coeff h).1

/-- Single-conclusion projection: `f ≪ X * g` from `f ≪ f + X * g`. -/
theorem brandenInterlaces_X_mul_of_brandenInterlaces_add_X_mul {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg_lead : 0 < g.leadingCoeff)
    (hg_coeff : ∀ k, 0 ≤ g.coeff k) (h : f.BrandenInterlaces (f + X * g)) :
    f.BrandenInterlaces (X * g) :=
  (brandenInterlaces_of_brandenInterlaces_add_X_mul hf hg_lead hg_coeff h).2.1

/-- Single-conclusion projection: `g ≪ f` from `f ≪ f + X * g`. -/
theorem brandenInterlaces_left_of_brandenInterlaces_add_X_mul {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg_lead : 0 < g.leadingCoeff)
    (hg_coeff : ∀ k, 0 ≤ g.coeff k) (h : f.BrandenInterlaces (f + X * g)) :
    g.BrandenInterlaces f :=
  (brandenInterlaces_of_brandenInterlaces_add_X_mul hf hg_lead hg_coeff h).2.2

/-- If `f, g` are nonpositive real-rooted and `f ≪ f + X * g`, then `g ≪ f`. -/
theorem brandenInterlaces_of_brandenInterlaces_add_X_mul_of_isNonposRealRooted {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted)
    (h : f.BrandenInterlaces (f + X * g)) : g.BrandenInterlaces f :=
  brandenInterlaces_left_of_brandenInterlaces_add_X_mul hf hg.leadingCoeff_pos hg.coeff_nonneg h

end BrandenSaud

/-! ### Brändén's $2 \times 2$ matrix interlacing preservation theorem -/

section BrandenMatrix

private lemma tendsto_aeval_div_pow_atTop (p : ℝ[X]) (u : ℂ) :
    Filter.Tendsto (fun R : ℝ ↦ aeval ((R : ℂ) * u) p / (R : ℂ) ^ p.natDegree)
      Filter.atTop (nhds ((p.leadingCoeff : ℂ) * u ^ p.natDegree)) := by
  have heq : ∀ᶠ R : ℝ in Filter.atTop,
      aeval ((R : ℂ) * u) p / (R : ℂ) ^ p.natDegree =
        (∑ i ∈ Finset.range p.natDegree,
          (p.coeff i : ℂ) * u ^ i * ((R : ℂ) ^ (p.natDegree - i))⁻¹) +
        (p.leadingCoeff : ℂ) * u ^ p.natDegree := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    rw [aeval_eq_sum_range, Finset.sum_range_succ, add_div, div_eq_mul_inv, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Complex.real_smul, mul_pow, show (R : ℂ) ^ p.natDegree =
        (R : ℂ) ^ i * (R : ℂ) ^ (p.natDegree - i) by
          rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hi).le]]
      field_simp [hRc]
    · rw [Complex.real_smul, mul_pow]; field_simp [hRc]; rw [leadingCoeff]; ring
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hsum : ∀ n ≤ p.natDegree, Filter.Tendsto (fun R : ℝ ↦ ∑ i ∈ Finset.range n,
      (p.coeff i : ℂ) * u ^ i * ((R : ℂ) ^ (p.natDegree - i))⁻¹) Filter.atTop (nhds 0) := by
    intro n hn; induction n with
    | zero => simp
    | succ m ih =>
      have hinv : Filter.Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (p.natDegree - m))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, zero_pow (show p.natDegree - m ≠ 0 by omega), inv_pow,
          Complex.ofReal_inv, Complex.ofReal_pow] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_inv_atTop_zero.pow (p.natDegree - m))
      simpa [Finset.sum_range_succ] using (ih (by omega)).add (tendsto_const_nhds.mul hinv)
  simpa using (hsum p.natDegree le_rfl).add tendsto_const_nhds

private lemma im_exp_mul_I (α : ℝ) : (Complex.exp ((α : ℂ) * Complex.I)).im = Real.sin α := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma re_exp_mul_I (α : ℝ) : (Complex.exp ((α : ℂ) * Complex.I)).re = Real.cos α := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma neg_exp_mul_I (α : ℝ) :
    -Complex.exp ((α : ℂ) * Complex.I) = Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I) := by
  rw [show (((α - Real.pi : ℝ) : ℂ) * Complex.I) =
      (α : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private lemma exists_upper_unit_pow_im {k : ℕ} (hk : 2 ≤ k) :
    (∃ u : ℂ, 0 < u.im ∧ (u ^ k).im = 1) ∧ (∃ u : ℂ, 0 < u.im ∧ (u ^ k).im = -1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hcalc : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      0 < (Complex.exp ((θ : ℂ) * Complex.I)).im ∧
        ((Complex.exp ((θ : ℂ) * Complex.I)) ^ k).im = Real.sin (k * θ) := fun θ h0 hpi ↦
    ⟨by rw [im_exp_mul_I]; exact Real.sin_pos_of_pos_of_lt_pi h0 hpi,
     by rw [← Complex.exp_natCast_mul, show (k : ℂ) * ((θ : ℂ) * Complex.I) =
          (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, im_exp_mul_I]⟩
  refine ⟨?_, ?_⟩
  · have h := hcalc (Real.pi / (2 * k)) (div_pos Real.pi_pos (by positivity))
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
    rw [show (k : ℝ) * (Real.pi / (2 * k)) = Real.pi / 2 by field_simp [hk_pos.ne'],
      Real.sin_pi_div_two] at h; exact ⟨_, h⟩
  · have h := hcalc (3 * Real.pi / (2 * k)) (div_pos (by positivity) (by positivity))
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
    rw [show (k : ℝ) * (3 * Real.pi / (2 * k)) = Real.pi / 2 + Real.pi by
        field_simp [hk_pos.ne']; ring, Real.sin_add_pi, Real.sin_pi_div_two] at h
    exact ⟨_, h⟩

private lemma not_in_cone_of_ne {z w : ℂ} (hz : 0 < z.im)
    (h : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu → w ≠ (lam : ℂ) * z + (mu : ℂ)) :
    w.im < 0 ∨ w.re * z.im < w.im * z.re := by
  by_contra hnot; push Not at hnot
  set lam : ℝ := w.im / z.im; set mu : ℝ := w.re - lam * z.re
  have hmu : 0 ≤ mu := by
    rw [show mu = (w.re * z.im - w.im * z.re) / z.im by simp only [mu, lam]; field_simp [hz.ne']]
    exact div_nonneg (sub_nonneg.mpr hnot.2) hz.le
  exact h lam mu (div_nonneg hnot.1 hz.le) hmu
    (Complex.ext (by simp [lam, mu]) (by simp [lam, div_mul_cancel₀ _ hz.ne']))

private lemma exists_in_cone_of_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hfg : f.BrandenInterlaces g)
    {z : ℂ} (hz : 0 < z.im) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 < lam + mu ∧
      aeval z g / aeval z f = (lam : ℂ) * z + (mu : ℂ) := by
  set w : ℂ := aeval z g / aeval z f
  have hf_ne := aeval_complex_ne_zero_of_splits_of_im_pos hf.ne_zero hf.splits hz
  have hg_ne := aeval_complex_ne_zero_of_splits_of_im_pos hg.ne_zero hg.splits hz
  have hw_im : 0 ≤ w.im := by
    rw [show w = (aeval z f / aeval z g)⁻¹ by simp [w, inv_div]]
    exact im_inv_nonneg_of_im_nonpos (im_div_nonpos_of_brandenInterlaces hf.1 hg.1 hfg hz)
  have hwz_im : (w / z).im ≤ 0 := by
    simpa [w, map_mul, aeval_X, div_div, mul_comm] using im_div_nonpos_of_brandenInterlaces hg.1
      (isNonposRealRooted_X_mul hf).1 (hfg.X_mul_right hf hg) hz
  have hcross : w.im * z.re ≤ w.re * z.im := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im] at hwz_im
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hz
    have hmul := mul_nonpos_of_nonpos_of_nonneg hwz_im hns.le
    rw [show (w.re * (-z.im / Complex.normSq z) + w.im * (z.re / Complex.normSq z)) *
      Complex.normSq z = w.re * (-z.im) + w.im * z.re by field_simp [hns.ne']] at hmul; linarith
  set lam : ℝ := w.im / z.im; set mu : ℝ := w.re - lam * z.re
  have hlam : 0 ≤ lam := div_nonneg hw_im hz.le
  have hmu : 0 ≤ mu := by
    rw [show mu = (w.re * z.im - w.im * z.re) / z.im by simp only [mu, lam]; field_simp [hz.ne']]
    exact div_nonneg (sub_nonneg.mpr hcross) hz.le
  have heq : w = (lam : ℂ) * z + (mu : ℂ) :=
    Complex.ext (by simp [lam, mu]) (by simp [lam, div_mul_cancel₀ _ hz.ne'])
  refine ⟨lam, mu, hlam, hmu, lt_of_le_of_ne (add_nonneg hlam hmu) fun h0 ↦ ?_, heq⟩
  rw [show lam = 0 by linarith, show mu = 0 by linarith, Complex.ofReal_zero, zero_mul,
    add_zero] at heq
  exact div_ne_zero hg_ne hf_ne heq

private lemma exp_half_angle_in_cone {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    let u := Complex.exp ((θ : ℂ) * Complex.I)
    let v := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
    0 < u.im ∧ 0 < v.im ∧ v.im * u.re < v.re * u.im := by
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨by rw [im_exp_mul_I]; exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi,
    by rw [im_exp_mul_I]; exact hsin, ?_⟩
  rw [im_exp_mul_I, re_exp_mul_I, im_exp_mul_I, re_exp_mul_I]
  have hdiff : Real.sin (θ - θ / 2) = Real.sin (θ / 2) := by ring_nf
  rw [Real.sin_sub] at hdiff; linarith

private lemma exists_unit_neg_pow_in_cone {d : ℕ} (hd : 2 ≤ d) :
    ∃ u : ℂ, 0 < u.im ∧ 0 < (-(u ^ d)).im ∧ (-(u ^ d)).im * u.re < (-(u ^ d)).re * u.im := by
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hden : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  set θ : ℝ := 2 * Real.pi / (2 * (d : ℝ) - 1)
  have hneg : -(Complex.exp ((θ : ℂ) * Complex.I) ^ d) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul, show (d : ℂ) * ((θ : ℂ) * Complex.I) =
      (((d : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, neg_exp_mul_I]
    congr 2; exact_mod_cast (calc (d : ℝ) * θ - Real.pi
      _ = ((2 * (d : ℝ) - 1) * θ + θ) / 2 - Real.pi := by ring
      _ = (2 * Real.pi + θ) / 2 - Real.pi := by rw [mul_div_cancel₀ _ hden.ne']
      _ = θ / 2 := by ring)
  rcases exp_half_angle_in_cone (θ := θ) (div_pos (by positivity) hden)
    (by rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos]) with ⟨h1, h2, h3⟩
  exact ⟨_, h1, by rwa [hneg], by rwa [hneg]⟩

private lemma exists_unit_neg_inv_pow_in_cone {m : ℕ} (hm : 1 ≤ m) :
    ∃ u : ℂ, 0 < u.im ∧ 0 < (-((u ^ m)⁻¹)).im ∧
      (-((u ^ m)⁻¹)).im * u.re < (-((u ^ m)⁻¹)).re * u.im := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  set θ : ℝ := 2 * Real.pi / (2 * (m : ℝ) + 1)
  have hneg : -((Complex.exp ((θ : ℂ) * Complex.I) ^ m)⁻¹) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_neg, show -((m : ℂ) * ((θ : ℂ) * Complex.I)) =
      (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring, neg_exp_mul_I,
      show ((-(m : ℝ) * θ - Real.pi : ℝ) : ℂ) * Complex.I =
        (((Real.pi - (m : ℝ) * θ : ℝ) : ℂ) * Complex.I) - (2 * Real.pi * Complex.I) by
          push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    congr 2; exact_mod_cast (calc Real.pi - (m : ℝ) * θ
      _ = Real.pi - ((2 * (m : ℝ) + 1) * θ - θ) / 2 := by ring
      _ = Real.pi - (2 * Real.pi - θ) / 2 := by rw [mul_div_cancel₀ _ hden.ne']
      _ = θ / 2 := by ring)
  rcases exp_half_angle_in_cone (θ := θ) (div_pos (by positivity) hden)
    (by rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos]) with ⟨h1, h2, h3⟩
  exact ⟨_, h1, by rwa [hneg], by rwa [hneg]⟩

private lemma not_cone_contradiction {F : Filter ℝ} [F.NeBot] {φ : ℝ → ℂ} {L u : ℂ}
    {scale : ℝ → ℝ} {w : ℂ → ℂ} (hu : 0 < u.im) (htend : Filter.Tendsto φ F (nhds L))
    (hL_im : 0 < L.im) (hL_cr : 0 < L.re * u.im - L.im * u.re)
    (hpos : ∀ᶠ t in F, 0 < t ∧ 0 < scale t ∧ w ((t : ℂ) * u) = (scale t : ℂ) * φ t)
    (hnot : ∀ z : ℂ, 0 < z.im → (w z).im < 0 ∨ (w z).re * z.im < (w z).im * z.re) : False := by
  have hev1 : ∀ᶠ t in F, 0 < (φ t).im :=
    (Complex.continuous_im.continuousAt.tendsto.comp htend).eventually (Ioi_mem_nhds hL_im)
  have hev2 : ∀ᶠ t in F, 0 < (φ t).re * u.im - (φ t).im * u.re :=
    (((Complex.continuous_re.mul continuous_const).sub
      (Complex.continuous_im.mul continuous_const)).continuousAt.tendsto.comp htend).eventually
      (Ioi_mem_nhds hL_cr)
  rcases (hev1.and (hev2.and hpos)).exists with ⟨t, hφ_im, hφ_cr, ht, hsc, hweq⟩
  rcases hnot ((t : ℂ) * u) (by simp [mul_pos ht hu]) with hlt | hlt
  · rw [hweq, ofReal_mul_im] at hlt; linarith [mul_pos hsc hφ_im]
  · rw [hweq, ofReal_mul_re, ofReal_mul_im, ofReal_mul_re, ofReal_mul_im] at hlt
    linarith [mul_pos (mul_pos hsc ht) hφ_cr]

private lemma eval_zero_pos_of_isNonpos {p : ℝ[X]} (hp : p.IsNonposRealRooted)
    (h0 : p.eval 0 ≠ 0) : 0 < p.eval 0 :=
  lt_of_le_of_ne (coeff_zero_eq_eval_zero p ▸ hp.coeff_nonneg 0) h0.symm

private lemma isNonposRealRooted_of_eq_X_sub_C_pow_mul {q s : ℝ[X]} {r : ℝ} {k : ℕ}
    (hq : q.IsNonposRealRooted) (hqeq : q = (X - C r) ^ k * s) : s.IsNonposRealRooted :=
  hq.of_dvd ⟨(X - C r) ^ k, by rw [hqeq, mul_comm]⟩ <| by
    have hlc := congrArg leadingCoeff hqeq
    rw [leadingCoeff_mul, ((monic_X_sub_C r).pow k).leadingCoeff, one_mul] at hlc
    exact hlc ▸ hq.leadingCoeff_pos

private lemma continuousAt_neg_pow_mul_div {s p : ℝ[X]} {r : ℝ} {u : ℂ} {k : ℕ}
    (hpr : p.eval r ≠ 0) : ContinuousAt
      (fun ε : ℝ ↦ -(u ^ k * (aeval ((r : ℂ) + (ε : ℂ) * u) s /
        aeval ((r : ℂ) + (ε : ℂ) * u) p))) 0 :=
  have hm : ContinuousAt (fun ε : ℝ ↦ (r : ℂ) + (ε : ℂ) * u) 0 :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  (continuousAt_const.mul ((s.continuous_aeval.continuousAt.comp hm).div
    (p.continuous_aeval.continuousAt.comp hm) (by simp [aeval_complex_ofReal, hpr]))).neg

/-- Cone-splitting criterion for Brändén interlacing: if `p, q` are nonpositive real-rooted and
`(λ X + μ) p + q` splits over `ℝ` for all `λ, μ ≥ 0`, then `p ≪ q`. -/
theorem brandenInterlaces_of_splits_linear_mul_add {p q : ℝ[X]}
    (hp : p.IsNonposRealRooted) (hq : q.IsNonposRealRooted)
    (hsplit : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu → ((C lam * X + C mu) * p + q).Splits) :
    p.BrandenInterlaces q := by
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hp.1 hq.1 with
    ⟨d, p₀, q₀, hd, hp₀_pos, hq₀_pos, hcop, rfl, rfl⟩
  rw [brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd]
  have hp₀ : p₀.IsNonposRealRooted := hp.of_dvd ⟨d, mul_comm d p₀⟩ hp₀_pos.leadingCoeff_pos
  have hq₀ : q₀.IsNonposRealRooted := hq.of_dvd ⟨d, mul_comm d q₀⟩ hq₀_pos.leadingCoeff_pos
  set w : ℂ → ℂ := fun z ↦ -(aeval z q₀ / aeval z p₀)
  have hnot_cone : ∀ z : ℂ, 0 < z.im → (w z).im < 0 ∨ (w z).re * z.im < (w z).im * z.re :=
    fun z hz ↦ not_in_cone_of_ne hz fun lam mu hlam hmu heq ↦ by
      have hsp₀ : ((C lam * X + C mu) * p₀ + q₀).Splits := by
        have h1 := hsplit lam mu hlam hmu
        rwa [show (C lam * X + C mu) * (d * p₀) + d * q₀ =
            d * ((C lam * X + C mu) * p₀ + q₀) by ring,
          splits_mul_iff_right hd.ne_zero hd.splits] at h1
      have hne₀ : (C lam * X + C mu) * p₀ + q₀ ≠ 0 := add_ne_zero_of_coeff_nonneg_of_ne_zero
        (coeff_mul_nonneg (coeff_linear_nonneg hlam hmu) hp₀.coeff_nonneg)
        hq₀.coeff_nonneg (Or.inr hq₀.ne_zero)
      have hp₀_ne := aeval_complex_ne_zero_of_splits_of_im_pos hp₀.ne_zero hp₀.splits hz
      refine aeval_complex_ne_zero_of_splits_of_im_pos hne₀ hsp₀ hz ?_
      simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_real_complex]
      rw [← heq]; simp only [w]; field_simp [hp₀_ne]; ring
  have hasymp : ∀ u : ℂ, 0 < u.im → 0 < (-(u ^ q₀.natDegree / u ^ p₀.natDegree)).im →
      (-(u ^ q₀.natDegree / u ^ p₀.natDegree)).im * u.re <
        (-(u ^ q₀.natDegree / u ^ p₀.natDegree)).re * u.im → False := fun u hu hlim_im hlim_cr ↦ by
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    set c : ℝ := q₀.leadingCoeff / p₀.leadingCoeff
    have hc : 0 < c := div_pos hq₀.leadingCoeff_pos hp₀.leadingCoeff_pos
    refine not_cone_contradiction (F := Filter.atTop)
      (φ := fun R ↦ -((aeval ((R : ℂ) * u) q₀ / (R : ℂ) ^ q₀.natDegree) /
        (aeval ((R : ℂ) * u) p₀ / (R : ℂ) ^ p₀.natDegree)))
      (L := (c : ℂ) * -(u ^ q₀.natDegree / u ^ p₀.natDegree))
      (scale := fun R ↦ R ^ q₀.natDegree / R ^ p₀.natDegree) hu ?_
      (by rw [ofReal_mul_im]; exact mul_pos hc hlim_im)
      (by rw [ofReal_mul_re, ofReal_mul_im]; nlinarith) ?_ hnot_cone
    · convert ((tendsto_aeval_div_pow_atTop q₀ u).div (tendsto_aeval_div_pow_atTop p₀ u)
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp₀.leadingCoeff_pos.ne')
          (pow_ne_zero _ hu_ne))).neg using 1
      simp only [c]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hp₀.leadingCoeff_pos.ne', pow_ne_zero _ hu_ne]
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      exact ⟨hR, div_pos (pow_pos hR _) (pow_pos hR _), by
        simp only [w]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']⟩
  have hdeg : q₀.natDegree = p₀.natDegree ∨ q₀.natDegree = p₀.natDegree + 1 := by
    by_contra hnot
    rcases lt_or_gt_of_ne (show q₀.natDegree ≠ p₀.natDegree by omega) with hlt | hgt
    · rcases exists_unit_neg_inv_pow_in_cone (m := p₀.natDegree - q₀.natDegree) (by omega) with
        ⟨u, hu, him, hcr⟩
      have hdiv : u ^ q₀.natDegree / u ^ p₀.natDegree = (u ^ (p₀.natDegree - q₀.natDegree))⁻¹ := by
        conv_lhs => rw [show p₀.natDegree = q₀.natDegree + (p₀.natDegree - q₀.natDegree) by omega]
        rw [pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ fun h0 ↦ by simp [h0] at hu),
          one_div]
      exact hasymp u hu (hdiv ▸ him) (hdiv ▸ hcr)
    · rcases exists_unit_neg_pow_in_cone (d := q₀.natDegree - p₀.natDegree) (by omega) with
        ⟨u, hu, him, hcr⟩
      have hdiv : u ^ q₀.natDegree / u ^ p₀.natDegree = u ^ (q₀.natDegree - p₀.natDegree) := by
        conv_lhs => rw [show q₀.natDegree = (q₀.natDegree - p₀.natDegree) + p₀.natDegree by omega]
        rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ fun h0 ↦ by simp [h0] at hu)]
      exact hasymp u hu (hdiv ▸ him) (hdiv ▸ hcr)
  have hloc_neg : ∀ (r : ℝ) (s : ℝ[X]) (k : ℕ), 1 ≤ k → r < 0 → q₀ = (X - C r) ^ k * s →
      ∀ u : ℂ, 0 < u.im → (-(s.eval r / p₀.eval r)) * (u ^ k).im ≤ 0 := by
    intro r s k hk hr hqeq u hu; by_contra hpos; push Not at hpos
    have hpr : p₀.eval r ≠ 0 := fun h0 ↦ not_common_root_of_isCoprime hcop r h0 (by
      rw [hqeq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega),
        zero_mul])
    let φ : ℝ → ℂ := fun ε ↦
      -(u ^ k * (aeval ((r : ℂ) + (ε : ℂ) * u) s / aeval ((r : ℂ) + (ε : ℂ) * u) p₀))
    have hcont : ContinuousAt φ 0 := continuousAt_neg_pow_mul_div hpr
    have hφ0_im : 0 < (φ 0).im := by
      rw [show φ 0 = ((-(s.eval r / p₀.eval r) : ℝ) : ℂ) * u ^ k by
        simp only [φ, Complex.ofReal_zero, zero_mul, add_zero, aeval_complex_ofReal]
        push_cast; ring, ofReal_mul_im]
      exact hpos
    have hcross_tend : Filter.Tendsto (fun ε : ℝ ↦
        (φ ε).re * (ε * u.im) - (φ ε).im * (r + ε * u.re)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(φ 0).im * r)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (φ ε).re * (ε * u.im) - (φ ε).im * (r + ε * u.re)) 0 :=
        ((Complex.continuous_re.continuousAt.comp hcont).mul
          (continuousAt_id.mul continuousAt_const)).sub
          ((Complex.continuous_im.continuousAt.comp hcont).mul
            (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
      rw [show -(φ 0).im * r = (φ 0).re * (0 * u.im) - (φ 0).im * (r + 0 * u.re) by ring]
      exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hev1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < (φ ε).im :=
      ((Complex.continuous_im.continuousAt.comp hcont).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually (Ioi_mem_nhds hφ0_im)
    have hev2 := hcross_tend.eventually (Ioi_mem_nhds (show (0 : ℝ) < -(φ 0).im * r by nlinarith))
    rcases (hev1.and (hev2.and self_mem_nhdsWithin)).exists with ⟨ε, hφ_im, hφ_cr, hε⟩
    have hε_pos : (0 : ℝ) < ε := hε
    have hscale : w ((r : ℂ) + (ε : ℂ) * u) = ((ε ^ k : ℝ) : ℂ) * φ ε := by
      simp only [w, φ, hqeq, map_mul, map_pow, map_sub, aeval_X, aeval_C, algebraMap_real_complex,
        add_sub_cancel_left, mul_pow]; push_cast; ring
    rcases hnot_cone ((r : ℂ) + (ε : ℂ) * u) (by simp [mul_pos hε_pos hu]) with hlt | hlt
    · rw [hscale, ofReal_mul_im] at hlt; linarith [mul_pos (pow_pos hε_pos k) hφ_im]
    · rw [hscale, ofReal_mul_re, ofReal_mul_im] at hlt
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, ofReal_mul_im,
        Complex.add_re, Complex.ofReal_re, ofReal_mul_re] at hlt
      linarith [mul_pos (pow_pos hε_pos k) hφ_cr]
  have hnd : q₀.roots.Nodup := Multiset.nodup_iff_count_eq_one.mpr fun r hr ↦ by
    rw [count_roots]; set k := q₀.rootMultiplicity r
    have hk_pos : 1 ≤ k := (rootMultiplicity_pos hq₀.ne_zero).mpr ((mem_roots hq₀.ne_zero).mp hr)
    by_contra hne1; have hk2 : 2 ≤ k := by omega
    rcases q₀.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq₀.ne_zero r with ⟨s, hqeq, hndvd⟩
    have hsr : s.eval r ≠ 0 := fun h0 ↦ hndvd (dvd_iff_isRoot.mpr h0)
    have hpr : p₀.eval r ≠ 0 := fun h0 ↦
      not_common_root_of_isCoprime hcop r h0 ((mem_roots hq₀.ne_zero).mp hr)
    rcases lt_or_eq_of_le (hq₀.root_le_zero hr) with hr_neg | rfl
    · rcases (exists_upper_unit_pow_im hk2).1 with ⟨u₁, hu₁, hu₁_im⟩
      rcases (exists_upper_unit_pow_im hk2).2 with ⟨u₂, hu₂, hu₂_im⟩
      have h1 := hloc_neg r s k hk_pos hr_neg hqeq u₁ hu₁; rw [hu₁_im] at h1
      have h2 := hloc_neg r s k hk_pos hr_neg hqeq u₂ hu₂; rw [hu₂_im] at h2
      exact div_ne_zero hsr hpr (by linarith)
    · have hs_np := isNonposRealRooted_of_eq_X_sub_C_pow_mul hq₀ hqeq
      rcases exists_unit_neg_pow_in_cone hk2 with ⟨u, hu, him_u, hcr_u⟩
      have hc0 : 0 < s.eval 0 / p₀.eval 0 :=
        div_pos (eval_zero_pos_of_isNonpos hs_np hsr) (eval_zero_pos_of_isNonpos hp₀ hpr)
      refine not_cone_contradiction (F := nhdsWithin 0 (Set.Ioi 0))
        (φ := fun ε ↦ -(u ^ k * (aeval ((0 : ℝ) + (ε : ℂ) * u) s /
          aeval ((0 : ℝ) + (ε : ℂ) * u) p₀)))
        (L := ((s.eval 0 / p₀.eval 0 : ℝ) : ℂ) * -(u ^ k)) (scale := fun ε ↦ ε ^ k) hu ?_
        (by rw [ofReal_mul_im]; exact mul_pos hc0 him_u)
        (by rw [ofReal_mul_re, ofReal_mul_im]; nlinarith) ?_ hnot_cone
      · have hcont : ContinuousAt (fun ε : ℝ ↦ -(u ^ k * (aeval ((0 : ℝ) + (ε : ℂ) * u) s /
            aeval ((0 : ℝ) + (ε : ℂ) * u) p₀))) 0 := continuousAt_neg_pow_mul_div hpr
        rw [show ((s.eval 0 / p₀.eval 0 : ℝ) : ℂ) * -(u ^ k) =
          -(u ^ k * (aeval ((0 : ℝ) + (0 : ℝ) * u) s / aeval ((0 : ℝ) + (0 : ℝ) * u) p₀)) by
            rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_zero,
              aeval_complex_ofReal, aeval_complex_ofReal]; push_cast; ring]
        exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine ⟨hε, pow_pos hε k, ?_⟩; dsimp only [w]
        rw [hqeq, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_zero, sub_zero, mul_pow,
          Complex.ofReal_zero, zero_add]
        push_cast; ring
  refine (brandenInterlaces_of_eval_sortedRootsDesc_sign hq₀.1 hnd hp₀.leadingCoeff_pos hdeg
    fun j hj ↦ ?_).2
  set idx : Fin q₀.sortedRootsDesc.length := ⟨j, hj⟩; set r := q₀.sortedRootsDesc[j]
  set s := C q₀.leadingCoeff * ∏ i ∈ Finset.univ.erase idx, (X - C q₀.sortedRootsDesc[i.val])
  have hsr_eq : s.eval r = q₀.derivative.eval r := by
    rw [eval_derivative_sortedRootsDesc hq₀.splits idx]; simp [s, r, idx, eval_prod]
  have hd_pos := eval_derivative_sortedRootsDesc_sign_pos hq₀.1 hnd hj
  have hsr_ne : s.eval r ≠ 0 := by rw [hsr_eq]; intro h0; simp [r, h0] at hd_pos
  have hr_mem : r ∈ q₀.roots := mem_sortedRootsDesc.mp (List.getElem_mem hj)
  have hpr_ne : p₀.eval r ≠ 0 := fun h0 ↦
    not_common_root_of_isCoprime hcop r h0 ((mem_roots hq₀.ne_zero).mp hr_mem)
  have hratio_pos : 0 < p₀.eval r / q₀.derivative.eval r := by
    rcases lt_or_eq_of_le (hq₀.root_le_zero hr_mem) with hr_neg | hr0
    · have hI := hloc_neg r s 1 le_rfl hr_neg
        (by rw [pow_one]; exact eq_X_sub_C_mul_prod_erase hq₀.splits idx) Complex.I (by simp)
      rw [pow_one, Complex.I_im, mul_one] at hI; rw [← inv_div]
      exact inv_pos.mpr (lt_of_le_of_ne (by rw [← hsr_eq]; linarith)
        (div_ne_zero (hsr_eq ▸ hsr_ne) hpr_ne).symm)
    · have hs_np := isNonposRealRooted_of_eq_X_sub_C_pow_mul hq₀
        (by rw [pow_one]; exact eq_X_sub_C_mul_prod_erase hq₀.splits idx)
      rw [← hsr_eq, hr0]
      exact div_pos (eval_zero_pos_of_isNonpos hp₀ (hr0 ▸ hpr_ne))
        (eval_zero_pos_of_isNonpos hs_np (hr0 ▸ hsr_ne))
  have hmul := mul_pos hratio_pos hd_pos
  rwa [show p₀.eval r / q₀.derivative.eval r * ((-1 : ℝ) ^ j * q₀.derivative.eval r) =
    (-1 : ℝ) ^ j * p₀.eval r by field_simp [hsr_eq ▸ hsr_ne]] at hmul

private lemma splits_of_forall_add_C_mul_splits {p r : ℝ[X]} (hp0 : p ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → p + C ε * r ≠ 0 ∧ (p + C ε * r).Splits) : p.Splits := by
  refine splits_of_aeval_complex_ne_zero hp0 fun z₀ hz₀ hpz₀ ↦ ?_
  have hrz₀ : aeval z₀ r ≠ 0 := fun hr0 ↦
    aeval_complex_ne_zero_of_splits_of_im_pos (h 1 zero_lt_one).1 (h 1 zero_lt_one).2 hz₀ (by
      rw [map_add, map_mul, aeval_C, hpz₀, hr0, mul_zero, add_zero])
  let g : ℂ → ℂ := fun z ↦ -(aeval z p) / aeval z r
  have hg_an : AnalyticAt ℂ g z₀ := (analyticOnNhd_aeval_complex p z₀ (Set.mem_univ _)).neg.div
    (analyticOnNhd_aeval_complex r z₀ (Set.mem_univ _)) hrz₀
  have hgz₀ : g z₀ = 0 := by simp [g, hpz₀]
  have hnot_const : ¬ (∀ᶠ z in nhds z₀, g z = g z₀) := fun hconst ↦ hp0 <|
    eq_zero_of_eventually_aeval_eq_zero (z₀ := z₀) <|
      (hconst.and (r.continuous_aeval.continuousAt.eventually_ne hrz₀)).mono fun z ⟨hgz, hrz⟩ ↦
        neg_eq_zero.mp ((div_eq_zero_iff.mp (hgz.trans hgz₀)).resolve_right hrz)
  have hopen := hg_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hnot_const
  rw [hgz₀] at hopen
  have hU : {z : ℂ | 0 < z.im ∧ aeval z r ≠ 0} ∈ nhds z₀ :=
    Filter.inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀)
      (r.continuous_aeval.continuousAt.eventually_ne hrz₀)
  rcases Metric.mem_nhds_iff.mp (hopen (Filter.image_mem_map hU)) with ⟨δ, hδ, hsub⟩
  rcases hsub (show ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith) with ⟨z, ⟨hz_im, hrz⟩, hgz⟩
  refine aeval_complex_ne_zero_of_splits_of_im_pos (h (δ / 2) (by linarith)).1
    (h (δ / 2) (by linarith)).2 hz_im ?_
  simp only [map_add, map_mul, aeval_C, algebraMap_real_complex]
  rw [← hgz]; simp only [g]; field_simp [hrz]; ring

private lemma brandenInterlaces_of_forall_add_C_mul {p q r s : ℝ[X]}
    (hp_c : ∀ k, 0 ≤ p.coeff k) (hq_c : ∀ k, 0 ≤ q.coeff k)
    (hr_c : ∀ k, 0 ≤ r.coeff k) (hs_c : ∀ k, 0 ≤ s.coeff k)
    (h : ∀ ε : ℝ, 0 < ε → (p + C ε * r).BrandenInterlaces (q + C ε * s)) :
    p.BrandenInterlaces q := by
  have hpos_of_ne : ∀ {u v : ℝ[X]}, (∀ k, 0 ≤ u.coeff k) → (∀ k, 0 ≤ v.coeff k) → u ≠ 0 →
      (∀ ε : ℝ, 0 < ε → (u + C ε * v).IsPosLeadRealRooted) → u.IsPosLeadRealRooted :=
    fun hu hv hu0 hall ↦
      ⟨splits_of_forall_add_C_mul_splits hu0 fun ε hε ↦ ⟨(hall ε hε).ne_zero, (hall ε hε).splits⟩,
        leadingCoeff_pos_of_coeff_nonneg hu0 hu⟩
  have hne_add : ∀ {u v : ℝ[X]}, (∀ k, 0 ≤ u.coeff k) → (∀ k, 0 ≤ v.coeff k) → u ≠ 0 →
      ∀ ε : ℝ, 0 < ε → u + C ε * v ≠ 0 := fun hu hv hu0 _ hε ↦
    add_ne_zero_of_coeff_nonneg_of_ne_zero hu
      (fun k ↦ by rw [coeff_C_mul]; exact mul_nonneg hε.le (hv k)) (Or.inl hu0)
  by_cases hp0 : p = 0
  · subst hp0; by_cases hq0 : q = 0
    · subst hq0; exact brandenInterlaces_zero_zero
    · refine brandenInterlaces_zero_left (hpos_of_ne hq_c hs_c hq0 fun ε hε ↦ ?_)
      have hne_q := hne_add hq_c hs_c hq0 ε hε
      rcases h ε hε with ⟨_, h0 | h1⟩ | ⟨h0, _⟩ | ⟨_, h1, _⟩ <;>
        [exact (hne_q h0).elim; exact h1; exact (hne_q h0).elim; exact h1]
  by_cases hq0 : q = 0
  · subst hq0; refine brandenInterlaces_zero_right (hpos_of_ne hp_c hr_c hp0 fun ε hε ↦ ?_)
    have hne_p := hne_add hp_c hr_c hp0 ε hε
    rcases h ε hε with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h1, _, _⟩ <;>
      [exact (hne_p h0).elim; exact h1; exact h1]
  have hpair : ∀ ε : ℝ, 0 < ε →
      (p + C ε * r).IsPosLeadRealRooted ∧ (q + C ε * s).IsPosLeadRealRooted := fun ε hε ↦ by
    have hne_p := hne_add hp_c hr_c hp0 ε hε; have hne_q := hne_add hq_c hs_c hq0 ε hε
    rcases h ε hε with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, h2, _⟩ <;>
      [exact (hne_p h0).elim; exact (hne_q h0).elim; exact ⟨h1, h2⟩]
  have hp_pos := hpos_of_ne hp_c hr_c hp0 fun ε hε ↦ (hpair ε hε).1
  have hq_pos := hpos_of_ne hq_c hs_c hq0 fun ε hε ↦ (hpair ε hε).2
  refine brandenInterlaces_of_im_div_nonpos hp_pos hq_pos fun z hz ↦ ?_
  have hq_ne := aeval_complex_ne_zero_of_splits_of_im_pos hq_pos.ne_zero hq_pos.splits hz
  let φ : ℝ → ℂ := fun ε ↦
    (aeval z p + (ε : ℂ) * aeval z r) / (aeval z q + (ε : ℂ) * aeval z s)
  have hcont : ContinuousAt φ 0 :=
    (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).div
      (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
      (by simp [hq_ne])
  simpa [φ] using le_of_tendsto ((Complex.continuous_im.continuousAt.comp hcont).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa [φ, map_add, map_mul, aeval_C] using
        im_div_nonpos_of_brandenInterlaces (hpair ε hε).1 (hpair ε hε).2 (h ε hε) hz)

private lemma brandenInterlaces_top_of_col {a b c d : ℝ[X]}
    (ha : ∀ k, 0 ≤ a.coeff k) (hb : ∀ k, 0 ≤ b.coeff k)
    (hc : ∀ k, 0 ≤ c.coeff k) (hd : ∀ k, 0 ≤ d.coeff k)
    (hcol : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu →
      ((C lam * X + C mu) * b + d).BrandenInterlaces ((C lam * X + C mu) * a + c)) :
    b.BrandenInterlaces a :=
  brandenInterlaces_of_forall_add_C_mul hb ha hd hc fun ε hε ↦ by
    have h2 := ((hcol 0 ε⁻¹ le_rfl (inv_nonneg.mpr hε.le)).mul_C_left hε).mul_C_right hε
    convert h2 using 1 <;>
      · simp only [C_0, zero_mul, zero_add, mul_add, ← mul_assoc, ← C_mul,
          mul_inv_cancel₀ hε.ne', C_1, one_mul]

private lemma isNonposRealRooted_add_linear_mul_of_brandenInterlaces_or_zero {a b : ℝ[X]}
    (ha_c : ∀ k, 0 ≤ a.coeff k) (hb_c : ∀ k, 0 ≤ b.coeff k) (hba : b.BrandenInterlaces a)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hne : a + (C lam * X + C mu) * b ≠ 0) :
    (a + (C lam * X + C mu) * b).IsNonposRealRooted := by
  rcases hba with ⟨rfl, rfl | ha⟩ | ⟨rfl, hb⟩ | ⟨hb, ha, hba'⟩
  · exact (hne (by simp)).elim
  · simpa using ha.isNonposRealRooted_of_coeff_nonneg ha_c
  · have hlin_ne : C lam * X + C mu ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hlin_np : (C lam * X + C mu).IsNonposRealRooted := by
      rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · simpa using isNonposRealRooted_C_of_pos
          (lt_of_le_of_ne hmu fun h0 ↦ hlin_ne (by simp [← h0]))
      · rw [show C lam * X + C mu = C lam * (X + C (mu / lam)) by
          rw [mul_add, ← C_mul, mul_div_cancel₀ _ hlam_pos.ne']]
        exact isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hlam_pos)
          (isNonposRealRooted_X_add_C_of_nonneg (div_nonneg hmu hlam_pos.le))
    simpa using isNonposRealRooted_mul hlin_np (hb.isNonposRealRooted_of_coeff_nonneg hb_c)
  · exact isNonposRealRooted_add_linear_mul_of_brandenInterlaces
      (hb.isNonposRealRooted_of_coeff_nonneg hb_c) (ha.isNonposRealRooted_of_coeff_nonneg ha_c)
      (brandenInterlaces_of_hasInterlacingRoots hb ha hba') hlam hmu

/-- Column-to-row interlacing duality for $2 \times 2$ polynomial matrices with nonnegative
coefficients: if `(λ X + μ) b + d ≪ (λ X + μ) a + c` for all `λ, μ ≥ 0`, then
`a + (λ X + μ) b ≪ c + (λ X + μ) d` for all `λ, μ ≥ 0`. -/
theorem brandenInterlaces_row_of_col {a b c d : ℝ[X]}
    (ha : ∀ k, 0 ≤ a.coeff k) (hb : ∀ k, 0 ≤ b.coeff k)
    (hc : ∀ k, 0 ≤ c.coeff k) (hd : ∀ k, 0 ≤ d.coeff k)
    (hcol : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu →
      ((C lam * X + C mu) * b + d).BrandenInterlaces ((C lam * X + C mu) * a + c))
    {lam₀ mu₀ : ℝ} (hlam₀ : 0 ≤ lam₀) (hmu₀ : 0 ≤ mu₀) :
    (a + (C lam₀ * X + C mu₀) * b).BrandenInterlaces (c + (C lam₀ * X + C mu₀) * d) := by
  have hdc : d.BrandenInterlaces c := by simpa using hcol 0 0 le_rfl le_rfl
  have hba : b.BrandenInterlaces a := brandenInterlaces_top_of_col ha hb hc hd hcol
  set P := a + (C lam₀ * X + C mu₀) * b; set Q := c + (C lam₀ * X + C mu₀) * d
  by_cases hP0 : P = 0
  · rw [hP0]; by_cases hQ0 : Q = 0
    · rw [hQ0]; exact brandenInterlaces_zero_zero
    · exact brandenInterlaces_zero_left
        (isNonposRealRooted_add_linear_mul_of_brandenInterlaces_or_zero hc hd hdc hlam₀ hmu₀ hQ0).1
  by_cases hQ0 : Q = 0
  · rw [hQ0]; exact brandenInterlaces_zero_right
      (isNonposRealRooted_add_linear_mul_of_brandenInterlaces_or_zero ha hb hba hlam₀ hmu₀ hP0).1
  refine brandenInterlaces_of_splits_linear_mul_add
    (isNonposRealRooted_add_linear_mul_of_brandenInterlaces_or_zero ha hb hba hlam₀ hmu₀ hP0)
    (isNonposRealRooted_add_linear_mul_of_brandenInterlaces_or_zero hc hd hdc hlam₀ hmu₀ hQ0)
    fun lam mu hlam hmu ↦ ?_
  rw [show (C lam * X + C mu) * P + Q =
      ((C lam * X + C mu) * a + c) + (C lam₀ * X + C mu₀) * ((C lam * X + C mu) * b + d) by
    simp only [P, Q]; ring]
  by_cases hsum0 : ((C lam * X + C mu) * a + c) +
      (C lam₀ * X + C mu₀) * ((C lam * X + C mu) * b + d) = 0
  · rw [hsum0]; exact Splits.zero
  · exact (isNonposRealRooted_add_linear_mul_of_brandenInterlaces_or_zero
      (coeff_add_nonneg (coeff_mul_nonneg (coeff_linear_nonneg hlam hmu) ha) hc)
      (coeff_add_nonneg (coeff_mul_nonneg (coeff_linear_nonneg hlam hmu) hb) hd)
      (hcol lam mu hlam hmu) hlam₀ hmu₀ hsum0).splits

private lemma aeval_mul_add_eq_factor {p q f g : ℝ[X]} {z : ℂ} {lam mu : ℝ}
    (hf_ne : aeval z f ≠ 0) (hw : aeval z g / aeval z f = (lam : ℂ) * z + (mu : ℂ)) :
    aeval z (p * f + q * g) = aeval z f * aeval z (p + (C lam * X + C mu) * q) := by
  simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_real_complex]
  rw [← hw]; field_simp [hf_ne]

private lemma isPosLeadRealRooted_mul_add_of_row {p q f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hfg : f.BrandenInterlaces g)
    (hld : 0 < (p * f + q * g).leadingCoeff)
    (hall : ∀ lam mu, 0 ≤ lam → 0 ≤ mu → 0 < lam + mu →
      (p + (C lam * X + C mu) * q).IsPosLeadRealRooted) :
    (p * f + q * g).IsPosLeadRealRooted :=
  ⟨splits_of_aeval_complex_ne_zero (leadingCoeff_ne_zero.mp hld.ne') fun z hz ↦ by
    rcases exists_in_cone_of_brandenInterlaces hf hg hfg hz with ⟨lam, mu, hlam, hmu, hpos, hw⟩
    have hf_ne := aeval_complex_ne_zero_of_splits_of_im_pos hf.ne_zero hf.splits hz
    have hR := hall lam mu hlam hmu hpos
    rw [aeval_mul_add_eq_factor hf_ne hw]
    exact mul_ne_zero hf_ne (aeval_complex_ne_zero_of_splits_of_im_pos hR.ne_zero hR.splits hz),
   hld⟩

/-- Brändén's $2 \times 2$ matrix interlacing preservation (row-interlacing form): if
`a + (λ X + μ) b ≪ c + (λ X + μ) d` with both rows nonzero for all `λ, μ ≥ 0` with `λ + μ > 0`,
`f, g` are nonpositive real-rooted with `f ≪ g`, and both `a f + b g` and `c f + d g` have
positive leading coefficients, then both are positive-leading real-rooted and
`a f + b g ≪ c f + d g`. -/
theorem brandenInterlaces_matrix_mul_of_row {a b c d f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hfg : f.BrandenInterlaces g)
    (hlead₁ : 0 < (a * f + b * g).leadingCoeff) (hlead₂ : 0 < (c * f + d * g).leadingCoeff)
    (hrow : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu → 0 < lam + mu →
      (a + (C lam * X + C mu) * b).BrandenInterlaces (c + (C lam * X + C mu) * d))
    (hrow_ne₁ : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu → 0 < lam + mu → a + (C lam * X + C mu) * b ≠ 0)
    (hrow_ne₂ : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu → 0 < lam + mu → c + (C lam * X + C mu) * d ≠ 0) :
    (a * f + b * g).IsPosLeadRealRooted ∧ (c * f + d * g).IsPosLeadRealRooted ∧
      (a * f + b * g).BrandenInterlaces (c * f + d * g) := by
  have hrow_pos : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu → 0 < lam + mu →
      (a + (C lam * X + C mu) * b).IsPosLeadRealRooted ∧
        (c + (C lam * X + C mu) * d).IsPosLeadRealRooted := fun lam mu hlam hmu hpos ↦ by
    rcases hrow lam mu hlam hmu hpos with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, h2, _⟩ <;>
      [exact (hrow_ne₁ lam mu hlam hmu hpos h0).elim;
       exact (hrow_ne₂ lam mu hlam hmu hpos h0).elim; exact ⟨h1, h2⟩]
  have hF₁ := isPosLeadRealRooted_mul_add_of_row hf hg hfg hlead₁
    fun lam mu hlam hmu hpos ↦ (hrow_pos lam mu hlam hmu hpos).1
  have hF₂ := isPosLeadRealRooted_mul_add_of_row hf hg hfg hlead₂
    fun lam mu hlam hmu hpos ↦ (hrow_pos lam mu hlam hmu hpos).2
  refine ⟨hF₁, hF₂, brandenInterlaces_of_im_div_nonpos hF₁ hF₂ fun z hz ↦ ?_⟩
  rcases exists_in_cone_of_brandenInterlaces hf hg hfg hz with ⟨lam, mu, hlam, hmu, hpos, hw⟩
  have hf_ne := aeval_complex_ne_zero_of_splits_of_im_pos hf.ne_zero hf.splits hz
  rw [aeval_mul_add_eq_factor hf_ne hw, aeval_mul_add_eq_factor hf_ne hw,
    mul_div_mul_left _ _ hf_ne]
  exact im_div_nonpos_of_brandenInterlaces (hrow_pos lam mu hlam hmu hpos).1
    (hrow_pos lam mu hlam hmu hpos).2 (hrow lam mu hlam hmu hpos) hz

private lemma row_ne_zero_of_coeff_nonneg {p q : ℝ[X]}
    (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (hpq : p ≠ 0 ∨ q ≠ 0)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hpos : 0 < lam + mu) :
    p + (C lam * X + C mu) * q ≠ 0 := by
  have hlin_ne : C lam * X + C mu ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun r : ℝ[X] ↦ r.coeff 0) h0
    have h1' := congrArg (fun r : ℝ[X] ↦ r.coeff 1) h0
    simp at h0' h1'; linarith
  exact add_ne_zero_of_coeff_nonneg_of_ne_zero hp
    (coeff_mul_nonneg (coeff_linear_nonneg hlam hmu) hq)
    (hpq.imp id fun hq0 ↦ mul_ne_zero hlin_ne hq0)

private lemma isPosLeadRealRooted_row_mul {p q f g : ℝ[X]}
    (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hqp : q.BrandenInterlaces p) (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted)
    (hfg : f.BrandenInterlaces g) : (p * f + q * g).IsPosLeadRealRooted :=
  isPosLeadRealRooted_mul_add_of_row hf hg hfg
    (leadingCoeff_add_pos_of_coeff_nonneg (coeff_mul_nonneg hp hf.coeff_nonneg)
      (coeff_mul_nonneg hq hg.coeff_nonneg)
      (hpq.imp (fun h ↦ mul_ne_zero h hf.ne_zero) (fun h ↦ mul_ne_zero h hg.ne_zero)))
    fun _ _ hlam hmu hpos ↦
      (isNonposRealRooted_add_linear_mul_of_brandenInterlaces_or_zero hp hq hqp hlam hmu
        (row_ne_zero_of_coeff_nonneg hp hq hpq hlam hmu hpos)).1

/-- Brändén's $2 \times 2$ matrix interlacing preservation theorem: let
$M = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ be a matrix of polynomials with nonnegative
coefficients and nonzero rows such that $(\lambda X + \mu) b + d \ll (\lambda X + \mu) a + c$ for
all $\lambda, \mu \ge 0$. Then for every pair of nonpositive real-rooted polynomials $f \ll g$,
both $a f + b g$ and $c f + d g$ are nonpositive real-rooted and $a f + b g \ll c f + d g$. -/
theorem brandenInterlaces_matrix_mul {a b c d f g : ℝ[X]}
    (ha : ∀ k, 0 ≤ a.coeff k) (hb : ∀ k, 0 ≤ b.coeff k)
    (hc : ∀ k, 0 ≤ c.coeff k) (hd : ∀ k, 0 ≤ d.coeff k)
    (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0)
    (hcol : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu →
      ((C lam * X + C mu) * b + d).BrandenInterlaces ((C lam * X + C mu) * a + c))
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hfg : f.BrandenInterlaces g) :
    (a * f + b * g).IsNonposRealRooted ∧ (c * f + d * g).IsNonposRealRooted ∧
      (a * f + b * g).BrandenInterlaces (c * f + d * g) := by
  have hlead₁ := leadingCoeff_add_pos_of_coeff_nonneg (coeff_mul_nonneg ha hf.coeff_nonneg)
    (coeff_mul_nonneg hb hg.coeff_nonneg)
    (hab.imp (fun h ↦ mul_ne_zero h hf.ne_zero) (fun h ↦ mul_ne_zero h hg.ne_zero))
  have hlead₂ := leadingCoeff_add_pos_of_coeff_nonneg (coeff_mul_nonneg hc hf.coeff_nonneg)
    (coeff_mul_nonneg hd hg.coeff_nonneg)
    (hcd.imp (fun h ↦ mul_ne_zero h hf.ne_zero) (fun h ↦ mul_ne_zero h hg.ne_zero))
  rcases brandenInterlaces_matrix_mul_of_row hf hg hfg hlead₁ hlead₂
      (fun _ _ hlam hmu _ ↦ brandenInterlaces_row_of_col ha hb hc hd hcol hlam hmu)
      (fun _ _ hlam hmu hpos ↦ row_ne_zero_of_coeff_nonneg ha hb hab hlam hmu hpos)
      (fun _ _ hlam hmu hpos ↦ row_ne_zero_of_coeff_nonneg hc hd hcd hlam hmu hpos) with
    ⟨hF₁, hF₂, hbi⟩
  exact ⟨hF₁.isNonposRealRooted_of_coeff_nonneg
      (coeff_add_nonneg (coeff_mul_nonneg ha hf.coeff_nonneg)
        (coeff_mul_nonneg hb hg.coeff_nonneg)),
    hF₂.isNonposRealRooted_of_coeff_nonneg
      (coeff_add_nonneg (coeff_mul_nonneg hc hf.coeff_nonneg)
        (coeff_mul_nonneg hd hg.coeff_nonneg)),
    hbi⟩

/-- Single-conclusion projection: `(a * f + b * g).IsNonposRealRooted`. -/
theorem brandenInterlaces_matrix_mul_fst {a b c d f g : ℝ[X]}
    (ha : ∀ k, 0 ≤ a.coeff k) (hb : ∀ k, 0 ≤ b.coeff k)
    (hc : ∀ k, 0 ≤ c.coeff k) (hd : ∀ k, 0 ≤ d.coeff k)
    (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0)
    (hcol : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu →
      ((C lam * X + C mu) * b + d).BrandenInterlaces ((C lam * X + C mu) * a + c))
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hfg : f.BrandenInterlaces g) :
    (a * f + b * g).IsNonposRealRooted :=
  (brandenInterlaces_matrix_mul ha hb hc hd hab hcd hcol hf hg hfg).1

/-- Single-conclusion projection: `(c * f + d * g).IsNonposRealRooted`. -/
theorem brandenInterlaces_matrix_mul_snd {a b c d f g : ℝ[X]}
    (ha : ∀ k, 0 ≤ a.coeff k) (hb : ∀ k, 0 ≤ b.coeff k)
    (hc : ∀ k, 0 ≤ c.coeff k) (hd : ∀ k, 0 ≤ d.coeff k)
    (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0)
    (hcol : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu →
      ((C lam * X + C mu) * b + d).BrandenInterlaces ((C lam * X + C mu) * a + c))
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hfg : f.BrandenInterlaces g) :
    (c * f + d * g).IsNonposRealRooted :=
  (brandenInterlaces_matrix_mul ha hb hc hd hab hcd hcol hf hg hfg).2.1

/-- Single-conclusion projection: `a * f + b * g ≪ c * f + d * g` (allowing zero rows). -/
theorem brandenInterlaces_matrix_mul_interlaces {a b c d f g : ℝ[X]}
    (ha : ∀ k, 0 ≤ a.coeff k) (hb : ∀ k, 0 ≤ b.coeff k)
    (hc : ∀ k, 0 ≤ c.coeff k) (hd : ∀ k, 0 ≤ d.coeff k)
    (hcol : ∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu →
      ((C lam * X + C mu) * b + d).BrandenInterlaces ((C lam * X + C mu) * a + c))
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) (hfg : f.BrandenInterlaces g) :
    (a * f + b * g).BrandenInterlaces (c * f + d * g) := by
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · by_cases hcd : c ≠ 0 ∨ d ≠ 0
    · exact (brandenInterlaces_matrix_mul ha hb hc hd hab hcd hcol hf hg hfg).2.2
    · push Not at hcd; rcases hcd with ⟨rfl, rfl⟩
      simpa using brandenInterlaces_zero_right
        (isPosLeadRealRooted_row_mul ha hb hab (brandenInterlaces_top_of_col ha hb hc hd hcol)
          hf hg hfg)
  · push Not at hab; rcases hab with ⟨rfl, rfl⟩
    by_cases hcd : c ≠ 0 ∨ d ≠ 0
    · simpa using brandenInterlaces_zero_left
        (isPosLeadRealRooted_row_mul hc hd hcd (by simpa using hcol 0 0 le_rfl le_rfl) hf hg hfg)
    · push Not at hcd; rcases hcd with ⟨rfl, rfl⟩
      rw [zero_mul, zero_mul, add_zero]; exact brandenInterlaces_zero_zero

end BrandenMatrix

end Polynomial
