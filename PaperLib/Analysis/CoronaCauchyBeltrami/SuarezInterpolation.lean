module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Peter Jones Explicit Carleson Interpolation on $H^\infty_b(B(0, 1))$

This module proves the Carleson–Jones explicit bounded holomorphic interpolation theorem on the
unit disc $B(0, 1) \subset \mathbb{C}$ under standard Lean axioms, using Peter Jones's (1983)
constructive
formula: for every uniformly separated sequence $z : \mathbb{N} \to B(0, 1)$ with separation
constant $\delta > 0$ and every bounded target sequence $w : \mathbb{N} \to \mathbb{C}$
($\|w_k\| \le M$), there exists $h \in H^\infty_b(B(0, 1))$ with $h(z_k) = w_k$ for all $k$ and
$\|h\| \le \frac{2 e^2}{\delta^5} M$.

It also proves the finite-set Peter Jones formula and the unified arbitrary-set form
`Complex.exists_hInfty_apply_eq_of_finset_prod_ge` via Montel's theorem.

## Main declarations

- `Complex.jonesTailOrder`, `Complex.jonesPhaseSum`, `Complex.jonesInterpTerm`,
  `Complex.jonesInterpMap`, `Complex.puncturedBlaschkeMap`
- `Complex.exists_hInfty_apply_eq_of_isUniformlySeparatedSeq`
- `Complex.exists_hInfty_apply_eq_of_finset_separated`
- `Complex.exists_hInfty_apply_eq_of_finset_prod_ge`
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

section PeterJonesInterpolation

/-- Total linear order on $\mathbb{N}$ sorting indices by increasing modulus $\|z_k\|$, with
ties broken by the natural order on $\mathbb{N}$. -/
def jonesTailOrder (z : ℕ → ℂ) (k j : ℕ) : Prop :=
  ‖z k‖ < ‖z j‖ ∨ (‖z k‖ = ‖z j‖ ∧ k ≤ j)

/-- Explicit propositional formula for `Complex.jonesTailOrder`. -/
theorem jonesTailOrder_def (z : ℕ → ℂ) (k j : ℕ) :
    jonesTailOrder z k j = (‖z k‖ < ‖z j‖ ∨ (‖z k‖ = ‖z j‖ ∧ k ≤ j)) := rfl

/-- Reflexivity of `Complex.jonesTailOrder`. -/
@[simp]
theorem jonesTailOrder_refl (z : ℕ → ℂ) (k : ℕ) : jonesTailOrder z k k :=
  Or.inr ⟨rfl, le_rfl⟩

private lemma jonesTailOrder_norm_le {z : ℕ → ℂ} {k j : ℕ} (h : jonesTailOrder z k j) :
    ‖z k‖ ≤ ‖z j‖ := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private lemma jonesTailOrder_trans {z : ℕ → ℂ} {a b c : ℕ}
    (hab : jonesTailOrder z a b) (hbc : jonesTailOrder z b c) : jonesTailOrder z a c := by
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_eq e2)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩

private lemma jonesTailOrder_antisymm {z : ℕ → ℂ} {a b : ℕ}
    (hab : jonesTailOrder z a b) (hba : jonesTailOrder z b a) : a = b := by
  rcases hab with h1 | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd h1 (by linarith)
  · exact absurd h2 (by linarith)
  · exact le_antisymm l1 l2

private lemma jonesTailOrder_total (z : ℕ → ℂ) (a b : ℕ) :
    jonesTailOrder z a b ∨ jonesTailOrder z b a := by
  rcases lt_trichotomy ‖z a‖ ‖z b‖ with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total a b with hab | hba
    · exact Or.inl (Or.inr ⟨heq, hab⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
  · exact Or.inr (Or.inl hgt)

/-- The Herglotz kernel term $\frac{1 + \bar{a} w}{1 - \bar{a} w} (1 - \|a\|)$ appearing in
Peter Jones's interpolation exponent. -/
noncomputable def jonesKernelTerm (a w : ℂ) : ℂ :=
  ((1 + starRingEnd ℂ a * w) / (1 - starRingEnd ℂ a * w)) * ((1 - ‖a‖ : ℝ) : ℂ)

/-- Explicit formula for `Complex.jonesKernelTerm`. -/
@[simp]
theorem jonesKernelTerm_def (a w : ℂ) :
    jonesKernelTerm a w =
      ((1 + starRingEnd ℂ a * w) / (1 - starRingEnd ℂ a * w)) *
        ((1 - ‖a‖ : ℝ) : ℂ) := rfl

private lemma re_one_add_div_one_sub (u : ℂ) :
    ((1 + u) / (1 - u)).re = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, ← mul_assoc,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h1 : ((1 + u) * starRingEnd ℂ (1 - u)).re = 1 - ‖u‖ ^ 2 := by
    have hexp : (1 + u) * starRingEnd ℂ (1 - u) =
        1 - u * starRingEnd ℂ u + (u - starRingEnd ℂ u) := by
      simp only [map_sub, map_one]; ring
    rw [hexp, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.sub_re, Complex.conj_re,
      sub_self, add_zero]
  rw [h1, div_eq_mul_inv]

private lemma re_jonesKernelTerm {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    (jonesKernelTerm a w).re =
      ((1 - ‖a‖ ^ 2 * ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ a * w‖ ^ 2) * (1 - ‖a‖) := by
  have _ := ha; have _ := hw
  rw [jonesKernelTerm_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, re_one_add_div_one_sub _, norm_mul, norm_conj, mul_pow]

private lemma re_jonesKernelTerm_nonneg {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    0 ≤ (jonesKernelTerm a w).re := by
  rw [re_jonesKernelTerm ha hw]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg a) ha.le
  have hw2 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw.le
  have h1 : ‖a‖ ^ 2 * ‖w‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖w‖]
  exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (sub_nonneg.mpr ha.le)

private lemma norm_jonesKernelTerm_le {a w : ℂ} {r : ℝ} (ha : ‖a‖ < 1) (hr1 : r < 1)
    (hw : ‖w‖ ≤ r) :
    ‖jonesKernelTerm a w‖ ≤ (2 / (1 - r)) * (1 - ‖a‖) := by
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hw
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (hw.trans_lt hr1).le ha
  have hden_ge : 1 - r ≤ ‖1 - starRingEnd ℂ a * w‖ := by
    have htri := norm_sub_le (1 - starRingEnd ℂ a * w) (-(starRingEnd ℂ a * w))
    rw [show (1 - starRingEnd ℂ a * w) - (-(starRingEnd ℂ a * w)) = 1 by ring,
      norm_one, norm_neg, norm_mul, norm_conj] at htri
    linarith [mul_le_mul ha.le hw (norm_nonneg w) zero_le_one]
  have hnum_le : ‖1 + starRingEnd ℂ a * w‖ ≤ 2 :=
    (norm_add_le 1 _).trans (by
      rw [norm_one, norm_mul, norm_conj]
      linarith [mul_le_mul ha.le (hw.trans hr1.le) (norm_nonneg w) zero_le_one])
  rw [jonesKernelTerm_def, norm_mul, norm_div, Complex.norm_of_nonneg (sub_nonneg.mpr ha.le)]
  calc (‖1 + starRingEnd ℂ a * w‖ / ‖1 - starRingEnd ℂ a * w‖) * (1 - ‖a‖)
      ≤ (2 / (1 - r)) * (1 - ‖a‖) :=
        mul_le_mul_of_nonneg_right
          (div_le_div₀ (by norm_num) hnum_le h1r hden_ge) (sub_nonneg.mpr ha.le)

/-- Tail Herglotz sum $\Phi_k(w) := \sum_{j : k \preceq j} \frac{1 + \bar{z}_j w}{1 - \bar{z}_j w}
(1 - \|z_j\|)$ in Peter Jones's interpolation formula. -/
noncomputable def jonesPhaseSum (z : ℕ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  ∑' j : {j : ℕ // jonesTailOrder z k j}, jonesKernelTerm (z j.val) w

/-- Explicit formula for `Complex.jonesPhaseSum`. -/
theorem jonesPhaseSum_def (z : ℕ → ℂ) (k : ℕ) (w : ℂ) :
    jonesPhaseSum z k w =
      ∑' j : {j : ℕ // jonesTailOrder z k j}, jonesKernelTerm (z j.val) w := rfl

private lemma summable_jonesKernelTerm_sub {z : ℕ → ℂ} (hz : IsBlaschkeSeq z)
    (k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Summable (fun j : {j : ℕ // jonesTailOrder z k j} ↦ jonesKernelTerm (z j.val) w) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  refine Summable.of_norm_bounded (g := fun j : {j : ℕ // jonesTailOrder z k j} ↦
      (2 / (1 - ‖w‖)) * (1 - ‖z j.val‖)) ?_ fun j ↦ ?_
  · exact (hz.2.subtype _).mul_left (2 / (1 - ‖w‖))
  · exact norm_jonesKernelTerm_le (mem_ball_zero_iff.mp (hz.1 j.val)) hw_lt le_rfl

private lemma re_jonesPhaseSum {z : ℕ → ℂ} (hz : IsBlaschkeSeq z)
    (k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (jonesPhaseSum z k w).re =
      ∑' j : {j : ℕ // jonesTailOrder z k j}, (jonesKernelTerm (z j.val) w).re := by
  rw [jonesPhaseSum_def]
  exact Complex.re_tsum (summable_jonesKernelTerm_sub hz k hw)

private lemma differentiableOn_jonesPhaseSum {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) (k : ℕ) :
    DifferentiableOn ℂ (jonesPhaseSum z k) (ball (0 : ℂ) 1) := by
  have hloc : HasSumLocallyUniformlyOn
      (fun (j : {j : ℕ // jonesTailOrder z k j}) w ↦ jonesKernelTerm (z j.val) w)
      (jonesPhaseSum z k) (ball (0 : ℂ) 1) := by
    refine hasSumLocallyUniformlyOn_of_forall_compact isOpen_ball fun K hK_sub hK_comp ↦ ?_
    by_cases hKe : K = ∅
    · rw [hKe]
      exact HasSumUniformlyOn.of_norm_le_summable (u := fun _ ↦ (0 : ℝ)) summable_zero
        (fun _ _ hx ↦ False.elim hx)
    · obtain ⟨w₀, hw₀, hmax⟩ :=
        hK_comp.exists_isMaxOn (Set.ne_empty_iff_nonempty.mp hKe) continuous_norm.continuousOn
      have hr1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK_sub hw₀)
      refine HasSumUniformlyOn.of_norm_le_summable
        (u := fun j : {j : ℕ // jonesTailOrder z k j} ↦
          (2 / (1 - ‖w₀‖)) * (1 - ‖z j.val‖)) ?_ ?_
      · exact (hz.2.subtype _).mul_left (2 / (1 - ‖w₀‖))
      · intro j w hwK
        exact norm_jonesKernelTerm_le (mem_ball_zero_iff.mp (hz.1 j.val)) hr1 (hmax hwK)
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
  refine TendstoLocallyUniformlyOn.differentiableOn hloc
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun j _ ↦ ?_) isOpen_ball
  exact (((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)).div
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
    fun w hw ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw (hz.1 j.val)).mul
    (differentiableOn_const _)

private lemma re_jonesPhaseSum_self_le {z : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz_ball : ∀ k, z k ∈ ball (0 : ℂ) 1) (hz_bl : IsBlaschkeSeq z)
    (hsep : ∀ k : ℕ,
      (Multipliable fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k))
    (k : ℕ) :
    (jonesPhaseSum z k (z k)).re ≤ 2 + 4 * Real.log (δ⁻¹) := by
  have hk_lt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_ball k)
  rw [re_jonesPhaseSum hz_bl k (hz_ball k)]
  have hsum_re : Summable (fun j : {j : ℕ // jonesTailOrder z k j} ↦
      (jonesKernelTerm (z j.val) (z k)).re) :=
    ((hz_bl.2.subtype _).mul_left (2 / (1 - ‖z k‖))).of_nonneg_of_le
      (fun j ↦ re_jonesKernelTerm_nonneg (mem_ball_zero_iff.mp (hz_ball j.val)) hk_lt)
      (fun j ↦ (Complex.re_le_norm _).trans
        (norm_jonesKernelTerm_le (mem_ball_zero_iff.mp (hz_ball j.val)) hk_lt le_rfl))
  refine hsum_re.tsum_le_of_sum_le fun s ↦ ?_
  classical
  have hterm_ne : ∀ j : {j : ℕ // jonesTailOrder z k j}, j.val ≠ k →
      (jonesKernelTerm (z j.val) (z k)).re ≤
        4 * (-Real.log (TauCeti.pseudoHyperbolicExpr (z j.val) (z k))) := by
    intro j hne
    have hj_lt : ‖z j.val‖ < 1 := mem_ball_zero_iff.mp (hz_ball j.val)
    have hkj : ‖z k‖ ≤ ‖z j.val‖ := jonesTailOrder_norm_le j.property
    rw [re_jonesKernelTerm hj_lt hk_lt]
    have h1 : 1 - ‖z j.val‖ ^ 2 * ‖z k‖ ^ 2 ≤ 2 * (1 - ‖z k‖ ^ 2) := by
      have hsq : ‖z k‖ ^ 2 ≤ ‖z j.val‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hkj
      have hj1 : ‖z j.val‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj_lt.le
      nlinarith
    have h2 : 1 - ‖z j.val‖ ≤ 1 - ‖z j.val‖ ^ 2 := by nlinarith [norm_nonneg (z j.val)]
    have hden_pos :=
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hk_lt.le hj_lt
    have hnum_le :
        ((1 - ‖z j.val‖ ^ 2 * ‖z k‖ ^ 2) / ‖1 - starRingEnd ℂ (z j.val) * z k‖ ^ 2) *
          (1 - ‖z j.val‖) ≤ 2 * (1 - TauCeti.pseudoHyperbolicExpr (z j.val) (z k) ^ 2) := by
      have hph_sq : 1 - TauCeti.pseudoHyperbolicExpr (z j.val) (z k) ^ 2 =
          ((1 - ‖z j.val‖ ^ 2) * (1 - ‖z k‖ ^ 2)) /
            ‖1 - starRingEnd ℂ (z j.val) * z k‖ ^ 2 := by
        have hconj_eq :
            ‖1 - starRingEnd ℂ (z k) * z j.val‖ = ‖1 - starRingEnd ℂ (z j.val) * z k‖ := by
          rw [← Complex.norm_conj (1 - starRingEnd ℂ (z k) * z j.val)]
          simp [mul_comm]
        rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, hconj_eq, div_pow,
          one_sub_div (pow_ne_zero 2 hden_pos.ne')]
        have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z k) (z j.val)
        rw [norm_sub_rev (z j.val) (z k), mul_comm (1 - ‖z j.val‖ ^ 2), hid]
      rw [hph_sq, mul_div_assoc', div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right (pow_pos hden_pos 2)]
      have h1k_pos : 0 ≤ 1 - ‖z k‖ ^ 2 := by nlinarith
      have h1j_nonneg : 0 ≤ 1 - ‖z j.val‖ := sub_nonneg.mpr hj_lt.le
      calc (1 - ‖z j.val‖ ^ 2 * ‖z k‖ ^ 2) * (1 - ‖z j.val‖)
          ≤ (2 * (1 - ‖z k‖ ^ 2)) * (1 - ‖z j.val‖ ^ 2) :=
            mul_le_mul h1 h2 h1j_nonneg (by linarith)
        _ = 2 * ((1 - ‖z j.val‖ ^ 2) * (1 - ‖z k‖ ^ 2)) := by ring
    have hr_pos : 0 < TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
      rcases (hsep k) with ⟨hm, hge⟩
      have hne0 : TauCeti.pseudoHyperbolicExpr (z j.val) (z k) ≠ 0 := fun h0 ↦ by
        have hzero :
            (∏' i : {i : ℕ // i ≠ k}, TauCeti.pseudoHyperbolicExpr (z i.val) (z k)) = 0 :=
          tprod_of_exists_eq_zero ⟨⟨j.val, hne⟩, h0⟩
        linarith
      exact lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hne0.symm
    have hlog : 1 - TauCeti.pseudoHyperbolicExpr (z j.val) (z k) ^ 2 ≤
        2 * (-Real.log (TauCeti.pseudoHyperbolicExpr (z j.val) (z k))) := by
      have hsq_pos : 0 < TauCeti.pseudoHyperbolicExpr (z j.val) (z k) ^ 2 := pow_pos hr_pos 2
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    linarith
  have hterm_eq : (jonesKernelTerm (z k) (z k)).re ≤ 2 := by
    rw [re_jonesKernelTerm hk_lt hk_lt, Complex.conj_mul', ← Complex.ofReal_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (by nlinarith [norm_nonneg (z k)])]
    have h1k : 0 < 1 - ‖z k‖ ^ 2 := by nlinarith [norm_nonneg (z k)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos h1k 2)]
    have hnk : 0 ≤ ‖z k‖ := norm_nonneg _
    nlinarith [sq_nonneg (1 - ‖z k‖), sq_nonneg ‖z k‖]
  let s_ne := s.filter (fun j : {j : ℕ // jonesTailOrder z k j} ↦ j.val ≠ k)
  let s_eq := s.filter (fun j : {j : ℕ // jonesTailOrder z k j} ↦ ¬ j.val ≠ k)
  rw [← Finset.sum_filter_add_sum_filter_not s
    (fun j : {j : ℕ // jonesTailOrder z k j} ↦ j.val ≠ k)]
  have hsum_eq : ∑ j ∈ s_eq, (jonesKernelTerm (z j.val) (z k)).re ≤ 2 := by
    have hsub : s_eq ⊆ {⟨k, jonesTailOrder_refl z k⟩} := by
      intro j hj; simp only [s_eq, Finset.mem_filter, not_not] at hj
      exact Finset.mem_singleton.mpr (Subtype.ext hj.2)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
      re_jonesKernelTerm_nonneg (mem_ball_zero_iff.mp (hz_ball j.val)) hk_lt).trans ?_
    simpa using hterm_eq
  have hsum_ne : ∑ j ∈ s_ne, (jonesKernelTerm (z j.val) (z k)).re ≤ 4 * Real.log (δ⁻¹) := by
    have hle1 : ∑ j ∈ s_ne, (jonesKernelTerm (z j.val) (z k)).re ≤
        4 * ∑ j ∈ s_ne, (-Real.log (TauCeti.pseudoHyperbolicExpr (z j.val) (z k))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ hterm_ne j (Finset.mem_filter.mp hj).2
    let t : Finset {j : ℕ // j ≠ k} :=
      s_ne.attach.image fun j ↦
        ⟨j.val.val, (Finset.mem_filter.mp (show j.val ∈ s.filter _ from j.property)).2⟩
    have hprod_ge : δ ≤ ∏ i ∈ t, TauCeti.pseudoHyperbolicExpr (z i.val) (z k) := by
      obtain ⟨hm, hge⟩ := hsep k
      refine hge.trans (le_of_tendsto hm.hasProd ?_)
      filter_upwards [Filter.eventually_ge_atTop t] with u htu
      exact Finset.prod_le_prod_of_subset_of_le_one₀ htu
        (fun i _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun i _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
          (mem_ball_zero_iff.mp (hz_ball i.val)) hk_lt).le)
    have hprod_pos : ∀ i ∈ t, 0 < TauCeti.pseudoHyperbolicExpr (z i.val) (z k) := fun i hi ↦ by
      have hne0 : TauCeti.pseudoHyperbolicExpr (z i.val) (z k) ≠ 0 := fun h0 ↦ by
        have hzero : ∏ j ∈ t, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) = 0 :=
          Finset.prod_eq_zero hi h0
        linarith
      exact lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hne0.symm
    have hsum_eq_t : ∑ j ∈ s_ne, (-Real.log (TauCeti.pseudoHyperbolicExpr (z j.val) (z k))) =
        -Real.log (∏ i ∈ t, TauCeti.pseudoHyperbolicExpr (z i.val) (z k)) := by
      rw [Real.log_prod (fun i hi ↦ (hprod_pos i hi).ne'), ← Finset.sum_neg_distrib]
      have hinj : Set.InjOn (fun j : {x // x ∈ s_ne} ↦
          (⟨j.val.val, (Finset.mem_filter.mp (show j.val ∈ s.filter _ from j.property)).2⟩ :
            {j : ℕ // j ≠ k})) s_ne.attach := by
        intro a _ b _ hab
        exact Subtype.ext (Subtype.ext (congrArg (fun p : {j : ℕ // j ≠ k} ↦ p.val) hab))
      rw [Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
      exact (Finset.sum_attach s_ne
        (fun j ↦ -Real.log (TauCeti.pseudoHyperbolicExpr (z j.val) (z k)))).symm
    have hlog_le : -Real.log (∏ i ∈ t, TauCeti.pseudoHyperbolicExpr (z i.val) (z k)) ≤
        Real.log (δ⁻¹) := by
      rw [Real.log_inv]; linarith [Real.log_le_log hδ hprod_ge]
    linarith
  linarith

private lemma real_mul_exp_neg_le_one_sub_exp_neg (x : ℝ) :
    x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  linarith

private lemma finset_sum_jones_telescope {z : ℕ → ℂ} {c : ℕ → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hcsum : Summable c) (s : Finset ℕ) :
    ∑ k ∈ s, c k * Real.exp (-(∑' j : {j : ℕ // jonesTailOrder z k j}, c j.val)) ≤ 1 := by
  classical
  let S : ℕ → ℝ := fun k ↦ ∑' j : {j : ℕ // jonesTailOrder z k j}, c j.val
  change ∑ k ∈ s, c k * Real.exp (-S k) ≤ 1
  have hS_step : ∀ a b : ℕ, jonesTailOrder z a b → a ≠ b → c a + S b ≤ S a := by
    intro a b hab hne
    have hsum_a : Summable (fun j : {j : ℕ // jonesTailOrder z a j} ↦ c j.val) := hcsum.subtype _
    have hsum_b : Summable (fun j : {j : ℕ // jonesTailOrder z b j} ↦ c j.val) := hcsum.subtype _
    have h_ind : ∀ u : Finset {j : ℕ // jonesTailOrder z b j},
        c a + ∑ j ∈ u, c j.val ≤ S a := by
      intro u
      let u' : Finset {j : ℕ // jonesTailOrder z a j} :=
        u.image fun j ↦ ⟨j.val, jonesTailOrder_trans hab j.property⟩
      have ha_not :
          (⟨a, jonesTailOrder_refl z a⟩ : {j : ℕ // jonesTailOrder z a j}) ∉ u' := by
        simp only [u', Finset.mem_image, Subtype.mk.injEq, not_exists, not_and]
        intro j _ hja
        exact hne (jonesTailOrder_antisymm hab (hja ▸ j.property))
      have hinj : Set.InjOn (fun j : {j : ℕ // jonesTailOrder z b j} ↦
          (⟨j.val, jonesTailOrder_trans hab j.property⟩ : {j : ℕ // jonesTailOrder z a j})) u :=
        fun _ _ _ _ hxy ↦
          Subtype.ext (congrArg (fun p : {j : ℕ // jonesTailOrder z a j} ↦ p.val) hxy)
      have heq : ∑ j ∈ u', c j.val = ∑ j ∈ u, c j.val :=
        Finset.sum_image fun x hx y hy hxy ↦ hinj hx hy hxy
      calc c a + ∑ j ∈ u, c j.val
          = ∑ j ∈ insert ⟨a, jonesTailOrder_refl z a⟩ u', c j.val := by
            rw [Finset.sum_insert ha_not, heq]
        _ ≤ S a := hsum_a.sum_le_tsum _ fun j _ ↦ hc0 j.val
    exact le_of_tendsto (tendsto_const_nhds.add hsum_b.hasSum) (Eventually.of_forall h_ind)
  have hS_self : ∀ a : ℕ, c a ≤ S a := fun a ↦ by
    have h1 := (hcsum.subtype (fun j ↦ jonesTailOrder z a j)).sum_le_tsum
      ({⟨a, jonesTailOrder_refl z a⟩} : Finset _) (fun j _ ↦ hc0 j.val)
    simpa [S] using h1
  have hstrong : ∀ n : ℕ, ∀ t : Finset ℕ, t.card = n →
      (t = ∅ ∨ ∃ m ∈ t, (∀ k ∈ t, jonesTailOrder z m k) ∧
        ∑ k ∈ t, c k * Real.exp (-S k) ≤ 1 - Real.exp (-S m)) := by
    intro n
    induction n with
    | zero =>
      intro t ht; exact Or.inl (Finset.card_eq_zero.mp ht)
    | succ n ih =>
      intro t ht
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      -- Find the minimum element of `t` under `jonesTailOrder z`
      have hex_min : ∃ m ∈ t, ∀ k ∈ t, jonesTailOrder z m k := by
        clear ih ht
        induction t using Finset.induction_on with
        | empty => exact absurd hne Finset.not_nonempty_empty
        | insert a u ha ihu =>
          rcases u.eq_empty_or_nonempty with rfl | hu
          · exact ⟨a, Finset.mem_singleton_self a, fun k hk ↦ by
              rw [Finset.mem_singleton.mp hk]; exact jonesTailOrder_refl z a⟩
          · obtain ⟨m, hm, hmin⟩ := ihu hu
            rcases jonesTailOrder_total z a m with ham | hma
            · refine ⟨a, Finset.mem_insert_self a u, fun k hk ↦ ?_⟩
              rcases Finset.mem_insert.mp hk with rfl | hku
              · exact jonesTailOrder_refl z k
              · exact jonesTailOrder_trans ham (hmin k hku)
            · refine ⟨m, Finset.mem_insert_of_mem hm, fun k hk ↦ ?_⟩
              rcases Finset.mem_insert.mp hk with rfl | hku
              · exact hma
              · exact hmin k hku
      obtain ⟨m, hm, hmin⟩ := hex_min
      right; refine ⟨m, hm, hmin, ?_⟩
      let t' := t.erase m
      have ht'_card : t'.card = n := by rw [Finset.card_erase_of_mem hm, ht]; omega
      rw [← Finset.add_sum_erase t _ hm]
      rcases ih t' ht'_card with ht'_empty | ⟨m', hm', _, hsum'⟩
      · simp only [t'] at ht'_empty
        rw [ht'_empty, Finset.sum_empty, add_zero]
        have hcm : c m ≤ S m := hS_self m
        have hstep1 := real_mul_exp_neg_le_one_sub_exp_neg (c m)
        have hstep2 : Real.exp (-S m) ≤ Real.exp (-c m) :=
          Real.exp_le_exp.mpr (neg_le_neg hcm)
        calc c m * Real.exp (-S m)
            ≤ c m * Real.exp (-c m) := mul_le_mul_of_nonneg_left hstep2 (hc0 m)
          _ ≤ 1 - Real.exp (-c m) := hstep1
          _ ≤ 1 - Real.exp (-S m) := by linarith
      · have hm'_mem : m' ∈ t := Finset.mem_of_mem_erase hm'
        have hm_ne : m ≠ m' := (Finset.ne_of_mem_erase hm').symm
        have hstep : c m + S m' ≤ S m := hS_step m m' (hmin m' hm'_mem) hm_ne
        have hexp_le : Real.exp (-S m) ≤ Real.exp (-c m) * Real.exp (-S m') := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have h1 : c m * Real.exp (-S m) ≤ Real.exp (-S m') - Real.exp (-S m) := by
          calc c m * Real.exp (-S m)
              ≤ c m * (Real.exp (-c m) * Real.exp (-S m')) :=
                mul_le_mul_of_nonneg_left hexp_le (hc0 m)
            _ = (c m * Real.exp (-c m)) * Real.exp (-S m') := by ring
            _ ≤ (1 - Real.exp (-c m)) * Real.exp (-S m') :=
                mul_le_mul_of_nonneg_right (real_mul_exp_neg_le_one_sub_exp_neg (c m))
                  (Real.exp_pos _).le
            _ = Real.exp (-S m') - Real.exp (-c m) * Real.exp (-S m') := by ring
            _ ≤ Real.exp (-S m') - Real.exp (-S m) := by linarith
        linarith
  rcases hstrong s.card s rfl with rfl | ⟨m, _, _, hle⟩
  · simp
  · linarith [Real.exp_pos (-S m)]

/-- Punctured Blaschke product $B_k(w) := \prod_{j \ne k} b_{z_j}^{\mathrm{norm}}(w)$ omitting
the $k$-th factor. -/
noncomputable def puncturedBlaschkeMap (z : ℕ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  blaschkeSeqMap (1 : Circle) (fun j : {j : ℕ // j ≠ k} ↦ z j.val) w

/-- Explicit formula for `Complex.puncturedBlaschkeMap`. -/
theorem puncturedBlaschkeMap_def (z : ℕ → ℂ) (k : ℕ) (w : ℂ) :
    puncturedBlaschkeMap z k w =
      blaschkeSeqMap (1 : Circle) (fun j : {j : ℕ // j ≠ k} ↦ z j.val) w := rfl

private lemma isBlaschkeSeq_punctured {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) (k : ℕ) :
    IsBlaschkeSeq (fun j : {j : ℕ // j ≠ k} ↦ z j.val) :=
  ⟨fun j ↦ hz.1 j.val, hz.2.subtype _⟩

private lemma norm_puncturedBlaschkeMap_self {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) (k : ℕ)
    (hm : Multipliable fun j : {j : ℕ // j ≠ k} ↦
      TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) :
    ‖puncturedBlaschkeMap z k (z k)‖ =
      ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
  rw [puncturedBlaschkeMap_def, blaschkeSeqMap_def, norm_mul, Circle.norm_coe, one_mul]
  have hbm : Multipliable
      (fun j : {j : ℕ // j ≠ k} ↦ normalizedBlaschkeFactor (z j.val) (z k)) := by
    have hbl := isBlaschkeSeq_punctured hz k
    have hsum : Summable (fun j : {j : ℕ // j ≠ k} ↦
        ‖normalizedBlaschkeFactor (z j.val) (z k) - 1‖) := by
      refine (hbl.2.mul_left ((1 + ‖z k‖) / (1 - ‖z k‖))).of_norm_bounded_eventually ?_
      filter_upwards [hbl.2.tendsto_cofinite_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
      have hj0 : z j.val ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hj; linarith
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hzk_lt := mem_ball_zero_iff.mp (hz.1 k)
      have hzj_lt := mem_ball_zero_iff.mp (hz.1 j.val)
      have hden_pos :=
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hzk_lt.le hzj_lt
      have hden_ge : 1 - ‖z k‖ ≤ ‖1 - starRingEnd ℂ (z j.val) * z k‖ := by
        have htri :=
          norm_sub_le (1 - starRingEnd ℂ (z j.val) * z k) (-(starRingEnd ℂ (z j.val) * z k))
        rw [show (1 - starRingEnd ℂ (z j.val) * z k) - (-(starRingEnd ℂ (z j.val) * z k)) = 1
              by ring, norm_one, norm_neg, norm_mul, norm_conj] at htri
        linarith [mul_le_mul hzj_lt.le le_rfl (norm_nonneg (z k)) zero_le_one]
      have hjpos : 0 < ‖z j.val‖ := norm_pos_iff.mpr hj0
      have hunit : ‖starRingEnd ℂ (z j.val) / (‖z j.val‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_conj, Complex.norm_of_nonneg hjpos.le, div_self hjpos.ne']
      have hnum_le :
          ‖1 + (starRingEnd ℂ (z j.val) / (‖z j.val‖ : ℂ)) * z k‖ ≤ 1 + ‖z k‖ :=
        (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul])
      rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor hj0 (norm_ne_zero_iff.mp hden_pos.ne'),
        norm_div, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hzj_lt.le),
        div_le_iff₀ hden_pos]
      calc (1 - ‖z j.val‖) * ‖1 + (starRingEnd ℂ (z j.val) / (‖z j.val‖ : ℂ)) * z k‖
          ≤ (1 - ‖z j.val‖) * (1 + ‖z k‖) :=
            mul_le_mul_of_nonneg_left hnum_le (sub_nonneg.mpr hzj_lt.le)
        _ = (((1 + ‖z k‖) / (1 - ‖z k‖)) * (1 - ‖z j.val‖)) * (1 - ‖z k‖) := by
            field_simp [(sub_pos.mpr hzk_lt).ne']
        _ ≤ (((1 + ‖z k‖) / (1 - ‖z k‖)) * (1 - ‖z j.val‖)) *
              ‖1 - starRingEnd ℂ (z j.val) * z k‖ :=
            mul_le_mul_of_nonneg_left hden_ge
              (mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hzk_lt.le))
                (sub_nonneg.mpr hzj_lt.le))
    simpa using multipliable_one_add_of_summable hsum
  have h1 : HasProd (fun j : {j : ℕ // j ≠ k} ↦ ‖normalizedBlaschkeFactor (z j.val) (z k)‖)
      ‖∏' j : {j : ℕ // j ≠ k}, normalizedBlaschkeFactor (z j.val) (z k)‖ := by
    have ht := continuous_norm.continuousAt.tendsto.comp hbm.hasProd
    simpa only [HasProd, Function.comp_def, norm_prod] using ht
  have h2 : HasProd (fun j : {j : ℕ // j ≠ k} ↦ ‖normalizedBlaschkeFactor (z j.val) (z k)‖)
      (∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) := by
    have heq : (fun j : {j : ℕ // j ≠ k} ↦ ‖normalizedBlaschkeFactor (z j.val) (z k)‖) =
        fun j ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := funext fun j ↦ by
      rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
        TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
        TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]
      congr 1
      calc ‖1 - starRingEnd ℂ (z j.val) * z k‖
          = ‖starRingEnd ℂ (1 - starRingEnd ℂ (z j.val) * z k)‖ := (Complex.norm_conj _).symm
        _ = ‖1 - starRingEnd ℂ (z k) * z j.val‖ := by
            simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply,
              RingHom.id_apply, mul_comm]
    simpa only [heq] using hm.hasProd
  exact h1.unique h2

/-- The $k$-th summand in Peter Jones's explicit Carleson interpolation series. -/
noncomputable def jonesInterpTerm (z w : ℕ → ℂ) (k : ℕ) (ζ : ℂ) : ℂ :=
  w k * (puncturedBlaschkeMap z k ζ / puncturedBlaschkeMap z k (z k)) *
    ((((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (z k) * ζ)) ^ 2) *
    Complex.exp (jonesPhaseSum z k (z k) - jonesPhaseSum z k ζ)

/-- Explicit formula for `Complex.jonesInterpTerm`. -/
theorem jonesInterpTerm_def (z w : ℕ → ℂ) (k : ℕ) (ζ : ℂ) :
    jonesInterpTerm z w k ζ =
      w k * (puncturedBlaschkeMap z k ζ / puncturedBlaschkeMap z k (z k)) *
        ((((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (z k) * ζ)) ^ 2) *
        Complex.exp (jonesPhaseSum z k (z k) - jonesPhaseSum z k ζ) := rfl

/-- Peter Jones's explicit interpolating function on $B(0, 1)$. -/
noncomputable def jonesInterpMap (z w : ℕ → ℂ) (ζ : ℂ) : ℂ :=
  ∑' k : ℕ, jonesInterpTerm z w k ζ

/-- Explicit formula for `Complex.jonesInterpMap`. -/
theorem jonesInterpMap_def (z w : ℕ → ℂ) (ζ : ℂ) :
    jonesInterpMap z w ζ = ∑' k : ℕ, jonesInterpTerm z w k ζ := rfl

/-- **Peter Jones (1983) Explicit Carleson Interpolation Theorem** on $H^\infty_b(B(0, 1))$:
for every uniformly separated sequence $z : \mathbb{N} \to B(0, 1)$ with separation constant
$\delta > 0$ and every bounded target sequence $w : \mathbb{N} \to \mathbb{C}$ ($\|w_k\| \le M$),
there exists $h \in H^\infty_b(B(0, 1))$ with $h(z_k) = w_k$ for all $k \in \mathbb{N}$ and
$\|h\| \le \frac{2 e^2}{\delta^5} M$. -/
theorem exists_hInfty_apply_eq_of_isUniformlySeparatedSeq {z w : ℕ → ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hz_ball : ∀ k, z k ∈ ball (0 : ℂ) 1)
    (hsep : ∀ k : ℕ,
      (Multipliable fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k))
    (hw : ∀ k, ‖w k‖ ≤ M) :
    ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ k, h.val ⟨z k, hz_ball k⟩ = w k) ∧ ‖h‖ ≤ (2 * Real.exp 2 / δ ^ 5) * M := by
  have husep : IsUniformlySeparatedSeq z := ⟨hz_ball, δ, hδ, hsep⟩
  have hz_bl : IsBlaschkeSeq z := husep.isBlaschkeSeq
  have hB_self_ge : ∀ k, δ ≤ ‖puncturedBlaschkeMap z k (z k)‖ := fun k ↦ by
    rw [norm_puncturedBlaschkeMap_self hz_bl k (hsep k).1]; exact (hsep k).2
  have hB_self_ne : ∀ k, puncturedBlaschkeMap z k (z k) ≠ 0 := fun k ↦
    norm_pos_iff.mp (hδ.trans_le (hB_self_ge k))
  have hterm_norm : ∀ k, ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖jonesInterpTerm z w k ζ‖ ≤
        (M * Real.exp 2 / δ ^ 5) *
          (((1 - ‖z k‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2) *
            Real.exp (-(jonesPhaseSum z k ζ).re)) := by
    intro k ζ hζ
    have hk_lt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_ball k)
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hB_le1 : ‖puncturedBlaschkeMap z k ζ‖ ≤ 1 :=
      norm_blaschkeSeqHInfty_le_one (1 : Circle) (isBlaschkeSeq_punctured hz_bl k) |>
        fun h ↦ (BoundedContinuousFunction.norm_coe_le_norm _ ⟨ζ, hζ⟩).trans h
    have hexp_self : Real.exp (jonesPhaseSum z k (z k)).re ≤ Real.exp 2 / δ ^ 4 := by
      have h1 := Real.exp_le_exp.mpr (re_jonesPhaseSum_self_le hδ hz_ball hz_bl hsep k)
      rw [Real.exp_add, show (4 : ℝ) * Real.log (δ⁻¹) = Real.log ((δ⁻¹) ^ 4) by
        rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (pow_pos (inv_pos.mpr hδ) 4), inv_pow, ← div_eq_mul_inv] at h1
      exact h1
    rw [jonesInterpTerm_def, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_div,
      Complex.norm_of_nonneg (by nlinarith [norm_nonneg (z k)]), Complex.norm_exp, Complex.sub_re,
      show Real.exp ((jonesPhaseSum z k (z k)).re - (jonesPhaseSum z k ζ).re) =
        Real.exp (jonesPhaseSum z k (z k)).re * Real.exp (-(jonesPhaseSum z k ζ).re) by
          rw [← Real.exp_add, sub_eq_add_neg]]
    have hfrac :
        ‖puncturedBlaschkeMap z k ζ‖ / ‖puncturedBlaschkeMap z k (z k)‖ ≤ 1 / δ :=
      div_le_div₀ zero_le_one hB_le1 hδ (hB_self_ge k)
    have hmul1 :
        ‖w k‖ * (‖puncturedBlaschkeMap z k ζ‖ / ‖puncturedBlaschkeMap z k (z k)‖) ≤
          M * (1 / δ) := mul_le_mul (hw k) hfrac (by positivity) hM
    have hmul2 :
        ‖w k‖ * (‖puncturedBlaschkeMap z k ζ‖ / ‖puncturedBlaschkeMap z k (z k)‖) *
          ((1 - ‖z k‖ ^ 2) / ‖1 - starRingEnd ℂ (z k) * ζ‖) ^ 2 *
          (Real.exp (jonesPhaseSum z k (z k)).re * Real.exp (-(jonesPhaseSum z k ζ).re)) ≤
        (M * (1 / δ)) * ((1 - ‖z k‖ ^ 2) / ‖1 - starRingEnd ℂ (z k) * ζ‖) ^ 2 *
          ((Real.exp 2 / δ ^ 4) * Real.exp (-(jonesPhaseSum z k ζ).re)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right hmul1 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hexp_self (Real.exp_pos _).le) (by positivity) (by positivity)
    refine hmul2.trans_eq ?_
    rw [div_pow]; field_simp [hδ.ne']
  have hterm_compact : ∀ {r : ℝ}, r < 1 → ∀ k, ∀ ζ ∈ closedBall (0 : ℂ) r,
      ‖jonesInterpTerm z w k ζ‖ ≤
        (4 * M * Real.exp 2 / (δ ^ 5 * (1 - r) ^ 2)) * (1 - ‖z k‖) := by
    intro r hr1 k ζ hζ
    have hζ_le : ‖ζ‖ ≤ r := mem_closedBall_zero_iff.mp hζ
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ_le.trans_lt hr1)
    have hk_lt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_ball k)
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hden_ge : 1 - r ≤ ‖1 - starRingEnd ℂ (z k) * ζ‖ := by
      have htri := norm_sub_le (1 - starRingEnd ℂ (z k) * ζ) (-(starRingEnd ℂ (z k) * ζ))
      rw [show (1 - starRingEnd ℂ (z k) * ζ) - (-(starRingEnd ℂ (z k) * ζ)) = 1 by ring,
        norm_one, norm_neg, norm_mul, norm_conj] at htri
      linarith [mul_le_mul hk_lt.le hζ_le (norm_nonneg ζ) zero_le_one]
    have hre_nn : 0 ≤ (jonesPhaseSum z k ζ).re := by
      rw [re_jonesPhaseSum hz_bl k hζ_ball]
      exact tsum_nonneg fun j ↦ re_jonesKernelTerm_nonneg (mem_ball_zero_iff.mp (hz_ball j.val))
        (hζ_le.trans_lt hr1)
    have hexp_le1 : Real.exp (-(jonesPhaseSum z k ζ).re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hre_nn)
    have hnum_le : (1 - ‖z k‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖z k‖) := by
      have h1 : 1 - ‖z k‖ ^ 2 ≤ 2 * (1 - ‖z k‖) := by nlinarith [norm_nonneg (z k)]
      have h2 : 1 - ‖z k‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg (z k)]
      calc (1 - ‖z k‖ ^ 2) ^ 2
          = (1 - ‖z k‖ ^ 2) * (1 - ‖z k‖ ^ 2) := sq _
        _ ≤ 2 * (2 * (1 - ‖z k‖)) :=
            mul_le_mul h2 h1 (by nlinarith [norm_nonneg (z k)]) zero_le_two
        _ = 4 * (1 - ‖z k‖) := by ring
    have hsq_le : (1 - ‖z k‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2 ≤
        (4 / (1 - r) ^ 2) * (1 - ‖z k‖) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by linarith [sub_nonneg.mpr hk_lt.le]) hnum_le (pow_pos h1r 2)
        (sq_le_sq₀ h1r.le (norm_nonneg _) |>.mpr hden_ge)
    refine (hterm_norm k ζ hζ_ball).trans ?_
    calc (M * Real.exp 2 / δ ^ 5) *
          (((1 - ‖z k‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2) *
            Real.exp (-(jonesPhaseSum z k ζ).re))
        ≤ (M * Real.exp 2 / δ ^ 5) * (((4 / (1 - r) ^ 2) * (1 - ‖z k‖)) * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hsq_le hexp_le1 (Real.exp_pos _).le
            (mul_nonneg (by positivity) (sub_nonneg.mpr hk_lt.le))) (by positivity)
      _ = (4 * M * Real.exp 2 / (δ ^ 5 * (1 - r) ^ 2)) * (1 - ‖z k‖) := by
          field_simp [hδ.ne', h1r.ne']
  have hloc : HasSumLocallyUniformlyOn (fun k ζ ↦ jonesInterpTerm z w k ζ)
      (jonesInterpMap z w) (ball (0 : ℂ) 1) := by
    refine hasSumLocallyUniformlyOn_of_forall_compact isOpen_ball fun K hK_sub hK_comp ↦ ?_
    by_cases hKe : K = ∅
    · rw [hKe]
      exact HasSumUniformlyOn.of_norm_le_summable (u := fun _ ↦ (0 : ℝ)) summable_zero
        (fun _ _ hx ↦ False.elim hx)
    · obtain ⟨w₀, hw₀, hmax⟩ :=
        hK_comp.exists_isMaxOn (Set.ne_empty_iff_nonempty.mp hKe) continuous_norm.continuousOn
      have hr1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK_sub hw₀)
      refine HasSumUniformlyOn.of_norm_le_summable
        (u := fun k ↦ (4 * M * Real.exp 2 / (δ ^ 5 * (1 - ‖w₀‖) ^ 2)) * (1 - ‖z k‖))
        (hz_bl.2.mul_left _) fun k ζ hζK ↦
        hterm_compact hr1 k ζ (mem_closedBall_zero_iff.mpr (hmax hζK))
  have hdiff : DifferentiableOn ℂ (jonesInterpMap z w) (ball (0 : ℂ) 1) := by
    rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
    refine TendstoLocallyUniformlyOn.differentiableOn hloc
      (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun k _ ↦ ?_) isOpen_ball
    have hBk_diff : DifferentiableOn ℂ (puncturedBlaschkeMap z k) (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_blaschkeSeqMap (1 : Circle) (isBlaschkeSeq_punctured hz_bl k)).1
    exact (((differentiableOn_const (w k)).mul
        (hBk_diff.div (differentiableOn_const _) fun _ _ ↦ hB_self_ne k)).mul
      (((differentiableOn_const _).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        fun ζ hζ ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ (hz_ball k)).pow 2)).mul
      (((differentiableOn_const _).sub (differentiableOn_jonesPhaseSum hz_bl k)).cexp)
  have hnorm_bound : ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖jonesInterpMap z w ζ‖ ≤ (2 * Real.exp 2 / δ ^ 5) * M := by
    intro ζ hζ
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hsum_term : Summable (fun k ↦ ‖jonesInterpTerm z w k ζ‖) :=
      (hz_bl.2.mul_left (4 * M * Real.exp 2 / (δ ^ 5 * (1 - ‖ζ‖) ^ 2))).of_nonneg_of_le
        (fun k ↦ norm_nonneg _) fun k ↦
          hterm_compact hζ_lt k ζ (mem_closedBall_zero_iff.mpr le_rfl)
    refine (norm_tsum_le_tsum_norm hsum_term).trans ?_
    refine hsum_term.tsum_le_of_sum_le fun s ↦ ?_
    let c : ℕ → ℝ := fun k ↦ (jonesKernelTerm (z k) ζ).re
    have hc0 : ∀ k, 0 ≤ c k := fun k ↦
      re_jonesKernelTerm_nonneg (mem_ball_zero_iff.mp (hz_ball k)) hζ_lt
    have hcsum : Summable c :=
      (hz_bl.2.mul_left (2 / (1 - ‖ζ‖))).of_nonneg_of_le hc0 fun k ↦
        (Complex.re_le_norm _).trans
          (norm_jonesKernelTerm_le (mem_ball_zero_iff.mp (hz_ball k)) hζ_lt le_rfl)
    have htel := finset_sum_jones_telescope (z := z) hc0 hcsum s
    have hstep : ∑ k ∈ s, ‖jonesInterpTerm z w k ζ‖ ≤
        (2 * M * Real.exp 2 / δ ^ 5) *
          ∑ k ∈ s, c k * Real.exp (-(∑' j : {j : ℕ // jonesTailOrder z k j}, c j.val)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (hterm_norm k ζ hζ).trans ?_
      rw [re_jonesPhaseSum hz_bl k hζ]
      have hk_lt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_ball k)
      have ha_le :
          (1 - ‖z k‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2 ≤ 2 * c k := by
        dsimp only [c]
        have hrw : 2 * ((1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) /
            ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2 * (1 - ‖z k‖)) =
            (2 * (1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) * (1 - ‖z k‖)) /
              ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2 := by ring
        rw [re_jonesKernelTerm hk_lt hζ_lt, hrw]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : 1 - ‖z k‖ ^ 2 ≤ 2 * (1 - ‖z k‖) := by nlinarith [norm_nonneg (z k)]
        have hζ2 : ‖ζ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg ζ) hζ_lt.le
        have h2 : 1 - ‖z k‖ ^ 2 ≤ 1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2 := by
          nlinarith [sq_nonneg ‖z k‖]
        calc (1 - ‖z k‖ ^ 2) ^ 2
            = (1 - ‖z k‖ ^ 2) * (1 - ‖z k‖ ^ 2) := sq _
          _ ≤ (1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) * (2 * (1 - ‖z k‖)) :=
              mul_le_mul h2 h1 (by nlinarith [norm_nonneg (z k)])
                (by nlinarith [norm_nonneg (z k)])
          _ = 2 * (1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) * (1 - ‖z k‖) := by ring
      have hfactor : (M * Real.exp 2 / δ ^ 5) *
          (((1 - ‖z k‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2) *
            Real.exp (-(∑' j : {j : ℕ // jonesTailOrder z k j}, c j.val))) ≤
          (M * Real.exp 2 / δ ^ 5) *
            ((2 * c k) * Real.exp (-(∑' j : {j : ℕ // jonesTailOrder z k j}, c j.val))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le) (by positivity)
      linarith [show (M * Real.exp 2 / δ ^ 5) *
          ((2 * c k) * Real.exp (-(∑' j : {j : ℕ // jonesTailOrder z k j}, c j.val))) =
          (2 * M * Real.exp 2 / δ ^ 5) *
            (c k * Real.exp (-(∑' j : {j : ℕ // jonesTailOrder z k j}, c j.val))) by ring]
    calc ∑ k ∈ s, ‖jonesInterpTerm z w k ζ‖
        ≤ (2 * M * Real.exp 2 / δ ^ 5) *
            ∑ k ∈ s, c k *
              Real.exp (-(∑' j : {j : ℕ // jonesTailOrder z k j}, c j.val)) := hstep
      _ ≤ (2 * M * Real.exp 2 / δ ^ 5) * 1 :=
          mul_le_mul_of_nonneg_left htel (by positivity)
      _ = (2 * Real.exp 2 / δ ^ 5) * M := by ring
  have hhol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (jonesInterpMap z w) :=
    ⟨hdiff, (2 * Real.exp 2 / δ ^ 5) * M, by positivity, hnorm_bound⟩
  refine ⟨toHInftyBanachAlg hhol, fun m ↦ ?_,
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ζ ↦ hnorm_bound ζ.val ζ.property⟩
  rw [coe_toHInftyBanachAlg_apply hhol, jonesInterpMap_def]
  have hzero : ∀ k : ℕ, k ≠ m → jonesInterpTerm z w k (z m) = 0 := by
    intro k hkm
    rw [jonesInterpTerm_def]
    have hBk_zero : puncturedBlaschkeMap z k (z m) = 0 := by
      have hbl_k := isBlaschkeSeq_punctured hz_bl k
      have := (coe_blaschkeSeqHInfty_eq_zero_iff (1 : Circle) hbl_k ⟨z m, hz_ball m⟩).mpr
        ⟨⟨m, hkm.symm⟩, rfl⟩
      exact this
    rw [hBk_zero, zero_div, mul_zero, zero_mul, zero_mul]
  rw [tsum_eq_single m hzero, jonesInterpTerm_def, div_self (hB_self_ne m), mul_one,
    sub_self, Complex.exp_zero, mul_one]
  have hden_eq : (1 - starRingEnd ℂ (z m) * z m) = ((1 - ‖z m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  have h1m_ne : ((1 - ‖z m‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hm_lt := mem_ball_zero_iff.mp (hz_ball m)
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg (z m)])
  rw [hden_eq, div_self h1m_ne, one_pow, mul_one]

private lemma fin_jones_telescope {n : ℕ} (z : Fin n → ℂ) {c : Fin n → ℝ}
    (ord : Fin n → Fin n → Prop) [DecidableRel ord]
    (hord : ∀ k j, ord k j ↔ ‖z k‖ < ‖z j‖ ∨ (‖z k‖ = ‖z j‖ ∧ k ≤ j))
    (hc0 : ∀ k, 0 ≤ c k) (t : Finset (Fin n)) :
    ∑ k ∈ t, c k * Real.exp (-(∑ j ∈ Finset.univ.filter (ord k), c j)) ≤ 1 := by
  have hord_refl : ∀ k, ord k k := fun k ↦ (hord k k).mpr (Or.inr ⟨rfl, le_rfl⟩)
  have hord_trans : ∀ {a b d}, ord a b → ord b d → ord a d := by
    intro a b d hab hbd
    rw [hord] at hab hbd ⊢
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbd with h2 | ⟨e2, l2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩
  have hord_antisymm : ∀ {a b}, ord a b → ord b a → a = b := by
    intro a b hab hba
    rw [hord] at hab hba
    rcases hab with h1 | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (by linarith)
    · exact absurd h2 (by linarith)
    · exact le_antisymm l1 l2
  have hord_total : ∀ a b, ord a b ∨ ord b a := fun a b ↦ by
    rcases lt_trichotomy ‖z a‖ ‖z b‖ with h | h | h
    · exact Or.inl ((hord a b).mpr (Or.inl h))
    · rcases le_total a b with hab | hba
      · exact Or.inl ((hord a b).mpr (Or.inr ⟨h, hab⟩))
      · exact Or.inr ((hord b a).mpr (Or.inr ⟨h.symm, hba⟩))
    · exact Or.inr ((hord b a).mpr (Or.inl h))
  let S : Fin n → ℝ := fun k ↦ ∑ j ∈ Finset.univ.filter (ord k), c j
  have hS_step : ∀ a b : Fin n, ord a b → a ≠ b → c a + S b ≤ S a := by
    intro a b hab hne
    have hsub : insert a (Finset.univ.filter (ord b)) ⊆ Finset.univ.filter (ord a) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjb
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord_refl j⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hord_trans hab (Finset.mem_filter.mp hjb).2⟩
    have ha_not : a ∉ Finset.univ.filter (ord b) := fun hmem ↦
      hne (hord_antisymm hab (Finset.mem_filter.mp hmem).2)
    calc c a + S b
        = ∑ j ∈ insert a (Finset.univ.filter (ord b)), c j :=
          (Finset.sum_insert ha_not).symm
      _ ≤ S a := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hc0 j
  have hS_self : ∀ a : Fin n, c a ≤ S a := fun a ↦
    Finset.single_le_sum (fun j _ ↦ hc0 j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord_refl a⟩)
  have hstrong : ∀ m : ℕ, ∀ u : Finset (Fin n), u.card = m →
      (u = ∅ ∨ ∃ p ∈ u, (∀ k ∈ u, ord p k) ∧
        ∑ k ∈ u, c k * Real.exp (-S k) ≤ 1 - Real.exp (-S p)) := by
    intro m
    induction m with
    | zero => intro u hu; exact Or.inl (Finset.card_eq_zero.mp hu)
    | succ m ih =>
      intro u hu
      have hne : u.Nonempty := Finset.card_pos.mp (by omega)
      have hex_min : ∃ p ∈ u, ∀ k ∈ u, ord p k := by
        clear ih hu
        induction u using Finset.induction_on with
        | empty => exact absurd hne Finset.not_nonempty_empty
        | insert a v ha ihv =>
          rcases v.eq_empty_or_nonempty with rfl | hv
          · exact ⟨a, Finset.mem_singleton_self a, fun k hk ↦ by
              rw [Finset.mem_singleton.mp hk]; exact hord_refl a⟩
          · obtain ⟨p, hp, hmin⟩ := ihv hv
            rcases hord_total a p with hap | hpa
            · refine ⟨a, Finset.mem_insert_self a v, fun k hk ↦ ?_⟩
              rcases Finset.mem_insert.mp hk with rfl | hkv
              · exact hord_refl k
              · exact hord_trans hap (hmin k hkv)
            · refine ⟨p, Finset.mem_insert_of_mem hp, fun k hk ↦ ?_⟩
              rcases Finset.mem_insert.mp hk with rfl | hkv
              · exact hpa
              · exact hmin k hkv
      obtain ⟨p, hp, hmin⟩ := hex_min
      right; refine ⟨p, hp, hmin, ?_⟩
      let u' := u.erase p
      have hu'_card : u'.card = m := by rw [Finset.card_erase_of_mem hp, hu]; omega
      rw [← Finset.add_sum_erase u _ hp]
      rcases ih u' hu'_card with hu'_empty | ⟨p', hp', _, hsum'⟩
      · simp only [u'] at hu'_empty
        rw [hu'_empty, Finset.sum_empty, add_zero]
        have hstep1 := real_mul_exp_neg_le_one_sub_exp_neg (c p)
        have hstep2 : Real.exp (-S p) ≤ Real.exp (-c p) :=
          Real.exp_le_exp.mpr (neg_le_neg (hS_self p))
        calc c p * Real.exp (-S p)
            ≤ c p * Real.exp (-c p) := mul_le_mul_of_nonneg_left hstep2 (hc0 p)
          _ ≤ 1 - Real.exp (-c p) := hstep1
          _ ≤ 1 - Real.exp (-S p) := by linarith
      · have hp'_mem : p' ∈ u := Finset.mem_of_mem_erase hp'
        have hp_ne : p ≠ p' := (Finset.ne_of_mem_erase hp').symm
        have hstep : c p + S p' ≤ S p := hS_step p p' (hmin p' hp'_mem) hp_ne
        have hexp_le : Real.exp (-S p) ≤ Real.exp (-c p) * Real.exp (-S p') := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have h1 : c p * Real.exp (-S p) ≤ Real.exp (-S p') - Real.exp (-S p) := by
          calc c p * Real.exp (-S p)
              ≤ c p * (Real.exp (-c p) * Real.exp (-S p')) :=
                mul_le_mul_of_nonneg_left hexp_le (hc0 p)
            _ = (c p * Real.exp (-c p)) * Real.exp (-S p') := by ring
            _ ≤ (1 - Real.exp (-c p)) * Real.exp (-S p') :=
                mul_le_mul_of_nonneg_right (real_mul_exp_neg_le_one_sub_exp_neg (c p))
                  (Real.exp_pos _).le
            _ = Real.exp (-S p') - Real.exp (-c p) * Real.exp (-S p') := by ring
            _ ≤ Real.exp (-S p') - Real.exp (-S p) := by linarith
        linarith
  rcases hstrong t.card t rfl with rfl | ⟨p, _, _, hle⟩
  · simp
  · linarith [Real.exp_pos (-S p)]

/-- **Finite-Set Peter Jones Explicit Interpolation Theorem**: for every finite set
$F \subset B(0, 1)$ with Blaschke separation $\prod_{b \in F \setminus \{a\}} \rho(b, a) \ge \delta$
and every target $w : \mathbb{C} \to \mathbb{C}$ bounded by $M$ on $F$, there exists
$h \in H^\infty_b(B(0, 1))$ interpolating $w$ on $F$ with $\|h\| \le \frac{2 e^2}{\delta^5} M$. -/
theorem exists_hInfty_apply_eq_of_finset_separated {F : Finset ℂ} {w : ℂ → ℂ} {δ M : ℝ}
    (hF : (↑F : Set ℂ) ⊆ ball (0 : ℂ) 1) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hsep : ∀ a ∈ F, δ ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a)
    (hw : ∀ a ∈ F, ‖w a‖ ≤ M) :
    ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ a (ha : a ∈ F), h.val ⟨a, hF ha⟩ = w a) ∧
        ‖h‖ ≤ (2 * Real.exp 2 / δ ^ 5) * M := by
  classical
  let n : ℕ := F.card
  let e : Fin n ≃ {a : ℂ // a ∈ F} := F.equivFin.symm
  let z : Fin n → ℂ := fun k ↦ (e k).val
  have hz_mem : ∀ k, z k ∈ F := fun k ↦ (e k).property
  have hz_ball : ∀ k, z k ∈ ball (0 : ℂ) 1 := fun k ↦ hF (hz_mem k)
  have hz_inj : Function.Injective z := fun i j hij ↦ e.injective (Subtype.ext hij)
  let ord : Fin n → Fin n → Prop :=
    fun k j ↦ ‖z k‖ < ‖z j‖ ∨ (‖z k‖ = ‖z j‖ ∧ k ≤ j)
  let Φ : Fin n → ℂ → ℂ := fun k ζ ↦
    ∑ j ∈ Finset.univ.filter (ord k), jonesKernelTerm (z j) ζ
  let B : Fin n → ℂ → ℂ := fun k ζ ↦
    ∏ j ∈ Finset.univ.erase k, ((ζ - z j) / (1 - starRingEnd ℂ (z j) * ζ))
  let T : Fin n → ℂ → ℂ := fun k ζ ↦
    w (z k) * (B k ζ / B k (z k)) *
      ((((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (z k) * ζ)) ^ 2) *
      Complex.exp (Φ k (z k) - Φ k ζ)
  let H : ℂ → ℂ := fun ζ ↦ ∑ k : Fin n, T k ζ
  have hB_norm : ∀ k ζ, ‖B k ζ‖ =
      ∏ j ∈ Finset.univ.erase k, TauCeti.pseudoHyperbolicExpr ζ (z j) := fun k ζ ↦ by
    dsimp only [B]; rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_div, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
  have hB_self_ge : ∀ k, δ ≤ ‖B k (z k)‖ := fun k ↦ by
    rw [hB_norm]
    have himg : (Finset.univ.erase k).image z = F.erase (z k) := by
      ext x; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨j, hjk, rfl⟩
        exact ⟨fun h ↦ hjk (hz_inj h), hz_mem j⟩
      · rintro ⟨hxne, hxF⟩
        refine ⟨e.symm ⟨x, hxF⟩, fun heq ↦ hxne ?_, ?_⟩
        · simpa [z, e] using congrArg z heq
        · simp [z, e]
    have hprod_eq : ∏ j ∈ Finset.univ.erase k, TauCeti.pseudoHyperbolicExpr (z k) (z j) =
        ∏ b ∈ F.erase (z k), TauCeti.pseudoHyperbolicExpr b (z k) := by
      rw [← himg, Finset.prod_image (fun i _ j _ hij ↦ hz_inj hij)]
      exact Finset.prod_congr rfl fun j _ ↦ TauCeti.pseudoHyperbolicExpr_comm (z k) (z j)
    rw [hprod_eq]; exact hsep (z k) (hz_mem k)
  have hB_self_ne : ∀ k, B k (z k) ≠ 0 := fun k ↦
    norm_pos_iff.mp (hδ.trans_le (hB_self_ge k))
  have hre_Φ_self : ∀ k, (Φ k (z k)).re ≤ 2 + 4 * Real.log (δ⁻¹) := fun k ↦ by
    have hk_lt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_ball k)
    dsimp only [Φ]; rw [Complex.re_sum]
    let s := Finset.univ.filter (ord k)
    let s_ne := s.filter (fun j : Fin n ↦ j ≠ k)
    let s_eq := s.filter (fun j : Fin n ↦ ¬ j ≠ k)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j : Fin n ↦ j ≠ k)]
    have hterm_eq : (jonesKernelTerm (z k) (z k)).re ≤ 2 := by
      rw [re_jonesKernelTerm hk_lt hk_lt, Complex.conj_mul', ← Complex.ofReal_one,
        ← Complex.ofReal_pow, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (by nlinarith [norm_nonneg (z k)])]
      have h1k : 0 < 1 - ‖z k‖ ^ 2 := by nlinarith [norm_nonneg (z k)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos h1k 2)]
      nlinarith [sq_nonneg (1 - ‖z k‖), sq_nonneg ‖z k‖, norm_nonneg (z k)]
    have hsum_eq : ∑ j ∈ s_eq, (jonesKernelTerm (z j) (z k)).re ≤ 2 := by
      have hsub : s_eq ⊆ {k} := fun j hj ↦ by
        simp only [s_eq, Finset.mem_filter, not_not] at hj
        exact Finset.mem_singleton.mpr hj.2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        re_jonesKernelTerm_nonneg (mem_ball_zero_iff.mp (hz_ball j)) hk_lt).trans ?_
      simpa using hterm_eq
    have hterm_ne : ∀ j ∈ s_ne, (jonesKernelTerm (z j) (z k)).re ≤
        4 * (-Real.log (TauCeti.pseudoHyperbolicExpr (z j) (z k))) := fun j hj ↦ by
      have hj_ord : ord k j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hne : j ≠ k := (Finset.mem_filter.mp hj).2
      have hj_lt : ‖z j‖ < 1 := mem_ball_zero_iff.mp (hz_ball j)
      have hkj : ‖z k‖ ≤ ‖z j‖ := hj_ord.elim le_of_lt (fun ⟨h, _⟩ ↦ h.le)
      rw [re_jonesKernelTerm hj_lt hk_lt]
      have h1 : 1 - ‖z j‖ ^ 2 * ‖z k‖ ^ 2 ≤ 2 * (1 - ‖z k‖ ^ 2) := by
        have hsq : ‖z k‖ ^ 2 ≤ ‖z j‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hkj
        have hj1 : ‖z j‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hj_lt.le
        nlinarith
      have h2 : 1 - ‖z j‖ ≤ 1 - ‖z j‖ ^ 2 := by nlinarith [norm_nonneg (z j)]
      have hden_pos :=
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hk_lt.le hj_lt
      have hnum_le :
          ((1 - ‖z j‖ ^ 2 * ‖z k‖ ^ 2) / ‖1 - starRingEnd ℂ (z j) * z k‖ ^ 2) *
            (1 - ‖z j‖) ≤ 2 * (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) := by
        have hph_sq : 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2 =
            ((1 - ‖z j‖ ^ 2) * (1 - ‖z k‖ ^ 2)) /
              ‖1 - starRingEnd ℂ (z j) * z k‖ ^ 2 := by
          have hconj_eq :
              ‖1 - starRingEnd ℂ (z k) * z j‖ = ‖1 - starRingEnd ℂ (z j) * z k‖ := by
            rw [← Complex.norm_conj (1 - starRingEnd ℂ (z k) * z j)]; simp [mul_comm]
          rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, hconj_eq, div_pow,
            one_sub_div (pow_ne_zero 2 hden_pos.ne')]
          have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z k) (z j)
          rw [norm_sub_rev (z j) (z k), mul_comm (1 - ‖z j‖ ^ 2), hid]
        rw [hph_sq, mul_div_assoc', div_mul_eq_mul_div,
          div_le_div_iff_of_pos_right (pow_pos hden_pos 2)]
        calc (1 - ‖z j‖ ^ 2 * ‖z k‖ ^ 2) * (1 - ‖z j‖)
            ≤ (2 * (1 - ‖z k‖ ^ 2)) * (1 - ‖z j‖ ^ 2) :=
              mul_le_mul h1 h2 (sub_nonneg.mpr hj_lt.le) (by nlinarith)
          _ = 2 * ((1 - ‖z j‖ ^ 2) * (1 - ‖z k‖ ^ 2)) := by ring
      have hr_pos : 0 < TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
        have hne_z : z j ≠ z k := fun h ↦ hne (hz_inj h)
        exact lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball
            (hz_ball j) (hz_ball k)).not.mpr hne_z))
      have hlog : 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2 ≤
          2 * (-Real.log (TauCeti.pseudoHyperbolicExpr (z j) (z k))) := by
        have h1' := Real.log_le_sub_one_of_pos (pow_pos hr_pos 2)
        rw [Real.log_pow] at h1'; push_cast at h1'; linarith
      linarith
    have hs_sub : s_ne ⊆ Finset.univ.erase k := fun j hj ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
    have hprod_ge : δ ≤ ∏ j ∈ s_ne, TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
      have hge := hB_self_ge k; rw [hB_norm] at hge
      have hcomm : ∏ j ∈ Finset.univ.erase k, TauCeti.pseudoHyperbolicExpr (z k) (z j) =
          ∏ j ∈ Finset.univ.erase k, TauCeti.pseudoHyperbolicExpr (z j) (z k) :=
        Finset.prod_congr rfl fun j _ ↦ TauCeti.pseudoHyperbolicExpr_comm (z k) (z j)
      rw [hcomm] at hge
      exact hge.trans (Finset.prod_le_prod_of_subset_of_le_one₀ hs_sub
        (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
          (mem_ball_zero_iff.mp (hz_ball j)) hk_lt).le))
    have hprod_pos : ∀ j ∈ s_ne, 0 < TauCeti.pseudoHyperbolicExpr (z j) (z k) := fun j hj ↦ by
      have hne0 : TauCeti.pseudoHyperbolicExpr (z j) (z k) ≠ 0 := fun h0 ↦ by
        have := Finset.prod_eq_zero
          (f := fun i ↦ TauCeti.pseudoHyperbolicExpr (z i) (z k)) hj h0
        linarith
      exact lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hne0.symm
    have hsum_ne : ∑ j ∈ s_ne, (jonesKernelTerm (z j) (z k)).re ≤ 4 * Real.log (δ⁻¹) := by
      have h1 : ∑ j ∈ s_ne, (jonesKernelTerm (z j) (z k)).re ≤
          4 * ∑ j ∈ s_ne, (-Real.log (TauCeti.pseudoHyperbolicExpr (z j) (z k))) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_ne
      rw [Finset.sum_neg_distrib, ← Real.log_prod (fun j hj ↦ (hprod_pos j hj).ne')] at h1
      rw [Real.log_inv]; linarith [Real.log_le_log hδ hprod_ge]
    linarith
  have hdiff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := by
    refine DifferentiableOn.fun_sum fun k _ ↦ ?_
    have hB_diff : DifferentiableOn ℂ (B k) (ball (0 : ℂ) 1) := by
      have hfac : ∀ j : Fin n, DifferentiableOn ℂ
          (fun ζ ↦ (ζ - z j) / (1 - starRingEnd ℂ (z j) * ζ)) (ball (0 : ℂ) 1) := fun j ↦
        (differentiableOn_id.sub (differentiableOn_const _)).div
          ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
          fun ζ hζ ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ (hz_ball j)
      change DifferentiableOn ℂ
        (fun ζ ↦ ∏ j ∈ Finset.univ.erase k, (ζ - z j) / (1 - starRingEnd ℂ (z j) * ζ))
        (ball (0 : ℂ) 1)
      induction (Finset.univ.erase k) using Finset.induction_on with
      | empty => simp [differentiableOn_const]
      | @insert a s ha ih =>
        have heq :
            (fun ζ ↦ ∏ j ∈ insert a s, (ζ - z j) / (1 - starRingEnd ℂ (z j) * ζ)) =
            fun ζ ↦ ((ζ - z a) / (1 - starRingEnd ℂ (z a) * ζ)) *
              ∏ j ∈ s, (ζ - z j) / (1 - starRingEnd ℂ (z j) * ζ) := by
          ext ζ; exact Finset.prod_insert ha
        rw [heq]; exact (hfac a).mul ih
    have hΦ_diff : DifferentiableOn ℂ (Φ k) (ball (0 : ℂ) 1) :=
      DifferentiableOn.fun_sum fun j _ ↦
        (((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)).div
          ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
          fun ζ hζ ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ (hz_ball j)).mul
          (differentiableOn_const _)
    exact (((differentiableOn_const _).mul
        (hB_diff.div (differentiableOn_const _) fun _ _ ↦ hB_self_ne k)).mul
      (((differentiableOn_const _).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        fun ζ hζ ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ (hz_ball k)).pow 2)).mul
      (((differentiableOn_const _).sub hΦ_diff).cexp)
  have hbound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖H ζ‖ ≤ (2 * Real.exp 2 / δ ^ 5) * M := by
    intro ζ hζ
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    let c : Fin n → ℝ := fun k ↦ (jonesKernelTerm (z k) ζ).re
    have hc0 : ∀ k, 0 ≤ c k := fun k ↦
      re_jonesKernelTerm_nonneg (mem_ball_zero_iff.mp (hz_ball k)) hζ_lt
    have htel := fin_jones_telescope z ord (fun _ _ ↦ Iff.rfl) hc0 Finset.univ
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∑ k : Fin n, ‖T k ζ‖ ≤
        (2 * M * Real.exp 2 / δ ^ 5) *
          ∑ k : Fin n, c k * Real.exp (-(∑ j ∈ Finset.univ.filter (ord k), c j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_lt : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_ball k)
      have hB_le1 : ‖B k ζ‖ ≤ 1 := by
        rw [hB_norm]
        induction (Finset.univ.erase k) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 := (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hζ_lt
            (mem_ball_zero_iff.mp (hz_ball a))).le
          have h2 : 0 ≤ ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr ζ (z j) :=
            Finset.prod_nonneg fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _
          nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg ζ (z a)]
      have hexp_self : Real.exp (Φ k (z k)).re ≤ Real.exp 2 / δ ^ 4 := by
        have h1 := Real.exp_le_exp.mpr (hre_Φ_self k)
        rw [Real.exp_add, show (4 : ℝ) * Real.log (δ⁻¹) = Real.log ((δ⁻¹) ^ 4) by
          rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (pow_pos (inv_pos.mpr hδ) 4), inv_pow, ← div_eq_mul_inv] at h1
        exact h1
      have hre_Φ_ζ : (Φ k ζ).re = ∑ j ∈ Finset.univ.filter (ord k), c j := by
        dsimp only [Φ, c]; exact Complex.re_sum _ _
      have ha_le :
          (1 - ‖z k‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2 ≤ 2 * c k := by
        dsimp only [c]
        have hrw : 2 * ((1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) /
            ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2 * (1 - ‖z k‖)) =
            (2 * (1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) * (1 - ‖z k‖)) /
              ‖1 - starRingEnd ℂ (z k) * ζ‖ ^ 2 := by ring
        rw [re_jonesKernelTerm hk_lt hζ_lt, hrw]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : 1 - ‖z k‖ ^ 2 ≤ 2 * (1 - ‖z k‖) := by nlinarith [norm_nonneg (z k)]
        have hζ2 : ‖ζ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg ζ) hζ_lt.le
        have h2 : 1 - ‖z k‖ ^ 2 ≤ 1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2 := by
          nlinarith [sq_nonneg ‖z k‖]
        calc (1 - ‖z k‖ ^ 2) ^ 2
            = (1 - ‖z k‖ ^ 2) * (1 - ‖z k‖ ^ 2) := sq _
          _ ≤ (1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) * (2 * (1 - ‖z k‖)) :=
              mul_le_mul h2 h1 (by nlinarith [norm_nonneg (z k)])
                (by nlinarith [norm_nonneg (z k)])
          _ = 2 * (1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) * (1 - ‖z k‖) := by ring
      dsimp only [T]
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_div,
        Complex.norm_of_nonneg (by nlinarith [norm_nonneg (z k)]), Complex.norm_exp,
        Complex.sub_re, hre_Φ_ζ,
        show Real.exp ((Φ k (z k)).re - ∑ j ∈ Finset.univ.filter (ord k), c j) =
          Real.exp (Φ k (z k)).re * Real.exp (-(∑ j ∈ Finset.univ.filter (ord k), c j)) by
            rw [← Real.exp_add, sub_eq_add_neg]]
      have hfrac : ‖B k ζ‖ / ‖B k (z k)‖ ≤ 1 / δ :=
        div_le_div₀ zero_le_one hB_le1 hδ (hB_self_ge k)
      have hmul1 : ‖w (z k)‖ * (‖B k ζ‖ / ‖B k (z k)‖) ≤ M * (1 / δ) :=
        mul_le_mul (hw (z k) (hz_mem k)) hfrac (by positivity) hM
      have hsq : ((1 - ‖z k‖ ^ 2) / ‖1 - starRingEnd ℂ (z k) * ζ‖) ^ 2 ≤ 2 * c k := by
        rw [div_pow]; exact ha_le
      have h2ck_nn : 0 ≤ 2 * c k := mul_nonneg zero_le_two (hc0 k)
      have hmul2 :
          ‖w (z k)‖ * (‖B k ζ‖ / ‖B k (z k)‖) *
            ((1 - ‖z k‖ ^ 2) / ‖1 - starRingEnd ℂ (z k) * ζ‖) ^ 2 *
            (Real.exp (Φ k (z k)).re * Real.exp (-(∑ j ∈ Finset.univ.filter (ord k), c j))) ≤
          (M * (1 / δ)) * (2 * c k) *
            ((Real.exp 2 / δ ^ 4) * Real.exp (-(∑ j ∈ Finset.univ.filter (ord k), c j))) :=
        mul_le_mul (mul_le_mul hmul1 hsq (sq_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hexp_self (Real.exp_pos _).le)
          (by positivity) (mul_nonneg (by positivity) h2ck_nn)
      refine hmul2.trans_eq ?_
      field_simp [hδ.ne']
    calc ∑ k : Fin n, ‖T k ζ‖
        ≤ (2 * M * Real.exp 2 / δ ^ 5) *
            ∑ k : Fin n, c k * Real.exp (-(∑ j ∈ Finset.univ.filter (ord k), c j)) := hstep
      _ ≤ (2 * M * Real.exp 2 / δ ^ 5) * 1 := mul_le_mul_of_nonneg_left htel (by positivity)
      _ = (2 * Real.exp 2 / δ ^ 5) * M := by ring
  have hhol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) H :=
    ⟨hdiff, (2 * Real.exp 2 / δ ^ 5) * M, by positivity, hbound⟩
  refine ⟨toHInftyBanachAlg hhol, fun a ha ↦ ?_,
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun ζ ↦ hbound ζ.val ζ.property⟩
  let m : Fin n := e.symm ⟨a, ha⟩
  have hzm : z m = a := by simp [z, m]
  rw [coe_toHInftyBanachAlg_apply hhol]; dsimp only; rw [← hzm]
  dsimp only [H]
  rw [Finset.sum_eq_single m]
  · dsimp only [T]
    rw [div_self (hB_self_ne m), mul_one, sub_self, Complex.exp_zero, mul_one]
    have hden_eq : (1 - starRingEnd ℂ (z m) * z m) = ((1 - ‖z m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    have hm_lt := mem_ball_zero_iff.mp (hz_ball m)
    have h1m_ne : ((1 - ‖z m‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg (z m)])
    rw [hden_eq, div_self h1m_ne, one_pow, mul_one]
  · intro k _ hkm
    dsimp only [T, B]
    have hm_in : m ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ m⟩
    have hB0 : ∏ j ∈ Finset.univ.erase k,
        ((z m - z j) / (1 - starRingEnd ℂ (z j) * z m)) = 0 :=
      Finset.prod_eq_zero hm_in (by rw [sub_self, zero_div])
    rw [hB0, zero_div, mul_zero, zero_mul, zero_mul]
  · intro hm_not; exact absurd (Finset.mem_univ m) hm_not

/-- **Unified Arbitrary-Set Carleson–Jones Interpolation Theorem** on $H^\infty_b(B(0, 1))$:
for ANY set $S \subseteq B(0, 1)$ (empty, finite, or countably infinite) whose finite subsets
satisfy $\prod_{b \in F \setminus \{a\}} \rho(b, a) \ge \delta > 0$, and every target
$w : \mathbb{C} \to \mathbb{C}$ bounded by $M$ on $S$, there exists $h \in H^\infty_b(B(0, 1))$
with $h(z) = w(z)$ for all $z \in S$ and $\|h\| \le \frac{2 e^2}{\delta^5} M$. -/
theorem exists_hInfty_apply_eq_of_finset_prod_ge {S : Set ℂ} {w : ℂ → ℂ} {δ M : ℝ}
    (hS : S ⊆ ball (0 : ℂ) 1) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hsep : ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ S → ∀ a ∈ F,
      δ ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a)
    (hw : ∀ z ∈ S, ‖w z‖ ≤ M) :
    ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ z (hz : z ∈ S), h.val ⟨z, hS hz⟩ = w z) ∧
        ‖h‖ ≤ (2 * Real.exp 2 / δ ^ 5) * M := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨0, fun _ hz ↦ False.elim hz, ?_⟩
    rw [norm_zero]; positivity
  have hdist : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ * (1 - ‖a‖) ≤ ‖b - a‖ :=
    fun a ha b hb hab ↦ by
    have hpair := hsep {a, b} (by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
      a (Finset.mem_insert_self a {b})
    have herase : ({a, b} : Finset ℂ).erase a = {b} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, rfl | rfl⟩
        · exact absurd rfl hxa
        · rfl
      · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
    rw [herase, Finset.prod_singleton, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] at hpair
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp (hS ha)
    have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp (hS hb)
    have hden_pos :=
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hb_lt.le ha_lt
    have hden_le : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * b‖ := by
      have htri := norm_sub_le (1 - starRingEnd ℂ a * b) (-(starRingEnd ℂ a * b))
      rw [show (1 - starRingEnd ℂ a * b) - (-(starRingEnd ℂ a * b)) = 1 by ring,
        norm_one, norm_neg, norm_mul, norm_conj] at htri
      nlinarith [mul_le_mul_of_nonneg_left hb_lt.le (norm_nonneg a)]
    have h1 := (le_div_iff₀ hden_pos).mp hpair
    exact (mul_le_mul_of_nonneg_left hden_le hδ.le).trans h1
  have hS_cnt : S.Countable := by
    have hunion :
        S ⊆ ⋃ m : ℕ, S ∩ closedBall (0 : ℂ) (1 - 1 / ((m : ℝ) + 2)) := fun z hz ↦ by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp (hS hz)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - ‖z‖))
      refine Set.mem_iUnion.mpr ⟨m, hz, mem_closedBall_zero_iff.mpr ?_⟩
      have h1 : 1 / ((m : ℝ) + 2) < 1 - ‖z‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ (sub_pos.mpr hz_lt)).mp hm
        nlinarith [sub_pos.mpr hz_lt]
      linarith
    refine (Set.countable_iUnion fun m ↦ ?_).mono hunion
    let r : ℝ := 1 - 1 / ((m : ℝ) + 2)
    have hr1 : r < 1 := by
      dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
    have hη : 0 < δ * (1 - r) / 2 := by positivity
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : ℂ) r).totallyBounded
        (δ * (1 - r) / 2) hη
    have hball_sub : ∀ c : ℂ,
        (S ∩ closedBall (0 : ℂ) r ∩ ball c (δ * (1 - r) / 2)).Subsingleton := by
      rintro c a ⟨⟨haS, har⟩, hac⟩ b ⟨⟨hbS, _⟩, hbc⟩
      by_contra hab
      have h1 := hdist a haS b hbS hab
      have h2 : δ * (1 - r) ≤ δ * (1 - ‖a‖) :=
        mul_le_mul_of_nonneg_left (by linarith [mem_closedBall_zero_iff.mp har]) hδ.le
      have h3 : ‖b - a‖ < δ * (1 - r) := by
        calc ‖b - a‖ = dist b a := (dist_eq_norm b a).symm
          _ ≤ dist b c + dist c a := dist_triangle b c a
          _ < δ * (1 - r) / 2 + δ * (1 - r) / 2 :=
              add_lt_add (mem_ball.mp hbc) (by rw [dist_comm]; exact mem_ball.mp hac)
          _ = δ * (1 - r) := add_halves _
      linarith
    have hfin : (S ∩ closedBall (0 : ℂ) r).Finite := by
      refine (ht_fin.biUnion fun c _ ↦ (hball_sub c).finite).subset fun a ⟨haS, har⟩ ↦ ?_
      obtain ⟨c, hc, hac⟩ := Set.mem_iUnion₂.mp (ht_cov har)
      exact Set.mem_iUnion₂.mpr ⟨c, hc, ⟨haS, har⟩, hac⟩
    exact hfin.countable
  obtain ⟨enum, hrange⟩ := hS_cnt.exists_eq_range hSne
  have henum_mem : ∀ k, enum k ∈ S := fun k ↦ hrange ▸ Set.mem_range_self k
  let Bnd : ℝ := (2 * Real.exp 2 / δ ^ 5) * M
  have hBnd_nn : 0 ≤ Bnd := by positivity
  have hex : ∀ N : ℕ, ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ k ≤ N, h.val ⟨enum k, hS (henum_mem k)⟩ = w (enum k)) ∧ ‖h‖ ≤ Bnd :=
    fun N ↦ by
    let F_N : Finset ℂ := (Finset.range (N + 1)).image enum
    have hF_sub : (↑F_N : Set ℂ) ⊆ S := by
      intro x hx; simp only [F_N, Finset.coe_image, Set.mem_image] at hx
      rcases hx with ⟨k, _, rfl⟩; exact henum_mem k
    obtain ⟨h, hh_eq, hh_norm⟩ := exists_hInfty_apply_eq_of_finset_separated
      (hF_sub.trans hS) hδ hM (hsep F_N hF_sub) (fun a ha ↦ hw a (hF_sub ha))
    refine ⟨h, fun k hk ↦ hh_eq (enum k) (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (by omega), rfl⟩), hh_norm⟩
  choose seq hseq_eq hseq_norm using hex
  let F : ℕ → ℂ → ℂ := fun N ζ ↦ bcfZeroExtend (seq N).val ζ
  have hF_diff : ∀ N, DifferentiableOn ℂ (F N) (ball (0 : ℂ) 1) := fun N ↦ (seq N).property
  have hF_bd : TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun N ζ _ ↦
      (norm_bcfZeroExtend_le_norm (seq N) ζ).trans (hseq_norm N)
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_lim⟩ := TauCeti.montel isOpen_ball hF_diff hF_bd
  have hg_bd : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ Bnd := fun ζ hζ ↦
    le_of_tendsto (hg_lim.tendsto_at hζ).norm (Eventually.of_forall fun N ↦
      (norm_bcfZeroExtend_le_norm (seq (φ N)) ζ).trans (hseq_norm (φ N)))
  have hhol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g := ⟨hg_diff, Bnd, hBnd_nn, hg_bd⟩
  refine ⟨toHInftyBanachAlg hhol, fun z hz ↦ ?_,
    (BoundedContinuousFunction.norm_le hBnd_nn).mpr fun ζ ↦ hg_bd ζ.val ζ.property⟩
  rw [coe_toHInftyBanachAlg_apply hhol]
  obtain ⟨m, rfl⟩ : z ∈ Set.range enum := hrange ▸ hz
  have htend : Tendsto (fun N ↦ F (φ N) (enum m)) atTop (𝓝 (g (enum m))) :=
    hg_lim.tendsto_at (hS (henum_mem m))
  have hev : ∀ᶠ N in atTop, F (φ N) (enum m) = w (enum m) := by
    filter_upwards [Filter.eventually_ge_atTop m] with N hNm
    dsimp only [F]; rw [bcfZeroExtend_of_mem _ (hS (henum_mem m))]
    exact hseq_eq (φ N) m (hNm.trans (hφ_mono.id_le N))
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

end PeterJonesInterpolation

end Complex
