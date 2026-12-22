module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry

/-!
# Carleson Packing, Hyperbolic Derivative Bounds, and Carleson–Newman Factorization

This module establishes the three quantitative Blaschke-product estimates needed for Hoffman's
splitting theorem and the Guillory–Izuchi–Sarason theorem:

1. **Carleson packing & off-zero lower bound (Claim 2A)**: for any $\delta$-uniformly separated
   sequence $z$, $\sum_k (1 - \|z_k\|) \le 8 + 232 \log(1/\delta)$
   (`Complex.tsum_one_sub_norm_le_of_isUniformlySeparatedSeq`), and whenever
   $\rho_{\mathrm{ph}}(w, z_k) \ge r > 0$ for all $k$,
   $\|B(w)\| \ge \exp(-(8 + 232 \log(1/\delta)) / r)$
   (`Complex.exp_le_norm_blaschkeSeqHInfty_of_sep`).
2. **Hyperbolic derivative lower bound for interpolating Blaschke products**:
   `Complex.exists_deriv_lower_bound_of_isInterpolatingBlaschkeElement` shows that every
   non-constant interpolating Blaschke element $b$ admits constants $\eta, c > 0$ such that
   $\|b(w)\| < \eta \implies (1 - \|w\|^2) \|b'(w)\| \ge c$.
3. **Carleson-measure criterion for `IsCarlesonNewmanBlaschke`**:
   `Complex.isCarlesonNewmanBlaschke_of_carleson_bound` shows via greedy graph coloring that any
   countable Blaschke sequence with
   $\sup_{w \in \mathbb{D}} \sum_k (1 - \rho_{\mathrm{ph}}(w, z_k)^2) \le M$ decomposes into
   finitely many uniformly separated subsequences, hence yields a Carleson–Newman Blaschke product.
-/

@[expose] public section

open Set Metric Filter MeasureTheory Function
open scoped ComplexConjugate Topology

namespace Complex

section GreedyCarlesonPacking

private lemma norm_one_sub_conj_mul_le_of_arg_close {z w : ℂ} (hz1 : ‖z‖ < 1) (hw1 : ‖w‖ < 1) :
    ‖1 - starRingEnd ℂ z * w‖ ≤ (1 - ‖z‖) + (1 - ‖w‖) + |Complex.arg w - Complex.arg z| := by
  have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hconj_z : starRingEnd ℂ z = (‖z‖ : ℂ) * Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
    conv_lhs => rw [hz_polar]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring_nf
  have hprod : starRingEnd ℂ z * w =
      ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Complex.arg w - Complex.arg z : ℝ) : ℂ)) := by
    conv_lhs => rw [hconj_z, hw_polar]
    have hexp : Complex.exp (-(Complex.arg z : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg w : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((Complex.arg w - Complex.arg z : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Complex.ofReal_mul, ← hexp]; ring
  have hdecomp : 1 - starRingEnd ℂ z * w =
      ((1 - ‖z‖ * ‖w‖ : ℝ) : ℂ) -
        ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((Complex.arg w - Complex.arg z : ℝ) : ℂ)) - 1) := by
    rw [hprod]; push_cast; ring
  have h1 : 0 ≤ 1 - ‖z‖ * ‖w‖ := by
    have := mul_le_mul hz1.le hw1.le (norm_nonneg w) zero_le_one; linarith
  have h2 : 1 - ‖z‖ * ‖w‖ ≤ (1 - ‖z‖) + (1 - ‖w‖) := by
    have : 0 ≤ (1 - ‖z‖) * (1 - ‖w‖) := mul_nonneg (sub_nonneg.mpr hz1.le) (sub_nonneg.mpr hw1.le)
    nlinarith
  have h3 : ‖‖z‖ * ‖w‖‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg w))]
    exact (mul_le_mul hz1.le hw1.le (norm_nonneg w) zero_le_one).trans_eq (mul_one _)
  have hexp_le : ‖Complex.exp (Complex.I * ((Complex.arg w - Complex.arg z : ℝ) : ℂ)) - 1‖ ≤
      |Complex.arg w - Complex.arg z| := by
    simpa [Real.norm_eq_abs] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := Complex.arg w - Complex.arg z)
  rw [hdecomp]
  calc ‖((1 - ‖z‖ * ‖w‖ : ℝ) : ℂ) - ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((Complex.arg w - Complex.arg z : ℝ) : ℂ)) - 1)‖
      ≤ ‖((1 - ‖z‖ * ‖w‖ : ℝ) : ℂ)‖ +
          ‖((‖z‖ * ‖w‖ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((Complex.arg w - Complex.arg z : ℝ) : ℂ)) - 1)‖ :=
        norm_sub_le _ _
    _ = (1 - ‖z‖ * ‖w‖) + (‖z‖ * ‖w‖) *
          ‖Complex.exp (Complex.I * ((Complex.arg w - Complex.arg z : ℝ) : ℂ)) - 1‖ := by
        rw [Complex.norm_of_nonneg h1, norm_mul,
          Complex.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg w))]
    _ ≤ ((1 - ‖z‖) + (1 - ‖w‖)) + 1 * |Complex.arg w - Complex.arg z| := by
        refine add_le_add h2 ?_
        exact mul_le_mul (by rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg w))]
          at h3) hexp_le (norm_nonneg _) zero_le_one
    _ = (1 - ‖z‖) + (1 - ‖w‖) + |Complex.arg w - Complex.arg z| := by ring

private lemma sum_one_sub_pseudoHyperbolicExpr_sq_le_of_finset {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {z : ι → ℂ} {δ : ℝ} (hδ : 0 < δ) {k : ι}
    (hprod : δ ≤ ∏ j ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z j) (z k)) :
    ∑ j ∈ s.erase k, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) ≤
      2 * Real.log (1 / δ) := by
  have hsq : δ ^ 2 ≤
      Real.exp (-(∑ j ∈ s.erase k, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2))) := by
    calc δ ^ 2
        ≤ (∏ j ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z j) (z k)) ^ 2 :=
          pow_le_pow_left₀ hδ.le hprod 2
      _ = ∏ j ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2 :=
          (Finset.prod_pow _ 2 _).symm
      _ ≤ ∏ j ∈ s.erase k, Real.exp (-(1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2)) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ ?_
          linarith [Real.add_one_le_exp (-(1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2))]
      _ = Real.exp (-(∑ j ∈ s.erase k, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hlog := Real.log_le_log (pow_pos hδ 2) hsq
  rw [Real.log_pow, Real.log_exp] at hlog
  rw [one_div, Real.log_inv]
  push_cast at hlog
  linarith

private lemma greedy_disjoint_intervals {ι : Type*}
    (h : ι → ℝ) (θ : ι → ℝ) (C : ℝ)
    (hpos : ∀ i, 0 < h i)
    (hcluster : ∀ (A : Finset ι) (k : ι), k ∈ A → (∀ j ∈ A, h j ≤ h k) →
      ∑ j ∈ A.filter (fun j ↦ |θ j - θ k| ≤ 2 * h k), h j ≤ C * h k) :
    ∀ A : Finset ι, ∃ S : Finset ι, S ⊆ A ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        Disjoint (Ioo (θ i - h i) (θ i + h i)) (Ioo (θ j - h j) (θ j + h j))) ∧
      ∑ j ∈ A, h j ≤ C * ∑ k ∈ S, h k := by
  classical
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨k, hkA, hk_max⟩ := A.exists_max_image h hne
      let Ck : Finset ι := A.filter (fun j ↦ |θ j - θ k| ≤ 2 * h k)
      let R : Finset ι := A.filter (fun j ↦ ¬ |θ j - θ k| ≤ 2 * h k)
      have hk_mem_Ck : k ∈ Ck := Finset.mem_filter.mpr
        ⟨hkA, by rw [sub_self, abs_zero]; linarith [hpos k]⟩
      have hR_sub : R ⊆ A := Finset.filter_subset _ A
      have hR_lt : R.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR_sub, fun heq ↦ ?_⟩)
        have hkR : k ∈ R := heq.symm ▸ hkA
        have := (Finset.mem_filter.mp hkR).2
        exact this (by rw [sub_self, abs_zero]; linarith [hpos k])
      obtain ⟨S', hS'_sub, hS'_disj, hS'_sum⟩ := ih R.card hR_lt R rfl
      have hk_not_S' : k ∉ S' := fun hkS' ↦
        (Finset.mem_filter.mp (hS'_sub hkS')).2 (by rw [sub_self, abs_zero]; linarith [hpos k])
      refine ⟨insert k S', Finset.insert_subset hkA (hS'_sub.trans hR_sub), ?_, ?_⟩
      · intro i hi j hj hij
        have hdisj_k : ∀ m ∈ S',
            Disjoint (Ioo (θ k - h k) (θ k + h k)) (Ioo (θ m - h m) (θ m + h m)) := by
          intro m hm
          have hmR := hS'_sub hm
          have hfar : 2 * h k < |θ m - θ k| := lt_of_not_ge (Finset.mem_filter.mp hmR).2
          have hle : h m ≤ h k := hk_max m (hR_sub hmR)
          rw [Set.disjoint_left]
          intro x hx1 hx2
          rcases lt_or_ge (θ m - θ k) 0 with hneg | hnn
          · rw [abs_of_neg hneg] at hfar; linarith [hx1.1, hx2.2]
          · rw [abs_of_nonneg hnn] at hfar; linarith [hx1.2, hx2.1]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact absurd rfl hij
          · exact hdisj_k j hj'
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact (hdisj_k i hi').symm
          · exact hS'_disj i hi' j hj' hij
      · have hpart : ∑ j ∈ A, h j = ∑ j ∈ Ck, h j + ∑ j ∈ R, h j :=
          (Finset.sum_filter_add_sum_filter_not A (fun j ↦ |θ j - θ k| ≤ 2 * h k) h).symm
        have hCk_le : ∑ j ∈ Ck, h j ≤ C * h k := hcluster A k hkA hk_max
        rw [hpart, Finset.sum_insert hk_not_S', mul_add]
        exact add_le_add hCk_le hS'_sum

/-- Carleson packing bound for any finite $\delta$-uniformly separated set in $B(0, 1)$. -/
lemma sum_one_sub_norm_le_of_finset_separated {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {z : ι → ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hz : ∀ k ∈ s, ‖z k‖ < 1)
    (hsep : ∀ k ∈ s, δ ≤ ∏ j ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z j) (z k)) :
    ∑ k ∈ s, (1 - ‖z k‖) ≤ 8 + 232 * Real.log (1 / δ) := by
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hδ0 |>.mpr hδ1)
  let s₀ : Finset ι := s.filter (fun k ↦ ‖z k‖ < 1 / 2)
  let s₁ : Finset ι := s.filter (fun k ↦ ¬ ‖z k‖ < 1 / 2)
  have hsplit : ∑ k ∈ s, (1 - ‖z k‖) = ∑ k ∈ s₀, (1 - ‖z k‖) + ∑ k ∈ s₁, (1 - ‖z k‖) :=
    (Finset.sum_filter_add_sum_filter_not s (fun k ↦ ‖z k‖ < 1 / 2) (fun k ↦ 1 - ‖z k‖)).symm
  -- Part 1: Points inside `‖z k‖ < 1 / 2`.
  have hs₀_le : ∑ k ∈ s₀, (1 - ‖z k‖) ≤ 1 + 8 * Real.log (1 / δ) := by
    rcases s₀.eq_empty_or_nonempty with h0 | ⟨k₀, hk₀⟩
    · rw [h0, Finset.sum_empty]; linarith
    · have hk₀s : k₀ ∈ s := (Finset.mem_filter.mp hk₀).1
      have hk₀_lt : ‖z k₀‖ < 1 / 2 := (Finset.mem_filter.mp hk₀).2
      have hterm_ge : ∀ j ∈ s₀.erase k₀,
          (1 / 4 : ℝ) ≤ 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k₀) ^ 2 := by
        intro j hj
        have hjs₀ : j ∈ s₀ := Finset.mem_of_mem_erase hj
        have hj_lt : ‖z j‖ < 1 / 2 := (Finset.mem_filter.mp hjs₀).2
        rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq (hz j (Finset.mem_filter.mp hjs₀).1)
          (hz k₀ hk₀s)]
        have hden : ‖1 - starRingEnd ℂ (z k₀) * z j‖ ≤ 5 / 4 := by
          calc ‖1 - starRingEnd ℂ (z k₀) * z j‖
              ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (z k₀) * z j‖ := norm_sub_le _ _
            _ = 1 + ‖z k₀‖ * ‖z j‖ := by rw [norm_one, norm_mul, norm_conj]
            _ ≤ 1 + (1 / 2) * (1 / 2) := by
                nlinarith [norm_nonneg (z k₀), norm_nonneg (z j)]
            _ = 5 / 4 := by norm_num
        have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          (hz j (Finset.mem_filter.mp hjs₀).1).le (hz k₀ hk₀s)
        rw [le_div_iff₀ (pow_pos hden_pos 2)]
        have hnum_ge : (3 / 4 : ℝ) * (3 / 4) ≤ (1 - ‖z j‖ ^ 2) * (1 - ‖z k₀‖ ^ 2) := by
          have hj1 : (3 / 4 : ℝ) ≤ 1 - ‖z j‖ ^ 2 := by nlinarith [norm_nonneg (z j)]
          have hk1 : (3 / 4 : ℝ) ≤ 1 - ‖z k₀‖ ^ 2 := by nlinarith [norm_nonneg (z k₀)]
          nlinarith
        have hden_sq : ‖1 - starRingEnd ℂ (z k₀) * z j‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
          pow_le_pow_left₀ hden_pos.le hden 2
        nlinarith
      have hsub_er : s₀.erase k₀ ⊆ s.erase k₀ :=
        Finset.erase_subset_erase k₀ (Finset.filter_subset _ s)
      have hcard_er : ((s₀.erase k₀).card : ℝ) * (1 / 4) ≤ 2 * Real.log (1 / δ) := by
        calc ((s₀.erase k₀).card : ℝ) * (1 / 4)
            = ∑ _j ∈ s₀.erase k₀, (1 / 4 : ℝ) := by simp [Finset.sum_const]
          _ ≤ ∑ j ∈ s₀.erase k₀, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k₀) ^ 2) :=
              Finset.sum_le_sum hterm_ge
          _ ≤ ∑ j ∈ s.erase k₀, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k₀) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun j hj _ ↦ by
                have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
                  (hz j (Finset.mem_of_mem_erase hj)) (hz k₀ hk₀s)
                have hnn := TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z k₀)
                nlinarith
          _ ≤ 2 * Real.log (1 / δ) :=
              sum_one_sub_pseudoHyperbolicExpr_sq_le_of_finset hδ0 (hsep k₀ hk₀s)
      have hsum_le_card : ∑ k ∈ s₀, (1 - ‖z k‖) ≤ (s₀.card : ℝ) := by
        calc ∑ k ∈ s₀, (1 - ‖z k‖)
            ≤ ∑ _k ∈ s₀, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by linarith [norm_nonneg (z k)]
          _ = (s₀.card : ℝ) := by simp
      have hcard_eq : (s₀.card : ℝ) = ((s₀.erase k₀).card : ℝ) + 1 := by
        have := Finset.card_erase_add_one hk₀
        exact_mod_cast this.symm
      linarith
  -- Part 2: Points with `1 / 2 ≤ ‖z k‖ < 1` via greedy disjoint real intervals in `(-2π, 2π)`.
  have hs₁_le : ∑ k ∈ s₁, (1 - ‖z k‖) ≤ 7 * (1 + 32 * Real.log (1 / δ)) := by
    let h : ι → ℝ := fun k ↦ if k ∈ s₁ then 1 - ‖z k‖ else 1
    let θ : ι → ℝ := fun k ↦ Complex.arg (z k)
    let C : ℝ := 1 + 32 * Real.log (1 / δ)
    have hC : 0 ≤ C := by dsimp only [C]; linarith
    have hpos : ∀ k, 0 < h k := fun k ↦ by
      dsimp only [h]
      split_ifs with hk
      · exact sub_pos.mpr (hz k (Finset.mem_filter.mp hk).1)
      · exact zero_lt_one
    have hcluster : ∀ (A : Finset ι) (k : ι), k ∈ A → (∀ j ∈ A, h j ≤ h k) →
        A ⊆ s₁ →
        ∑ j ∈ A.filter (fun j ↦ |θ j - θ k| ≤ 2 * h k), h j ≤ C * h k := by
      intro A k hkA hk_max hAs₁
      have hks₁ : k ∈ s₁ := hAs₁ hkA
      have hks : k ∈ s := (Finset.mem_filter.mp hks₁).1
      have hzk_ge : 1 / 2 ≤ ‖z k‖ := not_lt.mp (Finset.mem_filter.mp hks₁).2
      have hzk_lt : ‖z k‖ < 1 := hz k hks
      have hhk : h k = 1 - ‖z k‖ := by simp only [h, hks₁, ↓reduceIte]
      have hhk_pos : 0 < h k := hpos k
      let Ck : Finset ι := A.filter (fun j ↦ |θ j - θ k| ≤ 2 * h k)
      have hk_in : k ∈ Ck := Finset.mem_filter.mpr ⟨hkA, by rw [sub_self, abs_zero]; linarith⟩
      have hsum_er : ∑ j ∈ Ck.erase k, h j ≤ 32 * Real.log (1 / δ) * h k := by
        have hterm : ∀ j ∈ Ck.erase k,
            h j / (16 * h k) ≤ 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2 := by
          intro j hj
          have hjCk : j ∈ Ck := Finset.mem_of_mem_erase hj
          have hjA : j ∈ A := (Finset.mem_filter.mp hjCk).1
          have hjs₁ : j ∈ s₁ := hAs₁ hjA
          have hjs : j ∈ s := (Finset.mem_filter.mp hjs₁).1
          have hzj_ge : 1 / 2 ≤ ‖z j‖ := not_lt.mp (Finset.mem_filter.mp hjs₁).2
          have hzj_lt : ‖z j‖ < 1 := hz j hjs
          have hhj : h j = 1 - ‖z j‖ := by simp only [h, hjs₁, ↓reduceIte]
          have hhj_le : h j ≤ h k := hk_max j hjA
          have harg : |θ j - θ k| ≤ 2 * h k := (Finset.mem_filter.mp hjCk).2
          have hden_le : ‖1 - starRingEnd ℂ (z k) * z j‖ ≤ 4 * h k := by
            have h1 := norm_one_sub_conj_mul_le_of_arg_close hzk_lt hzj_lt
            rw [hhk] at harg ⊢
            rw [hhk, hhj] at hhj_le
            dsimp only [θ] at harg
            linarith
          have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
            hzj_lt.le hzk_lt
          rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq hzj_lt hzk_lt,
            div_le_div_iff₀ (by positivity) (pow_pos hden_pos 2)]
          have hden_sq : ‖1 - starRingEnd ℂ (z k) * z j‖ ^ 2 ≤ 16 * h k ^ 2 := by
            have := pow_le_pow_left₀ hden_pos.le hden_le 2
            nlinarith
          have hnum_ge : h j * h k ≤ (1 - ‖z j‖ ^ 2) * (1 - ‖z k‖ ^ 2) := by
            rw [hhj, hhk]
            have h1 : 1 - ‖z j‖ ≤ 1 - ‖z j‖ ^ 2 := by nlinarith [norm_nonneg (z j)]
            have h2 : 1 - ‖z k‖ ≤ 1 - ‖z k‖ ^ 2 := by nlinarith [norm_nonneg (z k)]
            exact mul_le_mul h1 h2 (sub_nonneg.mpr hzk_lt.le) (by nlinarith [norm_nonneg (z j)])
          have hmul1 : h j * ‖1 - starRingEnd ℂ (z k) * z j‖ ^ 2 ≤ h j * (16 * h k ^ 2) :=
            mul_le_mul_of_nonneg_left hden_sq (hpos j).le
          have hmul2 : (16 * h k) * (h j * h k) ≤
              (16 * h k) * ((1 - ‖z j‖ ^ 2) * (1 - ‖z k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hnum_ge (by positivity)
          linarith [show h j * (16 * h k ^ 2) = (16 * h k) * (h j * h k) by ring]
        have hsub : Ck.erase k ⊆ s.erase k :=
          Finset.erase_subset_erase k ((Finset.filter_subset _ A).trans
            (hAs₁.trans (Finset.filter_subset _ s)))
        have hsum_div : (∑ j ∈ Ck.erase k, h j) / (16 * h k) ≤ 2 * Real.log (1 / δ) := by
          rw [Finset.sum_div]
          calc ∑ j ∈ Ck.erase k, h j / (16 * h k)
              ≤ ∑ j ∈ Ck.erase k, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) :=
                Finset.sum_le_sum hterm
            _ ≤ ∑ j ∈ s.erase k, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ by
                  have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
                    (hz j (Finset.mem_of_mem_erase hj)) hzk_lt
                  have hnn := TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z k)
                  nlinarith
            _ ≤ 2 * Real.log (1 / δ) :=
                sum_one_sub_pseudoHyperbolicExpr_sq_le_of_finset hδ0 (hsep k hks)
        have h16 := (div_le_iff₀ (by positivity : 0 < 16 * h k)).mp hsum_div
        linarith
      have hsum_Ck : ∑ j ∈ Ck, h j = h k + ∑ j ∈ Ck.erase k, h j :=
        (Finset.add_sum_erase Ck h hk_in).symm
      rw [hsum_Ck]; dsimp only [C]; linarith
    -- Run greedy interval selection on subtypes of `s₁` so `A ⊆ s₁` is automatic.
    let h' : s₁ → ℝ := fun k ↦ h k.val
    let θ' : s₁ → ℝ := fun k ↦ θ k.val
    obtain ⟨S, _, hS_disj, hS_sum⟩ := greedy_disjoint_intervals h' θ' C
      (fun k ↦ hpos k.val) (fun A k hkA hk_max ↦ by
        let A' : Finset ι := A.image Subtype.val
        have hA'_sub : A' ⊆ s₁ := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.property
        have hsum_eq : ∑ j ∈ A.filter (fun j ↦ |θ' j - θ' k| ≤ 2 * h' k), h' j =
            ∑ j ∈ A'.filter (fun j ↦ |θ j - θ k.val| ≤ 2 * h k.val), h j := by
          have himg : (A.filter (fun j ↦ |θ' j - θ' k| ≤ 2 * h' k)).image Subtype.val =
              A'.filter (fun j ↦ |θ j - θ k.val| ≤ 2 * h k.val) := by
            ext x; simp [A', θ', h']
          rw [← himg, Finset.sum_image (fun _ _ _ _ heq ↦ Subtype.ext heq)]
        rw [hsum_eq]
        exact hcluster A' k.val (Finset.mem_image_of_mem _ hkA) (fun j hj ↦ by
          rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩; exact hk_max a ha) hA'_sub)
      Finset.univ
    -- Measure of pairwise disjoint open intervals `Ioo (θ k - h k) (θ k + h k) ⊆ Ioo (-2π) (2π)`.
    have hvol_S : ∑ k ∈ S, h' k ≤ 2 * Real.pi := by
      have hsub_union : (⋃ k ∈ S, Ioo (θ' k - h' k) (θ' k + h' k)) ⊆
          Ioo (-(2 * Real.pi)) (2 * Real.pi) := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨k, _, hxk⟩
        have harg_gt : -Real.pi < θ' k := Complex.neg_pi_lt_arg (z k.val)
        have harg_le : θ' k ≤ Real.pi := Complex.arg_le_pi (z k.val)
        have hhk_le : h' k ≤ 1 / 2 := by
          dsimp only [h', h]; simp only [k.property, ↓reduceIte]
          linarith [not_lt.mp (Finset.mem_filter.mp k.property).2]
        have hpi : (1 / 2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
        exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
      have hmeas_union : volume (⋃ k ∈ S, Ioo (θ' k - h' k) (θ' k + h' k)) =
          ∑ k ∈ S, ENNReal.ofReal (2 * h' k) := by
        rw [MeasureTheory.measure_biUnion_finset (fun i hi j hj hij ↦ hS_disj i hi j hj hij)
          (fun _ _ ↦ measurableSet_Ioo)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.volume_Ioo]
        congr 1; ring
      have hle_enn : (∑ k ∈ S, ENNReal.ofReal (2 * h' k)) ≤ ENNReal.ofReal (4 * Real.pi) := by
        rw [← hmeas_union]
        calc volume (⋃ k ∈ S, Ioo (θ' k - h' k) (θ' k + h' k))
            ≤ volume (Ioo (-(2 * Real.pi)) (2 * Real.pi)) := measure_mono hsub_union
          _ = ENNReal.ofReal (4 * Real.pi) := by rw [Real.volume_Ioo]; congr 1; ring
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by linarith [hpos k.val])] at hle_enn
      have hsum2 : ∑ k ∈ S, 2 * h' k ≤ 4 * Real.pi :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
      rw [← Finset.mul_sum] at hsum2
      linarith
    have hsum_s₁_eq : ∑ k ∈ s₁, (1 - ‖z k‖) = ∑ k : s₁, h' k := by
      rw [← Finset.sum_coe_sort s₁ (fun k ↦ 1 - ‖z k‖)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [h', h, k.property, ↓reduceIte]
    have h2pi_le : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    rw [hsum_s₁_eq]
    calc ∑ k : s₁, h' k
        ≤ C * ∑ k ∈ S, h' k := hS_sum
      _ ≤ C * (2 * Real.pi) := mul_le_mul_of_nonneg_left hvol_S hC
      _ ≤ C * 7 := mul_le_mul_of_nonneg_left h2pi_le hC
      _ = 7 * (1 + 32 * Real.log (1 / δ)) := by dsimp only [C]; ring
  linarith

/-- Universal Carleson packing bound for any $\delta$-uniformly separated sequence in $B(0, 1)$. -/
theorem tsum_one_sub_norm_le_of_isUniformlySeparatedSeq {ι : Type*} {z : ι → ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hz : ∀ k, z k ∈ ball (0 : ℂ) 1)
    (hsep : ∀ k : ι,
      (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) :
    (∑' k : ι, (1 - ‖z k‖)) ≤ 8 + 232 * Real.log (1 / δ) := by
  have hz_bl : IsBlaschkeSeq z := (IsUniformlySeparatedSeq.isBlaschkeSeq ⟨hz, δ, hδ0, hsep⟩)
  refine hz_bl.2.tsum_le_of_sum_le fun s ↦ ?_
  classical
  refine sum_one_sub_norm_le_of_finset_separated hδ0 hδ1
    (fun k _ ↦ mem_ball_zero_iff.mp (hz k)) fun k hk ↦ ?_
  obtain ⟨hm, hge⟩ := hsep k
  have hprod_le : (∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ≤
      ∏ j ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
    let s' : Finset {j : ι // j ≠ k} := (s.erase k).attach.map
      ⟨fun j : {x // x ∈ s.erase k} ↦
          (⟨j.val, Finset.ne_of_mem_erase j.property⟩ : {j : ι // j ≠ k}),
        fun a b h ↦ Subtype.ext (congrArg (Subtype.val : {j : ι // j ≠ k} → ι) h)⟩
    have hs'_eq : ∏ j ∈ s', TauCeti.pseudoHyperbolicExpr (z j.val) (z k) =
        ∏ j ∈ s.erase k, TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
      simp only [s', Finset.prod_map]
      exact Finset.prod_attach (s.erase k) (fun j ↦ TauCeti.pseudoHyperbolicExpr (z j) (z k))
    rw [← hs'_eq]
    refine le_of_tendsto hm.hasProd ?_
    filter_upwards [Filter.eventually_ge_atTop s'] with t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
      (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg (z j.val) (z k))
      (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp (hz j.val)) (mem_ball_zero_iff.mp (hz k))).le)
  exact hge.trans hprod_le

/-- **Claim 2A (Off-zero lower bound for interpolating Blaschke products)**: if $z$ is
$\delta$-uniformly separated ($\delta \in (0, 1]$) and $\rho_{\mathrm{ph}}(w, z_k) \ge r > 0$ for
all $k$, then $\|B(w)\| \ge \exp(-(8 + 232 \log(1/\delta)) / r)$. -/
theorem exp_le_norm_blaschkeSeqHInfty_of_sep {ι : Type*} (u : Circle) {z : ι → ℂ} {δ r : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r)
    (hz : ∀ k, z k ∈ ball (0 : ℂ) 1)
    (hsep : ∀ k : ι,
      (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k))
    {w : ball (0 : ℂ) 1} (hfar : ∀ k : ι, r ≤ TauCeti.pseudoHyperbolicExpr w.val (z k)) :
    Real.exp (-((8 + 232 * Real.log (1 / δ)) / r)) ≤
      ‖(blaschkeSeqHInfty u (IsUniformlySeparatedSeq.isBlaschkeSeq ⟨hz, δ, hδ0, hsep⟩)).val w‖ := by
  have hw1 : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  let z' : ι → ℂ := fun k ↦ (z k - w.val) / (1 - starRingEnd ℂ w.val * z k)
  have hz'_ball : ∀ k, z' k ∈ ball (0 : ℂ) 1 := fun k ↦
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw1 (hz k)
  have hz'_norm : ∀ k, ‖z' k‖ = TauCeti.pseudoHyperbolicExpr w.val (z k) := fun k ↦ by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
  have hz'_sep : ∀ k : ι,
      (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z' j.val) (z' k)) ∧
        δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z' j.val) (z' k) := by
    intro k
    have heq : (fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z' j.val) (z' k)) =
        (fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) := by
      ext j
      exact TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one hw1
        (hz j.val) (hz k)
    rw [heq]; exact hsep k
  have hsum_le : (∑' k : ι, (1 - TauCeti.pseudoHyperbolicExpr w.val (z k))) ≤
      8 + 232 * Real.log (1 / δ) := by
    have h1 := tsum_one_sub_norm_le_of_isUniformlySeparatedSeq hδ0 hδ1 hz'_ball hz'_sep
    simpa only [hz'_norm] using h1
  have hz_bl : IsBlaschkeSeq z := IsUniformlySeparatedSeq.isBlaschkeSeq ⟨hz, δ, hδ0, hsep⟩
  have hsum_1sub : Summable (fun k : ι ↦ 1 - TauCeti.pseudoHyperbolicExpr w.val (z k)) := by
    have h1 := (IsUniformlySeparatedSeq.isBlaschkeSeq ⟨hz'_ball, δ, hδ0, hz'_sep⟩).2
    simpa only [hz'_norm] using h1
  rw [norm_blaschkeSeqHInfty_apply]
  have hm := multipliable_pseudoHyperbolicExpr hz_bl w.property
  refine ge_of_tendsto hm.hasProd (Eventually.of_forall fun s ↦ ?_)
  have hstep : ∀ k ∈ s,
      Real.exp (-((1 - TauCeti.pseudoHyperbolicExpr w.val (z k)) / r)) ≤
        TauCeti.pseudoHyperbolicExpr w.val (z k) := by
    intro k _
    set t := TauCeti.pseudoHyperbolicExpr w.val (z k)
    have ht_pos : 0 < t := hr.trans_le (hfar k)
    have h1_sub_nn : 0 ≤ 1 - t := sub_nonneg.mpr
      (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1 (mem_ball_zero_iff.mp (hz k))).le
    have hlog_inv : Real.log (1 / t) ≤ (1 - t) / r := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos ht_pos)
      have h2 : 1 / t - 1 = (1 - t) / t := by field_simp [ht_pos.ne']
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_left h1_sub_nn hr (hfar k))
    rw [one_div, Real.log_inv] at hlog_inv
    calc Real.exp (-((1 - t) / r))
        ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr (by linarith)
      _ = t := Real.exp_log ht_pos
  have hs_le : (∑ k ∈ s, (1 - TauCeti.pseudoHyperbolicExpr w.val (z k))) ≤
      8 + 232 * Real.log (1 / δ) :=
    (hsum_1sub.sum_le_tsum s fun k _ ↦ sub_nonneg.mpr
      (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1
        (mem_ball_zero_iff.mp (hz k))).le).trans hsum_le
  calc Real.exp (-((8 + 232 * Real.log (1 / δ)) / r))
      ≤ Real.exp (-((∑ k ∈ s, (1 - TauCeti.pseudoHyperbolicExpr w.val (z k))) / r)) :=
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hs_le hr.le))
    _ = ∏ k ∈ s, Real.exp (-((1 - TauCeti.pseudoHyperbolicExpr w.val (z k)) / r)) := by
        rw [← Real.exp_sum]; congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    _ ≤ ∏ k ∈ s, TauCeti.pseudoHyperbolicExpr w.val (z k) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hstep

end GreedyCarlesonPacking

section HyperbolicDerivativeLowerBound

private lemma hyperbolic_deriv_le_one_of_norm_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hle : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t : ℝ := 1 / (1 + ε)
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
  let g : ℂ → ℂ := fun w ↦ (t : ℂ) * f w
  have hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := (differentiableOn_const _).mul hf
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]; dsimp only [g]
    rw [norm_mul, Complex.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left (hle w hw) ht0.le).trans_lt (by linarith)
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg_hol hg_maps hz
  have hg_at : HasDerivAt g ((t : ℂ) * deriv f z) z :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul (t : ℂ)
  have hdg : ‖deriv g z‖ = t * ‖deriv f z‖ := by
    rw [hg_at.deriv, norm_mul, Complex.norm_of_nonneg ht0.le]
  have hgz1 : 0 < 1 - ‖g z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hg_maps hz))
  have hgz_le : 1 - ‖g z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (g z)]
  have hsp2 : (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤ 1 - ‖g z‖ ^ 2 := by
    rw [div_le_div_iff₀ hgz1 h1z, one_mul] at hsp; linarith
  have hsp3 : t * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) ≤ 1 := by
    rw [hdg] at hsp2; linarith
  have hmul := mul_le_mul_of_nonneg_left hsp3 (by linarith : 0 ≤ 1 + ε)
  have hcancel : (1 + ε) * t = 1 := by
    dsimp only [t]; field_simp [(by linarith : (0 : ℝ) < 1 + ε).ne']
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
  exact hmul

private lemma norm_deriv_normalizedBlaschkeFactor {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    (1 - ‖w‖ ^ 2) * ‖deriv (normalizedBlaschkeFactor a) w‖ =
      1 - TauCeti.pseudoHyperbolicExpr w a ^ 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    have hfun : normalizedBlaschkeFactor 0 = id := funext normalizedBlaschkeFactor_zero
    rw [hfun, deriv_id, norm_one, mul_one, TauCeti.pseudoHyperbolicExpr_zero_right]
  · have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw.le ha
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
    have hfun : normalizedBlaschkeFactor a =
        fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)) :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha0
    have hd_num : HasDerivAt (fun z : ℂ ↦ a - z) (-1) w :=
      (hasDerivAt_id w).const_sub a
    have hd_den : HasDerivAt (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) (-(starRingEnd ℂ a)) w := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - starRingEnd ℂ a * z)
          (0 - starRingEnd ℂ a * 1) w :=
        (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul (starRingEnd ℂ a))
      simpa only [zero_sub, mul_one] using h1
    have hd_quot : HasDerivAt (fun z : ℂ ↦ (a - z) / (1 - starRingEnd ℂ a * z))
        (((-1) * (1 - starRingEnd ℂ a * w) - (a - w) * (-(starRingEnd ℂ a))) /
          (1 - starRingEnd ℂ a * w) ^ 2) w := hd_num.div hd_den hden
    have hd_all : HasDerivAt
        (fun z : ℂ ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - z) / (1 - starRingEnd ℂ a * z)))
        ((starRingEnd ℂ a / (‖a‖ : ℂ)) *
          (((-1) * (1 - starRingEnd ℂ a * w) - (a - w) * (-(starRingEnd ℂ a))) /
            (1 - starRingEnd ℂ a * w) ^ 2)) w :=
      hd_quot.const_mul (starRingEnd ℂ a / (‖a‖ : ℂ))
    have hnum_simp : (-1) * (1 - starRingEnd ℂ a * w) - (a - w) * (-(starRingEnd ℂ a)) =
        -(((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) := by
      have hca : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := by rw [Complex.mul_conj']
      push_cast; linear_combination hca
    rw [hfun, hd_all.deriv, hnum_simp, norm_mul, hunit, one_mul, norm_div, norm_neg,
      Complex.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le, norm_pow,
      TauCeti.one_sub_pseudoHyperbolicExpr_sq hw ha, mul_div_assoc]

lemma hyperbolic_deriv_ge_of_isUniformlySeparatedSeq {ι : Type*} (u : Circle) {z : ι → ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hz : ∀ k, z k ∈ ball (0 : ℂ) 1)
    (hsep : ∀ k : ι,
      (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k))
    {k : ι} {w : ball (0 : ℂ) 1}
    (hclose : TauCeti.pseudoHyperbolicExpr w.val (z k) ≤ δ / 8) :
    δ / 4 ≤ (1 - ‖w.val‖ ^ 2) *
      ‖deriv (bcfZeroExtend (blaschkeSeqHInfty u
        (IsUniformlySeparatedSeq.isBlaschkeSeq ⟨hz, δ, hδ0, hsep⟩)).val) w.val‖ := by
  let hz_bl : IsBlaschkeSeq z := IsUniformlySeparatedSeq.isBlaschkeSeq ⟨hz, δ, hδ0, hsep⟩
  let B : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSeqHInfty u hz_bl
  let bk : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSubProd u hz_bl ({k}ᶜ : Set ι)
  let α : ℂ → ℂ := normalizedBlaschkeFactor (z k)
  let g : ℂ → ℂ := bcfZeroExtend bk.val
  have hzk : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz k)
  have hw1 : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  have h1w : 0 < 1 - ‖w.val‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1
  have hev : bcfZeroExtend B.val =ᶠ[𝓝 w.val] fun ζ ↦ α ζ * g ζ := by
    filter_upwards [isOpen_ball.mem_nhds w.property] with ζ hζ
    dsimp only [g]
    rw [bcfZeroExtend_of_mem B.val hζ, bcfZeroExtend_of_mem bk.val hζ]
    have hsplit := blaschkeSubProd_singleton_mul_sdiff u hz_bl (S := Set.univ) (Set.mem_univ k)
      ⟨ζ, hζ⟩
    rw [blaschkeSubProd_univ] at hsplit
    have hcompl : (Set.univ \ {k} : Set ι) = {k}ᶜ := by ext j; simp
    rw [hcompl] at hsplit
    exact hsplit
  have hα_d : DifferentiableAt ℂ α w.val := by
    have hd : DifferentiableOn ℂ α (ball (0 : ℂ) 1) := by
      by_cases hk0 : z k = 0
      · rw [show α = id from funext fun ζ ↦ by simp [α, hk0]]
        exact differentiableOn_id
      · rw [show α = fun ζ ↦ (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
            ((z k - ζ) / (1 - starRingEnd ℂ (z k) * ζ)) from
            funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
        exact (differentiableOn_const _).mul
          (((differentiableOn_const _).sub differentiableOn_id).div
            ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
            fun _ hζ ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ (hz k))
    exact hd.differentiableAt (isOpen_ball.mem_nhds w.property)
  have hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := (isBoundedHolomorphicOn_bcfZeroExtend bk).1
  have hg_d : DifferentiableAt ℂ g w.val :=
      hg_hol.differentiableAt (isOpen_ball.mem_nhds w.property)
  have hg_le : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 := fun ζ hζ ↦ by
    dsimp only [g]
    rw [bcfZeroExtend_of_mem bk.val hζ]
    exact (BoundedContinuousFunction.norm_coe_le_norm bk.val ⟨ζ, hζ⟩).trans
      (norm_blaschkeSeqHInfty_le_one u (hz_bl.subtype _))
  -- Lower bound `‖g w.1‖ ≥ 7 δ / 8` via Schwarz–Pick on `g` between `w.1` and `z k`.
  have hgzk_ge : δ ≤ ‖g (z k)‖ := by
    dsimp only [g]
    rw [bcfZeroExtend_of_mem bk.val (hz k)]
    dsimp only [bk]
    rw [norm_blaschkeSubProd_apply]
    have hcomm : (fun j : ({k}ᶜ : Set ι) ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.val)) =
        (fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) := by
      ext j; exact TauCeti.pseudoHyperbolicExpr_comm _ _
    rw [hcomm]; exact (hsep k).2
  have hgw_ge : 7 * δ / 8 ≤ ‖g w.val‖ := by
    by_cases hgw_lt : ‖g w.val‖ < 1
    · by_cases hgzk_lt : ‖g (z k)‖ < 1
      · have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
          intro ζ hζ
          rcases lt_or_eq_of_le (hg_le ζ hζ) with hlt | heq
          · exact mem_ball_zero_iff.mpr hlt
          · exfalso
            have hmax : IsMaxOn (fun u ↦ ‖g u‖) (ball (0 : ℂ) 1) ζ :=
              fun u hu ↦ (hg_le u hu).trans_eq heq.symm
            have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
              (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_hol hζ hmax
            have := congrArg norm (hconst w.property)
            simp only [Function.const_apply] at this; linarith
        have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_hol hg_maps w.property (hz k)
        have hdiff_le : ‖g (z k)‖ - ‖g w.val‖ ≤
            TauCeti.pseudoHyperbolicExpr (g w.val) (g (z k)) := by
          have h1 := TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one
            hgw_lt hgzk_lt
          have hden : 1 - ‖g w.val‖ * ‖g (z k)‖ ≤ 1 := by
            nlinarith [norm_nonneg (g w.val), norm_nonneg (g (z k))]
          have hden_pos : 0 < 1 - ‖g w.val‖ * ‖g (z k)‖ := by
            nlinarith [norm_nonneg (g w.val), norm_nonneg (g (z k))]
          have h2 : |‖g w.val‖ - ‖g (z k)‖| ≤
              TauCeti.pseudoHyperbolicExpr (g w.val) (g (z k)) * (1 - ‖g w.val‖ * ‖g (z k)‖) :=
            (div_le_iff₀ hden_pos).mp h1
          have h3 : ‖g (z k)‖ - ‖g w.val‖ ≤ |‖g w.val‖ - ‖g (z k)‖| := by
            rw [abs_sub_comm]; exact le_abs_self _
          nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg (g w.val) (g (z k))]
        linarith
      · have hgzk_eq : ‖g (z k)‖ = 1 := le_antisymm (hg_le (z k) (hz k)) (not_lt.mp hgzk_lt)
        have hmax : IsMaxOn (fun u ↦ ‖g u‖) (ball (0 : ℂ) 1) (z k) :=
          fun u hu ↦ (hg_le u hu).trans_eq hgzk_eq.symm
        have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_hol (hz k) hmax
        have := congrArg norm (hconst w.property)
        simp only [Function.const_apply] at this; linarith
    · linarith
  -- Product rule estimate at `w.1`.
  have hd_eq : deriv (bcfZeroExtend B.val) w.val =
      deriv α w.val * g w.val + α w.val * deriv g w.val := by
    have hmul : HasDerivAt (fun ζ ↦ α ζ * g ζ) (deriv α w.val * g w.val +
        α w.val * deriv g w.val) w.val :=
      hα_d.hasDerivAt.mul hg_d.hasDerivAt
    rw [hev.deriv_eq, hmul.deriv]
  have hdα_ge : (1 / 2 : ℝ) ≤ (1 - ‖w.val‖ ^ 2) * ‖deriv α w.val‖ := by
    rw [norm_deriv_normalizedBlaschkeFactor hzk hw1]
    have hsq : TauCeti.pseudoHyperbolicExpr w.val (z k) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) (by linarith) 2
    linarith
  have hdg_le : (1 - ‖w.val‖ ^ 2) * ‖deriv g w.val‖ ≤ 1 :=
    hyperbolic_deriv_le_one_of_norm_le_one hg_hol hg_le w.property
  have hα_le : ‖α w.val‖ ≤ δ / 8 := by
    dsimp only [α]; rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]; exact hclose
  have htri := norm_sub_norm_le (deriv α w.val * g w.val) (-(α w.val * deriv g w.val))
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul] at htri
  rw [hd_eq]
  have h1 : (1 - ‖w.val‖ ^ 2) * (‖deriv α w.val‖ * ‖g w.val‖) ≥ (1 / 2) * (7 * δ / 8) := by
    rw [← mul_assoc]
    exact mul_le_mul hdα_ge hgw_ge (by positivity) (by positivity)
  have h2 : (1 - ‖w.val‖ ^ 2) * (‖α w.val‖ * ‖deriv g w.val‖) ≤ δ / 8 := by
    calc (1 - ‖w.val‖ ^ 2) * (‖α w.val‖ * ‖deriv g w.val‖)
        = ‖α w.val‖ * ((1 - ‖w.val‖ ^ 2) * ‖deriv g w.val‖) := by ring
      _ ≤ (δ / 8) * 1 := mul_le_mul hα_le hdg_le (by positivity) (by positivity)
      _ = δ / 8 := mul_one _
  have h3 := mul_le_mul_of_nonneg_left htri h1w.le
  linarith

/-- Unified derivative lower bound for any non-constant interpolating Blaschke element $b$:
there exist $\eta, c > 0$ such that $\|b(w)\| < \eta \implies (1 - \|w\|^2)\|b'(w)\| \ge c$. -/
theorem exists_deriv_lower_bound_of_isInterpolatingBlaschkeElement
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsInterpolatingBlaschkeElement b)
    (hzero : ∃ w : ball (0 : ℂ) 1, b.val w = 0) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧
      ∀ w : ball (0 : ℂ) 1, ‖b.val w‖ < η →
        c ≤ (1 - ‖w.val‖ ^ 2) * ‖deriv (bcfZeroExtend b.val) w.val‖ := by
  -- Reduce both branches of `IsInterpolatingBlaschkeElement` to `blaschkeSeqHInfty`.
  have hseq : ∃ (ι : Type) (u : Circle) (z : ι → ℂ) (hz : IsUniformlySeparatedSeq z),
      b = blaschkeSeqHInfty u hz.isBlaschkeSeq := by
    rcases hb with ⟨u, s, hs, rfl⟩ | ⟨u, z, hz, rfl⟩
    · let ι : Type := {a : ℂ // a ∈ s}
      let z : ι → ℂ := Subtype.val
      have hz_ball : ∀ k : ι, z k ∈ ball (0 : ℂ) 1 := fun k ↦
        mem_ball_zero_iff.mpr (hs k.val k.property)
      have hz_sep : IsUniformlySeparatedSeq z :=
        isUniformlySeparatedSeq_of_finite_of_injective hz_ball Subtype.val_injective
      obtain ⟨u', hA, heq⟩ := blaschkeSeqHInfty_eq_finiteBlaschkeHInfty 1 hz_sep.isBlaschkeSeq
      let u₀ : Circle := u * u'⁻¹
      refine ⟨ι, u₀, z, hz_sep, ?_⟩
      have hmap_fin : (Finset.univ : Finset ι).map ⟨z, Subtype.val_injective⟩ = s := by
        ext a; simp [ι, z]
      have hmap_val : Finset.univ.val.map z = s.val := by
        simpa [Finset.map_val] using congrArg Finset.val hmap_fin
      apply Subtype.ext; ext w
      have happ := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val w) heq
      simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Circle.coe_one, one_mul,
        coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def, hmap_val] at happ
      simp only [coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def, coe_blaschkeSeqHInfty_apply,
        blaschkeSeqMap_def, u₀, Circle.coe_mul, Circle.coe_inv]
      rw [happ]
      have hu' : (u' : ℂ) ≠ 0 := Circle.coe_ne_zero u'
      field_simp [hu']
    · exact ⟨ℕ, u, z, hz, rfl⟩
  rcases hseq with ⟨ι, u, z, ⟨hz_ball, δ', hδ'_pos, hsep'⟩, rfl⟩
  let δ : ℝ := min δ' 1
  have hδ0 : 0 < δ := lt_min hδ'_pos zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsep : ∀ k : ι,
      (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) :=
    fun k ↦ ⟨(hsep' k).1, (min_le_left _ _).trans (hsep' k).2⟩
  let η : ℝ := Real.exp (-((8 + 232 * Real.log (1 / δ)) / (δ / 8)))
  refine ⟨η, δ / 4, Real.exp_pos _, by positivity, fun w hw ↦ ?_⟩
  have hex_close : ∃ k : ι, TauCeti.pseudoHyperbolicExpr w.val (z k) ≤ δ / 8 := by
    by_contra! hfar
    have hlb := exp_le_norm_blaschkeSeqHInfty_of_sep u hδ0 hδ1 (by positivity : 0 < δ / 8)
      hz_ball hsep (fun k ↦ (hfar k).le) (w := w)
    dsimp only [η] at hw
    linarith
  rcases hex_close with ⟨k, hk⟩
  exact hyperbolic_deriv_ge_of_isUniformlySeparatedSeq u hδ0 hδ1 hz_ball hsep hk

end HyperbolicDerivativeLowerBound

section CarlesonNewmanColoring

private noncomputable def greedyColorBuild {K : ℕ} (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (hdeg : ∀ n : ℕ, ((Finset.range n).filter (fun m ↦ adj m n)).card < K) :
    (n : ℕ) → {f : (m : ℕ) → m < n → Fin K //
      ∀ a (ha : a < n) b (hb : b < n), a < b → adj a b → f a ha ≠ f b hb}
  | 0 => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1 =>
    let prev := greedyColorBuild adj hdeg n
    let used : Finset (Fin K) :=
      ((Finset.range n).filter (fun m ↦ adj m n)).attach.image
        (fun m ↦ prev.val m.val (Finset.mem_range.mp (Finset.mem_filter.mp m.property).1))
    have hcard : used.card < (Finset.univ : Finset (Fin K)).card := by
      calc used.card
          ≤ ((Finset.range n).filter (fun m ↦ adj m n)).attach.card := Finset.card_image_le
        _ = ((Finset.range n).filter (fun m ↦ adj m n)).card := Finset.card_attach
        _ < K := hdeg n
        _ = (Finset.univ : Finset (Fin K)).card := (Fintype.card_fin K).symm
    have hex : (Finset.univ \ used).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_sdiff, Finset.inter_univ]; omega)
    let col : Fin K := Classical.choose hex
    have hcol_mem : col ∈ Finset.univ \ used := Classical.choose_spec hex
    have hcol_not_used : col ∉ used := (Finset.mem_sdiff.mp hcol_mem).2
    ⟨fun m hm ↦ if hlt : m < n then prev.val m hlt else col, fun a ha b hb hab hadj ↦ by
      by_cases hbn : b < n
      · have han : a < n := hab.trans hbn
        simp only [han, hbn, ↓reduceDIte]
        exact prev.property a han b hbn hab hadj
      · have hbeq : b = n := by omega
        subst b
        simp only [hab, lt_irrefl, ↓reduceDIte]
        intro heq
        apply hcol_not_used
        rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, hadj⟩⟩,
          Finset.mem_attach _ _, rfl⟩⟩

private lemma exists_greedy_coloring {K : ℕ} (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (hdeg : ∀ n : ℕ, ((Finset.range n).filter (fun m ↦ adj m n)).card < K) :
    ∃ c : ℕ → Fin K, ∀ m n : ℕ, m < n → adj m n → c m ≠ c n := by
  let build := greedyColorBuild adj hdeg
  refine ⟨fun n ↦ (build (n + 1)).val n (Nat.lt_succ_self n), ?_⟩
  have hagree : ∀ n₁ n₂ m (h1 : m < n₁) (h2 : m < n₂),
      (build n₁).val m h1 = (build n₂).val m h2 := by
    suffices ∀ d n m (h1 : m < n) (h2 : m < n + d),
        (build n).val m h1 = (build (n + d)).val m h2 by
      intro n₁ n₂ m h1 h2
      rcases le_total n₁ n₂ with hle | hle
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact this d n₁ m h1 h2
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact (this d n₂ m h2 h1).symm
    intro d
    induction d with
    | zero => intro n m h1 h2; rfl
    | succ d ih =>
      intro n m h1 h2
      have hlt : m < n + d := lt_of_lt_of_le h1 (Nat.le_add_right n d)
      rw [ih n m h1 hlt]
      change (greedyColorBuild adj hdeg (n + d)).val m hlt =
        (greedyColorBuild adj hdeg ((n + d) + 1)).val m h2
      simp only [greedyColorBuild, hlt, ↓reduceDIte]
  intro m n hmn hadj
  have h1 := (build (n +
      1)).property m (hmn.trans (Nat.lt_succ_self n)) n (Nat.lt_succ_self n) hmn hadj
  rwa [hagree (n + 1) (m + 1) m (hmn.trans (Nat.lt_succ_self n)) (Nat.lt_succ_self m)] at h1

/-- **Carleson-measure criterion for Carleson–Newman Blaschke products**: any countable Blaschke
sequence $z$ satisfying $\sup_{w \in \mathbb{D}} \sum_k (1 - \rho_{\mathrm{ph}}(w, z_k)^2) \le M$
yields a Carleson–Newman Blaschke product (`IsCarlesonNewmanBlaschke`). -/
theorem isCarlesonNewmanBlaschke_of_carleson_bound {ι : Type*} [Countable ι] (u : Circle)
    {z : ι → ℂ} (hz : IsBlaschkeSeq z) {M : ℝ}
    (hcarl : ∀ w ∈ ball (0 : ℂ) 1,
      (∑' k : ι, (1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2)) ≤ M) :
    IsCarlesonNewmanBlaschke (blaschkeSeqHInfty u hz) := by
  classical
  -- Map `ι` injectively into `ℕ` so we can greedily color the conflict graph `ρ(z_i, z_j) ≤ 1/4`.
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ι
  let K : ℕ := Nat.floor (2 * M) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let adj : ℕ → ℕ → Prop := fun m n ↦
    ∃ i j : ι, enc i = m ∧ enc j = n ∧ TauCeti.pseudoHyperbolicExpr (z i) (z j) ≤ 1 / 4
  have hdeg : ∀ n : ℕ, ((Finset.range n).filter (fun m ↦ adj m n)).card < K := by
    intro n
    by_cases hex : ∃ j : ι, enc j = n
    · rcases hex with ⟨j, hj⟩
      let S : Finset ℕ := (Finset.range n).filter (fun m ↦ adj m n)
      -- Each `m ∈ S` comes from a unique `i ≠ j` with `ρ(z_i, z_j) ≤ 1/4`.
      have hcard_le : (S.card : ℝ) + 1 ≤ 2 * M := by
        have hchoose : ∀ m ∈ S, ∃ i : ι, enc i = m ∧
            TauCeti.pseudoHyperbolicExpr (z j) (z i) ≤ 1 / 4 := by
          intro m hm
          rcases (Finset.mem_filter.mp hm).2 with ⟨i, j', hi, hj', hρ⟩
          have hjj : j' = j := henc (hj'.trans hj.symm)
          subst hjj
          exact ⟨i, hi, by rwa [TauCeti.pseudoHyperbolicExpr_comm]⟩
        choose fi hfi_enc hfi_ρ using hchoose
        let F : Finset ι := insert j (S.attach.image fun m ↦ fi m.val m.property)
        have hj_not_in : j ∉ S.attach.image (fun m ↦ fi m.val m.property) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨m, _, hm_eq⟩
          have hm_lt : m.val < n := Finset.mem_range.mp (Finset.mem_filter.mp m.property).1
          have : enc j = m.val := hm_eq ▸ hfi_enc m.val m.property
          omega
        have hF_card : F.card = S.card + 1 := by
          rw [Finset.card_insert_of_notMem hj_not_in]
          congr 1
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_attach
          · intro a _ b _ heq
            apply Subtype.ext
            rw [← hfi_enc a.val a.property, ← hfi_enc b.val b.property]
            exact congrArg enc heq
        have hsum_F : (F.card : ℝ) * (1 / 2) ≤
            ∑ k ∈ F, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · rw [TauCeti.pseudoHyperbolicExpr_self]; norm_num
          · rcases Finset.mem_image.mp hk' with ⟨m, _, rfl⟩
            have hρ := hfi_ρ m.val m.property
            have hnn := TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z (fi m.val m.property))
            nlinarith
        have hsum_tsum := (summable_one_sub_pseudoHyperbolicExpr_sq hz (hz.1 j)).sum_le_tsum F
          (fun k _ ↦ by
            have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
              (mem_ball_zero_iff.mp (hz.1 j)) (mem_ball_zero_iff.mp (hz.1 k))
            have hnn := TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z k)
            nlinarith)
        have hcarl_j := hcarl (z j) (hz.1 j)
        rw [hF_card] at hsum_F
        push_cast at hsum_F
        linarith
      have hlt : S.card < Nat.floor (2 * M) + 1 := by
        have hle : S.card ≤ Nat.floor (2 * M) :=
          Nat.le_floor (by linarith)
        omega
      exact hlt
    · have hemp : (Finset.range n).filter (fun m ↦ adj m n) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and]
        intro _ ⟨_, j, _, hj, _⟩
        exact hex ⟨j, hj⟩
      rw [hemp, Finset.card_empty]; exact hK_pos
  obtain ⟨col, hcol⟩ := exists_greedy_coloring adj hdeg
  -- Partition `ι` into `K` color classes `A r := {i | col (enc i) = r}`.
  let A : Fin K → Set ι := fun r ↦ {i : ι | col (enc i) = r}
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).Pairwise (Disjoint on A) := by
    intro r _ r' _ hrr'
    change Disjoint (A r) (A r')
    rw [Set.disjoint_left]
    intro i hi hi'
    exact hrr' (hi.symm.trans hi')
  have hcov : (⋃ r ∈ (Finset.univ : Finset (Fin K)), A r) = Set.univ := by
    ext i; simp [A]
  have hdecomp : blaschkeSeqHInfty u hz =
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) *
        ∏ r : Fin K, blaschkeSubProd 1 hz (A r) := by
    rw [← blaschkeSubProd_univ u hz, ← hcov]
    exact blaschkeSubProd_finset_biUnion u hz Finset.univ A hdisj
  -- Show each color class `blaschkeSubProd 1 hz (A r)` is interpolating.
  have hinterp : ∀ r : Fin K, IsInterpolatingBlaschkeElement (blaschkeSubProd 1 hz (A r)) := by
    intro r
    have hsep_r : IsUniformlySeparatedSeq (fun i : A r ↦ z i.val) := by
      refine ⟨fun i ↦ hz.1 i.val, Real.exp (-(8 * M)), Real.exp_pos _, fun k ↦ ?_⟩
      have hfar : ∀ j : {j : A r // j ≠ k},
          (1 / 4 : ℝ) ≤ TauCeti.pseudoHyperbolicExpr (z j.val.val) (z k.val) := by
        intro j
        by_contra! hlt
        have hne_idx : j.val.val ≠ k.val := fun h ↦ j.property (Subtype.ext h)
        have hne_enc : enc j.val.val ≠ enc k.val := fun h ↦ hne_idx (henc h)
        have hsame_col : col (enc j.val.val) = col (enc k.val) :=
            j.val.property.trans k.property.symm
        rcases lt_or_gt_of_ne hne_enc with hlt_n | hgt_n
        · exact hcol (enc j.val.val)
            (enc k.val) hlt_n ⟨j.val.val, k.val, rfl, rfl, hlt.le⟩ hsame_col
        · exact hcol (enc k.val) (enc j.val.val) hgt_n
            ⟨k.val, j.val.val, rfl, rfl, by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hlt.le⟩
            hsame_col.symm
      have hsum_all := summable_one_sub_pseudoHyperbolicExpr_sq hz (hz.1 k.val)
      let f_emb : {j : A r // j ≠ k} → ι := fun j ↦ j.val.val
      have hf_inj : Function.Injective f_emb := fun a b h ↦
        Subtype.ext (Subtype.ext h)
      have hsum_sub : Summable (fun j : {j : A r // j ≠ k} ↦
          1 - TauCeti.pseudoHyperbolicExpr (z k.val) (z j.val.val) ^ 2) :=
        hsum_all.comp_injective hf_inj
      have hsum_le : (∑' j : {j : A r // j ≠ k},
            (1 - TauCeti.pseudoHyperbolicExpr (z k.val) (z j.val.val) ^ 2)) ≤ M := by
        refine (hsum_sub.tsum_le_of_sum_le fun s ↦ ?_).trans (hcarl (z k.val) (hz.1 k.val))
        calc ∑ j ∈ s, (1 - TauCeti.pseudoHyperbolicExpr (z k.val) (z j.val.val) ^ 2)
            = ∑ i ∈ s.image f_emb, (1 - TauCeti.pseudoHyperbolicExpr (z k.val) (z i) ^ 2) :=
              (Finset.sum_image (f := fun i ↦ 1 - TauCeti.pseudoHyperbolicExpr (z k.val) (z i) ^ 2)
                fun _ _ _ _ h ↦ hf_inj h).symm
          _ ≤ ∑' i : ι, (1 - TauCeti.pseudoHyperbolicExpr (z k.val) (z i) ^ 2) :=
              hsum_all.sum_le_tsum _ fun i _ ↦ by
                have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
                  (mem_ball_zero_iff.mp (hz.1 k.val)) (mem_ball_zero_iff.mp (hz.1 i))
                have hnn := TauCeti.pseudoHyperbolicExpr_nonneg (z k.val) (z i)
                nlinarith
      have hres := exp_le_tprod_pseudoHyperbolicExpr_of_tsum_le
        (mem_ball_zero_iff.mp (hz.1 k.val))
        (fun j : {j : A r // j ≠ k} ↦ mem_ball_zero_iff.mp (hz.1 j.val.val))
        (by norm_num : (0 : ℝ) < 1 / 4)
        (fun j ↦ by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hfar j)
        hsum_sub hsum_le
      have hcomm : (fun j : {j : A r // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val.val)
          (z k.val)) =
          (fun j : {j : A r // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z k.val) (z j.val.val)) := by
        ext j; exact TauCeti.pseudoHyperbolicExpr_comm _ _
      rw [hcomm]
      have h8 : M / (2 * (1 / 4 : ℝ) ^ 2) = 8 * M := by ring
      rw [h8] at hres
      exact hres
    have hsub_eq : blaschkeSubProd 1 hz (A r) = blaschkeSeqHInfty 1 hsep_r.isBlaschkeSeq := rfl
    rw [hsub_eq]
    exact isInterpolatingBlaschkeElement_blaschkeSeqHInfty 1 hsep_r
  -- Conclude `IsCarlesonNewmanBlaschke` as a finite product of interpolating elements.
  rw [hdecomp]
  refine (isInterpolatingBlaschkeElement_algebraMap u).isCarlesonNewmanBlaschke.mul ?_
  have hprod_cnbp : ∀ s : Finset (Fin K),
      IsCarlesonNewmanBlaschke (∏ r ∈ s, blaschkeSubProd 1 hz (A r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isCarlesonNewmanBlaschke_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (hinterp a).isCarlesonNewmanBlaschke.mul ih
  exact hprod_cnbp Finset.univ

end CarlesonNewmanColoring

end Complex
