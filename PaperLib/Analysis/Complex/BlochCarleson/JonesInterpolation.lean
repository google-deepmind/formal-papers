module

public import PaperLib.Analysis.Complex.BlochCarleson.CarlesonEmbedding

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Weak Separation and Peter Jones's $H^\infty(\mathbb{D})$ Interpolation Theorem

Weak pseudo-hyperbolic separation, $H^\infty(\mathbb{D})$ interpolation, equivalence with Blaschke
uniform separation under the Carleson condition, and Peter Jones's constructive exponential-damping
interpolation formula on the open unit disc `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Complex.IsWeaklySeparatedSeq`, `Complex.IsHInftyInterpolatingSeq`,
  `Complex.IsHInftyInterpolatingSeq.injective`: weak separation and $H^\infty(\mathbb{D})$
  interpolation predicates.
* `Complex.IsUniformlySeparatedSeq.isWeaklySeparatedSeq`,
  `Complex.IsWeaklySeparatedSeq.isUniformlySeparatedSeq_of_isCarlesonSeq`: equivalence between weak
  separation and Blaschke uniform separation under the Carleson condition.
* `Complex.isHInftyInterpolatingSeq_of_weaklySeparated_of_carleson`: Peter Jones's constructive
  $H^\infty(\mathbb{D})$ interpolation theorem.
* `Complex.isHInftyInterpolatingSeq_dyadicRadial`, `Complex.not_isWeaklySeparatedSeq_const_zero`,
  `Complex.not_isHInftyInterpolatingSeq_const_zero`: positive and negative non-vacuity witnesses.
-/

@[expose] public section

namespace Complex

open Filter Metric Set Topology
open scoped ComplexConjugate Real

section JonesInterpolation

/-- A sequence `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` is *weakly separated* if
`inf_{m ≠ n} ρ(z_m, z_n) > 0`. -/
def IsWeaklySeparatedSeq (z : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, m ≠ n → δ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n)

lemma isWeaklySeparatedSeq_def (z : ℕ → ℂ) :
    IsWeaklySeparatedSeq z = ((∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, m ≠ n → δ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n)) := rfl

@[simp, grind =]
lemma isWeaklySeparatedSeq_iff {z : ℕ → ℂ} :
    IsWeaklySeparatedSeq z ↔ (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, m ≠ n → δ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n) := Iff.rfl

/-- A sequence `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` is *$H^\infty(\mathbb{D})$-interpolating*
if every bounded sequence `w : ℕ → ℂ` is interpolated along `z` by a bounded holomorphic function
`φ` on `Metric.ball (0 : ℂ) 1` (`Complex.IsBoundedHolomorphicOn`). -/
def IsHInftyInterpolatingSeq (z : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
    ∀ w : ℕ → ℂ, (∃ B : ℝ, ∀ n : ℕ, ‖w n‖ ≤ B) →
      ∃ φ : ℂ → ℂ, IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ ∧ ∀ n : ℕ, φ (z n) = w n

lemma isHInftyInterpolatingSeq_def (z : ℕ → ℂ) :
    IsHInftyInterpolatingSeq z = ((∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
      ∀ w : ℕ → ℂ, (∃ B : ℝ, ∀ n : ℕ, ‖w n‖ ≤ B) →
        ∃ φ : ℂ → ℂ, IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ ∧ ∀ n : ℕ, φ (z n) = w n) := rfl

@[simp, grind =]
lemma isHInftyInterpolatingSeq_iff {z : ℕ → ℂ} :
    IsHInftyInterpolatingSeq z ↔ (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
      ∀ w : ℕ → ℂ, (∃ B : ℝ, ∀ n : ℕ, ‖w n‖ ≤ B) →
        ∃ φ : ℂ → ℂ, IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ ∧ ∀ n : ℕ, φ (z n) = w n := Iff.rfl

/-- Every $H^\infty(\mathbb{D})$-interpolating sequence is injective. -/
theorem IsHInftyInterpolatingSeq.injective {z : ℕ → ℂ} (hz : IsHInftyInterpolatingSeq z) :
    Function.Injective z := fun m n hmn ↦ by
  by_contra hne
  obtain ⟨φ, -, hφ⟩ := hz.2 (fun k ↦ if k = m then 1 else 0) ⟨1, fun k ↦ by split_ifs <;> simp⟩
  have h1 := hφ m; have h0 := hφ n
  rw [hmn] at h1; simp only [↓reduceIte] at h1; simp only [Ne.symm hne, ↓reduceIte] at h0
  exact one_ne_zero (h1.symm.trans h0)

/-- Every Blaschke uniformly separated sequence (`IsUniformlySeparatedSeq`) is weakly separated. -/
theorem IsUniformlySeparatedSeq.isWeaklySeparatedSeq {z : ℕ → ℂ}
    (hz : IsUniformlySeparatedSeq z) : IsWeaklySeparatedSeq z := by
  obtain ⟨hzb, δ, hδ, hprod⟩ := hz
  refine ⟨hzb, δ, hδ, fun m n hmn ↦ ?_⟩
  obtain ⟨hm, hle⟩ := hprod n
  let j₀ : {j : ℕ // j ≠ n} := ⟨m, hmn⟩
  refine hle.trans ((le_of_tendsto hm.hasProd ?_).trans_eq
    (Finset.prod_singleton (fun j : {j : ℕ // j ≠ n} ↦
      TauCeti.pseudoHyperbolicExpr (z j.val) (z n)) j₀))
  filter_upwards [Filter.eventually_ge_atTop {j₀}] with s hs
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
    (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
    (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb j.val) (hzb n)).le)

/-- Every weakly separated Carleson sequence is Blaschke uniformly separated
(`IsUniformlySeparatedSeq`). -/
theorem IsWeaklySeparatedSeq.isUniformlySeparatedSeq_of_isCarlesonSeq {z : ℕ → ℂ}
    (hsep : IsWeaklySeparatedSeq z) (hcarl : IsCarlesonSeq z) :
    IsUniformlySeparatedSeq z := by
  obtain ⟨hzb, δ, hδ, hpair⟩ := hsep
  obtain ⟨M, hMc⟩ := hcarl
  refine ⟨hzb, Real.exp (-(M / δ)), Real.exp_pos _, fun k ↦ ?_⟩
  let r : {j : ℕ // j ≠ k} → ℝ := fun j ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)
  have hr_ge : ∀ j, δ ≤ r j := fun j ↦ hpair j.val k j.property
  have hr_pos : ∀ j, 0 < r j := fun j ↦ hδ.trans_le (hr_ge j)
  have hr_lt : ∀ j, r j < 1 := fun j ↦
    TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb j.val) (hzb k)
  have hlog_nn : ∀ j, 0 ≤ -Real.log (r j) := fun j ↦
    neg_nonneg.mpr (Real.log_nonpos (hr_pos j).le (hr_lt j).le)
  have hlog_le : ∀ j, -Real.log (r j) ≤ (1 - r j ^ 2) / δ := fun j ↦ by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (hr_pos j))
    rw [Real.log_inv, inv_eq_one_div, div_sub_one (hr_pos j).ne'] at h1
    exact h1.trans (div_le_div₀ (by nlinarith [(hr_pos j).le, (hr_lt j).le])
      (by nlinarith [(hr_pos j).le, (hr_lt j).le]) hδ (hr_ge j))
  obtain ⟨hsum_all, htsum_all⟩ :=
    (isCarlesonSeqWith_iff_summable_tsum_le.mp hMc).2.2 (z k) (hzb k)
  have hsum_sub : Summable (fun j : {j : ℕ // j ≠ k} ↦ (1 - r j ^ 2) / δ) := by
    have hcomp := (hsum_all.comp_injective (Subtype.val_injective (p := (· ≠ k)))).div_const δ
    refine hcomp.congr fun j ↦ ?_
    dsimp [r, Function.comp]; rw [TauCeti.pseudoHyperbolicExpr_comm]
  have hu : Summable (fun j : {j : ℕ // j ≠ k} ↦ -Real.log (r j)) :=
    hsum_sub.of_nonneg_of_le hlog_nn hlog_le
  have htsum_le : (∑' j, -Real.log (r j)) ≤ M / δ := by
    refine le_of_tendsto hu.hasSum (Eventually.of_forall fun s ↦ ?_)
    have hs_le : ∑ j ∈ s, -Real.log (r j) ≤
        (∑ n ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩,
          (1 - TauCeti.pseudoHyperbolicExpr (z k) (z n) ^ 2)) / δ := by
      rw [Finset.sum_map, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa [r, TauCeti.pseudoHyperbolicExpr_comm] using hlog_le j
    refine hs_le.trans (div_le_div_of_nonneg_right ?_ hδ.le)
    exact (hsum_all.sum_le_tsum _ fun n _ ↦ sub_nonneg.mpr <|
      sq_le_one_iff₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) |>.mpr
        (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb k) (hzb n)).le).trans htsum_all
  have hhp : HasProd r (Real.exp (-∑' j, -Real.log (r j))) :=
    hu.hasSum.neg.rexp.congr fun s ↦ Finset.prod_congr rfl fun b _ ↦ by
      dsimp [Function.comp]; rw [neg_neg, Real.exp_log (hr_pos b)]
  exact ⟨hhp.multipliable, hhp.tprod_eq ▸ Real.exp_le_exp.mpr (neg_le_neg htsum_le)⟩

private lemma sum_mul_exp_neg_sum_filter_le :
    ∀ (n : ℕ) (F : Finset ℕ) (r x : ℕ → ℝ), F.card ≤ n → (∀ k ∈ F, 0 ≤ x k) →
      (∑ k ∈ F, x k * Real.exp (-∑ j ∈ F with r k ≤ r j, x j)) ≤
        1 - Real.exp (-∑ j ∈ F, x j)
  | 0, F, _, _, hcard, _ => by rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]; simp
  | n + 1, F, r, x, hcard, hx => by
    by_cases hFe : F = ∅
    · subst hFe; simp
    · obtain ⟨m, hmF, hmin⟩ := F.exists_min_image r (Finset.ne_empty_iff_nonempty.mp hFe)
      let F₀ : Finset ℕ := {k ∈ F | r k ≤ r m}
      let F₁ : Finset ℕ := {k ∈ F | ¬ r k ≤ r m}
      have hcard₁ : F₁.card ≤ n := by
        have hlt : F₁.card < F.card := Finset.card_lt_card
          ⟨Finset.filter_subset _ F, fun hsub ↦ (Finset.mem_filter.mp (hsub hmF)).2 le_rfl⟩
        omega
      have hsplit := (Finset.sum_filter_add_sum_filter_not F (fun k ↦ r k ≤ r m)
        (fun k ↦ x k * Real.exp (-∑ j ∈ F with r k ≤ r j, x j))).symm
      have hsplit_x := (Finset.sum_filter_add_sum_filter_not F (fun k ↦ r k ≤ r m) x).symm
      let S₀ : ℝ := ∑ k ∈ F₀, x k
      let S₁ : ℝ := ∑ k ∈ F₁, x k
      have hsum₀ : ∑ k ∈ F₀, x k * Real.exp (-∑ j ∈ F with r k ≤ r j, x j) =
          S₀ * Real.exp (-(S₀ + S₁)) := by
        refine (Finset.sum_congr rfl (g := fun k ↦ x k * Real.exp (-(S₀ + S₁))) fun k hk ↦ ?_).trans
          (Finset.sum_mul _ _ _).symm
        have hfilt : {j ∈ F | r k ≤ r j} = F :=
          Finset.filter_true_of_mem fun j hj ↦ (Finset.mem_filter.mp hk).2.trans (hmin j hj)
        rw [hfilt, hsplit_x]
      have hsum₁ : ∑ k ∈ F₁, x k * Real.exp (-∑ j ∈ F with r k ≤ r j, x j) =
          ∑ k ∈ F₁, x k * Real.exp (-∑ j ∈ F₁ with r k ≤ r j, x j) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmk : ¬ r k ≤ r m := (Finset.mem_filter.mp hk).2
        have hfilt : {j ∈ F | r k ≤ r j} = {j ∈ F₁ | r k ≤ r j} := by
          ext j; simp only [F₁, Finset.mem_filter]
          exact ⟨fun ⟨hj, hkj⟩ ↦ ⟨⟨hj, fun hjm ↦ hmk (hkj.trans hjm)⟩, hkj⟩,
            fun ⟨⟨hj, _⟩, hkj⟩ ↦ ⟨hj, hkj⟩⟩
        rw [hfilt]
      have hS₀_exp : S₀ * Real.exp (-S₀) ≤ 1 - Real.exp (-S₀) := by
        have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp S₀) (Real.exp_pos (-S₀)).le
        rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
        linarith
      have h0_bound : S₀ * Real.exp (-(S₀ + S₁)) ≤
          Real.exp (-S₁) - Real.exp (-(S₀ + S₁)) := by
        have hmul := mul_le_mul_of_nonneg_right hS₀_exp (Real.exp_pos (-S₁)).le
        rw [sub_mul, one_mul, mul_assoc, ← Real.exp_add, show -S₀ + -S₁ = -(S₀ + S₁) by ring]
          at hmul
        exact hmul
      have h1_bound := sum_mul_exp_neg_sum_filter_le n F₁ r x hcard₁
        (fun k hk ↦ hx k (Finset.mem_of_mem_filter k hk))
      rw [hsplit, show {k ∈ F | r k ≤ r m} = F₀ from rfl,
        show {k ∈ F | ¬ r k ≤ r m} = F₁ from rfl, hsum₀, hsum₁, hsplit_x]
      linarith

private noncomputable def jonesHerglotz (a ζ : ℂ) : ℂ :=
  ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ((1 + starRingEnd ℂ a * ζ) / (1 - starRingEnd ℂ a * ζ))

private noncomputable def jonesKernelSq (a ζ : ℂ) : ℂ :=
  (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ a * ζ)) ^ 2

private lemma re_jonesHerglotz (a ζ : ℂ) :
    (jonesHerglotz a ζ).re =
      (1 - ‖a‖ ^ 2) * (1 - ‖a‖ ^ 2 * ‖ζ‖ ^ 2) / ‖1 - starRingEnd ℂ a * ζ‖ ^ 2 := by
  let u : ℂ := starRingEnd ℂ a * ζ
  have hu : u.re ^ 2 + u.im ^ 2 = ‖a‖ ^ 2 * ‖ζ‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    dsimp [u]; rw [norm_mul, norm_conj, mul_pow]
  rw [jonesHerglotz, Complex.re_ofReal_mul, Complex.div_re, ← add_div,
    Complex.normSq_eq_norm_sq, ← mul_div_assoc]
  congr 2
  change (1 + u).re * (1 - u).re + (1 + u).im * (1 - u).im = 1 - ‖a‖ ^ 2 * ‖ζ‖ ^ 2
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, zero_add, zero_sub]
  linarith

private lemma re_jonesHerglotz_nonneg {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    0 ≤ (jonesHerglotz a ζ).re := by
  rw [re_jonesHerglotz]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := sq_le_one_iff₀ (norm_nonneg a) |>.mpr ha.le
  have hζ2 : ‖ζ‖ ^ 2 ≤ 1 := sq_le_one_iff₀ (norm_nonneg ζ) |>.mpr hζ
  exact div_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖ζ‖]))
    (sq_nonneg _)

private lemma norm_jonesKernelSq_eq_re_of_norm_eq_one {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ = 1) :
    ‖jonesKernelSq a ζ‖ = (jonesHerglotz a ζ).re := by
  have ha_nn : 0 ≤ 1 - ‖a‖ ^ 2 := sub_nonneg.mpr (sq_le_one_iff₀ (norm_nonneg a) |>.mpr ha.le)
  rw [jonesKernelSq, norm_pow, norm_div, Complex.norm_of_nonneg ha_nn, div_pow, re_jonesHerglotz,
    hζ, one_pow, mul_one, sq]

private lemma re_jonesHerglotz_le_of_norm_le {a ζ : ℂ} (ha : ‖a‖ < 1) (hle : ‖ζ‖ ≤ ‖a‖) :
    (jonesHerglotz a ζ).re ≤ 2 * (1 - TauCeti.pseudoHyperbolicExpr ζ a ^ 2) := by
  have hζ_lt : ‖ζ‖ < 1 := hle.trans_lt ha
  rw [re_jonesHerglotz, TauCeti.one_sub_pseudoHyperbolicExpr_sq hζ_lt ha, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have ha_nn : 0 ≤ 1 - ‖a‖ ^ 2 := sub_nonneg.mpr (sq_le_one_iff₀ (norm_nonneg a) |>.mpr ha.le)
  have hle_sq : ‖ζ‖ ^ 2 ≤ ‖a‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
  have hkey : 1 - ‖a‖ ^ 2 * ‖ζ‖ ^ 2 ≤ 2 * (1 - ‖ζ‖ ^ 2) := by
    nlinarith [sq_nonneg (1 - ‖ζ‖ ^ 2), mul_nonneg (sub_nonneg.mpr hle_sq) (sq_nonneg ‖ζ‖)]
  nlinarith

private lemma norm_jonesHerglotz_and_kernelSq_le {a ζ : ℂ} {r : ℝ} (ha : ‖a‖ < 1)
    (hr1 : r < 1) (hζ : ζ ∈ closedBall (0 : ℂ) r) :
    ‖jonesHerglotz a ζ‖ ≤ 4 / (1 - r) * (1 - ‖a‖) ∧
      ‖jonesKernelSq a ζ‖ ≤ 4 / (1 - r) ^ 2 * (1 - ‖a‖) := by
  have hζ_le : ‖ζ‖ ≤ r := mem_closedBall_zero_iff.mp hζ
  have hr0 : 0 ≤ r := (norm_nonneg ζ).trans hζ_le
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden : 1 - r ≤ ‖1 - starRingEnd ℂ a * ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * ζ)
    rw [norm_one, norm_mul, norm_conj] at h
    nlinarith [norm_nonneg a, norm_nonneg ζ]
  have hnum : ‖1 + starRingEnd ℂ a * ζ‖ ≤ 2 :=
    (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, norm_conj]; nlinarith [norm_nonneg ζ])
  have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 ∧ 1 - ‖a‖ ^ 2 ≤ 2 * (1 - ‖a‖) :=
    ⟨sub_nonneg.mpr (sq_le_one_iff₀ (norm_nonneg a) |>.mpr ha.le), by nlinarith [norm_nonneg a]⟩
  refine ⟨?_, ?_⟩
  · rw [jonesHerglotz, norm_mul, norm_div, Complex.norm_of_nonneg ha2.1, ← mul_div_assoc]
    have hnum2 : (1 - ‖a‖ ^ 2) * ‖1 + starRingEnd ℂ a * ζ‖ ≤ 4 * (1 - ‖a‖) := by
      nlinarith [ha2.1, ha2.2, norm_nonneg (1 + starRingEnd ℂ a * ζ)]
    exact (div_le_div₀ (by linarith [ha.le]) hnum2 h1r hden).trans_eq (by ring)
  · rw [jonesKernelSq, norm_pow, norm_div, Complex.norm_of_nonneg ha2.1, div_pow]
    have hsq : (1 - ‖a‖ ^ 2) ^ 2 ≤ 4 * (1 - ‖a‖) := by
      have : 1 - ‖a‖ ≤ 1 := by linarith [norm_nonneg a]
      nlinarith
    exact (div_le_div₀ (by linarith [ha.le]) hsq (sq_pos_of_pos h1r)
      (sq_le_sq₀ h1r.le (norm_nonneg _) |>.mpr hden)).trans_eq (by ring)

private lemma differentiableAt_closedBall_blocks {a ζ : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    DifferentiableAt ℂ (normalizedBlaschkeFactor a) ζ ∧
      DifferentiableAt ℂ (jonesHerglotz a) ζ ∧
      DifferentiableAt ℂ (jonesKernelSq a) ζ := by
  have hne : 1 - starRingEnd ℂ a * ζ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hζ) (mem_ball_zero_iff.mp ha)
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) ζ :=
    (differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id)
  refine ⟨?_, ?_, ((differentiableAt_const _).div hden hne).pow 2⟩
  · by_cases ha0 : a = 0
    · rw [show normalizedBlaschkeFactor a = id from funext fun w ↦ by
        simp [normalizedBlaschkeFactor_def, ha0]]
      exact differentiableAt_id
    · rw [show normalizedBlaschkeFactor a = fun w ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) *
          ((a - w) / (1 - starRingEnd ℂ a * w)) from funext fun w ↦ by
        simp [normalizedBlaschkeFactor_def, ha0]]
      exact (differentiableAt_const _).mul
        (((differentiableAt_const a).sub differentiableAt_id).div hden hne)
  · exact (differentiableAt_const _).mul
      (((differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id)).div
        hden hne)

private lemma tendsto_subtype_range (P : ℕ → Prop) [DecidablePred P] :
    Tendsto (fun N : ℕ ↦ (Finset.range N).subtype P) atTop atTop :=
  tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Subtype.val + 1, fun _ hN _ hx ↦
    Finset.mem_subtype.mpr (Finset.mem_range.mpr
      (Nat.lt_of_le_of_lt (Finset.le_sup (f := Subtype.val) hx) hN))⟩

/-- **Sufficiency of Carleson's $H^\infty(\mathbb{D})$ interpolation criterion** via Peter Jones's
explicit exponential-damping formula. -/
theorem isHInftyInterpolatingSeq_of_weaklySeparated_of_carleson {z : ℕ → ℂ}
    (hsep : IsWeaklySeparatedSeq z) (hcarl : IsCarlesonSeq z) :
    IsHInftyInterpolatingSeq z := by
  have hU : IsUniformlySeparatedSeq z := hsep.isUniformlySeparatedSeq_of_isCarlesonSeq hcarl
  have hBl : IsBlaschkeSeq z := hcarl.isBlaschkeSeq
  obtain ⟨M, hMc⟩ := hcarl
  obtain ⟨hzb, δ_u, hδ_u, hprod⟩ := hU
  refine ⟨hzb, fun w ⟨B, hB⟩ ↦ ?_⟩
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hw_le : ∀ k : ℕ, ‖w k‖ ≤ B₀ := fun k ↦ (hB k).trans (le_max_left B 0)
  have hz_lt : ∀ k : ℕ, ‖z k‖ < 1 := fun k ↦ mem_ball_zero_iff.mp (hzb k)
  let z_punc (k : ℕ) : {j : ℕ // j ≠ k} → ℂ := fun j ↦ z j.val
  have hBl_punc : ∀ k : ℕ, IsBlaschkeSeq (z_punc k) := fun k ↦
    ⟨fun j ↦ hzb j.val, hBl.2.comp_injective Subtype.val_injective⟩
  let B_fin (F : Finset ℕ) (k : ℕ) (ζ : ℂ) : ℂ :=
    ∏ j ∈ F.erase k, normalizedBlaschkeFactor (z j) ζ
  let E_fin (F : Finset ℕ) (k : ℕ) (ζ : ℂ) : ℂ :=
    Complex.exp (∑ j ∈ F with ‖z k‖ ≤ ‖z j‖, (jonesHerglotz (z j) (z k) - jonesHerglotz (z j) ζ))
  let T_fin (F : Finset ℕ) (k : ℕ) (ζ : ℂ) : ℂ :=
    w k * (B_fin F k ζ / B_fin F k (z k)) * jonesKernelSq (z k) ζ * E_fin F k ζ
  let Φ_fin (F : Finset ℕ) (ζ : ℂ) : ℂ := ∑ k ∈ F, T_fin F k ζ
  let B_inf (k : ℕ) (ζ : ℂ) : ℂ := blaschkeSeqMap 1 (z_punc k) ζ
  let E_inf (k : ℕ) (ζ : ℂ) : ℂ :=
    Complex.exp (∑' j : {j : ℕ // ‖z k‖ ≤ ‖z j‖},
      (jonesHerglotz (z j.val) (z k) - jonesHerglotz (z j.val) ζ))
  let T_inf (k : ℕ) (ζ : ℂ) : ℂ :=
    w k * (B_inf k ζ / B_inf k (z k)) * jonesKernelSq (z k) ζ * E_inf k ζ
  let φ (ζ : ℂ) : ℂ := ∑' k : ℕ, T_inf k ζ
  have hprod_fin_ge : ∀ (k : ℕ) (s : Finset {j : ℕ // j ≠ k}),
      δ_u ≤ ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := fun k s ↦ by
    refine (hprod k).2.trans (le_of_tendsto (hprod k).1.hasProd ?_)
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
      (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb j.val) (hzb k)).le)
  have hBfin_ge : ∀ (F : Finset ℕ) (k : ℕ), δ_u ≤ ‖B_fin F k (z k)‖ := fun F k ↦ by
    have heq : ‖B_fin F k (z k)‖ =
        ∏ j ∈ F.subtype (· ≠ k), TauCeti.pseudoHyperbolicExpr (z j.val) (z k) := by
      rw [Finset.prod_subtype_eq_prod_filter (fun j ↦ TauCeti.pseudoHyperbolicExpr (z j) (z k)),
        Finset.filter_ne']
      dsimp [B_fin]; rw [Complex.norm_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
          TauCeti.pseudoHyperbolicExpr_comm]
    exact heq ▸ hprod_fin_ge k _
  have hBinf_mul : ∀ (k : ℕ) {ζ : ℂ}, ζ ∈ ball (0 : ℂ) 1 →
      Multipliable (fun j : {j : ℕ // j ≠ k} ↦ normalizedBlaschkeFactor (z j.val) ζ) :=
    fun k {ζ} hζ ↦ by
      let r : ℝ := ‖ζ‖
      have hr1 : r < 1 := mem_ball_zero_iff.mp hζ
      have hr0 : 0 ≤ r := norm_nonneg ζ
      have hsum : Summable (fun j : {j : ℕ // j ≠ k} ↦
          ‖normalizedBlaschkeFactor (z j.val) ζ - 1‖) := by
        refine ((hBl_punc k).2.mul_left ((1 + r) / (1 - r))).of_norm_bounded_eventually ?_
        filter_upwards [(hBl_punc k).2.tendsto_cofinite_zero.eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
        have hj0 : z j.val ≠ 0 := fun h0 ↦ by simp [z_punc, h0] at hj; linarith
        have hden := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hr1.le
          (hz_lt j.val)
        have hden_ge : 1 - r ≤ ‖1 - starRingEnd ℂ (z j.val) * ζ‖ := by
          have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z j.val) * ζ)
          rw [norm_one, norm_mul, norm_conj] at h
          nlinarith [hz_lt j.val, hr0, show ‖ζ‖ = r from rfl]
        have hapos : 0 < ‖z j.val‖ := norm_pos_iff.mpr hj0
        have hnum : ‖1 + (starRingEnd ℂ (z j.val) / (‖z j.val‖ : ℂ)) * ζ‖ ≤ 1 + r := by
          refine (norm_add_le 1 _).trans ?_
          rw [norm_one, norm_mul, norm_div, norm_conj, Complex.norm_of_nonneg hapos.le,
            div_self hapos.ne', one_mul]
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev,
          one_sub_normalizedBlaschkeFactor hj0 (norm_ne_zero_iff.mp hden.ne'),
          norm_div, norm_mul, Complex.norm_of_nonneg (by linarith [hz_lt j.val])]
        exact (div_le_div₀ (mul_nonneg (by linarith [hz_lt j.val]) (by linarith))
          (mul_le_mul_of_nonneg_left hnum (by linarith [hz_lt j.val]))
              (by linarith) hden_ge).trans_eq
          (by dsimp [z_punc]; ring)
      simpa using multipliable_one_add_of_summable hsum
  have hBinf_ge : ∀ k : ℕ, δ_u ≤ ‖B_inf k (z k)‖ := fun k ↦ by
    dsimp [B_inf]; rw [blaschkeSeqMap_def, norm_mul, Circle.norm_coe, one_mul]
    refine ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hBinf_mul k (hzb k)).hasProd)
      (Eventually.of_forall fun s ↦ ?_)
    dsimp [Function.comp]; rw [Complex.norm_prod]
    exact (hprod_fin_ge k s).trans_eq (Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr, TauCeti.pseudoHyperbolicExpr_comm])
  have hre_sum_le : ∀ (k : ℕ) (s : Finset {j : ℕ // ‖z k‖ ≤ ‖z j‖}),
      ∑ j ∈ s, (jonesHerglotz (z j.val) (z k)).re ≤ 2 * M := fun k s ↦ by
    obtain ⟨hsum_k, htsum_k⟩ :=
      (isCarlesonSeqWith_iff_summable_tsum_le.mp hMc).2.2 (z k) (hzb k)
    calc ∑ j ∈ s, (jonesHerglotz (z j.val) (z k)).re
      _ ≤ ∑ j ∈ s, 2 * (1 - TauCeti.pseudoHyperbolicExpr (z k) (z j.val) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ re_jonesHerglotz_le_of_norm_le (hz_lt j.val) j.property
      _ = 2 * ∑ n ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩,
            (1 - TauCeti.pseudoHyperbolicExpr (z k) (z n) ^ 2) := by
        rw [Finset.sum_map, Finset.mul_sum]; rfl
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left ((hsum_k.sum_le_tsum _ fun n _ ↦ sub_nonneg.mpr <|
          sq_le_one_iff₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) |>.mpr
            (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb k) (hzb n)).le).trans htsum_k)
          zero_le_two
  have hsum_H : ∀ (k : ℕ) {ζ : ℂ}, ζ ∈ ball (0 : ℂ) 1 →
      Summable (fun j : {j : ℕ // ‖z k‖ ≤ ‖z j‖} ↦ jonesHerglotz (z j.val) ζ) := fun k {ζ} hζ ↦ by
    have hcomp : Summable (fun j : {j : ℕ // ‖z k‖ ≤ ‖z j‖} ↦
        4 / (1 - ‖ζ‖) * (1 - ‖z j.val‖)) :=
      (hBl.2.comp_injective Subtype.val_injective).mul_left _
    exact hcomp.of_norm_bounded fun j ↦
      (norm_jonesHerglotz_and_kernelSq_le (hz_lt j.val) (mem_ball_zero_iff.mp hζ)
        (mem_closedBall_zero_iff.mpr le_rfl)).1
  have hEfin_le : ∀ (F : Finset ℕ) (k : ℕ) (ζ : ℂ),
      ‖E_fin F k ζ‖ ≤ Real.exp (2 * M - ∑ j ∈ F with ‖z k‖ ≤ ‖z j‖, (jonesHerglotz (z j) ζ).re) :=
    fun F k ζ ↦ by
      dsimp [E_fin]; rw [Complex.norm_exp, Complex.re_sum]
      refine Real.exp_le_exp.mpr ?_
      simp only [Complex.sub_re, Finset.sum_sub_distrib]
      have h1 : ∑ j ∈ F with ‖z k‖ ≤ ‖z j‖, (jonesHerglotz (z j) (z k)).re ≤ 2 * M := by
        rw [← Finset.sum_subtype_eq_sum_filter]
        exact hre_sum_le k _
      linarith
  have hEinf_le : ∀ (k : ℕ) {ζ : ℂ}, ζ ∈ ball (0 : ℂ) 1 → ‖E_inf k ζ‖ ≤ Real.exp (2 * M) :=
    fun k {ζ} hζ ↦ by
      dsimp [E_inf]; rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hsum_diff := (hsum_H k (hzb k)).sub (hsum_H k hζ)
      have hre_hasSum := Complex.reCLM.hasSum hsum_diff.hasSum
      refine le_of_tendsto hre_hasSum (Eventually.of_forall fun s ↦ ?_)
      have hnn : 0 ≤ ∑ j ∈ s, (jonesHerglotz (z j.val) ζ).re :=
        Finset.sum_nonneg fun j _ ↦
          re_jonesHerglotz_nonneg (hz_lt j.val) (mem_ball_zero_iff.mp hζ).le
      have hle := hre_sum_le k s
      simp only [Complex.reCLM_apply, Complex.sub_re, Finset.sum_sub_distrib]
      linarith
  have hΦ_bound : ∀ (F : Finset ℕ) {ζ₀ : ℂ}, ζ₀ ∈ ball (0 : ℂ) 1 →
      ‖Φ_fin F ζ₀‖ ≤ B₀ * Real.exp (2 * M) / δ_u := fun F {ζ₀} hζ₀ ↦ by
    have hDiffAt : ∀ ζ ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ (Φ_fin F) ζ := fun ζ hζ ↦ by
      refine DifferentiableAt.fun_sum fun k _ ↦ ?_
      have hbk := differentiableAt_closedBall_blocks (hzb k) hζ
      have hB : DifferentiableAt ℂ (B_fin F k) ζ :=
        DifferentiableAt.fun_finsetProd fun j _ ↦
          (differentiableAt_closedBall_blocks (hzb j) hζ).1
      have hE : DifferentiableAt ℂ (E_fin F k) ζ :=
        (DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_const _).sub
          (differentiableAt_closedBall_blocks (hzb j) hζ).2.1).cexp
      exact ((((differentiableAt_const _).mul (hB.div_const _)).mul hbk.2.2).mul hE)
    have hDC : DiffContOnCl ℂ (Φ_fin F) (ball (0 : ℂ) 1) :=
      DifferentiableOn.diffContOnCl fun ζ hζ ↦
        (hDiffAt ζ (closure_ball_subset_closedBall hζ)).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDC (fun ζ hζ ↦ ?_)
      (subset_closure hζ₀)
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hζ
    let x : ℕ → ℝ := fun j ↦ (jonesHerglotz (z j) ζ).re
    have hx_nn : ∀ j ∈ F, 0 ≤ x j := fun j _ ↦ re_jonesHerglotz_nonneg (hz_lt j) hζ.le
    calc ‖Φ_fin F ζ‖
      _ ≤ ∑ k ∈ F, ‖T_fin F k ζ‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ F, (B₀ * Real.exp (2 * M) / δ_u) *
            (x k * Real.exp (-∑ j ∈ F with ‖z k‖ ≤ ‖z j‖, x j)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        dsimp [T_fin]
        rw [norm_mul, norm_mul, norm_mul, norm_div,
          norm_jonesKernelSq_eq_re_of_norm_eq_one (hz_lt k) hζ]
        have hB1 : ‖B_fin F k ζ‖ = 1 := by
          dsimp [B_fin]; rw [Complex.norm_prod]
          exact Finset.prod_eq_one fun j _ ↦
            norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (hz_lt j) hζ
        rw [hB1]
        have hdiv : 1 / ‖B_fin F k (z k)‖ ≤ 1 / δ_u :=
          one_div_le_one_div_of_le hδ_u (hBfin_ge F k)
        have hE := hEfin_le F k ζ
        rw [sub_eq_add_neg, Real.exp_add] at hE
        have h1 : ‖w k‖ * (1 / ‖B_fin F k (z k)‖) ≤ B₀ / δ_u := by
          simpa [div_eq_mul_inv] using mul_le_mul (hw_le k) hdiv
            (one_div_nonneg.mpr (norm_nonneg _)) hB₀
        have h2 : ‖w k‖ * (1 / ‖B_fin F k (z k)‖) * x k * ‖E_fin F k ζ‖ ≤
            (B₀ / δ_u) * x k * (Real.exp (2 * M) * Real.exp (-∑ j ∈ F with ‖z k‖ ≤ ‖z j‖, x j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (re_jonesHerglotz_nonneg (hz_lt k) hζ.le)) hE
            (norm_nonneg _) (mul_nonneg (div_nonneg hB₀ hδ_u.le)
              (re_jonesHerglotz_nonneg (hz_lt k) hζ.le))
        exact h2.trans_eq (by ring)
      _ = (B₀ * Real.exp (2 * M) / δ_u) *
            ∑ k ∈ F, x k * Real.exp (-∑ j ∈ F with ‖z k‖ ≤ ‖z j‖, x j) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (B₀ * Real.exp (2 * M) / δ_u) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hdamp := sum_mul_exp_neg_sum_filter_le F.card F (fun j ↦ ‖z j‖) x le_rfl hx_nn
        linarith [Real.exp_pos (-∑ j ∈ F, x j)]
      _ = B₀ * Real.exp (2 * M) / δ_u := mul_one _
  have hTinf_bound : ∀ {r : ℝ}, r < 1 → ∀ k : ℕ, ∀ ζ ∈ closedBall (0 : ℂ) r,
      ‖T_inf k ζ‖ ≤ (4 * B₀ * Real.exp (2 * M) / (δ_u * (1 - r) ^ 2)) * (1 - ‖z k‖) :=
    fun {r} hr1 k ζ hζ ↦ by
      have hζ_ball : ζ ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hζ).trans_lt hr1)
      have hr0 : 0 ≤ r := (norm_nonneg ζ).trans (mem_closedBall_zero_iff.mp hζ)
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      dsimp [T_inf]
      rw [norm_mul, norm_mul, norm_mul, norm_div]
      have hB_le : ‖B_inf k ζ‖ ≤ 1 := by
        rw [show B_inf k ζ = (blaschkeSeqHInfty 1 (hBl_punc k)).val ⟨ζ, hζ_ball⟩ from rfl]
        exact (BoundedContinuousFunction.norm_coe_le_norm
          (blaschkeSeqHInfty 1 (hBl_punc k)).val ⟨ζ, hζ_ball⟩).trans
          (norm_blaschkeSeqHInfty_le_one 1 (hBl_punc k))
      have hdiv : ‖B_inf k ζ‖ / ‖B_inf k (z k)‖ ≤ 1 / δ_u :=
        div_le_div₀ zero_le_one hB_le hδ_u (hBinf_ge k)
      have hK := (norm_jonesHerglotz_and_kernelSq_le (hz_lt k) hr1 hζ).2
      have hE := hEinf_le k hζ_ball
      have h1 : ‖w k‖ * (‖B_inf k ζ‖ / ‖B_inf k (z k)‖) ≤ B₀ / δ_u := by
        simpa [div_eq_mul_inv] using mul_le_mul (hw_le k) hdiv (div_nonneg (norm_nonneg _)
          (norm_nonneg _)) hB₀
      have h2 := mul_le_mul (mul_le_mul h1 hK (norm_nonneg _) (div_nonneg hB₀ hδ_u.le)) hE
        (norm_nonneg _) (mul_nonneg (div_nonneg hB₀ hδ_u.le)
          (mul_nonneg (by positivity) (sub_nonneg.mpr (hz_lt k).le)))
      exact h2.trans_eq (by field_simp [hδ_u.ne', h1r.ne'])
  have hDiff_φ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by
    have hDiff_E : ∀ k : ℕ, DifferentiableOn ℂ (E_inf k) (ball (0 : ℂ) 1) := fun k ↦ by
      let f_term : {j : ℕ // ‖z k‖ ≤ ‖z j‖} → ℂ → ℂ :=
        fun j ζ ↦ jonesHerglotz (z j.val) (z k) - jonesHerglotz (z j.val) ζ
      have hloc : TendstoLocallyUniformlyOn
          (fun s ζ ↦ ∑ j ∈ s, f_term j ζ) (fun ζ ↦ ∑' j, f_term j ζ) atTop (ball (0 : ℂ) 1) := by
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
        intro K hK_sub hK_comp
        by_cases hKe : K = ∅
        · subst hKe; exact tendstoUniformlyOn_empty
        · obtain ⟨ζ₁, hζ₁, hmax⟩ := hK_comp.exists_isMaxOn
            (Set.ne_empty_iff_nonempty.mp hKe) continuous_norm.continuousOn
          let r : ℝ := max ‖ζ₁‖ (‖z k‖)
          have hr1 : r < 1 := max_lt (mem_ball_zero_iff.mp (hK_sub hζ₁)) (hz_lt k)
          have hunif : TendstoUniformlyOn (fun s ζ ↦ ∑ j ∈ s, f_term j ζ)
              (fun ζ ↦ ∑' j, f_term j ζ) atTop (closedBall (0 : ℂ) r) :=
            tendstoUniformlyOn_tsum
              (((hBl.2.comp_injective Subtype.val_injective).mul_left (8 / (1 - r))))
              fun j ζ hζ ↦ by
                have h1 := (norm_jonesHerglotz_and_kernelSq_le (hz_lt j.val) hr1
                  (mem_closedBall_zero_iff.mpr (le_max_right _ _))).1
                have h2 := (norm_jonesHerglotz_and_kernelSq_le (hz_lt j.val) hr1 hζ).1
                exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq
                  (by dsimp [Function.comp]; ring))
          exact hunif.mono fun ζ hζ ↦
            mem_closedBall_zero_iff.mpr ((hmax hζ).trans (le_max_left _ _))
      have hDiff_sum : DifferentiableOn ℂ (fun ζ ↦ ∑' j, f_term j ζ) (ball (0 : ℂ) 1) :=
        hloc.differentiableOn (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun j _ ζ hζ ↦
          ((differentiableAt_const _).sub
            (differentiableAt_closedBall_blocks (hzb j.val)
              (ball_subset_closedBall hζ)).2.1).differentiableWithinAt) isOpen_ball
      exact hDiff_sum.cexp
    have hloc_φ : TendstoLocallyUniformlyOn (fun s ζ ↦ ∑ k ∈ s, T_inf k ζ) φ atTop
        (ball (0 : ℂ) 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K hK_sub hK_comp
      by_cases hKe : K = ∅
      · subst hKe; exact tendstoUniformlyOn_empty
      · obtain ⟨ζ₁, hζ₁, hmax⟩ := hK_comp.exists_isMaxOn
          (Set.ne_empty_iff_nonempty.mp hKe) continuous_norm.continuousOn
        let r : ℝ := ‖ζ₁‖
        have hr1 : r < 1 := mem_ball_zero_iff.mp (hK_sub hζ₁)
        exact (tendstoUniformlyOn_tsum
          (hBl.2.mul_left (4 * B₀ * Real.exp (2 * M) / (δ_u * (1 - r) ^ 2)))
          (fun k ζ hζ ↦ hTinf_bound hr1 k ζ hζ)).mono
          fun ζ hζ ↦ mem_closedBall_zero_iff.mpr (hmax hζ)
    exact hloc_φ.differentiableOn (Eventually.of_forall fun s ↦
      DifferentiableOn.fun_sum fun k _ ↦
        ((((differentiableOn_const (w k)).mul
          ((isBoundedHolomorphicOn_blaschkeSeqMap 1 (hBl_punc k)).differentiableOn.div_const _)).mul
          fun ζ hζ ↦ (differentiableAt_closedBall_blocks (hzb k)
            (ball_subset_closedBall hζ)).2.2.differentiableWithinAt).mul (hDiff_E k))) isOpen_ball
  have hBound_φ : ∀ ζ₀ ∈ ball (0 : ℂ) 1, ‖φ ζ₀‖ ≤ B₀ * Real.exp (2 * M) / δ_u := fun ζ₀ hζ₀ ↦ by
    let r₀ : ℝ := ‖ζ₀‖
    have hr₀ : r₀ < 1 := mem_ball_zero_iff.mp hζ₀
    have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀
    let gseq (N : ℕ) (k : ℕ) : ℂ := if k < N then T_fin (Finset.range N) k ζ₀ else 0
    have hΦ_eq : ∀ N : ℕ, Φ_fin (Finset.range N) ζ₀ = ∑' k : ℕ, gseq N k := fun N ↦ by
      rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
        have hnk : ¬ k < N := by simpa using hk
        simp [gseq, hnk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [gseq, Finset.mem_range.mp hk]
    have hg_bound : ∀ N k : ℕ,
        ‖gseq N k‖ ≤ (4 * B₀ * Real.exp (2 * M) / (δ_u * (1 - r₀) ^ 2)) * (1 - ‖z k‖) :=
      fun N k ↦ by
        dsimp [gseq]; split_ifs with hkN
        · dsimp [T_fin]
          rw [norm_mul, norm_mul, norm_mul, norm_div]
          have hB_le : ‖B_fin (Finset.range N) k ζ₀‖ ≤ 1 := by
            dsimp [B_fin]; rw [Complex.norm_prod]
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
              rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
              exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hζ₀ (hzb j)).le).trans_eq
              Finset.prod_const_one
          have hdiv : ‖B_fin (Finset.range N) k ζ₀‖ / ‖B_fin (Finset.range N) k (z k)‖ ≤ 1 / δ_u :=
            div_le_div₀ zero_le_one hB_le hδ_u (hBfin_ge _ k)
          have hK := (norm_jonesHerglotz_and_kernelSq_le (hz_lt k) hr₀
            (mem_closedBall_zero_iff.mpr le_rfl)).2
          have hE : ‖E_fin (Finset.range N) k ζ₀‖ ≤ Real.exp (2 * M) := by
            refine (hEfin_le (Finset.range N) k ζ₀).trans (Real.exp_le_exp.mpr ?_)
            have hnn : 0 ≤ ∑ j ∈ Finset.range N with ‖z k‖ ≤ ‖z j‖, (jonesHerglotz (z j) ζ₀).re :=
              Finset.sum_nonneg fun j _ ↦ re_jonesHerglotz_nonneg (hz_lt j) hr₀.le
            linarith
          have h1 : ‖w k‖ * (‖B_fin (Finset.range N) k ζ₀‖ / ‖B_fin (Finset.range N) k (z k)‖) ≤
              B₀ / δ_u := by
            simpa [div_eq_mul_inv] using mul_le_mul (hw_le k) hdiv
              (div_nonneg (norm_nonneg _) (norm_nonneg _)) hB₀
          have h2 := mul_le_mul (mul_le_mul h1 hK (norm_nonneg _) (div_nonneg hB₀ hδ_u.le)) hE
            (norm_nonneg _) (mul_nonneg (div_nonneg hB₀ hδ_u.le)
              (mul_nonneg (by positivity) (sub_nonneg.mpr (hz_lt k).le)))
          exact h2.trans_eq (by field_simp [hδ_u.ne', h1r₀.ne'])
        · rw [norm_zero]; exact mul_nonneg (by positivity) (sub_nonneg.mpr (hz_lt k).le)
    have hg_tendsto : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ gseq N k) atTop (𝓝 (T_inf k ζ₀)) := fun k ↦ by
      have hB_t : ∀ u ∈ ball (0 : ℂ) 1,
          Tendsto (fun N : ℕ ↦ B_fin (Finset.range N) k u) atTop (𝓝 (B_inf k u)) := fun u hu ↦ by
        have ht := (hBinf_mul k hu).hasProd.comp (tendsto_subtype_range (· ≠ k))
        dsimp [B_inf] at *; rw [blaschkeSeqMap_def, Circle.coe_one, one_mul]
        refine ht.congr fun N ↦ ?_
        dsimp [Function.comp, B_fin]
        rw [Finset.prod_subtype_eq_prod_filter (fun j ↦ normalizedBlaschkeFactor (z j) u),
          Finset.filter_ne']
      have hE_t : Tendsto (fun N : ℕ ↦ E_fin (Finset.range N) k ζ₀) atTop (𝓝 (E_inf k ζ₀)) := by
        have hsum_diff := (hsum_H k (hzb k)).sub (hsum_H k hζ₀)
        have ht := hsum_diff.hasSum.comp (tendsto_subtype_range (fun j ↦ ‖z k‖ ≤ ‖z j‖))
        have hexp := Complex.continuous_exp.continuousAt.tendsto.comp ht
        refine hexp.congr fun N ↦ ?_
        dsimp [Function.comp, E_fin]
        congr 1
        exact Finset.sum_subtype_eq_sum_filter
          (fun j ↦ jonesHerglotz (z j) (z k) - jonesHerglotz (z j) ζ₀)
      have hB_ne : B_inf k (z k) ≠ 0 :=
        norm_ne_zero_iff.mp (hδ_u.trans_le (hBinf_ge k)).ne'
      have hmain : Tendsto (fun N : ℕ ↦ T_fin (Finset.range N) k ζ₀) atTop (𝓝 (T_inf k ζ₀)) :=
        (((tendsto_const_nhds.mul ((hB_t ζ₀ hζ₀).div (hB_t (z k) (hzb k)) hB_ne)).mul
          tendsto_const_nhds).mul hE_t)
      refine hmain.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop k] with N hN
      simp [gseq, hN]
    have hΦ_t : Tendsto (fun N : ℕ ↦ Φ_fin (Finset.range N) ζ₀) atTop (𝓝 (φ ζ₀)) := by
      simp_rw [hΦ_eq]
      exact tendsto_tsum_of_dominated_convergence
        (hBl.2.mul_left (4 * B₀ * Real.exp (2 * M) / (δ_u * (1 - r₀) ^ 2))) hg_tendsto
        (Eventually.of_forall fun N k ↦ hg_bound N k)
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hΦ_t)
      (Eventually.of_forall fun N ↦ hΦ_bound (Finset.range N) hζ₀)
  have hInterp : ∀ n : ℕ, φ (z n) = w n := fun n ↦ by
    dsimp [φ]
    rw [tsum_eq_single n]
    · dsimp [T_inf]
      have hB_ne : B_inf n (z n) ≠ 0 := norm_ne_zero_iff.mp (hδ_u.trans_le (hBinf_ge n)).ne'
      have hK1 : jonesKernelSq (z n) (z n) = 1 := by
        have hpos : 0 < 1 - ‖z n‖ ^ 2 :=
          sub_pos.mpr (sq_lt_one_iff₀ (norm_nonneg _) |>.mpr (hz_lt n))
        rw [jonesKernelSq, Complex.conj_mul',
          show (1 : ℂ) - (‖z n‖ : ℂ) ^ 2 = ((1 - ‖z n‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          div_self (Complex.ofReal_ne_zero.mpr hpos.ne'), one_pow]
      have hE1 : E_inf n (z n) = 1 := by simp [E_inf]
      rw [div_self hB_ne, hK1, hE1, mul_one, mul_one, mul_one]
    · intro k hkn
      have hB0 : B_inf k (z n) = 0 := by
        have hiff := coe_blaschkeSeqHInfty_eq_zero_iff 1 (hBl_punc k) ⟨z n, hzb n⟩
        rw [coe_blaschkeSeqHInfty_apply] at hiff
        exact hiff.mpr ⟨⟨n, hkn.symm⟩, rfl⟩
      simp [T_inf, hB0]
  exact ⟨φ, ⟨hDiff_φ, B₀ * Real.exp (2 * M) / δ_u, by positivity, hBound_φ⟩, hInterp⟩

/-- Non-vacuity witness: the dyadic radial sequence `z_n = 1 - 2^{-(n+1)}` is an
$H^\infty(\mathbb{D})$-interpolating sequence (both weakly separated and Carleson). -/
theorem isHInftyInterpolatingSeq_dyadicRadial :
    IsHInftyInterpolatingSeq (fun n : ℕ ↦ ((1 - (2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ)) := by
  let d : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
  let z : ℕ → ℂ := fun n ↦ ((1 - d n : ℝ) : ℂ)
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ by dsimp [d]; positivity
  have hd_le_half : ∀ n : ℕ, d n ≤ 1 / 2 := fun n ↦ by
    dsimp [d]; rw [pow_succ']
    have : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hzn_norm : ∀ n : ℕ, ‖z n‖ = 1 - d n := fun n ↦
    Complex.norm_of_nonneg (by linarith [hd_le_half n])
  have hzb : ∀ n : ℕ, z n ∈ ball (0 : ℂ) 1 := fun n ↦ by
    rw [mem_ball_zero_iff, hzn_norm n]; linarith [hd_pos n]
  have hsep : IsWeaklySeparatedSeq z := by
    refine ⟨hzb, 1 / 3, by positivity, ?_⟩
    have hlt_case : ∀ {m n : ℕ}, m < n → 1 / 3 ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n) :=
      fun {m n} hmn ↦ by
        have hd_le : d n ≤ d m / 2 := by
          dsimp [d]
          have h1 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (m + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact h1.trans_eq (by rw [pow_succ']; ring)
        rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
        have hnum : d m / 2 ≤ ‖z m - z n‖ := by
          dsimp [z]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            show (1 - d m) - (1 - d n) = -(d m - d n) by ring, abs_neg,
            abs_of_nonneg (by linarith [hd_pos n])]
          linarith
        have hden_eq : ‖1 - starRingEnd ℂ (z n) * z m‖ = d m + d n - d m * d n := by
          dsimp [z]; rw [Complex.conj_ofReal]
          have hpos : 0 < 1 - (1 - d n) * (1 - d m) := by
            nlinarith [hd_pos m, hd_pos n, hd_le_half m, hd_le_half n]
          rw [show (1 : ℂ) - ((1 - d n : ℝ) : ℂ) * ((1 - d m : ℝ) : ℂ) =
            ((1 - (1 - d n) * (1 - d m) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_of_nonneg hpos.le]
          ring
        have hden_pos : 0 < ‖1 - starRingEnd ℂ (z n) * z m‖ := by
          rw [hden_eq]; nlinarith [hd_pos m, hd_pos n, hd_le_half m]
        rw [le_div_iff₀ hden_pos, hden_eq]
        nlinarith [hd_pos m, hd_pos n]
    intro m n hmn
    rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
    · exact hlt_case hlt
    · rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hlt_case hgt
  have hcarl : IsCarlesonSeq z := by
    refine ⟨32 * 4, isCarlesonSeqWith_of_carlesonSquare_bound (by norm_num) hzb
      fun a len hlen0 _ ↦ ?_⟩
    rw [carlesonCountingMeasure_apply z measurableSet_carlesonSquare, _root_.tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let s' : Finset ℕ := s.filter (fun n ↦ d n ≤ len)
    calc ∑ n ∈ s, (carlesonSquare a len).indicator
          (fun w : ℂ ↦ ENNReal.ofReal (1 - ‖w‖ ^ 2)) (z n)
      _ ≤ ∑ n ∈ s', ENNReal.ofReal (2 * d n) := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ d n ≤ len)]
        have hzero : ∑ n ∈ s.filter (fun n ↦ ¬ d n ≤ len),
            (carlesonSquare a len).indicator (fun w : ℂ ↦ ENNReal.ofReal (1 - ‖w‖ ^ 2)) (z n) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            have hnot : z n ∉ carlesonSquare a len := fun hm ↦
              (Finset.mem_filter.mp hn).2
                (by have := hm.2.2; rwa [hzn_norm n, sub_sub_cancel] at this)
            simp [hnot]
        rw [hzero, add_zero]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        by_cases hm : z n ∈ carlesonSquare a len
        · rw [indicator_of_mem hm]
          exact ENNReal.ofReal_le_ofReal (by rw [hzn_norm n]; nlinarith [hd_pos n, hd_le_half n])
        · simp [hm]
      _ = ENNReal.ofReal (∑ n ∈ s', 2 * d n) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by linarith [hd_pos n]).symm
      _ ≤ ENNReal.ofReal (4 * len) := by
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hs' : s'.Nonempty
        · let n₀ : ℕ := s'.min' hs'
          have hn₀ : d n₀ ≤ len := (Finset.mem_filter.mp (Finset.min'_mem s' hs')).2
          have hrew : ∑ n ∈ s', 2 * d n =
              (2 * d n₀) * ∑ n ∈ s', (1 / 2 : ℝ) ^ (n - n₀) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hle := Finset.min'_le s' n hn
            dsimp [d]
            rw [← one_div, show n + 1 = (n₀ + 1) + (n - n₀) by omega, pow_add]
            ring
          have hinj : ∀ a ∈ s', ∀ b ∈ s', a - n₀ = b - n₀ → a = b := fun a ha b hb hab ↦ by
            have ha0 := Finset.min'_le s' a ha; have hb0 := Finset.min'_le s' b hb; omega
          have hsum_le : ∑ n ∈ s', (1 / 2 : ℝ) ^ (n - n₀) ≤ 2 := by
            rw [← Finset.sum_image hinj]
            exact (summable_geometric_two.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
              tsum_geometric_two
          have hsum_nn : 0 ≤ ∑ n ∈ s', (1 / 2 : ℝ) ^ (n - n₀) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          nlinarith [hd_pos n₀]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs', Finset.sum_empty]; linarith
  exact isHInftyInterpolatingSeq_of_weaklySeparated_of_carleson hsep hcarl

/-- Negative non-vacuity witness: the constant zero sequence is not weakly separated. -/
theorem not_isWeaklySeparatedSeq_const_zero : ¬ IsWeaklySeparatedSeq (fun _ : ℕ ↦ (0 : ℂ)) := by
  rintro ⟨_, δ, hδ, hpair⟩
  have h := hpair 0 1 zero_ne_one
  simp at h; linarith

/-- Negative non-vacuity witness: the constant zero sequence is not
$H^\infty(\mathbb{D})$-interpolating. -/
theorem not_isHInftyInterpolatingSeq_const_zero :
    ¬ IsHInftyInterpolatingSeq (fun _ : ℕ ↦ (0 : ℂ)) :=
  fun h ↦ zero_ne_one (h.injective rfl)

end JonesInterpolation

end Complex
