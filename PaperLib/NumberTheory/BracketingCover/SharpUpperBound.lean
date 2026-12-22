module

public import PaperLib.NumberTheory.BracketingCover.Basic
public import PaperLib.NumberTheory.BracketingCover.DeltaCover
public import Mathlib.Analysis.SpecialFunctions.Stirling
import PaperLib.NumberTheory.BracketingCover.Bounds
import PaperLib.NumberTheory.BracketingCover.Geometry

/-!
# Sharp Dimensional-Induction and Stirling Upper Bounds for Bracketing Covers

Sharp factorial upper bounds $N_{[\,]}(\mathcal{C}_d, \delta) \le \frac{d^d}{d!}(\delta^{-1}+1)^d$
and $N_{[\,]}(\mathcal{R}_d, \delta) \le \bigl(\frac{d^d}{d!}(2\delta^{-1}+1)^d\bigr)^2$ obtained
by refined coordinate slicing (Gnewuch, 2008), matching $\delta$-covering number bounds, and
Stirling exponential upper bounds with explicit $\sqrt{2 \pi d}$ factors. For convenience, the
weaker scaled corollaries with factor $c_s = \max(1, (11/10)^{s - 101}) \ge 1$ are also recorded.

## Main declarations

* `exists_isBracketingCover_card_le_sharp`, `bracketingNumber_toNat_le_sharp`,
  `setBracketingNumber_anchoredBoxes_toNat_le_sharp`,
  `inv_pow_le_setBracketingNumber_anchoredBoxes_le_sharp`,
  `setCoveringNumber_anchoredBoxes_toNat_le_sharp`: sharp dimensional-induction upper bounds
  (and two-sided anchored-box estimate) for corner-space brackets, anchored boxes $\mathcal{C}_d$,
  and anchored-box $\delta$-covers.
* `setBracketingNumber_unanchoredBoxes_toNat_le_sharp`,
  `setCoveringNumber_unanchoredBoxes_toNat_le_sharp`: sharp quadratic upper bounds for unanchored
  boxes $\mathcal{R}_d$.
* `gpwConstant`, `gpwConstant_def`, `one_le_gpwConstant`, `gpwConstant_pos`,
  `gpwConstant_eq_one_of_le`, `gpwConstant_eq_zpow_of_ge`,
  `setBracketingNumber_anchoredBoxes_toNat_le_gpw`,
  `setBracketingNumber_unanchoredBoxes_toNat_le_gpw`: auxiliary factor $c_s \ge 1$ and the
  corresponding weaker scaled corollaries.
* `pow_div_factorial_le_exp_div_sqrt_two_pi_mul`, `pow_div_factorial_le_exp`,
  `pow_div_factorial_le_exp_nat`, `bracketingNumber_toNat_le_exp_stirling`,
  `setBracketingNumber_anchoredBoxes_toNat_le_exp_stirling`,
  `setBracketingNumber_unanchoredBoxes_toNat_le_exp_stirling`,
  `setBracketingNumber_anchoredBoxes_toNat_le_exp`,
  `setBracketingNumber_unanchoredBoxes_toNat_le_exp`,
  `setCoveringNumber_anchoredBoxes_toNat_le_exp_stirling`,
  `setCoveringNumber_unanchoredBoxes_toNat_le_exp_stirling`: Stirling-type exponential upper
  bounds for anchored and unanchored axis-parallel boxes.

## References

* Jasmin Fiedler, Michael Gnewuch, Christian Weiß, *New Bounds for the Extreme and the Star
  Discrepancy of Double-Infinite Matrices*, arXiv:2305.04686 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace NumberTheory.BracketingCover

/-! ### 1. Sharp Dimensional-Induction Upper Bound -/

section SharpInduction

private lemma mul_pow_pred_le_add_one_pow_sub' {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    (d : ℝ) * u ^ (d - 1) ≤ (u + 1) ^ d - u ^ d := by
  have hadd : (u + 1) ^ d =
      (∑ k ∈ Finset.range d, u ^ k * (d.choose k : ℝ)) + u ^ d := by
    rw [add_pow, Finset.sum_range_succ]; simp
  have hsplit : ∑ k ∈ Finset.range d, u ^ k * (d.choose k : ℝ) =
      (∑ k ∈ Finset.range (d - 1), u ^ k * (d.choose k : ℝ)) +
        u ^ (d - 1) * (d.choose (d - 1) : ℝ) := by
    rw [← Nat.sub_add_cancel hd, Finset.sum_range_succ, Nat.sub_add_cancel hd]
  have hchoose : d.choose (d - 1) = d := by
    rw [← Nat.choose_symm (Nat.sub_le d 1), Nat.sub_sub_self hd, Nat.choose_one_right]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (d - 1), u ^ k * (d.choose k : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hu k) (Nat.cast_nonneg _)
  rw [hadd, hsplit, hchoose]; linarith

private lemma sum_Icc_two_telescope (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m,
        (((k : ℝ) + (n : ℝ)) ^ (n + 1) - (((k - 1 : ℕ) : ℝ) + (n : ℝ)) ^ (n + 1)) =
      ((m : ℝ) + (n : ℝ)) ^ (n + 1) - ((n : ℝ) + 1) ^ (n + 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp [add_comm]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih, Nat.add_sub_cancel]
    push_cast
    ring

private lemma isDeltaBracket_snoc' {d : ℕ} {δ a b h : ℝ} {u v : Fin d → ℝ}
    (huv : IsDeltaBracket ((δ - h) / a) u v) (ha0 : 0 ≤ a) (hapos : 0 < a) (hab : a ≤ b)
    (hb1 : b ≤ 1) (hba : b - a ≤ h) :
    IsDeltaBracket δ (Fin.snoc u a) (Fin.snoc v b) := by
  have hmem_u := mem_closedUnitCube_iff.mp huv.left_mem_closedUnitCube
  have hmem_v := mem_closedUnitCube_iff.mp huv.right_mem_closedUnitCube
  refine isDeltaBracket_iff.mpr
    ⟨mem_closedUnitCube_iff.mpr (Fin.forall_fin_succ'.mpr
        ⟨fun i ↦ by simpa using hmem_u i, by simpa using ⟨ha0, hab.trans hb1⟩⟩),
     mem_closedUnitCube_iff.mpr (Fin.forall_fin_succ'.mpr
        ⟨fun i ↦ by simpa using hmem_v i, by simpa using ⟨ha0.trans hab, hb1⟩⟩),
     Fin.forall_fin_succ'.mpr ⟨fun i ↦ by simpa using huv.le i, by simpa using hab⟩, ?_⟩
  rw [bracketWeight_def, cornerVolume_def, cornerVolume_def, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hw := huv.weight_le
  rw [bracketWeight_def, cornerVolume_def, cornerVolume_def, le_div_iff₀ hapos] at hw
  have hVb_le : (∏ i : Fin d, v i) ≤ 1 := by
    simpa [cornerVolume_def] using cornerVolume_le_one huv.right_mem_closedUnitCube
  have hid : (∏ i : Fin d, v i) * b - (∏ i : Fin d, u i) * a =
      ((∏ i : Fin d, v i) - ∏ i : Fin d, u i) * a + (∏ i : Fin d, v i) * (b - a) := by ring
  linarith [(mul_le_of_le_one_left (sub_nonneg.mpr hab) hVb_le).trans hba]

private lemma exists_isBracketingCover_slice_zero' {d : ℕ} {δ h : ℝ} (hpos : 0 < h)
    (hδ : h ≤ δ) :
    ∃ ℬ : Finset ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)),
      ℬ.card ≤ 1 ∧ (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧
      (∀ x ∈ closedUnitCube (d + 1), x (Fin.last d) ≤ min 1 h →
        ∃ p ∈ ℬ, x ∈ closedBox p.1 p.2) := by
  let t1 : ℝ := min 1 h
  let v0 : Fin (d + 1) → ℝ := Fin.snoc (1 : Fin d → ℝ) t1
  refine ⟨{(0, v0)}, by simp, fun p hp ↦ ?_, fun x hx hxt ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hp]
    have ht1_nn : 0 ≤ t1 := le_min zero_le_one hpos.le
    refine isDeltaBracket_iff.mpr
      ⟨zero_mem_closedUnitCube (d + 1),
       mem_closedUnitCube_iff.mpr (Fin.forall_fin_succ'.mpr
          ⟨fun i ↦ by simp [v0], by simpa [v0] using ⟨ht1_nn, min_le_left 1 h⟩⟩),
       Fin.forall_fin_succ'.mpr ⟨fun i ↦ by simp [v0], by simpa [v0] using ht1_nn⟩, ?_⟩
    rw [bracketWeight_def, cornerVolume_def, cornerVolume_def, Fin.prod_univ_castSucc]
    simp only [v0, Pi.zero_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.one_apply,
      Finset.prod_const_one, one_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.last d)) rfl, sub_zero]
    exact (min_le_right 1 h).trans hδ
  · refine ⟨(0, v0), Finset.mem_singleton_self _, mem_closedBox_iff_forall.mpr fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [v0] using ⟨(mem_closedUnitCube_iff.mp hx (Fin.last d)).1, hxt⟩
    · simpa [v0] using mem_closedUnitCube_iff.mp hx j.castSucc

private lemma exists_isBracketingCover_slice_pos_sharp {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (ih : ∀ {η : ℝ}, 0 < η → ∃ ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ)),
      IsBracketingCover d η ℬ ∧
        (ℬ.card : ℝ) ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) * (η⁻¹ + 1) ^ d)
    {k : ℕ} (hk : 2 ≤ k) (hk_lt : ((k - 1 : ℕ) : ℝ) * (δ / (d + 1 : ℝ)) < 1) :
    ∃ ℬ : Finset ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)),
      (ℬ.card : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) ∧
      (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧
      (∀ x ∈ closedUnitCube (d + 1),
        min 1 (((k - 1 : ℕ) : ℝ) * (δ / (d + 1 : ℝ))) ≤ x (Fin.last d) →
        x (Fin.last d) ≤ min 1 ((k : ℝ) * (δ / (d + 1 : ℝ))) →
        ∃ p ∈ ℬ, x ∈ closedBox p.1 p.2) := by
  classical
  set h : ℝ := δ / (d + 1 : ℝ)
  set a : ℝ := ((k - 1 : ℕ) : ℝ) * h
  set b : ℝ := min 1 ((k : ℝ) * h)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < d + 1 := by linarith
  have hh_pos : 0 < h := div_pos hδ hd1_pos
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a := mul_pos hk1_pos hh_pos
  have hab : a ≤ b := le_min hk_lt.le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hh_pos.le)
  have hba_leh : b - a ≤ h := by
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
    linarith [min_le_right 1 ((k : ℝ) * h),
      show (k : ℝ) * h - a = h by dsimp [a]; rw [hk_eq]; ring]
  set η : ℝ := (d : ℝ) / ((k - 1 : ℕ) : ℝ)
  have hη_eq : η = (δ - h) / a := by
    have hδh : δ - h = (d : ℝ) * h := by dsimp [h]; field_simp [hd1_pos.ne']; ring
    dsimp [η, a]; rw [hδh, mul_div_mul_right _ _ hh_pos.ne']
  obtain ⟨ℬ₀, hℬ₀_cov, hℬ₀_card⟩ := ih (div_pos hd_pos hk1_pos)
  let lift : (Fin d → ℝ) × (Fin d → ℝ) → (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) :=
    fun p ↦ (Fin.snoc p.1 a, Fin.snoc p.2 b)
  refine ⟨ℬ₀.image lift, ?_, fun q hq ↦ ?_, fun x hx hxa hxb ↦ ?_⟩
  · have hrhs : ((d : ℝ) ^ d / (d.factorial : ℝ)) * (η⁻¹ + 1) ^ d =
        (((k - 1 : ℕ) : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, ← mul_pow]
      congr 2
      dsimp [η]
      field_simp [hd_pos.ne', hk1_pos.ne']
    rw [hrhs] at hℬ₀_card
    exact (Nat.cast_le.mpr Finset.card_image_le).trans hℬ₀_card
  · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact isDeltaBracket_snoc' (hη_eq ▸ (isBracketingCover_iff.mp hℬ₀_cov).1 p hp) ha_pos.le
      ha_pos hab (min_le_left 1 _) hba_leh
  · have hinit : Fin.init x ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦ by
      simpa [Fin.init] using mem_closedUnitCube_iff.mp hx i.castSucc
    rcases Set.mem_iUnion₂.mp ((isBracketingCover_iff.mp hℬ₀_cov).2 hinit) with ⟨p, hp, hpx⟩
    refine ⟨lift p, Finset.mem_image_of_mem lift hp, ?_⟩
    have hxa' : a ≤ x (Fin.last d) := by rwa [min_eq_right hk_lt.le] at hxa
    rw [← Fin.snoc_init_self x, mem_closedBox_iff_forall]
    exact Fin.forall_fin_succ'.mpr
      ⟨fun i ↦ by simpa [lift] using mem_closedBox_iff_forall.mp hpx i,
        by simpa [lift] using ⟨hxa', hxb⟩⟩

private lemma exists_slice_index' {m : ℕ} {t h : ℝ} (hm_ge : 1 ≤ (m : ℝ) * h)
    (ht1 : t ≤ 1) (ht_gt : min 1 h < t) :
    ∃ k₀ ∈ Finset.Icc 2 m,
      min 1 (((k₀ - 1 : ℕ) : ℝ) * h) ≤ t ∧ t ≤ min 1 ((k₀ : ℝ) * h) := by
  let S := Finset.filter (fun k : ℕ ↦ t ≤ min 1 ((k : ℝ) * h)) (Finset.Icc 2 m)
  have hS_ne : S.Nonempty := by
    refine ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, by rwa [min_eq_left hm_ge]⟩⟩
    by_contra hm_lt
    have hm_le : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
    · simp at hm_ge; linarith
    · rw [Nat.cast_one, one_mul] at hm_ge
      exact (by rwa [min_eq_left hm_ge] at ht_gt : 1 < t).not_ge ht1
  let k₀ := S.min' hS_ne
  have hk₀ := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  refine ⟨k₀, hk₀.1, ?_, hk₀.2⟩
  by_cases hk₀2 : k₀ = 2
  · rw [hk₀2]; simpa using ht_gt.le
  · have h2 := (Finset.mem_Icc.mp hk₀.1).1
    have hm2 := (Finset.mem_Icc.mp hk₀.1).2
    by_contra hlt
    have hmem' : k₀ - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (not_le.mp hlt).le⟩
    have := Finset.min'_le S (k₀ - 1) hmem'; omega

private lemma sharp_step_bound {n m : ℕ} (hm_pos : 1 ≤ m) {δ : ℝ}
    (hm_lt : (m : ℝ) < (n + 1 : ℝ) / δ + 1) {card₁ : ℕ} (hcard₁ : card₁ ≤ 1)
    {c : ℕ → ℕ} (hc : ∀ k ∈ Finset.Icc 2 m,
      (c k : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + (n : ℝ)) ^ n / (n.factorial : ℝ)) :
    (card₁ : ℝ) + ∑ k ∈ Finset.Icc 2 m, (c k : ℝ) ≤
      (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * (δ⁻¹ + 1) ^ (n + 1) := by
  have hfac_n : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_n1 : (0 : ℝ) < (n + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum_c : ∑ k ∈ Finset.Icc 2 m, (c k : ℝ) ≤
      (∑ k ∈ Finset.Icc 2 m, (((k - 1 : ℕ) : ℝ) + (n : ℝ)) ^ n) / (n.factorial : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hc
  have htel_le : (n + 1 : ℝ) * ∑ k ∈ Finset.Icc 2 m, (((k - 1 : ℕ) : ℝ) + (n : ℝ)) ^ n ≤
      ((m : ℝ) + (n : ℝ)) ^ (n + 1) - ((n : ℝ) + 1) ^ (n + 1) := by
    rw [← sum_Icc_two_telescope n hm_pos, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hstep := mul_pow_pred_le_add_one_pow_sub' (d := n + 1) (by omega)
      (by positivity : 0 ≤ ((k - 1 : ℕ) : ℝ) + (n : ℝ))
    rw [Nat.add_sub_cancel] at hstep
    have hcast : ((k - 1 : ℕ) : ℝ) + (n : ℝ) + 1 = (k : ℝ) + (n : ℝ) := by
      rw [Nat.cast_sub hk1]; push_cast; ring
    rw [hcast] at hstep
    simpa only [Nat.cast_add, Nat.cast_one] using hstep
  have hfac_succ : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
  have hdiv : (∑ k ∈ Finset.Icc 2 m, (((k - 1 : ℕ) : ℝ) + (n : ℝ)) ^ n) / (n.factorial : ℝ) ≤
      (((m : ℝ) + (n : ℝ)) ^ (n + 1) - ((n : ℝ) + 1) ^ (n + 1)) / ((n + 1).factorial : ℝ) := by
    rw [hfac_succ, ← div_div, div_le_div_iff_of_pos_right hfac_n, le_div_iff₀ hn1_pos]
    linarith
  have hfac_le_pow : ((n + 1).factorial : ℝ) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le_pow (n + 1))
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h
  have hcard1_le : (card₁ : ℝ) ≤ ((n : ℝ) + 1) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (by exact_mod_cast hcard₁ : (card₁ : ℝ) ≤ 1).trans ((one_le_div hfac_n1).mpr hfac_le_pow)
  have hcomb : (card₁ : ℝ) + ∑ k ∈ Finset.Icc 2 m, (c k : ℝ) ≤
      ((m : ℝ) + (n : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have hsplit : (((m : ℝ) + (n : ℝ)) ^ (n + 1) - ((n : ℝ) + 1) ^ (n + 1)) /
          ((n + 1).factorial : ℝ) +
        ((n : ℝ) + 1) ^ (n + 1) / ((n + 1).factorial : ℝ) =
        ((m : ℝ) + (n : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [← add_div]; ring
    linarith
  have hmn_le : (m : ℝ) + (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (δ⁻¹ + 1) := by
    have hdiv_eq : (n + 1 : ℝ) / δ = ((n : ℝ) + 1) * δ⁻¹ := by rw [div_eq_mul_inv]
    push_cast
    linarith
  have hpow : ((m : ℝ) + (n : ℝ)) ^ (n + 1) ≤ (((n + 1 : ℕ) : ℝ) * (δ⁻¹ + 1)) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) hmn_le (n + 1)
  have hdiv_pow : ((m : ℝ) + (n : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
      (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * (δ⁻¹ + 1) ^ (n + 1) := by
    rw [div_mul_eq_mul_div, ← mul_pow]
    exact (div_le_div_iff_of_pos_right hfac_n1).mpr hpow
  exact hcomb.trans hdiv_pow

/-- Sharp dimensional-induction upper bound: for every $d \ge 1$ and $\delta > 0$, there exists a
finite corner-space $\delta$-bracketing cover $\mathcal{B}$ of $[0, 1]^d$ satisfying
$|\mathcal{B}| \le \frac{d^d}{d!}(\delta^{-1} + 1)^d$. -/
theorem exists_isBracketingCover_card_le_sharp :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {δ : ℝ}, 0 < δ →
      ∃ ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ)),
        IsBracketingCover d δ ℬ ∧
        (ℬ.card : ℝ) ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d
  | 0, hd, _, _ => by omega
  | 1, _, δ, hδ => by
    refine ⟨equidistantGridCover 1 δ, isBracketingCover_equidistantGridCover 1 hδ, ?_⟩
    have hcard : ((equidistantGridCover 1 δ).card : ℝ) ≤ ⌈(1 : ℝ) / δ⌉₊ := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (card_equidistantGridCover_le (d := 1) le_rfl hδ)
    have hceil : (⌈(1 : ℝ) / δ⌉₊ : ℝ) < (1 : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul, pow_one,
      one_div] at *
    linarith
  | d + 2, _, δ, hδ => by
    classical
    set n : ℕ := d + 1
    have hn : 1 ≤ n := by omega
    have ih : ∀ {η : ℝ}, 0 < η → ∃ ℬ : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
        IsBracketingCover n η ℬ ∧
        (ℬ.card : ℝ) ≤ ((n : ℝ) ^ n / (n.factorial : ℝ)) * (η⁻¹ + 1) ^ n :=
      fun hη ↦ exists_isBracketingCover_card_le_sharp hn hη
    set h : ℝ := δ / (n + 1 : ℝ)
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hh_pos : 0 < h := div_pos hδ hn1_pos
    have hh_le : h ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    set m : ℕ := ⌈(n + 1 : ℝ) / δ⌉₊
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (div_pos hn1_pos hδ)
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) * h := by
      have hm_ceil : (n + 1 : ℝ) / δ ≤ m := Nat.le_ceil _
      rw [div_le_iff₀ hδ] at hm_ceil
      dsimp [h]; rw [mul_div_assoc', le_div_iff₀ hn1_pos]; linarith
    have hk_lt : ∀ k ∈ Finset.Icc 2 m, ((k - 1 : ℕ) : ℝ) * h < 1 := fun k hk ↦ by
      have hk_le : k - 1 < m := by have := Finset.mem_Icc.mp hk; omega
      have hsub_lt : ((k - 1 : ℕ) : ℝ) < (n + 1 : ℝ) / δ := Nat.lt_ceil.mp hk_le
      dsimp [h]; rw [mul_div_assoc', div_lt_one hn1_pos]; rwa [lt_div_iff₀ hδ] at hsub_lt
    obtain ⟨ℬ₁, hℬ₁_card, hℬ₁_br, hℬ₁_cov⟩ := exists_isBracketingCover_slice_zero' hh_pos hh_le
    have hslice : ∀ k ∈ Finset.Icc 2 m,
        ∃ ℬ : Finset ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)),
          (ℬ.card : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + (n : ℝ)) ^ n / (n.factorial : ℝ) ∧
          (∀ p ∈ ℬ, IsDeltaBracket δ p.1 p.2) ∧
          (∀ x ∈ closedUnitCube (n + 1),
            min 1 (((k - 1 : ℕ) : ℝ) * h) ≤ x (Fin.last n) →
            x (Fin.last n) ≤ min 1 ((k : ℝ) * h) → ∃ p ∈ ℬ, x ∈ closedBox p.1 p.2) :=
      fun k hk ↦ exists_isBracketingCover_slice_pos_sharp hn hδ ih (Finset.mem_Icc.mp hk).1
        (hk_lt k hk)
    choose ℬk hℬk_card hℬk_br hℬk_cov using hslice
    let ℬ : Finset ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
      ℬ₁ ∪ (Finset.Icc 2 m).attach.biUnion fun k ↦ ℬk k.val k.property
    refine ⟨ℬ, isBracketingCover_iff.mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact hℬ₁_br p hp₁
      · rcases Finset.mem_biUnion.mp hp₂ with ⟨k, _, hpk⟩
        exact hℬk_br k.val k.property p hpk
    · by_cases hx1 : x (Fin.last n) ≤ min 1 h
      · obtain ⟨p, hp, hpx⟩ := hℬ₁_cov x hx hx1
        exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_union_left _ hp, hpx⟩
      · obtain ⟨k₀, hk₀, hge, hle⟩ := exists_slice_index' hm_ge
          (mem_closedUnitCube_iff.mp hx (Fin.last n)).2 (lt_of_not_ge hx1)
        obtain ⟨p, hp, hpx⟩ := hℬk_cov k₀ hk₀ x hx hge hle
        exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨k₀, hk₀⟩, Finset.mem_attach _ _, hp⟩), hpx⟩
    · let c : ℕ → ℕ := fun k ↦ if hk : k ∈ Finset.Icc 2 m then (ℬk k hk).card else 0
      have hcard_le : (ℬ.card : ℝ) ≤ (ℬ₁.card : ℝ) + ∑ k ∈ Finset.Icc 2 m, (c k : ℝ) := by
        have h1 : ℬ.card ≤ ℬ₁.card +
            ((Finset.Icc 2 m).attach.biUnion fun k ↦ ℬk k.val k.property).card :=
          Finset.card_union_le _ _
        have h2 : ((Finset.Icc 2 m).attach.biUnion fun k ↦ ℬk k.val k.property).card ≤
            ∑ k ∈ (Finset.Icc 2 m).attach, (ℬk k.val k.property).card := Finset.card_biUnion_le
        have h3 : ∑ k ∈ (Finset.Icc 2 m).attach, (ℬk k.val k.property).card =
            ∑ k ∈ Finset.Icc 2 m, c k := by
          rw [← Finset.sum_attach (Finset.Icc 2 m) c]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; rw [dite_eq_left k.property]
        have hnat : ℬ.card ≤ ℬ₁.card + ∑ k ∈ Finset.Icc 2 m, c k :=
          h1.trans ((Nat.add_le_add_left h2 _).trans_eq (by rw [h3]))
        exact_mod_cast hnat
      have hstep := sharp_step_bound hm_pos
        (Nat.ceil_lt_add_one (by positivity)) hℬ₁_card (c := c)
        (fun k hk ↦ by dsimp [c]; rw [dite_eq_left hk]; exact hℬk_card k hk)
      exact hcard_le.trans hstep

/-- Sharp upper bound on the corner-space bracketing number: for every $d \ge 1$ and $\delta > 0$,
$N_{[\,]}([0, 1]^d, \delta) \le \frac{d^d}{d!}(\delta^{-1} + 1)^d$. -/
theorem bracketingNumber_toNat_le_sharp {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ((bracketingNumber d δ).toNat : ℝ) ≤
      ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by
  obtain ⟨ℬ, hℬ_cov, hℬ_card⟩ := exists_isBracketingCover_card_le_sharp hd hδ
  exact (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast (bracketingNumber_le_card hℬ_cov))).trans
    hℬ_card

/-- Sharp upper bound on the anchored-box bracketing number: for every $d \ge 1$ and $\delta > 0$,
$N_{[\,]}(\mathcal{C}_d, \delta) \le \frac{d^d}{d!}(\delta^{-1} + 1)^d$. -/
theorem setBracketingNumber_anchoredBoxes_toNat_le_sharp {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact bracketingNumber_toNat_le_sharp hd hδ

/-- Two-sided estimate for the anchored-box bracketing number: for every $d \ge 1$ and
$\delta > 0$, $\delta^{-d} \le N_{[\,]}(\mathcal{C}_d, \delta) \le
\frac{d^d}{d!}(\delta^{-1} + 1)^d$. -/
theorem inv_pow_le_setBracketingNumber_anchoredBoxes_le_sharp {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    δ⁻¹ ^ d ≤ ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ∧
      ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
        ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d :=
  ⟨inv_pow_le_setBracketingNumber_anchoredBoxes_toNat hd hδ,
    setBracketingNumber_anchoredBoxes_toNat_le_sharp hd hδ⟩

/-- Sharp upper bound on the anchored-box $\delta$-covering number: for every $d \ge 1$ and
$\delta > 0$, $N(\mathcal{C}_d, \delta) \le 2 \frac{d^d}{d!}(\delta^{-1} + 1)^d$. -/
theorem setCoveringNumber_anchoredBoxes_toNat_le_sharp {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ((setCoveringNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      2 * ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by
  have hfin := setBracketingNumber_anchoredBoxes_ne_top_of_pos d hδ
  have hle : setCoveringNumber (anchoredBoxes d) δ ≤
      ((2 * (setBracketingNumber (anchoredBoxes d) δ).toNat : ℕ) : ℕ∞) := by
    calc setCoveringNumber (anchoredBoxes d) δ
        ≤ 2 * setBracketingNumber (anchoredBoxes d) δ :=
          setCoveringNumber_le_two_mul_setBracketingNumber (anchoredBoxes d) δ
      _ = 2 * ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℕ∞) := by
          rw [ENat.natCast_toNat hfin]
      _ = ((2 * (setBracketingNumber (anchoredBoxes d) δ).toNat : ℕ) : ℕ∞) := by
          push_cast; rfl
  have hnat : ((setCoveringNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      2 * ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hle
  have hsharp := setBracketingNumber_anchoredBoxes_toNat_le_sharp hd hδ
  calc ((setCoveringNumber (anchoredBoxes d) δ).toNat : ℝ)
      ≤ 2 * ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) := hnat
    _ ≤ 2 * (((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d) :=
        mul_le_mul_of_nonneg_left hsharp zero_le_two
    _ = 2 * ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by ring

end SharpInduction

/-! ### 2. Dimension-Dependent Constant and Unanchored-Box Sharp Bounds -/

section UnanchoredAndGPW

/-- Auxiliary dimension-dependent factor $c_s = \max\bigl(1, (11 / 10)^{s - 101}\bigr) \ge 1$.
Since $c_s \ge 1$, the sharp bounds `setBracketingNumber_anchoredBoxes_toNat_le_sharp` and
`setBracketingNumber_unanchoredBoxes_toNat_le_sharp` hold without this factor. -/
noncomputable def gpwConstant (s : ℕ) : ℝ := max 1 ((11 / 10 : ℝ) ^ ((s : ℤ) - 101))

theorem gpwConstant_def (s : ℕ) :
    gpwConstant s = max 1 ((11 / 10 : ℝ) ^ ((s : ℤ) - 101)) := by rfl

theorem one_le_gpwConstant (s : ℕ) : 1 ≤ gpwConstant s := by
  rw [gpwConstant_def]; exact le_max_left _ _

theorem gpwConstant_pos (s : ℕ) : 0 < gpwConstant s :=
  lt_of_lt_of_le zero_lt_one (one_le_gpwConstant s)

theorem gpwConstant_eq_one_of_le {s : ℕ} (hs : s ≤ 101) : gpwConstant s = 1 := by
  rw [gpwConstant_def]
  exact max_eq_left (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))

theorem gpwConstant_eq_zpow_of_ge {s : ℕ} (hs : 101 ≤ s) :
    gpwConstant s = (11 / 10 : ℝ) ^ ((s : ℤ) - 101) := by
  rw [gpwConstant_def]
  exact max_eq_right (one_le_zpow₀ (by norm_num) (by omega))

/-- Anchored-box bracketing number bound scaled by `gpwConstant d`: for every $d \ge 1$ and
$\delta > 0$, $N_{[\,]}(\mathcal{C}_d, \delta) \le c_d \frac{d^d}{d!}(\delta^{-1} + 1)^d$.
This is a weaker scaled corollary of `setBracketingNumber_anchoredBoxes_toNat_le_sharp` since
`1 ≤ gpwConstant d`. -/
theorem setBracketingNumber_anchoredBoxes_toNat_le_gpw {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      gpwConstant d * ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by
  have hsharp := setBracketingNumber_anchoredBoxes_toNat_le_sharp hd hδ
  have hnn : 0 ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by positivity
  calc ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ)
      ≤ ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := hsharp
    _ ≤ gpwConstant d * (((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d) :=
        le_mul_of_one_le_left hnn (one_le_gpwConstant d)
    _ = gpwConstant d * ((d : ℝ) ^ d / (d.factorial : ℝ)) * (δ⁻¹ + 1) ^ d := by ring

private lemma setBracketingNumber_unanchoredBoxes_toNat_le_sq {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ((setBracketingNumber (unanchoredBoxes d) δ).toNat : ℝ) ≤
      ((setBracketingNumber (anchoredBoxes d) (δ / 2)).toNat : ℝ) ^ 2 := by
  have hfin := setBracketingNumber_anchoredBoxes_ne_top_of_pos d (half_pos hδ)
  have hle : setBracketingNumber (unanchoredBoxes d) δ ≤
      (((setBracketingNumber (anchoredBoxes d) (δ / 2)).toNat ^ 2 : ℕ) : ℕ∞) := by
    calc setBracketingNumber (unanchoredBoxes d) δ
        ≤ (setBracketingNumber (anchoredBoxes d) (δ / 2)) ^ 2 :=
          setBracketingNumber_unanchoredBoxes_le_sq d δ
      _ = ((setBracketingNumber (anchoredBoxes d) (δ / 2)).toNat : ℕ∞) ^ 2 := by
          rw [ENat.natCast_toNat hfin]
      _ = (((setBracketingNumber (anchoredBoxes d) (δ / 2)).toNat ^ 2 : ℕ) : ℕ∞) := by
          push_cast; rfl
  exact_mod_cast ENat.toNat_le_of_le_natCast hle

/-- Sharp upper bound on the unanchored-box bracketing number: for every $d \ge 1$ and
$\delta > 0$,
$N_{[\,]}(\mathcal{R}_d, \delta) \le \bigl(\frac{d^d}{d!}(2\delta^{-1} + 1)^d\bigr)^2$. -/
theorem setBracketingNumber_unanchoredBoxes_toNat_le_sharp {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ((setBracketingNumber (unanchoredBoxes d) δ).toNat : ℝ) ≤
      (((d : ℝ) ^ d / (d.factorial : ℝ)) * (2 * δ⁻¹ + 1) ^ d) ^ 2 := by
  have h1 := setBracketingNumber_unanchoredBoxes_toNat_le_sq (d := d) hδ
  have h2 := setBracketingNumber_anchoredBoxes_toNat_le_sharp hd (half_pos hδ)
  have hinv : (δ / 2)⁻¹ = 2 * δ⁻¹ := by rw [inv_div, div_eq_mul_inv]
  rw [hinv] at h2
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)

/-- Unanchored-box bracketing number bound scaled by `gpwConstant d`: for every $d \ge 1$ and
$\delta > 0$,
$N_{[\,]}(\mathcal{R}_d, \delta) \le \bigl(c_d \frac{d^d}{d!}(2\delta^{-1} + 1)^d\bigr)^2$.
This is a weaker scaled corollary of `setBracketingNumber_unanchoredBoxes_toNat_le_sharp` since
`1 ≤ gpwConstant d`. -/
theorem setBracketingNumber_unanchoredBoxes_toNat_le_gpw {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ((setBracketingNumber (unanchoredBoxes d) δ).toNat : ℝ) ≤
      (gpwConstant d * ((d : ℝ) ^ d / (d.factorial : ℝ)) * (2 * δ⁻¹ + 1) ^ d) ^ 2 := by
  have h1 := setBracketingNumber_unanchoredBoxes_toNat_le_sq (d := d) hδ
  have h2 := setBracketingNumber_anchoredBoxes_toNat_le_gpw hd (half_pos hδ)
  have hinv : (δ / 2)⁻¹ = 2 * δ⁻¹ := by rw [inv_div, div_eq_mul_inv]
  rw [hinv] at h2
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)

/-- Sharp upper bound on the unanchored-box $\delta$-covering number: for every $d \ge 1$ and
$\delta > 0$,
$N(\mathcal{R}_d, \delta) \le 2 \bigl(\frac{d^d}{d!}(2\delta^{-1} + 1)^d\bigr)^2$. -/
theorem setCoveringNumber_unanchoredBoxes_toNat_le_sharp {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ : 0 < δ) :
    ((setCoveringNumber (unanchoredBoxes d) δ).toNat : ℝ) ≤
      2 * (((d : ℝ) ^ d / (d.factorial : ℝ)) * (2 * δ⁻¹ + 1) ^ d) ^ 2 := by
  have hfin := setBracketingNumber_unanchoredBoxes_ne_top_of_pos d hδ
  have hle : setCoveringNumber (unanchoredBoxes d) δ ≤
      ((2 * (setBracketingNumber (unanchoredBoxes d) δ).toNat : ℕ) : ℕ∞) := by
    calc setCoveringNumber (unanchoredBoxes d) δ
        ≤ 2 * setBracketingNumber (unanchoredBoxes d) δ :=
          setCoveringNumber_le_two_mul_setBracketingNumber (unanchoredBoxes d) δ
      _ = 2 * ((setBracketingNumber (unanchoredBoxes d) δ).toNat : ℕ∞) := by
          rw [ENat.natCast_toNat hfin]
      _ = ((2 * (setBracketingNumber (unanchoredBoxes d) δ).toNat : ℕ) : ℕ∞) := by
          push_cast; rfl
  have hnat : ((setCoveringNumber (unanchoredBoxes d) δ).toNat : ℝ) ≤
      2 * ((setBracketingNumber (unanchoredBoxes d) δ).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hle
  exact hnat.trans
    (mul_le_mul_of_nonneg_left (setBracketingNumber_unanchoredBoxes_toNat_le_sharp hd hδ)
      zero_le_two)

end UnanchoredAndGPW

/-! ### 3. Stirling Exponential Upper Bounds -/

section StirlingBounds

/-- Stirling upper bound: for every $d \ge 1$,
$\frac{d^d}{d!} \le \frac{e^d}{\sqrt{2 \pi d}}$. -/
theorem pow_div_factorial_le_exp_div_sqrt_two_pi_mul {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp d / Real.sqrt (2 * Real.pi * d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * d) := Real.sqrt_pos.mpr (by positivity)
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hexp_pos : 0 < Real.exp d := Real.exp_pos d
  have hst := Stirling.le_factorial_stirling d
  have hpow_exp : ((d : ℝ) / Real.exp 1) ^ d = (d : ℝ) ^ d / Real.exp d := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one]
  rw [hpow_exp, mul_div_assoc', div_le_iff₀ hexp_pos] at hst
  rw [div_le_div_iff₀ hfac_pos hsqrt_pos]
  linarith

/-- Simplified Stirling upper bound: for every $d \ge 1$, $\frac{d^d}{d!} \le e^d$.
See `pow_div_factorial_le_exp_nat` for the version valid for all $d \in \mathbb{N}$. -/
theorem pow_div_factorial_le_exp {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp d := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hrad : (1 : ℝ) ≤ 2 * Real.pi * d := by nlinarith [Real.two_le_pi]
  have hsqrt1 : 1 ≤ Real.sqrt (2 * Real.pi * d) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrad
  exact (pow_div_factorial_le_exp_div_sqrt_two_pi_mul hd).trans
    (div_le_self (Real.exp_pos d).le hsqrt1)

/-- Simplified exponential upper bound valid for all $d \in \mathbb{N}$:
$\frac{d^d}{d!} \le e^d$. -/
theorem pow_div_factorial_le_exp_nat (d : ℕ) :
    (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact pow_div_factorial_le_exp hd

/-- Stirling exponential upper bound for corner-space bracketing numbers: for every $d \ge 1$
and $\delta > 0$,
$N_{[\,]}([0, 1]^d, \delta) \le \frac{e^d}{\sqrt{2 \pi d}} (\delta^{-1} + 1)^d$. -/
theorem bracketingNumber_toNat_le_exp_stirling {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ((bracketingNumber d δ).toNat : ℝ) ≤
      (Real.exp d / Real.sqrt (2 * Real.pi * d)) * (δ⁻¹ + 1) ^ d :=
  (bracketingNumber_toNat_le_sharp hd hδ).trans
    (mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp_div_sqrt_two_pi_mul hd) (by positivity))

/-- Stirling exponential upper bound for anchored-box bracketing numbers: for every $d \ge 1$
and $\delta > 0$,
$N_{[\,]}(\mathcal{C}_d, \delta) \le \frac{e^d}{\sqrt{2 \pi d}} (\delta^{-1} + 1)^d$. -/
theorem setBracketingNumber_anchoredBoxes_toNat_le_exp_stirling {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      (Real.exp d / Real.sqrt (2 * Real.pi * d)) * (δ⁻¹ + 1) ^ d := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact bracketingNumber_toNat_le_exp_stirling hd hδ

/-- Stirling exponential upper bound for unanchored-box bracketing numbers: for every $d \ge 1$
and $\delta > 0$,
$N_{[\,]}(\mathcal{R}_d, \delta) \le
\bigl(\frac{e^d}{\sqrt{2 \pi d}} (2\delta^{-1} + 1)^d\bigr)^2$. -/
theorem setBracketingNumber_unanchoredBoxes_toNat_le_exp_stirling {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ((setBracketingNumber (unanchoredBoxes d) δ).toNat : ℝ) ≤
      ((Real.exp d / Real.sqrt (2 * Real.pi * d)) * (2 * δ⁻¹ + 1) ^ d) ^ 2 := by
  have h1 := setBracketingNumber_unanchoredBoxes_toNat_le_sharp hd hδ
  have hbase : ((d : ℝ) ^ d / (d.factorial : ℝ)) * (2 * δ⁻¹ + 1) ^ d ≤
      (Real.exp d / Real.sqrt (2 * Real.pi * d)) * (2 * δ⁻¹ + 1) ^ d :=
    mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp_div_sqrt_two_pi_mul hd) (by positivity)
  exact h1.trans (pow_le_pow_left₀ (by positivity) hbase 2)

/-- Simplified exponential upper bound for anchored-box bracketing numbers: for every $d \ge 1$
and $\delta > 0$, $N_{[\,]}(\mathcal{C}_d, \delta) \le \bigl(e(\delta^{-1} + 1)\bigr)^d$. -/
theorem setBracketingNumber_anchoredBoxes_toNat_le_exp {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ((setBracketingNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      (Real.exp 1 * (δ⁻¹ + 1)) ^ d := by
  have h1 := (setBracketingNumber_anchoredBoxes_toNat_le_sharp hd hδ).trans
    (mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp hd) (by positivity))
  have hexp : Real.exp d * (δ⁻¹ + 1) ^ d = (Real.exp 1 * (δ⁻¹ + 1)) ^ d := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
  exact h1.trans_eq hexp

/-- Simplified exponential upper bound for unanchored-box bracketing numbers: for every $d \ge 1$
and $\delta > 0$, $N_{[\,]}(\mathcal{R}_d, \delta) \le \bigl(e(2\delta^{-1} + 1)\bigr)^{2d}$. -/
theorem setBracketingNumber_unanchoredBoxes_toNat_le_exp {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ((setBracketingNumber (unanchoredBoxes d) δ).toNat : ℝ) ≤
      (Real.exp 1 * (2 * δ⁻¹ + 1)) ^ (2 * d) := by
  have h1 := setBracketingNumber_unanchoredBoxes_toNat_le_sq (d := d) hδ
  have h2 := setBracketingNumber_anchoredBoxes_toNat_le_exp hd (half_pos hδ)
  have hinv : (δ / 2)⁻¹ = 2 * δ⁻¹ := by rw [inv_div, div_eq_mul_inv]
  rw [hinv] at h2
  have h3 := h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)
  rwa [← pow_mul, mul_comm d 2] at h3

/-- Stirling exponential upper bound for anchored-box $\delta$-covering numbers: for every
$d \ge 1$ and $\delta > 0$,
$N(\mathcal{C}_d, \delta) \le 2 \frac{e^d}{\sqrt{2 \pi d}} (\delta^{-1} + 1)^d$. -/
theorem setCoveringNumber_anchoredBoxes_toNat_le_exp_stirling {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ((setCoveringNumber (anchoredBoxes d) δ).toNat : ℝ) ≤
      2 * (Real.exp d / Real.sqrt (2 * Real.pi * d)) * (δ⁻¹ + 1) ^ d := by
  have h1 := setCoveringNumber_anchoredBoxes_toNat_le_sharp hd hδ
  have hst := pow_div_factorial_le_exp_div_sqrt_two_pi_mul hd
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst zero_le_two)
    (by positivity : 0 ≤ (δ⁻¹ + 1) ^ d)
  exact h1.trans hmul

/-- Stirling exponential upper bound for unanchored-box $\delta$-covering numbers: for every
$d \ge 1$ and $\delta > 0$,
$N(\mathcal{R}_d, \delta) \le
2 \bigl(\frac{e^d}{\sqrt{2 \pi d}} (2\delta^{-1} + 1)^d\bigr)^2$. -/
theorem setCoveringNumber_unanchoredBoxes_toNat_le_exp_stirling {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ((setCoveringNumber (unanchoredBoxes d) δ).toNat : ℝ) ≤
      2 * ((Real.exp d / Real.sqrt (2 * Real.pi * d)) * (2 * δ⁻¹ + 1) ^ d) ^ 2 := by
  have h1 := setCoveringNumber_unanchoredBoxes_toNat_le_sharp hd hδ
  have hbase : ((d : ℝ) ^ d / (d.factorial : ℝ)) * (2 * δ⁻¹ + 1) ^ d ≤
      (Real.exp d / Real.sqrt (2 * Real.pi * d)) * (2 * δ⁻¹ + 1) ^ d :=
    mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp_div_sqrt_two_pi_mul hd) (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 2) zero_le_two)

end StirlingBounds

end NumberTheory.BracketingCover
