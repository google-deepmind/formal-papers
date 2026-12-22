module

public import PaperLib.NumberTheory.ExponentialSum.Monomial.DoubleLargeSieve

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log

/-!
# General Fouvry--Iwaniec Monomial Spacing Bounds

This module proves the general Fouvry--Iwaniec (1989, Lemma 1) two-variable dyadic monomial
spacing bound for arbitrary positive opposite-sign exponents $(\alpha, -\gamma)$ with $\alpha > 0$
and $\gamma > 0$, together with a log-free bound for $\Delta \ge (\max(M, N))^{-1}$ and the
$(M N)^\varepsilon$ corollary, all under standard Lean axioms.

## Main declarations

- `CircleMethod.exists_card_monomialSpacingFinset_neg_large_delta_le`: log-free spacing bound
  $|S(\alpha, -\gamma, M, N, \Delta)| \le C \Delta M^2 N^2$ for $\Delta \ge (\max(M, N))^{-1}$.
- `CircleMethod.exists_card_monomialSpacingFinset_neg_general_le`: general Fouvry--Iwaniec
  logarithmic spacing bound
  $|S(\alpha, -\gamma, M, N, \Delta)| \le C (M N \log(2 e M N) + \Delta M^2 N^2)$.
- `CircleMethod.exists_card_monomialSpacingFinset_neg_general_rpow`: $(M N)^\varepsilon$ spacing
  bound $|S(\alpha, -\gamma, M, N, \Delta)| \le C (M N)^\varepsilon (M N + \Delta M^2 N^2)$.

## References

* Wei Zhang, *On fractional sums of the divisor functions*, arXiv:2207.00923 (2022) (source
  licensed under CC0 1.0).
-/

public section

namespace CircleMethod

/-! ### Dyadic box, mean-value, and counting helpers -/

private lemma card_Ioc_le' {M : ℝ} (hM : 0 ≤ M) :
    ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) ≤ 2 * M :=
  (Nat.card_Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ▸ Nat.cast_le.mpr (Nat.sub_le ⌊2 * M⌋₊ ⌊M⌋₊)).trans
    (Nat.floor_le (by positivity))

private lemma mem_Ioc_bounds' {M : ℝ} (hM : 1 ≤ M) {m : ℕ} (hm : m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊) :
    1 ≤ m ∧ M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := by
  rcases Finset.mem_Ioc.mp hm with ⟨hm_gt, hm_le⟩
  have hM_lt : M < (m : ℝ) :=
    (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast Nat.succ_le_of_lt hm_gt)
  exact ⟨by exact_mod_cast (hM.trans_lt hM_lt).le, hM_lt,
    (Nat.cast_le.mpr hm_le).trans (Nat.floor_le (by positivity))⟩

private lemma rpow_deriv_lb {α a b : ℝ} (hα : 0 < α) (ha : 0 < a)
    {u₁ u₂ : ℝ} (hu₁ : a ≤ u₁ ∧ u₁ ≤ b) (hu₂ : a ≤ u₂ ∧ u₂ ≤ b) :
    α * min (a ^ (α - 1)) (b ^ (α - 1)) * |u₁ - u₂| ≤ |u₁ ^ α - u₂ ^ α| := by
  have step : ∀ {x y : ℝ}, a ≤ x → y ≤ b → x < y →
      α * min (a ^ (α - 1)) (b ^ (α - 1)) * (y - x) ≤ y ^ α - x ^ α := fun {x y} hx hy hxy ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ α)
      (fun t ↦ α * t ^ (α - 1)) hxy
      (fun t ht ↦ (Real.continuousAt_rpow_const t α
        (Or.inl (ha.trans_le (hx.trans ht.1)).ne')).continuousWithinAt)
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans (hx.trans_lt ht.1)).ne'))
    have hmin : min (a ^ (α - 1)) (b ^ (α - 1)) ≤ ξ ^ (α - 1) := by
      rcases le_total 0 (α - 1) with hge | hle
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le (hx.trans hξ.1.le) hge)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (ha.trans (hx.trans_lt hξ.1)) (hξ.2.le.trans hy) hle)
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp (hslope ▸ mul_le_mul_of_nonneg_left hmin hα.le)
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (ha.trans_le hu₁.1).le hlt.le hα.le))]
    exact step hu₁.1 hu₂.2 hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (ha.trans_le hu₂.1).le hgt.le hα.le))]
    exact step hu₂.1 hu₁.2 hgt

private lemma rpow_neg_cancel' {x α : ℝ} (hx : 0 < x) : x ^ α * x ^ (-α) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

private lemma rpow_div_mul_neg' {x y M α : ℝ} (hx : 0 < x) (hy : 0 < y) (hM : 0 < M) :
    (x / M) ^ α * (y / M) ^ (-α) = (x / y) ^ α := by
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1; field_simp [hM.ne', hy.ne']

private lemma abs_sub_le_two_mul {a b c d : ℝ} (h1 : |a - b| ≤ d) (h2 : |a - c| ≤ d) :
    |b - c| ≤ 2 * d := by
  rw [show b - c = (a - c) - (a - b) by ring]; linarith [abs_sub (a - c) (a - b)]

private lemma card_nat_le_of_diam {T : Finset ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hdist : ∀ a ∈ T, ∀ b ∈ T, |(a : ℝ) - (b : ℝ)| ≤ L) : (T.card : ℝ) ≤ L + 1 := by
  by_cases hT : T.Nonempty
  · let a₀ := T.min' hT
    have hsub : T ⊆ Finset.Icc a₀ (a₀ + ⌊L⌋₊) := fun a ha ↦ by
      have hle := Finset.min'_le T a ha
      have hdiff := hdist a ha a₀ (Finset.min'_mem T hT)
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))] at hdiff
      have hnat : a - a₀ ≤ ⌊L⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hle]; exact hdiff)
      exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
    have hcr : (T.card : ℝ) ≤ (⌊L⌋₊ : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    linarith [Nat.floor_le hL]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp; linarith

private lemma card_le_of_separated {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    {θ Δ' δ : ℝ} (hΔ' : 0 ≤ Δ') (hδ : 0 < δ) (hmem : ∀ x ∈ s, |f x - θ| ≤ Δ')
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |f x - f y|) : (s.card : ℝ) ≤ 2 * Δ' / δ + 1 := by
  let bucket : ι → ℕ := fun x ↦ ⌊(f x - (θ - Δ')) / δ⌋₊
  have hinj : Set.InjOn bucket (s : Set ι) := fun x hx y hy hxy ↦ by
    by_contra hne
    have hx_lo : (bucket x : ℝ) ≤ (f x - (θ - Δ')) / δ :=
      Nat.floor_le (div_nonneg (by linarith [(abs_le.mp (hmem x hx)).1]) hδ.le)
    have hx_hi : (f x - (θ - Δ')) / δ < (bucket x : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy_lo : (bucket y : ℝ) ≤ (f y - (θ - Δ')) / δ :=
      Nat.floor_le (div_nonneg (by linarith [(abs_le.mp (hmem y hy)).1]) hδ.le)
    have hy_hi : (f y - (θ - Δ')) / δ < (bucket y : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hxy] at hx_lo hx_hi
    have hsub : (f x - f y) / δ = (f x - (θ - Δ')) / δ - (f y - (θ - Δ')) / δ := by ring
    have hlt : |f x - f y| < δ := abs_lt.mpr
      ⟨by linarith [(div_lt_one hδ).mp (by rw [neg_div, hsub]; linarith : (-(f x - f y)) / δ < 1)],
        (div_lt_one hδ).mp (by rw [hsub]; linarith)⟩
    linarith [hsep x hx y hy hne]
  have hsub : s.image bucket ⊆ Finset.range (⌊2 * Δ' / δ⌋₊ + 1) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(abs_le.mp (hmem x hx)).2]) hδ.le)
  have hcr : (s.card : ℝ) ≤ (⌊2 * Δ' / δ⌋₊ : ℝ) + 1 := by
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm ▸
      (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Δ' / δ)]

private lemma card_biUnion_const {α β : Type*} [DecidableEq α]
    {S : Finset α} {I : Finset β} {fib : β → Finset α} {B : ℝ}
    (hsub : S ⊆ I.biUnion fib) (hfib : ∀ t ∈ I, ((fib t).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ (I.card : ℝ) * B :=
  ((Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans
    (by push_cast; exact Finset.sum_le_sum hfib)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

/-! ### Large-resolution log-free spacing bound -/

private lemma card_spacing_neg_le_of_inv_le {α γ M N Δ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hΔ : 0 < Δ) (hΔM : M⁻¹ ≤ Δ) :
    ((monomialSpacingFinset α (-γ) M N Δ).card : ℝ) ≤
      8 * (2 * (2 : ℝ) ^ γ / (α * min ((1 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1))) + 1) *
        (Δ * M ^ 2 * N ^ 2) := by
  let cα : ℝ := α * min ((1 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1))
  have hcα : 0 < cα := mul_pos hα (lt_min
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
  let C₁ : ℝ := 2 * (2 : ℝ) ^ γ / cα
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  have h1_le : 1 ≤ Δ * M :=
    (inv_mul_cancel₀ hM_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right hΔM hM_pos.le)
  let IM := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊; let IN := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  let idx := IM ×ˢ (IN ×ˢ IN)
  let fib : ℕ × ℕ × ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun t ↦
    (IM.filter fun m₂ ↦ (t.1, m₂, t.2.1, t.2.2) ∈ monomialSpacingFinset α (-γ) M N Δ).image
      fun m₂ ↦ (t.1, m₂, t.2.1, t.2.2)
  have hsub : monomialSpacingFinset α (-γ) M N Δ ⊆ idx.biUnion fib := fun ⟨m₁, m₂, n₁, n₂⟩ hq ↦ by
    have hq' := (mem_monomialSpacingFinset.mp hq).1
    exact Finset.mem_biUnion.mpr ⟨(m₁, n₁, n₂), Finset.mem_product.mpr ⟨hq'.1,
      Finset.mem_product.mpr ⟨hq'.2.2.1, hq'.2.2.2⟩⟩,
      Finset.mem_image.mpr ⟨m₂, Finset.mem_filter.mpr ⟨hq'.2.1, hq⟩, rfl⟩⟩
  have hfib : ∀ t ∈ idx, ((fib t).card : ℝ) ≤ (C₁ + 1) * (Δ * M) := fun ⟨m₁, n₁, n₂⟩ ht ↦ by
    rcases mem_Ioc_bounds' hN (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2 with
      ⟨_, hn₂_gt, hn₂_le⟩
    have hn₂_pos : 0 < (n₂ : ℝ) / N := div_pos (hN_pos.trans hn₂_gt) hN_pos
    have hn₂_le2 : ((n₂ : ℝ) / N) ^ γ ≤ (2 : ℝ) ^ γ :=
      Real.rpow_le_rpow hn₂_pos.le ((div_le_iff₀ hN_pos).mpr hn₂_le) hγ.le
    refine (Nat.cast_le.mpr Finset.card_image_le).trans <|
      (card_nat_le_of_diam (L := C₁ * (Δ * M)) (by positivity) fun m₂ hm₂ m₂' hm₂' ↦ ?_).trans
        (by nlinarith)
    rcases Finset.mem_filter.mp hm₂ with ⟨hm₂_I, hm₂_S⟩
    rcases Finset.mem_filter.mp hm₂' with ⟨hm₂'_I, hm₂'_S⟩
    have htri := abs_sub_le_two_mul (mem_monomialSpacingFinset.mp hm₂_S).2
      (mem_monomialSpacingFinset.mp hm₂'_S).2
    have hpow : |((m₂ : ℝ) / M) ^ α - ((m₂' : ℝ) / M) ^ α| ≤ 2 * (2 : ℝ) ^ γ * Δ := by
      have hmul : ((m₂ : ℝ) / M) ^ α - ((m₂' : ℝ) / M) ^ α =
          (((m₂ : ℝ) / M) ^ α * ((n₂ : ℝ) / N) ^ (-γ) -
            ((m₂' : ℝ) / M) ^ α * ((n₂ : ℝ) / N) ^ (-γ)) * ((n₂ : ℝ) / N) ^ γ := by
        rw [sub_mul, mul_assoc, mul_assoc, ← Real.rpow_add hn₂_pos, neg_add_cancel,
          Real.rpow_zero, mul_one, mul_one]
      rw [hmul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn₂_pos γ)]
      exact (mul_le_mul htri hn₂_le2 (Real.rpow_pos_of_pos hn₂_pos γ).le
        (by positivity)).trans_eq (by ring)
    rcases mem_Ioc_bounds' hM hm₂_I with ⟨_, hm₂_gt, hm₂_le⟩
    rcases mem_Ioc_bounds' hM hm₂'_I with ⟨_, hm₂'_gt, hm₂'_le⟩
    have hmvt := (rpow_deriv_lb hα zero_lt_one
      ⟨(one_le_div hM_pos).mpr hm₂_gt.le, (div_le_iff₀ hM_pos).mpr hm₂_le⟩
      ⟨(one_le_div hM_pos).mpr hm₂'_gt.le, (div_le_iff₀ hM_pos).mpr hm₂'_le⟩).trans hpow
    rw [← sub_div, abs_div, abs_of_pos hM_pos] at hmvt
    have hmul_M : cα * |(m₂ : ℝ) - (m₂' : ℝ)| ≤ 2 * (2 : ℝ) ^ γ * Δ * M := by
      have h1 := mul_le_mul_of_nonneg_right hmvt hM_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hM_pos.ne'] at h1
    exact ((le_div_iff₀' hcα).mpr hmul_M).trans_eq (by dsimp [C₁]; ring)
  have hidx : (idx.card : ℝ) ≤ 8 * M * N ^ 2 := by
    simp only [idx, Finset.card_product, Nat.cast_mul]
    exact (mul_le_mul (card_Ioc_le' hM_pos.le) (mul_le_mul (card_Ioc_le' hN_pos.le)
      (card_Ioc_le' hN_pos.le) (Nat.cast_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  exact ((card_biUnion_const hsub hfib).trans
    (mul_le_mul_of_nonneg_right hidx (by positivity))).trans_eq (by ring)

private lemma card_spacing_neg_swap_le {α γ M N Δ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hΔ : 0 ≤ Δ) :
    ((monomialSpacingFinset α (-γ) M N Δ).card : ℝ) ≤
      ((monomialSpacingFinset γ (-α) N M ((4 : ℝ) ^ γ * Δ)).card : ℝ) := by
  let swap : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)
  have hswap_inj : Function.Injective swap := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by
    simp only [swap, Prod.mk.injEq] at h ⊢; tauto
  have hsub : (monomialSpacingFinset α (-γ) M N Δ).image swap ⊆
      monomialSpacingFinset γ (-α) N M ((4 : ℝ) ^ γ * Δ) := by
    rintro _ hp
    rcases Finset.mem_image.mp hp with ⟨⟨m₁, m₂, n₁, n₂⟩, hq, rfl⟩
    rcases mem_monomialSpacingFinset.mp hq with ⟨⟨hm₁, hm₂, hn₁, hn₂⟩, hsp⟩
    dsimp only at hm₁ hm₂ hn₁ hn₂ hsp
    have hM_pos : 0 < M := by positivity
    have hN_pos : 0 < N := by positivity
    rcases mem_Ioc_bounds' hM hm₁ with ⟨_, hm₁_gt, _⟩
    rcases mem_Ioc_bounds' hM hm₂ with ⟨_, hm₂_gt, _⟩
    rcases mem_Ioc_bounds' hN hn₁ with ⟨_, hn₁_gt, hn₁_le⟩
    rcases mem_Ioc_bounds' hN hn₂ with ⟨_, hn₂_gt, hn₂_le⟩
    have hx1 : 0 < (m₁ : ℝ) / M := div_pos (hM_pos.trans hm₁_gt) hM_pos
    have hx2 : 0 < (m₂ : ℝ) / M := div_pos (hM_pos.trans hm₂_gt) hM_pos
    have hy1 : 0 < (n₁ : ℝ) / N := div_pos (hN_pos.trans hn₁_gt) hN_pos
    have hy2 : 0 < (n₂ : ℝ) / N := div_pos (hN_pos.trans hn₂_gt) hN_pos
    refine mem_monomialSpacingFinset.mpr ⟨⟨hn₁, hn₂, hm₁, hm₂⟩, ?_⟩
    dsimp only [swap]
    have hfac : ((n₁ : ℝ) / N) ^ γ * ((m₁ : ℝ) / M) ^ (-α) -
        ((n₂ : ℝ) / N) ^ γ * ((m₂ : ℝ) / M) ^ (-α) =
        -((((m₁ : ℝ) / M) ^ α * ((n₁ : ℝ) / N) ^ (-γ) -
            ((m₂ : ℝ) / M) ^ α * ((n₂ : ℝ) / N) ^ (-γ)) *
          (((m₁ : ℝ) / M) ^ (-α) * ((m₂ : ℝ) / M) ^ (-α) *
            ((n₁ : ℝ) / N) ^ γ * ((n₂ : ℝ) / N) ^ γ)) := by
      have ha1 := rpow_neg_cancel' (α := α) hx1; have ha2 := rpow_neg_cancel' (α := α) hx2
      have hb1 := rpow_neg_cancel' (α := γ) hy1; have hb2 := rpow_neg_cancel' (α := γ) hy2
      calc _ = ((n₁ : ℝ) / N) ^ γ * ((m₁ : ℝ) / M) ^ (-α) * (1 * 1) -
              ((n₂ : ℝ) / N) ^ γ * ((m₂ : ℝ) / M) ^ (-α) * (1 * 1) := by ring
        _ = ((n₁ : ℝ) / N) ^ γ * ((m₁ : ℝ) / M) ^ (-α) *
              ((((m₂ : ℝ) / M) ^ α * ((m₂ : ℝ) / M) ^ (-α)) *
                (((n₂ : ℝ) / N) ^ γ * ((n₂ : ℝ) / N) ^ (-γ))) -
            ((n₂ : ℝ) / N) ^ γ * ((m₂ : ℝ) / M) ^ (-α) *
              ((((m₁ : ℝ) / M) ^ α * ((m₁ : ℝ) / M) ^ (-α)) *
                (((n₁ : ℝ) / N) ^ γ * ((n₁ : ℝ) / N) ^ (-γ))) := by rw [ha1, ha2, hb1, hb2]
        _ = _ := by ring
    have hpos_fac : 0 < ((m₁ : ℝ) / M) ^ (-α) * ((m₂ : ℝ) / M) ^ (-α) *
        ((n₁ : ℝ) / N) ^ γ * ((n₂ : ℝ) / N) ^ γ :=
      mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hx1 _) (Real.rpow_pos_of_pos hx2 _))
        (Real.rpow_pos_of_pos hy1 _)) (Real.rpow_pos_of_pos hy2 _)
    rw [hfac, abs_neg, abs_mul, abs_of_pos hpos_fac]
    have hm1_le : ((m₁ : ℝ) / M) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg hx1.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow ((one_le_div hM_pos).mpr hm₁_gt.le) hα.le)
    have hm2_le : ((m₂ : ℝ) / M) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg hx2.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow ((one_le_div hM_pos).mpr hm₂_gt.le) hα.le)
    have hn1_le' : ((n₁ : ℝ) / N) ^ γ ≤ (2 : ℝ) ^ γ :=
      Real.rpow_le_rpow hy1.le ((div_le_iff₀ hN_pos).mpr hn₁_le) hγ.le
    have hn2_le' : ((n₂ : ℝ) / N) ^ γ ≤ (2 : ℝ) ^ γ :=
      Real.rpow_le_rpow hy2.le ((div_le_iff₀ hN_pos).mpr hn₂_le) hγ.le
    have hprod_le : ((m₁ : ℝ) / M) ^ (-α) * ((m₂ : ℝ) / M) ^ (-α) *
        ((n₁ : ℝ) / N) ^ γ * ((n₂ : ℝ) / N) ^ γ ≤ (4 : ℝ) ^ γ :=
      calc _ ≤ 1 * 1 * (2 : ℝ) ^ γ * (2 : ℝ) ^ γ := by gcongr
        _ = (4 : ℝ) ^ γ := by
            rw [one_mul, one_mul, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    exact (mul_le_mul hsp hprod_le hpos_fac.le hΔ).trans_eq (by ring)
  rw [← Finset.card_image_of_injective _ hswap_inj]
  exact_mod_cast Finset.card_le_card hsub

/-- Log-free two-variable monomial spacing bound in the large-resolution regime
$\Delta \ge (\max(M, N))^{-1}$: for any $\alpha > 0$ and $\gamma > 0$, there exists $C > 0$ such
that for all $M, N \ge 1$ and $\Delta \ge (\max(M, N))^{-1}$,
$|S(\alpha, -\gamma, M, N, \Delta)| \le C \Delta M^2 N^2$. -/
theorem exists_card_monomialSpacingFinset_neg_large_delta_le {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N Δ : ℝ}, 1 ≤ M → 1 ≤ N → 0 < Δ →
      (max M N)⁻¹ ≤ Δ →
      ((monomialSpacingFinset α (-γ) M N Δ).card : ℝ) ≤ C * (Δ * M ^ 2 * N ^ 2) := by
  let K₁ : ℝ := 8 * (2 * (2 : ℝ) ^ γ / (α * min ((1 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1))) + 1)
  let K₂ : ℝ := 8 * (2 * (2 : ℝ) ^ α / (γ * min ((1 : ℝ) ^ (γ - 1)) ((2 : ℝ) ^ (γ - 1))) + 1) *
    (4 : ℝ) ^ γ
  have hK₁ : 0 < K₁ := by
    have : 0 < α * min ((1 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1)) := mul_pos hα
      (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
    positivity
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁ (le_max_left _ _), fun {M N Δ} hM hN hΔ hΔ_ge ↦ ?_⟩
  rcases le_total N M with hNM | hMN
  · rw [max_eq_left hNM] at hΔ_ge
    exact (card_spacing_neg_le_of_inv_le hα hγ hM hN hΔ hΔ_ge).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [max_eq_right hMN] at hΔ_ge
    have hΔ' : N⁻¹ ≤ (4 : ℝ) ^ γ * Δ :=
      hΔ_ge.trans (le_mul_of_one_le_left hΔ.le (Real.one_le_rpow (by norm_num) hγ.le))
    have hsw := (card_spacing_neg_swap_le hα hγ hM hN hΔ.le).trans
      (card_spacing_neg_le_of_inv_le hγ hα hN hM (by positivity) hΔ')
    exact (hsw.trans_eq (by dsimp [K₂]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### Reduced-fraction Farey separation and dyadic shell infrastructure -/

private def redPair (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)

private lemma redPair_props {M : ℝ} (hM : 1 ≤ M) {m₁ m₂ : ℕ}
    (hp₁ : m₁ ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊) (hp₂ : m₂ ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊) :
    Nat.Coprime (redPair (m₁, m₂)).1 (redPair (m₁, m₂)).2 ∧
    1 ≤ (redPair (m₁, m₂)).1 ∧ 1 ≤ (redPair (m₁, m₂)).2 ∧
    (redPair (m₁, m₂)).1 ≤ 2 * (redPair (m₁, m₂)).2 ∧ (redPair (m₁, m₂)).2 ≤ ⌊2 * M⌋₊ ∧
    ((redPair (m₁, m₂)).1 : ℝ) / ((redPair (m₁, m₂)).2 : ℝ) = (m₁ : ℝ) / (m₂ : ℝ) := by
  rcases mem_Ioc_bounds' hM hp₁ with ⟨h1_pos, _, h1_le⟩
  rcases mem_Ioc_bounds' hM hp₂ with ⟨_, h2_gt, _⟩
  set g := Nat.gcd m₁ m₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m₂ h1_pos
  have hp1_eq : g * (redPair (m₁, m₂)).1 = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)
  have hp2_eq : g * (redPair (m₁, m₂)).2 = m₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)
  have h1r : (g : ℝ) * ((redPair (m₁, m₂)).1 : ℝ) = (m₁ : ℝ) := by exact_mod_cast hp1_eq
  have h2r : (g : ℝ) * ((redPair (m₁, m₂)).2 : ℝ) = (m₂ : ℝ) := by exact_mod_cast hp2_eq
  have hm12 : m₁ ≤ 2 * m₂ := by exact_mod_cast (by linarith : (m₁ : ℝ) ≤ 2 * (m₂ : ℝ))
  exact ⟨Nat.coprime_div_gcd_div_gcd hg_pos,
    Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hp1_eq; omega,
    Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hp2_eq; omega,
    Nat.le_of_mul_le_mul_left (by nlinarith) hg_pos,
    (Nat.div_le_self m₂ g).trans (Finset.mem_Ioc.mp hp₂).2,
    by rw [← h1r, ← h2r, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]⟩

private lemma farey_sep {a₁ b₁ a₂ b₂ : ℕ}
    (hcop₁ : Nat.Coprime a₁ b₁) (hcop₂ : Nat.Coprime a₂ b₂)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    1 / ((b₁ : ℝ) * (b₂ : ℝ)) ≤ |(a₁ : ℝ) / (b₁ : ℝ) - (a₂ : ℝ) / (b₂ : ℝ)| := by
  have hcross_ne : (a₁ : ℤ) * (b₂ : ℤ) - (a₂ : ℤ) * (b₁ : ℤ) ≠ 0 := fun hzero ↦ by
    have heq : a₁ * b₂ = a₂ * b₁ := by exact_mod_cast sub_eq_zero.mp hzero
    have hbeq : b₁ = b₂ := Nat.dvd_antisymm
      (hcop₁.symm.dvd_of_dvd_mul_left ⟨a₂, heq.trans (mul_comm a₂ b₁)⟩)
      (hcop₂.symm.dvd_of_dvd_mul_left ⟨a₁, heq.symm.trans (mul_comm a₁ b₂)⟩)
    subst hbeq
    exact hne (Prod.ext (Nat.eq_of_mul_eq_mul_right hb₁ heq) rfl)
  have habs : (1 : ℝ) ≤ |(a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ)| := by
    exact_mod_cast Int.one_le_abs hcross_ne
  have hb₁_pos : 0 < (b₁ : ℝ) := Nat.cast_pos.mpr hb₁
  have hb₂_pos : 0 < (b₂ : ℝ) := Nat.cast_pos.mpr hb₂
  rw [show (a₁ : ℝ) / (b₁ : ℝ) - (a₂ : ℝ) / (b₂ : ℝ) =
      ((a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ)) / ((b₁ : ℝ) * (b₂ : ℝ)) by
    field_simp [hb₁_pos.ne', hb₂_pos.ne'], abs_div, abs_of_pos (mul_pos hb₁_pos hb₂_pos)]
  exact div_le_div_of_nonneg_right habs (mul_pos hb₁_pos hb₂_pos).le

private lemma eq_of_farey_close {a₁ b₁ a₂ b₂ : ℕ} {θ Δ' B : ℝ}
    (hΔ' : 0 < Δ') (hB : 0 < B) (hB_eq : 8 * Δ' * B ^ 2 = 1)
    (hcop₁ : Nat.Coprime a₁ b₁) (hcop₂ : Nat.Coprime a₂ b₂)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hb₁_le : (b₁ : ℝ) ≤ B) (hb₂_le : (b₂ : ℝ) ≤ B)
    (hc₁ : |(a₁ : ℝ) / (b₁ : ℝ) - θ| ≤ Δ') (hc₂ : |(a₂ : ℝ) / (b₂ : ℝ) - θ| ≤ Δ') :
    (a₁, b₁) = (a₂, b₂) := by
  by_contra hne
  have hfar := farey_sep hcop₁ hcop₂ hb₁ hb₂ hne
  have hclose : |(a₁ : ℝ) / (b₁ : ℝ) - (a₂ : ℝ) / (b₂ : ℝ)| ≤ 2 * Δ' :=
    abs_sub_le_two_mul (abs_sub_comm ((a₁ : ℝ) / (b₁ : ℝ)) θ ▸ hc₁)
      (abs_sub_comm ((a₂ : ℝ) / (b₂ : ℝ)) θ ▸ hc₂)
  have hB2 : 8 * Δ' ≤ 1 / ((b₁ : ℝ) * (b₂ : ℝ)) := by
    rw [show 8 * Δ' = 1 / B ^ 2 by field_simp [hB.ne']; linarith]
    exact one_div_le_one_div_of_le
      (mul_pos (Nat.cast_pos.mpr hb₁) (Nat.cast_pos.mpr hb₂)) (by nlinarith)
  linarith

private lemma card_redPair_fiber_le {M : ℝ} (hM : 1 ≤ M) {u v : ℕ} (hv : 1 ≤ v) :
    (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter
      fun p ↦ redPair p = (u, v)).card : ℝ) ≤ 2 * M / (v : ℝ) := by
  have hsub : ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter
      fun p ↦ redPair p = (u, v)) ⊆
      (Finset.Icc 1 (⌊2 * M⌋₊ / v)).image (fun g ↦ (g * u, g * v)) := fun ⟨m₁, m₂⟩ hm ↦ by
    rcases Finset.mem_filter.mp hm with ⟨hm_box, hred⟩
    rcases Finset.mem_product.mp hm_box with ⟨hm₁, hm₂⟩
    set g := Nat.gcd m₁ m₂
    have hu_eq : m₁ / g = u := congrArg Prod.fst hred
    have hv_eq : m₂ / g = v := congrArg Prod.snd hred
    have hm1 : g * u = m₁ := by rw [← hu_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)
    have hm2 : g * v = m₂ := by rw [← hv_eq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)
    exact Finset.mem_image.mpr ⟨g, Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left m₂
      (mem_Ioc_bounds' hM hm₁).1, (Nat.le_div_iff_mul_le hv).mpr
      (hm2.le.trans (Finset.mem_Ioc.mp hm₂).2)⟩, Prod.ext hm1 hm2⟩
  have hcard : (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter
      fun p ↦ redPair p = (u, v)).card : ℝ) ≤ ((⌊2 * M⌋₊ / v : ℕ) : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1; exact_mod_cast h1
  refine hcard.trans ((le_div_iff₀ (Nat.cast_pos.mpr hv)).mpr ?_)
  calc ((⌊2 * M⌋₊ / v : ℕ) : ℝ) * (v : ℝ) = ((⌊2 * M⌋₊ / v * v : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
    _ ≤ (⌊2 * M⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊2 * M⌋₊ v
    _ ≤ 2 * M := Nat.floor_le (by positivity)

private lemma sum_sq_inv_redPair_le {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {R : Finset (ℕ × ℕ)}
    (hR : ∀ r ∈ R, 1 ≤ r.1 ∧ 1 ≤ r.2 ∧ r.1 ≤ 2 * r.2 ∧ r.2 ≤ ⌊2 * M⌋₊) :
    ∑ r ∈ R, (2 * M / (r.2 : ℝ)) ^ 2 ≤ 8 * M ^ 2 * Real.log (2 * Real.exp 1 * M * N) := by
  let box := (Finset.Icc 1 ⌊2 * M⌋₊).biUnion fun v ↦ Finset.Icc 1 (2 * v) ×ˢ {v}
  have hsub : R ⊆ box := fun ⟨u, v⟩ hr ↦ by
    rcases hR (u, v) hr with ⟨hu1, hv1, hu_le, hv_le⟩
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_Icc.mpr ⟨hv1, hv_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu_le⟩, Finset.mem_singleton_self v⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 ⌊2 * M⌋₊ : Set ℕ)
      (fun v ↦ Finset.Icc 1 (2 * v) ×ˢ ({v} : Finset ℕ)) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
      hne ((Finset.mem_singleton.mp (Finset.mem_product.mp h1).2).symm.trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp h2).2))
  have hbox_eq : ∑ r ∈ box, (2 * M / (r.2 : ℝ)) ^ 2 =
      8 * M ^ 2 * ∑ v ∈ Finset.Icc 1 ⌊2 * M⌋₊, (v : ℝ)⁻¹ := by
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_pos : 0 < (v : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hv).1
    rw [Finset.sum_congr rfl fun r hr ↦ by
          rw [Finset.mem_singleton.mp (Finset.mem_product.mp hr).2],
      Finset.sum_const, Finset.card_product, Finset.card_singleton, mul_one, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast; field_simp [hv_pos.ne']; ring
  have hM2_pos : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlog_le : Real.log (⌊2 * M⌋₊ : ℝ) + 1 ≤ Real.log (2 * Real.exp 1 * M * N) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hM2_pos) (Nat.floor_le (by positivity) : _ ≤ 2 * M)
    have h2 : Real.log (2 * M) + 1 = Real.log (2 * Real.exp 1 * M) := by
      rw [show (2 * Real.exp 1 * M : ℝ) = (2 * M) * Real.exp 1 by ring,
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    have h3 := Real.log_le_log (by positivity : 0 < 2 * Real.exp 1 * M)
      (le_mul_of_one_le_right (by positivity) hN)
    linarith
  calc ∑ r ∈ R, (2 * M / (r.2 : ℝ)) ^ 2
      ≤ 8 * M ^ 2 * ∑ v ∈ Finset.Icc 1 ⌊2 * M⌋₊, (v : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans_eq hbox_eq
    _ ≤ 8 * M ^ 2 * (Real.log (⌊2 * M⌋₊ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one hM2_pos) (by positivity)
    _ ≤ 8 * M ^ 2 * Real.log (2 * Real.exp 1 * M * N) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)

private lemma card_dyadic_pair_large_denom
    {N Δ' B θ : ℝ} (hN : 1 ≤ N) (hΔ' : 0 < Δ') (hB : 0 < B) (hB_eq : 8 * Δ' * B ^ 2 = 1) :
    (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter fun p ↦
      B < ((redPair p).2 : ℝ) ∧ |((p.1 : ℝ) / (p.2 : ℝ)) - θ| ≤ Δ').card : ℝ) ≤
      128 * Δ' * N ^ 2 := by
  let IN := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  let T := (IN ×ˢ IN).filter fun p ↦ B < ((redPair p).2 : ℝ) ∧ |((p.1 : ℝ) / (p.2 : ℝ)) - θ| ≤ Δ'
  change (T.card : ℝ) ≤ 128 * Δ' * N ^ 2
  by_cases hBN : 2 * N ≤ B
  · have hT_empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨n₁, n₂⟩ hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_box, hgt, _⟩
      rcases Finset.mem_product.mp hp_box with ⟨hn₁, hn₂⟩
      have hv_le : ((redPair (n₁, n₂)).2 : ℝ) ≤ 2 * N :=
        (Nat.cast_le.mpr (redPair_props hN hn₁ hn₂).2.2.2.2.1).trans (Nat.floor_le (by positivity))
      linarith
    rw [hT_empty, Finset.card_empty, Nat.cast_zero]; positivity
  · push Not at hBN
    have hq_ge : 1 ≤ ⌊2 * N / B⌋₊ := Nat.le_floor (by norm_num; exact (one_le_div hB).mpr hBN.le)
    let K : ℕ := Nat.log 2 ⌊2 * N / B⌋₊
    have hpow_le : (2 : ℝ) ^ K * B ≤ 2 * N := (le_div_iff₀ hB).mp
      ((by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊2 * N / B⌋₊ ≠ 0) :
        (2 : ℝ) ^ K ≤ (⌊2 * N / B⌋₊ : ℝ)).trans (Nat.floor_le (by positivity)))
    have hlt_pow : 2 * N < (2 : ℝ) ^ (K + 1) * B := (div_lt_iff₀ hB).mp
      ((Nat.lt_floor_add_one (2 * N / B)).trans_le (by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)))
    let shell : ℕ → Finset (ℕ × ℕ) := fun j ↦ T.filter fun p ↦
      (2 : ℝ) ^ j * B < ((redPair p).2 : ℝ) ∧ ((redPair p).2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) * B
    have hcover : T ⊆ (Finset.range (K + 1)).biUnion shell := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_box, hgt, _⟩
      rcases Finset.mem_product.mp hp_box with ⟨hn₁, hn₂⟩
      have hb_le : ((redPair p).2 : ℝ) ≤ 2 * N :=
        (Nat.cast_le.mpr (redPair_props hN hn₁ hn₂).2.2.2.2.1).trans (Nat.floor_le (by positivity))
      let Sb := (Finset.range (K + 1)).filter fun j ↦ ((redPair p).2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) * B
      have hSb : Sb.Nonempty := ⟨K, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), hb_le.trans hlt_pow.le⟩⟩
      let j := Sb.min' hSb; have hj_mem := Finset.mem_filter.mp (Finset.min'_mem Sb hSb)
      have hj_gt : (2 : ℝ) ^ j * B < ((redPair p).2 : ℝ) := by
        cases hj : j with
        | zero => simpa using hgt
        | succ j' =>
          have hj'_lt : j' < j := by omega
          exact not_le.mp fun h ↦ absurd (Finset.min'_le Sb j' (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (hj'_lt.trans (Finset.mem_range.mp hj_mem.1)), h⟩))
            (not_le.mpr hj'_lt)
      exact Finset.mem_biUnion.mpr ⟨j, hj_mem.1, Finset.mem_filter.mpr ⟨hp, hj_gt, hj_mem.2⟩⟩
    have hshell_le : ∀ j ∈ Finset.range (K + 1),
        ((shell j).card : ℝ) ≤ 32 * Δ' * N * B * (2 : ℝ) ^ j := fun j _ ↦ by
      let Bj : ℝ := (2 : ℝ) ^ j * B; have hBj_pos : 0 < Bj := by positivity
      have hBj_ge : B ≤ Bj := le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      let Rj := (shell j).image redPair
      have hRj_card : (Rj.card : ℝ) ≤ 16 * Δ' * Bj ^ 2 := by
        have hsep : ∀ r₁ ∈ Rj, ∀ r₂ ∈ Rj, r₁ ≠ r₂ →
            1 / (4 * Bj ^ 2) ≤ |(r₁.1 : ℝ) / (r₁.2 : ℝ) - (r₂.1 : ℝ) / (r₂.2 : ℝ)| := by
          intro r₁ hr₁ r₂ hr₂ hne
          rcases Finset.mem_image.mp hr₁ with ⟨p₁, hp₁, rfl⟩
          rcases Finset.mem_image.mp hr₂ with ⟨p₂, hp₂, rfl⟩
          rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_T, _, hb₁_hi⟩
          rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_T, _, hb₂_hi⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁_T).1 with ⟨h1a, h1b⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂_T).1 with ⟨h2a, h2b⟩
          have hpr₁ := redPair_props hN h1a h1b; have hpr₂ := redPair_props hN h2a h2b
          have h1 : ((redPair p₁).2 : ℝ) ≤ 2 * Bj := by
            simpa [Bj, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hb₁_hi
          have h2 : ((redPair p₂).2 : ℝ) ≤ 2 * Bj := by
            simpa [Bj, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hb₂_hi
          exact (one_div_le_one_div_of_le
            (mul_pos (Nat.cast_pos.mpr hpr₁.2.2.1) (Nat.cast_pos.mpr hpr₂.2.2.1))
            (by nlinarith)).trans (farey_sep hpr₁.1 hpr₂.1 hpr₁.2.2.1 hpr₂.2.2.1 hne)
        have hmem : ∀ r ∈ Rj, |(r.1 : ℝ) / (r.2 : ℝ) - θ| ≤ Δ' := fun r hr ↦ by
          rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨hp_box, _, hclose⟩
          rcases Finset.mem_product.mp hp_box with ⟨h1, h2⟩
          rwa [(redPair_props hN h1 h2).2.2.2.2.2]
        have hpack := card_le_of_separated (f := fun r : ℕ × ℕ ↦ (r.1 : ℝ) / (r.2 : ℝ))
          hΔ'.le (by positivity : 0 < 1 / (4 * Bj ^ 2)) hmem hsep
        have h1_le : 1 ≤ 8 * Δ' * Bj ^ 2 := hB_eq.symm.trans_le (by gcongr)
        have hdiv : 2 * Δ' / (1 / (4 * Bj ^ 2)) = 8 * Δ' * Bj ^ 2 := by
          field_simp [hBj_pos.ne']; ring
        linarith
      have hsub_fib : shell j ⊆ Rj.biUnion (fun r ↦ (IN ×ˢ IN).filter fun p ↦ redPair p = r) :=
        fun p hp ↦ Finset.mem_biUnion.mpr ⟨redPair p, Finset.mem_image_of_mem redPair hp,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, rfl⟩⟩
      have hfib_le : ∀ r ∈ Rj,
          (((IN ×ˢ IN).filter fun p ↦ redPair p = r).card : ℝ) ≤ 2 * N / Bj := fun r hr ↦ by
        rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hp_T, hgt_Bj, _⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp_T).1 with ⟨h1, h2⟩
        exact (card_redPair_fiber_le hN (redPair_props hN h1 h2).2.2.1).trans
          (div_le_div_of_nonneg_left (by positivity) hBj_pos hgt_Bj.le)
      calc ((shell j).card : ℝ)
          ≤ (Rj.card : ℝ) * (2 * N / Bj) := card_biUnion_const hsub_fib hfib_le
        _ ≤ (16 * Δ' * Bj ^ 2) * (2 * N / Bj) := mul_le_mul_of_nonneg_right hRj_card (by positivity)
        _ = 32 * Δ' * N * B * (2 : ℝ) ^ j := by dsimp [Bj]; field_simp [hBj_pos.ne']; ring
    have hgeom : ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ K := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      linarith [show (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K by rw [pow_succ]; ring]
    have hT_le : (T.card : ℝ) ≤ ∑ j ∈ Finset.range (K + 1), ((shell j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc (T.card : ℝ)
        ≤ 32 * Δ' * N * B * ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j :=
          (hT_le.trans (Finset.sum_le_sum hshell_le)).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ 32 * Δ' * N * B * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 64 * Δ' * N * ((2 : ℝ) ^ K * B) := by ring
      _ ≤ 64 * Δ' * N * (2 * N) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 128 * Δ' * N ^ 2 := by ring

private lemma card_quad_large_denom_le {M N Δ' B : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hΔ' : 0 < Δ') (hB : 0 < B) (hB_eq : 8 * Δ' * B ^ 2 = 1)
    {A : Finset (ℕ × ℕ × ℕ × ℕ)} (f : ℕ × ℕ → ℝ)
    (hA : ∀ q ∈ A, q.1 ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ∧ q.2.1 ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ∧
      q.2.2.1 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧ q.2.2.2 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
      B < ((redPair (q.2.2.1, q.2.2.2)).2 : ℝ) ∧
      |(q.2.2.1 : ℝ) / (q.2.2.2 : ℝ) - f (q.1, q.2.1)| ≤ Δ') :
    (A.card : ℝ) ≤ 512 * Δ' * M ^ 2 * N ^ 2 := by
  let IM := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊; let IN := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  let fib : ℕ × ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun x ↦
    ((IN ×ˢ IN).filter fun y ↦ B < ((redPair y).2 : ℝ) ∧
      |(y.1 : ℝ) / (y.2 : ℝ) - f x| ≤ Δ').image fun y ↦ (x.1, x.2, y.1, y.2)
  have hsub : A ⊆ (IM ×ˢ IM).biUnion fib := fun ⟨m₁, m₂, n₁, n₂⟩ hq ↦ by
    rcases hA _ hq with ⟨h1, h2, h3, h4, hgt, hcl⟩
    exact Finset.mem_biUnion.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨h1, h2⟩,
      Finset.mem_image.mpr ⟨(n₁, n₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h3, h4⟩, hgt, hcl⟩, rfl⟩⟩
  have hIM2 : ((IM ×ˢ IM).card : ℝ) ≤ 4 * M ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul]
    exact (mul_le_mul (card_Ioc_le' (by positivity)) (card_Ioc_le' (by positivity))
      (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  exact ((card_biUnion_const hsub fun _ _ ↦ (Nat.cast_le.mpr Finset.card_image_le).trans
    (card_dyadic_pair_large_denom hN hΔ' hB hB_eq)).trans
    (mul_le_mul_of_nonneg_right hIM2 (by positivity))).trans_eq (by ring)

private lemma ratio_diff_of_rpow_diff {α γ u v η : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hu : 1 / 2 ≤ u ∧ u ≤ 2) (hv : 1 / 2 ≤ v ∧ v ≤ 2) (huv : |u ^ α - v ^ γ| ≤ η) :
    |v - u ^ (α / γ)| ≤
      η / (γ * min ((min (1 / 2) ((1 / 2 : ℝ) ^ (α / γ))) ^ (γ - 1))
        ((max 2 ((2 : ℝ) ^ (α / γ))) ^ (γ - 1))) := by
  let a := min (1 / 2) ((1 / 2 : ℝ) ^ (α / γ)); let b := max 2 ((2 : ℝ) ^ (α / γ))
  have ha : 0 < a := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hb : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  have hc : 0 < γ * min (a ^ (γ - 1)) (b ^ (γ - 1)) :=
    mul_pos hγ (lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _))
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have hmvt := rpow_deriv_lb hγ ha
    ⟨(min_le_left _ _).trans hv.1, hv.2.trans (le_max_left _ _)⟩
    ⟨(min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) hu.1 (by positivity)),
      (Real.rpow_le_rpow hu0.le hu.2 (by positivity)).trans (le_max_right _ _)⟩
  rw [← Real.rpow_mul hu0.le, div_mul_cancel₀ α hγ.ne'] at hmvt
  exact (le_div_iff₀' hc).mpr (hmvt.trans (abs_sub_comm (u ^ α) (v ^ γ) ▸ huv))

/-! ### General Fouvry--Iwaniec monomial spacing bound -/

/-- General Fouvry--Iwaniec (1989, Lemma 1) two-variable dyadic monomial spacing bound: for any
$\alpha > 0$ and $\gamma > 0$, there exists $C > 0$ such that for all $M, N \ge 1$ and $\Delta > 0$,
$|S(\alpha, -\gamma, M, N, \Delta)| \le C (M N \log(2 e M N) + \Delta M^2 N^2)$. -/
theorem exists_card_monomialSpacingFinset_neg_general_le {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N Δ : ℝ}, 1 ≤ M → 1 ≤ N → 0 < Δ →
      ((monomialSpacingFinset α (-γ) M N Δ).card : ℝ) ≤
        C * (M * N * Real.log (2 * Real.exp 1 * M * N) + Δ * M ^ 2 * N ^ 2) := by
  let c₁ : ℝ := γ * min ((min (1 / 2) ((1 / 2 : ℝ) ^ (α / γ))) ^ (γ - 1))
    ((max 2 ((2 : ℝ) ^ (α / γ))) ^ (γ - 1))
  let c₂ : ℝ := α * min ((min (1 / 2) ((1 / 2 : ℝ) ^ (γ / α))) ^ (α - 1))
    ((max 2 ((2 : ℝ) ^ (γ / α))) ^ (α - 1))
  have hc₁ : 0 < c₁ := mul_pos hγ (lt_min
    (Real.rpow_pos_of_pos (lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) _)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)) _))
  let K₀ : ℝ := max ((2 : ℝ) ^ γ / c₁) ((2 : ℝ) ^ γ / c₂)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨max 8 (1024 * K₀), by positivity, fun {M N Δ} hM hN hΔ ↦ ?_⟩
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  let Δ' : ℝ := K₀ * Δ; have hΔ' : 0 < Δ' := mul_pos hK₀ hΔ
  have hlog_nn : 0 ≤ Real.log (2 * Real.exp 1 * M * N) := Real.log_nonneg <| by
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    have := one_le_mul_of_one_le_of_one_le hM hN; nlinarith
  by_cases hΔ'_big : 1 / 16 ≤ Δ'
  · have htriv := card_monomialSpacingFinset_le α (-γ) M N Δ hM hN
    have h1 : 16 * M ^ 2 * N ^ 2 ≤ 256 * K₀ * (Δ * M ^ 2 * N ^ 2) := by
      have : 16 * M ^ 2 * N ^ 2 ≤ 256 * Δ' * M ^ 2 * N ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg N)]
      linarith [show 256 * Δ' * M ^ 2 * N ^ 2 = 256 * K₀ * (Δ * M ^ 2 * N ^ 2) by dsimp [Δ']; ring]
    have hmax : 256 * K₀ ≤ max 8 (1024 * K₀) :=
      (by linarith : 256 * K₀ ≤ 1024 * K₀).trans (le_max_right _ _)
    nlinarith [htriv, h1, mul_nonneg (mul_nonneg hM_pos.le hN_pos.le) hlog_nn,
      mul_nonneg hΔ.le (mul_nonneg (sq_nonneg M) (sq_nonneg N))]
  · push Not at hΔ'_big
    let S := monomialSpacingFinset α (-γ) M N Δ
    have hratio : ∀ q ∈ S,
        |(q.2.2.1 : ℝ) / (q.2.2.2 : ℝ) - ((q.1 : ℝ) / (q.2.1 : ℝ)) ^ (α / γ)| ≤ Δ' ∧
        |(q.1 : ℝ) / (q.2.1 : ℝ) - ((q.2.2.1 : ℝ) / (q.2.2.2 : ℝ)) ^ (γ / α)| ≤ Δ' := by
      rintro ⟨m₁, m₂, n₁, n₂⟩ hq
      rcases mem_monomialSpacingFinset.mp hq with ⟨⟨hm₁, hm₂, hn₁, hn₂⟩, hsp⟩
      dsimp only at hm₁ hm₂ hn₁ hn₂ hsp ⊢
      rcases mem_Ioc_bounds' hM hm₁ with ⟨_, hm₁_gt, hm₁_le⟩
      rcases mem_Ioc_bounds' hM hm₂ with ⟨_, hm₂_gt, hm₂_le⟩
      rcases mem_Ioc_bounds' hN hn₁ with ⟨_, hn₁_gt, hn₁_le⟩
      rcases mem_Ioc_bounds' hN hn₂ with ⟨_, hn₂_gt, hn₂_le⟩
      have hm₂_pos : 0 < (m₂ : ℝ) := hM_pos.trans hm₂_gt
      have hn₂_pos : 0 < (n₂ : ℝ) := hN_pos.trans hn₂_gt
      set u := (m₁ : ℝ) / (m₂ : ℝ); set v := (n₁ : ℝ) / (n₂ : ℝ)
      have hu_rng : 1 / 2 ≤ u ∧ u ≤ 2 :=
        ⟨(div_le_div_iff₀ (by norm_num) hm₂_pos).mpr (by linarith),
          (div_le_iff₀ hm₂_pos).mpr (by linarith)⟩
      have hv_rng : 1 / 2 ≤ v ∧ v ≤ 2 :=
        ⟨(div_le_div_iff₀ (by norm_num) hn₂_pos).mpr (by linarith),
          (div_le_iff₀ hn₂_pos).mpr (by linarith)⟩
      have huv_pow : |u ^ α - v ^ γ| ≤ (2 : ℝ) ^ γ * Δ := by
        have h1 := rpow_div_mul_neg' (α := α) (hM_pos.trans hm₁_gt) hm₂_pos hM_pos
        have h2 := rpow_div_mul_neg' (α := γ) (hN_pos.trans hn₁_gt) hn₂_pos hN_pos
        have h3 := rpow_neg_cancel' (α := γ) (div_pos (hN_pos.trans hn₁_gt) hN_pos)
        have h4 := rpow_neg_cancel' (α := α) (div_pos hm₂_pos hM_pos)
        have hfac : u ^ α - v ^ γ =
            (((m₁ : ℝ) / M) ^ α * ((n₁ : ℝ) / N) ^ (-γ) -
              ((m₂ : ℝ) / M) ^ α * ((n₂ : ℝ) / N) ^ (-γ)) *
              (((m₂ : ℝ) / M) ^ (-α) * ((n₁ : ℝ) / N) ^ γ) := by
          calc u ^ α - v ^ γ = u ^ α * 1 - 1 * v ^ γ := by ring
            _ = (((m₁ : ℝ) / M) ^ α * ((m₂ : ℝ) / M) ^ (-α)) *
                  (((n₁ : ℝ) / N) ^ γ * ((n₁ : ℝ) / N) ^ (-γ)) -
                (((m₂ : ℝ) / M) ^ α * ((m₂ : ℝ) / M) ^ (-α)) *
                  (((n₁ : ℝ) / N) ^ γ * ((n₂ : ℝ) / N) ^ (-γ)) := by rw [h1, h2, h3, h4]
            _ = _ := by ring
        rw [hfac, abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_pos_of_pos (by positivity) _))]
        have hm2_le1 : ((m₂ : ℝ) / M) ^ (-α) ≤ 1 := by
          rw [Real.rpow_neg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow ((one_le_div hM_pos).mpr hm₂_gt.le) hα.le)
        have hn1_le2 : ((n₁ : ℝ) / N) ^ γ ≤ (2 : ℝ) ^ γ :=
          Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hN_pos).mpr hn₁_le) hγ.le
        exact (mul_le_mul hsp (mul_le_mul hm2_le1 hn1_le2
          (Real.rpow_pos_of_pos (by positivity) _).le zero_le_one) (by positivity) hΔ.le).trans_eq
          (by ring)
      have hvu_pow : |v ^ γ - u ^ α| ≤ (2 : ℝ) ^ γ * Δ := by
        simpa only [abs_sub_comm] using huv_pow
      exact ⟨((ratio_diff_of_rpow_diff hα hγ hu_rng hv_rng huv_pow).trans_eq
          (by dsimp [c₁]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ.le),
        ((ratio_diff_of_rpow_diff hγ hα hv_rng hu_rng hvu_pow).trans_eq
          (by dsimp [c₂]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ.le)⟩
    let B : ℝ := 1 / (2 * Real.sqrt (2 * Δ')); have hB_pos : 0 < B := by positivity
    have hB_eq : 8 * Δ' * B ^ 2 = 1 := by
      dsimp [B]; rw [one_div, inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hΔ'.ne']; ring
    let IM := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊; let IN := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
    let S₁ := S.filter fun q ↦
      ((redPair (q.1, q.2.1)).2 : ℝ) ≤ B ∧ ((redPair (q.2.2.1, q.2.2.2)).2 : ℝ) ≤ B
    let S₂ := S.filter fun q ↦ B < ((redPair (q.2.2.1, q.2.2.2)).2 : ℝ)
    let S₃ := S.filter fun q ↦ B < ((redPair (q.1, q.2.1)).2 : ℝ)
    have hpart : S ⊆ S₁ ∪ (S₂ ∪ S₃) := fun q hq ↦ by
      by_cases hb : ((redPair (q.2.2.1, q.2.2.2)).2 : ℝ) ≤ B
      · by_cases hv : ((redPair (q.1, q.2.1)).2 : ℝ) ≤ B
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hv, hb⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, not_le.mp hv⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, not_le.mp hb⟩))
    have hS₁_le : (S₁.card : ℝ) ≤ 8 * M * N * Real.log (2 * Real.exp 1 * M * N) := by
      let mapP : ℕ × ℕ × ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) :=
        fun q ↦ (redPair (q.1, q.2.1), redPair (q.2.2.1, q.2.2.2))
      let P := S₁.image mapP
      have hP_mem : ∀ {r s : ℕ × ℕ}, (r, s) ∈ P →
          (Nat.Coprime r.1 r.2 ∧ 1 ≤ r.1 ∧ 1 ≤ r.2 ∧ r.1 ≤ 2 * r.2 ∧ r.2 ≤ ⌊2 * M⌋₊ ∧
            (r.2 : ℝ) ≤ B) ∧
          (Nat.Coprime s.1 s.2 ∧ 1 ≤ s.1 ∧ 1 ≤ s.2 ∧ s.1 ≤ 2 * s.2 ∧ s.2 ≤ ⌊2 * N⌋₊ ∧
            (s.2 : ℝ) ≤ B) ∧
          |(s.1 : ℝ) / (s.2 : ℝ) - ((r.1 : ℝ) / (r.2 : ℝ)) ^ (α / γ)| ≤ Δ' ∧
          |(r.1 : ℝ) / (r.2 : ℝ) - ((s.1 : ℝ) / (s.2 : ℝ)) ^ (γ / α)| ≤ Δ' := by
        intro r s hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, hmq⟩
        rcases Finset.mem_filter.mp hq with ⟨hq_S, hv_le, hb_le⟩
        have hm := (mem_monomialSpacingFinset.mp hq_S).1
        have hpu := redPair_props hM hm.1 hm.2.1; have hpv := redPair_props hN hm.2.2.1 hm.2.2.2
        have hr_eq : redPair (q.1, q.2.1) = r := congrArg Prod.fst hmq
        have hs_eq : redPair (q.2.2.1, q.2.2.2) = s := congrArg Prod.snd hmq
        have hrat := hratio q hq_S
        rw [← hpu.2.2.2.2.2, ← hpv.2.2.2.2.2, hr_eq, hs_eq] at hrat
        rw [hr_eq] at hpu hv_le; rw [hs_eq] at hpv hb_le
        exact ⟨⟨hpu.1, hpu.2.1, hpu.2.2.1, hpu.2.2.2.1, hpu.2.2.2.2.1, hv_le⟩,
          ⟨hpv.1, hpv.2.1, hpv.2.2.1, hpv.2.2.2.1, hpv.2.2.2.2.1, hb_le⟩, hrat⟩
      have hP_fst_inj : Set.InjOn Prod.fst (P : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
        rintro ⟨r, s₁⟩ hp₁ ⟨r', s₂⟩ hp₂ hr; dsimp only at hr; subst hr
        rcases hP_mem hp₁ with ⟨_, ⟨hc1, _, hb1, _, _, hB1⟩, hcl1, _⟩
        rcases hP_mem hp₂ with ⟨_, ⟨hc2, _, hb2, _, _, hB2⟩, hcl2, _⟩
        exact Prod.ext rfl (eq_of_farey_close hΔ' hB_pos hB_eq hc1 hc2 hb1 hb2 hB1 hB2 hcl1 hcl2)
      have hP_snd_inj : Set.InjOn Prod.snd (P : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
        rintro ⟨r₁, s⟩ hp₁ ⟨r₂, s'⟩ hp₂ hs; dsimp only at hs; subst hs
        rcases hP_mem hp₁ with ⟨⟨hc1, _, hv1, _, _, hB1⟩, _, _, hcl1⟩
        rcases hP_mem hp₂ with ⟨⟨hc2, _, hv2, _, _, hB2⟩, _, _, hcl2⟩
        exact Prod.ext (eq_of_farey_close hΔ' hB_pos hB_eq hc1 hc2 hv1 hv2 hB1 hB2 hcl1 hcl2) rfl
      have hS₁_sum : (S₁.card : ℝ) ≤
          ∑ p ∈ P, (2 * M / (p.1.2 : ℝ)) * (2 * N / (p.2.2 : ℝ)) := by
        let fibP : (ℕ × ℕ) × (ℕ × ℕ) → Finset (ℕ × ℕ × ℕ × ℕ) := fun p ↦
          (((IM ×ˢ IM).filter fun x ↦ redPair x = p.1) ×ˢ
            ((IN ×ˢ IN).filter fun y ↦ redPair y = p.2)).image fun xy ↦
            (xy.1.1, xy.1.2, xy.2.1, xy.2.2)
        have hsub_P : S₁ ⊆ P.biUnion fibP := fun ⟨m₁, m₂, n₁, n₂⟩ hq ↦ by
          have hm := (mem_monomialSpacingFinset.mp (Finset.mem_filter.mp hq).1).1
          exact Finset.mem_biUnion.mpr ⟨mapP (m₁, m₂, n₁, n₂), Finset.mem_image_of_mem mapP hq,
            Finset.mem_image.mpr ⟨((m₁, m₂), (n₁, n₂)), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.1, hm.2.1⟩, rfl⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2.2.1, hm.2.2.2⟩, rfl⟩⟩, rfl⟩⟩
        have hle : (S₁.card : ℝ) ≤ ∑ p ∈ P, ((fibP p).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_P).trans Finset.card_biUnion_le
        refine hle.trans (Finset.sum_le_sum fun ⟨r, s⟩ hp ↦ ?_)
        rcases hP_mem hp with ⟨⟨_, _, hv1, _, _, _⟩, ⟨_, _, hb1, _, _, _⟩, _⟩
        have himg : ((fibP (r, s)).card : ℝ) ≤
            (((IM ×ˢ IM).filter fun x ↦ redPair x = r).card : ℝ) *
            (((IN ×ˢ IN).filter fun y ↦ redPair y = s).card : ℝ) := by
          have h1 := Finset.card_image_le (f := fun xy : (ℕ × ℕ) × (ℕ × ℕ) ↦
            (xy.1.1, xy.1.2, xy.2.1, xy.2.2))
            (s := ((IM ×ˢ IM).filter fun x ↦ redPair x = r) ×ˢ
              ((IN ×ˢ IN).filter fun y ↦ redPair y = s))
          rw [Finset.card_product] at h1; exact_mod_cast h1
        exact himg.trans (mul_le_mul (card_redPair_fiber_le hM hv1) (card_redPair_fiber_le hN hb1)
          (Nat.cast_nonneg _) (by positivity))
      have hfst_sum : ∑ p ∈ P, (2 * M / (p.1.2 : ℝ)) ^ 2 ≤
          8 * M ^ 2 * Real.log (2 * Real.exp 1 * M * N) := by
        rw [← Finset.sum_image (f := fun r : ℕ × ℕ ↦ (2 * M / (r.2 : ℝ)) ^ 2) hP_fst_inj]
        refine sum_sq_inv_redPair_le hM hN fun r hr ↦ ?_
        rcases Finset.mem_image.mp hr with ⟨⟨r', s⟩, hp, rfl⟩
        rcases hP_mem hp with ⟨⟨_, h1, h2, h3, h4, _⟩, _⟩; exact ⟨h1, h2, h3, h4⟩
      have hsnd_sum : ∑ p ∈ P, (2 * N / (p.2.2 : ℝ)) ^ 2 ≤
          8 * N ^ 2 * Real.log (2 * Real.exp 1 * M * N) := by
        rw [← Finset.sum_image (f := fun s : ℕ × ℕ ↦ (2 * N / (s.2 : ℝ)) ^ 2) hP_snd_inj]
        exact (sum_sq_inv_redPair_le (M := N) (N := M) hN hM fun s hs ↦ by
          rcases Finset.mem_image.mp hs with ⟨⟨r, s'⟩, hp, rfl⟩
          rcases hP_mem hp with ⟨_, ⟨_, h1, h2, h3, h4, _⟩, _⟩; exact ⟨h1, h2, h3, h4⟩).trans_eq
          (by congr 2; ring)
      have hsq_le : (S₁.card : ℝ) ^ 2 ≤ (8 * M * N * Real.log (2 * Real.exp 1 * M * N)) ^ 2 :=
        calc (S₁.card : ℝ) ^ 2
            ≤ (∑ p ∈ P, (2 * M / (p.1.2 : ℝ)) * (2 * N / (p.2.2 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hS₁_sum 2
          _ ≤ (∑ p ∈ P, (2 * M / (p.1.2 : ℝ)) ^ 2) * (∑ p ∈ P, (2 * N / (p.2.2 : ℝ)) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq P _ _
          _ ≤ (8 * M ^ 2 * Real.log (2 * Real.exp 1 * M * N)) *
                (8 * N ^ 2 * Real.log (2 * Real.exp 1 * M * N)) :=
              mul_le_mul hfst_sum hsnd_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = (8 * M * N * Real.log (2 * Real.exp 1 * M * N)) ^ 2 := by ring
      nlinarith [Nat.cast_nonneg (α := ℝ) S₁.card,
        show 0 ≤ 8 * M * N * Real.log (2 * Real.exp 1 * M * N) by positivity]
    have hS₂_le : (S₂.card : ℝ) ≤ 512 * Δ' * M ^ 2 * N ^ 2 :=
      card_quad_large_denom_le hM hN hΔ' hB_pos hB_eq (fun x ↦ ((x.1 : ℝ) / (x.2 : ℝ)) ^ (α / γ))
        fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hq_S, hgt⟩
          have hm := (mem_monomialSpacingFinset.mp hq_S).1
          exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hgt, (hratio q hq_S).1⟩
    have hS₃_le : (S₃.card : ℝ) ≤ 512 * Δ' * M ^ 2 * N ^ 2 := by
      let swap : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)
      have hswap_inj : Function.Injective swap := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by
        simp only [swap, Prod.mk.injEq] at h ⊢; tauto
      rw [← Finset.card_image_of_injective S₃ hswap_inj]
      refine (card_quad_large_denom_le hN hM hΔ' hB_pos hB_eq
        (fun y ↦ ((y.1 : ℝ) / (y.2 : ℝ)) ^ (γ / α)) fun _ hp ↦ ?_).trans_eq (by ring)
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hq_S, hgt⟩
      have hm := (mem_monomialSpacingFinset.mp hq_S).1
      exact ⟨hm.2.2.1, hm.2.2.2, hm.1, hm.2.1, hgt, (hratio q hq_S).2⟩
    have hS_le : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by
      have h2 : (S.card : ℝ) ≤ (S₁.card : ℝ) + ((S₂.card : ℝ) + (S₃.card : ℝ)) := by
        exact_mod_cast (Finset.card_le_card hpart).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      linarith
    have hcomb : (S.card : ℝ) ≤ 8 * (M * N * Real.log (2 * Real.exp 1 * M * N)) +
        (1024 * K₀) * (Δ * M ^ 2 * N ^ 2) := by
      linarith [show 512 * Δ' * M ^ 2 * N ^ 2 + 512 * Δ' * M ^ 2 * N ^ 2 =
        (1024 * K₀) * (Δ * M ^ 2 * N ^ 2) by dsimp [Δ']; ring]
    nlinarith [le_max_left (8 : ℝ) (1024 * K₀), le_max_right (8 : ℝ) (1024 * K₀),
      mul_nonneg (mul_nonneg hM_pos.le hN_pos.le) hlog_nn,
      mul_nonneg hΔ.le (mul_nonneg (sq_nonneg M) (sq_nonneg N))]

/-- Polynomial-loss $(M N)^\varepsilon$ corollary of the general Fouvry--Iwaniec monomial spacing
bound: for any $\alpha > 0$, $\gamma > 0$, and $\varepsilon > 0$, there exists $C > 0$ such that
for all $M, N \ge 1$ and $\Delta > 0$,
$|S(\alpha, -\gamma, M, N, \Delta)| \le C (M N)^\varepsilon (M N + \Delta M^2 N^2)$. -/
theorem exists_card_monomialSpacingFinset_neg_general_rpow {α γ ε : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N Δ : ℝ}, 1 ≤ M → 1 ≤ N → 0 < Δ →
      ((monomialSpacingFinset α (-γ) M N Δ).card : ℝ) ≤
        C * (M * N) ^ ε * (M * N + Δ * M ^ 2 * N ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_card_monomialSpacingFinset_neg_general_le hα hγ
  let C₁ : ℝ := max 1 ((2 * Real.exp 1) ^ ε / ε)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, fun {M N Δ} hM hN hΔ ↦ ?_⟩
  have hMN_ge : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hMN_pos : 0 < M * N := by positivity
  have hlog_le : Real.log (2 * Real.exp 1 * M * N) ≤ C₁ * (M * N) ^ ε := by
    have hpos : 0 < 2 * Real.exp 1 * M * N := by positivity
    have h1 : ε * Real.log (2 * Real.exp 1 * M * N) ≤ (2 * Real.exp 1) ^ ε * (M * N) ^ ε := by
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ε)
      rw [Real.log_rpow hpos] at hlog
      have hmul : (2 * Real.exp 1 * M * N) ^ ε = (2 * Real.exp 1) ^ ε * (M * N) ^ ε := by
        rw [show 2 * Real.exp 1 * M * N = (2 * Real.exp 1) * (M * N) by ring,
          Real.mul_rpow (by positivity) hMN_pos.le]
      linarith
    exact (((le_div_iff₀' hε).mpr h1).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hinner : M * N * Real.log (2 * Real.exp 1 * M * N) + Δ * M ^ 2 * N ^ 2 ≤
      C₁ * (M * N) ^ ε * (M * N + Δ * M ^ 2 * N ^ 2) := by
    have h1 : M * N * Real.log (2 * Real.exp 1 * M * N) ≤ C₁ * (M * N) ^ ε * (M * N) :=
      (mul_le_mul_of_nonneg_left hlog_le hMN_pos.le).trans_eq (by ring)
    have h1le : 1 ≤ C₁ * (M * N) ^ ε :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hMN_ge hε.le)
    nlinarith [mul_nonneg hΔ.le (mul_nonneg (sq_nonneg M) (sq_nonneg N))]
  exact ((hbound hM hN hΔ).trans (mul_le_mul_of_nonneg_left hinner hC₀.le)).trans_eq (by ring)

end CircleMethod
