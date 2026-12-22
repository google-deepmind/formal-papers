module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase

/-!
# Aperiodic ZCCS Set-Size Bounds, Little-Endian Digits, and Mixed-Radix Block Correlations

This module extends `PaperLib.InformationTheory.Coding.ComplementaryCode` with three reusable tools:

1. **Liu–Guan–Ng–Chen aperiodic ZCCS set-size bound**
   (`PaperLib.InformationTheory.card_le_of_isTypeIZCCS`): every type-I $(K, M, Z, N)$-ZCCS with
   $M, Z, N \ge 1$ satisfies
   $$K \le M \left\lfloor \frac{N + Z - 1}{Z} \right\rfloor,$$
   reducing to the periodic-form bound $K \le M (N / Z)$ whenever $Z \mid N$
   (`PaperLib.InformationTheory.card_le_of_isTypeIZCCS_of_dvd`).
2. **Little-endian base-$p$ radix coordinates** (`PaperLib.InformationTheory.littleEndianDigit`,
   `PaperLib.InformationTheory.littleEndianDigitEquiv`): positional digit decomposition
   $I = \sum_{m = 0}^{L - 1} I_m p^m$ on `Fin (p ^ L)` and dot-product root-of-unity
   orthogonality (`PaperLib.InformationTheory.sum_rootOfUnity_dotProduct_eq_ite`).
3. **Mixed-radix coordinates and block-modulated correlation identities**
   (`PaperLib.InformationTheory.mixedRadixEquiv`, `PaperLib.InformationTheory.blockModSeq`):
   variable-base radix decomposition $\alpha = \sum_{m = 0}^{l - 1} \alpha_m \prod_{j < m} P_j$,
   product-character orthogonality
   (`PaperLib.InformationTheory.sum_prod_rootOfUnity_mixedRadix_eq_ite`), and intra- and
   inter-block aperiodic cross-correlation formulas
   (`PaperLib.InformationTheory.aperiodicCrossCorr_blockModSeq_zero`,
   `PaperLib.InformationTheory.aperiodicCrossCorr_blockModSeq_of_neg_gt`,
   `PaperLib.InformationTheory.aperiodicCrossCorr_blockModSeq_of_pos_lt`,
   `PaperLib.InformationTheory.aperiodicCrossCorr_blockModSeq_neg_eq`).

## Main declarations

* `PaperLib.InformationTheory.card_le_of_isTypeIZCCS`,
  `PaperLib.InformationTheory.card_le_of_isTypeIZCCS_of_dvd`,
  `PaperLib.InformationTheory.IsOptimalTypeIZCCS`,
  `PaperLib.InformationTheory.card_le_of_isCompleteComplementaryCode`: aperiodic ZCCS and CCC
  cardinality bounds and optimality predicate.
* `PaperLib.InformationTheory.littleEndianDigit`,
  `PaperLib.InformationTheory.littleEndianDigitEquiv`,
  `PaperLib.InformationTheory.sum_rootOfUnity_dotProduct_eq_ite`: little-endian base-$p$ digits
  and dot-product additive character orthogonality.
* `PaperLib.InformationTheory.mixedRadixStride`, `PaperLib.InformationTheory.mixedRadixDigit`,
  `PaperLib.InformationTheory.mixedRadixEquiv`,
  `PaperLib.InformationTheory.sum_prod_rootOfUnity_mixedRadix_eq_ite`: mixed-radix positional
  decomposition and product character sum orthogonality.
* `PaperLib.InformationTheory.blockModSeq`,
  `PaperLib.InformationTheory.aperiodicCrossCorr_blockModSeq_zero`,
  `PaperLib.InformationTheory.aperiodicCrossCorr_blockModSeq_of_neg_gt`,
  `PaperLib.InformationTheory.aperiodicCrossCorr_blockModSeq_of_pos_lt`,
  `PaperLib.InformationTheory.aperiodicCrossCorr_blockModSeq_neg_eq`: block-modulated sequence
  aperiodic cross-correlation identities at zero, sub-block, and block-boundary shifts.

## References

* Gobinda Ghosh, Sachin Pathak, *Construction of CCC and ZCCS Through Additive Characters Over
  Galois Field*, arXiv:2402.09757 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Private Complex Inner-Product and Bessel Helpers -/

section PrivateHelpers

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  rw [mul_comm, mul_star_self_eq_ofReal_norm_sq]

private lemma sum_norm_sq_le_of_orthogonal_rows {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B]
    (V : A → B → ℂ) {E : ℝ} (hE : 0 < E)
    (hOrtho : ∀ a₁ a₂ : A,
      (∑ b : B, V a₁ b * star (V a₂ b)) = if a₁ = a₂ then (E : ℂ) else 0)
    (b : B) :
    ∑ a : A, ‖V a b‖ ^ 2 ≤ E := by
  classical
  let S : B → ℂ := fun b' ↦ ∑ a : A, star (V a b) * V a b'
  have hS_star : ∀ b' : B, star (S b') = ∑ a : A, star (V a b') * V a b := by
    intro b'
    change starRingEnd ℂ (∑ a : A, star (V a b) * V a b') = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change star (star (V a b) * V a b') = star (V a b') * V a b
    rw [star_mul, star_star]
  have hSb : S b = ((∑ a : A, ‖V a b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [S, star_mul_self_eq_ofReal_norm_sq]
    push_cast
    rfl
  have hSb_star : star (S b) = S b := by
    rw [hSb]
    exact Complex.conj_ofReal _
  let c : ℂ := ((E : ℂ)⁻¹)
  have hc_star : star c = c := by
    simp only [c]
    change starRingEnd ℂ ((E : ℝ)⁻¹ : ℂ) = _
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  let r : B → ℂ := fun b' ↦ (if b = b' then (1 : ℂ) else 0) - c * S b'
  have hnonneg : 0 ≤ ∑ b' : B, ‖r b'‖ ^ 2 :=
    Finset.sum_nonneg fun b' _ ↦ sq_nonneg _
  have hsumC : (((∑ b' : B, ‖r b'‖ ^ 2 : ℝ) : ℂ)) = ∑ b' : B, r b' * star (r b') := by
    simp_rw [mul_star_self_eq_ofReal_norm_sq]
    push_cast
    rfl
  have hexpand : ∀ b' : B,
      r b' * star (r b') =
        (if b = b' then (1 : ℂ) else 0)
        - c * ((if b = b' then (1 : ℂ) else 0) * star (S b'))
        - c * ((if b = b' then (1 : ℂ) else 0) * S b')
        + (c * c) * (S b' * star (S b')) := by
    intro b'
    simp only [r, star_sub, star_mul, hc_star]
    have hdelta : (if b = b' then (1 : ℂ) else 0) * star (if b = b' then (1 : ℂ) else 0) =
        if b = b' then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    calc ((if b = b' then (1 : ℂ) else 0) - c * S b') *
          (star (if b = b' then (1 : ℂ) else 0) - star (S b') * c)
        = (if b = b' then (1 : ℂ) else 0) * star (if b = b' then (1 : ℂ) else 0)
          - c * ((if b = b' then (1 : ℂ) else 0) * star (S b'))
          - c * (star (if b = b' then (1 : ℂ) else 0) * S b')
          + (c * c) * (S b' * star (S b')) := by ring
      _ = (if b = b' then (1 : ℂ) else 0)
          - c * ((if b = b' then (1 : ℂ) else 0) * star (S b'))
          - c * ((if b = b' then (1 : ℂ) else 0) * S b')
          + (c * c) * (S b' * star (S b')) := by
          have hst : star (if b = b' then (1 : ℂ) else 0) =
              if b = b' then (1 : ℂ) else 0 := by
            split_ifs <;> simp
          rw [hdelta, hst]
  have h1 : (∑ b' : B, if b = b' then (1 : ℂ) else 0) = 1 := by
    simp
  have h2 : (∑ b' : B, (if b = b' then (1 : ℂ) else 0) * star (S b')) = S b := by
    have hite : ∀ b' : B, (if b = b' then (1 : ℂ) else 0) * star (S b') =
        if b' = b then star (S b') else 0 := by
      intro b'
      split_ifs with h1 h2 h2
      · rw [one_mul]
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · rw [zero_mul]
    simp_rw [hite]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b), hSb_star]
  have h3 : (∑ b' : B, (if b = b' then (1 : ℂ) else 0) * S b') = S b := by
    have hite : ∀ b' : B, (if b = b' then (1 : ℂ) else 0) * S b' =
        if b' = b then S b' else 0 := by
      intro b'
      split_ifs with h1 h2 h2
      · rw [one_mul]
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · rw [zero_mul]
    simp_rw [hite]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b)]
  have h4 : (∑ b' : B, S b' * star (S b')) = (E : ℂ) * S b := by
    simp_rw [hS_star]
    have hswap :
        (∑ b' : B, (∑ a₁ : A, star (V a₁ b) * V a₁ b') * (∑ a₂ : A, star (V a₂ b') * V a₂ b)) =
        ∑ a₁ : A, ∑ a₂ : A,
          (star (V a₁ b) * V a₂ b) * ∑ b' : B, V a₁ b' * star (V a₂ b') := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      ring
    rw [hswap]
    have hinner : ∀ a₁ a₂ : A,
        (star (V a₁ b) * V a₂ b) * (∑ b' : B, V a₁ b' * star (V a₂ b')) =
        if a₂ = a₁ then (E : ℂ) * (star (V a₁ b) * V a₁ b) else 0 := by
      intro a₁ a₂
      rw [hOrtho a₁ a₂]
      split_ifs with ha1 ha2 ha2
      · subst ha1
        ring
      · exact False.elim (ha2 ha1.symm)
      · exact False.elim (ha1 ha2.symm)
      · rw [mul_zero]
    simp_rw [hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum]
    rfl
  have hEne : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hE)
  have htotal : (∑ b' : B, r b' * star (r b')) = 1 - c * S b := by
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h1, h2, h3, h4]
    have hcE : (c * c) * ((E : ℂ) * S b) = c * S b := by
      simp only [c]
      field_simp
    rw [hcE]
    ring
  rw [htotal, hSb] at hsumC
  have hre := congrArg Complex.re hsumC
  have hre_rhs : (1 - c * ((∑ a : A, ‖V a b‖ ^ 2 : ℝ) : ℂ)).re =
      1 - E⁻¹ * ∑ a : A, ‖V a b‖ ^ 2 := by
    simp only [c, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hinv : ((E : ℂ)⁻¹).re = E⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hinv]
  rw [Complex.ofReal_re, hre_rhs] at hre
  have hle1 : E⁻¹ * ∑ a : A, ‖V a b‖ ^ 2 ≤ 1 := by linarith
  exact ((inv_mul_le_iff₀ hE).mp hle1).trans_eq (mul_one E)

end PrivateHelpers

/-! ### 1. Aperiodic ZCCS and CCC Set-Size Upper Bounds -/

section ZCCSCardinalityBound

private def shiftedZCCSEntry {K M Z N : ℕ} (C : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (uj : Fin K × Fin Z) (νt : Fin M × Fin (N + Z - 1)) : ℂ :=
  if h : uj.2.val ≤ νt.2.val ∧ νt.2.val - uj.2.val < N then
    C uj.1 νt.1 ⟨νt.2.val - uj.2.val, h.2⟩
  else 0

private lemma shiftedZCCSEntry_row_inner_of_le {Z N : ℕ} (a₁ a₂ : Fin N → ℂ)
    {j₁ j₂ : Fin Z} (hj : j₁.val ≤ j₂.val) :
    (∑ t : Fin (N + Z - 1),
      (if h : j₁.val ≤ t.val ∧ t.val - j₁.val < N then a₁ ⟨t.val - j₁.val, h.2⟩ else 0) *
      star (if h : j₂.val ≤ t.val ∧ t.val - j₂.val < N then
        a₂ ⟨t.val - j₂.val, h.2⟩ else 0)) =
      aperiodicCrossCorr a₁ a₂ ((j₂.val : ℤ) - (j₁.val : ℤ)) := by
  let L : ℕ := N + Z - 1
  have hτ : (0 : ℤ) ≤ (j₂.val : ℤ) - (j₁.val : ℤ) := by omega
  have hnat : ((j₂.val : ℤ) - (j₁.val : ℤ)).natAbs = j₂.val - j₁.val := by omega
  rw [aperiodicCrossCorr_of_nonneg _ _ hτ]
  simp_rw [hnat]
  let S : Finset (Fin L) :=
    Finset.univ.filter (fun t : Fin L ↦ j₂.val ≤ t.val ∧ t.val - j₂.val < N)
  have hS :
      (∑ t : Fin L,
        (if h : j₁.val ≤ t.val ∧ t.val - j₁.val < N then a₁ ⟨t.val - j₁.val, h.2⟩ else 0) *
        star (if h : j₂.val ≤ t.val ∧ t.val - j₂.val < N then
          a₂ ⟨t.val - j₂.val, h.2⟩ else 0)) =
      ∑ t ∈ S,
        (if h : j₁.val ≤ t.val ∧ t.val - j₁.val < N then a₁ ⟨t.val - j₁.val, h.2⟩ else 0) *
        star (if h : j₂.val ≤ t.val ∧ t.val - j₂.val < N then
          a₂ ⟨t.val - j₂.val, h.2⟩ else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin L ↦ j₂.val ≤ t.val ∧ t.val - j₂.val < N)]
    have h0 :
        (∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ ¬ (j₂.val ≤ t.val ∧ t.val - j₂.val < N)),
          (if h : j₁.val ≤ t.val ∧ t.val - j₁.val < N then a₁ ⟨t.val - j₁.val, h.2⟩ else 0) *
          star (if h : j₂.val ≤ t.val ∧ t.val - j₂.val < N then
            a₂ ⟨t.val - j₂.val, h.2⟩ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [ht, ↓reduceDIte, star_zero, mul_zero]
    rw [h0, add_zero]
  rw [hS]
  refine Finset.sum_bij'
    (fun (t : Fin L) ht ↦ ⟨t.val - j₂.val, (Finset.mem_filter.mp ht).2.2⟩)
    (fun (k : Fin N) _ ↦
      ⟨k.val + j₂.val, by have hk := k.isLt; have hj2 := j₂.isLt; dsimp only [L]; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k _ ↦ by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun t ht ↦ Fin.ext (by have ht' := (Finset.mem_filter.mp ht).2; dsimp only; omega))
    (fun k _ ↦ Fin.ext (by dsimp only; omega))
    (fun t ht ↦ by
      have h2 := (Finset.mem_filter.mp ht).2
      by_cases hlt : (t.val - j₂.val) + (j₂.val - j₁.val) < N
      · have h1 : j₁.val ≤ t.val ∧ t.val - j₁.val < N := ⟨by omega, by omega⟩
        rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left hlt]
        have hidx : (⟨t.val - j₁.val, h1.2⟩ : Fin N) =
            ⟨(t.val - j₂.val) + (j₂.val - j₁.val), hlt⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
      · have h1 : ¬ (j₁.val ≤ t.val ∧ t.val - j₁.val < N) := by omega
        rw [dite_eq_right h1, dite_eq_right hlt, zero_mul])

private lemma shiftedZCCSEntry_ortho {K M Z N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsTypeIZCCS K M Z N C) :
    ∀ a₁ a₂ : Fin K × Fin Z,
      (∑ b : Fin M × Fin (N + Z - 1), shiftedZCCSEntry C a₁ b * star (shiftedZCCSEntry C a₂ b)) =
        if a₁ = a₂ then (((N * M : ℕ) : ℝ) : ℂ) else 0 := by
  rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩
  have hprod :
      (∑ b : Fin M × Fin (N + Z - 1),
        shiftedZCCSEntry C (u₁, j₁) b * star (shiftedZCCSEntry C (u₂, j₂) b)) =
        ∑ ν : Fin M, ∑ t : Fin (N + Z - 1),
          shiftedZCCSEntry C (u₁, j₁) (ν, t) * star (shiftedZCCSEntry C (u₂, j₂) (ν, t)) :=
    Fintype.sum_prod_type _
  have hrow : ∀ ν : Fin M,
      (∑ t : Fin (N + Z - 1),
        shiftedZCCSEntry C (u₁, j₁) (ν, t) * star (shiftedZCCSEntry C (u₂, j₂) (ν, t))) =
        aperiodicCrossCorr (C u₁ ν) (C u₂ ν) ((j₂.val : ℤ) - (j₁.val : ℤ)) := by
    intro ν
    by_cases hj : j₁.val ≤ j₂.val
    · exact shiftedZCCSEntry_row_inner_of_le (C u₁ ν) (C u₂ ν) hj
    · have hjgt : j₂.val ≤ j₁.val := le_of_not_ge hj
      have hsym := congrArg star (shiftedZCCSEntry_row_inner_of_le (C u₂ ν) (C u₁ ν) hjgt)
      have hsum_star :
          star (∑ t : Fin (N + Z - 1),
            (if h : j₂.val ≤ t.val ∧ t.val - j₂.val < N then
              C u₂ ν ⟨t.val - j₂.val, h.2⟩ else 0) *
            star (if h : j₁.val ≤ t.val ∧ t.val - j₁.val < N then
              C u₁ ν ⟨t.val - j₁.val, h.2⟩ else 0)) =
          ∑ t : Fin (N + Z - 1),
            shiftedZCCSEntry C (u₁, j₁) (ν, t) * star (shiftedZCCSEntry C (u₂, j₂) (ν, t)) := by
        change starRingEnd ℂ (∑ t : Fin (N + Z - 1), _) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        change star ((if h : j₂.val ≤ t.val ∧ t.val - j₂.val < N then
            C u₂ ν ⟨t.val - j₂.val, h.2⟩ else 0) *
          star (if h : j₁.val ≤ t.val ∧ t.val - j₁.val < N then
            C u₁ ν ⟨t.val - j₁.val, h.2⟩ else 0)) = _
        rw [star_mul, star_star]
        rfl
      rw [← hsum_star, hsym, ← aperiodicCrossCorr_neg]
      ring_nf
  rw [hprod, Finset.sum_congr rfl (fun ν _ ↦ hrow ν), ← codeCrossCorr_apply]
  rw [isTypeIZCCS_def] at hC
  by_cases heq : (u₁, j₁) = (u₂, j₂)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [ite_eq_left rfl, sub_self, hC.1 u₁ u₁, ite_eq_left rfl]
    push_cast
    ring
  · rw [ite_eq_right heq]
    by_cases hj : j₁ = j₂
    · subst hj
      have hu : u₁ ≠ u₂ := fun h ↦ heq (Prod.ext h rfl)
      rw [sub_self, hC.1 u₁ u₂, ite_eq_right hu]
    · have hj1 := j₁.isLt
      have hj2 := j₂.isLt
      have hneZ : (j₂.val : ℤ) - (j₁.val : ℤ) ≠ 0 := fun h ↦ hj (Fin.ext (by omega))
      have habs1 : 1 ≤ |(j₂.val : ℤ) - (j₁.val : ℤ)| := Int.one_le_abs hneZ
      have habsZ : |(j₂.val : ℤ) - (j₁.val : ℤ)| < (Z : ℤ) := by
        rcases abs_choice ((j₂.val : ℤ) - (j₁.val : ℤ)) with h | h <;> rw [h] <;> omega
      exact hC.2 u₁ u₂ ((j₂.val : ℤ) - (j₁.val : ℤ)) habs1 habsZ

private lemma rowEnergy_le_sum_shiftedCols {K M Z N : ℕ} (hZ : 1 ≤ Z)
    (C : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (tCol : Fin ((N + Z - 1) / Z) → Fin (N + Z - 1))
    (htCol : ∀ q : Fin ((N + Z - 1) / Z), (tCol q).val = (q.val + 1) * Z - 1)
    (u : Fin K) (ν : Fin M) :
    (∑ a : Fin N, ‖C u ν a‖ ^ 2) ≤
      ∑ q : Fin ((N + Z - 1) / Z), ∑ j : Fin Z,
        ‖shiftedZCCSEntry C (u, j) (ν, tCol q)‖ ^ 2 := by
  let Q : ℕ := (N + Z - 1) / Z
  have hNQ : N ≤ Q * Z := by
    have hlt : N + Z - 1 < Q * Z + Z := by
      simpa only [Q] using Nat.lt_div_mul_add hZ (a := N + Z - 1)
    omega
  let emb : Fin N → Fin Q × Fin Z := fun a ↦
    (⟨a.val / Z, (Nat.div_lt_iff_lt_mul hZ).mpr (lt_of_lt_of_le a.isLt hNQ)⟩,
     ⟨Z - 1 - a.val % Z, by have hm := Nat.mod_lt a.val hZ; omega⟩)
  have hemb_inj : Function.Injective emb := by
    intro a₁ a₂ heq
    have h1 := congrArg (Fin.val ∘ Prod.fst) heq
    have h2 := congrArg (Fin.val ∘ Prod.snd) heq
    dsimp only [emb, Function.comp_apply] at h1 h2
    have hm1 : a₁.val % Z < Z := Nat.mod_lt a₁.val hZ
    have hm2 : a₂.val % Z < Z := Nat.mod_lt a₂.val hZ
    have hmod : a₁.val % Z = a₂.val % Z := by omega
    ext
    rw [← Nat.div_add_mod a₁.val Z, ← Nat.div_add_mod a₂.val Z, h1, hmod]
  have hval : ∀ a : Fin N,
      ‖C u ν a‖ ^ 2 = ‖shiftedZCCSEntry C (u, (emb a).2) (ν, tCol (emb a).1)‖ ^ 2 := by
    intro a
    simp only [emb, shiftedZCCSEntry, htCol]
    have hm : a.val % Z < Z := Nat.mod_lt a.val hZ
    have hdm : (a.val / Z) * Z + a.val % Z = a.val := Nat.div_add_mod' a.val Z
    have hmul_eq : (a.val / Z + 1) * Z = (a.val / Z) * Z + Z := by ring
    have hle_sub : Z - 1 - a.val % Z ≤ (a.val / Z + 1) * Z - 1 := by omega
    have hdiff : ((a.val / Z + 1) * Z - 1) - (Z - 1 - a.val % Z) = a.val := by omega
    have hcond : Z - 1 - a.val % Z ≤ (a.val / Z + 1) * Z - 1 ∧
        ((a.val / Z + 1) * Z - 1) - (Z - 1 - a.val % Z) < N :=
      ⟨hle_sub, by rw [hdiff]; exact a.isLt⟩
    rw [dite_eq_left hcond]
    have ha_eq : (⟨((a.val / Z + 1) * Z - 1) - (Z - 1 - a.val % Z), hcond.2⟩ : Fin N) = a :=
      Fin.ext hdiff
    rw [ha_eq]
  rw [← Fintype.sum_prod_type']
  have himg :
      (∑ qj ∈ Finset.univ.image emb,
        ‖shiftedZCCSEntry C (u, qj.2) (ν, tCol qj.1)‖ ^ 2) =
        ∑ a : Fin N, ‖shiftedZCCSEntry C (u, (emb a).2) (ν, tCol (emb a).1)‖ ^ 2 :=
    Finset.sum_image (fun a₁ _ a₂ _ h ↦ hemb_inj h)
  calc (∑ a : Fin N, ‖C u ν a‖ ^ 2)
      = ∑ a : Fin N, ‖shiftedZCCSEntry C (u, (emb a).2) (ν, tCol (emb a).1)‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ hval a
    _ = ∑ qj ∈ Finset.univ.image emb,
          ‖shiftedZCCSEntry C (u, qj.2) (ν, tCol qj.1)‖ ^ 2 :=
        himg.symm
    _ ≤ ∑ qj : Fin Q × Fin Z, ‖shiftedZCCSEntry C (u, qj.2) (ν, tCol qj.1)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

/-- **Liu–Guan–Ng–Chen aperiodic ZCCS set-size bound**: every type-I $(K, M, Z, N)$-ZCCS with
$M, Z, N \ge 1$ satisfies
$$K \le M \left\lfloor \frac{N + Z - 1}{Z} \right\rfloor.$$ -/
theorem card_le_of_isTypeIZCCS {K M Z N : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsTypeIZCCS K M Z N C) :
    K ≤ M * ((N + Z - 1) / Z) := by
  let L : ℕ := N + Z - 1
  have hE : (0 : ℝ) < ((N * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hN hM
  have hbessel : ∀ b : Fin M × Fin L,
      (∑ uj : Fin K × Fin Z, ‖shiftedZCCSEntry C uj b‖ ^ 2) ≤ ((N * M : ℕ) : ℝ) :=
    sum_norm_sq_le_of_orthogonal_rows (shiftedZCCSEntry C) hE (shiftedZCCSEntry_ortho hC)
  let Q : ℕ := (N + Z - 1) / Z
  have ht_lt : ∀ q : Fin Q, (q.val + 1) * Z - 1 < L := by
    intro q
    have hmul : (q.val + 1) * Z ≤ Q * Z := Nat.mul_le_mul_right Z q.isLt
    have hdiv : Q * Z ≤ N + Z - 1 := Nat.div_mul_le_self (N + Z - 1) Z
    have hpos : 1 ≤ (q.val + 1) * Z := Nat.mul_pos (Nat.succ_pos _) hZ
    dsimp only [L]
    omega
  let tCol : Fin Q → Fin L := fun q ↦ ⟨(q.val + 1) * Z - 1, ht_lt q⟩
  have hLHS : ((K : ℝ)) * ((N * M : ℕ) : ℝ) ≤
      ∑ q : Fin Q, ∑ ν : Fin M, ∑ uj : Fin K × Fin Z,
        ‖shiftedZCCSEntry C uj (ν, tCol q)‖ ^ 2 := by
    have hKeq : ((K : ℝ)) * ((N * M : ℕ) : ℝ) =
        ∑ u : Fin K, ∑ ν : Fin M, ∑ a : Fin N, ‖C u ν a‖ ^ 2 := by
      have hu : ∀ u : Fin K,
          (∑ ν : Fin M, ∑ a : Fin N, ‖C u ν a‖ ^ 2) = ((N * M : ℕ) : ℝ) := by
        intro u
        have hc := congrArg Complex.re (((isTypeIZCCS_def K M Z N C).mp hC).1 u u)
        rw [ite_eq_left rfl, ← codeAutoCorr_apply, codeAutoCorr_zero] at hc
        have hre1 : (∑ ν : Fin M, ∑ a : Fin N, (((‖C u ν a‖ : ℝ) : ℂ) ^ 2)).re =
            ∑ ν : Fin M, ∑ a : Fin N, ‖C u ν a‖ ^ 2 := by
          simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
        rw [hre1] at hc
        simpa [Nat.cast_mul] using hc
      simp [hu]
    rw [hKeq]
    calc (∑ u : Fin K, ∑ ν : Fin M, ∑ a : Fin N, ‖C u ν a‖ ^ 2)
        ≤ ∑ u : Fin K, ∑ ν : Fin M, ∑ q : Fin Q, ∑ j : Fin Z,
            ‖shiftedZCCSEntry C (u, j) (ν, tCol q)‖ ^ 2 :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun ν _ ↦
            rowEnergy_le_sum_shiftedCols hZ C tCol (fun _ ↦ rfl) u ν
      _ = ∑ u : Fin K, ∑ q : Fin Q, ∑ ν : Fin M, ∑ j : Fin Z,
            ‖shiftedZCCSEntry C (u, j) (ν, tCol q)‖ ^ 2 :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ q : Fin Q, ∑ u : Fin K, ∑ ν : Fin M, ∑ j : Fin Z,
            ‖shiftedZCCSEntry C (u, j) (ν, tCol q)‖ ^ 2 := Finset.sum_comm
      _ = ∑ q : Fin Q, ∑ ν : Fin M, ∑ u : Fin K, ∑ j : Fin Z,
            ‖shiftedZCCSEntry C (u, j) (ν, tCol q)‖ ^ 2 :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
      _ = ∑ q : Fin Q, ∑ ν : Fin M, ∑ uj : Fin K × Fin Z,
            ‖shiftedZCCSEntry C uj (ν, tCol q)‖ ^ 2 :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun ν _ ↦
            (Fintype.sum_prod_type
              (fun uj : Fin K × Fin Z ↦ ‖shiftedZCCSEntry C uj (ν, tCol q)‖ ^ 2)).symm
  have hRHS :
      (∑ q : Fin Q, ∑ ν : Fin M, ∑ uj : Fin K × Fin Z,
        ‖shiftedZCCSEntry C uj (ν, tCol q)‖ ^ 2) ≤
        ((Q * M : ℕ) : ℝ) * ((N * M : ℕ) : ℝ) := by
    calc (∑ q : Fin Q, ∑ ν : Fin M, ∑ uj : Fin K × Fin Z,
            ‖shiftedZCCSEntry C uj (ν, tCol q)‖ ^ 2)
        ≤ ∑ _q : Fin Q, ∑ _ν : Fin M, ((N * M : ℕ) : ℝ) :=
          Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun ν _ ↦ hbessel (ν, tCol q)
      _ = ((Q * M : ℕ) : ℝ) * ((N * M : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          ring
  have hleNat : K * (N * M) ≤ (Q * M) * (N * M) := by exact_mod_cast (hLHS.trans hRHS)
  exact (Nat.le_of_mul_le_mul_right hleNat (Nat.mul_pos hN hM)).trans_eq (Nat.mul_comm Q M)

/-- When $Z \mid N$ with $M, Z, N \ge 1$, the aperiodic type-I $(K, M, Z, N)$-ZCCS set-size
upper bound reduces to $K \le M (N / Z)$. -/
theorem card_le_of_isTypeIZCCS_of_dvd {K M Z N : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    (hZN : Z ∣ N) {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsTypeIZCCS K M Z N C) :
    K ≤ M * (N / Z) := by
  have hle := card_le_of_isTypeIZCCS hM hZ hN hC
  rcases hZN with ⟨q, rfl⟩
  have hq : 1 ≤ q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    subst hqeq
    simp at hN
  have hdiv1 : (Z * q + Z - 1) / Z = q := by
    have heq : Z * q + Z - 1 = Z * q + (Z - 1) := by omega
    rw [heq, Nat.mul_add_div hZ, Nat.div_eq_of_lt (by omega), add_zero]
  have hdiv2 : Z * q / Z = q := Nat.mul_div_right q hZ
  rwa [hdiv1, ← hdiv2] at hle

/-- Optimality of a type-I $(K, M, Z, N)$-ZCCS with respect to the tight aperiodic
Liu–Guan–Ng–Chen set-size bound $K = M \lfloor (N + Z - 1) / Z \rfloor$. -/
def IsOptimalTypeIZCCS (K M Z N : ℕ) (C : Fin K → Matrix (Fin M) (Fin N) ℂ) : Prop :=
  IsTypeIZCCS K M Z N C ∧ K = M * ((N + Z - 1) / Z)

/-- Definitional characterization of `PaperLib.InformationTheory.IsOptimalTypeIZCCS`. -/
theorem isOptimalTypeIZCCS_def (K M Z N : ℕ) (C : Fin K → Matrix (Fin M) (Fin N) ℂ) :
    IsOptimalTypeIZCCS K M Z N C ↔
      IsTypeIZCCS K M Z N C ∧ K = M * ((N + Z - 1) / Z) :=
  Iff.rfl

/-- When $Z \mid N$ with $Z, N \ge 1$, achieving $K = M (N / Z)$ establishes
`PaperLib.InformationTheory.IsOptimalTypeIZCCS`. -/
theorem isOptimalTypeIZCCS_of_dvd {K M Z N : ℕ} (hZ : 1 ≤ Z) (hN : 1 ≤ N) (hZN : Z ∣ N)
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsTypeIZCCS K M Z N C)
    (hcard : K = M * (N / Z)) : IsOptimalTypeIZCCS K M Z N C := by
  refine ⟨hC, ?_⟩
  rcases hZN with ⟨q, rfl⟩
  have hq : 1 ≤ q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    subst hqeq
    simp at hN
  have hdiv1 : (Z * q + Z - 1) / Z = q := by
    have heq : Z * q + Z - 1 = Z * q + (Z - 1) := by omega
    rw [heq, Nat.mul_add_div hZ, Nat.div_eq_of_lt (by omega), add_zero]
  have hdiv2 : Z * q / Z = q := Nat.mul_div_right q hZ
  rwa [hdiv1, ← hdiv2]

/-- Every $(K, M, N)$-Complete Complementary Code satisfies $K \le M$. -/
theorem card_le_of_isCompleteComplementaryCode {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsCompleteComplementaryCode K M N C) :
    K ≤ M :=
  le_of_eq ((isCompleteComplementaryCode_def K M N C).mp hC).1

end ZCCSCardinalityBound

/-! ### 2. Little-Endian Base-p Radix Coordinates and Character Orthogonality -/

section LittleEndianDigits

/-- Little-endian base-$p$ digit
$I_m := \lfloor I / p^m \rfloor \bmod p \in \{0, \dots, p - 1\}$ for
$I \in \{0, \dots, p^L - 1\}$ and $m \in \{0, \dots, L - 1\}$. -/
def littleEndianDigit (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) (m : Fin L) : Fin p :=
  ⟨(I.val / p ^ m.val) % p, Nat.mod_lt _ hp⟩

/-- Definitional formula for `PaperLib.InformationTheory.littleEndianDigit`. -/
theorem littleEndianDigit_def (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) (m : Fin L) :
    littleEndianDigit p L hp I m = ⟨(I.val / p ^ m.val) % p, Nat.mod_lt _ hp⟩ := by
  rw [littleEndianDigit]

/-- Underlying natural number value of `PaperLib.InformationTheory.littleEndianDigit`. -/
@[simp, grind =]
theorem littleEndianDigit_val (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) (m : Fin L) :
    (littleEndianDigit p L hp I m).val = (I.val / p ^ m.val) % p := by
  rw [littleEndianDigit]

/-- Little-endian positional reconstruction $I = \sum_{m = 0}^{L - 1} I_m p^m$. -/
theorem sum_littleEndianDigit_mul_pow (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) :
    ∑ m : Fin L, (littleEndianDigit p L hp I m).val * p ^ m.val = I.val := by
  induction L with
  | zero =>
    have hI : I.val < 1 := by simpa using I.isLt
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    have hqLt : I.val / p < p ^ L := by
      rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
      exact I.isLt
    let I' : Fin (p ^ L) := ⟨I.val / p, hqLt⟩
    have hhead : (littleEndianDigit p (L + 1) hp I 0).val * p ^ (0 : Fin (L + 1)).val =
        I.val % p := by
      simp only [littleEndianDigit_val, Fin.val_zero, pow_zero, Nat.div_one, mul_one]
    have htail : ∀ m : Fin L,
        (littleEndianDigit p (L + 1) hp I m.succ).val * p ^ m.succ.val =
          p * ((littleEndianDigit p L hp I' m).val * p ^ m.val) := by
      intro m
      simp only [littleEndianDigit_val, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hhead, Finset.sum_congr rfl (fun m _ ↦ htail m), ← Finset.mul_sum, ih I']
    exact Nat.mod_add_div I.val p

/-- Strict upper bound $\sum_{m = 0}^{L - 1} d_m p^m < p^L$ for any base-$p$ digit tuple
$d \in \{0, \dots, p - 1\}^L$. -/
theorem sum_mul_pow_lt_pow (p L : ℕ) (d : Fin L → Fin p) :
    ∑ m : Fin L, (d m).val * p ^ m.val < p ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    have hhead : (d 0).val * p ^ (0 : Fin (L + 1)).val = (d 0).val := by
      simp only [Fin.val_zero, pow_zero, mul_one]
    have htail : (∑ m : Fin L, (d m.succ).val * p ^ m.succ.val) =
        p * ∑ m : Fin L, (d m.succ).val * p ^ m.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
      ring
    rw [hhead, htail, pow_succ']
    have hih := ih (fun m ↦ d m.succ)
    have h0 : (d 0).val < p := (d 0).isLt
    nlinarith

/-- Little-endian base-$p$ digit bijection `Fin (p ^ L) ≃ (Fin L → Fin p)`. -/
def littleEndianDigitEquiv (p L : ℕ) (hp : 0 < p) : Fin (p ^ L) ≃ (Fin L → Fin p) where
  toFun := littleEndianDigit p L hp
  invFun d := ⟨∑ m : Fin L, (d m).val * p ^ m.val, sum_mul_pow_lt_pow p L d⟩
  left_inv I := Fin.ext (sum_littleEndianDigit_mul_pow p L hp I)
  right_inv d := by
    induction L with
    | zero =>
      ext m
      exact Fin.elim0 m
    | succ L ih =>
      let Q : ℕ := ∑ m : Fin L, (d m.succ).val * p ^ m.val
      let r : ℕ := (d 0).val
      have hr : r < p := (d 0).isLt
      have hN : (∑ m : Fin (L + 1), (d m).val * p ^ m.val) = r + p * Q := by
        rw [Fin.sum_univ_succ]
        have h1 : (d 0).val * p ^ (0 : Fin (L + 1)).val = r := by
          simp only [Fin.val_zero, pow_zero, mul_one, r]
        have h2 : (∑ m : Fin L, (d m.succ).val * p ^ m.succ.val) = p * Q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Fin.val_succ, pow_succ']
          ring
        rw [h1, h2]
      ext m
      induction m using Fin.cases with
      | zero =>
        simp only [littleEndianDigit_val, Fin.val_zero, pow_zero, Nat.div_one, hN, add_comm r,
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr, r]
      | succ m =>
        have hdivp : (r + p * Q) / p = Q := by
          rw [add_comm r, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
        have hih := congrArg (fun f ↦ (f m).val) (ih (fun k ↦ d k.succ))
        simp only [littleEndianDigit_val, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
          hN, hdivp] at hih ⊢
        exact hih

/-- Forward evaluation of `PaperLib.InformationTheory.littleEndianDigitEquiv`. -/
@[simp, grind =]
theorem littleEndianDigitEquiv_apply (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) :
    littleEndianDigitEquiv p L hp I = littleEndianDigit p L hp I := by
  rw [littleEndianDigitEquiv]
  rfl

/-- Underlying natural number of
`(PaperLib.InformationTheory.littleEndianDigitEquiv p L hp).symm d`. -/
@[simp, grind =]
theorem littleEndianDigitEquiv_symm_val (p L : ℕ) (hp : 0 < p) (d : Fin L → Fin p) :
    ((littleEndianDigitEquiv p L hp).symm d).val =
      ∑ m : Fin L, (d m).val * p ^ m.val := by
  rw [littleEndianDigitEquiv]
  rfl

/-- Injectivity of little-endian base-$p$ digit extraction on `Fin (p ^ L)`. -/
theorem eq_of_littleEndianDigit_eq {p L : ℕ} (hp : 0 < p) {I J : Fin (p ^ L)}
    (h : ∀ m : Fin L, littleEndianDigit p L hp I m = littleEndianDigit p L hp J m) : I = J :=
  (littleEndianDigitEquiv p L hp).injective (funext h)

/-- Orthogonality of $p$-th root-of-unity inner products over little-endian base-$p$ digits:
$$\sum_{i = 0}^{p^r - 1} \zeta_p^{\sum_{m = 0}^{r - 1} (k_{1, m} - k_{2, m}) i_m} =
\begin{cases} p^r, & k_1 = k_2, \\ 0, & k_1 \neq k_2. \end{cases}$$ -/
theorem sum_rootOfUnity_dotProduct_eq_ite {p r : ℕ} (hp : 2 ≤ p) (k₁ k₂ : Fin (p ^ r)) :
    (∑ i : Fin (p ^ r),
      rootOfUnity p (by omega)
        (∑ m : Fin r,
          (((littleEndianDigit p r (by omega) k₁ m).val : ZMod p) -
            ((littleEndianDigit p r (by omega) k₂ m).val : ZMod p)) *
          ((littleEndianDigit p r (by omega) i m).val : ZMod p))) =
      if k₁ = k₂ then ((p ^ r : ℕ) : ℂ) else 0 := by
  have hpPos : 0 < p := by omega
  by_cases heq : k₁ = k₂
  · subst heq
    rw [ite_eq_left rfl]
    simp
  · rw [ite_eq_right heq]
    let diffZ : Fin r → ℤ := fun m ↦
      ((littleEndianDigit p r hpPos k₁ m).val : ℤ) -
        ((littleEndianDigit p r hpPos k₂ m).val : ℤ)
    have hterm : ∀ i : Fin (p ^ r),
        rootOfUnity p hpPos
          (∑ m : Fin r,
            (((littleEndianDigit p r hpPos k₁ m).val : ZMod p) -
              ((littleEndianDigit p r hpPos k₂ m).val : ZMod p)) *
            ((littleEndianDigit p r hpPos i m).val : ZMod p)) =
        ∏ m : Fin r, rootOfUnity p hpPos
          ((diffZ m : ZMod p) * (((littleEndianDigit p r hpPos i m).val : ℕ) : ZMod p)) := by
      intro i
      rw [rootOfUnity_sum hpPos]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      congr 1
      simp only [diffZ]
      push_cast
      rfl
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
    have h1 :
        (∑ i : Fin (p ^ r),
          ∏ m : Fin r, rootOfUnity p hpPos
            ((diffZ m : ZMod p) * (((littleEndianDigit p r hpPos i m).val : ℕ) : ZMod p))) =
        ∑ x : Fin r → Fin p,
          ∏ m : Fin r, rootOfUnity p hpPos ((diffZ m : ZMod p) * ((x m).val : ZMod p)) :=
      Fintype.sum_equiv (littleEndianDigitEquiv p r hpPos) _ _ (fun _ ↦ rfl)
    have h2 :
        (∑ x : Fin r → Fin p,
          ∏ m : Fin r, rootOfUnity p hpPos ((diffZ m : ZMod p) * ((x m).val : ZMod p))) =
        ∏ m : Fin r, ∑ u : Fin p,
          rootOfUnity p hpPos ((diffZ m : ZMod p) * ((u.val : ℕ) : ZMod p)) :=
      (Fintype.prod_sum (fun (m : Fin r) (u : Fin p) ↦
        rootOfUnity p hpPos ((diffZ m : ZMod p) * ((u.val : ℕ) : ZMod p)))).symm
    rw [h1, h2]
    have hex : ∃ m₀ : Fin r,
        littleEndianDigit p r hpPos k₁ m₀ ≠ littleEndianDigit p r hpPos k₂ m₀ := by
      by_contra hAll
      push Not at hAll
      exact heq (eq_of_littleEndianDigit_eq hpPos hAll)
    rcases hex with ⟨m₀, hm₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
    have hdvd : ¬ ((p : ℤ) ∣ diffZ m₀) := by
      intro hd
      have h1lt : (littleEndianDigit p r hpPos k₁ m₀).val < p :=
        (littleEndianDigit p r hpPos k₁ m₀).isLt
      have h2lt : (littleEndianDigit p r hpPos k₂ m₀).val < p :=
        (littleEndianDigit p r hpPos k₂ m₀).isLt
      have hne : (littleEndianDigit p r hpPos k₁ m₀).val ≠
          (littleEndianDigit p r hpPos k₂ m₀).val :=
        fun hval ↦ hm₀ (Fin.ext hval)
      rcases hd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0
      simp only [diffZ] at hq
      omega
    exact sum_rootOfUnity_eq_zero hp hdvd

end LittleEndianDigits

/-! ### 3. Mixed-Radix Coordinates and Block-Modulated Correlation Identities -/

section MixedRadixAndBlocks

/-- Mixed-radix prefix stride $\prod_{j < m} P_j$ for $m \in \mathrm{Fin}\,l$. -/
def mixedRadixStride {l : ℕ} (P : Fin l → ℕ) (m : Fin l) : ℕ :=
  ∏ j : Fin m.val, P ⟨j.val, Nat.lt_trans j.isLt m.isLt⟩

/-- Definitional formula for `PaperLib.InformationTheory.mixedRadixStride`. -/
theorem mixedRadixStride_def {l : ℕ} (P : Fin l → ℕ) (m : Fin l) :
    mixedRadixStride P m = ∏ j : Fin m.val, P ⟨j.val, Nat.lt_trans j.isLt m.isLt⟩ := by
  rw [mixedRadixStride]

/-- Initial stride `PaperLib.InformationTheory.mixedRadixStride P 0 = 1`. -/
@[simp, grind =]
theorem mixedRadixStride_zero {l : ℕ} [NeZero l] (P : Fin l → ℕ) :
    mixedRadixStride P 0 = 1 := by
  simp [mixedRadixStride]

private lemma mixedRadixStride_castSucc {l : ℕ} (P : Fin (l + 1) → ℕ) (m : Fin l) :
    mixedRadixStride P m.castSucc = mixedRadixStride (fun k : Fin l ↦ P k.castSucc) m := by
  simp only [mixedRadixStride, Fin.val_castSucc]
  rfl

private lemma mixedRadixStride_last {l : ℕ} (P : Fin (l + 1) → ℕ) :
    mixedRadixStride P (Fin.last l) = ∏ k : Fin l, P k.castSucc := by
  simp only [mixedRadixStride, Fin.val_last]
  rfl

private lemma mixedRadixStride_pos {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m)
    (m : Fin l) : 0 < mixedRadixStride P m :=
  Finset.prod_pos fun _j _ ↦ hP _

private lemma mixedRadixStride_mul_dvd {l : ℕ} (P : Fin l → ℕ) (m : Fin l) :
    mixedRadixStride P m * P m ∣ ∏ k : Fin l, P k := by
  induction l with
  | zero => exact Fin.elim0 m
  | succ l ih =>
    induction m using Fin.lastCases with
    | last =>
      rw [mixedRadixStride_last, ← Fin.prod_univ_castSucc P]
    | cast m =>
      rw [mixedRadixStride_castSucc, Fin.prod_univ_castSucc P]
      exact dvd_mul_of_dvd_left (ih (fun k ↦ P k.castSucc) m) _

/-- Mixed-radix digit $\alpha_m := \lfloor \alpha / \prod_{j < m} P_j \rfloor \bmod P_m \in
\mathrm{Fin}\,(P_m)$ for $\alpha \in \mathrm{Fin}\,(\prod_{m = 0}^{l - 1} P_m)$. -/
def mixedRadixDigit {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m)
    (α : Fin (∏ m : Fin l, P m)) (m : Fin l) : Fin (P m) :=
  ⟨(α.val / mixedRadixStride P m) % P m, Nat.mod_lt _ (hP m)⟩

/-- Definitional formula for `PaperLib.InformationTheory.mixedRadixDigit`. -/
theorem mixedRadixDigit_def {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m)
    (α : Fin (∏ m : Fin l, P m)) (m : Fin l) :
    mixedRadixDigit P hP α m = ⟨(α.val / mixedRadixStride P m) % P m, Nat.mod_lt _ (hP m)⟩ := by
  rw [mixedRadixDigit]

/-- Underlying natural number value of `PaperLib.InformationTheory.mixedRadixDigit`. -/
@[simp, grind =]
theorem mixedRadixDigit_val {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m)
    (α : Fin (∏ m : Fin l, P m)) (m : Fin l) :
    (mixedRadixDigit P hP α m).val = (α.val / mixedRadixStride P m) % P m := by
  rw [mixedRadixDigit]

/-- Mixed-radix positional reconstruction
$\alpha = \sum_{m = 0}^{l - 1} \alpha_m \prod_{j < m} P_j$. -/
theorem sum_mixedRadixDigit_mul_stride {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m)
    (α : Fin (∏ m : Fin l, P m)) :
    ∑ m : Fin l, (mixedRadixDigit P hP α m).val * mixedRadixStride P m = α.val := by
  induction l with
  | zero =>
    have hα : α.val < 1 := by simpa using α.isLt
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    let P' : Fin l → ℕ := fun k ↦ P k.castSucc
    have hP' : ∀ k : Fin l, 0 < P' k := fun k ↦ hP k.castSucc
    let M : ℕ := ∏ k : Fin l, P' k
    have hMpos : 0 < M := Finset.prod_pos fun k _ ↦ hP' k
    have hprod : (∏ m : Fin (l + 1), P m) = M * P (Fin.last l) :=
      Fin.prod_univ_castSucc P
    let α' : Fin M := ⟨α.val % M, Nat.mod_lt _ hMpos⟩
    have hcast : ∀ m : Fin l,
        (mixedRadixDigit P hP α m.castSucc).val * mixedRadixStride P m.castSucc =
          (mixedRadixDigit P' hP' α' m).val * mixedRadixStride P' m := by
      intro m
      rw [mixedRadixDigit_val, mixedRadixDigit_val, mixedRadixStride_castSucc]
      obtain ⟨Q, hQ⟩ := mixedRadixStride_mul_dvd P' m
      have hD : 0 < mixedRadixStride P' m := mixedRadixStride_pos P' hP' m
      have hαeq : α.val =
          mixedRadixStride P' m * ((α.val / M) * Q * P' m) + α.val % M := by
        calc α.val = (α.val / M) * M + α.val % M := (Nat.div_add_mod' α.val M).symm
          _ = (α.val / M) * (mixedRadixStride P' m * P' m * Q) + α.val % M := by
            dsimp only [M]
            rw [hQ]
          _ = mixedRadixStride P' m * ((α.val / M) * Q * P' m) + α.val % M := by ring
      have hmod : (α.val / mixedRadixStride P' m) % P' m =
          ((α.val % M) / mixedRadixStride P' m) % P' m := by
        conv_lhs => rw [hαeq, Nat.mul_add_div hD, Nat.mul_add_mod_self_right]
      rw [hmod]
    have hlast : (mixedRadixDigit P hP α (Fin.last l)).val * mixedRadixStride P (Fin.last l) =
        (α.val / M) * M := by
      rw [mixedRadixDigit_val, mixedRadixStride_last]
      have hlt : α.val / M < P (Fin.last l) := by
        rw [Nat.div_lt_iff_lt_mul hMpos, mul_comm, ← hprod]
        exact α.isLt
      rw [Nat.mod_eq_of_lt hlt]
    rw [Finset.sum_congr rfl (fun m _ ↦ hcast m), ih P' hP' α', hlast]
    exact Nat.mod_add_div' α.val M

/-- Strict upper bound $\sum_{m = 0}^{l - 1} d_m \prod_{j < m} P_j < \prod_{m = 0}^{l - 1} P_m$
for any mixed-radix digit tuple $d \in \prod_m \mathrm{Fin}\,(P_m)$. -/
theorem sum_mul_mixedRadixStride_lt_prod {l : ℕ} (P : Fin l → ℕ)
    (d : (m : Fin l) → Fin (P m)) :
    ∑ m : Fin l, (d m).val * mixedRadixStride P m < ∏ m : Fin l, P m := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc P]
    let P' : Fin l → ℕ := fun k ↦ P k.castSucc
    let M : ℕ := ∏ k : Fin l, P' k
    have hhead :
        (∑ m : Fin l, (d m.castSucc).val * mixedRadixStride P m.castSucc) =
          ∑ m : Fin l, (d m.castSucc).val * mixedRadixStride P' m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mixedRadixStride_castSucc]
    have htail : (d (Fin.last l)).val * mixedRadixStride P (Fin.last l) =
        (d (Fin.last l)).val * M := by
      rw [mixedRadixStride_last]
    rw [hhead, htail]
    have hih := ih P' (fun m ↦ d m.castSucc)
    have hlast : (d (Fin.last l)).val < P (Fin.last l) := (d (Fin.last l)).isLt
    calc (∑ m : Fin l, (d m.castSucc).val * mixedRadixStride P' m) + (d (Fin.last l)).val * M
        < M + (d (Fin.last l)).val * M := Nat.add_lt_add_right hih _
      _ = ((d (Fin.last l)).val + 1) * M := by ring
      _ ≤ P (Fin.last l) * M := Nat.mul_le_mul_right M hlast
      _ = M * P (Fin.last l) := Nat.mul_comm _ _

/-- Mixed-radix bijection
`Fin (∏ m : Fin l, P m) ≃ ((m : Fin l) → Fin (P m))`. -/
def mixedRadixEquiv {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m) :
    Fin (∏ m : Fin l, P m) ≃ ((m : Fin l) → Fin (P m)) where
  toFun := mixedRadixDigit P hP
  invFun d := ⟨∑ m : Fin l, (d m).val * mixedRadixStride P m, sum_mul_mixedRadixStride_lt_prod P d⟩
  left_inv α := Fin.ext (sum_mixedRadixDigit_mul_stride P hP α)
  right_inv d := by
    induction l with
    | zero =>
      ext m
      exact Fin.elim0 m
    | succ l ih =>
      let P' : Fin l → ℕ := fun k ↦ P k.castSucc
      have hP' : ∀ k : Fin l, 0 < P' k := fun k ↦ hP k.castSucc
      let M : ℕ := ∏ k : Fin l, P' k
      have hMpos : 0 < M := Finset.prod_pos fun k _ ↦ hP' k
      let Q : ℕ := ∑ m : Fin l, (d m.castSucc).val * mixedRadixStride P' m
      have hQlt : Q < M := sum_mul_mixedRadixStride_lt_prod P' (fun m ↦ d m.castSucc)
      let r : ℕ := (d (Fin.last l)).val
      have hr : r < P (Fin.last l) := (d (Fin.last l)).isLt
      have hN : (∑ m : Fin (l + 1), (d m).val * mixedRadixStride P m) = Q + r * M := by
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ m : Fin l, (d m.castSucc).val * mixedRadixStride P m.castSucc) = Q := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mixedRadixStride_castSucc]
        have h2 : (d (Fin.last l)).val * mixedRadixStride P (Fin.last l) = r * M := by
          rw [mixedRadixStride_last]
        rw [h1, h2]
      ext m
      induction m using Fin.lastCases with
      | last =>
        simp only [mixedRadixDigit_val, hN, mixedRadixStride_last]
        have hdiv : (Q + r * M) / M = r := by
          rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hQlt, zero_add]
        rw [hdiv, Nat.mod_eq_of_lt hr]
      | cast m =>
        have hih := congrArg (fun f ↦ (f m).val) (ih P' hP' (fun k ↦ d k.castSucc))
        simp only [mixedRadixDigit_val] at hih ⊢
        rw [hN, mixedRadixStride_castSucc]
        obtain ⟨K, hK⟩ := mixedRadixStride_mul_dvd P' m
        have hD : 0 < mixedRadixStride P' m := mixedRadixStride_pos P' hP' m
        have hM_eq : M = mixedRadixStride P' m * P' m * K := hK
        have hNeq : Q + r * M =
            mixedRadixStride P' m * (r * K * P' m) + Q := by
          rw [hM_eq]
          ring
        rw [hNeq, Nat.mul_add_div hD, Nat.mul_add_mod_self_right]
        exact hih

/-- Forward evaluation of `PaperLib.InformationTheory.mixedRadixEquiv`. -/
@[simp, grind =]
theorem mixedRadixEquiv_apply {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m)
    (α : Fin (∏ m : Fin l, P m)) :
    mixedRadixEquiv P hP α = mixedRadixDigit P hP α := by
  rw [mixedRadixEquiv]
  rfl

/-- Underlying natural number of `(PaperLib.InformationTheory.mixedRadixEquiv P hP).symm d`. -/
@[simp, grind =]
theorem mixedRadixEquiv_symm_val {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m)
    (d : (m : Fin l) → Fin (P m)) :
    ((mixedRadixEquiv P hP).symm d).val =
      ∑ m : Fin l, (d m).val * mixedRadixStride P m := by
  rw [mixedRadixEquiv]
  rfl

/-- Injectivity of mixed-radix digit extraction on `Fin (∏ m : Fin l, P m)`. -/
theorem eq_of_mixedRadixDigit_eq {l : ℕ} (P : Fin l → ℕ) (hP : ∀ m : Fin l, 0 < P m)
    {α β : Fin (∏ m : Fin l, P m)}
    (h : ∀ m : Fin l, mixedRadixDigit P hP α m = mixedRadixDigit P hP β m) : α = β :=
  (mixedRadixEquiv P hP).injective (funext h)

private lemma sum_prod_piFin {l : ℕ} (P : Fin l → ℕ) (f : (m : Fin l) → Fin (P m) → ℂ) :
    (∑ d : (m : Fin l) → Fin (P m), ∏ m : Fin l, f m (d m)) =
      ∏ m : Fin l, ∑ u : Fin (P m), f m u := by
  induction l with
  | zero => simp
  | succ l ih =>
    let eqv : ((m : Fin (l + 1)) → Fin (P m)) ≃
        ((m : Fin l) → Fin (P m.castSucc)) × Fin (P (Fin.last l)) :=
      { toFun := fun d ↦ (fun m ↦ d m.castSucc, d (Fin.last l))
        invFun := fun p m ↦ Fin.lastCases p.2 (fun k ↦ p.1 k) m
        left_inv := fun d ↦ by
          ext m
          induction m using Fin.lastCases <;> simp
        right_inv := fun ⟨d', u⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
    rw [Fintype.sum_equiv eqv _
      (fun p ↦ (∏ m : Fin l, f m.castSucc (p.1 m)) * f (Fin.last l) p.2)
      (fun d ↦ Fin.prod_univ_castSucc (fun m ↦ f m (d m)))]
    rw [Fintype.sum_prod_type, Fin.prod_univ_castSucc (fun m ↦ ∑ u : Fin (P m), f m u)]
    rw [← ih (fun m ↦ P m.castSucc) (fun m u ↦ f m.castSucc u)]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]

/-- Mixed-radix product character sum orthogonality: for any $P : \mathrm{Fin}\,l \to \mathbb{N}$
with $P_m \ge 1$ and any $\mathbf{c}_1, \mathbf{c}_2 \in \prod_{m = 0}^{l - 1} \mathrm{Fin}\,(P_m)$,
$$\sum_{\alpha = 0}^{\prod_m P_m - 1} \prod_{m = 0}^{l - 1}
\zeta_{P_m}^{(c_{1, m} - c_{2, m}) \alpha_m} =
\begin{cases} \prod_{m = 0}^{l - 1} P_m, & \mathbf{c}_1 = \mathbf{c}_2, \\
0, & \mathbf{c}_1 \neq \mathbf{c}_2. \end{cases}$$ -/
theorem sum_prod_rootOfUnity_mixedRadix_eq_ite {l : ℕ} (P : Fin l → ℕ)
    (hP : ∀ m : Fin l, 0 < P m) (c₁ c₂ : (m : Fin l) → Fin (P m)) :
    (∑ α : Fin (∏ m : Fin l, P m),
      ∏ m : Fin l,
        rootOfUnity (P m) (hP m)
          ((((c₁ m).val : ZMod (P m)) - ((c₂ m).val : ZMod (P m))) *
            ((mixedRadixDigit P hP α m).val : ZMod (P m)))) =
      if c₁ = c₂ then ((∏ m : Fin l, P m : ℕ) : ℂ) else 0 := by
  by_cases heq : c₁ = c₂
  · subst heq
    rw [ite_eq_left rfl]
    simp
  · rw [ite_eq_right heq]
    have h1 :
        (∑ α : Fin (∏ m : Fin l, P m),
          ∏ m : Fin l,
            rootOfUnity (P m) (hP m)
              ((((c₁ m).val : ZMod (P m)) - ((c₂ m).val : ZMod (P m))) *
                ((mixedRadixDigit P hP α m).val : ZMod (P m)))) =
        ∑ d : (m : Fin l) → Fin (P m),
          ∏ m : Fin l,
            rootOfUnity (P m) (hP m)
              ((((c₁ m).val : ZMod (P m)) - ((c₂ m).val : ZMod (P m))) *
                ((d m).val : ZMod (P m))) :=
      Fintype.sum_equiv (mixedRadixEquiv P hP) _ _ (fun _ ↦ rfl)
    have h2 :
        (∑ d : (m : Fin l) → Fin (P m),
          ∏ m : Fin l,
            rootOfUnity (P m) (hP m)
              ((((c₁ m).val : ZMod (P m)) - ((c₂ m).val : ZMod (P m))) *
                ((d m).val : ZMod (P m)))) =
        ∏ m : Fin l, ∑ u : Fin (P m),
          rootOfUnity (P m) (hP m)
            ((((c₁ m).val : ZMod (P m)) - ((c₂ m).val : ZMod (P m))) *
              ((u.val : ℕ) : ZMod (P m))) :=
      sum_prod_piFin P fun m u ↦
        rootOfUnity (P m) (hP m)
          ((((c₁ m).val : ZMod (P m)) - ((c₂ m).val : ZMod (P m))) *
            ((u.val : ℕ) : ZMod (P m)))
    rw [h1, h2]
    have hex : ∃ m₀ : Fin l, c₁ m₀ ≠ c₂ m₀ := by
      by_contra hAll
      push Not at hAll
      exact heq (funext hAll)
    rcases hex with ⟨m₀, hm₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
    have hp2 : 2 ≤ P m₀ := by
      have h1lt := (c₁ m₀).isLt
      have h2lt := (c₂ m₀).isLt
      have hne : (c₁ m₀).val ≠ (c₂ m₀).val := fun hval ↦ hm₀ (Fin.ext hval)
      omega
    let diffZ : ℤ := ((c₁ m₀).val : ℤ) - ((c₂ m₀).val : ℤ)
    have hdvd : ¬ ((P m₀ : ℤ) ∣ diffZ) := by
      intro hd
      have h1lt := (c₁ m₀).isLt
      have h2lt := (c₂ m₀).isLt
      have hne : (c₁ m₀).val ≠ (c₂ m₀).val := fun hval ↦ hm₀ (Fin.ext hval)
      rcases hd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0
      simp only [diffZ] at hq
      omega
    have hcast :
        (∑ u : Fin (P m₀),
          rootOfUnity (P m₀) (hP m₀)
            ((((c₁ m₀).val : ZMod (P m₀)) - ((c₂ m₀).val : ZMod (P m₀))) *
              ((u.val : ℕ) : ZMod (P m₀)))) =
        ∑ u : Fin (P m₀),
          rootOfUnity (P m₀) (by omega) ((diffZ : ZMod (P m₀)) * ((u.val : ℕ) : ZMod (P m₀))) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      simp only [diffZ]
      push_cast
      rfl
    rw [hcast]
    exact sum_rootOfUnity_eq_zero hp2 hdvd

/-- Block-modulated sequence $(Y)_{\alpha q + i} := x_i w_\alpha$ of length $n q$ built from a
base sequence $\mathbf{x} \in \mathbb{C}^q$ ($q \ge 1$) and block weights
$\mathbf{w} \in \mathbb{C}^n$. -/
def blockModSeq {q n : ℕ} (hq : 0 < q) (x : Fin q → ℂ) (w : Fin n → ℂ) : Fin (n * q) → ℂ :=
  fun i' ↦
    x ⟨i'.val % q, Nat.mod_lt _ hq⟩ *
      w ⟨i'.val / q, (Nat.div_lt_iff_lt_mul hq).mpr i'.isLt⟩

/-- Definitional formula for `PaperLib.InformationTheory.blockModSeq`. -/
theorem blockModSeq_def {q n : ℕ} (hq : 0 < q) (x : Fin q → ℂ) (w : Fin n → ℂ) :
    blockModSeq hq x w = fun i' ↦
      x ⟨i'.val % q, Nat.mod_lt _ hq⟩ *
        w ⟨i'.val / q, (Nat.div_lt_iff_lt_mul hq).mpr i'.isLt⟩ := by
  funext i'
  rw [blockModSeq]

/-- Evaluation of `PaperLib.InformationTheory.blockModSeq`. -/
@[simp, grind =]
theorem blockModSeq_apply {q n : ℕ} (hq : 0 < q) (x : Fin q → ℂ) (w : Fin n → ℂ)
    (i' : Fin (n * q)) :
    blockModSeq hq x w i' =
      x ⟨i'.val % q, Nat.mod_lt _ hq⟩ *
        w ⟨i'.val / q, (Nat.div_lt_iff_lt_mul hq).mpr i'.isLt⟩ := by
  rw [blockModSeq]

private lemma mul_add_div_eq {a b q : ℕ} (hq : 0 < q) (hb : b < q) : (a * q + b) / q = a := by
  rw [mul_comm a q, Nat.mul_add_div hq, Nat.div_eq_of_lt hb, add_zero]

private lemma mul_add_mod_eq {a b q : ℕ} (hb : b < q) : (a * q + b) % q = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

private lemma blockModSeq_eq_of_mul_add {q n : ℕ} (hq : 0 < q) (x : Fin q → ℂ) (w : Fin n → ℂ)
    (k : Fin (n * q)) (α : Fin n) (i : Fin q) (hk : k.val = α.val * q + i.val) :
    blockModSeq hq x w k = x i * w α := by
  have h1 : (⟨k.val % q, Nat.mod_lt _ hq⟩ : Fin q) = i :=
    Fin.ext (by dsimp only; rw [hk, mul_add_mod_eq i.isLt])
  have h2 : (⟨k.val / q, (Nat.div_lt_iff_lt_mul hq).mpr k.isLt⟩ : Fin n) = α :=
    Fin.ext (by dsimp only; rw [hk, mul_add_div_eq hq i.isLt])
  rw [blockModSeq_apply, h1, h2]

/-- Evaluation of `PaperLib.InformationTheory.blockModSeq` at index $\alpha q + i$. -/
theorem blockModSeq_mul_add {q n : ℕ} (hq : 0 < q) (x : Fin q → ℂ) (w : Fin n → ℂ)
    (α : Fin n) (i : Fin q) (h : α.val * q + i.val < n * q) :
    blockModSeq hq x w ⟨α.val * q + i.val, h⟩ = x i * w α :=
  blockModSeq_eq_of_mul_add hq x w _ α i rfl

private lemma mod_add_eq_ite {a b q : ℕ} (ha : a < q) (hb : b < q) :
    (a + b) % q = if a + b < q then a + b else a + b - q := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)]

private lemma sum_fin_mul_eq_sum_prod {q n : ℕ} (hq : 0 < q) (f : Fin (n * q) → ℂ) :
    (∑ i' : Fin (n * q), f i') =
      ∑ α : Fin n, ∑ i : Fin q,
        f ⟨α.val * q + i.val, by nlinarith [α.isLt, i.isLt]⟩ := by
  rw [← Fintype.sum_prod_type
    (fun p : Fin n × Fin q ↦ f ⟨p.1.val * q + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)]
  refine Finset.sum_bij'
    (fun (i' : Fin (n * q)) _ ↦
      (⟨i'.val / q, (Nat.div_lt_iff_lt_mul hq).mpr i'.isLt⟩, ⟨i'.val % q, Nat.mod_lt _ hq⟩))
    (fun (p : Fin n × Fin q) _ ↦ ⟨p.1.val * q + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun i' _ ↦ Fin.ext (Nat.div_add_mod' i'.val q))
    (fun p _ ↦ Prod.ext (Fin.ext (mul_add_div_eq hq p.2.isLt)) (Fin.ext (mul_add_mod_eq p.2.isLt)))
    (fun i' _ ↦ congrArg f (Fin.ext (Nat.div_add_mod' i'.val q).symm))

/-- Zero-lag aperiodic cross-correlation factorization for block-modulated sequences:
$$\mathcal{C}_{Y_1, Y_2}(0) = \mathcal{C}_{x_1, x_2}(0) \sum_{\alpha = 0}^{n - 1}
w_{1, \alpha} \overline{w_{2, \alpha}}.$$ -/
theorem aperiodicCrossCorr_blockModSeq_zero {q n : ℕ} (hq : 0 < q)
    (x₁ x₂ : Fin q → ℂ) (w₁ w₂ : Fin n → ℂ) :
    aperiodicCrossCorr (blockModSeq hq x₁ w₁) (blockModSeq hq x₂ w₂) 0 =
      aperiodicCrossCorr x₁ x₂ 0 * ∑ α : Fin n, w₁ α * star (w₂ α) := by
  rw [aperiodicCrossCorr_zero, aperiodicCrossCorr_zero, sum_fin_mul_eq_sum_prod hq]
  simp_rw [blockModSeq_mul_add]
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [star_mul]
  ring

private lemma blockModSeq_neg_gt_split_inner {q n d : ℕ} (hq : 0 < q) (hd_lt : d < q)
    (x₁ x₂ : Fin q → ℂ) (w₁ w₂ : Fin n → ℂ) (α : Fin n) :
    (∑ i : Fin q,
      if h : (α.val * q + i.val) + d < n * q then
        blockModSeq hq x₁ w₁ ⟨α.val * q + i.val, by nlinarith [α.isLt, i.isLt]⟩ *
          star (blockModSeq hq x₂ w₂ ⟨(α.val * q + i.val) + d, h⟩)
      else 0) =
    (∑ i : Fin q,
      if h : i.val + d < q then
        (x₁ i * star (x₂ ⟨i.val + d, h⟩)) * (w₁ α * star (w₂ α))
      else 0) +
    (∑ i : Fin q,
      if q ≤ i.val + d then
        if hα : α.val + 1 < n then
          (x₁ i * star (x₂ ⟨i.val + d - q, by have hi := i.isLt; omega⟩)) *
            (w₁ α * star (w₂ ⟨α.val + 1, hα⟩))
        else 0
      else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hid : i.val + d < q
  · have hnotq : ¬ (q ≤ i.val + d) := not_le.mpr hid
    have hlt_nq : (α.val * q + i.val) + d < n * q := by nlinarith [α.isLt]
    simp only [hlt_nq, hid, hnotq, ↓reduceDIte, ↓reduceIte, add_zero]
    rw [blockModSeq_eq_of_mul_add hq x₁ w₁ _ α i rfl,
      blockModSeq_eq_of_mul_add hq x₂ w₂ ⟨(α.val * q + i.val) + d, hlt_nq⟩
        α ⟨i.val + d, hid⟩ (by dsimp only; ring),
      star_mul]
    ring
  · have hqle : q ≤ i.val + d := le_of_not_gt hid
    simp only [hid, hqle, ↓reduceDIte, ↓reduceIte, zero_add]
    by_cases hα : α.val + 1 < n
    · have hlt_nq : (α.val * q + i.val) + d < n * q := by nlinarith [i.isLt]
      have hiq : i.val + d - q < q := by have hi := i.isLt; omega
      simp only [hlt_nq, hα, ↓reduceDIte]
      rw [blockModSeq_eq_of_mul_add hq x₁ w₁ _ α i rfl,
        blockModSeq_eq_of_mul_add hq x₂ w₂ ⟨(α.val * q + i.val) + d, hlt_nq⟩
          ⟨α.val + 1, hα⟩ ⟨i.val + d - q, hiq⟩ (by
            dsimp only
            calc (α.val * q + i.val) + d = α.val * q + q + (i.val + d - q) := by omega
              _ = (α.val + 1) * q + (i.val + d - q) := by ring),
        star_mul]
      ring
    · have hnot_nq : ¬ ((α.val * q + i.val) + d < n * q) := by
        have h1 : n ≤ α.val + 1 := le_of_not_gt hα
        nlinarith
      simp only [hnot_nq, hα, ↓reduceDIte]

private lemma blockModSeq_neg_gt_shift_bij {q m d : ℕ} (hq : 0 < q) (hd_pos : 0 < d) (hd_lt : d < q)
    (x₁ x₂ : Fin q → ℂ) (w₁ w₂ : Fin (m + 1) → ℂ) :
    (∑ i : Fin q, ∑ α : Fin m,
      if q ≤ i.val + d then
        if hα : α.castSucc.val + 1 < m + 1 then
          (x₁ i * star (x₂ ⟨i.val + d - q, by have hi := i.isLt; omega⟩)) *
            (w₁ α.castSucc * star (w₂ ⟨α.castSucc.val + 1, hα⟩))
        else 0
      else 0) =
    ∑ j : Fin q, ∑ α : Fin m,
      (if h : j.val + (q - d) < q then x₁ ⟨j.val + (q - d), h⟩ * star (x₂ j) else 0) *
        (w₁ α.castSucc * star (w₂ α.succ)) := by
  refine Finset.sum_bij'
    (fun (i : Fin q) _ ↦ ⟨(i.val + d) % q, Nat.mod_lt _ hq⟩)
    (fun (j : Fin q) _ ↦ ⟨(j.val + (q - d)) % q, Nat.mod_lt _ hq⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ by
      ext
      dsimp only
      rw [mod_add_eq_ite i.isLt hd_lt]
      split_ifs with h
      · rw [mod_add_eq_ite h (by omega)]
        split_ifs <;> omega
      · have hi := i.isLt
        rw [mod_add_eq_ite (by omega) (by omega)]
        split_ifs <;> omega)
    (fun j _ ↦ by
      ext
      dsimp only
      rw [mod_add_eq_ite j.isLt (by omega)]
      split_ifs with h
      · rw [mod_add_eq_ite h hd_lt]
        split_ifs <;> omega
      · have hj := j.isLt
        rw [mod_add_eq_ite (by omega) hd_lt]
        split_ifs <;> omega)
    (fun i _ ↦ by
      dsimp only
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hα : α.castSucc.val + 1 < m + 1 := by simp only [Fin.val_castSucc]; omega
      by_cases hqle : q ≤ i.val + d
      · have hi := i.isLt
        have hjmod : (i.val + d) % q = i.val + d - q := by
          rw [mod_add_eq_ite i.isLt hd_lt, ite_eq_right (not_lt.mpr hqle)]
        have hjlt : (i.val + d - q) + (q - d) < q := by omega
        simp_rw [hjmod]
        simp only [hqle, hα, hjlt, ↓reduceIte, ↓reduceDIte]
        have hi_eq : (⟨(i.val + d - q) + (q - d), hjlt⟩ : Fin q) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hi_eq]
        rfl
      · have hid' : i.val + d < q := lt_of_not_ge hqle
        have hjmod : (i.val + d) % q = i.val + d := by
          rw [mod_add_eq_ite i.isLt hd_lt, ite_eq_left hid']
        have hnotj : ¬ ((i.val + d) + (q - d) < q) := by omega
        simp_rw [hjmod]
        simp only [hqle, hnotj, ↓reduceIte, ↓reduceDIte, zero_mul])

/-- Sub-block negative-lag aperiodic cross-correlation identity for block-modulated sequences:
for $-q < \tau < 0$,
$$\mathcal{C}_{Y_1, Y_2}(\tau) =
\mathcal{C}_{x_1, x_2}(\tau) \sum_{\alpha = 0}^{n - 1} w_{1, \alpha} \overline{w_{2, \alpha}}
+ \mathcal{C}_{x_1, x_2}(\tau + q) \sum_{\alpha = 0}^{n - 2}
w_{1, \alpha} \overline{w_{2, \alpha + 1}}.$$ -/
theorem aperiodicCrossCorr_blockModSeq_of_neg_gt {q n : ℕ} (hq : 0 < q)
    (x₁ x₂ : Fin q → ℂ) (w₁ w₂ : Fin n → ℂ) {τ : ℤ} (hneg : τ < 0) (hgt : -(q : ℤ) < τ) :
    aperiodicCrossCorr (blockModSeq hq x₁ w₁) (blockModSeq hq x₂ w₂) τ =
      aperiodicCrossCorr x₁ x₂ τ * (∑ α : Fin n, w₁ α * star (w₂ α)) +
        aperiodicCrossCorr x₁ x₂ (τ + (q : ℤ)) *
          (∑ α : Fin (n - 1),
            w₁ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩ *
              star (w₂ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩)) := by
  let d : ℕ := τ.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr (ne_of_lt hneg)
  have hd_lt : d < q := by omega
  have hpos_shift : 0 ≤ τ + (q : ℤ) := by omega
  have hnat_shift : (τ + (q : ℤ)).natAbs = q - d := by omega
  rw [aperiodicCrossCorr_of_neg _ _ hneg, aperiodicCrossCorr_of_neg _ _ hneg,
    aperiodicCrossCorr_of_nonneg _ _ hpos_shift]
  simp_rw [hnat_shift]
  change (∑ k' : Fin (n * q),
      if h : k'.val + d < n * q then
        blockModSeq hq x₁ w₁ k' * star (blockModSeq hq x₂ w₂ ⟨k'.val + d, h⟩)
      else 0) = _
  rw [sum_fin_mul_eq_sum_prod hq]
  simp_rw [blockModSeq_neg_gt_split_inner hq hd_lt x₁ x₂ w₁ w₂, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hid : i.val + d < q
    · have hid' : i.val + τ.natAbs < q := hid
      simp only [hid', hid, ↓reduceDIte, ← Finset.mul_sum]
      rfl
    · have hid' : ¬ (i.val + τ.natAbs < q) := hid
      simp only [hid', hid, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
  · cases n with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have hlast0 :
          (∑ i : Fin q,
            if q ≤ i.val + d then
              if hα : (Fin.last m).val + 1 < m + 1 then
                (x₁ i * star (x₂ ⟨i.val + d - q, by have hi := i.isLt; omega⟩)) *
                  (w₁ (Fin.last m) * star (w₂ ⟨(Fin.last m).val + 1, hα⟩))
              else 0
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with _ h2 <;> [exfalso; rfl; rfl]
        simp at h2
      rw [hlast0, add_zero]
      have hsub :
          (∑ α : Fin (m + 1 - 1),
            w₁ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩ *
              star (w₂ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩)) =
          ∑ α : Fin m, w₁ α.castSucc * star (w₂ α.succ) :=
        Fintype.sum_equiv (finCongr (by omega : m + 1 - 1 = m)) _ _ (fun _ ↦ rfl)
      rw [hsub, Finset.sum_comm, Finset.sum_mul, blockModSeq_neg_gt_shift_bij hq hd_pos hd_lt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]

/-- Sub-block positive-lag aperiodic cross-correlation identity for block-modulated sequences:
for $0 < \tau < q$,
$$\mathcal{C}_{Y_1, Y_2}(\tau) =
\mathcal{C}_{x_1, x_2}(\tau) \sum_{\alpha = 0}^{n - 1} w_{1, \alpha} \overline{w_{2, \alpha}}
+ \mathcal{C}_{x_1, x_2}(\tau - q) \sum_{\alpha = 0}^{n - 2}
w_{1, \alpha + 1} \overline{w_{2, \alpha}}.$$ -/
theorem aperiodicCrossCorr_blockModSeq_of_pos_lt {q n : ℕ} (hq : 0 < q)
    (x₁ x₂ : Fin q → ℂ) (w₁ w₂ : Fin n → ℂ) {τ : ℤ} (hpos : 0 < τ) (hlt : τ < (q : ℤ)) :
    aperiodicCrossCorr (blockModSeq hq x₁ w₁) (blockModSeq hq x₂ w₂) τ =
      aperiodicCrossCorr x₁ x₂ τ * (∑ α : Fin n, w₁ α * star (w₂ α)) +
        aperiodicCrossCorr x₁ x₂ (τ - (q : ℤ)) *
          (∑ α : Fin (n - 1),
            w₁ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩ *
              star (w₂ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩)) := by
  have hsym : aperiodicCrossCorr (blockModSeq hq x₁ w₁) (blockModSeq hq x₂ w₂) τ =
      star (aperiodicCrossCorr (blockModSeq hq x₂ w₂) (blockModSeq hq x₁ w₁) (-τ)) := by
    have h := aperiodicCrossCorr_neg (blockModSeq hq x₁ w₁) (blockModSeq hq x₂ w₂) (-τ)
    rwa [neg_neg] at h
  rw [hsym, aperiodicCrossCorr_blockModSeq_of_neg_gt hq x₂ x₁ w₂ w₁ (by omega) (by omega)]
  change starRingEnd ℂ _ = _
  rw [map_add, map_mul, map_mul, map_sum, map_sum]
  have h1 : starRingEnd ℂ (aperiodicCrossCorr x₂ x₁ (-τ)) = aperiodicCrossCorr x₁ x₂ τ := by
    change star (aperiodicCrossCorr x₂ x₁ (-τ)) = _
    rw [← aperiodicCrossCorr_neg, neg_neg]
  have h2 : starRingEnd ℂ (aperiodicCrossCorr x₂ x₁ (-τ + (q : ℤ))) =
      aperiodicCrossCorr x₁ x₂ (τ - (q : ℤ)) := by
    change star (aperiodicCrossCorr x₂ x₁ (-τ + (q : ℤ))) = _
    rw [← aperiodicCrossCorr_neg]
    congr 1
    omega
  have hw1 : (∑ α : Fin n, starRingEnd ℂ (w₂ α * star (w₁ α))) =
      ∑ α : Fin n, w₁ α * star (w₂ α) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change star (w₂ α * star (w₁ α)) = w₁ α * star (w₂ α)
    rw [star_mul, star_star, mul_comm]
  have hw2 :
      (∑ α : Fin (n - 1),
        starRingEnd ℂ
          (w₂ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩ *
            star (w₁ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩))) =
      ∑ α : Fin (n - 1),
        w₁ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩ *
          star (w₂ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change star (w₂ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩ *
        star (w₁ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩)) =
      w₁ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩ *
        star (w₂ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩)
    rw [star_mul, star_star, mul_comm]
  rw [h1, h2, hw1, hw2]

/-- Block-boundary negative-lag aperiodic cross-correlation identity at $\tau = -q$:
$$\mathcal{C}_{Y_1, Y_2}(-q) = \mathcal{C}_{x_1, x_2}(0) \sum_{\alpha = 0}^{n - 2}
w_{1, \alpha} \overline{w_{2, \alpha + 1}}.$$ -/
theorem aperiodicCrossCorr_blockModSeq_neg_eq {q n : ℕ} (hq : 0 < q)
    (x₁ x₂ : Fin q → ℂ) (w₁ w₂ : Fin n → ℂ) :
    aperiodicCrossCorr (blockModSeq hq x₁ w₁) (blockModSeq hq x₂ w₂) (-(q : ℤ)) =
      aperiodicCrossCorr x₁ x₂ 0 *
        (∑ α : Fin (n - 1),
          w₁ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩ *
            star (w₂ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩)) := by
  have hneg : -(q : ℤ) < 0 := by omega
  have hnat : (-(q : ℤ)).natAbs = q := by omega
  rw [aperiodicCrossCorr_of_neg _ _ hneg, aperiodicCrossCorr_zero]
  simp_rw [hnat]
  change (∑ k' : Fin (n * q),
      if h : k'.val + q < n * q then
        blockModSeq hq x₁ w₁ k' * star (blockModSeq hq x₂ w₂ ⟨k'.val + q, h⟩)
      else 0) = _
  rw [sum_fin_mul_eq_sum_prod hq]
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have hlast0 :
        (∑ i : Fin q,
          if h : ((Fin.last m).val * q + i.val) + q < (m + 1) * q then
            blockModSeq hq x₁ w₁ ⟨(Fin.last m).val * q + i.val, by
              have hi := i.isLt
              simp only [Fin.val_last]
              nlinarith⟩ *
              star (blockModSeq hq x₂ w₂ ⟨((Fin.last m).val * q + i.val) + q, h⟩)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : ¬ (((Fin.last m).val * q + i.val) + q < (m + 1) * q) := by
        simp only [Fin.val_last]
        nlinarith
      simp only [hnot, ↓reduceDIte]
    rw [hlast0, add_zero]
    have hsub :
        (∑ α : Fin (m + 1 - 1),
          w₁ ⟨α.val, Nat.lt_of_lt_pred α.isLt⟩ *
            star (w₂ ⟨α.val + 1, Nat.add_lt_of_lt_sub α.isLt⟩)) =
        ∑ α : Fin m, w₁ α.castSucc * star (w₂ α.succ) :=
      Fintype.sum_equiv (finCongr (by omega : m + 1 - 1 = m)) _ _ (fun _ ↦ rfl)
    rw [hsub]
    have hbody :
        (∑ α : Fin m, ∑ i : Fin q,
          if h : (α.castSucc.val * q + i.val) + q < (m + 1) * q then
            blockModSeq hq x₁ w₁ ⟨α.castSucc.val * q + i.val, by
              nlinarith [α.castSucc.isLt, i.isLt]⟩ *
              star (blockModSeq hq x₂ w₂ ⟨(α.castSucc.val * q + i.val) + q, h⟩)
          else 0) =
        ∑ α : Fin m, ∑ i : Fin q,
          (x₁ i * star (x₂ i)) * (w₁ α.castSucc * star (w₂ α.succ)) := by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : (α.castSucc.val * q + i.val) + q < (m + 1) * q := by
        have h1 : α.val < m := α.isLt
        have h2 : i.val < q := i.isLt
        simp only [Fin.val_castSucc]
        nlinarith
      simp only [hlt, ↓reduceDIte]
      rw [blockModSeq_eq_of_mul_add hq x₁ w₁ _ α.castSucc i rfl,
        blockModSeq_eq_of_mul_add hq x₂ w₂ ⟨(α.castSucc.val * q + i.val) + q, hlt⟩
          α.succ i (by dsimp only; simp only [Fin.val_castSucc, Fin.val_succ]; ring),
        star_mul]
      ring
    rw [hbody, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]

end MixedRadixAndBlocks

end PaperLib.InformationTheory
