module

public import PaperLib.Analysis.Polynomial.RestrictedZeros.Defs

/-!
# Borwein's and Boole's Rational Identities and Komarov's Interval Sublevel Bound

Exact Lebesgue measure identities on $\mathbb{R}$ for sublevel and superlevel sets of real rational
functions with simple real poles and positive residues, together with M. A. Komarov's sharp
weighted logarithmic-derivative sublevel bound on $[-1, 1]$ for polynomials in $\Pi_n$
(`Polynomial.unitIntervalZeroClass n`):

- **Borwein's identity**: for $b_1 < \dots < b_m$, $w_j > 0$, $c \in \mathbb{R}$, and $u \le v$,
  $\mathrm{volume}\{x \in \mathbb{R} \setminus \{b_j\} :
  u \le x + c - \sum_j w_j / (x - b_j) \le v\} = v - u$.
- **Boole's identity**: for $t > 0$, both $\{\sum_j w_j / (x - b_j) \ge t\}$ and
  $\{\sum_j w_j / (x - b_j) \le -t\}$ off $\{b_j\}$ have measure $(\sum_j w_j) / t$, and
  $\{|\sum_j w_j / (x - b_j)| \ge t\}$ has measure $2 (\sum_j w_j) / t$.
- **Komarov's unit-interval sublevel bound**: for $n \ge 1$, $P \in \Pi_n$, and $\alpha > 0$,
  $\{x \in [-1, 1] : (1 - x^2) \|P'(x)\| \le \alpha n \|P(x)\|\}$ has measure at most $2 \alpha$,
  attained by $P(X) = X^2 - 1 \in \Pi_2$ for all $\alpha \in (0, 1]$.

## Main declarations

- `MeasureTheory.volume_linear_sub_sum_poles_mem_Icc`,
  `MeasureTheory.volume_abs_linear_sub_sum_poles_le`.
- `MeasureTheory.volume_sum_poles_ge`, `MeasureTheory.volume_sum_poles_le_neg`,
  `MeasureTheory.volume_abs_sum_poles_ge`.
- `Polynomial.volume_Icc_one_sub_sq_mul_norm_derivative_le`,
  `Polynomial.volume_Icc_ne_zero_one_sub_sq_mul_norm_logDeriv_le`,
  `Polynomial.volume_Icc_one_sub_sq_mul_norm_logDeriv_le`.
- `Polynomial.X_sq_sub_one_mem_unitIntervalZeroClass`,
  `Polynomial.volume_Icc_X_sq_sub_one_sublevel_eq`.

## References

* Mikhail A. Komarov, *On reverse Markov-Nikol'skii inequalities for polynomials with restricted
  zeros*, arXiv:2405.19158 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace MeasureTheory

section RationalHelpers

open Polynomial

private lemma sum_roots_of_eval_eq_zero {k : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ k + 1)
    (hlead : P.coeff (k + 1) = 1) {r : Fin (k + 1) → ℝ} (hr : Function.Injective r)
    (heval : ∀ i, P.eval (r i) = 0) :
    ∑ i : Fin (k + 1), r i = -P.coeff k := by
  let Q : ℝ[X] := ∏ i : Fin (k + 1), (X - C (r i))
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
  have hQ_deg : Q.natDegree = k + 1 := by simp [Q]
  have hQ_lead : Q.coeff (k + 1) = 1 := by rw [← hQ_deg, coeff_natDegree, hQ_monic.leadingCoeff]
  have hdiff_deg : (P - Q).natDegree ≤ k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_sub]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hgt
    · rw [hlead, hQ_lead, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),
        coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hgt), sub_self]
  have hPQ : P = Q := sub_eq_zero.mp <|
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q) hr
      (fun i ↦ by
        have hQi : Q.eval (r i) = 0 := by
          rw [eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        simp [heval i, hQi])
      (by simp only [Fintype.card_fin]; omega)
  have hQ_coeff : Q.coeff k = -∑ i : Fin (k + 1), r i := by
    simpa [Q] using prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (k + 1))) r (by simp)
  rw [hPQ, hQ_coeff, neg_neg]

private lemma cleared_poles_sum_props {d : ℕ} (b u : Fin (d + 1) → ℝ) :
    let S : ℝ[X] := ∑ j : Fin (d + 1), C (u j) * ∏ i ∈ Finset.univ.erase j, (X - C (b i))
    (∀ N : ℕ, d + 1 ≤ N → S.coeff N = 0) ∧
      S.coeff d = ∑ j : Fin (d + 1), u j ∧
      ∀ x : ℝ, (∀ j, x - b j ≠ 0) →
        S.eval x = (∑ j : Fin (d + 1), u j / (x - b j)) * ∏ j : Fin (d + 1), (x - b j) := by
  intro S
  refine ⟨fun N hN ↦ ?_, ?_, fun x hne ↦ ?_⟩
  · rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdeg_er : (∏ i ∈ Finset.univ.erase j, (X - C (b i))).natDegree = d := by
      rw [natDegree_finsetProd_X_sub_C_eq_card]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    exact coeff_eq_zero_of_natDegree_lt
      (((natDegree_C_mul_le _ _).trans_eq hdeg_er).trans_lt (by omega))
  · simp only [S, finsetSum_coeff, coeff_C_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let E : ℝ[X] := ∏ i ∈ Finset.univ.erase j, (X - C (b i))
    have hE_monic : E.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (b i)
    have hE_deg : E.natDegree = d := by
      dsimp [E]; rw [natDegree_finsetProd_X_sub_C_eq_card]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hE_coeff : E.coeff d = 1 := by rw [← hE_deg, coeff_natDegree, hE_monic.leadingCoeff]
    change u j * E.coeff d = u j
    rw [hE_coeff, mul_one]
  · simp only [S, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ x - b i) (Finset.mem_univ j)]
    have h0 := hne j
    field_simp

private lemma sum_poles_rev_neg {m : ℕ} (b w : Fin m → ℝ) (y : ℝ) :
    ∑ j : Fin m, w (Fin.rev j) / (y - -b (Fin.rev j)) =
      -∑ j : Fin m, w j / (-y - b j) := by
  rw [← Finset.sum_neg_distrib]
  symm
  refine (Equiv.sum_comp Fin.revPerm (fun j ↦ -(w j / (-y - b j)))).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, sub_neg_eq_add]
  rw [← div_neg]; congr 1; ring

private def poleGap {d : ℕ} (b : Fin (d + 1) → ℝ) (k : Fin (d + 2)) : Set ℝ :=
  if k.val = 0 then Set.Iio (b 0)
  else if hk : k.val < d + 1 then Set.Ioo (b ⟨k.val - 1, by omega⟩) (b ⟨k.val, hk⟩)
  else Set.Ioi (b ⟨d, Nat.lt_succ_self d⟩)

private lemma poleGap_lt_right {d : ℕ} {b : Fin (d + 1) → ℝ} {k : Fin (d + 2)}
    (hk : k.val < d + 1) {x : ℝ} (hx : x ∈ poleGap b k) : x < b ⟨k.val, hk⟩ := by
  unfold poleGap at hx
  split_ifs at hx with h0
  · exact (Fin.ext h0 : (⟨k.val, hk⟩ : Fin (d + 1)) = 0) ▸ hx
  · exact hx.2

private lemma poleGap_gt_left {d : ℕ} {b : Fin (d + 1) → ℝ} {k : Fin (d + 2)}
    (hk : 0 < k.val) {x : ℝ} (hx : x ∈ poleGap b k) : b ⟨k.val - 1, by omega⟩ < x := by
  unfold poleGap at hx
  split_ifs at hx with h0 h1
  · omega
  · exact hx.1
  · have hfin : (⟨k.val - 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
      Fin.ext (by simp; omega)
    rwa [hfin]

private lemma mem_poleGap_iff {d : ℕ} {b : Fin (d + 1) → ℝ} {k : Fin (d + 2)} {x : ℝ} :
    x ∈ poleGap b k ↔
      (∀ hk : 0 < k.val, b ⟨k.val - 1, by omega⟩ < x) ∧
      (∀ hk : k.val < d + 1, x < b ⟨k.val, hk⟩) := by
  refine ⟨fun hx ↦ ⟨fun hk ↦ poleGap_gt_left hk hx, fun hk ↦ poleGap_lt_right hk hx⟩, ?_⟩
  rintro ⟨hL, hR⟩
  unfold poleGap
  split_ifs with h0 h1
  · have hlt : x < b ⟨k.val, by omega⟩ := hR (by omega)
    rwa [show (⟨k.val, by omega⟩ : Fin (d + 1)) = 0 from Fin.ext h0] at hlt
  · exact ⟨hL (by omega), hR h1⟩
  · have hgt := hL (by omega)
    have hfin : (⟨k.val - 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
      Fin.ext (by simp; omega)
    rwa [hfin] at hgt

private lemma poleGap_lt_of_lt {d : ℕ} {b : Fin (d + 1) → ℝ} (hb : StrictMono b)
    {k₁ k₂ : Fin (d + 2)} (hk : k₁ < k₂) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ poleGap b k₁) (hx₂ : x₂ ∈ poleGap b k₂) : x₁ < x₂ := by
  have hk₁ : k₁.val < d + 1 := by omega
  have hk₂ : 0 < k₂.val := by omega
  have hle : (⟨k₁.val, hk₁⟩ : Fin (d + 1)) ≤ ⟨k₂.val - 1, by omega⟩ := by
    change k₁.val ≤ k₂.val - 1; omega
  exact (poleGap_lt_right hk₁ hx₁).trans_le ((hb.monotone hle).trans (poleGap_gt_left hk₂ hx₂).le)

private lemma poleGap_ne_pole {d : ℕ} {b : Fin (d + 1) → ℝ} (hb : StrictMono b)
    {k : Fin (d + 2)} {x : ℝ} (hx : x ∈ poleGap b k) (j : Fin (d + 1)) : x ≠ b j := by
  by_cases hjk : j.val < k.val
  · have hle : j ≤ ⟨k.val - 1, by omega⟩ := by change j.val ≤ k.val - 1; omega
    exact ((hb.monotone hle).trans_lt (poleGap_gt_left (by omega) hx)).ne'
  · have hle : (⟨k.val, by omega⟩ : Fin (d + 1)) ≤ j := by change k.val ≤ j.val; omega
    exact ((poleGap_lt_right (by omega) hx).trans_le (hb.monotone hle)).ne

private lemma poleGap_same_sign {d : ℕ} {b : Fin (d + 1) → ℝ} (hb : StrictMono b)
    {k : Fin (d + 2)} {x y : ℝ} (hx : x ∈ poleGap b k) (hy : y ∈ poleGap b k)
    (j : Fin (d + 1)) : 0 < (x - b j) * (y - b j) := by
  by_cases hjk : j.val < k.val
  · have hle : j ≤ ⟨k.val - 1, by omega⟩ := by change j.val ≤ k.val - 1; omega
    exact mul_pos (sub_pos.mpr ((hb.monotone hle).trans_lt (poleGap_gt_left (by omega) hx)))
      (sub_pos.mpr ((hb.monotone hle).trans_lt (poleGap_gt_left (by omega) hy)))
  · have hle : (⟨k.val, by omega⟩ : Fin (d + 1)) ≤ j := by change k.val ≤ j.val; omega
    exact mul_pos_of_neg_of_neg
      (sub_neg.mpr ((poleGap_lt_right (by omega) hx).trans_le (hb.monotone hle)))
      (sub_neg.mpr ((poleGap_lt_right (by omega) hy).trans_le (hb.monotone hle)))

private lemma isPreconnected_poleGap {d : ℕ} (b : Fin (d + 1) → ℝ) (k : Fin (d + 2)) :
    IsPreconnected (poleGap b k) := by
  unfold poleGap; split_ifs; exacts [isPreconnected_Iio, isPreconnected_Ioo, isPreconnected_Ioi]

private lemma ordConnected_poleGap {d : ℕ} (b : Fin (d + 1) → ℝ) (k : Fin (d + 2)) :
    (poleGap b k).OrdConnected := by
  unfold poleGap
  split_ifs; exacts [Set.ordConnected_Iio, Set.ordConnected_Ioo, Set.ordConnected_Ioi]

private lemma iUnion_poleGap {d : ℕ} {b : Fin (d + 1) → ℝ} (hb : StrictMono b) :
    (⋃ k : Fin (d + 2), poleGap b k) = {x : ℝ | ∀ j : Fin (d + 1), x ≠ b j} := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ j ↦ poleGap_ne_pole hb hk j, fun hne ↦ ?_⟩
  by_cases hx0 : x < b 0
  · exact ⟨0, by simp [poleGap, hx0]⟩
  have hb0x : b 0 < x := lt_of_le_of_ne (not_lt.mp hx0) (hne 0).symm
  by_cases hxd : b ⟨d, Nat.lt_succ_self d⟩ < x
  · exact ⟨⟨d + 1, Nat.lt_succ_self (d + 1)⟩, by simp [poleGap, hxd]⟩
  have hxbd : x < b ⟨d, Nat.lt_succ_self d⟩ :=
    lt_of_le_of_ne (not_lt.mp hxd) (hne ⟨d, Nat.lt_succ_self d⟩)
  let s : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ b j < x
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0x⟩⟩
  let j₀ := s.max' hs_ne
  have hbj₀ : b j₀ < x := (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2
  have hj₀_lt_d : j₀.val < d := by
    by_contra hge
    have heq : j₀ = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by simp; omega)
    exact ((heq ▸ hbj₀).trans hxbd).false
  let j₁ : Fin (d + 1) := ⟨j₀.val + 1, by omega⟩
  have hj₁_not : j₁ ∉ s := fun hmem ↦ by
    have hle := Finset.le_max' s j₁ hmem
    change j₀.val + 1 ≤ j₀.val at hle; omega
  have hxbj₁ : x < b j₁ :=
    lt_of_le_of_ne (not_lt.mp fun hlt ↦ hj₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      (hne j₁)
  refine ⟨⟨j₀.val + 1, by omega⟩, mem_poleGap_iff.mpr ⟨fun _ ↦ ?_, fun _ ↦ hxbj₁⟩⟩
  have hfin : (⟨(j₀.val + 1) - 1, by omega⟩ : Fin (d + 1)) = j₀ := Fin.ext (by simp)
  rwa [hfin]

private lemma strictAntiOn_sum_poles {d : ℕ} {b w : Fin (d + 1) → ℝ} (hb : StrictMono b)
    (hw : ∀ j, 0 < w j) (k : Fin (d + 2)) :
    StrictAntiOn (fun x ↦ ∑ j : Fin (d + 1), w j / (x - b j)) (poleGap b k) := by
  intro x hx y hy hxy
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
  have hprod : 0 < (x - b j) * (y - b j) := poleGap_same_sign hb hx hy j
  have hxne : x - b j ≠ 0 := sub_ne_zero.mpr (poleGap_ne_pole hb hx j)
  have hyne : y - b j ≠ 0 := sub_ne_zero.mpr (poleGap_ne_pole hb hy j)
  have hdiff : w j / (x - b j) - w j / (y - b j) =
      w j * (y - x) / ((x - b j) * (y - b j)) := by field_simp; ring
  have hpos : 0 < w j / (x - b j) - w j / (y - b j) := by
    rw [hdiff]; exact div_pos (mul_pos (hw j) (sub_pos.mpr hxy)) hprod
  linarith

private lemma strictMonoOn_linear_sub_sum_poles {d : ℕ} {b w : Fin (d + 1) → ℝ}
    (hb : StrictMono b) (hw : ∀ j, 0 < w j) (c : ℝ) (k : Fin (d + 2)) :
    StrictMonoOn (fun x ↦ x + c - ∑ j : Fin (d + 1), w j / (x - b j)) (poleGap b k) :=
  fun _ hx _ hy hxy ↦ by linarith [strictAntiOn_sum_poles hb hw k hx hy hxy]

private lemma continuousOn_sum_poles {d : ℕ} {b : Fin (d + 1) → ℝ} (hb : StrictMono b)
    (w : Fin (d + 1) → ℝ) (k : Fin (d + 2)) :
    ContinuousOn (fun x ↦ ∑ j : Fin (d + 1), w j / (x - b j)) (poleGap b k) :=
  continuousOn_finsetSum Finset.univ fun j _ ↦
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun _ hx ↦
      sub_ne_zero.mpr (poleGap_ne_pole hb hx j)

private lemma exists_mem_poleGap_succ_sum_poles_ge {d : ℕ} {b w : Fin (d + 1) → ℝ}
    (hb : StrictMono b) (hw : ∀ j, 0 < w j) (j₀ : Fin (d + 1)) (M : ℝ) :
    ∃ x ∈ poleGap b j₀.succ, x ≤ b j₀ + 1 ∧ M ≤ ∑ j : Fin (d + 1), w j / (x - b j) := by
  classical
  let step : ℝ :=
    if h : j₀.val + 1 < d + 1 then min 1 ((b ⟨j₀.val + 1, h⟩ - b j₀) / 2) else 1
  have hstep_pos : 0 < step := by
    dsimp [step]; split_ifs with h
    · exact lt_min zero_lt_one (half_pos (sub_pos.mpr (hb (by change j₀.val < j₀.val + 1; omega))))
    · exact zero_lt_one
  have hstep_le_one : step ≤ 1 := by dsimp [step]; split_ifs; exacts [min_le_left _ _, le_rfl]
  let B := ∑ j : Fin (d + 1), w j / step
  let K := max 1 (|M + B| + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := min step (w j₀ / K)
  have hδ_pos : 0 < δ := lt_min hstep_pos (div_pos (hw j₀) hK_pos)
  have hδ_le_step : δ ≤ step := min_le_left _ _
  let x := b j₀ + δ
  have hx_mem : x ∈ poleGap b j₀.succ := by
    rw [mem_poleGap_iff]
    refine ⟨fun _ ↦ ?_, fun hk ↦ ?_⟩
    · have hfin : (⟨(j₀.succ).val - 1, by omega⟩ : Fin (d + 1)) = j₀ := Fin.ext (by simp)
      rw [hfin]; linarith
    · have hk' : j₀.val + 1 < d + 1 := hk
      have hstep_half : step ≤ (b ⟨j₀.val + 1, hk'⟩ - b j₀) / 2 := by
        simp only [step, hk', ↓reduceDIte, min_le_right]
      have hgap : b j₀ < b ⟨j₀.val + 1, hk'⟩ := hb (by change j₀.val < j₀.val + 1; omega)
      change x < b ⟨j₀.val + 1, hk'⟩; linarith
  refine ⟨x, hx_mem, by linarith, ?_⟩
  have hterm_ge : ∀ j : Fin (d + 1), j ≠ j₀ → -w j / step ≤ w j / (x - b j) := by
    intro j hj
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · have hpos : 0 < w j / (x - b j) :=
        div_pos (hw j) (sub_pos.mpr ((hb hlt).trans (by linarith : b j₀ < x)))
      have hneg : -w j / step < 0 := by
        rw [neg_div]; exact neg_neg_of_pos (div_pos (hw j) hstep_pos)
      linarith
    · exact (hj rfl).elim
    · have hk : j₀.val + 1 < d + 1 := by omega
      have hle_j : (⟨j₀.val + 1, hk⟩ : Fin (d + 1)) ≤ j := by change j₀.val + 1 ≤ j.val; omega
      have hstep_half : step ≤ (b ⟨j₀.val + 1, hk⟩ - b j₀) / 2 := by
        simp only [step, hk, ↓reduceDIte, min_le_right]
      have hbj : b ⟨j₀.val + 1, hk⟩ ≤ b j := hb.monotone hle_j
      have hdiv : w j / (b j - x) ≤ w j / step :=
        div_le_div_of_nonneg_left (hw j).le hstep_pos (by linarith)
      have heq : w j / (x - b j) = -(w j / (b j - x)) := by rw [← div_neg, neg_sub]
      rw [heq, neg_div]; linarith
  have hsum_erase :
      -(∑ j ∈ Finset.univ.erase j₀, w j / step) ≤
        ∑ j ∈ Finset.univ.erase j₀, w j / (x - b j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j hj ↦
      by simpa [neg_div] using hterm_ge j (Finset.ne_of_mem_erase hj)
  have hB_ge : ∑ j ∈ Finset.univ.erase j₀, w j / step ≤ B :=
    Finset.sum_le_univ_sum_of_nonneg fun j ↦ (div_pos (hw j) hstep_pos).le
  have hmain : K ≤ w j₀ / (x - b j₀) := by
    rw [show x - b j₀ = δ by ring]
    have hle : δ ≤ w j₀ / K := min_le_right step (w j₀ / K)
    have hKδ : δ * K ≤ w j₀ := (le_div_iff₀ hK_pos).mp hle
    exact (le_div_iff₀ hδ_pos).mpr (by linarith)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  linarith [le_abs_self (M + B), le_max_right 1 (|M + B| + 1)]

private lemma exists_mem_poleGap_castSucc_sum_poles_le {d : ℕ} {b w : Fin (d + 1) → ℝ}
    (hb : StrictMono b) (hw : ∀ j, 0 < w j) (j₀ : Fin (d + 1)) (M : ℝ) :
    ∃ x ∈ poleGap b j₀.castSucc, b j₀ - 1 ≤ x ∧ ∑ j : Fin (d + 1), w j / (x - b j) ≤ -M := by
  let b' : Fin (d + 1) → ℝ := fun j ↦ -b (Fin.rev j)
  let w' : Fin (d + 1) → ℝ := fun j ↦ w (Fin.rev j)
  have hb' : StrictMono b' := fun i j hij ↦ neg_lt_neg (hb (Fin.rev_lt_rev.mpr hij))
  have hw' : ∀ j, 0 < w' j := fun j ↦ hw (Fin.rev j)
  obtain ⟨y, hy_mem, hy_le, hy_ge⟩ :=
    exists_mem_poleGap_succ_sum_poles_ge hb' hw' (Fin.rev j₀) M
  refine ⟨-y, ?_, ?_, ?_⟩
  · rw [mem_poleGap_iff] at hy_mem ⊢
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · have hk0 : 0 < j₀.val := hk
      have hrev_lt : ((Fin.rev j₀).succ).val < d + 1 := by
        simp only [Fin.val_succ, Fin.val_rev]; omega
      have hy_ub := hy_mem.2 hrev_lt
      have hidx : Fin.rev ⟨((Fin.rev j₀).succ).val, hrev_lt⟩ =
          (⟨(j₀.castSucc).val - 1, by omega⟩ : Fin (d + 1)) :=
        Fin.ext (by simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega)
      dsimp only [b'] at hy_ub; rw [hidx] at hy_ub; linarith
    · have hy_lb := hy_mem.1 (by simp)
      have hidx : Fin.rev (⟨((Fin.rev j₀).succ).val - 1, by omega⟩ : Fin (d + 1)) =
          ⟨(j₀.castSucc).val, hk⟩ := by
        have h1 : (⟨((Fin.rev j₀).succ).val - 1, by omega⟩ : Fin (d + 1)) = Fin.rev j₀ :=
          Fin.ext (by simp)
        rw [h1, Fin.rev_rev]; rfl
      dsimp only [b'] at hy_lb; rw [hidx] at hy_lb; linarith
  · dsimp only [b'] at hy_le; rw [Fin.rev_rev] at hy_le; linarith
  · have hsum := sum_poles_rev_neg b w y
    dsimp only [b', w'] at hy_ge; linarith

private lemma exists_mem_poleGap_linear_sub_sum_poles_eq {d : ℕ} {b w : Fin (d + 1) → ℝ}
    (hb : StrictMono b) (hw : ∀ j, 0 < w j) (c y : ℝ) (k : Fin (d + 2)) :
    ∃ r ∈ poleGap b k, r + c - ∑ j : Fin (d + 1), w j / (r - b j) = y := by
  let g : ℝ → ℝ := fun x ↦ x + c - ∑ j : Fin (d + 1), w j / (x - b j)
  have hcont : ContinuousOn g (poleGap b k) :=
    (continuousOn_id.add continuousOn_const).sub (continuousOn_sum_poles hb w k)
  have hlow : ∃ x₁ ∈ poleGap b k, g x₁ ≤ y := by
    refine Fin.cases ?_ (fun j₀ ↦ ?_) k
    · let W := ∑ j : Fin (d + 1), w j
      let x₁ := min (b 0 - 1) (y - c - W)
      have hx₁_le1 : x₁ ≤ b 0 - 1 := min_le_left _ _
      have hx₁_le2 : x₁ ≤ y - c - W := min_le_right _ _
      have hx₁_mem : x₁ ∈ poleGap b 0 := by
        simp only [poleGap, Fin.val_zero, ↓reduceIte, Set.mem_Iio]; linarith
      refine ⟨x₁, hx₁_mem, ?_⟩
      have hsum : -∑ j : Fin (d + 1), w j / (x₁ - b j) ≤ W := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hb0j : b 0 ≤ b j := hb.monotone (Fin.zero_le j)
        rw [show -(w j / (x₁ - b j)) = w j / (b j - x₁) by rw [← div_neg, neg_sub]]
        exact div_le_self (hw j).le (by linarith)
      dsimp only [g]; linarith
    · obtain ⟨x₁, hx₁_mem, hx₁_ub, hx₁_R⟩ :=
        exists_mem_poleGap_succ_sum_poles_ge hb hw j₀ (b j₀ + 1 + c - y)
      exact ⟨x₁, hx₁_mem, by dsimp only [g]; linarith⟩
  have hhigh : ∃ x₂ ∈ poleGap b k, y ≤ g x₂ := by
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) k
    · let bd := b ⟨d, Nat.lt_succ_self d⟩
      let W := ∑ j : Fin (d + 1), w j
      let x₂ := max (bd + 1) (y - c + W)
      have hx₂_ge1 : bd + 1 ≤ x₂ := le_max_left _ _
      have hx₂_ge2 : y - c + W ≤ x₂ := le_max_right _ _
      have hx₂_mem : x₂ ∈ poleGap b (Fin.last (d + 1)) := by
        simp only [poleGap, Fin.val_last, Nat.succ_ne_zero, lt_irrefl, ↓reduceIte, ↓reduceDIte,
          Set.mem_Ioi]; linarith
      refine ⟨x₂, hx₂_mem, ?_⟩
      have hsum : ∑ j : Fin (d + 1), w j / (x₂ - b j) ≤ W := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hjbd : b j ≤ bd := hb.monotone (by change j.val ≤ d; omega)
        exact div_le_self (hw j).le (by linarith)
      dsimp only [g]; linarith
    · obtain ⟨x₂, hx₂_mem, hx₂_lb, hx₂_R⟩ :=
        exists_mem_poleGap_castSucc_sum_poles_le hb hw j₀ (y - (b j₀ - 1 + c))
      exact ⟨x₂, hx₂_mem, by dsimp only [g]; linarith⟩
  obtain ⟨x₁, hx₁, hg₁⟩ := hlow
  obtain ⟨x₂, hx₂, hg₂⟩ := hhigh
  exact (isPreconnected_poleGap b k).intermediate_value hx₁ hx₂ hcont ⟨hg₁, hg₂⟩

private lemma sum_borwein_roots {d : ℕ} {b w : Fin (d + 1) → ℝ} (hb : StrictMono b)
    {c y : ℝ} {r : Fin (d + 2) → ℝ} (hr_mem : ∀ k, r k ∈ poleGap b k)
    (hr_eq : ∀ k, r k + c - ∑ j : Fin (d + 1), w j / (r k - b j) = y) :
    ∑ k : Fin (d + 2), r k = y - c + ∑ j : Fin (d + 1), b j := by
  let a : Fin (d + 2) → ℝ := Fin.cons (y - c) b
  let A : ℝ[X] := ∏ k : Fin (d + 2), (X - C (a k))
  let S : ℝ[X] := ∑ j : Fin (d + 1), C (w j) * ∏ i ∈ Finset.univ.erase j, (X - C (b i))
  let P : ℝ[X] := A - S
  obtain ⟨hS_zero, _, hS_eval⟩ := cleared_poles_sum_props b w
  have hA_deg : A.natDegree = d + 2 := by simp [A]
  have hA_monic : A.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (a k)
  have hP_deg : P.natDegree ≤ d + 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro N hN
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hA_deg.trans_lt hN),
      hS_zero N (by omega), sub_self]
  have hP_lead : P.coeff (d + 2) = 1 := by
    rw [coeff_sub, ← hA_deg, coeff_natDegree, hA_monic.leadingCoeff, hA_deg,
      hS_zero (d + 2) (by omega), sub_zero]
  have hr_strict : StrictMono r := fun k₁ k₂ hk ↦
    poleGap_lt_of_lt hb hk (hr_mem k₁) (hr_mem k₂)
  have hP_eval : ∀ k : Fin (d + 2), P.eval (r k) = 0 := by
    intro k
    have hne : ∀ j : Fin (d + 1), r k - b j ≠ 0 := fun j ↦
      sub_ne_zero.mpr (poleGap_ne_pole hb (hr_mem k) j)
    have hA_eval : A.eval (r k) = (r k + c - y) * ∏ j : Fin (d + 1), (r k - b j) := by
      simp only [A, eval_prod, eval_sub, eval_X, eval_C]
      rw [Fin.prod_univ_succ]; simp only [a, Fin.cons_zero, Fin.cons_succ]; ring
    dsimp only [P]; rw [eval_sub, hA_eval, hS_eval (r k) hne, ← sub_mul, ← hr_eq k]; ring
  have hsum := sum_roots_of_eval_eq_zero hP_deg hP_lead hr_strict.injective hP_eval
  have hA_coeff : A.coeff (d + 1) = -(y - c + ∑ j : Fin (d + 1), b j) := by
    simpa [A, a, Fin.sum_univ_succ] using
      prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (d + 2))) a (by simp)
  rw [hsum, show P.coeff (d + 1) = A.coeff (d + 1) - S.coeff (d + 1) from coeff_sub _ _ _,
    hA_coeff, hS_zero (d + 1) le_rfl, sub_zero, neg_neg]

private lemma exists_mem_poleGap_succ_sum_poles_eq {d : ℕ} {b w : Fin (d + 1) → ℝ}
    (hb : StrictMono b) (hw : ∀ j, 0 < w j) {t : ℝ} (ht : 0 < t) (j₀ : Fin (d + 1)) :
    ∃ r ∈ poleGap b j₀.succ, ∑ j : Fin (d + 1), w j / (r - b j) = t := by
  let R : ℝ → ℝ := fun x ↦ ∑ j : Fin (d + 1), w j / (x - b j)
  have hcont : ContinuousOn R (poleGap b j₀.succ) := continuousOn_sum_poles hb w j₀.succ
  obtain ⟨x₂, hx₂_mem, _, hx₂_ge⟩ := exists_mem_poleGap_succ_sum_poles_ge hb hw j₀ t
  have hlow : ∃ x₁ ∈ poleGap b j₀.succ, R x₁ ≤ t := by
    by_cases hjd : j₀.val = d
    · let bd := b ⟨d, Nat.lt_succ_self d⟩
      let W := ∑ j : Fin (d + 1), w j
      have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
      let x₁ := bd + W / t
      have hx₁_mem : x₁ ∈ poleGap b j₀.succ := by
        have hsucc : j₀.succ = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := Fin.ext (by simp [hjd])
        rw [hsucc]
        simp only [poleGap, Nat.succ_ne_zero, lt_irrefl, ↓reduceIte, ↓reduceDIte, Set.mem_Ioi]
        exact lt_add_of_pos_right bd (div_pos hW_pos ht)
      refine ⟨x₁, hx₁_mem, ?_⟩
      have hterm : ∀ j : Fin (d + 1), w j / (x₁ - b j) ≤ w j * t / W := by
        intro j
        have hjbd : b j ≤ bd := hb.monotone (by change j.val ≤ d; omega)
        have hdiv := div_le_div_of_nonneg_left (hw j).le (div_pos hW_pos ht)
          (by dsimp [x₁]; linarith : W / t ≤ x₁ - b j)
        rwa [div_div_eq_mul_div] at hdiv
      calc
        R x₁ ≤ ∑ j : Fin (d + 1), w j * t / W := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (∑ j : Fin (d + 1), w j) * t / W := by rw [← Finset.sum_div, ← Finset.sum_mul]
        _ = t := mul_div_cancel_left₀ t hW_pos.ne'
    · let j₁ : Fin (d + 1) := ⟨j₀.val + 1, by omega⟩
      obtain ⟨x₁, hx₁_mem, _, hx₁_le⟩ := exists_mem_poleGap_castSucc_sum_poles_le hb hw j₁ 0
      have hsucc : j₁.castSucc = j₀.succ := Fin.ext rfl
      rw [hsucc] at hx₁_mem
      exact ⟨x₁, hx₁_mem, by dsimp only [R]; linarith⟩
  obtain ⟨x₁, hx₁_mem, hx₁_le⟩ := hlow
  exact (isPreconnected_poleGap b j₀.succ).intermediate_value hx₁_mem hx₂_mem hcont
    ⟨hx₁_le, hx₂_ge⟩

private lemma sum_boole_roots {d : ℕ} {b w : Fin (d + 1) → ℝ} (hb : StrictMono b)
    {t : ℝ} (ht : 0 < t) {r : Fin (d + 1) → ℝ} (hr_mem : ∀ j₀, r j₀ ∈ poleGap b j₀.succ)
    (hr_eq : ∀ j₀, ∑ j : Fin (d + 1), w j / (r j₀ - b j) = t) :
    ∑ j₀ : Fin (d + 1), r j₀ = (∑ j : Fin (d + 1), b j) + (∑ j : Fin (d + 1), w j) / t := by
  let B : ℝ[X] := ∏ j : Fin (d + 1), (X - C (b j))
  let S : ℝ[X] := ∑ j : Fin (d + 1), C (w j / t) * ∏ i ∈ Finset.univ.erase j, (X - C (b i))
  let P : ℝ[X] := B - S
  obtain ⟨hS_zero, hS_coeff_d, hS_eval⟩ := cleared_poles_sum_props b (fun j ↦ w j / t)
  have hB_deg : B.natDegree = d + 1 := by simp [B]
  have hB_monic : B.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (b j)
  have hP_deg : P.natDegree ≤ d + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro N hN
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hB_deg.trans_lt hN),
      hS_zero N (by omega), sub_self]
  have hP_lead : P.coeff (d + 1) = 1 := by
    rw [coeff_sub, ← hB_deg, coeff_natDegree, hB_monic.leadingCoeff, hB_deg,
      hS_zero (d + 1) le_rfl, sub_zero]
  have hr_strict : StrictMono r := fun j₁ j₂ hj ↦
    poleGap_lt_of_lt hb (Fin.succ_lt_succ_iff.mpr hj) (hr_mem j₁) (hr_mem j₂)
  have hP_eval : ∀ j₀ : Fin (d + 1), P.eval (r j₀) = 0 := by
    intro j₀
    have hne : ∀ j : Fin (d + 1), r j₀ - b j ≠ 0 := fun j ↦
      sub_ne_zero.mpr (poleGap_ne_pole hb (hr_mem j₀) j)
    have hB_eval : B.eval (r j₀) = ∏ j : Fin (d + 1), (r j₀ - b j) := by simp [B, eval_prod]
    have hdiv_sum : ∑ j : Fin (d + 1), (w j / t) / (r j₀ - b j) =
        (∑ j : Fin (d + 1), w j / (r j₀ - b j)) / t := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [P]
    rw [eval_sub, hB_eval, hS_eval (r j₀) hne, hdiv_sum, hr_eq j₀, div_self ht.ne', one_mul,
      sub_self]
  have hsum := sum_roots_of_eval_eq_zero hP_deg hP_lead hr_strict.injective hP_eval
  have hB_coeff : B.coeff d = -∑ j : Fin (d + 1), b j := by
    simpa [B] using prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (d + 1))) b (by simp)
  rw [hsum, show P.coeff d = B.coeff d - S.coeff d from coeff_sub _ _ _,
    hB_coeff, hS_coeff_d, ← Finset.sum_div]; ring

end RationalHelpers

/-- **Borwein's linear-plus-poles sublevel measure identity**: for strictly increasing poles
$b_1 < \dots < b_m$, strictly positive weights $w_j > 0$, any shift $c \in \mathbb{R}$, and any
$u \le v$, the set of pole-free real points where $x + c - \sum_j w_j / (x - b_j) \in [u, v]$ has
Lebesgue measure $v - u$. -/
theorem volume_linear_sub_sum_poles_mem_Icc {m : ℕ} {b w : Fin m → ℝ} (hb : StrictMono b)
    (hw : ∀ j, 0 < w j) (c : ℝ) {u v : ℝ} (huv : u ≤ v) :
    volume {x : ℝ | (∀ j, x ≠ b j) ∧ u ≤ x + c - ∑ j, w j / (x - b j) ∧
      x + c - ∑ j, w j / (x - b j) ≤ v} = ENNReal.ofReal (v - u) := by
  cases m with
  | zero =>
    have heq : {x : ℝ | (∀ j : Fin 0, x ≠ b j) ∧ u ≤ x + c - ∑ j : Fin 0, w j / (x - b j) ∧
        x + c - ∑ j : Fin 0, w j / (x - b j) ≤ v} = Set.Icc (u - c) (v - c) := by
      ext x
      simp only [IsEmpty.forall_iff, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, true_and,
        Set.mem_ofPred_eq, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [heq, Real.volume_Icc]; congr 1; ring
  | succ d =>
    let g : ℝ → ℝ := fun x ↦ x + c - ∑ j : Fin (d + 1), w j / (x - b j)
    choose ru hru_mem hru_eq using fun k ↦ exists_mem_poleGap_linear_sub_sum_poles_eq hb hw c u k
    choose rv hrv_mem hrv_eq using fun k ↦ exists_mem_poleGap_linear_sub_sum_poles_eq hb hw c v k
    have hruv : ∀ k : Fin (d + 2), ru k ≤ rv k := fun k ↦ by
      by_contra! hlt
      have hmono := strictMonoOn_linear_sub_sum_poles hb hw c k (hrv_mem k) (hru_mem k) hlt
      dsimp only at hmono; rw [hrv_eq k, hru_eq k] at hmono; linarith
    have hpiece : ∀ k : Fin (d + 2),
        {x ∈ poleGap b k | u ≤ g x ∧ g x ≤ v} = Set.Icc (ru k) (rv k) := by
      intro k
      have hmono := strictMonoOn_linear_sub_sum_poles hb hw c k
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      refine ⟨fun ⟨hx, hux, hxv⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · by_contra! hlt
        have := hmono hx (hru_mem k) hlt
        dsimp only at this; rw [hru_eq k] at this; dsimp only [g] at hux; linarith
      · by_contra! hgt
        have := hmono (hrv_mem k) hx hgt
        dsimp only at this; rw [hrv_eq k] at this; dsimp only [g] at hxv; linarith
      · have hx : x ∈ poleGap b k :=
          (ordConnected_poleGap b k).out (hru_mem k) (hrv_mem k) ⟨h1, h2⟩
        refine ⟨hx, ?_, ?_⟩ <;> dsimp only [g]
        · exact h1.eq_or_lt.elim (fun h ↦ h ▸ (hru_eq k).ge) fun hlt ↦
            (hru_eq k).symm.trans_le (hmono (hru_mem k) hx hlt).le
        · exact h2.eq_or_lt.elim (fun h ↦ h ▸ (hrv_eq k).le) fun hlt ↦
            (hmono hx (hrv_mem k) hlt).le.trans_eq (hrv_eq k)
    have hset_eq : {x : ℝ | (∀ j, x ≠ b j) ∧ u ≤ g x ∧ g x ≤ v} =
        ⋃ k ∈ (Finset.univ : Finset (Fin (d + 2))), Set.Icc (ru k) (rv k) := by
      ext x
      simp only [Finset.mem_univ, Set.iUnion_true, ← hpiece, Set.mem_iUnion, Set.mem_ofPred_eq]
      rw [← Set.mem_ofPred_eq (p := fun y ↦ ∀ j, y ≠ b j), ← iUnion_poleGap hb, Set.mem_iUnion]
      aesop
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (d + 2))))
        (fun k ↦ Set.Icc (ru k) (rv k)) := fun k₁ _ k₂ _ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        have hm₁ := (ordConnected_poleGap b k₁).out (hru_mem k₁) (hrv_mem k₁) hx₁
        have hm₂ := (ordConnected_poleGap b k₂).out (hru_mem k₂) (hrv_mem k₂) hx₂
        exact (lt_or_gt_of_ne hne).elim (fun h ↦ (poleGap_lt_of_lt hb h hm₁ hm₂).false)
          fun h ↦ (poleGap_lt_of_lt hb h hm₂ hm₁).false
    rw [hset_eq, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Icc)]
    simp only [Real.volume_Icc]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sub_nonneg.mpr (hruv k)),
      Finset.sum_sub_distrib, sum_borwein_roots hb hrv_mem hrv_eq,
      sum_borwein_roots hb hru_mem hru_eq]
    congr 1; ring

/-- **Symmetric Borwein sublevel measure identity**: for strictly increasing poles
$b_1 < \dots < b_m$, strictly positive weights $w_j > 0$, any $c \in \mathbb{R}$, and any
$\alpha \ge 0$, the set $\{x \in \mathbb{R} \setminus \{b_1, \dots, b_m\} :
|x + c - \sum_j w_j / (x - b_j)| \le \alpha\}$ has Lebesgue measure $2 \alpha$. -/
theorem volume_abs_linear_sub_sum_poles_le {m : ℕ} {b w : Fin m → ℝ} (hb : StrictMono b)
    (hw : ∀ j, 0 < w j) (c : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    volume {x : ℝ | (∀ j, x ≠ b j) ∧ |x + c - ∑ j, w j / (x - b j)| ≤ α} =
      ENNReal.ofReal (2 * α) := by
  simp only [abs_le]
  rw [volume_linear_sub_sum_poles_mem_Icc hb hw c (by linarith : -α ≤ α)]
  congr 1; ring

/-- **Boole's positive superlevel measure identity**: for strictly increasing poles
$b_1 < \dots < b_m$, strictly positive weights $w_j > 0$, and $t > 0$, the upper superlevel set
$\{x \in \mathbb{R} \setminus \{b_1, \dots, b_m\} : \sum_j w_j / (x - b_j) \ge t\}$ has Lebesgue
measure $(\sum_j w_j) / t$. -/
theorem volume_sum_poles_ge {m : ℕ} {b w : Fin m → ℝ} (hb : StrictMono b)
    (hw : ∀ j, 0 < w j) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | (∀ j, x ≠ b j) ∧ t ≤ ∑ j, w j / (x - b j)} =
      ENNReal.ofReal ((∑ j, w j) / t) := by
  cases m with
  | zero =>
    have hempty : {x : ℝ | (∀ j : Fin 0, x ≠ b j) ∧ t ≤ ∑ j : Fin 0, w j / (x - b j)} = ∅ := by
      ext x; simp [ht.not_ge]
    rw [hempty, measure_empty]; simp
  | succ d =>
    let R : ℝ → ℝ := fun x ↦ ∑ j : Fin (d + 1), w j / (x - b j)
    choose r hr_mem hr_eq using fun j₀ ↦ exists_mem_poleGap_succ_sum_poles_eq hb hw ht j₀
    have hbr : ∀ j₀ : Fin (d + 1), b j₀ < r j₀ := fun j₀ ↦ by
      have hgt := poleGap_gt_left (by simp : 0 < (j₀.succ).val) (hr_mem j₀)
      rwa [show (⟨(j₀.succ).val - 1, by omega⟩ : Fin (d + 1)) = j₀ from Fin.ext (by simp)] at hgt
    have hgap0 : {x ∈ poleGap b 0 | t ≤ R x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hx
      have hxlt : x < b 0 := by simpa [poleGap] using hx
      have hneg : R x < 0 :=
        Finset.sum_neg
          (fun j _ ↦ div_neg_of_pos_of_neg (hw j) (by linarith [hb.monotone (Fin.zero_le j)]))
          Finset.univ_nonempty
      linarith
    have hpiece : ∀ j₀ : Fin (d + 1),
        {x ∈ poleGap b j₀.succ | t ≤ R x} = Set.Ioc (b j₀) (r j₀) := by
      intro j₀
      have hanti := strictAntiOn_sum_poles hb hw j₀.succ
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
      refine ⟨fun ⟨hx, htx⟩ ↦ ⟨?_, ?_⟩, fun ⟨hbx, hxr⟩ ↦ ?_⟩
      · have hgt := poleGap_gt_left (by simp : 0 < (j₀.succ).val) hx
        rwa [show (⟨(j₀.succ).val - 1, by omega⟩ : Fin (d + 1)) = j₀ from Fin.ext (by simp)] at hgt
      · by_contra! hgt
        have := hanti (hr_mem j₀) hx hgt
        dsimp only at this; rw [hr_eq j₀] at this; dsimp only [R] at htx; linarith
      · have hx : x ∈ poleGap b j₀.succ := mem_poleGap_iff.mpr
          ⟨fun _ ↦ by
            rwa [show (⟨(j₀.succ).val - 1, by omega⟩ : Fin (d + 1)) = j₀ from Fin.ext (by simp)],
           fun hk ↦ hxr.trans_lt (poleGap_lt_right hk (hr_mem j₀))⟩
        refine ⟨hx, ?_⟩
        dsimp only [R]
        exact hxr.eq_or_lt.elim (fun h ↦ h ▸ (hr_eq j₀).ge) fun hlt ↦
          (hr_eq j₀).symm.trans_le (hanti hx (hr_mem j₀) hlt).le
    have hset_eq : {x : ℝ | (∀ j, x ≠ b j) ∧ t ≤ R x} =
        ⋃ j₀ ∈ (Finset.univ : Finset (Fin (d + 1))), Set.Ioc (b j₀) (r j₀) := by
      ext x
      simp only [Finset.mem_univ, Set.iUnion_true, ← hpiece, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hne, htx⟩ ↦ ?_, fun ⟨j₀, hx, htx⟩ ↦ ⟨fun j ↦ poleGap_ne_pole hb hx j, htx⟩⟩
      have hxU : x ∈ ⋃ k : Fin (d + 2), poleGap b k := by rw [iUnion_poleGap hb]; exact hne
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxU
      refine Fin.cases (fun hk0 ↦ ?_) (fun j₀ hkj ↦ ⟨j₀, hkj, htx⟩) k hk
      have hmem : x ∈ {y ∈ poleGap b 0 | t ≤ R y} := ⟨hk0, htx⟩
      rw [hgap0] at hmem; exact False.elim hmem
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (d + 1))))
        (fun j₀ ↦ Set.Ioc (b j₀) (r j₀)) := fun j₁ _ j₂ _ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        dsimp only at hx₁ hx₂; rw [← hpiece j₁] at hx₁; rw [← hpiece j₂] at hx₂
        exact (lt_or_gt_of_ne hne).elim
          (fun h ↦ (poleGap_lt_of_lt hb (Fin.succ_lt_succ_iff.mpr h) hx₁.1 hx₂.1).false)
          fun h ↦ (poleGap_lt_of_lt hb (Fin.succ_lt_succ_iff.mpr h) hx₂.1 hx₁.1).false
    rw [hset_eq, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
    simp only [Real.volume_Ioc]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j₀ _ ↦ sub_nonneg.mpr (hbr j₀).le),
      Finset.sum_sub_distrib, sum_boole_roots hb ht hr_mem hr_eq]
    congr 1; ring

/-- **Boole's negative sublevel measure identity**: for strictly increasing poles
$b_1 < \dots < b_m$, strictly positive weights $w_j > 0$, and $t > 0$, the lower tail set
$\{x \in \mathbb{R} \setminus \{b_1, \dots, b_m\} : \sum_j w_j / (x - b_j) \le -t\}$ has Lebesgue
measure $(\sum_j w_j) / t$. -/
theorem volume_sum_poles_le_neg {m : ℕ} {b w : Fin m → ℝ} (hb : StrictMono b)
    (hw : ∀ j, 0 < w j) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | (∀ j, x ≠ b j) ∧ ∑ j, w j / (x - b j) ≤ -t} =
      ENNReal.ofReal ((∑ j, w j) / t) := by
  let b' : Fin m → ℝ := fun j ↦ -b (Fin.rev j)
  let w' : Fin m → ℝ := fun j ↦ w (Fin.rev j)
  have hb' : StrictMono b' := fun i j hij ↦ neg_lt_neg (hb (Fin.rev_lt_rev.mpr hij))
  have hw' : ∀ j, 0 < w' j := fun j ↦ hw (Fin.rev j)
  let E := {x : ℝ | (∀ j, x ≠ b j) ∧ ∑ j, w j / (x - b j) ≤ -t}
  have hpre : Neg.neg ⁻¹' E = {y : ℝ | (∀ j, y ≠ b' j) ∧ t ≤ ∑ j, w' j / (y - b' j)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
    have hne_iff : (∀ j : Fin m, -y ≠ b j) ↔ ∀ j : Fin m, y ≠ b' j := by
      refine ⟨fun h j hy ↦ h (Fin.rev j) (by dsimp [b'] at hy; linarith),
        fun h j hy ↦ h (Fin.rev j) ?_⟩
      dsimp [b']; rw [Fin.rev_rev]; linarith
    refine and_congr hne_iff ?_
    dsimp [b', w']; rw [sum_poles_rev_neg b w y]
    constructor <;> intro h <;> linarith
  have hsum_w : ∑ j : Fin m, w' j = ∑ j : Fin m, w j := Equiv.sum_comp Fin.revPerm w
  rw [← Measure.measure_preimage_neg volume E, hpre, volume_sum_poles_ge hb' hw' ht, hsum_w]

/-- **Boole's two-sided superlevel measure identity**: for strictly increasing poles
$b_1 < \dots < b_m$, strictly positive weights $w_j > 0$, and $t > 0$, the set
$\{x \in \mathbb{R} \setminus \{b_1, \dots, b_m\} : |\sum_j w_j / (x - b_j)| \ge t\}$ has Lebesgue
measure $2 (\sum_j w_j) / t$. -/
theorem volume_abs_sum_poles_ge {m : ℕ} {b w : Fin m → ℝ} (hb : StrictMono b)
    (hw : ∀ j, 0 < w j) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | (∀ j, x ≠ b j) ∧ t ≤ |∑ j, w j / (x - b j)|} =
      ENNReal.ofReal (2 * (∑ j, w j) / t) := by
  let R : ℝ → ℝ := fun x ↦ ∑ j, w j / (x - b j)
  let A := {x : ℝ | (∀ j, x ≠ b j) ∧ t ≤ R x}
  let B := {x : ℝ | (∀ j, x ≠ b j) ∧ R x ≤ -t}
  have hunion : {x : ℝ | (∀ j, x ≠ b j) ∧ t ≤ |R x|} = A ∪ B := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs, A, B]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨hne, h1⟩) fun h2 ↦ Or.inr ⟨hne, by linarith⟩,
      fun h ↦ h.elim (fun ⟨hne, h1⟩ ↦ ⟨hne, Or.inl h1⟩) fun ⟨hne, h2⟩ ↦ ⟨hne, Or.inr (by linarith)⟩⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by linarith
  have hmeasR : Measurable R :=
    Finset.measurable_sum Finset.univ fun _ _ ↦
      measurable_const.div (measurable_id.sub measurable_const)
  have hmeasB : MeasurableSet B := by
    have h1 : MeasurableSet {x : ℝ | ∀ j, x ≠ b j} := by
      rw [show {x : ℝ | ∀ j, x ≠ b j} = ⋂ j : Fin m, ({b j} : Set ℝ)ᶜ by ext x; simp]
      exact MeasurableSet.iInter fun j ↦ (measurableSet_singleton (b j)).compl
    exact h1.inter (measurableSet_le hmeasR measurable_const)
  have hw_nonneg : 0 ≤ (∑ j, w j) / t :=
    div_nonneg (Finset.sum_nonneg fun j _ ↦ (hw j).le) ht.le
  rw [hunion, measure_union hdisj hmeasB, volume_sum_poles_ge hb hw ht,
    volume_sum_poles_le_neg hb hw ht, ← ENNReal.ofReal_add hw_nonneg hw_nonneg]
  congr 1; ring

end MeasureTheory

namespace Polynomial

open MeasureTheory

private lemma volume_real_eval_eq_zero {P : ℂ[X]} (hP : P ≠ 0) :
    volume {x : ℝ | P.eval (x : ℂ) = 0} = 0 :=
  (((P.rootSet_finite ℂ).preimage Complex.ofReal_injective.injOn).subset fun _ hx ↦ by
    rwa [Set.mem_preimage, mem_rootSet_of_ne hP, coe_aeval_eq_eval]).measure_zero volume

/-- **Komarov's punctured logarithmic-derivative sublevel bound on $\Pi_n$**: for $n \ge 1$,
$P \in \Pi_n$, and $\alpha > 0$, the set of non-root points $x \in [-1, 1]$ satisfying
$(1 - x^2) \|P'(x) / (n P(x))\| \le \alpha$ has Lebesgue measure at most $2 \alpha$. -/
theorem volume_Icc_ne_zero_one_sub_sq_mul_norm_logDeriv_le {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) {α : ℝ} (hα : 0 < α) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
      P.eval (x : ℂ) ≠ 0 ∧
        (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} ≤
      ENNReal.ofReal (2 * α) := by
  classical
  obtain ⟨c, a, hc, ha, hP_eq⟩ := exists_fin_roots_of_mem_unitIntervalZeroClass hP
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let s : Finset ℝ := (Finset.image a Finset.univ).filter fun y ↦ y ∈ Set.Ioo (-1 : ℝ) 1
  let m := s.card
  let b : Fin m → ℝ := fun j ↦ s.orderEmbOfFin rfl j
  have hb : StrictMono b := (s.orderEmbOfFin rfl).strictMono
  let w : Fin m → ℝ :=
    fun j ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = b j), (1 - a k ^ 2) / (n : ℝ)
  have hw : ∀ j : Fin m, 0 < w j := by
    intro j
    have hbj_mem : b j ∈ s := Finset.orderEmbOfFin_mem s rfl j
    rw [Finset.mem_filter, Finset.mem_image] at hbj_mem
    obtain ⟨⟨k₀, _, hk₀⟩, hbj_ioo⟩ := hbj_mem
    refine Finset.sum_pos (fun k hk ↦ ?_)
      ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
    rw [(Finset.mem_filter.mp hk).2]
    exact div_pos (by nlinarith [hbj_ioo.1, hbj_ioo.2]) hn_pos
  let cbar : ℝ := (∑ k : Fin n, a k) / (n : ℝ)
  have hsub : {x ∈ Set.Icc (-1 : ℝ) 1 |
      P.eval (x : ℂ) ≠ 0 ∧
        (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} ⊆
      {x : ℝ | (∀ j : Fin m, x ≠ b j) ∧ |x + cbar - ∑ j : Fin m, w j / (x - b j)| ≤ α} := by
    rintro x ⟨hx_icc, hxP_ne, hx_le⟩
    let Q : ℝ[X] := ∏ k : Fin n, (X - C (a k))
    have hPeval : P.eval (x : ℂ) = c * ↑(eval x Q) := by
      rw [hP_eq, eval_mul, eval_C, ← Complex.coe_algebraMap, eval_map_apply,
        Complex.coe_algebraMap]
    have hQeval_ne : eval x Q ≠ 0 := fun h0 ↦ hxP_ne (by rw [hPeval, h0]; simp)
    have hx_ne_a : ∀ k : Fin n, x ≠ a k := fun k hxk ↦
      hQeval_ne (by rw [hxk, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp))
    have hx_ne_b : ∀ j : Fin m, x ≠ b j := fun j ↦ by
      have hbj_mem : b j ∈ s := Finset.orderEmbOfFin_mem s rfl j
      rw [Finset.mem_filter, Finset.mem_image] at hbj_mem
      obtain ⟨⟨k₀, _, hk₀⟩, _⟩ := hbj_mem
      exact hk₀ ▸ hx_ne_a k₀
    have hPderiv : P.derivative.eval (x : ℂ) = c * ↑(eval x Q.derivative) := by
      rw [hP_eq, derivative_C_mul, Polynomial.derivative_map, eval_mul, eval_C,
        ← Complex.coe_algebraMap, eval_map_apply, Complex.coe_algebraMap]
    have hQ_log : eval x Q.derivative / eval x Q = ∑ k : Fin n, 1 / (x - a k) := by
      have hQd : eval x Q.derivative = (∑ k : Fin n, 1 / (x - a k)) * eval x Q := by
        simp only [Q, derivative_prod_finset, derivative_X_sub_C, mul_one, eval_finsetSum,
          eval_prod, eval_sub, eval_X, eval_C, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ x - a i) (Finset.mem_univ k)]
        have hk0 : x - a k ≠ 0 := sub_ne_zero.mpr (hx_ne_a k)
        field_simp
      rw [hQd, mul_div_cancel_right₀ _ hQeval_ne]
    have hquot : P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ)) =
        ↑(eval x Q.derivative / ((n : ℝ) * eval x Q)) := by
      rw [hPderiv, hPeval]
      push_cast
      have hQc_ne : ((eval x Q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQeval_ne
      have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx_icc.1, hx_icc.2]
    have hnorm_lhs :
        (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ =
          |-(1 - x ^ 2) * ((1 / (n : ℝ)) * ∑ k : Fin n, 1 / (x - a k))| := by
      have hsplit_q : eval x Q.derivative / ((n : ℝ) * eval x Q) =
          (1 / (n : ℝ)) * (eval x Q.derivative / eval x Q) := by ring
      rw [hquot, Complex.norm_real, Real.norm_eq_abs, hsplit_q, hQ_log, neg_mul, abs_neg,
        ← abs_of_nonneg h1mx2, ← abs_mul, abs_of_nonneg h1mx2]
    have hsum_poles_eq :
        ∑ j : Fin m, w j / (x - b j) = ∑ k : Fin n, ((1 - a k ^ 2) / (n : ℝ)) / (x - a k) := by
      have step1 : ∑ j : Fin m, w j / (x - b j) =
          ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = b j),
            ((1 - a k ^ 2) / (n : ℝ)) / (x - a k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      have step2 : ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = b j),
            ((1 - a k ^ 2) / (n : ℝ)) / (x - a k) =
          ∑ y ∈ s, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = y),
            ((1 - a k ^ 2) / (n : ℝ)) / (x - a k) := by
        rw [← Finset.image_orderEmbOfFin_univ s rfl,
          Finset.sum_image fun _ _ _ _ hij ↦ hb.injective hij]
      rw [step1, step2, Finset.sum_fiberwise_eq_sum_filter]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
      rw [Finset.mem_filter] at hk_not; push Not at hk_not
      have hak_not_ioo : a k ∉ Set.Ioo (-1 : ℝ) 1 := fun hioo ↦
        hk_not (Finset.mem_univ k) (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hioo⟩)
      have hak_sq : 1 - a k ^ 2 = 0 := by
        rcases eq_or_lt_of_le (ha k).1 with heq | hlt1
        · rw [← heq]; ring
        · rcases eq_or_lt_of_le (ha k).2 with heq | hlt2
          · rw [heq]; ring
          · exact (hak_not_ioo ⟨hlt1, hlt2⟩).elim
      simp [hak_sq]
    have hrat_id :
        -(1 - x ^ 2) * ((1 / (n : ℝ)) * ∑ k : Fin n, 1 / (x - a k)) =
          x + cbar - ∑ j : Fin m, w j / (x - b j) := by
      rw [hsum_poles_eq, ← mul_assoc, mul_comm (-(1 - x ^ 2)), mul_assoc, Finset.mul_sum,
        Finset.mul_sum]
      have hterm : ∀ k : Fin n,
          (1 / (n : ℝ)) * (-(1 - x ^ 2) * (1 / (x - a k))) =
            x / (n : ℝ) + a k / (n : ℝ) - ((1 - a k ^ 2) / (n : ℝ)) / (x - a k) := by
        intro k
        have hk0 : x - a k ≠ 0 := sub_ne_zero.mpr (hx_ne_a k)
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
        mul_div_cancel₀ x hn_pos.ne']
    exact ⟨hx_ne_b, by rwa [← hrat_id, ← hnorm_lhs]⟩
  exact (measure_mono hsub).trans_eq (volume_abs_linear_sub_sum_poles_le hb hw cbar hα.le)

/-- **Komarov's quotient logarithmic-derivative sublevel bound on $\Pi_n$**: for $n \ge 1$,
$P \in \Pi_n$, and $\alpha > 0$, the set
$\{x \in [-1, 1] : (1 - x^2) \|P'(x) / (n P(x))\| \le \alpha\}$ has Lebesgue measure at most
$2 \alpha$. -/
theorem volume_Icc_one_sub_sq_mul_norm_logDeriv_le {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) {α : ℝ} (hα : 0 < α) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
      (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} ≤
      ENNReal.ofReal (2 * α) := by
  have hP0 :=
    ne_zero_of_mem_restrictedZeroClass (unitIntervalZeroClass_subset_upperHalfDiskZeroClass n hP)
  have hsub : {x ∈ Set.Icc (-1 : ℝ) 1 |
      (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} ⊆
      {x ∈ Set.Icc (-1 : ℝ) 1 | P.eval (x : ℂ) ≠ 0 ∧
        (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} ∪
      {x : ℝ | P.eval (x : ℂ) = 0} := fun x ⟨hx_icc, hx_le⟩ ↦
    if hx0 : P.eval (x : ℂ) = 0 then Or.inr hx0 else Or.inl ⟨hx_icc, hx0, hx_le⟩
  exact (measure_mono hsub).trans <| (measure_union_le _ _).trans <| by
    rw [volume_real_eval_eq_zero hP0, add_zero]
    exact volume_Icc_ne_zero_one_sub_sq_mul_norm_logDeriv_le hn hP hα

/-- **Komarov's weighted derivative sublevel bound on $\Pi_n$**: for $n \ge 1$, $P \in \Pi_n$,
and $\alpha > 0$, the set
$\{x \in [-1, 1] : (1 - x^2) \|P'(x)\| \le \alpha n \|P(x)\|\}$ has Lebesgue measure at most
$2 \alpha$. -/
theorem volume_Icc_one_sub_sq_mul_norm_derivative_le {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) {α : ℝ} (hα : 0 < α) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
      (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ)‖ ≤ α * (n : ℝ) * ‖P.eval (x : ℂ)‖} ≤
      ENNReal.ofReal (2 * α) := by
  have hP0 :=
    ne_zero_of_mem_restrictedZeroClass (unitIntervalZeroClass_subset_upperHalfDiskZeroClass n hP)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : {x ∈ Set.Icc (-1 : ℝ) 1 |
      (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ)‖ ≤ α * (n : ℝ) * ‖P.eval (x : ℂ)‖} ⊆
      {x ∈ Set.Icc (-1 : ℝ) 1 | P.eval (x : ℂ) ≠ 0 ∧
        (1 - x ^ 2) * ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} ∪
      {x : ℝ | P.eval (x : ℂ) = 0} := fun x ⟨hx_icc, hx_le⟩ ↦
    if hx0 : P.eval (x : ℂ) = 0 then Or.inr hx0 else Or.inl ⟨hx_icc, hx0, by
      have hdenom_pos : 0 < (n : ℝ) * ‖P.eval (x : ℂ)‖ := mul_pos hn_pos (norm_pos_iff.mpr hx0)
      rw [norm_div, norm_mul, Complex.norm_natCast, ← mul_div_assoc, div_le_iff₀ hdenom_pos]
      linarith⟩
  exact (measure_mono hsub).trans <| (measure_union_le _ _).trans <| by
    rw [volume_real_eval_eq_zero hP0, add_zero]
    exact volume_Icc_ne_zero_one_sub_sq_mul_norm_logDeriv_le hn hP hα

/-- The quadratic polynomial $X^2 - 1 \in \mathbb{C}[X]$ belongs to $\Pi_2$
(`Polynomial.unitIntervalZeroClass 2`). -/
theorem X_sq_sub_one_mem_unitIntervalZeroClass :
    (X ^ 2 - 1 : ℂ[X]) ∈ unitIntervalZeroClass 2 := by
  let Q : ℝ[X] := (X - C (-1)) * (X - C 1)
  have hdeg : Q.degree = (2 : WithBot ℕ) := by
    dsimp [Q]; rw [degree_mul, degree_X_sub_C, degree_X_sub_C]; rfl
  have hsp : Q.Splits := (Splits.X_sub_C (-1 : ℝ)).mul (Splits.X_sub_C (1 : ℝ))
  have hroots : ∀ x : ℝ, Q.IsRoot x → x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    simp only [Q, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hx
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hmap : Q.map (algebraMap ℝ ℂ) = (X ^ 2 - 1 : ℂ[X]) := by simp [Q]; ring
  rw [← hmap]
  exact map_mem_unitIntervalZeroClass_of_splits hdeg hsp hroots

/-- **Sharpness of Komarov's unit-interval sublevel bound**: for $P(X) = X^2 - 1 \in \Pi_2$ and
every $\alpha \in (0, 1]$, the weighted derivative sublevel set on $[-1, 1]$ has exact Lebesgue
measure $2 \alpha$. -/
theorem volume_Icc_X_sq_sub_one_sublevel_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
      (1 - x ^ 2) * ‖(X ^ 2 - 1 : ℂ[X]).derivative.eval (x : ℂ)‖ ≤
        α * 2 * ‖(X ^ 2 - 1 : ℂ[X]).eval (x : ℂ)‖} = ENNReal.ofReal (2 * α) := by
  let E := {x ∈ Set.Icc (-1 : ℝ) 1 |
    (1 - x ^ 2) * ‖(X ^ 2 - 1 : ℂ[X]).derivative.eval (x : ℂ)‖ ≤
      α * 2 * ‖(X ^ 2 - 1 : ℂ[X]).eval (x : ℂ)‖}
  have hle : volume E ≤ ENNReal.ofReal (2 * α) := by
    simpa [E] using volume_Icc_one_sub_sq_mul_norm_derivative_le (by omega : 1 ≤ 2)
      X_sq_sub_one_mem_unitIntervalZeroClass hα₀
  have hderiv : (X ^ 2 - 1 : ℂ[X]).derivative = 2 * X := by
    rw [sq]; simp [derivative_mul]; ring
  have hsub : Set.Icc (-α) α ⊆ E := by
    intro x hx
    have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨hx_icc, ?_⟩
    have hevP : (X ^ 2 - 1 : ℂ[X]).eval (x : ℂ) = ((x ^ 2 - 1 : ℝ) : ℂ) := by simp
    have hevP' : (2 * X : ℂ[X]).eval (x : ℂ) = ((2 * x : ℝ) : ℂ) := by simp
    rw [hderiv, hevP', hevP, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos two_pos,
      abs_of_nonpos (a := x ^ 2 - 1) (by nlinarith [hx_icc.1, hx_icc.2])]
    have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx_icc.1, hx_icc.2]
    nlinarith [h1mx2, abs_le.mpr hx]
  exact le_antisymm hle <| (by rw [Real.volume_Icc]; congr 1; ring :
    ENNReal.ofReal (2 * α) = volume (Set.Icc (-α) α)).trans_le (measure_mono hsub)

end Polynomial
