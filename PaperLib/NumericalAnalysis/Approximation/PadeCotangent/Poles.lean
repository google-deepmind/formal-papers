module

public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.Polynomials

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sturm Root Interlacing and Positive Partial Fractions for Cotangent Padé Approximants

This module establishes the real-rootedness, Sturm root interlacing, positive-residue
partial-fraction decompositions, and closed-form low-order evaluations for the Lambert–Padé
denominators $Q_m(w)$ and diagonal rational approximants $P_{2N}(w) / Q_{2N}(w)$ from
`Polynomial.padeCotNum` and `Polynomial.padeCotDen`.

## Main declarations

* `Polynomial.padeCotDenRoot`, `Polynomial.strictMono_padeCotDenRoot`,
  `Polynomial.padeCotDenRoot_pos`, `Polynomial.eval_padeCotDenRoot`,
  `Polynomial.padeCotDen_eq_leadingCoeff_mul_prod`, `Polynomial.eval_padeCotDen_eq_zero_iff`,
  `Polynomial.aeval_padeCotDen_eq_zero_iff`, `Polynomial.padeCotDenRoot_interlace_even`,
  `Polynomial.padeCotDenRoot_interlace_odd`, `Polynomial.eval_derivative_padeCotDenRoot_sign`,
  `Polynomial.eval_padeCotDen_succ_padeCotDenRoot_sign`:
  Sturm root interlacing, linear-factor splitting, and derivative / next-denominator sign
  alternation for every $Q_m$ ($m \ge 2$).
* `Polynomial.padeCotPole`, `Polynomial.padeCotPoleNat`,
  `Polynomial.padeCotPole_eq_padeCotDenRoot`, `Polynomial.strictMono_padeCotPole`,
  `Polynomial.padeCotPole_pos`, `Polynomial.eval_padeCotPole`,
  `Polynomial.padeCotDen_two_mul_eq_prod`, `Polynomial.eval_padeCotDen_two_mul_eq_zero_iff`,
  `Polynomial.aeval_padeCotDen_two_mul_eq_zero_iff`,
  `Polynomial.eval_derivative_padeCotPole_ne_zero`:
  the $N$ simple strictly positive roots $0 < \widetilde{B}_0(N) < \cdots < \widetilde{B}_{N-1}(N)$
  of $Q_{2N}$ exhausting all real and complex roots.
* `Polynomial.padeCotResidue`, `Polynomial.padeCotResidueNat`, `Polynomial.padeCotResidue_eq`,
  `Polynomial.padeCotResidue_pos`, `Polynomial.padeCotNum_div_padeCotDen_eq_partialFractions`,
  `Polynomial.aeval_padeCotNum_div_padeCotDen_eq_partialFractions`:
  strictly positive residues $\widetilde{A}_i(N) > 0$ and the real and complex partial-fraction
  decompositions of $P_{2N}(w) / Q_{2N}(w)$.
* `Polynomial.padeCotRem_one`, `Polynomial.padeCotRem_two`,
  `Polynomial.padeCotPoleNat_one_zero`, `Polynomial.padeCotResidueNat_one_zero`,
  `Polynomial.padeCotPoleNat_two_zero`, `Polynomial.padeCotPoleNat_two_one`,
  `Polynomial.padeCotPoleNat_two_zero_bounds`, `Polynomial.padeCotPoleNat_two_one_bounds`,
  `Polynomial.padeCotResidueNat_two_zero`, `Polynomial.padeCotResidueNat_two_one`,
  `Polynomial.exists_real_ne_partialFractions_padeCot_one`,
  `Polynomial.not_exists_partialFractions_padeCot_one`:
  closed-form low-order remainders, poles, and residues for $N = 1, 2$ and the $m = 1$ odd-index
  partial-fraction obstruction over $\mathbb{C}$ and $\mathbb{R}$.

## References

* Nicolas Marsic, Christophe Geuzaine, Herbert De Gersem, *Transmission operators for the
  non-overlapping Schwarz method for solving Helmholtz problems in rectangular cavities*,
  arXiv:2205.06518 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Nat Polynomial Topology

namespace Polynomial

/-! ### 1. Sturm root interlacing and simple positive roots of `padeCotDen` -/

private lemma card_filter_val_ge {d : ℕ} (m : ℕ) :
    (Finset.univ.filter (fun i : Fin d ↦ m ≤ i.val)).card = d - m := by
  have him : Finset.univ.filter (fun i : Fin d ↦ m ≤ i.val) =
      (Finset.Ico m d).attach.map
        ⟨fun k ↦ ⟨k.val, (Finset.mem_Ico.mp k.property).2⟩, fun a b h ↦ by
          ext; exact congrArg Fin.val h⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun hi ↦ ⟨i.val, ⟨hi, i.isLt⟩, rfl⟩, fun ⟨k, hk, heq⟩ ↦ by
      rw [← congrArg Fin.val heq]; exact hk.1⟩
  rw [him, Finset.card_map, Finset.card_attach, Nat.card_Ico]

private lemma prod_X_sub_C_root_signs {d : ℕ} (hd : 1 ≤ d) {Q : ℝ[X]}
    (hdeg : Q.natDegree = d) (hQ0 : 0 < Q.eval 0)
    {r : Fin d → ℝ} (hmono : StrictMono r) (hpos : ∀ j, 0 < r j)
    (heval : ∀ j, Q.eval (r j) = 0) :
    Q = C Q.leadingCoeff * ∏ i : Fin d, (X - C (r i)) ∧
      0 < (-1 : ℝ) ^ d * Q.leadingCoeff ∧
      (∀ j : Fin d, 0 < (-1 : ℝ) ^ (j.val + 1) * Q.derivative.eval (r j)) ∧
      (∀ (j : Fin d) {w : ℝ}, w < r j → (∀ k : Fin d, k < j → r k < w) →
        0 < (-1 : ℝ) ^ j.val * Q.eval w) ∧
      (∀ {w : ℝ}, r ⟨d - 1, by omega⟩ < w → 0 < (-1 : ℝ) ^ d * Q.eval w) := by
  classical
  let Z : Finset ℝ := Finset.univ.image r
  have hZ_card : Z.card = d := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, eval_zero] at hQ0; exact lt_irrefl 0 hQ0
  have hval_le : Z.val ≤ Q.roots := by
    refine Finset.val_le_iff_val_subset.mpr fun x hx ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
    exact (mem_roots hQne).mpr (heval j)
  have hcard_le : Q.roots.card ≤ Z.val.card := by
    rw [Finset.card_val, hZ_card]
    exact (Polynomial.card_roots' Q).trans hdeg.le
  have hroots_eq : Q.roots = Z.val := (Multiset.eq_of_le_of_card_le hval_le hcard_le).symm
  have hsplits : Q.Splits :=
    Polynomial.splits_iff_card_roots.mpr (by rw [hroots_eq, Finset.card_val, hZ_card, hdeg])
  have hfac : Q = C Q.leadingCoeff * ∏ i : Fin d, (X - C (r i)) := by
    conv_lhs => rw [hsplits.eq_prod_roots, hroots_eq]
    congr 1
    have hprod : (Z.val.map fun x ↦ X - C x).prod = ∏ x ∈ Z, (X - C x) := rfl
    rw [hprod, Finset.prod_image fun i _ j _ hij ↦ hmono.injective hij]
  have heval_fac : ∀ w : ℝ, Q.eval w = Q.leadingCoeff * ∏ i : Fin d, (w - r i) := fun w ↦ by
    conv_lhs => rw [hfac]
    simp [eval_prod]
  have hzero_prod : Q.eval 0 = (-1 : ℝ) ^ d * Q.leadingCoeff * ∏ i : Fin d, r i := by
    rw [heval_fac 0]
    have hneg : (∏ i : Fin d, (0 - r i)) = (-1 : ℝ) ^ d * ∏ i : Fin d, r i := by
      calc (∏ i : Fin d, (0 - r i))
          = ∏ i : Fin d, (-1 : ℝ) * r i := Finset.prod_congr rfl fun _ _ ↦ by ring
        _ = (-1 : ℝ) ^ d * ∏ i : Fin d, r i := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hneg]; ring
  have hprod_pos : 0 < ∏ i : Fin d, r i := Finset.prod_pos fun i _ ↦ hpos i
  have hlead_pos : 0 < (-1 : ℝ) ^ d * Q.leadingCoeff := by
    by_contra! hle
    have hmul : ((-1 : ℝ) ^ d * Q.leadingCoeff) * ∏ i : Fin d, r i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hprod_pos.le
    linarith [hQ0, hzero_prod]
  have hderiv_fac : ∀ j : Fin d, Q.derivative.eval (r j) =
      Q.leadingCoeff * ∏ i ∈ Finset.univ.erase j, (r j - r i) := fun j ↦ by
    conv_lhs => rw [hfac, derivative_C_mul, eval_mul, eval_C]
    congr 1
    have hnodal : (∏ i : Fin d, (X - C (r i))) = Lagrange.nodal Finset.univ r := rfl
    rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
      Lagrange.eval_nodal]
  have hsign_prod : ∀ (m : ℕ) (hm : m ≤ d) {w : ℝ},
      (∀ i : Fin d, i.val < m → r i < w) → (∀ i : Fin d, m ≤ i.val → w < r i) →
      0 < (-1 : ℝ) ^ m * Q.eval w := by
    intro m hm w hlt hgt
    let s₁ := Finset.univ.filter (fun i : Fin d ↦ i.val < m)
    let s₂ := Finset.univ.filter (fun i : Fin d ↦ m ≤ i.val)
    have hpart : (∏ i : Fin d, (w - r i)) = (∏ i ∈ s₁, (w - r i)) * (∏ i ∈ s₂, (w - r i)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ i.val < m)]
      congr 1; exact Finset.prod_congr (by ext i; simp [s₂, not_lt]) fun _ _ ↦ rfl
    have hflip : (∏ i ∈ s₂, (w - r i)) = (-1 : ℝ) ^ (d - m) * ∏ i ∈ s₂, (r i - w) := by
      calc (∏ i ∈ s₂, (w - r i)) = ∏ i ∈ s₂, (-1 : ℝ) * (r i - w) :=
            Finset.prod_congr rfl fun _ _ ↦ by ring
        _ = (-1 : ℝ) ^ (d - m) * ∏ i ∈ s₂, (r i - w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, card_filter_val_ge m]
    have hpow2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (d - m) = (-1 : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    have hev : (-1 : ℝ) ^ m * Q.eval w = ((-1 : ℝ) ^ d * Q.leadingCoeff) *
        ((∏ i ∈ s₁, (w - r i)) * (∏ i ∈ s₂, (r i - w))) := by
      rw [heval_fac w, hpart, hflip]
      calc (-1 : ℝ) ^ m * (Q.leadingCoeff * ((∏ i ∈ s₁, (w - r i)) *
              ((-1 : ℝ) ^ (d - m) * ∏ i ∈ s₂, (r i - w))))
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (d - m)) * Q.leadingCoeff *
              ((∏ i ∈ s₁, (w - r i)) * (∏ i ∈ s₂, (r i - w))) := by ring
        _ = _ := by rw [hpow2]
    rw [hev]
    exact mul_pos hlead_pos (mul_pos
      (Finset.prod_pos fun i hi ↦ sub_pos.mpr (hlt i (Finset.mem_filter.mp hi).2))
      (Finset.prod_pos fun i hi ↦ sub_pos.mpr (hgt i (Finset.mem_filter.mp hi).2)))
  refine ⟨hfac, hlead_pos, fun j ↦ ?_, fun j {w} hw hprev ↦ ?_, fun {w} hw ↦ ?_⟩
  · let t₁ := Finset.univ.filter (fun i : Fin d ↦ i.val < j.val)
    let t₂ := Finset.univ.filter (fun i : Fin d ↦ j.val + 1 ≤ i.val)
    have herase : Finset.univ.erase j = t₁ ∪ t₂ := by
      ext i; simp only [t₁, t₂, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, ne_eq, Fin.ext_iff]; omega
    have hdisj : Disjoint t₁ t₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [t₁, t₂, Finset.mem_filter] at h1 h2; omega
    have hflip : (∏ i ∈ t₂, (r j - r i)) =
        (-1 : ℝ) ^ (d - (j.val + 1)) * ∏ i ∈ t₂, (r i - r j) := by
      calc (∏ i ∈ t₂, (r j - r i)) = ∏ i ∈ t₂, (-1 : ℝ) * (r i - r j) :=
            Finset.prod_congr rfl fun _ _ ↦ by ring
        _ = (-1 : ℝ) ^ (d - (j.val + 1)) * ∏ i ∈ t₂, (r i - r j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, card_filter_val_ge (j.val + 1)]
    have hpow : (-1 : ℝ) ^ (j.val + 1) * (-1 : ℝ) ^ (d - (j.val + 1)) = (-1 : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le j.isLt]
    have hleft : (-1 : ℝ) ^ (j.val + 1) * Q.derivative.eval (r j) =
        ((-1 : ℝ) ^ d * Q.leadingCoeff) *
          ((∏ i ∈ t₁, (r j - r i)) * (∏ i ∈ t₂, (r i - r j))) := by
      rw [hderiv_fac j, herase, Finset.prod_union hdisj, hflip]
      calc (-1 : ℝ) ^ (j.val + 1) * (Q.leadingCoeff *
              ((∏ i ∈ t₁, (r j - r i)) * ((-1 : ℝ) ^ (d - (j.val + 1)) * ∏ i ∈ t₂, (r i - r j))))
          = ((-1 : ℝ) ^ (j.val + 1) * (-1 : ℝ) ^ (d - (j.val + 1))) * Q.leadingCoeff *
              ((∏ i ∈ t₁, (r j - r i)) * (∏ i ∈ t₂, (r i - r j))) := by ring
        _ = _ := by rw [hpow]
    rw [hleft]
    exact mul_pos hlead_pos (mul_pos
      (Finset.prod_pos fun i hi ↦
        sub_pos.mpr (hmono (Fin.lt_def.mpr (Finset.mem_filter.mp hi).2)))
      (Finset.prod_pos fun i hi ↦
        sub_pos.mpr (hmono (Fin.lt_def.mpr (Nat.lt_of_succ_le (Finset.mem_filter.mp hi).2)))))
  · refine hsign_prod j.val j.isLt.le (fun i hi ↦ hprev i (Fin.lt_def.mpr hi)) fun i hi ↦ ?_
    rcases eq_or_lt_of_le hi with heq | hlt
    · have hij : j = i := Fin.ext heq; exact hij ▸ hw
    · exact hw.trans (hmono (Fin.lt_def.mpr hlt))
  · refine hsign_prod d le_rfl (fun i _ ↦ ?_) fun i hi ↦ absurd hi (not_le_of_gt i.isLt)
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with heq | hlt
    · have hid : i = ⟨d - 1, by omega⟩ := Fin.ext heq; exact hid ▸ hw
    · exact (hmono (Fin.lt_def.mpr hlt)).trans hw

private lemma exists_root_Ioo_of_neg_mul {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hprod : P.eval a * P.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, P.eval r = 0 := by
  have hcont : ContinuousOn (fun w ↦ P.eval w) (Set.Icc a b) := P.continuousOn
  rcases lt_trichotomy (P.eval a) 0 with ha | ha | ha
  · have hb : 0 < P.eval b := by nlinarith
    exact intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩
  · simp [ha] at hprod
  · have hb : P.eval b < 0 := by nlinarith
    exact intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩

private lemma exists_root_Ioi_of_sign_and_leading {P : ℝ[X]} {a : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hdeg : P.natDegree = d)
    (ha : 0 < (-1 : ℝ) ^ (d - 1) * P.eval a)
    (hlead : 0 < (-1 : ℝ) ^ d * P.leadingCoeff) :
    ∃ r ∈ Set.Ioi a, P.eval r = 0 := by
  let Q : ℝ[X] := C ((-1 : ℝ) ^ d) * P
  have hQdeg : 0 < Q.degree := by
    have hne : ((-1 : ℝ) ^ d : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [degree_C_mul hne, degree_eq_natDegree (by
      intro h0; rw [h0, natDegree_zero] at hdeg; omega), hdeg]
    exact_mod_cast hd
  have hQlead : 0 ≤ Q.leadingCoeff := by
    have hne : ((-1 : ℝ) ^ d : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [leadingCoeff, natDegree_C_mul hne, coeff_C_mul]
    exact hlead.le
  have htend := Q.tendsto_atTop_of_leadingCoeff_nonneg hQdeg hQlead
  obtain ⟨W, hWQ, hW_gt⟩ := ((htend.eventually_gt_atTop 0).and (eventually_gt_atTop a)).exists
  have hQ_a : Q.eval a < 0 := by
    rw [eval_mul, eval_C, show d = (d - 1) + 1 by omega, pow_succ]
    linarith
  obtain ⟨r, hr, hrQ⟩ := exists_root_Ioo_of_neg_mul hW_gt (mul_neg_of_neg_of_pos hQ_a hWQ)
  refine ⟨r, hr.1, ?_⟩
  rw [eval_mul, eval_C] at hrQ
  exact (mul_eq_zero.mp hrQ).resolve_left (pow_ne_zero _ (by norm_num))

private lemma strictMono_of_interlace {d_prev d_curr : ℕ} (hd : d_curr ≤ d_prev + 1)
    {r_prev : Fin d_prev → ℝ} (hmono_p : StrictMono r_prev) {r : Fin d_curr → ℝ}
    (hlt_prev : ∀ (j : Fin d_curr) (hj : j.val < d_prev), r j < r_prev ⟨j.val, hj⟩)
    (hgt_prev : ∀ (j : Fin d_prev) (hj : j.val + 1 < d_curr), r_prev j < r ⟨j.val + 1, hj⟩) :
    StrictMono r := by
  intro a b hab
  have hlt_ab : a.val < b.val := Fin.lt_def.mp hab
  have ha_prev : a.val < d_prev := by omega
  have hb_prev : b.val - 1 < d_prev := by omega
  have hb_lt : (⟨b.val - 1, hb_prev⟩ : Fin d_prev).val + 1 < d_curr := by dsimp; omega
  have h1 : r a < r_prev ⟨a.val, ha_prev⟩ := hlt_prev a ha_prev
  have h2 : r_prev ⟨a.val, ha_prev⟩ ≤ r_prev ⟨b.val - 1, hb_prev⟩ :=
    hmono_p.monotone (Fin.le_def.mpr (by dsimp; omega))
  have hb_eq : b = ⟨(b.val - 1) + 1, hb_lt⟩ := Fin.ext (by dsimp; omega)
  have h3 : r_prev ⟨b.val - 1, hb_prev⟩ < r b := by
    conv_rhs => rw [hb_eq]
    exact hgt_prev ⟨b.val - 1, hb_prev⟩ hb_lt
  exact h1.trans (h2.trans_lt h3)

private lemma exists_interlacing_roots_from_sign {m : ℕ} (hm : 3 ≤ m)
    (r_prev : Fin ((m - 1) / 2) → ℝ)
    (hmono_p : StrictMono r_prev) (hpos_p : ∀ j, 0 < r_prev j)
    (hsign_m : ∀ j, 0 < (-1 : ℝ) ^ (j.val + 1) * (padeCotDen m).eval (r_prev j)) :
    ∃ r : Fin (m / 2) → ℝ,
      StrictMono r ∧ (∀ j, 0 < r j) ∧ (∀ j, (padeCotDen m).eval (r j) = 0) ∧
      (∀ (j : Fin (m / 2)) (hj : j.val < (m - 1) / 2), r j < r_prev ⟨j.val, hj⟩) ∧
      (∀ (j : Fin ((m - 1) / 2)) (hj : j.val + 1 < m / 2), r_prev j < r ⟨j.val + 1, hj⟩) := by
  let d_prev : ℕ := (m - 1) / 2
  let d_curr : ℕ := m / 2
  have hd_prev : 1 ≤ d_prev := by dsimp [d_prev]; omega
  have hroot0 : ∃ x0 ∈ Set.Ioo 0 (r_prev ⟨0, hd_prev⟩),
      (padeCotDen m).eval x0 = 0 := by
    apply exists_root_Ioo_of_neg_mul (hpos_p ⟨0, hd_prev⟩)
    have h0 := eval_zero_padeCotDen_pos m
    have h1 := hsign_m ⟨0, hd_prev⟩
    change 0 < (-1 : ℝ) ^ (0 + 1) * (padeCotDen m).eval (r_prev ⟨0, hd_prev⟩) at h1
    exact mul_neg_of_pos_of_neg h0 (by linarith)
  have hroot_mid : ∀ k : Fin (d_prev - 1),
      ∃ x ∈ Set.Ioo (r_prev ⟨k.val, by omega⟩) (r_prev ⟨k.val + 1, by omega⟩),
        (padeCotDen m).eval x = 0 := fun k ↦ by
    have hab : r_prev ⟨k.val, by omega⟩ < r_prev ⟨k.val + 1, by omega⟩ :=
      hmono_p (Fin.lt_def.mpr (by dsimp; omega))
    apply exists_root_Ioo_of_neg_mul hab
    have ha := hsign_m ⟨k.val, by omega⟩
    have hb := hsign_m ⟨k.val + 1, by omega⟩
    change 0 < (-1 : ℝ) ^ (k.val + 1) * (padeCotDen m).eval (r_prev ⟨k.val, _⟩) at ha
    change 0 < (-1 : ℝ) ^ (k.val + 1 + 1) * (padeCotDen m).eval (r_prev ⟨k.val + 1, _⟩) at hb
    have hmul : ((-1 : ℝ) ^ (k.val + 1) * (padeCotDen m).eval (r_prev ⟨k.val, _⟩)) *
        ((-1 : ℝ) ^ (k.val + 1 + 1) * (padeCotDen m).eval (r_prev ⟨k.val + 1, _⟩)) > 0 :=
      mul_pos ha hb
    have hsq : ((-1 : ℝ) ^ (k.val + 1)) ^ 2 = 1 := by rw [← pow_mul]; norm_num
    rw [pow_succ (-1 : ℝ) (k.val + 1)] at hmul
    nlinarith [hsq]
  obtain ⟨x0, hx0_mem, hx0_ev⟩ := hroot0
  choose xmid hxmid_mem hxmid_ev using hroot_mid
  rcases Nat.even_or_odd m with ⟨N, hN⟩ | ⟨N, hN⟩
  · have hN_ge : 2 ≤ N := by omega
    have hd_curr_eq : d_curr = N := by dsimp [d_curr]; omega
    have hd_prev_eq : d_prev = N - 1 := by dsimp [d_prev]; omega
    have hroot_last : ∃ x ∈ Set.Ioi (r_prev ⟨d_prev - 1, by omega⟩),
        (padeCotDen m).eval x = 0 := by
      have ha : 0 < (-1 : ℝ) ^ (d_curr - 1) *
          (padeCotDen m).eval (r_prev ⟨d_prev - 1, by omega⟩) := by
        have heq : d_curr - 1 = (d_prev - 1) + 1 := by omega
        simpa [heq] using hsign_m ⟨d_prev - 1, by omega⟩
      have hlead : 0 < (-1 : ℝ) ^ d_curr * (padeCotDen m).leadingCoeff := by
        have hev : m = 2 * N := by omega
        rw [leadingCoeff, natDegree_padeCotDen, hev, Nat.mul_div_cancel_left _ (by omega),
          coeff_padeCotDen_self, hd_curr_eq, ← mul_pow, neg_one_mul, neg_neg, one_pow]
        exact zero_lt_one
      exact exists_root_Ioi_of_sign_and_leading (by omega : 1 ≤ d_curr)
        (natDegree_padeCotDen m) ha hlead
    obtain ⟨xlast, hxlast_mem, hxlast_ev⟩ := hroot_last
    let r : Fin d_curr → ℝ := fun j ↦
      if hj0 : j.val = 0 then x0
      else if hjl : j.val + 1 < d_curr then xmid ⟨j.val - 1, by omega⟩
      else xlast
    have hr_zero : r ⟨0, by omega⟩ = x0 := by simp [r]
    have hr_mid : ∀ k : Fin (d_prev - 1),
        r ⟨k.val + 1, by omega⟩ = xmid k := fun k ↦ by
      have h2 : (k.val + 1) + 1 < d_curr := by omega
      simp [r, h2]
    have hr_last : r ⟨d_curr - 1, by omega⟩ = xlast := by
      have h1 : d_curr - 1 ≠ 0 := by omega
      have h2 : ¬ ((d_curr - 1) + 1 < d_curr) := by omega
      simp [r, h1, h2]
    have hlt_prev : ∀ (j : Fin d_curr) (hj : j.val < d_prev),
        r j < r_prev ⟨j.val, hj⟩ := by
      intro j hj
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hrp : r_prev ⟨j.val, hj⟩ = r_prev ⟨0, hd_prev⟩ := by congr 1; exact Fin.ext hj0
        rw [hrp, hjeq, hr_zero]; exact hx0_mem.2
      · let k : Fin (d_prev - 1) := ⟨j.val - 1, by omega⟩
        have hrw : r j = xmid k := by
          rw [show j = ⟨k.val + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega), hr_mid k]
        have hrp : r_prev ⟨j.val, hj⟩ = r_prev ⟨k.val + 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp [k]; omega)
        rw [hrw, hrp]; exact (hxmid_mem k).2
    have hgt_prev : ∀ (j : Fin d_prev) (hj : j.val + 1 < d_curr),
        r_prev j < r ⟨j.val + 1, hj⟩ := by
      intro j hj
      by_cases hjm : j.val < d_prev - 1
      · let k : Fin (d_prev - 1) := ⟨j.val, hjm⟩
        have hrp : r_prev j = r_prev ⟨k.val, by omega⟩ := by congr 1
        rw [hr_mid k, hrp]; exact (hxmid_mem k).1
      · have hjlast : j.val = d_prev - 1 := by omega
        have heq : (⟨j.val + 1, hj⟩ : Fin d_curr) = ⟨d_curr - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hrp : r_prev j = r_prev ⟨d_prev - 1, by omega⟩ := by congr 1; exact Fin.ext hjlast
        rw [heq, hr_last, hrp]; exact hxlast_mem
    refine ⟨r, strictMono_of_interlace (by omega) hmono_p hlt_prev hgt_prev,
      fun j ↦ ?_, fun j ↦ ?_, hlt_prev, hgt_prev⟩
    · dsimp [r]; split_ifs
      · exact hx0_mem.1
      · exact (hpos_p _).trans (hxmid_mem _).1
      · exact (hpos_p _).trans hxlast_mem
    · dsimp [r]; split_ifs
      · exact hx0_ev
      · exact hxmid_ev _
      · exact hxlast_ev
  · have hN_ge : 1 ≤ N := by omega
    have hd_curr_eq : d_curr = N := by dsimp [d_curr]; omega
    have hd_prev_eq : d_prev = N := by dsimp [d_prev]; omega
    let r : Fin d_curr → ℝ := fun j ↦
      if hj0 : j.val = 0 then x0 else xmid ⟨j.val - 1, by omega⟩
    have hr_zero : r ⟨0, by omega⟩ = x0 := by simp [r]
    have hr_mid : ∀ k : Fin (d_prev - 1), r ⟨k.val + 1, by omega⟩ = xmid k := fun k ↦ by simp [r]
    have hlt_prev : ∀ (j : Fin d_curr) (hj : j.val < d_prev), r j < r_prev ⟨j.val, hj⟩ := by
      intro j hj
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hrp : r_prev ⟨j.val, hj⟩ = r_prev ⟨0, hd_prev⟩ := by congr 1; exact Fin.ext hj0
        rw [hrp, hjeq, hr_zero]; exact hx0_mem.2
      · let k : Fin (d_prev - 1) := ⟨j.val - 1, by omega⟩
        have hrw : r j = xmid k := by
          rw [show j = ⟨k.val + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega), hr_mid k]
        have hrp : r_prev ⟨j.val, hj⟩ = r_prev ⟨k.val + 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp [k]; omega)
        rw [hrw, hrp]; exact (hxmid_mem k).2
    have hgt_prev : ∀ (j : Fin d_prev) (hj : j.val + 1 < d_curr),
        r_prev j < r ⟨j.val + 1, hj⟩ := by
      intro j hj
      let k : Fin (d_prev - 1) := ⟨j.val, by omega⟩
      have hrp : r_prev j = r_prev ⟨k.val, by omega⟩ := by congr 1
      rw [hr_mid k, hrp]; exact (hxmid_mem k).1
    refine ⟨r, strictMono_of_interlace (by omega) hmono_p hlt_prev hgt_prev,
      fun j ↦ ?_, fun j ↦ ?_, hlt_prev, hgt_prev⟩
    · dsimp [r]; split_ifs
      · exact hx0_mem.1
      · exact (hpos_p _).trans (hxmid_mem _).1
    · dsimp [r]; split_ifs
      · exact hx0_ev
      · exact hxmid_ev _

private lemma sturmRootInduction :
    ∀ m : ℕ, 2 ≤ m →
      ∃ r : Fin (m / 2) → ℝ,
        StrictMono r ∧ (∀ j, 0 < r j) ∧ (∀ j, (padeCotDen m).eval (r j) = 0) ∧
        (∀ j, 0 < (-1 : ℝ) ^ (j.val + 1) * (padeCotDen (m + 1)).eval (r j)) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_trichotomy m 2 with hm_lt | rfl | hm_ge
    · omega
    · refine ⟨fun _ ↦ 15, fun i j hij ↦ absurd hij (by omega), fun _ ↦ by norm_num,
        fun _ ↦ by rw [padeCotDen_two]; norm_num, fun j ↦ ?_⟩
      fin_cases j
      rw [padeCotDen_three]
      norm_num
    · have hm2 : 2 ≤ m - 1 := by omega
      obtain ⟨r_prev, hmono_p, hpos_p, heval_p, hsign_next⟩ := ih (m - 1) (by omega) hm2
      have hm_eq : m = (m - 1) + 1 := by omega
      let d_prev : ℕ := (m - 1) / 2
      let d_curr : ℕ := m / 2
      have hd_prev : 1 ≤ d_prev := by dsimp [d_prev]; omega
      have hprops_prev := prod_X_sub_C_root_signs hd_prev (natDegree_padeCotDen (m - 1))
        (eval_zero_padeCotDen_pos (m - 1)) hmono_p hpos_p heval_p
      have hsign_m : ∀ j : Fin d_prev,
          0 < (-1 : ℝ) ^ (j.val + 1) * (padeCotDen m).eval (r_prev j) := fun j ↦ by
        simpa [← hm_eq] using hsign_next j
      obtain ⟨r, hr_mono, hr_pos, hr_ev, hr_lt, hr_gt⟩ :=
        exists_interlacing_roots_from_sign (by omega) r_prev hmono_p hpos_p hsign_m
      refine ⟨r, hr_mono, hr_pos, hr_ev, fun j ↦ ?_⟩
      have hm_sub : m - 1 + 2 = m + 1 := by omega
      have hrec := eval_padeCotDen_add_two (m - 1) (r j)
      rw [hm_sub, ← hm_eq, hr_ev j, mul_zero, zero_sub] at hrec
      have hprev_sign : 0 < (-1 : ℝ) ^ j.val * (padeCotDen (m - 1)).eval (r j) := by
        by_cases hj_lt : j.val < d_prev
        · refine hprops_prev.2.2.2.1 ⟨j.val, hj_lt⟩ (hr_lt j hj_lt) fun k hk ↦ ?_
          have hk_lt : k.val + 1 < d_curr := by omega
          have hk1_le : (⟨k.val + 1, hk_lt⟩ : Fin d_curr) ≤ j :=
            Fin.le_def.mpr (by dsimp; exact Nat.succ_le_of_lt hk)
          exact (hr_gt k hk_lt).trans_le (hr_mono.monotone hk1_le)
        · have hd_even : d_curr = d_prev + 1 := by dsimp [d_curr, d_prev]; omega
          have hj_last : j.val = d_prev := by omega
          have hgt_last : r_prev ⟨d_prev - 1, by omega⟩ < r j := by
            have h0 := hr_gt ⟨d_prev - 1, by omega⟩ (by dsimp; omega)
            have heq : (⟨(d_prev - 1) + 1, by omega⟩ : Fin d_curr) = j :=
              Fin.ext (by dsimp; omega)
            rwa [heq] at h0
          simpa [hj_last] using hprops_prev.2.2.2.2 hgt_last
      rw [hrec, pow_succ]
      have hrj_pos : 0 < r j := hr_pos j
      nlinarith

/-- For every `m ≥ 2`, the `m / 2` strictly ordered positive roots of `padeCotDen m`. -/
noncomputable def padeCotDenRoot (m : ℕ) (hm : 2 ≤ m) : Fin (m / 2) → ℝ :=
  Classical.choose (sturmRootInduction m hm)

private lemma padeCotDenRoot_spec {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (padeCotDenRoot m hm) ∧
      (∀ j, 0 < padeCotDenRoot m hm j) ∧
      (∀ j, (padeCotDen m).eval (padeCotDenRoot m hm j) = 0) ∧
      (∀ j, 0 < (-1 : ℝ) ^ (j.val + 1) * (padeCotDen (m + 1)).eval (padeCotDenRoot m hm j)) :=
  Classical.choose_spec (sturmRootInduction m hm)

/-- Strict monotonicity of `Polynomial.padeCotDenRoot m hm`. -/
theorem strictMono_padeCotDenRoot {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (padeCotDenRoot m hm) :=
  (padeCotDenRoot_spec hm).1

/-- Strict positivity of every root `Polynomial.padeCotDenRoot m hm j`. -/
theorem padeCotDenRoot_pos {m : ℕ} (hm : 2 ≤ m) (j : Fin (m / 2)) :
    0 < padeCotDenRoot m hm j :=
  (padeCotDenRoot_spec hm).2.1 j

/-- Root property `(padeCotDen m).eval (padeCotDenRoot m hm j) = 0`. -/
@[simp, grind =]
theorem eval_padeCotDenRoot {m : ℕ} (hm : 2 ≤ m) (j : Fin (m / 2)) :
    (padeCotDen m).eval (padeCotDenRoot m hm j) = 0 :=
  (padeCotDenRoot_spec hm).2.2.1 j

/-- Sign alternation of `padeCotDen (m + 1)` at the roots of `padeCotDen m`:
`0 < (-1)^(j + 1) * (padeCotDen (m + 1)).eval (padeCotDenRoot m hm j)`. -/
theorem eval_padeCotDen_succ_padeCotDenRoot_sign {m : ℕ} (hm : 2 ≤ m) (j : Fin (m / 2)) :
    0 < (-1 : ℝ) ^ (j.val + 1) * (padeCotDen (m + 1)).eval (padeCotDenRoot m hm j) :=
  (padeCotDenRoot_spec hm).2.2.2 j

private lemma padeCotDen_root_sign_summary {m : ℕ} (hm : 2 ≤ m) :
    padeCotDen m = C (padeCotDen m).leadingCoeff *
        ∏ i : Fin (m / 2), (X - C (padeCotDenRoot m hm i)) ∧
      0 < (-1 : ℝ) ^ (m / 2) * (padeCotDen m).leadingCoeff ∧
      (∀ j : Fin (m / 2),
        0 < (-1 : ℝ) ^ (j.val + 1) * (padeCotDen m).derivative.eval (padeCotDenRoot m hm j)) ∧
      (∀ (j : Fin (m / 2)) {w : ℝ}, w < padeCotDenRoot m hm j →
        (∀ k : Fin (m / 2), k < j → padeCotDenRoot m hm k < w) →
        0 < (-1 : ℝ) ^ j.val * (padeCotDen m).eval w) ∧
      (∀ {w : ℝ}, padeCotDenRoot m hm ⟨m / 2 - 1, by omega⟩ < w →
        0 < (-1 : ℝ) ^ (m / 2) * (padeCotDen m).eval w) :=
  prod_X_sub_C_root_signs (by omega) (natDegree_padeCotDen m) (eval_zero_padeCotDen_pos m)
    (strictMono_padeCotDenRoot hm) (padeCotDenRoot_pos hm) (eval_padeCotDenRoot hm)

/-- Linear-factor splitting of `padeCotDen m` over `ℝ[X]` for every `m ≥ 2`. -/
theorem padeCotDen_eq_leadingCoeff_mul_prod {m : ℕ} (hm : 2 ≤ m) :
    padeCotDen m = C (padeCotDen m).leadingCoeff *
      ∏ i : Fin (m / 2), (X - C (padeCotDenRoot m hm i)) :=
  (padeCotDen_root_sign_summary hm).1

/-- Exact characterization of all real roots of `padeCotDen m` for `m ≥ 2`. -/
theorem eval_padeCotDen_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (w : ℝ) :
    (padeCotDen m).eval w = 0 ↔ ∃ i : Fin (m / 2), w = padeCotDenRoot m hm i := by
  rw [padeCotDen_eq_leadingCoeff_mul_prod hm, eval_mul, eval_C, eval_prod, mul_eq_zero]
  have hlead : (padeCotDen m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (padeCotDen_ne_zero m)
  simp only [hlead, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    eval_sub, eval_X, eval_C, sub_eq_zero]

/-- Exact characterization of all complex roots of `padeCotDen m` for `m ≥ 2`. -/
theorem aeval_padeCotDen_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (z : ℂ) :
    Polynomial.aeval z (padeCotDen m) = 0 ↔
      ∃ i : Fin (m / 2), z = (padeCotDenRoot m hm i : ℂ) := by
  have hfac : Polynomial.aeval z (padeCotDen m) =
      ((padeCotDen m).leadingCoeff : ℂ) *
        ∏ i : Fin (m / 2), (z - (padeCotDenRoot m hm i : ℂ)) := by
    conv_lhs => rw [padeCotDen_eq_leadingCoeff_mul_prod hm]
    simp [map_prod, map_sub, aeval_X, aeval_C]
  rw [hfac, mul_eq_zero]
  have hlead : ((padeCotDen m).leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr (padeCotDen_ne_zero m))
  simp only [hlead, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]

/-- Sign alternation of the derivative of `padeCotDen m` at its roots:
`0 < (-1)^(j + 1) * (padeCotDen m).derivative.eval (padeCotDenRoot m hm j)`. -/
theorem eval_derivative_padeCotDenRoot_sign {m : ℕ} (hm : 2 ≤ m) (j : Fin (m / 2)) :
    0 < (-1 : ℝ) ^ (j.val + 1) * (padeCotDen m).derivative.eval (padeCotDenRoot m hm j) :=
  (padeCotDen_root_sign_summary hm).2.2.1 j

/-- Uniqueness of the `m / 2` strictly increasing roots of `padeCotDen m`. -/
theorem eq_padeCotDenRoot_of_strictMono {m : ℕ} (hm : 2 ≤ m)
    {r : Fin (m / 2) → ℝ} (hmono : StrictMono r) (heval : ∀ j, (padeCotDen m).eval (r j) = 0) :
    r = padeCotDenRoot m hm := by
  classical
  let Z : Finset ℝ := Finset.univ.image (padeCotDenRoot m hm)
  have hZ_card : Z.card = m / 2 := by
    rw [Finset.card_image_of_injective _ (strictMono_padeCotDenRoot hm).injective, Finset.card_fin]
  have hmemZ : ∀ j, r j ∈ Z := fun j ↦ by
    obtain ⟨i, hi⟩ := (eval_padeCotDen_eq_zero_iff hm (r j)).mp (heval j)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
  have hrmono_emb := Finset.orderEmbOfFin_unique hZ_card hmemZ hmono
  have hroot_emb := Finset.orderEmbOfFin_unique hZ_card
    (fun j ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) (strictMono_padeCotDenRoot hm)
  exact hrmono_emb.trans hroot_emb.symm

private lemma sturm_interlace_generic {m : ℕ} (hm : 3 ≤ m) :
    (∀ (j : Fin (m / 2)) (hj : j.val < (m - 1) / 2),
      padeCotDenRoot m (by omega) j <
        padeCotDenRoot (m - 1) (by omega) ⟨j.val, hj⟩) ∧
    (∀ (j : Fin ((m - 1) / 2)) (hj : j.val + 1 < m / 2),
      padeCotDenRoot (m - 1) (by omega) j <
        padeCotDenRoot m (by omega) ⟨j.val + 1, hj⟩) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsign : ∀ j : Fin ((m - 1) / 2),
      0 < (-1 : ℝ) ^ (j.val + 1) * (padeCotDen m).eval (padeCotDenRoot (m - 1) (by omega) j) :=
    fun j ↦ by
      simpa [← hm_eq] using
        eval_padeCotDen_succ_padeCotDenRoot_sign (m := m - 1) (by omega) j
  obtain ⟨r, hr_mono, _, hr_ev, hr_lt, hr_gt⟩ := exists_interlacing_roots_from_sign hm
    (padeCotDenRoot (m - 1) (by omega)) (strictMono_padeCotDenRoot (by omega))
    (padeCotDenRoot_pos (by omega)) hsign
  have h_eq : r = padeCotDenRoot m (by omega) :=
    eq_padeCotDenRoot_of_strictMono (by omega) hr_mono hr_ev
  subst h_eq
  exact ⟨hr_lt, hr_gt⟩

/-- Interlacing between consecutive denominators `padeCotDen (2 * N)` and `padeCotDen (2 * N - 1)`
for `N ≥ 2`:
`r_{2N, j} < r_{2N-1, j}` (`j < N - 1`) and `r_{2N-1, j} < r_{2N, j+1}` (`j < N - 1`). -/
theorem padeCotDenRoot_interlace_even {N : ℕ} (hN : 2 ≤ N) :
    (∀ (j : Fin N) (hj : j.val < N - 1),
      padeCotDenRoot (2 * N) (Nat.le_trans hN (Nat.le_mul_of_pos_left N Nat.zero_lt_two))
          ⟨j.val, (Nat.mul_div_cancel_left N Nat.zero_lt_two).symm ▸ j.isLt⟩ <
        padeCotDenRoot (2 * N - 1)
          (Nat.le_sub_one_of_lt (Nat.lt_trans (Nat.lt_succ_self 2)
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.mul_le_mul_left 2 hN))))
          ⟨j.val, Nat.lt_of_lt_of_le
            ((Nat.mul_div_cancel_left (N - 1) Nat.zero_lt_two).symm ▸ hj)
            (Nat.div_le_div_right ((Nat.mul_sub 2 N 1).symm ▸
              Nat.sub_le_sub_left (Nat.le_succ 1) (2 * N)))⟩) ∧
    (∀ j : Fin (N - 1),
      padeCotDenRoot (2 * N - 1)
          (Nat.le_sub_one_of_lt (Nat.lt_trans (Nat.lt_succ_self 2)
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.mul_le_mul_left 2 hN))))
          ⟨j.val, Nat.lt_of_lt_of_le
            ((Nat.mul_div_cancel_left (N - 1) Nat.zero_lt_two).symm ▸ j.isLt)
            (Nat.div_le_div_right ((Nat.mul_sub 2 N 1).symm ▸
              Nat.sub_le_sub_left (Nat.le_succ 1) (2 * N)))⟩ <
        padeCotDenRoot (2 * N) (Nat.le_trans hN (Nat.le_mul_of_pos_left N Nat.zero_lt_two))
          ⟨j.val + 1, (Nat.mul_div_cancel_left N Nat.zero_lt_two).symm ▸
            Nat.add_lt_of_lt_sub j.isLt⟩) := by
  have h := sturm_interlace_generic (m := 2 * N) (by omega)
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
  · have hj_prev : j.val < (2 * N - 1) / 2 := by omega
    exact h.1 ⟨j.val, by omega⟩ hj_prev
  · have hj_curr : j.val + 1 < (2 * N) / 2 := by omega
    exact h.2 ⟨j.val, by omega⟩ hj_curr

/-- Interlacing between consecutive denominators `padeCotDen (2 * N + 1)` and `padeCotDen (2 * N)`
for `N ≥ 1`:
`r_{2N+1, j} < r_{2N, j}` (`j < N`) and `r_{2N, j} < r_{2N+1, j+1}` (`j + 1 < N`). -/
theorem padeCotDenRoot_interlace_odd {N : ℕ} (hN : 1 ≤ N) :
    (∀ j : Fin N,
      padeCotDenRoot (2 * N + 1) (Nat.le_succ_of_le (Nat.mul_le_mul_left 2 hN))
          ⟨j.val, Nat.lt_of_lt_of_le
            ((Nat.mul_div_cancel_left N Nat.zero_lt_two).symm ▸ j.isLt)
            (Nat.div_le_div_right (Nat.le_succ (2 * N)))⟩ <
        padeCotDenRoot (2 * N) (Nat.mul_le_mul_left 2 hN)
          ⟨j.val, (Nat.mul_div_cancel_left N Nat.zero_lt_two).symm ▸ j.isLt⟩) ∧
    (∀ (j : Fin N) (hj : j.val + 1 < N),
      padeCotDenRoot (2 * N) (Nat.mul_le_mul_left 2 hN)
          ⟨j.val, (Nat.mul_div_cancel_left N Nat.zero_lt_two).symm ▸ j.isLt⟩ <
        padeCotDenRoot (2 * N + 1) (Nat.le_succ_of_le (Nat.mul_le_mul_left 2 hN))
          ⟨j.val + 1, Nat.lt_of_lt_of_le
            ((Nat.mul_div_cancel_left N Nat.zero_lt_two).symm ▸ hj)
            (Nat.div_le_div_right (Nat.le_succ (2 * N)))⟩) := by
  have h := sturm_interlace_generic (m := 2 * N + 1) (by omega)
  have hdiv : (2 * N + 1 - 1) / 2 = N := by omega
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · have hj_prev : j.val < (2 * N + 1 - 1) / 2 := by rw [hdiv]; exact j.isLt
    exact h.1 ⟨j.val, by omega⟩ hj_prev
  · have hj_curr : j.val + 1 < (2 * N + 1) / 2 := by omega
    exact h.2 ⟨j.val, by omega⟩ hj_curr

/-- The `N` strictly increasing simple positive poles $\widetilde{B}_0(N) < \cdots <
\widetilde{B}_{N-1}(N)$ of the diagonal cotangent Padé denominator $Q_{2N}(w)$. -/
noncomputable def padeCotPole (N : ℕ) : Fin N → ℝ :=
  if hN : 1 ≤ N then
    fun i ↦ padeCotDenRoot (2 * N) (Nat.mul_le_mul_left 2 hN)
      ⟨i.val, (Nat.mul_div_cancel_left N Nat.zero_lt_two).symm ▸ i.isLt⟩
  else fun i ↦ Fin.elim0 (Fin.cast (Nat.eq_zero_of_not_pos hN) i)

/-- Identification $\widetilde{B}_i(N) = r_{2N, i}$ for every $N \ge 1$ and
$i : \mathrm{Fin}\,N$. -/
theorem padeCotPole_eq_padeCotDenRoot {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    padeCotPole N i = padeCotDenRoot (2 * N) (Nat.mul_le_mul_left 2 hN)
      ⟨i.val, (Nat.mul_div_cancel_left N Nat.zero_lt_two).symm ▸ i.isLt⟩ := by
  rw [padeCotPole, dite_eq_left hN]

/-- `ℕ`-indexed totalized accessor for the Padé poles `padeCotPole N`:
returns `padeCotPole N ⟨i, h⟩` for `i < N` and `0` otherwise. -/
noncomputable def padeCotPoleNat (N i : ℕ) : ℝ :=
  if h : i < N then padeCotPole N ⟨i, h⟩ else 0

/-- Definitional unfolding of `Polynomial.padeCotPoleNat`. -/
theorem padeCotPoleNat_def (N i : ℕ) :
    padeCotPoleNat N i = if h : i < N then padeCotPole N ⟨i, h⟩ else 0 := by rfl

/-- In-range evaluation `padeCotPoleNat N i = padeCotPole N ⟨i, h⟩` for `i < N`. -/
@[simp, grind =]
theorem padeCotPoleNat_of_lt {N i : ℕ} (h : i < N) :
    padeCotPoleNat N i = padeCotPole N ⟨i, h⟩ := by
  exact dite_eq_left h

/-- Out-of-range default `padeCotPoleNat N i = 0` for `N ≤ i`. -/
@[simp, grind =]
theorem padeCotPoleNat_of_ge {N i : ℕ} (h : N ≤ i) :
    padeCotPoleNat N i = 0 := by
  exact dite_eq_right (not_lt_of_ge h)

/-- Strict monotonicity of `Polynomial.padeCotPole N` for every `N : ℕ`. -/
theorem strictMono_padeCotPole (N : ℕ) : StrictMono (padeCotPole N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro i; exact Fin.elim0 i
  · intro i j hij
    rw [padeCotPole_eq_padeCotDenRoot hN i, padeCotPole_eq_padeCotDenRoot hN j]
    exact strictMono_padeCotDenRoot (by omega) (Fin.lt_def.mpr hij)

/-- Strict positivity of every Padé pole `Polynomial.padeCotPole N i`. -/
theorem padeCotPole_pos (N : ℕ) (i : Fin N) : 0 < padeCotPole N i := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [padeCotPole_eq_padeCotDenRoot hN i]
  exact padeCotDenRoot_pos (by omega) _

/-- Nonzero property of every Padé pole `Polynomial.padeCotPole N i`. -/
theorem padeCotPole_ne_zero (N : ℕ) (i : Fin N) : padeCotPole N i ≠ 0 :=
  (padeCotPole_pos N i).ne'

/-- Root property `(padeCotDen (2 * N)).eval (padeCotPole N i) = 0`. -/
@[simp, grind =]
theorem eval_padeCotPole (N : ℕ) (i : Fin N) :
    (padeCotDen (2 * N)).eval (padeCotPole N i) = 0 := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [padeCotPole_eq_padeCotDenRoot hN i]
  exact eval_padeCotDenRoot (by omega) _

/-- Linear-factor factorization of the diagonal denominator `padeCotDen (2 * N)` over `ℝ[X]`
for every `N : ℕ`: `Q_{2N} = C ((-1)^N) * ∏ i : Fin N, (X - C (padeCotPole N i))`. -/
theorem padeCotDen_two_mul_eq_prod (N : ℕ) :
    padeCotDen (2 * N) = C ((-1 : ℝ) ^ N) * ∏ i : Fin N, (X - C (padeCotPole N i)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsum := padeCotDen_eq_leadingCoeff_mul_prod (m := 2 * N) (by omega)
    have hlead : (padeCotDen (2 * N)).leadingCoeff = (-1 : ℝ) ^ N := by
      rw [leadingCoeff, natDegree_padeCotDen, Nat.mul_div_cancel_left _ two_pos,
        coeff_padeCotDen_self]
    rw [hsum, hlead]
    congr 1
    have heq : N = (2 * N) / 2 := (Nat.mul_div_cancel_left N two_pos).symm
    have hcast := Fin.prod_congr' (fun i ↦ X - C (padeCotDenRoot (2 * N) (by omega) i)) heq
    rw [← hcast]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [padeCotPole_eq_padeCotDenRoot hN i]
    rfl

/-- Exact characterization of real roots of `padeCotDen (2 * N)` for all `N : ℕ`. -/
theorem eval_padeCotDen_two_mul_eq_zero_iff (N : ℕ) (w : ℝ) :
    (padeCotDen (2 * N)).eval w = 0 ↔ ∃ i : Fin N, w = padeCotPole N i := by
  rw [padeCotDen_two_mul_eq_prod N, eval_mul, eval_C, eval_prod, mul_eq_zero]
  have hsign : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [hsign, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    eval_sub, eval_X, eval_C, sub_eq_zero]

/-- Exact characterization of complex roots of `padeCotDen (2 * N)` for all `N : ℕ`. -/
theorem aeval_padeCotDen_two_mul_eq_zero_iff (N : ℕ) (z : ℂ) :
    Polynomial.aeval z (padeCotDen (2 * N)) = 0 ↔ ∃ i : Fin N, z = (padeCotPole N i : ℂ) := by
  have hfac : Polynomial.aeval z (padeCotDen (2 * N)) =
      ((-1 : ℂ) ^ N) * ∏ i : Fin N, (z - (padeCotPole N i : ℂ)) := by
    conv_lhs => rw [padeCotDen_two_mul_eq_prod N]
    simp [map_prod, map_sub, aeval_X, aeval_C]
  rw [hfac, mul_eq_zero]
  have hsign : (-1 : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [hsign, false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]

/-- Sign alternation of `(padeCotDen (2 * N)).derivative` at `padeCotPole N i`:
`0 < (-1)^(i + 1) * (padeCotDen (2 * N)).derivative.eval (padeCotPole N i)`. -/
theorem eval_derivative_padeCotPole_sign (N : ℕ) (i : Fin N) :
    0 < (-1 : ℝ) ^ (i.val + 1) * (padeCotDen (2 * N)).derivative.eval (padeCotPole N i) := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [padeCotPole_eq_padeCotDenRoot hN i]
  exact eval_derivative_padeCotDenRoot_sign (m := 2 * N) (by omega)
    ⟨i.val, by rw [Nat.mul_div_cancel_left _ two_pos]; exact i.isLt⟩

/-- Sign alternation of `padeCotDen (2 * N + 1)` at `padeCotPole N i`:
`0 < (-1)^(i + 1) * (padeCotDen (2 * N + 1)).eval (padeCotPole N i)`. -/
theorem eval_padeCotDen_succ_padeCotPole_sign (N : ℕ) (i : Fin N) :
    0 < (-1 : ℝ) ^ (i.val + 1) * (padeCotDen (2 * N + 1)).eval (padeCotPole N i) := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [padeCotPole_eq_padeCotDenRoot hN i]
  exact eval_padeCotDen_succ_padeCotDenRoot_sign (m := 2 * N) (by omega)
    ⟨i.val, by rw [Nat.mul_div_cancel_left _ two_pos]; exact i.isLt⟩

/-- Simplicity of every root `padeCotPole N i` of `padeCotDen (2 * N)`. -/
theorem eval_derivative_padeCotPole_ne_zero (N : ℕ) (i : Fin N) :
    (padeCotDen (2 * N)).derivative.eval (padeCotPole N i) ≠ 0 := by
  intro h0
  have hs := eval_derivative_padeCotPole_sign N i
  rw [h0, mul_zero] at hs
  exact lt_irrefl 0 hs

/-! ### 2. Partial-fraction decomposition and strictly positive residues -/

/-- Partial-fraction residue
$\widetilde{A}_i(N) = P_{2N}(\widetilde{B}_i(N)) / Q_{2N}'(\widetilde{B}_i(N))$
at the $i$-th Padé pole $\widetilde{B}_i(N)$ of $P_{2N} / Q_{2N}$. -/
noncomputable def padeCotResidue (N : ℕ) (i : Fin N) : ℝ :=
  (padeCotNum (2 * N)).eval (padeCotPole N i) /
    (padeCotDen (2 * N)).derivative.eval (padeCotPole N i)

/-- Definitional unfolding of `Polynomial.padeCotResidue`. -/
theorem padeCotResidue_def (N : ℕ) (i : Fin N) :
    padeCotResidue N i =
      (padeCotNum (2 * N)).eval (padeCotPole N i) /
        (padeCotDen (2 * N)).derivative.eval (padeCotPole N i) := by rfl

/-- `ℕ`-indexed totalized accessor for the Padé residues `padeCotResidue N`:
returns `padeCotResidue N ⟨i, h⟩` for `i < N` and `0` otherwise. -/
noncomputable def padeCotResidueNat (N i : ℕ) : ℝ :=
  if h : i < N then padeCotResidue N ⟨i, h⟩ else 0

/-- Definitional unfolding of `Polynomial.padeCotResidueNat`. -/
theorem padeCotResidueNat_def (N i : ℕ) :
    padeCotResidueNat N i = if h : i < N then padeCotResidue N ⟨i, h⟩ else 0 := by rfl

/-- In-range evaluation `padeCotResidueNat N i = padeCotResidue N ⟨i, h⟩` for `i < N`. -/
@[simp, grind =]
theorem padeCotResidueNat_of_lt {N i : ℕ} (h : i < N) :
    padeCotResidueNat N i = padeCotResidue N ⟨i, h⟩ := by
  exact dite_eq_left h

/-- Out-of-range default `padeCotResidueNat N i = 0` for `N ≤ i`. -/
@[simp, grind =]
theorem padeCotResidueNat_of_ge {N i : ℕ} (h : N ≤ i) :
    padeCotResidueNat N i = 0 := by
  exact dite_eq_right (not_lt_of_ge h)

/-- Wronskian representation of the Padé residue:
`padeCotResidue N i = (padeCotPole N i) ^ (2 * N + 1) /`
`((padeCotDen (2 * N + 1)).eval (padeCotPole N i) *`
`(padeCotDen (2 * N)).derivative.eval (padeCotPole N i))`. -/
theorem padeCotResidue_eq (N : ℕ) (i : Fin N) :
    padeCotResidue N i =
      (padeCotPole N i) ^ (2 * N + 1) /
        ((padeCotDen (2 * N + 1)).eval (padeCotPole N i) *
          (padeCotDen (2 * N)).derivative.eval (padeCotPole N i)) := by
  have hw := congrArg (eval (padeCotPole N i)) (padeCotNum_succ_mul_padeCotDen_sub (2 * N))
  simp only [eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_padeCotPole, mul_zero,
    zero_sub] at hw
  have hprod : (padeCotNum (2 * N)).eval (padeCotPole N i) *
      (padeCotDen (2 * N + 1)).eval (padeCotPole N i) = (padeCotPole N i) ^ (2 * N + 1) := by
    linarith
  have hden_ne : (padeCotDen (2 * N + 1)).eval (padeCotPole N i) ≠ 0 := by
    intro h0
    have hs := eval_padeCotDen_succ_padeCotPole_sign N i
    rw [h0, mul_zero] at hs
    exact lt_irrefl 0 hs
  have hder_ne : (padeCotDen (2 * N)).derivative.eval (padeCotPole N i) ≠ 0 :=
    eval_derivative_padeCotPole_ne_zero N i
  rw [padeCotResidue_def, div_eq_div_iff hder_ne (mul_ne_zero hden_ne hder_ne)]
  calc (padeCotNum (2 * N)).eval (padeCotPole N i) *
        ((padeCotDen (2 * N + 1)).eval (padeCotPole N i) *
          (padeCotDen (2 * N)).derivative.eval (padeCotPole N i))
      = ((padeCotNum (2 * N)).eval (padeCotPole N i) *
          (padeCotDen (2 * N + 1)).eval (padeCotPole N i)) *
          (padeCotDen (2 * N)).derivative.eval (padeCotPole N i) := by ring
    _ = (padeCotPole N i) ^ (2 * N + 1) *
          (padeCotDen (2 * N)).derivative.eval (padeCotPole N i) := by rw [hprod]

/-- Strict positivity of every Padé residue `Polynomial.padeCotResidue N i`. -/
theorem padeCotResidue_pos (N : ℕ) (i : Fin N) : 0 < padeCotResidue N i := by
  rw [padeCotResidue_eq]
  have hnum : 0 < (padeCotPole N i) ^ (2 * N + 1) := pow_pos (padeCotPole_pos N i) _
  have h1 := eval_padeCotDen_succ_padeCotPole_sign N i
  have h2 := eval_derivative_padeCotPole_sign N i
  have hsq : ((-1 : ℝ) ^ (i.val + 1)) ^ 2 = 1 := by rw [← pow_mul]; norm_num
  have hden : 0 < (padeCotDen (2 * N + 1)).eval (padeCotPole N i) *
      (padeCotDen (2 * N)).derivative.eval (padeCotPole N i) := by
    have hm : 0 < ((-1 : ℝ) ^ (i.val + 1) * (padeCotDen (2 * N + 1)).eval (padeCotPole N i)) *
        ((-1 : ℝ) ^ (i.val + 1) * (padeCotDen (2 * N)).derivative.eval (padeCotPole N i)) :=
      mul_pos h1 h2
    nlinarith [hsq]
  exact div_pos hnum hden

private lemma padeCotRem_eq_lagrange_sum (N : ℕ) :
    padeCotRem N = ∑ i : Fin N, C (padeCotResidue N i) *
      (C ((-1 : ℝ) ^ N) * ∏ j ∈ Finset.univ.erase i, (X - C (padeCotPole N j))) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hinj : Set.InjOn (padeCotPole N) (Finset.univ : Finset (Fin N)) :=
      fun a _ b _ h ↦ (strictMono_padeCotPole N).injective h
    have hdeg_lt : (padeCotRem N).degree < ((Finset.univ : Finset (Fin N)).card : WithBot ℕ) := by
      rw [Finset.card_fin]
      exact degree_padeCotRem_lt hN
    have hrem_interp := Lagrange.eq_interpolate hinj hdeg_lt
    have hev_rem : ∀ i : Fin N, (padeCotRem N).eval (padeCotPole N i) =
        (padeCotNum (2 * N)).eval (padeCotPole N i) := fun i ↦ by
      rw [padeCotRem_def, eval_sub, eval_mul, eval_C, eval_padeCotPole, mul_zero, sub_zero]
    have hderiv_fac : ∀ i : Fin N,
        (padeCotDen (2 * N)).derivative.eval (padeCotPole N i) =
          (-1 : ℝ) ^ N * ∏ j ∈ Finset.univ.erase i, (padeCotPole N i - padeCotPole N j) :=
      fun i ↦ by
        conv_lhs => rw [padeCotDen_two_mul_eq_prod N, derivative_C_mul, eval_mul, eval_C]
        congr 1
        have hnodal : (∏ j : Fin N, (X - C (padeCotPole N j))) =
            Lagrange.nodal Finset.univ (padeCotPole N) := rfl
        rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i),
          Lagrange.eval_nodal]
    conv_lhs => rw [hrem_interp, Lagrange.interpolate_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnodal_ne : (∏ j ∈ Finset.univ.erase i, (padeCotPole N i - padeCotPole N j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Finset.mem_erase] at hj
      exact sub_ne_zero.mpr (fun h ↦ hj.1 ((strictMono_padeCotPole N).injective h).symm)
    have hsign_ne : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
    have hres_eq : (padeCotRem N).eval (padeCotPole N i) /
        ∏ j ∈ Finset.univ.erase i, (padeCotPole N i - padeCotPole N j) =
        padeCotResidue N i * (-1 : ℝ) ^ N := by
      rw [hev_rem i, padeCotResidue_def, hderiv_fac i]
      field_simp [hnodal_ne, hsign_ne]
    rw [hres_eq, map_mul]
    ring

/-- **Complex partial-fraction decomposition** of the diagonal cotangent Padé approximant
$P_{2N}(z) / Q_{2N}(z)$ for all $N \in \mathbb{N}$:
if `z ≠ (padeCotPole N i : ℂ)` for every `i : Fin N`, then
`Polynomial.aeval z (padeCotNum (2 * N)) / Polynomial.aeval z (padeCotDen (2 * N)) =`
`(padeCotConstTerm N : ℂ) + ∑ i : Fin N, (padeCotResidue N i : ℂ) / (z - (padeCotPole N i : ℂ))`. -/
theorem aeval_padeCotNum_div_padeCotDen_eq_partialFractions (N : ℕ) {z : ℂ}
    (hz : ∀ i : Fin N, z ≠ (padeCotPole N i : ℂ)) :
    Polynomial.aeval z (padeCotNum (2 * N)) / Polynomial.aeval z (padeCotDen (2 * N)) =
      (padeCotConstTerm N : ℂ) +
        ∑ i : Fin N, (padeCotResidue N i : ℂ) / (z - (padeCotPole N i : ℂ)) := by
  classical
  have hQne : Polynomial.aeval z (padeCotDen (2 * N)) ≠ 0 := by
    rw [ne_eq, aeval_padeCotDen_two_mul_eq_zero_iff]
    rintro ⟨i, rfl⟩
    exact hz i rfl
  have hrem_eval : Polynomial.aeval z (padeCotRem N) =
      Polynomial.aeval z (padeCotDen (2 * N)) *
        ∑ i : Fin N, (padeCotResidue N i : ℂ) / (z - (padeCotPole N i : ℂ)) := by
    conv_lhs => rw [padeCotRem_eq_lagrange_sum N]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hQfac : Polynomial.aeval z (padeCotDen (2 * N)) =
        (-1 : ℂ) ^ N * ((z - (padeCotPole N i : ℂ)) *
          ∏ j ∈ Finset.univ.erase i, (z - (padeCotPole N j : ℂ))) := by
      conv_lhs => rw [padeCotDen_two_mul_eq_prod N]
      simp only [map_mul, aeval_C, Complex.coe_algebraMap, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, map_prod, map_sub, aeval_X]
      rw [Finset.mul_prod_erase Finset.univ (fun j ↦ z - (padeCotPole N j : ℂ))
        (Finset.mem_univ i)]
    have hzi : z - (padeCotPole N i : ℂ) ≠ 0 := sub_ne_zero.mpr (hz i)
    simp only [map_mul, aeval_C, Complex.coe_algebraMap, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, map_prod, map_sub, aeval_X]
    rw [hQfac]
    field_simp [hzi]
  rw [padeCotNum_two_mul_eq N, map_add, map_mul, aeval_C, Complex.coe_algebraMap, hrem_eval]
  have hmul : (padeCotConstTerm N : ℂ) * Polynomial.aeval z (padeCotDen (2 * N)) +
      Polynomial.aeval z (padeCotDen (2 * N)) *
        ∑ i : Fin N, (padeCotResidue N i : ℂ) / (z - (padeCotPole N i : ℂ)) =
      ((padeCotConstTerm N : ℂ) +
        ∑ i : Fin N, (padeCotResidue N i : ℂ) / (z - (padeCotPole N i : ℂ))) *
        Polynomial.aeval z (padeCotDen (2 * N)) := by ring
  rw [hmul, mul_div_cancel_right₀ _ hQne]

private lemma aeval_ofReal_eq (P : ℝ[X]) (w : ℝ) :
    Polynomial.aeval (w : ℂ) P = ((P.eval w : ℝ) : ℂ) := by
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  push_cast; rfl

/-- **Real partial-fraction decomposition** of the diagonal cotangent Padé approximant
$P_{2N}(w) / Q_{2N}(w)$ for all $N \in \mathbb{N}$:
if `w ≠ padeCotPole N i` for every `i : Fin N`, then
`(padeCotNum (2 * N)).eval w / (padeCotDen (2 * N)).eval w =`
`padeCotConstTerm N + ∑ i : Fin N, padeCotResidue N i / (w - padeCotPole N i)`. -/
theorem padeCotNum_div_padeCotDen_eq_partialFractions (N : ℕ) {w : ℝ}
    (hw : ∀ i : Fin N, w ≠ padeCotPole N i) :
    (padeCotNum (2 * N)).eval w / (padeCotDen (2 * N)).eval w =
      padeCotConstTerm N + ∑ i : Fin N, padeCotResidue N i / (w - padeCotPole N i) := by
  have hc := aeval_padeCotNum_div_padeCotDen_eq_partialFractions N (z := (w : ℂ))
    fun i h ↦ hw i (Complex.ofReal_inj.mp h)
  rw [aeval_ofReal_eq, aeval_ofReal_eq] at hc
  exact Complex.ofReal_inj.mp (by push_cast; exact hc)

/-! ### 3. Closed-form low-order evaluations and odd-index obstruction -/

/-- Exact Euclidean division remainder at order `N = 1`: `padeCotRem 1 = -C 75`. -/
theorem padeCotRem_one : padeCotRem 1 = -C 75 := by
  rw [padeCotRem_def, show 2 * 1 = 2 from rfl, padeCotNum_two, padeCotConstTerm_one, padeCotDen_two]
  simp only [map_ofNat]; ring

/-- Exact Euclidean division remainder at order `N = 2`: `padeCotRem 2 = C 1155 * X - C 13230`. -/
theorem padeCotRem_two : padeCotRem 2 = C 1155 * X - C 13230 := by
  rw [padeCotRem_def, show 2 * 2 = 4 from rfl, padeCotNum_four, padeCotConstTerm_two,
    padeCotDen_four]
  simp only [map_ofNat]; ring

/-- Exact pole evaluation at order `N = 1`: `padeCotPoleNat 1 0 = 15`. -/
theorem padeCotPoleNat_one_zero : padeCotPoleNat 1 0 = 15 := by
  rw [padeCotPoleNat_of_lt zero_lt_one]
  have h0 : padeCotPole 1 = fun i ↦ padeCotDenRoot 2 (by omega)
      ⟨i.val, by rw [show (2 : ℕ) / 2 = 1 from rfl]; exact i.isLt⟩ := by
    funext i
    exact padeCotPole_eq_padeCotDenRoot le_rfl i
  have h : (fun _ : Fin 1 ↦ (15 : ℝ)) = padeCotPole 1 := by
    rw [h0]
    refine eq_padeCotDenRoot_of_strictMono (m := 2) (by omega)
      (fun i j hij ↦ absurd hij (by omega)) fun _ ↦ ?_
    rw [padeCotDen_two]; norm_num
  exact (congrFun h 0).symm

/-- Exact residue evaluation at order `N = 1`: `padeCotResidueNat 1 0 = 75`. -/
theorem padeCotResidueNat_one_zero : padeCotResidueNat 1 0 = 75 := by
  rw [padeCotResidueNat_of_lt zero_lt_one, padeCotResidue_def]
  have hp : padeCotPole 1 ⟨0, zero_lt_one⟩ = 15 := by
    simpa [padeCotPoleNat_of_lt] using padeCotPoleNat_one_zero
  have hder : (padeCotDen 2).derivative = -1 := by
    rw [padeCotDen_two, derivative_sub, derivative_ofNat, derivative_X, zero_sub]
  rw [show 2 * 1 = 2 from rfl, hp, padeCotNum_two, hder]
  norm_num

private lemma padeCotPole_two_eq :
    padeCotPole 2 = ![((105 - Real.sqrt 7245) / 2), ((105 + Real.sqrt 7245) / 2)] := by
  have hdisc : (0 : ℝ) < Real.sqrt 7245 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 7245 ^ 2 = 7245 := Real.sq_sqrt (by norm_num)
  have h0 : padeCotPole 2 = fun i ↦ padeCotDenRoot 4 (by omega)
      ⟨i.val, by rw [show (4 : ℕ) / 2 = 2 from rfl]; exact i.isLt⟩ := by
    funext i
    exact padeCotPole_eq_padeCotDenRoot (by omega) i
  rw [h0]
  symm
  refine eq_padeCotDenRoot_of_strictMono (m := 4) (by omega) ?_ ?_
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    dsimp; linarith
  · intro i
    fin_cases i
    · rw [padeCotDen_four]
      simp only [Fin.zero_eta, Matrix.cons_val_zero, eval_add, eval_sub,
        eval_ofNat, eval_mul, eval_C, eval_X, eval_pow]
      nlinarith [hsq]
    · rw [padeCotDen_four]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        eval_add, eval_sub, eval_ofNat, eval_mul, eval_C, eval_X, eval_pow]
      nlinarith [hsq]

/-- Exact first pole at order `N = 2`: `padeCotPoleNat 2 0 = (105 - Real.sqrt 7245) / 2`. -/
theorem padeCotPoleNat_two_zero : padeCotPoleNat 2 0 = (105 - Real.sqrt 7245) / 2 := by
  rw [padeCotPoleNat_of_lt (by omega : 0 < 2), padeCotPole_two_eq]; rfl

/-- Exact second pole at order `N = 2`: `padeCotPoleNat 2 1 = (105 + Real.sqrt 7245) / 2`. -/
theorem padeCotPoleNat_two_one : padeCotPoleNat 2 1 = (105 + Real.sqrt 7245) / 2 := by
  rw [padeCotPoleNat_of_lt (by omega : 1 < 2), padeCotPole_two_eq]; rfl

private lemma sqrt_7245_bounds : (85.1 : ℝ) < Real.sqrt 7245 ∧ Real.sqrt 7245 < 85.12 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Rational enclosure `9.94 < padeCotPoleNat 2 0 < 9.95`. -/
theorem padeCotPoleNat_two_zero_bounds :
    (9.94 : ℝ) < padeCotPoleNat 2 0 ∧ padeCotPoleNat 2 0 < 9.95 := by
  rw [padeCotPoleNat_two_zero]
  obtain ⟨hlo, hhi⟩ := sqrt_7245_bounds
  constructor <;> linarith

/-- Rational enclosure `95.05 < padeCotPoleNat 2 1 < 95.06`. -/
theorem padeCotPoleNat_two_one_bounds :
    (95.05 : ℝ) < padeCotPoleNat 2 1 ∧ padeCotPoleNat 2 1 < 95.06 := by
  rw [padeCotPoleNat_two_one]
  obtain ⟨hlo, hhi⟩ := sqrt_7245_bounds
  constructor <;> linarith

private lemma derivative_padeCotDen_four : (padeCotDen 4).derivative = C 2 * X - C 105 := by
  rw [padeCotDen_four, derivative_add, derivative_sub, derivative_ofNat, derivative_C_mul_X,
    derivative_X_pow]
  push_cast; ring

/-- Exact first residue at order `N = 2`:
`padeCotResidueNat 2 0 = 1155 / 2 - 301 * Real.sqrt 7245 / 46`. -/
theorem padeCotResidueNat_two_zero :
    padeCotResidueNat 2 0 = 1155 / 2 - 301 * Real.sqrt 7245 / 46 := by
  rw [padeCotResidueNat_of_lt (by omega : 0 < 2), padeCotResidue_def]
  have hp : padeCotPole 2 ⟨0, by omega⟩ = (105 - Real.sqrt 7245) / 2 := by
    simpa [padeCotPoleNat_of_lt] using padeCotPoleNat_two_zero
  have hsq : Real.sqrt 7245 ^ 2 = 7245 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 7245 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show 2 * 2 = 4 from rfl, hp, padeCotNum_four, derivative_padeCotDen_four]
  simp only [eval_add, eval_sub, eval_ofNat, eval_mul, eval_C, eval_X, eval_pow]
  field_simp [hsqrt_ne]
  nlinarith [hsq]

/-- Exact second residue at order `N = 2`:
`padeCotResidueNat 2 1 = 1155 / 2 + 301 * Real.sqrt 7245 / 46`. -/
theorem padeCotResidueNat_two_one :
    padeCotResidueNat 2 1 = 1155 / 2 + 301 * Real.sqrt 7245 / 46 := by
  rw [padeCotResidueNat_of_lt (by omega : 1 < 2), padeCotResidue_def]
  have hp : padeCotPole 2 ⟨1, by omega⟩ = (105 + Real.sqrt 7245) / 2 := by
    simpa [padeCotPoleNat_of_lt] using padeCotPoleNat_two_one
  have hsq : Real.sqrt 7245 ^ 2 = 7245 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 7245 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show 2 * 2 = 4 from rfl, hp, padeCotNum_four, derivative_padeCotDen_four]
  simp only [eval_add, eval_sub, eval_ofNat, eval_mul, eval_C, eval_X, eval_pow]
  field_simp [hsqrt_ne]
  nlinarith [hsq]

/-- **Complex odd-index `m = 1` obstruction**: for any complex constant `C₀ : ℂ`, pole count
`n : ℕ`, residues `A : Fin n → ℂ`, and poles `B : Fin n → ℂ`, there exists a real point `w : ℝ`
avoiding every `B i` at which `P_1(w) / Q_1(w) ≠ C₀ + ∑ i, A i / (w - B i)`. -/
theorem exists_real_ne_partialFractions_padeCot_one (C₀ : ℂ) {n : ℕ} (A B : Fin n → ℂ) :
    ∃ w : ℝ, (∀ i : Fin n, (w : ℂ) ≠ B i) ∧
      Polynomial.aeval (w : ℂ) (padeCotNum 1) / Polynomial.aeval (w : ℂ) (padeCotDen 1) ≠
        C₀ + ∑ i : Fin n, A i / ((w : ℂ) - B i) := by
  let S_B : ℝ := ∑ i : Fin n, ‖B i‖
  let S_A : ℝ := ∑ i : Fin n, ‖A i‖
  let M : ℝ := S_B + S_A + ‖C₀‖ + 10
  let w : ℝ := 3 * (M + 1)
  have hSB_nn : 0 ≤ S_B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hSA_nn : 0 ≤ S_A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hw_nn : 0 ≤ w := by dsimp [w]; positivity
  have hw_gt_B : ∀ i : Fin n, ‖B i‖ + 1 ≤ w := fun i ↦ by
    have hbi : ‖B i‖ ≤ S_B := Finset.single_le_sum (fun j _ ↦ norm_nonneg (B j)) (Finset.mem_univ i)
    dsimp [w, M]; linarith [norm_nonneg C₀]
  have hden_ge : ∀ i : Fin n, 1 ≤ ‖(w : ℂ) - B i‖ := fun i ↦ by
    have htri := norm_sub_norm_le (w : ℂ) (B i)
    rw [Complex.norm_real, Real.norm_of_nonneg hw_nn] at htri
    linarith [hw_gt_B i]
  refine ⟨w, fun i heq ↦ ?_, fun h_eq ↦ ?_⟩
  · have h0 := hden_ge i
    rw [heq, sub_self, norm_zero] at h0
    linarith
  · have hlhs :
        Polynomial.aeval (w : ℂ) (padeCotNum 1) / Polynomial.aeval (w : ℂ) (padeCotDen 1) =
          1 - (w : ℂ) / 3 := by
      rw [padeCotNum_one, padeCotDen_one]
      simp only [map_sub, map_ofNat, aeval_X]
      ring
    have hterm_le : ∀ i : Fin n, ‖A i / ((w : ℂ) - B i)‖ ≤ ‖A i‖ := fun i ↦ by
      rw [norm_div]
      exact div_le_self (norm_nonneg _) (hden_ge i)
    have hrhs_le : ‖C₀ + ∑ i : Fin n, A i / ((w : ℂ) - B i)‖ ≤ ‖C₀‖ + S_A :=
      (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hterm_le i)) _)
    have hw_norm : ‖(1 : ℂ) - (w : ℂ) / 3‖ = M := by
      have hcast : (1 : ℂ) - (w : ℂ) / 3 = ((-M : ℝ) : ℂ) := by
        dsimp [w]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hM_nn]
    have hM_le : M ≤ ‖C₀‖ + S_A := by rw [← hw_norm, ← hlhs, h_eq]; exact hrhs_le
    dsimp [M] at hM_le
    linarith

/-- **Real odd-index `m = 1` obstruction**: `P_1(w) / Q_1(w) = 1 - w / 3` admits no real
partial-fraction expansion `C₀ + ∑ i, A i / (w - B i)`. -/
theorem not_exists_partialFractions_padeCot_one :
    ¬ ∃ (C₀ : ℝ) (n : ℕ) (A B : Fin n → ℝ), ∀ w : ℝ, (∀ i, w ≠ B i) →
      (padeCotNum 1).eval w / (padeCotDen 1).eval w = C₀ + ∑ i : Fin n, A i / (w - B i) := by
  rintro ⟨C₀, n, A, B, h⟩
  obtain ⟨w, hw_ne, hw_neq⟩ := exists_real_ne_partialFractions_padeCot_one (C₀ : ℂ)
    (fun i ↦ (A i : ℂ)) (fun i ↦ (B i : ℂ))
  apply hw_neq
  have hreal := h w fun i hEq ↦ hw_ne i (by exact_mod_cast hEq)
  rw [aeval_ofReal_eq, aeval_ofReal_eq]
  exact_mod_cast hreal

end Polynomial
