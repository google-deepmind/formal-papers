module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.EffectiveBertini
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.HenselLift
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ReducibleCurveBound
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.SliceMoments
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Algebra.MvPolynomial.Funext

/-!
# Proof of the Cafure--Matera Affine Hypersurface Point-Count Theorem

This module proves the Cafure--Matera point-count bound under standard Lean axioms for every
finite field $F$,
every finite variable index type $\sigma$ with $|\sigma| \ge 2$, and every absolutely irreducible
polynomial $f \in F[X_\sigma]$ of total degree $\delta \ge 2$:
$$
\bigl||V_F(f)| - |F|^{|\sigma| - 1}\bigr|
  \le (\delta - 1)(\delta - 2)\, |F|^{|\sigma| - 3/2} + 5\, \delta^{13/3}\, |F|^{|\sigma| - 2}.
$$

The proof combines:
1. Dimension $2$ directly from `PlaneCurveBound`.
2. Three field-size regimes for $n = m + 1 \ge 3$ after applying `exists_monic_pderiv_ne_zero_shear`
   from `SliceMoments`:
   - Small field ($q \le 5 \delta^{10/3}$): immediate from Schwartz--Zippel.
   - Intermediate field ($5 \delta^{10/3} < q \le 2 \delta^4$, forcing $\delta \ge 4$):
     fixed-basepoint slicing with `exists_bertini_factor_count_polys` at threshold
     $e = \lfloor \delta^{3/4} \rfloor$ and `affineHypersurfaceCard_le_of_ne_zero`.
   - Large field ($q > 2 \delta^4$): full $(w, u)$-averaging, Cauchy--Schwarz variance control,
     `exists_bertini_irreducible_poly`, and the plane curve bound.
-/

public section

open scoped BigOperators Polynomial

namespace MvPolynomial

section ThreeRegimes

private lemma card_eval_eq_zero_le {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    Nat.card {x : Fin n → F // eval x p = 0} ≤ p.totalDegree * Fintype.card F ^ (n - 1) := by
  simpa using card_eval_algebraMap_eq_zero_le (F := F) (K := F) hn hp

private lemma rpow_div_three_le_of_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b) :
    (d : ℝ) ^ a ≤ (d : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) hab

private lemma abs_sub_le_cafureMateraError_regime1 {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 2 ≤ m) {f : MvPolynomial (Fin (m + 1)) F} (hf : f.IsAbsolutelyIrreducible)
    (hq : (Fintype.card F : ℝ) ≤ 5 * (f.totalDegree : ℝ) ^ ((10 : ℝ) / 3)) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ m| ≤
      cafureMateraError (Fintype.card F) (m + 1) f.totalDegree := by
  set q := Fintype.card F
  set d := f.totalDegree
  have hd1 : 1 ≤ d := hf.totalDegree_pos
  have hN_le : (affineHypersurfaceCard F f : ℝ) ≤ (d : ℝ) * (q : ℝ) ^ m := by
    have h1 : affineHypersurfaceCard F f ≤ d * q ^ m := by
      rw [affineHypersurfaceCard_eq_natCard]
      simpa only [Nat.add_sub_cancel] using card_eval_eq_zero_le (by omega : 1 ≤ m + 1) hf.ne_zero
    exact_mod_cast h1
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (m - 1) := by positivity
  have hq_pow : (q : ℝ) ^ m = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hdq_le : (d : ℝ) * (q : ℝ) ≤ 5 * (d : ℝ) ^ ((13 : ℝ) / 3) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    calc (d : ℝ) * (q : ℝ)
        ≤ (d : ℝ) * (5 * (d : ℝ) ^ ((10 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hq hd_pos.le
      _ = 5 * ((d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ ((10 : ℝ) / 3)) := by
          rw [Real.rpow_one]; ring
      _ = 5 * (d : ℝ) ^ ((13 : ℝ) / 3) := by
          rw [← Real.rpow_add hd_pos]; norm_num
  have hq_le : (q : ℝ) ≤ 5 * (d : ℝ) ^ ((13 : ℝ) / 3) :=
    hq.trans (mul_le_mul_of_nonneg_left (rpow_div_three_le_of_le hd1 (by norm_num))
      (by norm_num))
  have hN_bound : (affineHypersurfaceCard F f : ℝ) ≤
      5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ (m - 1) := by
    rw [hq_pow, ← mul_assoc] at hN_le
    exact hN_le.trans (mul_le_mul_of_nonneg_right hdq_le hq_nonneg)
  have hqm_bound : (q : ℝ) ^ m ≤ 5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ (m - 1) := by
    rw [hq_pow]
    exact mul_le_mul_of_nonneg_right hq_le hq_nonneg
  have hcm : cafureMateraError q (m + 1) d =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((q : ℝ) ^ (m - 1) * Real.sqrt (q : ℝ)) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ (m - 1) := by
    rw [cafureMateraError_of_two_le (by omega : 2 ≤ m + 1),
      show m + 1 - 2 = m - 1 by omega]
  have hfirst_nonneg : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) *
      ((q : ℝ) ^ (m - 1) * Real.sqrt (q : ℝ)) :=
    mul_nonneg (sub_one_mul_sub_two_natCast_nonneg d) (by positivity)
  rw [hcm, abs_le]
  have hN_nonneg : (0 : ℝ) ≤ (affineHypersurfaceCard F f : ℝ) := Nat.cast_nonneg _
  have hqm_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ m := by positivity
  constructor <;> linarith

private lemma four_le_of_regime2 {d q : ℕ} (hd : 2 ≤ d)
    (hlow : 5 * (d : ℝ) ^ ((10 : ℝ) / 3) < (q : ℝ))
    (hhigh : (q : ℝ) ≤ 2 * (d : ℝ) ^ 4) : 4 ≤ d := by
  by_contra hlt
  have h1 : 5 * (d : ℝ) ^ ((10 : ℝ) / 3) < 2 * (d : ℝ) ^ 4 := hlow.trans_le hhigh
  have hcube : (5 * (d : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 < (2 * (d : ℝ) ^ 4) ^ 3 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have hpow10 : ((d : ℝ) ^ ((10 : ℝ) / 3)) ^ (3 : ℕ) = (d : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg d)]
    norm_num
  rw [mul_pow, mul_pow, hpow10] at hcube
  have hd_cases : d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl <;> norm_num at hcube

private lemma abs_sub_le_cafureMateraError_regime2 {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (hm : 2 ≤ m) (hd : 2 ≤ d) {f : MvPolynomial (Fin (m + 1)) F}
    (hf : f.IsAbsolutelyIrreducible) (hf_deg : f.totalDegree = d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1) (hp0 : pderiv 0 f ≠ 0)
    (hlow : 5 * (d : ℝ) ^ ((10 : ℝ) / 3) < (Fintype.card F : ℝ))
    (hhigh : (Fintype.card F : ℝ) ≤ 2 * (d : ℝ) ^ 4) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ m| ≤
      cafureMateraError (Fintype.card F) (m + 1) d := by
  classical
  set q := Fintype.card F
  have hd4 : 4 ≤ d := four_le_of_regime2 hd hlow hhigh
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ (m - 1) := by positivity
  have hq_pow : (q : ℝ) ^ m = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  set μ : ℝ := (affineHypersurfaceCard F f : ℝ) / (q : ℝ) ^ (m - 1)
  have hcm : cafureMateraError q (m + 1) d =
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3)) * (q : ℝ) ^ (m - 1) := by
    rw [cafureMateraError_of_two_le (by omega : 2 ≤ m + 1),
      show m + 1 - 2 = m - 1 by omega]
    ring
  have habs_eq : |(affineHypersurfaceCard F f : ℝ) - (q : ℝ) ^ m| =
      |μ - (q : ℝ)| * (q : ℝ) ^ (m - 1) := by
    rw [← abs_of_pos hq_pow_pos, ← abs_mul, sub_mul,
      div_mul_cancel₀ _ hq_pow_pos.ne', hq_pow]
  rw [hcm, habs_eq]
  refine mul_le_mul_of_nonneg_right ?_ hq_pow_pos.le
  rw [abs_le]
  -- Lower bound `q - μ ≤ 2 * d^4 ≤ 5 * d^{13/3}`.
  have hlow_bd : -(((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) +
      5 * (d : ℝ) ^ ((13 : ℝ) / 3)) ≤ μ - (q : ℝ) := by
    have hμ0 : 0 ≤ μ := by positivity
    have hfirst0 : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) :=
      mul_nonneg (sub_one_mul_sub_two_natCast_nonneg d) (Real.sqrt_nonneg _)
    have hd4_rpow : (d : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) ^ ((13 : ℝ) / 3) := by
      rw [← Real.rpow_natCast]
      exact rpow_div_three_le_of_le (by omega) (by norm_num)
    have h13_nonneg : 0 ≤ (d : ℝ) ^ ((13 : ℝ) / 3) := by positivity
    linarith
  refine ⟨hlow_bd, ?_⟩
  -- Upper bound via one good basepoint `w₀` and `exists_bertini_factor_count_polys`.
  obtain ⟨hΔ_ne, hΔ_deg, hΔ_sep⟩ :=
    discr_finSuccEquiv_props (by omega : 1 ≤ d) hf.irreducible hf_deg.le hf_lead hp0
  have hd_sq_lt_q : d * d < q := by
    have h1 : ((d * d : ℕ) : ℝ) < (q : ℝ) := by
      have hsq_le : (d : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ ((10 : ℝ) / 3) := by
        rw [← Real.rpow_natCast]
        exact rpow_div_three_le_of_le (by omega) (by norm_num)
      have hpos : (0 : ℝ) < (d : ℝ) ^ ((10 : ℝ) / 3) := by positivity
      push_cast
      nlinarith
    exact_mod_cast h1
  have hΔ_lt : (finSuccEquiv F m f).discr.totalDegree < q :=
    hΔ_deg.trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.sub_le d 1)) hd_sq_lt_q)
  obtain ⟨w₀, hw₀⟩ := exists_eval_ne_zero_of_totalDegree_lt_card hΔ_ne
    (by simpa only [Cardinal.mk_fintype, Nat.cast_lt] using hΔ_lt)
  set K := AlgebraicClosure F
  set fK := f.map (algebraMap F K)
  have hfK_irr : Irreducible fK := isAbsolutelyIrreducible_iff.mp hf
  have hfK_deg : fK.totalDegree ≤ d := by
    rw [totalDegree_map_algebraMap, hf_deg]
  have hfK_lead : fK.coeff (Finsupp.single 0 d) = 1 := by
    rw [coeff_map, hf_lead, map_one]
  have hsep_K : (fiberPoly fK (algebraMap F K ∘ w₀)).Separable := by
    rw [fiberPoly_map_algebraMap]
    exact (hΔ_sep w₀ hw₀).map
  set e : ℕ := Nat.sqrt (Nat.sqrt (d ^ 3))
  have he4_le : e ^ 4 ≤ d ^ 3 := by
    have h1 : e ^ 2 ≤ Nat.sqrt (d ^ 3) := by
      simpa only [sq] using Nat.sqrt_le (Nat.sqrt (d ^ 3))
    have h2 : (Nat.sqrt (d ^ 3)) ^ 2 ≤ d ^ 3 := by
      simpa only [sq] using Nat.sqrt_le (d ^ 3)
    calc e ^ 4 = (e ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt (d ^ 3)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ d ^ 3 := h2
  have hd3_lt_e4 : d ^ 3 < (e + 1) ^ 4 := by
    have h1 : Nat.sqrt (d ^ 3) < (e + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt (Nat.sqrt (d ^ 3))
    have h2 : d ^ 3 < (Nat.sqrt (d ^ 3) + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt (d ^ 3)
    have h3 : (Nat.sqrt (d ^ 3) + 1) ^ 2 ≤ ((e + 1) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    calc d ^ 3 < (Nat.sqrt (d ^ 3) + 1) ^ 2 := h2
      _ ≤ ((e + 1) ^ 2) ^ 2 := h3
      _ = (e + 1) ^ 4 := by ring
  have he_lt_d : e < d := by
    by_contra hge
    have hpow : d ^ 4 ≤ e ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hd3_pos : 0 < d ^ 3 := pow_pos (by omega) 3
    have hd3_lt : d ^ 3 < d ^ 4 := by
      have : d ^ 4 = d ^ 3 * d := by ring
      nlinarith
    omega
  have he_ge2 : 2 ≤ e := by
    have h64 : 64 ≤ d ^ 3 := by
      calc 64 = 4 ^ 3 := by norm_num
        _ ≤ d ^ 3 := Nat.pow_le_pow_left hd4 3
    have h8 : 8 ≤ Nat.sqrt (d ^ 3) := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  obtain ⟨Φ, hΦ_ne, hΦ_deg, hΦ_card⟩ :=
    exists_bertini_factor_count_polys he_lt_d hfK_irr hfK_deg hfK_lead hsep_K
  -- Bound each slice `M(w₀, u)` via `affineHypersurfaceCard_le_of_ne_zero`.
  have hslice_le : ∀ u : Fin m → F,
      (affineHypersurfaceCard F (sliceMv f w₀ u) : ℝ) ≤
        ((d / (e + 1) : ℕ) : ℝ) * (q : ℝ) +
          (Nat.card {r : Fin d // eval (algebraMap F K ∘ u) (Φ r) = 0} : ℝ) * (q : ℝ) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) + (d : ℝ) ^ 3 := by
    intro u
    have hdeg_s : (sliceMv f w₀ u).totalDegree = d := sliceMv_totalDegree_eq hf_deg.le hf_lead w₀ u
    have hne_s : sliceMv f w₀ u ≠ 0 := by
      intro h0; rw [h0, totalDegree_zero] at hdeg_s; omega
    have hred := affineHypersurfaceCard_le_of_ne_zero hne_s
    dsimp only at hred
    rw [hdeg_s] at hred
    have hfac := hΦ_card (algebraMap F K ∘ u)
    rw [sliceMv_map_algebraMap] at hfac
    have hfacR : ((UniqueFactorizationMonoid.factors
        ((sliceMv f w₀ u).map (algebraMap F K))).card : ℝ) ≤
        ((d / (e + 1) : ℕ) : ℝ) +
          (Nat.card {r : Fin d // eval (algebraMap F K ∘ u) (Φ r) = 0} : ℝ) := by
      exact_mod_cast hfac
    have hmul := mul_le_mul_of_nonneg_right hfacR hq_pos.le
    linarith
  -- Sum over `u : Fin m → F` and swap the sum over `r : Fin d`.
  have hsum_zero_le :
      (∑ u : Fin m → F, (Nat.card {r : Fin d // eval (algebraMap F K ∘ u) (Φ r) = 0} : ℝ)) ≤
        (d : ℝ) * ((d * e * (e + 1) * (e + 2) / 2 : ℕ) : ℝ) * (q : ℝ) ^ (m - 1) := by
    have hswap_nat :
        (∑ u : Fin m → F, Nat.card {r : Fin d // eval (algebraMap F K ∘ u) (Φ r) = 0}) =
          ∑ r : Fin d, Nat.card {u : Fin m → F // eval (algebraMap F K ∘ u) (Φ r) = 0} := by
      have h1 : ∀ u : Fin m → F,
          Nat.card {r : Fin d // eval (algebraMap F K ∘ u) (Φ r) = 0} =
            ∑ r : Fin d, if eval (algebraMap F K ∘ u) (Φ r) = 0 then 1 else 0 := by
        intro u
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      have h2 : ∀ r : Fin d,
          Nat.card {u : Fin m → F // eval (algebraMap F K ∘ u) (Φ r) = 0} =
            ∑ u : Fin m → F, if eval (algebraMap F K ∘ u) (Φ r) = 0 then 1 else 0 := by
        intro r
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    have hnat_le :
        (∑ u : Fin m → F, Nat.card {r : Fin d // eval (algebraMap F K ∘ u) (Φ r) = 0}) ≤
          d * (d * e * (e + 1) * (e + 2) / 2) * q ^ (m - 1) := by
      rw [hswap_nat]
      calc ∑ r : Fin d, Nat.card {u : Fin m → F // eval (algebraMap F K ∘ u) (Φ r) = 0}
          ≤ ∑ _r : Fin d, (d * e * (e + 1) * (e + 2) / 2) * q ^ (m - 1) := by
            refine Finset.sum_le_sum fun r _ ↦
              (card_eval_algebraMap_eq_zero_le (by omega : 1 ≤ m) (hΦ_ne r)).trans
                (Nat.mul_le_mul_right _ (hΦ_deg r))
        _ = d * (d * e * (e + 1) * (e + 2) / 2) * q ^ (m - 1) := by
            simp [mul_assoc]
    exact_mod_cast hnat_le
  have hsum_all :
      ((q : ℝ) - 1) * (affineHypersurfaceCard F f : ℝ) ≤
        (((d / (e + 1) : ℕ) : ℝ) * (q : ℝ) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) + (d : ℝ) ^ 3) * (q : ℝ) ^ m +
          (d : ℝ) * ((d * e * (e + 1) * (e + 2) / 2 : ℕ) : ℝ) * (q : ℝ) ^ m := by
    have hbase : ((q : ℝ) - 1) * (affineHypersurfaceCard F f : ℝ) ≤
        ∑ u : Fin m → F, (affineHypersurfaceCard F (sliceMv f w₀ u) : ℝ) := by
      have h1 : ((q - 1 : ℕ) : ℝ) * (affineHypersurfaceCard F f : ℝ) ≤
          ∑ u : Fin m → F, (affineHypersurfaceCard F (sliceMv f w₀ u) : ℝ) := by
        exact_mod_cast card_sub_one_mul_le_sum_sliceMv_card f w₀
      rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1
    refine hbase.trans ((Finset.sum_le_sum fun u _ ↦ hslice_le u).trans ?_)
    have hsplit_sum :
        (∑ u : Fin m → F,
          (((d / (e + 1) : ℕ) : ℝ) * (q : ℝ) +
            (Nat.card {r : Fin d // eval (algebraMap F K ∘ u) (Φ r) = 0} : ℝ) * (q : ℝ) +
            ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) + (d : ℝ) ^ 3)) =
        (((d / (e + 1) : ℕ) : ℝ) * (q : ℝ) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) + (d : ℝ) ^ 3) * (q : ℝ) ^ m +
          (∑ u : Fin m → F,
            (Nat.card {r : Fin d // eval (algebraMap F K ∘ u) (Φ r) = 0} : ℝ)) * (q : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.sum_mul]
      ring
    rw [hsplit_sum]
    have hq_mul : (q : ℝ) ^ (m - 1) * (q : ℝ) = (q : ℝ) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have h2 := mul_le_mul_of_nonneg_right hsum_zero_le hq_pos.le
    rw [mul_assoc, hq_mul] at h2
    linarith
  -- Divide by `q^m` and absorb `μ / q ≤ d`.
  have hμ_le_dq : μ ≤ (d : ℝ) * (q : ℝ) := by
    have hN_le : (affineHypersurfaceCard F f : ℝ) ≤ (d : ℝ) * (q : ℝ) ^ m := by
      have h1 : affineHypersurfaceCard F f ≤ d * q ^ m := by
        rw [affineHypersurfaceCard_eq_natCard, ← hf_deg]
        simpa only [Nat.add_sub_cancel] using card_eval_eq_zero_le (by omega : 1 ≤ m + 1) hf.ne_zero
      exact_mod_cast h1
    rw [hq_pow, ← mul_assoc] at hN_le
    exact (div_le_iff₀ hq_pow_pos).mpr hN_le
  have hμ_bound : μ ≤ ((d : ℝ) / ((e : ℝ) + 1)) * (q : ℝ) +
      (d : ℝ) ^ 2 * (e : ℝ) * ((e : ℝ) + 1) * ((e : ℝ) + 2) / 2 +
      (d : ℝ) ^ 3 + (d : ℝ) + ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) := by
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
    have hdiv := div_le_div_of_nonneg_right hsum_all hqm_pos.le
    have hlhs : ((q : ℝ) - 1) * (affineHypersurfaceCard F f : ℝ) / (q : ℝ) ^ m =
        μ - μ / (q : ℝ) := by
      dsimp only [μ]
      rw [hq_pow]
      field_simp [hq_pos.ne', hq_pow_pos.ne']
    have hrhs : ((((d / (e + 1) : ℕ) : ℝ) * (q : ℝ) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) + (d : ℝ) ^ 3) * (q : ℝ) ^ m +
          (d : ℝ) * ((d * e * (e + 1) * (e + 2) / 2 : ℕ) : ℝ) * (q : ℝ) ^ m) / (q : ℝ) ^ m =
        ((d / (e + 1) : ℕ) : ℝ) * (q : ℝ) +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) + (d : ℝ) ^ 3 +
          (d : ℝ) * ((d * e * (e + 1) * (e + 2) / 2 : ℕ) : ℝ) := by
      field_simp [hqm_pos.ne']
    rw [hlhs, hrhs] at hdiv
    have hμq : μ / (q : ℝ) ≤ (d : ℝ) := (div_le_iff₀ hq_pos).mpr hμ_le_dq
    have hnat_div1 : ((d / (e + 1) : ℕ) : ℝ) ≤ (d : ℝ) / ((e : ℝ) + 1) := by
      have h1 : ((d / (e + 1) : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self d (e + 1)
      have he1_pos : (0 : ℝ) < (e : ℝ) + 1 := by positivity
      rw [le_div_iff₀ he1_pos]
      simpa only [Nat.cast_add, Nat.cast_one] using h1
    have hnat_div2 : ((d * e * (e + 1) * (e + 2) / 2 : ℕ) : ℝ) ≤
        (d : ℝ) * (e : ℝ) * ((e : ℝ) + 1) * ((e : ℝ) + 2) / 2 := by
      have h1 : ((d * e * (e + 1) * (e + 2) / 2 : ℕ) : ℝ) * 2 ≤
          ((d * e * (e + 1) * (e + 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (d * e * (e + 1) * (e + 2)) 2
      push_cast at h1
      linarith
    have hterm1 := mul_le_mul_of_nonneg_right hnat_div1 hq_pos.le
    have hterm2 := mul_le_mul_of_nonneg_left hnat_div2 (Nat.cast_nonneg d)
    linarith
  -- Bound the four algebraic terms by `(2 + 3/2 + 1/2) * d^{13/3} = 4 * d^{13/3} ≤ 5 * d^{13/3}`.
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd34_le : (d : ℝ) ^ ((3 : ℝ) / 4) ≤ (e : ℝ) + 1 := by
    have h1 : (d : ℝ) ^ (3 : ℕ) ≤ ((e : ℝ) + 1) ^ (4 : ℕ) := by
      exact_mod_cast hd3_lt_e4.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ (1 : ℝ) / 4 by norm_num)
    rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_mul hd_pos.le,
      ← Real.rpow_natCast ((e : ℝ) + 1) 4, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have he_le_d34 : (e : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (e : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) ^ (3 : ℕ) := by exact_mod_cast he4_le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ (1 : ℝ) / 4 by norm_num)
    rw [← Real.rpow_natCast (e : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg e),
      ← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_mul hd_pos.le] at h2
    norm_num at h2
    exact h2
  have hd174_le : (d : ℝ) ^ ((17 : ℝ) / 4) ≤ (d : ℝ) ^ ((13 : ℝ) / 3) :=
    rpow_div_three_le_of_le (by omega) (by norm_num)
  have hT1 : ((d : ℝ) / ((e : ℝ) + 1)) * (q : ℝ) ≤ 2 * (d : ℝ) ^ ((13 : ℝ) / 3) := by
    have hdiv_le : (d : ℝ) / ((e : ℝ) + 1) ≤ (d : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4) :=
      div_le_div_of_nonneg_left hd_pos.le (by positivity) hd34_le
    calc ((d : ℝ) / ((e : ℝ) + 1)) * (q : ℝ)
        ≤ ((d : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4)) * (2 * (d : ℝ) ^ 4) :=
          mul_le_mul hdiv_le hhigh hq_pos.le (by positivity)
      _ = 2 * ((d : ℝ) ^ (5 : ℝ) / (d : ℝ) ^ ((3 : ℝ) / 4)) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = 2 * (d : ℝ) ^ ((17 : ℝ) / 4) := by
          rw [← Real.rpow_sub hd_pos]; norm_num
      _ ≤ 2 * (d : ℝ) ^ ((13 : ℝ) / 3) := by linarith
  have hT2 : (d : ℝ) ^ 2 * (e : ℝ) * ((e : ℝ) + 1) * ((e : ℝ) + 2) / 2 ≤
      (3 / 2 : ℝ) * (d : ℝ) ^ ((13 : ℝ) / 3) := by
    have heR : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_ge2
    have hpoly : (e : ℝ) * ((e : ℝ) + 1) * ((e : ℝ) + 2) / 2 ≤ (3 / 2 : ℝ) * (e : ℝ) ^ 3 := by
      have hdiff : (3 / 2 : ℝ) * (e : ℝ) ^ 3 - (e : ℝ) * ((e : ℝ) + 1) * ((e : ℝ) + 2) / 2 =
          (e : ℝ) * ((e : ℝ) - 2) * (2 * (e : ℝ) + 1) / 2 := by ring
      have hnn : 0 ≤ (e : ℝ) * ((e : ℝ) - 2) * (2 * (e : ℝ) + 1) / 2 := by
        have h1 : 0 ≤ (e : ℝ) - 2 := by linarith
        positivity
      linarith
    have he3_le : (e : ℝ) ^ 3 ≤ (d : ℝ) ^ ((9 : ℝ) / 4) := by
      calc (e : ℝ) ^ 3 ≤ ((d : ℝ) ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg e) he_le_d34 3
        _ = (d : ℝ) ^ ((9 : ℝ) / 4) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hd_pos.le]; norm_num
    calc (d : ℝ) ^ 2 * (e : ℝ) * ((e : ℝ) + 1) * ((e : ℝ) + 2) / 2
        = (d : ℝ) ^ 2 * ((e : ℝ) * ((e : ℝ) + 1) * ((e : ℝ) + 2) / 2) := by ring
      _ ≤ (d : ℝ) ^ 2 * ((3 / 2 : ℝ) * (e : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ (d : ℝ) ^ 2 * ((3 / 2 : ℝ) * (d : ℝ) ^ ((9 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3 / 2 : ℝ) * ((d : ℝ) ^ (2 : ℝ) * (d : ℝ) ^ ((9 : ℝ) / 4)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = (3 / 2 : ℝ) * (d : ℝ) ^ ((17 : ℝ) / 4) := by
          rw [← Real.rpow_add hd_pos]; norm_num
      _ ≤ (3 / 2 : ℝ) * (d : ℝ) ^ ((13 : ℝ) / 3) := by linarith
  have hT3 : (d : ℝ) ^ 3 + (d : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ) ^ ((13 : ℝ) / 3) := by
    have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have h4 : 2 * ((d : ℝ) ^ 3 + (d : ℝ)) ≤ (d : ℝ) ^ (4 : ℕ) := by nlinarith
    have hr4 : (d : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) ^ ((13 : ℝ) / 3) := by
      rw [← Real.rpow_natCast]
      exact rpow_div_three_le_of_le (by omega) (by norm_num)
    linarith
  have h13_nonneg : 0 ≤ (d : ℝ) ^ ((13 : ℝ) / 3) := by positivity
  linarith

private lemma abs_sub_le_cafureMateraError_regime3 {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (hm : 2 ≤ m) (hd : 2 ≤ d) {f : MvPolynomial (Fin (m + 1)) F}
    (hf : f.IsAbsolutelyIrreducible) (hf_deg : f.totalDegree = d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1) (hp0 : pderiv 0 f ≠ 0)
    (hq : 2 * (d : ℝ) ^ 4 < (Fintype.card F : ℝ)) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ m| ≤
      cafureMateraError (Fintype.card F) (m + 1) d := by
  classical
  set q := Fintype.card F
  have hq_ge1 : 1 ≤ q := Fintype.card_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ (m - 1) := by positivity
  have hq_pow : (q : ℝ) ^ m = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  set N : ℝ := (affineHypersurfaceCard F f : ℝ)
  set μ : ℝ := N / (q : ℝ) ^ (m - 1)
  have hcm : cafureMateraError q (m + 1) d =
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3)) * (q : ℝ) ^ (m - 1) := by
    rw [cafureMateraError_of_two_le (by omega : 2 ≤ m + 1),
      show m + 1 - 2 = m - 1 by omega]
    ring
  have habs_eq : |N - (q : ℝ) ^ m| = |μ - (q : ℝ)| * (q : ℝ) ^ (m - 1) := by
    rw [← abs_of_pos hq_pow_pos, ← abs_mul, sub_mul,
      div_mul_cancel₀ _ hq_pow_pos.ne', hq_pow]
  rw [hcm, habs_eq]
  refine mul_le_mul_of_nonneg_right ?_ hq_pow_pos.le
  -- Construct good/bad partition of `(w, u) ∈ F^m × F^m`.
  obtain ⟨hΔ_ne, hΔ_deg, hΔ_sep⟩ :=
    discr_finSuccEquiv_props (by omega : 1 ≤ d) hf.irreducible hf_deg.le hf_lead hp0
  set K := AlgebraicClosure F
  set fK := f.map (algebraMap F K)
  have hfK_irr : Irreducible fK := isAbsolutelyIrreducible_iff.mp hf
  have hfK_deg : fK.totalDegree ≤ d := by
    rw [totalDegree_map_algebraMap, hf_deg]
  have hfK_lead : fK.coeff (Finsupp.single 0 d) = 1 := by
    rw [coeff_map, hf_lead, map_one]
  have hex_Φ : ∀ w : Fin m → F, eval w (finSuccEquiv F m f).discr ≠ 0 →
      ∃ Φ : MvPolynomial (Fin m) K,
        Φ ≠ 0 ∧
        Φ.totalDegree ≤ d * (d - 1) * d * (d + 1) / 2 ∧
        ∀ u : Fin m → K, eval u Φ ≠ 0 → Irreducible (sliceMv fK (algebraMap F K ∘ w) u) := by
    intro w hw
    have hsep_K : (fiberPoly fK (algebraMap F K ∘ w)).Separable := by
      rw [fiberPoly_map_algebraMap]
      exact (hΔ_sep w hw).map
    exact exists_bertini_irreducible_poly hd hfK_irr hfK_deg hfK_lead hsep_K
  let isGood (p : (Fin m → F) × (Fin m → F)) : Prop :=
    ∃ hw : eval p.1 (finSuccEquiv F m f).discr ≠ 0,
      eval (algebraMap F K ∘ p.2) (Classical.choose (hex_Φ p.1 hw)) ≠ 0
  set Good : Finset ((Fin m → F) × (Fin m → F)) := Finset.univ.filter isGood
  set Bad : Finset ((Fin m → F) × (Fin m → F)) := Finset.univ.filter (fun p ↦ ¬ isGood p)
  -- Bound `#Bad ≤ d^4 * q^(2*m - 1)`.
  have hBad_nat : Bad.card ≤ d ^ 4 * q ^ (2 * m - 1) := by
    have hcard_sum : Bad.card =
        ∑ w : Fin m → F, (Finset.univ.filter fun u : Fin m → F ↦ ¬ isGood (w, u)).card := by
      simp only [Bad, Finset.card_filter, Fintype.sum_prod_type]
    rw [hcard_sum]
    have hsplit_w :
        (∑ w : Fin m → F, (Finset.univ.filter fun u : Fin m → F ↦ ¬ isGood (w, u)).card) ≤
        (∑ w : Fin m → F, if eval w (finSuccEquiv F m f).discr = 0 then q ^ m else 0) +
        (∑ w : Fin m → F, (d * (d - 1) * d * (d + 1) / 2) * q ^ (m - 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      by_cases hw : eval w (finSuccEquiv F m f).discr = 0
      · simp only [hw, ↓reduceIte]
        have h1 : (Finset.univ.filter fun u : Fin m → F ↦ ¬ isGood (w, u)).card ≤ q ^ m := by
          exact (Finset.card_filter_le _ _).trans (by simp [q])
        omega
      · simp only [hw, ↓reduceIte, zero_add]
        set Φ := Classical.choose (hex_Φ w hw)
        have hΦ := Classical.choose_spec (hex_Φ w hw)
        have hsub : (Finset.univ.filter fun u : Fin m → F ↦ ¬ isGood (w, u)).card ≤
            Nat.card {u : Fin m → F // eval (algebraMap F K ∘ u) Φ = 0} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine Finset.card_le_card fun u hu ↦ ?_
          rw [Finset.mem_filter] at hu ⊢
          refine ⟨Finset.mem_univ u, ?_⟩
          by_contra hne
          exact hu.2 ⟨hw, hne⟩
        exact hsub.trans ((card_eval_algebraMap_eq_zero_le (by omega : 1 ≤ m) hΦ.1).trans
          (Nat.mul_le_mul_right _ hΦ.2.1))
    have hterm1 : (∑ w : Fin m → F, if eval w (finSuccEquiv F m f).discr = 0 then q ^ m else 0) ≤
        d * (d - 1) * q ^ (2 * m - 1) := by
      have hfactor :
          (∑ w : Fin m → F, if eval w (finSuccEquiv F m f).discr = 0 then q ^ m else 0) =
          Nat.card {w : Fin m → F // eval w (finSuccEquiv F m f).discr = 0} * q ^ m := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs <;> simp
      rw [hfactor]
      have hle := (card_eval_eq_zero_le (by omega : 1 ≤ m) hΔ_ne).trans
        (Nat.mul_le_mul_right _ hΔ_deg)
      calc Nat.card {w : Fin m → F // eval w (finSuccEquiv F m f).discr = 0} * q ^ m
          ≤ (d * (d - 1) * q ^ (m - 1)) * q ^ m := Nat.mul_le_mul_right _ hle
        _ = d * (d - 1) * q ^ (2 * m - 1) := by
            rw [mul_assoc, ← pow_add, show m - 1 + m = 2 * m - 1 by omega]
    have hterm2 : (∑ _w : Fin m → F, (d * (d - 1) * d * (d + 1) / 2) * q ^ (m - 1)) =
        (d * (d - 1) * d * (d + 1) / 2) * q ^ (2 * m - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul, q]
      rw [mul_left_comm, ← pow_add, show m + (m - 1) = 2 * m - 1 by omega]
    have hdeg_comb : d * (d - 1) + d * (d - 1) * d * (d + 1) / 2 ≤ d ^ 4 := by
      have hdiv : 2 * (d * (d - 1) * d * (d + 1) / 2) ≤ d * (d - 1) * d * (d + 1) :=
        Nat.mul_div_le _ 2
      have hZ : (2 : ℤ) * (d * (d - 1)) + d * (d - 1) * d * (d + 1) ≤ 2 * (d : ℤ) ^ 4 := by
        have hdZ : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
        nlinarith [sq_nonneg ((d : ℤ) - 1), sq_nonneg ((d : ℤ) ^ 2 - 1)]
      have hN : 2 * (d * (d - 1)) + d * (d - 1) * d * (d + 1) ≤ 2 * d ^ 4 := by
        zify [show 1 ≤ d by omega]
        exact hZ
      omega
    calc (∑ w : Fin m → F, (Finset.univ.filter fun u : Fin m → F ↦ ¬ isGood (w, u)).card)
        ≤ d * (d - 1) * q ^ (2 * m - 1) +
            (d * (d - 1) * d * (d + 1) / 2) * q ^ (2 * m - 1) := by
          rw [← hterm2]; exact hsplit_w.trans (Nat.add_le_add_right hterm1 _)
      _ = (d * (d - 1) + d * (d - 1) * d * (d + 1) / 2) * q ^ (2 * m - 1) := by ring
      _ ≤ d ^ 4 * q ^ (2 * m - 1) := Nat.mul_le_mul_right _ hdeg_comb
  have hBad_real : (Bad.card : ℝ) ≤ (d : ℝ) ^ 4 * (q : ℝ) ^ (2 * m - 1) := by
    exact_mod_cast hBad_nat
  -- Moments and variance bound on `M_fn`.
  let M_fn (p : (Fin m → F) × (Fin m → F)) : ℝ :=
    (affineHypersurfaceCard F (sliceMv f p.1 p.2) : ℝ)
  have hM_sum : (∑ p : (Fin m → F) × (Fin m → F), M_fn p) = (q : ℝ) ^ (2 * m) * μ := by
    have h1 : (∑ p : (Fin m → F) × (Fin m → F), M_fn p) = (q : ℝ) ^ (m + 1) * N := by
      rw [Fintype.sum_prod_type]
      dsimp only [M_fn, N]
      exact_mod_cast sum_sliceMv_card f
    rw [h1]
    dsimp only [μ]
    have hpow2 : (q : ℝ) ^ (2 * m) = (q : ℝ) ^ (m + 1) * (q : ℝ) ^ (m - 1) := by
      rw [← pow_add, show m + 1 + (m - 1) = 2 * m by omega]
    rw [hpow2]
    field_simp [hq_pow_pos.ne']
  have hM_centered : (∑ p : (Fin m → F) × (Fin m → F), (M_fn p - μ)) = 0 := by
    rw [Finset.sum_sub_distrib, hM_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    simp only [Nat.cast_mul, Nat.cast_pow, q]
    rw [← pow_add, show m + m = 2 * m by omega, sub_self]
  have hμ_le_dq : μ ≤ (d : ℝ) * (q : ℝ) := by
    have hN_le : N ≤ (d : ℝ) * (q : ℝ) ^ m := by
      have h1 : affineHypersurfaceCard F f ≤ d * q ^ m := by
        rw [affineHypersurfaceCard_eq_natCard, ← hf_deg]
        simpa only [Nat.add_sub_cancel] using card_eval_eq_zero_le (by omega : 1 ≤ m + 1) hf.ne_zero
      dsimp only [N]
      exact_mod_cast h1
    rw [hq_pow, ← mul_assoc] at hN_le
    exact (div_le_iff₀ hq_pow_pos).mpr hN_le
  have hVar_le : (∑ p : (Fin m → F) × (Fin m → F), (M_fn p - μ) ^ 2) ≤
      (d : ℝ) ^ 2 * (q : ℝ) * (q : ℝ) ^ (2 * m) := by
    have hexpand : (∑ p : (Fin m → F) × (Fin m → F), (M_fn p - μ) ^ 2) =
        (∑ p : (Fin m → F) × (Fin m → F), M_fn p ^ 2) - (q : ℝ) ^ (2 * m) * μ ^ 2 := by
      have h1 : ∀ p, (M_fn p - μ) ^ 2 = M_fn p ^ 2 - 2 * μ * M_fn p + μ ^ 2 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hM_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, q]
      rw [← pow_add, show m + m = 2 * m by omega]
      ring
    rw [hexpand]
    have h2nd : (∑ p : (Fin m → F) × (Fin m → F), M_fn p ^ 2) ≤
        (q : ℝ) * ((q : ℝ) - 1) * N ^ 2 + (d : ℝ) * (q : ℝ) ^ (m + 1) * N := by
      rw [Fintype.sum_prod_type]
      have hnat := sum_sliceMv_card_sq_le hf_deg.le hf_lead
      have hR : (∑ w : Fin m → F, ∑ u : Fin m → F, M_fn (w, u) ^ 2) ≤
          (q : ℝ) * ((q - 1 : ℕ) : ℝ) * N ^ 2 + (d : ℝ) * (q : ℝ) ^ (m + 1) * N := by
        dsimp only [M_fn, N]
        exact_mod_cast hnat
      rwa [Nat.cast_sub hq_ge1, Nat.cast_one] at hR
    have hN_eq : N = μ * (q : ℝ) ^ (m - 1) := (div_mul_cancel₀ N hq_pow_pos.ne').symm
    have hq_sq_N : (q : ℝ) * ((q : ℝ) - 1) * N ^ 2 ≤ (q : ℝ) ^ (2 * m) * μ ^ 2 := by
      rw [hN_eq, mul_pow, ← pow_mul]
      have hpow_eq : (q : ℝ) ^ 2 * (q : ℝ) ^ ((m - 1) * 2) = (q : ℝ) ^ (2 * m) := by
        rw [← pow_add, show 2 + (m - 1) * 2 = 2 * m by omega]
      have hq1_le : (q : ℝ) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ 2 := by nlinarith
      calc (q : ℝ) * ((q : ℝ) - 1) * (μ ^ 2 * (q : ℝ) ^ ((m - 1) * 2))
          ≤ (q : ℝ) ^ 2 * (μ ^ 2 * (q : ℝ) ^ ((m - 1) * 2)) :=
            mul_le_mul_of_nonneg_right hq1_le (by positivity)
        _ = (q : ℝ) ^ 2 * (q : ℝ) ^ ((m - 1) * 2) * μ ^ 2 := by ring
        _ = (q : ℝ) ^ (2 * m) * μ ^ 2 := by rw [hpow_eq]
    have hlin_N : (d : ℝ) * (q : ℝ) ^ (m + 1) * N ≤ (d : ℝ) ^ 2 * (q : ℝ) * (q : ℝ) ^ (2 * m) := by
      rw [hN_eq]
      have hpow_eq : (q : ℝ) ^ (m + 1) * (q : ℝ) ^ (m - 1) = (q : ℝ) ^ (2 * m) := by
        rw [← pow_add, show m + 1 + (m - 1) = 2 * m by omega]
      calc (d : ℝ) * (q : ℝ) ^ (m + 1) * (μ * (q : ℝ) ^ (m - 1))
          = (d : ℝ) * μ * ((q : ℝ) ^ (m + 1) * (q : ℝ) ^ (m - 1)) := by ring
        _ = (d : ℝ) * μ * (q : ℝ) ^ (2 * m) := by rw [hpow_eq]
        _ ≤ (d : ℝ) * ((d : ℝ) * (q : ℝ)) * (q : ℝ) ^ (2 * m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hμ_le_dq (Nat.cast_nonneg d)
        _ = (d : ℝ) ^ 2 * (q : ℝ) * (q : ℝ) ^ (2 * m) := by ring
    linarith
  -- Cauchy--Schwarz on `Bad`.
  have hBad_sum : |∑ p ∈ Bad, (M_fn p - μ)| ≤ (d : ℝ) ^ 3 * (q : ℝ) ^ (2 * m) := by
    have hcs : (∑ p ∈ Bad, (M_fn p - μ)) ^ 2 ≤
        (Bad.card : ℝ) * ∑ p ∈ Bad, (M_fn p - μ) ^ 2 :=
      _root_.sq_sum_le_card_mul_sum_sq
    have hsub : (∑ p ∈ Bad, (M_fn p - μ) ^ 2) ≤
        ∑ p : (Fin m → F) × (Fin m → F), (M_fn p - μ) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hsq_le : (∑ p ∈ Bad, (M_fn p - μ)) ^ 2 ≤ ((d : ℝ) ^ 3 * (q : ℝ) ^ (2 * m)) ^ 2 := by
      have hpow_q : (q : ℝ) ^ (2 * m - 1) * (q : ℝ) = (q : ℝ) ^ (2 * m) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
      calc (∑ p ∈ Bad, (M_fn p - μ)) ^ 2
          ≤ (Bad.card : ℝ) * ∑ p : (Fin m → F) × (Fin m → F), (M_fn p - μ) ^ 2 :=
            hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
        _ ≤ ((d : ℝ) ^ 4 * (q : ℝ) ^ (2 * m - 1)) * ((d : ℝ) ^ 2 * (q : ℝ) * (q : ℝ) ^ (2 * m)) :=
            mul_le_mul hBad_real hVar_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (d : ℝ) ^ 6 * ((q : ℝ) ^ (2 * m - 1) * (q : ℝ)) * (q : ℝ) ^ (2 * m) := by ring
        _ = ((d : ℝ) ^ 3 * (q : ℝ) ^ (2 * m)) ^ 2 := by rw [hpow_q]; ring
    exact abs_le_of_sq_le_sq hsq_le (by positivity)
  -- Pointwise plane-curve bound on `Good`.
  set B : ℝ := ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) + (d : ℝ) ^ 3
  have hGood_pt : ∀ p ∈ Good, |M_fn p - (q : ℝ)| ≤ B := by
    intro p hp
    obtain ⟨hw, hu⟩ := (Finset.mem_filter.mp hp).2
    have hΦ := Classical.choose_spec (hex_Φ p.1 hw)
    have hirr_K : Irreducible ((sliceMv f p.1 p.2).map (algebraMap F K)) := by
      rw [← sliceMv_map_algebraMap]
      exact hΦ.2.2 (algebraMap F K ∘ p.2) hu
    have hirr_abs : (sliceMv f p.1 p.2).IsAbsolutelyIrreducible :=
      isAbsolutelyIrreducible_iff.mpr hirr_K
    have hdeg_s : (sliceMv f p.1 p.2).totalDegree = d :=
      sliceMv_totalDegree_eq hf_deg.le hf_lead p.1 p.2
    simpa only [M_fn, B, hdeg_s] using
      abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible hirr_abs
  have hGood_sum : |∑ p ∈ Good, (M_fn p - (q : ℝ))| ≤ (Good.card : ℝ) * B := by
    calc |∑ p ∈ Good, (M_fn p - (q : ℝ))|
        ≤ ∑ p ∈ Good, |M_fn p - (q : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ Good, B := Finset.sum_le_sum hGood_pt
      _ = (Good.card : ℝ) * B := by simp
  -- Combine `Good` and `Bad` and cancel `#Good ≥ (1/2) q^(2m)`.
  have hGood_add_Bad_card : (Good.card : ℝ) + (Bad.card : ℝ) = (q : ℝ) ^ (2 * m) := by
    have h1 : Good.card + Bad.card =
        (Finset.univ : Finset ((Fin m → F) × (Fin m → F))).card := by
      simpa only [Good, Bad, Finset.card_eq_sum_ones] using
        Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := isGood) (f := fun _ ↦ (1 : ℕ))
    have h2 : (Good.card : ℝ) + (Bad.card : ℝ) = ((Finset.univ :
        Finset ((Fin m → F) × (Fin m → F))).card : ℝ) := by exact_mod_cast h1
    rw [h2, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← pow_add, show m + m = 2 * m by omega]
  have hGood_ge : (1 / 2 : ℝ) * (q : ℝ) ^ (2 * m) ≤ (Good.card : ℝ) := by
    have hpow_q : (q : ℝ) ^ (2 * m) = (q : ℝ) * (q : ℝ) ^ (2 * m - 1) := by
      rw [mul_comm (q : ℝ), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
    have hBad_half : (Bad.card : ℝ) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (2 * m) := by
      rw [hpow_q]
      have h1 : (d : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * (q : ℝ) := by linarith
      calc (Bad.card : ℝ)
          ≤ (d : ℝ) ^ 4 * (q : ℝ) ^ (2 * m - 1) := hBad_real
        _ ≤ ((1 / 2 : ℝ) * (q : ℝ)) * (q : ℝ) ^ (2 * m - 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) * ((q : ℝ) * (q : ℝ) ^ (2 * m - 1)) := by ring
    linarith
  have hGood_pos : (0 : ℝ) < (Good.card : ℝ) := lt_of_lt_of_le (by positivity) hGood_ge
  have hsum_split : (∑ p ∈ Good, (M_fn p - μ)) + (∑ p ∈ Bad, (M_fn p - μ)) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, hM_centered]
  have hGood_id : (Good.card : ℝ) * ((q : ℝ) - μ) =
      -(∑ p ∈ Good, (M_fn p - (q : ℝ))) - ∑ p ∈ Bad, (M_fn p - μ) := by
    have h1 : ∑ p ∈ Good, (M_fn p - μ) =
        (∑ p ∈ Good, (M_fn p - (q : ℝ))) + (Good.card : ℝ) * ((q : ℝ) - μ) := by
      have hpt : ∀ p, M_fn p - μ = (M_fn p - (q : ℝ)) + ((q : ℝ) - μ) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hGood_abs : (Good.card : ℝ) * |μ - (q : ℝ)| ≤
      (Good.card : ℝ) * B + 2 * (d : ℝ) ^ 3 * (Good.card : ℝ) := by
    have hlhs : (Good.card : ℝ) * |μ - (q : ℝ)| = |(Good.card : ℝ) * ((q : ℝ) - μ)| := by
      rw [abs_mul, abs_of_pos hGood_pos, abs_sub_comm]
    rw [hlhs, hGood_id, show -(∑ p ∈ Good, (M_fn p - (q : ℝ))) - ∑ p ∈ Bad, (M_fn p - μ) =
      -((∑ p ∈ Good, (M_fn p - (q : ℝ))) + ∑ p ∈ Bad, (M_fn p - μ)) by ring, abs_neg]
    have htri := abs_add_le (∑ p ∈ Good, (M_fn p - (q : ℝ))) (∑ p ∈ Bad, (M_fn p - μ))
    have hbad_good : (d : ℝ) ^ 3 * (q : ℝ) ^ (2 * m) ≤ 2 * (d : ℝ) ^ 3 * (Good.card : ℝ) := by
      nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ)) 3]
    linarith
  have hμ_diff : |μ - (q : ℝ)| ≤ B + 2 * (d : ℝ) ^ 3 := by
    have h1 : (Good.card : ℝ) * |μ - (q : ℝ)| ≤ (Good.card : ℝ) * (B + 2 * (d : ℝ) ^ 3) := by
      linarith
    exact le_of_mul_le_mul_left h1 hGood_pos
  have hd3_le : (d : ℝ) ^ (3 : ℕ) ≤ (d : ℝ) ^ ((13 : ℝ) / 3) := by
    rw [← Real.rpow_natCast]
    exact rpow_div_three_le_of_le (by omega) (by norm_num)
  have h13_nonneg : 0 ≤ (d : ℝ) ^ ((13 : ℝ) / 3) := by positivity
  dsimp only [B] at hμ_diff
  linarith

/-- Cafure--Matera point-count bound for `Fin (m + 1)` with `m ≥ 2` and total degree `d ≥ 2`. -/
private theorem abs_affineHypersurfaceCard_sub_pow_le_fin {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 2 ≤ m) {f : MvPolynomial (Fin (m + 1)) F}
    (hf : f.IsAbsolutelyIrreducible) (hd : 2 ≤ f.totalDegree) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ m| ≤
      cafureMateraError (Fintype.card F) (m + 1) f.totalDegree := by
  set q := Fintype.card F
  set d := f.totalDegree
  by_cases h1 : (q : ℝ) ≤ 5 * (d : ℝ) ^ ((10 : ℝ) / 3)
  · exact abs_sub_le_cafureMateraError_regime1 hm hf h1
  · push Not at h1
    have hq_gt_d1 : d + 1 < q := by
      have hR : ((d + 1 : ℕ) : ℝ) < (q : ℝ) := by
        have hsq : (d : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ ((10 : ℝ) / 3) := by
          rw [← Real.rpow_natCast]
          exact rpow_div_three_le_of_le (by omega) (by norm_num)
        have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        push_cast
        nlinarith
      exact_mod_cast hR
    obtain ⟨g, hg_irr, hg_deg, hg_lead, hg_p0, hg_card⟩ :=
      exists_monic_pderiv_ne_zero_shear hf hq_gt_d1
    rw [← hg_card]
    by_cases h2 : (q : ℝ) ≤ 2 * (d : ℝ) ^ 4
    · exact abs_sub_le_cafureMateraError_regime2 hm hd hg_irr hg_deg hg_lead hg_p0 h1 h2
    · push Not at h2
      exact abs_sub_le_cafureMateraError_regime3 hm hd hg_irr hg_deg hg_lead hg_p0 h2

/-- **General Cafure--Matera point-count bound (under standard Lean axioms)**: for every finite
field $F$, every
finite variable type $\sigma$ with $|\sigma| \ge 2$, and every absolutely irreducible polynomial
$f \in F[X_\sigma]$ of total degree $\delta \ge 2$,
$$
\bigl||V_F(f)| - |F|^{|\sigma| - 1}\bigr|
  \le E_{\mathrm{CM}}(|F|, |\sigma|, \deg(f)).
$$ -/
theorem abs_affineHypersurfaceCard_sub_pow_le_cafureMateraError_of_two_le
    {F : Type*} [Field F] [Fintype F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} (hf : f.IsAbsolutelyIrreducible)
    (hσ : 2 ≤ Fintype.card σ) (hd : 2 ≤ f.totalDegree) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ (Fintype.card σ - 1)| ≤
      cafureMateraError (Fintype.card F) (Fintype.card σ) f.totalDegree := by
  set n := Fintype.card σ
  let e : σ ≃ Fin n := Fintype.equivFin σ
  set f' : MvPolynomial (Fin n) F := rename e f
  have hf'_irr : f'.IsAbsolutelyIrreducible := isAbsolutelyIrreducible_rename_iff.mpr hf
  have hf'_deg : f'.totalDegree = f.totalDegree := by
    simpa only [renameEquiv_apply] using totalDegree_renameEquiv e f
  have hf'_card : affineHypersurfaceCard F f' = affineHypersurfaceCard F f :=
    affineHypersurfaceCard_rename_equiv F e f
  rw [← hf'_card, ← hf'_deg]
  rcases eq_or_lt_of_le hσ with hn2 | hn3
  · let e2 : Fin n ≃ Fin 2 := finCongr hn2.symm
    have h2 := abs_affineHypersurfaceCard_sub_card_le_cafureMateraError_two
      (isAbsolutelyIrreducible_rename_iff (e := e2).mpr hf'_irr)
    have hdeg2 : (rename e2 f').totalDegree = f'.totalDegree := by
      simpa only [renameEquiv_apply] using totalDegree_renameEquiv e2 f'
    have hcard2 : affineHypersurfaceCard F (rename e2 f') = affineHypersurfaceCard F f' :=
      affineHypersurfaceCard_rename_equiv F e2 f'
    rw [hdeg2, hcard2] at h2
    simpa only [← hn2] using h2
  · obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm2 : 2 ≤ m := by omega
    let em : Fin n ≃ Fin (m + 1) := finCongr hm_eq
    have hres := abs_affineHypersurfaceCard_sub_pow_le_fin hm2
      (isAbsolutelyIrreducible_rename_iff (e := em).mpr hf'_irr)
      (by
        have hdegm : (rename em f').totalDegree = f'.totalDegree := by
          simpa only [renameEquiv_apply] using totalDegree_renameEquiv em f'
        omega)
    have hdegm : (rename em f').totalDegree = f'.totalDegree := by
      simpa only [renameEquiv_apply] using totalDegree_renameEquiv em f'
    have hcardm : affineHypersurfaceCard F (rename em f') = affineHypersurfaceCard F f' :=
      affineHypersurfaceCard_rename_equiv F em f'
    rw [hdegm, hcardm] at hres
    simpa only [hm_eq, Nat.add_sub_cancel] using hres

end ThreeRegimes

end MvPolynomial
