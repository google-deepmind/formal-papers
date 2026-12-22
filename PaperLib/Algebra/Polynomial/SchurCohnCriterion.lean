module

public import PaperLib.Algebra.Polynomial.SchurCohn

import Mathlib.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Reverse

/-!
# General Schur--Cohn Stability Criterion for Real Polynomials

This module proves the general degree-$n$ Schur--Cohn stability criterion for monic real
polynomials (`Polynomial.schurCohn_criterion`, `Polynomial.schurCohn_even_iff`,
`Polynomial.schurCohn_odd_iff`) via the degree-reducing Schur--Cohn step transformation
`Polynomial.schurCohnStep`, links the general determinant criteria to the explicit degree-$1$
through degree-$4$ criteria (`Polynomial.schurCohn_deg1_iff_det` through
`Polynomial.schurCohn_deg4_iff_det`), and characterizes Schur stability of arbitrary $n \times n$
real matrices via the Schur--Cohn determinants of their characteristic polynomials
(`Matrix.isSchurStable_iff_schurCohn`).

## Main declarations

- `Polynomial.schurCohnStep`, `Polynomial.schurCohnStep_def`,
  `Polynomial.isSchur_iff_schurCohnStep`, `Polynomial.schurCohnDetPlus_schurCohnStep`,
  `Polynomial.schurCohnDetMinus_schurCohnStep`
- `Polynomial.schurCohn_criterion`, `Polynomial.schurCohn_even_iff`,
  `Polynomial.schurCohn_odd_iff`
- `Polynomial.schurCohnDetPlus_deg3`, `Polynomial.schurCohnDetMinus_deg3`,
  `Polynomial.schurCohnDetPlus_deg4`, `Polynomial.schurCohnDetMinus_deg4`,
  `Polynomial.schurCohn_deg1_iff_det`, `Polynomial.schurCohn_deg2_iff_det`,
  `Polynomial.schurCohn_deg3_iff_det`, `Polynomial.schurCohn_deg4_iff_det`
- `Matrix.isSchurStable_iff_schurCohn`

## References

* Xiaoliang Li, *Stability analysis of heterogeneous oligopoly games of increasing players with
  quadratic costs*, arXiv:2112.13844 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### Schur--Cohn Step Transformation and Reduction Identities -/

/-- The degree-reducing Schur--Cohn transform of `p` at index `n`, defined by
$T_n(p)(X) = \sum_{k=0}^{n-1} (p_n p_{k+1} - p_0 p_{n-1-k}) X^k$. -/
@[expose] noncomputable def schurCohnStep (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range n,
    C (p.coeff n * p.coeff (k + 1) - p.coeff 0 * p.coeff (n - 1 - k)) * X ^ k

/-- Definitional unfolding of `Polynomial.schurCohnStep`. -/
theorem schurCohnStep_def (n : ℕ) (p : ℝ[X]) :
    schurCohnStep n p =
      ∑ k ∈ Finset.range n,
        C (p.coeff n * p.coeff (k + 1) - p.coeff 0 * p.coeff (n - 1 - k)) * X ^ k :=
  rfl

private lemma coeff_schurCohnStep (n : ℕ) (p : ℝ[X]) (k : ℕ) :
    (schurCohnStep n p).coeff k =
      if k < n then p.coeff n * p.coeff (k + 1) - p.coeff 0 * p.coeff (n - 1 - k) else 0 := by
  rw [schurCohnStep_def]
  change (lcoeff ℝ k) (∑ j ∈ Finset.range n,
    C (p.coeff n * p.coeff (j + 1) - p.coeff 0 * p.coeff (n - 1 - j)) * X ^ j) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk
      simp [hjk.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by
      have := Finset.mem_range.mp hj
      omega
    simp [hjk.symm]

private lemma natDegree_schurCohnStep_le (n : ℕ) (p : ℝ[X]) :
    (schurCohnStep n p).natDegree ≤ n - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_schurCohnStep]
  have hnot : ¬ k < n := by omega
  simp [hnot]

private lemma X_mul_schurCohnStep {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    X * schurCohnStep n p = C (p.coeff n) * p - C (p.coeff 0) * p.reflect n := by
  ext k
  rcases k with _ | k
  · simp [coeff_reflect]; ring
  · rw [coeff_X_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_reflect, coeff_schurCohnStep]
    by_cases hkn : k < n
    · have hk1 : k + 1 ≤ n := hkn
      have heq : n - (k + 1) = n - 1 - k := by omega
      simp only [hkn, ↓reduceIte, revAt_le hk1, heq]
    · have hgt : n < k + 1 := by omega
      have hnot : ¬ k < n := hkn
      simp only [hnot, ↓reduceIte, revAt_eq_self_of_lt hgt,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt), mul_zero, sub_self]

private lemma reflect_schurCohnStep {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hn : 1 ≤ n) :
    (schurCohnStep n p).reflect (n - 1) = p.reflect n - C (p.coeff 0) * p := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  ext k
  rw [coeff_reflect, coeff_sub, coeff_reflect, coeff_C_mul]
  by_cases hkn : k ≤ n - 1
  · have hlt : n - 1 - k < n := by omega
    have hkn' : k ≤ n := by omega
    have heq1 : n - 1 - k + 1 = n - k := by omega
    have heq2 : n - 1 - (n - 1 - k) = k := by omega
    rw [revAt_le hkn, coeff_schurCohnStep, revAt_le hkn']
    simp only [hlt, ↓reduceIte, hlead, one_mul, heq1, heq2]
  · have hgt1 : n - 1 < k := by omega
    have hnot : ¬ k < n := by omega
    rw [revAt_eq_self_of_lt hgt1, coeff_schurCohnStep]
    simp only [hnot, ↓reduceIte]
    by_cases hkn' : k = n
    · subst hkn'
      simp [revAt_le le_rfl, hlead]
    · have hgt : n < k := by omega
      rw [revAt_eq_self_of_lt hgt, coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]
      simp

private lemma X_mul_schurCohnStep_add_reflect {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hn : 1 ≤ n) :
    X * schurCohnStep n p + C (p.coeff 0) * (schurCohnStep n p).reflect (n - 1) =
      C (1 - (p.coeff 0) ^ 2) * p := by
  have h1 := X_mul_schurCohnStep hdeg.le
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  rw [hlead, C_1, one_mul] at h1
  rw [h1, reflect_schurCohnStep hp hdeg hn]
  simp only [C_sub, C_1, C_pow]
  ring

private lemma eval_reflect_one {n : ℕ} {p : ℝ[X]} (_hp : p.natDegree ≤ n) :
    (p.reflect n).eval 1 = p.eval 1 := by
  simp

private lemma eval_reflect_neg_one {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (p.reflect n).eval (-1) = (-1 : ℝ) ^ n * p.eval (-1) := by
  have h := eval₂_inv_reflect_mul_pow p (RingHom.id ℝ) (by norm_num : (-1 : ℝ) ≠ 0) hp
  have h' : (p.reflect n).eval (-1) * (-1 : ℝ) ^ n = p.eval (-1) := by
    simpa [inv_neg, inv_one] using h
  calc
    (p.reflect n).eval (-1)
        = (p.reflect n).eval (-1) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = ((p.reflect n).eval (-1) * (-1 : ℝ) ^ n) * (-1 : ℝ) ^ n := by ring
    _ = (-1 : ℝ) ^ n * p.eval (-1) := by rw [h', mul_comm]

private lemma eval_schurCohnStep_one {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    (schurCohnStep n p).eval 1 = (1 - p.coeff 0) * p.eval 1 := by
  have h := congr_arg (fun f : ℝ[X] ↦ f.eval 1) (X_mul_schurCohnStep hdeg.le)
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  simp only [eval_mul, eval_X, one_mul, eval_sub, eval_C, hlead, eval_reflect_one hdeg.le] at h
  linarith

private lemma eval_schurCohnStep_neg_one {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n - 1) * (schurCohnStep n p).eval (-1) =
      (1 - (-1 : ℝ) ^ n * p.coeff 0) * ((-1 : ℝ) ^ n * p.eval (-1)) := by
  have h := congr_arg (fun f : ℝ[X] ↦ f.eval (-1)) (X_mul_schurCohnStep hdeg.le)
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  simp only [eval_mul, eval_X, eval_sub, eval_C, hlead, one_mul,
    eval_reflect_neg_one hdeg.le] at h
  have hpow : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
    have : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    linarith
  calc
    (-1 : ℝ) ^ (n - 1) * (schurCohnStep n p).eval (-1)
        = (-1 : ℝ) ^ n * ((-1) * (schurCohnStep n p).eval (-1)) := by rw [hpow]; ring
    _ = (-1 : ℝ) ^ n * (p.eval (-1) - p.coeff 0 * ((-1 : ℝ) ^ n * p.eval (-1))) := by rw [h]
    _ = (1 - (-1 : ℝ) ^ n * p.coeff 0) * ((-1 : ℝ) ^ n * p.eval (-1)) := by ring

/-! ### Schur--Cohn Reduction Invariance (Rouché-type Argument) -/

private lemma isSchur_C_mul {α : ℝ} (hα : α ≠ 0) {p : ℝ[X]} :
    (C α * p).IsSchur ↔ p.IsSchur := by
  refine ⟨fun ⟨hp, hr⟩ ↦ ⟨right_ne_zero_of_mul hp, fun z hz ↦ hr z ?_⟩,
    fun ⟨hp, hr⟩ ↦ ⟨mul_ne_zero (C_ne_zero.mpr hα) hp, fun z hz ↦ hr z ?_⟩⟩
  · rw [IsRoot.def, Polynomial.map_mul, eval_mul, hz.eq_zero, mul_zero]
  · rw [IsRoot.def, Polynomial.map_mul, map_C, eval_mul, eval_C, Complex.coe_algebraMap] at hz
    exact IsRoot.def.mpr ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hα))

private lemma monic_C_inv_mul_schurCohnStep {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hn : 1 ≤ n) (ha0 : 1 - (p.coeff 0) ^ 2 ≠ 0) :
    (C (1 - (p.coeff 0) ^ 2)⁻¹ * schurCohnStep n p).Monic ∧
      (C (1 - (p.coeff 0) ^ 2)⁻¹ * schurCohnStep n p).natDegree = n - 1 := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  have hcoeff : (schurCohnStep n p).coeff (n - 1) = 1 - (p.coeff 0) ^ 2 := by
    rw [coeff_schurCohnStep]
    have hlt : n - 1 < n := by omega
    have h1 : n - 1 + 1 = n := by omega
    have h2 : n - 1 - (n - 1) = 0 := Nat.sub_self _
    simp only [hlt, ↓reduceIte, h1, h2, hlead, one_mul, sq]
  have hq_le : (C (1 - (p.coeff 0) ^ 2)⁻¹ * schurCohnStep n p).natDegree ≤ n - 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_schurCohnStep_le n p)
  have hq_c : (C (1 - (p.coeff 0) ^ 2)⁻¹ * schurCohnStep n p).coeff (n - 1) = 1 := by
    rw [coeff_C_mul, hcoeff, inv_mul_cancel₀ ha0]
  have hq_deg : (C (1 - (p.coeff 0) ^ 2)⁻¹ * schurCohnStep n p).natDegree = n - 1 :=
    le_antisymm hq_le (le_natDegree_of_ne_zero (by rw [hq_c]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hq_deg, hq_c], hq_deg⟩

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction <;> simp [*]

private lemma multiset_prod_lt_one {s : Multiset ℝ} (hne : s ≠ 0)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < 1) :
    0 ≤ s.prod ∧ s.prod < 1 := by
  induction s using Multiset.induction with
  | empty => exact absurd rfl hne
  | @cons a t ih =>
    obtain ⟨ha0, ha1⟩ := hs a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht
      simpa using ⟨ha0, ha1⟩
    · obtain ⟨ht0, ht1⟩ := ih ht fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.prod_cons]
      exact ⟨mul_nonneg ha0 ht0, by nlinarith⟩

private lemma abs_coeff_zero_lt_one_of_isSchur {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hn : 1 ≤ n) (hschur : p.IsSchur) :
    |p.coeff 0| < 1 := by
  set pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_monic : pC.Monic := hp.map _
  have hpC_deg : pC.natDegree = n := by rw [hp.natDegree_map, hdeg]
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hcard : pC.roots.card = n := hpC_deg ▸ hsplits.natDegree_eq_card_roots.symm
  have hne : pC.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  have hc0 : (p.coeff 0 : ℂ) = (-1 : ℂ) ^ n * pC.roots.prod := by
    have h := hsplits.coeff_zero_eq_prod_roots_of_monic hpC_monic
    rwa [hpC_deg, coeff_map, Complex.coe_algebraMap] at h
  have hnorm : |p.coeff 0| = (pC.roots.map norm).prod := by
    have hnrm := congr_arg norm hc0
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_multiset_prod_complex] at hnrm
    exact hnrm
  rw [hnorm]
  have hne_map : pC.roots.map norm ≠ 0 := by
    intro h0
    apply hne
    simpa using h0
  have hmem : ∀ r ∈ pC.roots.map norm, 0 ≤ r ∧ r < 1 := by
    intro r hr
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hr
    exact ⟨norm_nonneg α, hschur.2 α ((mem_roots hpC_monic.ne_zero).mp hα)⟩
  exact (multiset_prod_lt_one hne_map hmem).2

private lemma multiset_mul_pow_prod_inv_sub (w : ℂ) (hw : w ≠ 0) (s : Multiset ℂ) :
    w ^ s.card * (s.map fun α : ℂ ↦ w⁻¹ - α).prod = (s.map fun α : ℂ ↦ 1 - α * w).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons]
    have hmul : w * (w⁻¹ - a) = 1 - a * w := by
      rw [mul_sub, mul_inv_cancel₀ hw, mul_comm a w]
    calc
      (w * w ^ t.card) * ((w⁻¹ - a) * (t.map fun α : ℂ ↦ w⁻¹ - α).prod)
          = (w * (w⁻¹ - a)) * (w ^ t.card * (t.map fun α : ℂ ↦ w⁻¹ - α).prod) := by ring
      _ = (1 - a * w) * (t.map fun α : ℂ ↦ 1 - α * w).prod := by rw [hmul, ih]

private lemma multiset_prod_le_prod_pos {ι : Type*} (s : Multiset ι) (f g : ι → ℝ)
    (h : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ g x ∧ 0 < g x) :
    (s.map f).prod ≤ (s.map g).prod ∧ 0 < (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons a t ih =>
    obtain ⟨hf0, hfg, hg0⟩ := h a (Multiset.mem_cons_self a t)
    obtain ⟨ih_le, ih_pos⟩ := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_le_mul hfg ih_le (Multiset.prod_nonneg ?_) hg0.le, mul_pos hg0 ih_pos⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact (h x (Multiset.mem_cons_of_mem hx)).1

private lemma conj_eval_map_real (q : ℝ[X]) (z : ℂ) :
    starRingEnd ℂ ((q.map (algebraMap ℝ ℂ)).eval z) =
      (q.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) := by
  rw [eval_eq_sum_range, map_sum, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [coeff_map]

private lemma norm_reflect_le_of_isSchur {m : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = m)
    (hschur : p.IsSchur) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖((p.reflect m).map (algebraMap ℝ ℂ)).eval z‖ ≤ ‖(p.map (algebraMap ℝ ℂ)).eval z‖ ∧
      0 < ‖(p.map (algebraMap ℝ ℂ)).eval z‖ := by
  set pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_monic : pC.Monic := hp.map _
  have hpC_deg : pC.natDegree = m := by rw [hp.natDegree_map, hdeg]
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hcard : pC.roots.card = m := hpC_deg ▸ hsplits.natDegree_eq_card_roots.symm
  set w : ℂ := starRingEnd ℂ z
  have hw_norm : ‖w‖ = ‖z‖ := Complex.norm_conj z
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hw_norm ▸ hz))
  have href_eval : ((p.reflect m).map (algebraMap ℝ ℂ)).eval w =
      (pC.roots.map fun α : ℂ ↦ 1 - α * w).prod := by
    have hev := eval₂_inv_reflect_mul_pow p (algebraMap ℝ ℂ) (inv_ne_zero hw_ne) hdeg.le
    simp only [inv_inv, ← eval_map] at hev
    have hev' : ((p.reflect m).map (algebraMap ℝ ℂ)).eval w = w ^ m * pC.eval w⁻¹ := by
      calc
        ((p.reflect m).map (algebraMap ℝ ℂ)).eval w
            = (((p.reflect m).map (algebraMap ℝ ℂ)).eval w * (w⁻¹) ^ m) * w ^ m := by
              rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hw_ne, one_pow, mul_one]
        _ = pC.eval w⁻¹ * w ^ m := by rw [hev]
        _ = w ^ m * pC.eval w⁻¹ := by ring
    rw [hev', hsplits.eval_eq_prod_roots_of_monic hpC_monic w⁻¹, ← hcard]
    exact multiset_mul_pow_prod_inv_sub w hw_ne pC.roots
  have hnorm_ref :
      ‖((p.reflect m).map (algebraMap ℝ ℂ)).eval z‖ =
        (pC.roots.map fun α : ℂ ↦ ‖1 - α * w‖).prod := by
    calc
      ‖((p.reflect m).map (algebraMap ℝ ℂ)).eval z‖
          = ‖starRingEnd ℂ (((p.reflect m).map (algebraMap ℝ ℂ)).eval z)‖ :=
            (Complex.norm_conj _).symm
      _ = ‖((p.reflect m).map (algebraMap ℝ ℂ)).eval w‖ := by rw [conj_eval_map_real]
      _ = (pC.roots.map fun α : ℂ ↦ ‖1 - α * w‖).prod := by
            rw [href_eval, norm_multiset_prod_complex, Multiset.map_map]; rfl
  have hnorm_p : ‖pC.eval z‖ = (pC.roots.map fun α : ℂ ↦ ‖z - α‖).prod := by
    rw [hsplits.eval_eq_prod_roots_of_monic hpC_monic z, norm_multiset_prod_complex,
      Multiset.map_map]; rfl
  rw [hnorm_ref, hnorm_p]
  refine multiset_prod_le_prod_pos pC.roots (fun α ↦ ‖1 - α * w‖) (fun α ↦ ‖z - α‖) fun α hα ↦ ?_
  have hα_lt : ‖α‖ < 1 := hschur.2 α ((mem_roots hpC_monic.ne_zero).mp hα)
  have hpos : 0 < ‖z - α‖ := by
    have htri : ‖z‖ - ‖α‖ ≤ ‖z - α‖ := norm_sub_norm_le z α
    linarith
  have hdiff_sq : ‖z - α‖ ^ 2 - ‖1 - α * w‖ ^ 2 = (‖z‖ ^ 2 - 1) * (1 - ‖α‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [w, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hle_sq : ‖1 - α * w‖ ^ 2 ≤ ‖z - α‖ ^ 2 := by
    have h1 : 0 ≤ ‖z‖ ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
    linarith [mul_nonneg h1 h2]
  exact ⟨norm_nonneg _, by nlinarith [norm_nonneg (1 - α * w), norm_nonneg (z - α)], hpos⟩

/-- **Schur--Cohn reduction invariance**: a monic polynomial `p` of degree `n ≥ 1` is Schur
stable if and only if `|p.coeff 0| < 1` and its degree-reduced transform `schurCohnStep n p` is
Schur stable. -/
theorem isSchur_iff_schurCohnStep {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hn : 1 ≤ n) :
    p.IsSchur ↔ |p.coeff 0| < 1 ∧ (schurCohnStep n p).IsSchur := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  constructor
  · intro hschur
    have ha0 : |p.coeff 0| < 1 := abs_coeff_zero_lt_one_of_isSchur hp hdeg hn hschur
    have ha0_sq : 1 - (p.coeff 0) ^ 2 ≠ 0 := by nlinarith [abs_lt.mp ha0]
    have hq_ne : schurCohnStep n p ≠ 0 := by
      intro h0
      have hc := congr_arg (fun f : ℝ[X] ↦ f.coeff (n - 1)) h0
      rw [coeff_schurCohnStep, coeff_zero] at hc
      have hlt : n - 1 < n := by omega
      have h1 : n - 1 + 1 = n := by omega
      have h2 : n - 1 - (n - 1) = 0 := Nat.sub_self _
      simp only [hlt, ↓reduceIte, h1, h2, hlead, one_pow, ← sq] at hc
      exact ha0_sq hc
    refine ⟨ha0, hq_ne, fun z hz ↦ ?_⟩
    by_contra hz_ge
    push Not at hz_ge
    have hid := congr_arg (fun f : ℝ[X] ↦ (f.map (algebraMap ℝ ℂ)).eval z)
      (X_mul_schurCohnStep hdeg.le)
    simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_C,
      eval_mul, eval_X, eval_sub, eval_C, Complex.coe_algebraMap, hlead, Complex.ofReal_one,
      one_mul] at hid
    rw [IsRoot.def, eval_map] at hz
    have hz' : ((schurCohnStep n p).map (algebraMap ℝ ℂ)).eval z = 0 := by
      simpa [eval_map] using hz
    rw [hz', mul_zero] at hid
    have hpeq : (p.map (algebraMap ℝ ℂ)).eval z =
        (p.coeff 0 : ℂ) * ((p.reflect n).map (algebraMap ℝ ℂ)).eval z :=
      sub_eq_zero.mp hid.symm
    obtain ⟨hble, hbpos⟩ := norm_reflect_le_of_isSchur hp hdeg hschur hz_ge
    have hnorm_eq : ‖(p.map (algebraMap ℝ ℂ)).eval z‖ =
        |p.coeff 0| * ‖((p.reflect n).map (algebraMap ℝ ℂ)).eval z‖ := by
      rw [hpeq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlt_norm : |p.coeff 0| * ‖((p.reflect n).map (algebraMap ℝ ℂ)).eval z‖ <
        ‖(p.map (algebraMap ℝ ℂ)).eval z‖ := by
      calc
        |p.coeff 0| * ‖((p.reflect n).map (algebraMap ℝ ℂ)).eval z‖
            ≤ |p.coeff 0| * ‖(p.map (algebraMap ℝ ℂ)).eval z‖ :=
              mul_le_mul_of_nonneg_left hble (abs_nonneg _)
        _ < 1 * ‖(p.map (algebraMap ℝ ℂ)).eval z‖ := mul_lt_mul_of_pos_right ha0 hbpos
        _ = ‖(p.map (algebraMap ℝ ℂ)).eval z‖ := one_mul _
    linarith
  · rintro ⟨ha0, hq_schur⟩
    have ha0_sq : 1 - (p.coeff 0) ^ 2 ≠ 0 := by nlinarith [abs_lt.mp ha0]
    set α : ℝ := 1 - (p.coeff 0) ^ 2
    set q : ℝ[X] := C α⁻¹ * schurCohnStep n p
    obtain ⟨hq_monic, hq_deg⟩ := monic_C_inv_mul_schurCohnStep hp hdeg hn ha0_sq
    have hq_schur' : q.IsSchur := (isSchur_C_mul (inv_ne_zero ha0_sq)).mpr hq_schur
    have hpoly : X * q + C (p.coeff 0) * q.reflect (n - 1) = p := by
      have hid := congr_arg (C α⁻¹ * ·) (X_mul_schurCohnStep_add_reflect hp hdeg hn)
      have href : (C α⁻¹ * schurCohnStep n p).reflect (n - 1) =
          C α⁻¹ * (schurCohnStep n p).reflect (n - 1) := reflect_C_mul _ _ _
      calc
        X * q + C (p.coeff 0) * q.reflect (n - 1)
            = C α⁻¹ *
                (X * schurCohnStep n p + C (p.coeff 0) * (schurCohnStep n p).reflect (n - 1)) := by
              simp only [q, href]; ring
        _ = C α⁻¹ * (C α * p) := by rw [hid]
        _ = C (α⁻¹ * α) * p := by rw [← mul_assoc, ← C_mul]
        _ = p := by rw [inv_mul_cancel₀ ha0_sq, C_1, one_mul]
    refine ⟨hp.ne_zero, fun z hz ↦ ?_⟩
    by_contra hz_ge
    push Not at hz_ge
    have hid := congr_arg (fun f : ℝ[X] ↦ (f.map (algebraMap ℝ ℂ)).eval z) hpoly
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      eval_add, eval_mul, eval_X, eval_C, Complex.coe_algebraMap] at hid
    rw [IsRoot.def, eval_map] at hz
    have hz' : (p.map (algebraMap ℝ ℂ)).eval z = 0 := by simpa [eval_map] using hz
    rw [hz'] at hid
    have hqeq : z * (q.map (algebraMap ℝ ℂ)).eval z =
        -((p.coeff 0 : ℂ) * ((q.reflect (n - 1)).map (algebraMap ℝ ℂ)).eval z) :=
      eq_neg_of_add_eq_zero_left hid
    obtain ⟨hble, hbpos⟩ := norm_reflect_le_of_isSchur hq_monic hq_deg hq_schur' hz_ge
    have hnorm_eq : ‖z‖ * ‖(q.map (algebraMap ℝ ℂ)).eval z‖ =
        |p.coeff 0| * ‖((q.reflect (n - 1)).map (algebraMap ℝ ℂ)).eval z‖ := by
      rw [← norm_mul, hqeq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlt_norm : |p.coeff 0| * ‖((q.reflect (n - 1)).map (algebraMap ℝ ℂ)).eval z‖ <
        ‖z‖ * ‖(q.map (algebraMap ℝ ℂ)).eval z‖ := by
      calc
        |p.coeff 0| * ‖((q.reflect (n - 1)).map (algebraMap ℝ ℂ)).eval z‖
            ≤ |p.coeff 0| * ‖(q.map (algebraMap ℝ ℂ)).eval z‖ :=
              mul_le_mul_of_nonneg_left hble (abs_nonneg _)
        _ < 1 * ‖(q.map (algebraMap ℝ ℂ)).eval z‖ := mul_lt_mul_of_pos_right ha0 hbpos
        _ ≤ ‖z‖ * ‖(q.map (algebraMap ℝ ℂ)).eval z‖ := mul_le_mul_of_nonneg_right hz_ge hbpos.le
    linarith

/-! ### Determinant Reduction Formula for `schurCohnStep` -/

private def pairMat (a b : ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    (if i.val = j.val then a else 0) + (if i.val + j.val + 1 = d then b else 0)

private lemma pairMat_det (a b : ℝ) :
    ∀ d : ℕ, (pairMat a b d).det = (a + b) ^ ((d + 1) / 2) * (a - b) ^ (d / 2)
  | 0 => by simp [Matrix.det_fin_zero]
  | 1 => by simp [pairMat]
  | d + 2 => by
    have ih := pairMat_det a b d
    have hrow0 : (pairMat a b (d + 2)).det =
        a * ((pairMat a b (d + 2)).submatrix Fin.succ Fin.succ).det +
        (-1 : ℝ) ^ (d + 1) * b *
          ((pairMat a b (d + 2)).submatrix Fin.succ (Fin.last (d + 1)).succAbove).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hmid : ∑ i : Fin d, (-1 : ℝ) ^ (i.val + 1) *
          pairMat a b (d + 2) 0 (i.castSucc.succ) *
          ((pairMat a b (d + 2)).submatrix Fin.succ i.castSucc.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : pairMat a b (d + 2) 0 i.castSucc.succ = 0 := by
          simp [pairMat]; omega
        simp [h0]
      have h00 : pairMat a b (d + 2) 0 0 = a := by simp [pairMat]
      have h0L : pairMat a b (d + 2) 0 (Fin.last d).succ = b := by simp [pairMat]
      have hL : (Fin.last d).succ = Fin.last (d + 1) := by ext; simp
      rw [Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero]
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [hmid, zero_add, h0L]
      simp only [hL, Fin.val_last]
    let M1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      (pairMat a b (d + 2)).submatrix Fin.succ Fin.succ
    have hM1 : M1.det = a * (pairMat a b d).det := by
      rw [Matrix.det_succ_row M1 (Fin.last d), Fin.sum_univ_castSucc]
      have hzero : ∑ i : Fin d, (-1 : ℝ) ^ (d + i.val) * M1 (Fin.last d) i.castSucc *
          (M1.submatrix (Fin.last d).succAbove i.castSucc.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : M1 (Fin.last d) i.castSucc = 0 := by
          simp [M1, pairMat]; omega
        simp [h0]
      have hLL : M1 (Fin.last d) (Fin.last d) = a := by simp [M1, pairMat]
      have hsub1 : M1.submatrix (Fin.last d).succAbove (Fin.last d).succAbove = pairMat a b d := by
        ext i j
        have heq : i.val + 1 + (j.val + 1) = d + 1 ↔ i.val + j.val + 1 = d := by omega
        simp [M1, pairMat, Fin.succAbove_last, heq]
      simp only [Fin.val_last, Fin.val_castSucc, hzero, zero_add, hLL, hsub1]
      have hpow : (-1 : ℝ) ^ (d + d) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hpow, one_mul]
    let M2 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      (pairMat a b (d + 2)).submatrix Fin.succ (Fin.last (d + 1)).succAbove
    have hM2 : M2.det = (-1 : ℝ) ^ d * b * (pairMat a b d).det := by
      rw [Matrix.det_succ_row M2 (Fin.last d), Fin.sum_univ_succ]
      have hzero : ∑ i : Fin d, (-1 : ℝ) ^ (d + (i.val + 1)) * M2 (Fin.last d) i.succ *
          (M2.submatrix (Fin.last d).succAbove i.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : M2 (Fin.last d) i.succ = 0 := by
          simp [M2, pairMat, Fin.succAbove_last]; omega
        simp [h0]
      have hL0 : M2 (Fin.last d) 0 = b := by
        simp [M2, pairMat, Fin.succAbove_last]
      have hsub2 : M2.submatrix (Fin.last d).succAbove (0 : Fin (d + 1)).succAbove =
          pairMat a b d := by
        ext i j
        have heq : i.val + 1 + (j.val + 1) = d + 1 ↔ i.val + j.val + 1 = d := by omega
        simp [M2, pairMat, Fin.succAbove_last, Fin.succAbove_zero, heq]
      simp only [Fin.val_last, Fin.val_zero, Fin.val_succ, add_zero, hzero, hL0, hsub2]
    have hsign : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ d = -1 := by
      rw [← pow_add]
      have : (-1 : ℝ) ^ (2 * d + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      simpa [show d + 1 + d = 2 * d + 1 by omega] using this
    rw [hrow0, hM1, hM2, ih]
    have hpow1 : (d + 2 + 1) / 2 = (d + 1) / 2 + 1 := by omega
    have hpow2 : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hpow1, hpow2, pow_succ, pow_succ]
    linear_combination b ^ 2 * (a + b) ^ ((d + 1) / 2) * (a - b) ^ (d / 2) * hsign

private def schurCohnRedMat (a₀ aₙ s : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k c : Fin (m + 1) ↦
    if c.val < m then
      (if k.val = c.val then aₙ else 0) + (if k.val + c.val = m then -s * a₀ else 0)
    else if k.val = m then 1 else 0

private lemma schurCohnRedMat_det (a₀ aₙ s : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (schurCohnRedMat a₀ aₙ s m).det =
      aₙ * (aₙ - s * a₀) ^ (m / 2) * (aₙ + s * a₀) ^ ((m - 1) / 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hrow0 : (schurCohnRedMat a₀ aₙ s (d + 1)).det =
      aₙ * ((schurCohnRedMat a₀ aₙ s (d + 1)).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hzero : ∑ i : Fin (d + 1), (-1 : ℝ) ^ (i.val + 1) *
        schurCohnRedMat a₀ aₙ s (d + 1) 0 i.succ *
        ((schurCohnRedMat a₀ aₙ s (d + 1)).submatrix Fin.succ i.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i.val < d + 1 := i.isLt
      have h0 : schurCohnRedMat a₀ aₙ s (d + 1) 0 i.succ = 0 := by
        simp only [schurCohnRedMat, Matrix.of_apply, Fin.val_zero, Fin.val_succ]
        by_cases hlt : i.val + 1 < d + 1
        · have hne : i.val ≠ d := by omega
          simp [hlt, hne]
        · simp [hlt]
      rw [h0]; simp
    have h00 : schurCohnRedMat a₀ aₙ s (d + 1) 0 0 = aₙ := by
      simp [schurCohnRedMat]
    simp only [Fin.val_succ, hzero, add_zero, Fin.val_zero, pow_zero, one_mul, h00,
      Fin.succAbove_zero]
  let R1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    (schurCohnRedMat a₀ aₙ s (d + 1)).submatrix Fin.succ Fin.succ
  have hR1 : R1.det = (pairMat aₙ (-s * a₀) d).det := by
    rw [← Matrix.det_transpose, Matrix.det_succ_row R1.transpose (Fin.last d)]
    rw [Fin.sum_univ_castSucc]
    have hzero : ∑ i : Fin d, (-1 : ℝ) ^ (d + i.val) *
        R1.transpose (Fin.last d) i.castSucc *
        (R1.transpose.submatrix (Fin.last d).succAbove i.castSucc.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i.val < d := i.isLt
      have h0 : R1.transpose (Fin.last d) i.castSucc = 0 := by
        simp only [Matrix.transpose_apply, R1, Matrix.submatrix_apply, schurCohnRedMat,
          Matrix.of_apply, Fin.val_last, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> first | omega | simp
      rw [h0]; simp
    have hLL : R1.transpose (Fin.last d) (Fin.last d) = 1 := by
      simp [R1, schurCohnRedMat]
    have hsub : (R1.transpose.submatrix (Fin.last d).succAbove
        (Fin.last d).succAbove).det = (pairMat aₙ (-s * a₀) d).det := by
      rw [← Matrix.det_transpose]
      congr 1
      ext i j
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.succAbove_last, R1,
        schurCohnRedMat, Matrix.of_apply, pairMat, Fin.val_succ, Fin.val_castSucc]
      have hj : j.val < d := j.isLt
      have hlt : j.val + 1 < d + 1 := by omega
      have heq2 : i.val + 1 + (j.val + 1) = d + 1 ↔ i.val + j.val + 1 = d := by omega
      simp [hlt, heq2]
    have hpow : (-1 : ℝ) ^ (d + d) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    simp only [Fin.val_last, Fin.val_castSucc, hzero, zero_add, hLL, hpow, one_mul, mul_one, hsub]
  rw [hrow0, hR1, pairMat_det]
  have hd1 : d + 1 - 1 = d := by omega
  rw [hd1]
  ring

private lemma det_schurCohnStep_aux {n m : ℕ} {p : ℝ[X]} (hm : 1 ≤ m) (hmn : m < n)
    (hp : p.coeff n ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) :
    (schurCohnUpperMatrix (schurCohnStep n p) (n - 1) m +
        s • schurCohnHankelMatrix (schurCohnStep n p) m).det =
      (p.coeff n - s * p.coeff 0) ^ (m / 2) * (p.coeff n + s * p.coeff 0) ^ ((m - 1) / 2) *
        (schurCohnUpperMatrix p n (m + 1) + s • schurCohnHankelMatrix p (m + 1)).det := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    schurCohnUpperMatrix p n (m + 1) + s • schurCohnHankelMatrix p (m + 1)
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    schurCohnRedMat (p.coeff 0) (p.coeff n) s m
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A * R
  have hM_mul_col : ∀ r : Fin (m + 1), ∀ c : Fin (m + 1), c.val < m →
      ∃ hmc : m - c.val < m + 1,
        M r c = A r c * p.coeff n + A r ⟨m - c.val, hmc⟩ * (-s * p.coeff 0) := by
    intro r c hc
    have hmc : m - c.val < m + 1 := by omega
    refine ⟨hmc, ?_⟩
    change (∑ k : Fin (m + 1), A r k * R k c) = _
    have hsum1 : (∑ k : Fin (m + 1), A r k * if k.val = c.val then p.coeff n else 0) =
        A r c * p.coeff n := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc
        have hk' : k.val ≠ c.val := Fin.val_ne_of_ne hkc
        simp [hk']
      · intro hc'; exact absurd (Finset.mem_univ c) hc'
    have hsum2 : (∑ k : Fin (m + 1), A r k * if k.val + c.val = m then -s * p.coeff 0 else 0) =
        A r ⟨m - c.val, hmc⟩ * (-s * p.coeff 0) := by
      rw [Finset.sum_eq_single ⟨m - c.val, hmc⟩]
      · simp [show m - c.val + c.val = m by omega]
      · intro k _ hk_ne
        have hk' : k.val + c.val ≠ m := by
          intro heq
          apply hk_ne
          exact Fin.ext (by dsimp; omega)
        simp [hk']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    calc
      ∑ k : Fin (m + 1), A r k * R k c
          = ∑ k : Fin (m + 1),
              (A r k * (if k.val = c.val then p.coeff n else 0) +
                A r k * (if k.val + c.val = m then -s * p.coeff 0 else 0)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [R, schurCohnRedMat, Matrix.of_apply, hc, ↓reduceIte, mul_add]
      _ = (∑ k : Fin (m + 1), A r k * if k.val = c.val then p.coeff n else 0) +
            (∑ k : Fin (m + 1), A r k * if k.val + c.val = m then -s * p.coeff 0 else 0) :=
          Finset.sum_add_distrib
      _ = A r c * p.coeff n + A r ⟨m - c.val, hmc⟩ * (-s * p.coeff 0) := by rw [hsum1, hsum2]
  have hM_row : ∀ c : Fin (m + 1),
      M (Fin.last m) c = if c = Fin.last m then p.coeff n else 0 := by
    intro c
    by_cases hcm : c.val < m
    · have hne : c ≠ Fin.last m := by intro h; rw [h, Fin.val_last] at hcm; omega
      obtain ⟨hmc, hM⟩ := hM_mul_col (Fin.last m) c hcm
      rw [hM]
      have hU1 : schurCohnUpperMatrix p n (m + 1) (Fin.last m) c = 0 := by
        simp [show ¬ m ≤ c.val by omega]
      have hH1 : schurCohnHankelMatrix p (m + 1) (Fin.last m) c =
          if c.val = 0 then p.coeff 0 else 0 := by
        simp only [schurCohnHankelMatrix_apply, Fin.val_last, Nat.add_sub_cancel]
        by_cases hc0 : c.val = 0
        · simp [hc0]
        · simp [hc0, show ¬ m + c.val ≤ m by omega]
      have hU2 : schurCohnUpperMatrix p n (m + 1) (Fin.last m) ⟨m - c.val, hmc⟩ =
          if c.val = 0 then p.coeff n else 0 := by
        simp only [schurCohnUpperMatrix_apply, Fin.val_last]
        by_cases hc0 : c.val = 0
        · simp [hc0]
        · have hnot : ¬ m ≤ m - c.val := by omega
          simp [hc0, hnot]
      have hH2 : schurCohnHankelMatrix p (m + 1) (Fin.last m) ⟨m - c.val, hmc⟩ = 0 := by
        simp [show ¬ m + (m - c.val) ≤ m by omega]
      simp only [hne, ↓reduceIte, A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hU1, hH1, hU2, hH2]
      by_cases hc0 : c.val = 0
      · simp [hc0]; ring
      · simp [hc0]
    · have hcm_eq : c = Fin.last m := by ext; simp; omega
      subst hcm_eq
      simp only [M, Matrix.mul_apply, ↓reduceIte]
      rw [Finset.sum_eq_single (Fin.last m)]
      · have hR : R (Fin.last m) (Fin.last m) = 1 := by simp [R, schurCohnRedMat]
        have hU : schurCohnUpperMatrix p n (m + 1) (Fin.last m) (Fin.last m) = p.coeff n := by
          simp
        have hH : schurCohnHankelMatrix p (m + 1) (Fin.last m) (Fin.last m) = 0 := by
          simp [show ¬ m + m ≤ m by omega]
        simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hR, hU, hH, mul_one,
          mul_zero, add_zero]
      · intro k _ hk_ne
        have hR : R k (Fin.last m) = 0 := by
          simp only [R, schurCohnRedMat, Matrix.of_apply, Fin.val_last, lt_self_iff_false,
            ↓reduceIte]
          have hk' : k.val ≠ m := by intro h; apply hk_ne; ext; exact h
          simp [hk']
        simp [hR]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  have hM_sub : M.submatrix Fin.castSucc Fin.castSucc =
      schurCohnUpperMatrix (schurCohnStep n p) (n - 1) m +
        s • schurCohnHankelMatrix (schurCohnStep n p) m := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    obtain ⟨hmc, hM⟩ := hM_mul_col r.castSucc c.castSucc c.isLt
    simp only [Fin.val_castSucc] at hM
    rw [hM]
    have hc_lt : c.val < m := c.isLt
    have hr_lt : r.val < m := r.isLt
    have hU1 : schurCohnUpperMatrix p n (m + 1) r.castSucc c.castSucc =
        if r.val ≤ c.val then p.coeff (n - (c.val - r.val)) else 0 := by
      simp only [schurCohnUpperMatrix_apply, Fin.val_castSucc]
      by_cases hrc : r.val ≤ c.val
      · have hcn : c.val - r.val ≤ n := by omega
        simp [hrc, hcn]
      · simp [hrc]
    have hH1 : schurCohnHankelMatrix p (m + 1) r.castSucc c.castSucc =
        if r.val + c.val ≤ m then p.coeff (m - (r.val + c.val)) else 0 := by
      simp
    have hU2 : schurCohnUpperMatrix p n (m + 1) r.castSucc ⟨m - c.val, hmc⟩ =
        if r.val + c.val ≤ m then p.coeff (n - m + (r.val + c.val)) else 0 := by
      simp only [schurCohnUpperMatrix_apply, Fin.val_castSucc]
      by_cases hrc : r.val + c.val ≤ m
      · have h1 : r.val ≤ m - c.val := by omega
        have h2 : m - c.val - r.val ≤ n := by omega
        have h3 : n - (m - c.val - r.val) = n - m + (r.val + c.val) := by omega
        simp only [hrc, h1, h2, h3, and_self, ↓reduceIte]
      · have h1 : ¬ r.val ≤ m - c.val := by omega
        simp [hrc, h1]
    have hH2 : schurCohnHankelMatrix p (m + 1) r.castSucc ⟨m - c.val, hmc⟩ =
        if r.val ≤ c.val then p.coeff (c.val - r.val) else 0 := by
      simp only [schurCohnHankelMatrix_apply, Fin.val_castSucc, Nat.add_sub_cancel]
      by_cases hrc : r.val ≤ c.val
      · have h1 : r.val + (m - c.val) ≤ m := by omega
        have h2 : m - (r.val + (m - c.val)) = c.val - r.val := by omega
        simp [hrc, h1, h2]
      · have h1 : ¬ r.val + (m - c.val) ≤ m := by omega
        simp [hrc, h1]
    have hU_rhs : schurCohnUpperMatrix (schurCohnStep n p) (n - 1) m r c =
        if r.val ≤ c.val then
          p.coeff n * p.coeff (n - (c.val - r.val)) - p.coeff 0 * p.coeff (c.val - r.val)
        else 0 := by
      simp only [schurCohnUpperMatrix_apply]
      by_cases hrc : r.val ≤ c.val
      · have hcn : c.val - r.val ≤ n - 1 := by omega
        have hlt : n - 1 - (c.val - r.val) < n := by omega
        have h1 : n - 1 - (c.val - r.val) + 1 = n - (c.val - r.val) := by omega
        have h2 : n - 1 - (n - 1 - (c.val - r.val)) = c.val - r.val := by omega
        simp only [hrc, hcn, and_self, ↓reduceIte, coeff_schurCohnStep, hlt, h1, h2]
      · simp [hrc]
    have hH_rhs : schurCohnHankelMatrix (schurCohnStep n p) m r c =
        if r.val + c.val ≤ m - 1 then
          p.coeff n * p.coeff (m - (r.val + c.val)) - p.coeff 0 * p.coeff (n - m + (r.val + c.val))
        else 0 := by
      simp only [schurCohnHankelMatrix_apply]
      by_cases hrc : r.val + c.val ≤ m - 1
      · have hlt : m - 1 - (r.val + c.val) < n := by omega
        have h1 : m - 1 - (r.val + c.val) + 1 = m - (r.val + c.val) := by omega
        have h2 : n - 1 - (m - 1 - (r.val + c.val)) = n - m + (r.val + c.val) := by omega
        simp only [hrc, ↓reduceIte, coeff_schurCohnStep, hlt, h1, h2]
      · simp [hrc]
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU1, hH1, hU2, hH2,
      hU_rhs, hH_rhs]
    by_cases hrc : r.val ≤ c.val
    · by_cases hsum : r.val + c.val ≤ m - 1
      · have hle : r.val + c.val ≤ m := by omega
        simp only [hrc, hsum, hle, ↓reduceIte]
        linear_combination -(p.coeff 0 * p.coeff (c.val - r.val)) * hs
      · by_cases heq : r.val + c.val = m
        · have hle : r.val + c.val ≤ m := by omega
          have hz : m - (r.val + c.val) = 0 := by omega
          have hn' : n - m + (r.val + c.val) = n := by omega
          simp only [hrc, hsum, hle, hz, hn', ↓reduceIte]
          linear_combination -(p.coeff 0 * p.coeff (c.val - r.val)) * hs
        · have hgt : ¬ r.val + c.val ≤ m := by omega
          simp only [hrc, hsum, hgt, ↓reduceIte]
          linear_combination -(p.coeff 0 * p.coeff (c.val - r.val)) * hs
    · by_cases hsum : r.val + c.val ≤ m - 1
      · have hle : r.val + c.val ≤ m := by omega
        simp only [hrc, hsum, hle, ↓reduceIte]
        ring
      · by_cases heq : r.val + c.val = m
        · have hle : r.val + c.val ≤ m := by omega
          have hz : m - (r.val + c.val) = 0 := by omega
          have hn' : n - m + (r.val + c.val) = n := by omega
          simp only [hrc, hsum, hle, hz, hn', ↓reduceIte]
          ring
        · have hgt : ¬ r.val + c.val ≤ m := by omega
          simp only [hrc, hsum, hgt, ↓reduceIte]
          ring
  have hM_det : M.det = p.coeff n *
      (schurCohnUpperMatrix (schurCohnStep n p) (n - 1) m +
        s • schurCohnHankelMatrix (schurCohnStep n p) m).det := by
    rw [Matrix.det_succ_row M (Fin.last m), Fin.sum_univ_castSucc]
    have hzero : ∑ i : Fin m, (-1 : ℝ) ^ (m + i.val) * M (Fin.last m) i.castSucc *
        (M.submatrix (Fin.last m).succAbove i.castSucc.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i.castSucc ≠ Fin.last m := by
        intro h; have := congr_arg Fin.val h; simp at this; omega
      simp [hM_row, hi]
    have hpow : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsub : M.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        M.submatrix Fin.castSucc Fin.castSucc := by
      ext i j; simp [Fin.succAbove_last]
    simp only [Fin.val_last, Fin.val_castSucc, hzero, zero_add, hM_row (Fin.last m), ↓reduceIte,
      hpow, one_mul, hsub, hM_sub]
  have hmul : A.det * R.det = p.coeff n *
      (schurCohnUpperMatrix (schurCohnStep n p) (n - 1) m +
        s • schurCohnHankelMatrix (schurCohnStep n p) m).det := by
    rw [← Matrix.det_mul, ← hM_det]
  rw [schurCohnRedMat_det (p.coeff 0) (p.coeff n) s hm] at hmul
  exact mul_left_cancel₀ hp (by linear_combination -hmul)

/-- Step-reduction formula for the plus Schur--Cohn determinants: for `1 ≤ m < n` and
`p.coeff n ≠ 0`, $\Delta_m^+(T_n p, n - 1) = (p_n - p_0)^{\lfloor m/2 \rfloor}
(p_n + p_0)^{\lfloor (m-1)/2 \rfloor} \Delta_{m+1}^+(p, n)$. -/
theorem schurCohnDetPlus_schurCohnStep {n m : ℕ} {p : ℝ[X]} (hm : 1 ≤ m) (hmn : m < n)
    (hp : p.coeff n ≠ 0) :
    schurCohnDetPlus (schurCohnStep n p) (n - 1) m =
      (p.coeff n - p.coeff 0) ^ (m / 2) * (p.coeff n + p.coeff 0) ^ ((m - 1) / 2) *
        schurCohnDetPlus p n (m + 1) := by
  have h := det_schurCohnStep_aux hm hmn hp (s := 1) (by norm_num)
  rw [schurCohnDetPlus_def, schurCohnDetPlus_def]
  simpa [one_smul] using h

/-- Step-reduction formula for the minus Schur--Cohn determinants: for `1 ≤ m < n` and
`p.coeff n ≠ 0`, $\Delta_m^-(T_n p, n - 1) = (p_n + p_0)^{\lfloor m/2 \rfloor}
(p_n - p_0)^{\lfloor (m-1)/2 \rfloor} \Delta_{m+1}^-(p, n)$. -/
theorem schurCohnDetMinus_schurCohnStep {n m : ℕ} {p : ℝ[X]} (hm : 1 ≤ m) (hmn : m < n)
    (hp : p.coeff n ≠ 0) :
    schurCohnDetMinus (schurCohnStep n p) (n - 1) m =
      (p.coeff n + p.coeff 0) ^ (m / 2) * (p.coeff n - p.coeff 0) ^ ((m - 1) / 2) *
        schurCohnDetMinus p n (m + 1) := by
  have h := det_schurCohnStep_aux hm hmn hp (s := -1) (by norm_num)
  rw [schurCohnDetMinus_def, schurCohnDetMinus_def]
  simp only [neg_one_smul, neg_mul, one_mul] at h
  simpa only [sub_eq_add_neg, neg_neg] using h

private lemma schurCohnDetPlus_C_mul (α : ℝ) (g : ℝ[X]) (k m : ℕ) :
    schurCohnDetPlus (C α * g) k m = α ^ m * schurCohnDetPlus g k m := by
  have hU : schurCohnUpperMatrix (C α * g) k m = α • schurCohnUpperMatrix g k m := by
    ext r c; simp only [schurCohnUpperMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      coeff_C_mul]; split_ifs <;> ring
  have hH : schurCohnHankelMatrix (C α * g) m = α • schurCohnHankelMatrix g m := by
    ext r c; simp only [schurCohnHankelMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      coeff_C_mul]; split_ifs <;> ring
  rw [schurCohnDetPlus_def, schurCohnDetPlus_def, hU, hH, ← smul_add, Matrix.det_smul,
    Fintype.card_fin]

private lemma schurCohnDetMinus_C_mul (α : ℝ) (g : ℝ[X]) (k m : ℕ) :
    schurCohnDetMinus (C α * g) k m = α ^ m * schurCohnDetMinus g k m := by
  have hU : schurCohnUpperMatrix (C α * g) k m = α • schurCohnUpperMatrix g k m := by
    ext r c; simp only [schurCohnUpperMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      coeff_C_mul]; split_ifs <;> ring
  have hH : schurCohnHankelMatrix (C α * g) m = α • schurCohnHankelMatrix g m := by
    ext r c; simp only [schurCohnHankelMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      coeff_C_mul]; split_ifs <;> ring
  rw [schurCohnDetMinus_def, schurCohnDetMinus_def, hU, hH, ← smul_sub, Matrix.det_smul,
    Fintype.card_fin]

/-! ### General Degree-$n$ Schur--Cohn Stability Criterion -/

/-- **General Schur--Cohn Stability Criterion**: a monic polynomial $p \in \mathbb{R}[X]$ of
degree $n$ is Schur stable if and only if $p(1) > 0$, $(-1)^n p(-1) > 0$, and
$\Delta_i^+(p, n) > 0$, $\Delta_i^-(p, n) > 0$ for all $0 < i < n$ with $i \not\equiv n \pmod 2$.
-/
theorem schurCohn_criterion {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    p.IsSchur ↔
      0 < p.eval 1 ∧ 0 < (-1 : ℝ) ^ n * p.eval (-1) ∧
        ∀ i : ℕ, 0 < i → i < n → i % 2 ≠ n % 2 →
          0 < schurCohnDetPlus p n i ∧ 0 < schurCohnDetMinus p n i := by
  induction n generalizing p with
  | zero =>
    have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp hdeg
    subst hp1
    simp only [pow_zero, one_mul, eval_one, zero_lt_one, true_and]
    refine ⟨fun _ _ hi0 hi _ ↦ by omega, fun _ ↦ ⟨one_ne_zero, fun z hz ↦ ?_⟩⟩
    simp at hz
  | succ k ih =>
    rcases k with _ | k
    · have ha0 : p = X + C (p.coeff 0) := by
        have hlt : p.natDegree < 2 := by omega
        have hlead : p.coeff 1 = 1 := by simpa [hdeg] using hp.coeff_natDegree
        conv_lhs =>
          rw [as_sum_range' p 2 hlt, Finset.sum_range_succ, Finset.sum_range_one]
        simp [← C_mul_X_pow_eq_monomial, hlead, add_comm]
      rw [ha0, schurCohn_deg1_iff]
      have hev1 : (X + C (p.coeff 0)).eval 1 = 1 + p.coeff 0 := by simp
      have hevm1 : (-1 : ℝ) ^ 1 * (X + C (p.coeff 0)).eval (-1) = 1 - p.coeff 0 := by
        simp; ring
      rw [hev1, hevm1]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun i hi0 hi1 _ ↦ by omega⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    · set n : ℕ := k + 2
      have hn : 1 ≤ n := by omega
      have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
      have hlead' : p.coeff n ≠ 0 := by rw [hlead]; exact one_ne_zero
      have hstep_bridge (ha0 : |p.coeff 0| < 1) :
          (0 < (schurCohnStep n p).eval 1 ↔ 0 < p.eval 1) ∧
          (0 < (-1 : ℝ) ^ (n - 1) * (schurCohnStep n p).eval (-1) ↔
            0 < (-1 : ℝ) ^ n * p.eval (-1)) ∧
          (∀ m : ℕ, 0 < m → m < n - 1 → m % 2 ≠ (n - 1) % 2 →
            (0 < schurCohnDetPlus (schurCohnStep n p) (n - 1) m ↔
              0 < schurCohnDetPlus p n (m + 1)) ∧
            (0 < schurCohnDetMinus (schurCohnStep n p) (n - 1) m ↔
              0 < schurCohnDetMinus p n (m + 1))) := by
        obtain ⟨hm1, hp1⟩ := abs_lt.mp ha0
        have h1mp : 0 < 1 - p.coeff 0 := by linarith
        have h1pp : 0 < 1 + p.coeff 0 := by linarith
        have halt : 0 < 1 - (-1 : ℝ) ^ n * p.coeff 0 := by
          rcases neg_one_pow_eq_or ℝ n with hpow | hpow <;> rw [hpow] <;> linarith
        refine ⟨?_, ?_, ?_⟩
        · rw [eval_schurCohnStep_one hp hdeg]
          exact mul_pos_iff_of_pos_left h1mp
        · rw [eval_schurCohnStep_neg_one hp hdeg hn]
          exact mul_pos_iff_of_pos_left halt
        · intro m hm0 hm_lt _
          have hm_lt' : m < n := by omega
          rw [@schurCohnDetPlus_schurCohnStep n m p hm0 hm_lt' hlead',
            @schurCohnDetMinus_schurCohnStep n m p hm0 hm_lt' hlead', hlead]
          have hfp : 0 < (1 - p.coeff 0) ^ (m / 2) * (1 + p.coeff 0) ^ ((m - 1) / 2) := by
            positivity
          have hfm : 0 < (1 + p.coeff 0) ^ (m / 2) * (1 - p.coeff 0) ^ ((m - 1) / 2) := by
            positivity
          exact ⟨mul_pos_iff_of_pos_left hfp, mul_pos_iff_of_pos_left hfm⟩
      constructor
      · intro hschur
        obtain ⟨ha0, hq_schur⟩ := (isSchur_iff_schurCohnStep hp hdeg hn).mp hschur
        have ha0_sq : 1 - (p.coeff 0) ^ 2 > 0 := by nlinarith [abs_lt.mp ha0]
        set α : ℝ := 1 - (p.coeff 0) ^ 2
        set q : ℝ[X] := C α⁻¹ * schurCohnStep n p
        obtain ⟨hq_monic, hq_deg⟩ := monic_C_inv_mul_schurCohnStep hp hdeg hn ha0_sq.ne'
        have hq_schur' : q.IsSchur := (isSchur_C_mul (inv_ne_zero ha0_sq.ne')).mpr hq_schur
        have hq_deg' : q.natDegree = k + 1 := hq_deg
        obtain ⟨hq1, hqm1, hq_dets⟩ := (ih hq_monic hq_deg').mp hq_schur'
        have hα_inv : 0 < α⁻¹ := inv_pos.mpr ha0_sq
        have hq_step1 : 0 < (schurCohnStep n p).eval 1 := by
          rw [eval_mul, eval_C] at hq1
          exact (mul_pos_iff_of_pos_left hα_inv).mp hq1
        have hq_stepm1 : 0 < (-1 : ℝ) ^ (n - 1) * (schurCohnStep n p).eval (-1) := by
          rw [eval_mul, eval_C] at hqm1
          have hn1 : k + 1 = n - 1 := by omega
          have hpow : (-1 : ℝ) ^ (k + 1) * (α⁻¹ * (schurCohnStep n p).eval (-1)) =
              α⁻¹ * ((-1 : ℝ) ^ (n - 1) * (schurCohnStep n p).eval (-1)) := by
            rw [hn1]; ring
          rw [hpow] at hqm1
          exact (mul_pos_iff_of_pos_left hα_inv).mp hqm1
        obtain ⟨hb1, hbm1, hbd⟩ := hstep_bridge ha0
        refine ⟨hb1.mp hq_step1, hbm1.mp hq_stepm1, fun i hi0 hin hpar ↦ ?_⟩
        by_cases hi1 : i = 1
        · subst hi1
          rw [schurCohnDetPlus_one hp hdeg, schurCohnDetMinus_one hp hdeg]
          have h := abs_lt.mp ha0
          exact ⟨by linarith, by linarith⟩
        · have hm0 : 0 < i - 1 := by omega
          have hm_lt : i - 1 < n - 1 := by omega
          have hm_par : (i - 1) % 2 ≠ (n - 1) % 2 := by omega
          obtain ⟨hd_p, hd_m⟩ := hq_dets (i - 1) hm0 (by omega) hm_par
          rw [schurCohnDetPlus_C_mul] at hd_p
          rw [schurCohnDetMinus_C_mul] at hd_m
          have hpow : 0 < α⁻¹ ^ (i - 1) := pow_pos hα_inv _
          have hstep_p : 0 < schurCohnDetPlus (schurCohnStep n p) (n - 1) (i - 1) :=
            (mul_pos_iff_of_pos_left hpow).mp hd_p
          have hstep_m : 0 < schurCohnDetMinus (schurCohnStep n p) (n - 1) (i - 1) :=
            (mul_pos_iff_of_pos_left hpow).mp hd_m
          obtain ⟨hp_iff, hm_iff⟩ := hbd (i - 1) hm0 hm_lt hm_par
          have hi_eq : i - 1 + 1 = i := by omega
          rw [hi_eq] at hp_iff hm_iff
          exact ⟨hp_iff.mp hstep_p, hm_iff.mp hstep_m⟩
      · rintro ⟨hp1, hpm1, hdets⟩
        have ha0 : |p.coeff 0| < 1 := by
          by_cases hn_par : n % 2 = 0
          · have hpar1 : (1 : ℕ) % 2 ≠ n % 2 := by omega
            obtain ⟨hdp, hdm⟩ := hdets 1 zero_lt_one (by omega) hpar1
            rw [schurCohnDetPlus_one hp hdeg] at hdp
            rw [schurCohnDetMinus_one hp hdeg] at hdm
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          · have hn3 : 2 < n := by omega
            have hpar2 : (2 : ℕ) % 2 ≠ n % 2 := by omega
            obtain ⟨hdp, hdm⟩ := hdets 2 (by norm_num) hn3 hpar2
            rw [schurCohnDetPlus_two hp hdeg hn] at hdp
            rw [schurCohnDetMinus_two hp hdeg hn] at hdm
            have hsum : 0 < 2 * (1 - (p.coeff 0) ^ 2) := by linarith
            exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have ha0_sq : 1 - (p.coeff 0) ^ 2 > 0 := by nlinarith [abs_lt.mp ha0]
        set α : ℝ := 1 - (p.coeff 0) ^ 2
        set q : ℝ[X] := C α⁻¹ * schurCohnStep n p
        obtain ⟨hq_monic, hq_deg⟩ := monic_C_inv_mul_schurCohnStep hp hdeg hn ha0_sq.ne'
        have hq_deg' : q.natDegree = k + 1 := hq_deg
        obtain ⟨hb1, hbm1, hbd⟩ := hstep_bridge ha0
        have hα_inv : 0 < α⁻¹ := inv_pos.mpr ha0_sq
        have hq1 : 0 < q.eval 1 := by
          rw [eval_mul, eval_C]
          exact mul_pos hα_inv (hb1.mpr hp1)
        have hqm1 : 0 < (-1 : ℝ) ^ (k + 1) * q.eval (-1) := by
          rw [eval_mul, eval_C]
          have hn1 : k + 1 = n - 1 := by omega
          have hpow : (-1 : ℝ) ^ (k + 1) * (α⁻¹ * (schurCohnStep n p).eval (-1)) =
              α⁻¹ * ((-1 : ℝ) ^ (n - 1) * (schurCohnStep n p).eval (-1)) := by
            rw [hn1]; ring
          rw [hpow]
          exact mul_pos hα_inv (hbm1.mpr hpm1)
        have hq_dets : ∀ m : ℕ, 0 < m → m < k + 1 → m % 2 ≠ (k + 1) % 2 →
            0 < schurCohnDetPlus q (k + 1) m ∧ 0 < schurCohnDetMinus q (k + 1) m := by
          intro m hm0 hm_lt hm_par
          have hpar : (m + 1) % 2 ≠ n % 2 := by omega
          obtain ⟨hdp, hdm⟩ := hdets (m + 1) (Nat.succ_pos m) (by omega) hpar
          obtain ⟨hp_iff, hm_iff⟩ := hbd m hm0 (by omega) (by omega)
          have hnk : k + 1 = n - 1 := by omega
          rw [hnk, schurCohnDetPlus_C_mul, schurCohnDetMinus_C_mul]
          exact ⟨mul_pos (pow_pos hα_inv m) (hp_iff.mpr hdp),
            mul_pos (pow_pos hα_inv m) (hm_iff.mpr hdm)⟩
        have hq_schur' : q.IsSchur := (ih hq_monic hq_deg').mpr ⟨hq1, hqm1, hq_dets⟩
        have hq_schur : (schurCohnStep n p).IsSchur :=
          (isSchur_C_mul (inv_ne_zero ha0_sq.ne')).mp hq_schur'
        exact (isSchur_iff_schurCohnStep hp hdeg hn).mpr ⟨ha0, hq_schur⟩

/-- **Schur--Cohn Criterion (Even Degree)**: a monic polynomial $p \in \mathbb{R}[X]$ of even
degree $n$ is Schur stable if and only if $p(1) > 0$, $p(-1) > 0$, and $\Delta_i^\pm(p, n) > 0$
for all odd $i < n$. -/
theorem schurCohn_even_iff {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hn : Even n) :
    p.IsSchur ↔
      0 < p.eval 1 ∧ 0 < p.eval (-1) ∧
        ∀ i : ℕ, i < n → Odd i →
          0 < schurCohnDetPlus p n i ∧ 0 < schurCohnDetMinus p n i := by
  rw [schurCohn_criterion hp hdeg, hn.neg_one_pow, one_mul]
  have hne : n % 2 = 0 := Nat.even_iff.mp hn
  refine ⟨fun ⟨h1, hm1, hd⟩ ↦ ⟨h1, hm1, fun i hi hodd ↦ ?_⟩,
    fun ⟨h1, hm1, hd⟩ ↦ ⟨h1, hm1, fun i _ hi hpar ↦ ?_⟩⟩
  · have hi_mod : i % 2 = 1 := Nat.odd_iff.mp hodd
    exact hd i hodd.pos hi (by omega)
  · exact hd i hi (Nat.odd_iff.mpr (by omega))

/-- **Schur--Cohn Criterion (Odd Degree)**: a monic polynomial $p \in \mathbb{R}[X]$ of odd
degree $n$ is Schur stable if and only if $p(1) > 0$, $-p(-1) > 0$, and $\Delta_i^\pm(p, n) > 0$
for all even $0 < i < n$. -/
theorem schurCohn_odd_iff {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hn : Odd n) :
    p.IsSchur ↔
      0 < p.eval 1 ∧ 0 < -p.eval (-1) ∧
        ∀ i : ℕ, 0 < i → i < n → Even i →
          0 < schurCohnDetPlus p n i ∧ 0 < schurCohnDetMinus p n i := by
  rw [schurCohn_criterion hp hdeg, hn.neg_one_pow, neg_one_mul]
  have hne : n % 2 = 1 := Nat.odd_iff.mp hn
  refine ⟨fun ⟨h1, hm1, hd⟩ ↦ ⟨h1, hm1, fun i hi0 hi hev ↦ ?_⟩,
    fun ⟨h1, hm1, hd⟩ ↦ ⟨h1, hm1, fun i hi0 hi hpar ↦ ?_⟩⟩
  · have hi_mod : i % 2 = 0 := Nat.even_iff.mp hev
    exact hd i hi0 hi (by omega)
  · exact hd i hi0 hi (Nat.even_iff.mpr (by omega))

/-! ### Explicit Low-Degree Determinant Identifications -/

private lemma monic_and_natDegree_X_pow_add {d : ℕ} {q : ℝ[X]} (hq : q.natDegree < d) :
    (X ^ d + q).Monic ∧ (X ^ d + q).natDegree = d := by
  have hdeg_lt : q.degree < ((X ^ d : ℝ[X])).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hq)
  refine ⟨monic_X_pow_add (by simpa [degree_X_pow] using hdeg_lt), ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow]

private lemma monic_deg2_props (a₁ a₀ : ℝ) :
    let p : ℝ[X] := X ^ 2 + C a₁ * X + C a₀
    p.Monic ∧ p.natDegree = 2 := by
  intro p
  have hp_tail : (C a₁ * X + C a₀).natDegree < 2 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, by simp⟩)
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hsplit : p = X ^ 2 + (C a₁ * X + C a₀) := by simp only [p]; ring
  exact hsplit ▸ monic_and_natDegree_X_pow_add hp_tail

private lemma monic_deg3_props (a₂ a₁ a₀ : ℝ) :
    let p : ℝ[X] := X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
    p.Monic ∧ p.natDegree = 3 := by
  intro p
  have hp_tail : (C a₂ * X ^ 2 + C a₁ * X + C a₀).natDegree < 3 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, by simp⟩)
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hsplit : p = X ^ 3 + (C a₂ * X ^ 2 + C a₁ * X + C a₀) := by simp only [p]; ring
  exact hsplit ▸ monic_and_natDegree_X_pow_add hp_tail

private lemma monic_deg4_props (a₃ a₂ a₁ a₀ : ℝ) :
    let p : ℝ[X] := X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
    p.Monic ∧ p.natDegree = 4 := by
  intro p
  have hp_tail : (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).natDegree < 4 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, by simp⟩)
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
    · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hsplit : p = X ^ 4 + (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) := by
    simp only [p]; ring
  exact hsplit ▸ monic_and_natDegree_X_pow_add hp_tail

/-- Explicit evaluation of $\Delta_2^+(p, 3)$ for $p = X^3 + a_2 X^2 + a_1 X + a_0$. -/
theorem schurCohnDetPlus_deg3 (a₂ a₁ a₀ : ℝ) :
    schurCohnDetPlus (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) 3 2 =
      -a₀ ^ 2 - a₀ * a₂ + a₁ + 1 := by
  obtain ⟨hmonic, hdeg⟩ := monic_deg3_props a₂ a₁ a₀
  rw [schurCohnDetPlus_two hmonic hdeg (by norm_num)]
  simp

/-- Explicit evaluation of $\Delta_2^-(p, 3)$ for $p = X^3 + a_2 X^2 + a_1 X + a_0$. -/
theorem schurCohnDetMinus_deg3 (a₂ a₁ a₀ : ℝ) :
    schurCohnDetMinus (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) 3 2 =
      -a₀ ^ 2 + a₀ * a₂ - a₁ + 1 := by
  obtain ⟨hmonic, hdeg⟩ := monic_deg3_props a₂ a₁ a₀
  rw [schurCohnDetMinus_two hmonic hdeg (by norm_num)]
  simp

/-- Explicit evaluation of $\Delta_3^+(p, 4)$ for $p = X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$. -/
theorem schurCohnDetPlus_deg4 (a₃ a₂ a₁ a₀ : ℝ) :
    schurCohnDetPlus (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) 4 3 =
      -a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ + a₀ * a₃ ^ 2 -
        a₀ ^ 2 - a₁ ^ 2 - a₁ * a₃ + a₀ + a₂ + 1 := by
  obtain ⟨hmonic, hdeg⟩ := monic_deg4_props a₃ a₂ a₁ a₀
  rw [schurCohnDetPlus_three hmonic hdeg (by norm_num)]
  simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

/-- Explicit evaluation of $\Delta_3^-(p, 4)$ for $p = X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$. -/
theorem schurCohnDetMinus_deg4 (a₃ a₂ a₁ a₀ : ℝ) :
    schurCohnDetMinus (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) 4 3 =
      a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ - a₀ * a₃ ^ 2 -
        a₀ ^ 2 + 2 * a₀ * a₂ - a₁ ^ 2 + a₁ * a₃ - a₀ - a₂ + 1 := by
  obtain ⟨hmonic, hdeg⟩ := monic_deg4_props a₃ a₂ a₁ a₀
  rw [schurCohnDetMinus_three hmonic hdeg (by norm_num)]
  simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  ring

/-- Bridge between `schurCohn_deg1_iff` and Schur--Cohn determinants $\Delta_1^\pm(p, 1)$ for
$p = X + a_0$. -/
theorem schurCohn_deg1_iff_det (a₀ : ℝ) :
    let p : ℝ[X] := X + C a₀
    p.IsSchur ↔ 0 < schurCohnDetPlus p 1 1 ∧ 0 < schurCohnDetMinus p 1 1 := by
  intro p
  have hmonic : p.Monic := monic_X_add_C a₀
  have hdeg : p.natDegree = 1 := natDegree_X_add_C a₀
  rw [schurCohnDetPlus_one hmonic hdeg, schurCohnDetMinus_one hmonic hdeg, schurCohn_deg1_iff]
  simp [p]

/-- Bridge between `schurCohn_deg2_iff` and Schur--Cohn determinants $\Delta_1^\pm(p, 2)$ for
$p = X^2 + a_1 X + a_0$. -/
theorem schurCohn_deg2_iff_det (a₁ a₀ : ℝ) :
    let p : ℝ[X] := X ^ 2 + C a₁ * X + C a₀
    p.IsSchur ↔
      0 < p.eval 1 ∧ 0 < p.eval (-1) ∧
        0 < schurCohnDetPlus p 2 1 ∧ 0 < schurCohnDetMinus p 2 1 := by
  intro p
  obtain ⟨hmonic, hdeg⟩ := monic_deg2_props a₁ a₀
  rw [schurCohnDetPlus_one hmonic hdeg, schurCohnDetMinus_one hmonic hdeg, schurCohn_deg2_iff]
  have hev1 : p.eval 1 = 1 + a₁ + a₀ := by simp [p]
  have hevm1 : p.eval (-1) = 1 - a₁ + a₀ := by simp [p]; ring
  simp [p, hev1, hevm1]

/-- Bridge between `schurCohn_deg3_iff` and Schur--Cohn determinants $\Delta_2^\pm(p, 3)$ for
$p = X^3 + a_2 X^2 + a_1 X + a_0$. -/
theorem schurCohn_deg3_iff_det (a₂ a₁ a₀ : ℝ) :
    let p : ℝ[X] := X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
    p.IsSchur ↔
      0 < p.eval 1 ∧ 0 < -p.eval (-1) ∧
        0 < schurCohnDetPlus p 3 2 ∧ 0 < schurCohnDetMinus p 3 2 := by
  intro p
  rw [schurCohnDetPlus_deg3, schurCohnDetMinus_deg3, schurCohn_deg3_iff]
  have hev1 : p.eval 1 = 1 + a₂ + a₁ + a₀ := by simp [p]
  have hevm1 : -p.eval (-1) = 1 - a₂ + a₁ - a₀ := by simp [p]; ring
  rw [hev1, hevm1]

/-- Bridge between `schurCohn_deg4_iff` and Schur--Cohn determinants $\Delta_3^\pm(p, 4)$ and
$\Delta_1^\pm(p, 4)$ for $p = X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$. -/
theorem schurCohn_deg4_iff_det (a₃ a₂ a₁ a₀ : ℝ) :
    let p : ℝ[X] := X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
    p.IsSchur ↔
      0 < p.eval 1 ∧ 0 < p.eval (-1) ∧
        0 < schurCohnDetPlus p 4 3 ∧ 0 < schurCohnDetMinus p 4 3 ∧
        0 < schurCohnDetPlus p 4 1 ∧ 0 < schurCohnDetMinus p 4 1 := by
  intro p
  obtain ⟨hmonic, hdeg⟩ := monic_deg4_props a₃ a₂ a₁ a₀
  rw [schurCohnDetPlus_deg4, schurCohnDetMinus_deg4,
    schurCohnDetPlus_one hmonic hdeg, schurCohnDetMinus_one hmonic hdeg, schurCohn_deg4_iff]
  have hev1 : p.eval 1 = 1 + a₃ + a₂ + a₁ + a₀ := by simp [p]
  have hevm1 : p.eval (-1) = 1 - a₃ + a₂ - a₁ + a₀ := by simp [p]; ring
  simp [p, hev1, hevm1]

end Polynomial

namespace Matrix

/-- **General Schur--Cohn stability criterion for real square matrices**: an `n × n` matrix `M`
is Schur stable if and only if its characteristic polynomial `M.charpoly` satisfies the
degree-$n$ Schur--Cohn determinant criterion. -/
theorem isSchurStable_iff_schurCohn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsSchurStable ↔
      0 < M.charpoly.eval 1 ∧ 0 < (-1 : ℝ) ^ n * M.charpoly.eval (-1) ∧
        ∀ i : ℕ, 0 < i → i < n → i % 2 ≠ n % 2 →
          0 < Polynomial.schurCohnDetPlus M.charpoly n i ∧
          0 < Polynomial.schurCohnDetMinus M.charpoly n i := by
  have hdeg : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  rw [isSchurStable_iff_isSchur_charpoly]
  exact Polynomial.schurCohn_criterion M.charpoly_monic hdeg

end Matrix
