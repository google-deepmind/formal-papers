module

public import PaperLib.Analysis.Interlacing.Wagner
public import PaperLib.Combinatorics.MatroidHodge.LogConcave

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Strict Newton Ultra-Log-Concavity for Simple Negative-Rooted Polynomials

Pure-proofs under standard Lean axioms of strict Newton ultra-log-concavity for real polynomials
with simple strictly
negative real roots (`Polynomial.HasSimpleNegRoots.hasStrictUltraLogConcaveCoeffsAt`), together
with Newton ultra-log-concavity and unimodality for general nonpositive real-rooted polynomials
(`Polynomial.IsNonposRealRooted.hasUltraLogConcaveCoeffsAt`,
`Polynomial.IsNonposRealRooted.isUnimodalFin`).

## Main declarations

- `IsStrictUltraLogConcaveFin`, `IsStrictUltraLogConcaveFin.isUltraLogConcaveFin`,
  `IsStrictUltraLogConcaveFin.div_mul_div_lt_sq_div`
- `Polynomial.HasSimpleNegRoots`, `Polynomial.HasSimpleNegRoots.coeff_pos`,
  `Polynomial.HasSimpleNegRoots.derivative`, `Polynomial.HasSimpleNegRoots.iterate_derivative`,
  `Polynomial.HasSimpleNegRoots.reverse`
- `Polynomial.HasStrictUltraLogConcaveCoeffsAt`,
  `Polynomial.HasStrictUltraLogConcaveCoeffsAt.hasUltraLogConcaveCoeffsAt`,
  `Polynomial.HasStrictUltraLogConcaveCoeffsAt.isUnimodalFin`,
  `Polynomial.HasStrictUltraLogConcaveCoeffsAt.div_mul_div_lt_sq_div`
- `Polynomial.HasSimpleNegRoots.hasStrictUltraLogConcaveCoeffsAt`,
  `Polynomial.IsNonposRealRooted.hasUltraLogConcaveCoeffsAt`,
  `Polynomial.IsNonposRealRooted.isUnimodalFin`

## References

* Olga Katkova, Boris Shapiro, Anna Vishnyakova, *In search of Newton-type inequalities*,
  arXiv:2403.12200 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Strict ultra-log-concave finite sequences -/

section StrictULCFin

/-- A sequence $a : \mathrm{Fin}\,(d + 1) \to R$ is strictly ultra-log-concave of order $d$ if
$\binom{d}{k + 1}^2 a_k a_{k + 2} < \binom{d}{k}\binom{d}{k + 2} a_{k + 1}^2$ for all
$k + 2 \le d$. -/
def IsStrictUltraLogConcaveFin {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    (a : Fin (d + 1) → R) : Prop :=
  ∀ (k : ℕ) (hk : k + 2 ≤ d),
    ((d.choose (k + 1) : R) ^ 2) * (a ⟨k, by omega⟩ * a ⟨k + 2, by omega⟩) <
      ((d.choose k : R) * (d.choose (k + 2) : R)) * (a ⟨k + 1, by omega⟩ ^ 2)

lemma isStrictUltraLogConcaveFin_def {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    (a : Fin (d + 1) → R) : IsStrictUltraLogConcaveFin a =
      (∀ (k : ℕ) (hk : k + 2 ≤ d),
        ((d.choose (k + 1) : R) ^ 2) * (a ⟨k, by omega⟩ * a ⟨k + 2, by omega⟩) <
          ((d.choose k : R) * (d.choose (k + 2) : R)) * (a ⟨k + 1, by omega⟩ ^ 2)) := rfl

@[simp, grind =]
lemma isStrictUltraLogConcaveFin_iff {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    {a : Fin (d + 1) → R} : IsStrictUltraLogConcaveFin a ↔
      ∀ (k : ℕ) (hk : k + 2 ≤ d),
        ((d.choose (k + 1) : R) ^ 2) * (a ⟨k, by omega⟩ * a ⟨k + 2, by omega⟩) <
          ((d.choose k : R) * (d.choose (k + 2) : R)) * (a ⟨k + 1, by omega⟩ ^ 2) := Iff.rfl

/-- Every strictly ultra-log-concave sequence is ultra-log-concave. -/
theorem IsStrictUltraLogConcaveFin.isUltraLogConcaveFin {R : Type*} [CommSemiring R] [Preorder R]
    {d : ℕ} {a : Fin (d + 1) → R} (ha : IsStrictUltraLogConcaveFin a) :
    IsUltraLogConcaveFin a := fun k hk ↦ le_of_lt (ha k hk)

/-- Division form of strict ultra-log-concavity over `ℝ`: for every `1 ≤ i` with `i + 1 ≤ d`,
`(a (i - 1) / C(d, i - 1)) * (a (i + 1) / C(d, i + 1)) < (a i / C(d, i)) ^ 2`. -/
theorem IsStrictUltraLogConcaveFin.div_mul_div_lt_sq_div {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha : IsStrictUltraLogConcaveFin a) {i : ℕ} (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) :
    (a ⟨i - 1, by omega⟩ / (d.choose (i - 1) : ℝ)) *
        (a ⟨i + 1, by omega⟩ / (d.choose (i + 1) : ℝ)) <
      (a ⟨i, by omega⟩ / (d.choose i : ℝ)) ^ 2 := by
  have hk := ha (i - 1) (by omega)
  have h1 : i - 1 + 1 = i := by omega
  have h2 : i - 1 + 2 = i + 1 := by omega
  have hc0 : (0 : ℝ) < (d.choose (i - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc1 : (0 : ℝ) < (d.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < (d.choose (i + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  simp only [h1, h2] at hk
  rw [div_mul_div_comm, div_pow, div_lt_div_iff₀ (mul_pos hc0 hc2) (pow_pos hc1 2)]
  linarith

/-- Non-vacuity witness for `IsStrictUltraLogConcaveFin` on a nontrivial carrier. -/
theorem exists_nontrivial_isStrictUltraLogConcaveFin :
    ∃ (d : ℕ) (a : Fin (d + 1) → ℤ), Nontrivial (Fin (d + 1)) ∧ IsStrictUltraLogConcaveFin a := by
  refine ⟨2, ![2, 3, 1], inferInstance, fun k hk ↦ ?_⟩
  obtain rfl : k = 0 := by omega
  norm_num [Nat.choose]

/-- Non-tautology witness for `IsStrictUltraLogConcaveFin` on a nontrivial carrier: the binomial
sequence `(1, 2, 1)` is ultra-log-concave but not strictly ultra-log-concave. -/
theorem exists_nontrivial_not_isStrictUltraLogConcaveFin :
    ∃ (d : ℕ) (a : Fin (d + 1) → ℤ), Nontrivial (Fin (d + 1)) ∧ ¬ IsStrictUltraLogConcaveFin a := by
  refine ⟨2, ![1, 2, 1], inferInstance, fun h ↦ ?_⟩
  have h0 := h 0 le_rfl
  norm_num [Nat.choose] at h0

end StrictULCFin

/-! ### Simple negative-rooted polynomials and strict Newton ultra-log-concavity -/

namespace Polynomial

section SimpleNegRoots

/-- A real polynomial `p` has simple negative real roots if it splits over `ℝ` with strictly
positive leading coefficient, has no repeated roots, and every root is strictly negative. -/
def HasSimpleNegRoots (p : ℝ[X]) : Prop :=
  p.IsPosLeadRealRooted ∧ p.roots.Nodup ∧ ∀ r ∈ p.roots, r < 0

lemma hasSimpleNegRoots_def (p : ℝ[X]) :
    p.HasSimpleNegRoots = (p.IsPosLeadRealRooted ∧ p.roots.Nodup ∧ ∀ r ∈ p.roots, r < 0) := rfl

@[simp, grind =]
lemma hasSimpleNegRoots_iff (p : ℝ[X]) :
    p.HasSimpleNegRoots ↔ p.IsPosLeadRealRooted ∧ p.roots.Nodup ∧ ∀ r ∈ p.roots, r < 0 := Iff.rfl

/-- Every polynomial with simple negative roots is positive-leading real-rooted. -/
lemma HasSimpleNegRoots.isPosLeadRealRooted {p : ℝ[X]} (hp : p.HasSimpleNegRoots) :
    p.IsPosLeadRealRooted := hp.1

/-- Every polynomial with simple negative roots has simple roots (`Nodup`). -/
lemma HasSimpleNegRoots.nodup_roots {p : ℝ[X]} (hp : p.HasSimpleNegRoots) : p.roots.Nodup := hp.2.1

/-- Every root of a polynomial with simple negative roots is strictly negative. -/
lemma HasSimpleNegRoots.root_lt_zero {p : ℝ[X]} (hp : p.HasSimpleNegRoots) {r : ℝ}
    (hr : r ∈ p.roots) : r < 0 := hp.2.2 r hr

/-- Every polynomial with simple negative roots is nonpositive real-rooted. -/
lemma HasSimpleNegRoots.isNonposRealRooted {p : ℝ[X]} (hp : p.HasSimpleNegRoots) :
    p.IsNonposRealRooted := ⟨hp.1, fun _ hr ↦ (hp.root_lt_zero hr).le⟩

/-- Every polynomial with simple negative roots splits over `ℝ`. -/
lemma HasSimpleNegRoots.splits {p : ℝ[X]} (hp : p.HasSimpleNegRoots) : p.Splits := hp.1.splits

/-- Every polynomial with simple negative roots has strictly positive leading coefficient. -/
lemma HasSimpleNegRoots.leadingCoeff_pos {p : ℝ[X]} (hp : p.HasSimpleNegRoots) :
    0 < p.leadingCoeff := hp.1.leadingCoeff_pos

/-- Every polynomial with simple negative roots is nonzero. -/
lemma HasSimpleNegRoots.ne_zero {p : ℝ[X]} (hp : p.HasSimpleNegRoots) : p ≠ 0 := hp.1.ne_zero

private lemma coeff_pos_prod_neg_roots (s : Multiset ℝ) (hs : ∀ r ∈ s, r < 0) :
    (s.map fun r ↦ X - C r).prod.natDegree = s.card ∧
      ∀ i ≤ s.card, 0 < (s.map fun r ↦ X - C r).prod.coeff i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : a < 0 := hs a (Multiset.mem_cons_self a t)
    obtain ⟨hdeg, hpos⟩ := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    set q : ℝ[X] := (t.map fun r ↦ X - C r).prod
    have hq_monic : q.Monic :=
      monic_multiset_prod_of_monic t (fun r ↦ X - C r) fun r _ ↦ monic_X_sub_C r
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [natDegree_mul (monic_X_sub_C a).ne_zero hq_monic.ne_zero, natDegree_X_sub_C, hdeg]; omega
    · rw [sub_mul, coeff_sub, coeff_C_mul]
      cases i with
      | zero =>
        rw [coeff_X_mul_zero, zero_sub, ← neg_mul]
        exact mul_pos (neg_pos.mpr ha) (hpos 0 (Nat.zero_le _))
      | succ m =>
        rw [coeff_X_mul, sub_eq_add_neg, ← neg_mul]
        by_cases hm : m + 1 ≤ t.card
        · exact add_pos (hpos m (by omega)) (mul_pos (neg_pos.mpr ha) (hpos (m + 1) hm))
        · have hzero : q.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero, mul_zero, add_zero]
          exact hpos m (by omega)

/-- Every coefficient `p.coeff i` (`i ≤ p.natDegree`) of a polynomial with simple negative roots
is strictly positive. -/
theorem HasSimpleNegRoots.coeff_pos {p : ℝ[X]} (hp : p.HasSimpleNegRoots) {i : ℕ}
    (hi : i ≤ p.natDegree) : 0 < p.coeff i := by
  rw [hp.splits.eq_prod_roots, coeff_C_mul]
  exact mul_pos hp.leadingCoeff_pos
    ((coeff_pos_prod_neg_roots p.roots fun r hr ↦ hp.root_lt_zero hr).2 i
      (hp.1.card_roots_eq_natDegree.symm ▸ hi))

/-- Positive witness: `(X + 1) * (X + 2)` has simple negative real roots. -/
theorem hasSimpleNegRoots_X_add_one_mul_X_add_two :
    ((X + C 1) * (X + C 2) : ℝ[X]).HasSimpleNegRoots := by
  have h1 := isPosLeadRealRooted_X_add_C (1 : ℝ)
  have h2 := isPosLeadRealRooted_X_add_C (2 : ℝ)
  have hroots : ((X + C 1) * (X + C 2) : ℝ[X]).roots = (-1 : ℝ) ::ₘ {(-2 : ℝ)} := by
    rw [roots_mul (mul_ne_zero h1.ne_zero h2.ne_zero),
      show (X + C 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg],
      show (X + C 2 : ℝ[X]) = X - C (-2) by simp [sub_eq_add_neg],
      roots_X_sub_C, roots_X_sub_C]; rfl
  refine ⟨isPosLeadRealRooted_mul h1 h2, ?_, ?_⟩
  · rw [hroots, Multiset.nodup_cons]; simp
  · intro r hr
    rw [hroots, Multiset.mem_cons, Multiset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> norm_num

/-- Negative witness: `(X + 1)^2` fails `HasSimpleNegRoots` because `-1` is a repeated root. -/
theorem not_hasSimpleNegRoots_X_add_one_sq :
    ¬ ((X + C 1) ^ 2 : ℝ[X]).HasSimpleNegRoots := fun h ↦ by
  have hroots : ((X + C 1) ^ 2 : ℝ[X]).roots = (-1 : ℝ) ::ₘ {(-1 : ℝ)} := by
    rw [sq, roots_mul (mul_ne_zero (isPosLeadRealRooted_X_add_C 1).ne_zero
      (isPosLeadRealRooted_X_add_C 1).ne_zero),
      show (X + C 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg], roots_X_sub_C]; rfl
  have hnd := h.nodup_roots
  rw [hroots, Multiset.nodup_cons] at hnd
  exact hnd.1 (Multiset.mem_singleton_self _)

/-- Negative witness: `X * (X + 1)` fails `HasSimpleNegRoots` because `0` is a root. -/
theorem not_hasSimpleNegRoots_X_mul_X_add_one :
    ¬ (X * (X + C 1) : ℝ[X]).HasSimpleNegRoots := fun h ↦ by
  have h0 : (0 : ℝ) ∈ (X * (X + C 1) : ℝ[X]).roots := by
    rw [roots_mul (mul_ne_zero X_ne_zero (isPosLeadRealRooted_X_add_C 1).ne_zero), roots_X]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self 0))
  exact lt_irrefl 0 (h.root_lt_zero h0)

/-- Rolle's theorem for `HasSimpleNegRoots`: if `p` has simple negative real roots and degree at
least `1`, then `p.derivative` has simple negative real roots and `natDegree = p.natDegree - 1`. -/
theorem HasSimpleNegRoots.derivative {p : ℝ[X]} (hp : p.HasSimpleNegRoots)
    (hdeg : 1 ≤ p.natDegree) :
    p.derivative.HasSimpleNegRoots ∧ p.derivative.natDegree = p.natDegree - 1 := by
  have hcast : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by
    exact_mod_cast (by omega : p.natDegree - 1 + 1 = p.natDegree)
  have hcoeff_top : p.derivative.coeff (p.natDegree - 1) = (p.natDegree : ℝ) * p.leadingCoeff := by
    rw [coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega, leadingCoeff, mul_comm,
      hcast]
  have htop_pos : 0 < p.derivative.coeff (p.natDegree - 1) := by
    rw [hcoeff_top]
    exact mul_pos (by exact_mod_cast (by omega : 0 < p.natDegree)) hp.leadingCoeff_pos
  have hd_deg : p.derivative.natDegree = p.natDegree - 1 :=
    le_antisymm (natDegree_derivative_le p) (le_natDegree_of_ne_zero htop_pos.ne')
  have hd_lead : 0 < p.derivative.leadingCoeff := by rwa [leadingCoeff, hd_deg]
  obtain ⟨hd_pos, hint⟩ := brandenInterlaces_of_eval_sortedRootsDesc_sign hp.isPosLeadRealRooted
    hp.nodup_roots hd_lead (Or.inr (by omega))
    fun k hk ↦ eval_derivative_sortedRootsDesc_sign_pos hp.isPosLeadRealRooted hp.nodup_roots hk
  have hcop : IsCoprime p.derivative p := by
    set g := EuclideanDomain.gcd p.derivative p
    have hgdvd_p : g ∣ p := EuclideanDomain.gcd_dvd_right _ _
    have hgdvd_d : g ∣ p.derivative := EuclideanDomain.gcd_dvd_left _ _
    have hg0 : g ≠ 0 := fun h0 ↦ hp.ne_zero (by rcases hgdvd_p with ⟨q, hq⟩; rw [hq, h0, zero_mul])
    have hg_deg : g.natDegree = 0 := by
      by_contra hne
      have hg_sp : g.Splits := hp.splits.of_dvd hp.ne_zero hgdvd_p
      have hcard : 0 < g.roots.card := by rw [← hg_sp.natDegree_eq_card_roots]; omega
      rcases Multiset.card_pos_iff_exists_mem.mp hcard with ⟨r, hr⟩
      have hgr : g.eval r = 0 := (mem_roots hg0).mp hr
      have hpr : p.eval r = 0 := by rcases hgdvd_p with ⟨q, hq⟩; rw [hq, eval_mul, hgr, zero_mul]
      have hdr : p.derivative.eval r = 0 := by
        rcases hgdvd_d with ⟨q, hq⟩; rw [hq, eval_mul, hgr, zero_mul]
      rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr ((mem_roots hp.ne_zero).mpr hpr)) with
        ⟨k, hk, hkr⟩
      have hsign :=
        eval_derivative_sortedRootsDesc_sign_pos hp.isPosLeadRealRooted hp.nodup_roots hk
      rw [hkr, hdr, mul_zero] at hsign; exact lt_irrefl 0 hsign
    have hgu : IsUnit g := by
      rw [eq_C_of_natDegree_eq_zero hg_deg]
      exact isUnit_C.mpr (Ne.isUnit fun hc ↦
        hg0 (by rw [eq_C_of_natDegree_eq_zero hg_deg, hc, C_0]))
    rcases hgu.exists_right_inv with ⟨u, hu⟩
    refine ⟨u * EuclideanDomain.gcdA p.derivative p, u * EuclideanDomain.gcdB p.derivative p, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p.derivative p
    calc (u * EuclideanDomain.gcdA p.derivative p) * p.derivative +
          (u * EuclideanDomain.gcdB p.derivative p) * p
        = (p.derivative * EuclideanDomain.gcdA p.derivative p +
            p * EuclideanDomain.gcdB p.derivative p) * u := by ring
      _ = g * u := by rw [← hbez]
      _ = 1 := hu
  have hint_roots := hint.hasInterlacingRoots hd_pos.ne_zero hp.ne_zero
  refine ⟨⟨hd_pos, hint_roots.nodup_left_of_isCoprime hd_pos.ne_zero hp.ne_zero hcop,
    fun r hr ↦ ?_⟩, hd_deg⟩
  rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr hr) with ⟨i, hi, rfl⟩
  have hi' : i < p.sortedRootsDesc.length := by have := hint_roots.1; omega
  exact ((hint_roots.strict_lt_of_isCoprime hd_pos.ne_zero hp.ne_zero hcop).1 i hi hi').trans
    (hp.root_lt_zero (mem_sortedRootsDesc.mp (List.getElem_mem hi')))

/-- Iterated differentiation preserves `HasSimpleNegRoots` and lowers `natDegree` by `k`. -/
theorem HasSimpleNegRoots.iterate_derivative {p : ℝ[X]} (hp : p.HasSimpleNegRoots) {k : ℕ}
    (hk : k ≤ p.natDegree) :
    (Polynomial.derivative^[k] p).HasSimpleNegRoots ∧
      (Polynomial.derivative^[k] p).natDegree = p.natDegree - k := by
  induction k with
  | zero => exact ⟨hp, rfl⟩
  | succ m ih =>
    obtain ⟨hm, hm_deg⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨hs, hs_deg⟩ := hm.derivative (by omega)
    exact ⟨hs, by omega⟩

private lemma reverse_X_sub_C {r : ℝ} (hr : r ≠ 0) :
    (X - C r : ℝ[X]).reverse = C (-r) * (X - C r⁻¹) := by
  have hdeg : (X - C r : ℝ[X]).natDegree = 1 := natDegree_X_sub_C r
  ext n; rw [coeff_reverse, hdeg, coeff_C_mul]
  rcases n with _ | _ | m
  · simp [revAt_le, hr]
  · simp [revAt_le]
  · have hrev : revAt 1 (m + 2) = m + 2 := by
      change (if m + 2 ≤ 1 then 1 - (m + 2) else m + 2) = m + 2; simp
    rw [hrev]; simp [coeff_X]

private lemma reverse_prod_neg_roots (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≠ 0) :
    (s.map fun r ↦ X - C r).prod.reverse =
      C ((s.map fun r ↦ -r).prod) * (s.map fun r ↦ X - C r⁻¹).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [show (1 : ℝ[X]).reverse = 1 by rw [← C_1, reverse_C]]
  | cons a t ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_X_sub_C ha,
      ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr), Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, map_mul]
    ring

private lemma splits_multiset_prod_X_sub_C (s : Multiset ℝ) :
    (s.map fun r ↦ X - C r).prod.Splits := by
  induction s using Multiset.induction_on with
  | empty => simp [Splits.one]
  | cons a t ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact (Splits.X_sub_C a).mul ih

/-- Polynomial reversal preserves `HasSimpleNegRoots` and preserves `natDegree`. -/
theorem HasSimpleNegRoots.reverse {p : ℝ[X]} (hp : p.HasSimpleNegRoots) :
    p.reverse.HasSimpleNegRoots ∧ p.reverse.natDegree = p.natDegree := by
  have hc0 : 0 < p.coeff 0 := hp.coeff_pos (Nat.zero_le _)
  have htr : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hc0.ne')
  have hrev_deg : p.reverse.natDegree = p.natDegree := by rw [reverse_natDegree, htr, Nat.sub_zero]
  have hrev_lead : 0 < p.reverse.leadingCoeff := by
    rwa [reverse_leadingCoeff, trailingCoeff, htr]
  have hrev_eq : p.reverse =
      C (p.leadingCoeff * (p.roots.map fun r ↦ -r).prod) *
        (p.roots.map fun r ↦ X - C r⁻¹).prod := by
    conv_lhs => rw [hp.splits.eq_prod_roots]
    rw [reverse_mul_of_domain, reverse_C,
      reverse_prod_neg_roots p.roots fun r hr ↦ (hp.root_lt_zero hr).ne, map_mul, mul_assoc]
  have hconst_ne : p.leadingCoeff * (p.roots.map fun r ↦ -r).prod ≠ 0 :=
    mul_ne_zero hp.leadingCoeff_pos.ne' (Multiset.prod_ne_zero fun h0 ↦ by
      rcases Multiset.mem_map.mp h0 with ⟨r, hr, hr0⟩
      linarith [hp.root_lt_zero hr])
  have hrev_roots : p.reverse.roots = p.roots.map Inv.inv := by
    rw [hrev_eq, roots_C_mul _ hconst_ne]
    have hzero_notMem : (0 : ℝ[X]) ∉ p.roots.map fun r ↦ X - C r⁻¹ := fun h0 ↦ by
      rcases Multiset.mem_map.mp h0 with ⟨r, _, hr0⟩
      exact X_sub_C_ne_zero r⁻¹ hr0
    rw [roots_multiset_prod _ hzero_notMem, Multiset.bind_map]
    simp [roots_X_sub_C]
  have hrev_splits : p.reverse.Splits := by
    rw [hrev_eq]
    have hmap : (p.roots.map fun r ↦ X - C r⁻¹) = (p.roots.map Inv.inv).map fun r ↦ X - C r := by
      rw [Multiset.map_map]; rfl
    rw [hmap]
    exact (Splits.C _).mul (splits_multiset_prod_X_sub_C _)
  refine ⟨⟨⟨hrev_splits, hrev_lead⟩, ?_, fun r hr ↦ ?_⟩, hrev_deg⟩
  · rw [hrev_roots]
    exact hp.nodup_roots.map_on fun x _ y _ hxy ↦ inv_injective hxy
  · rw [hrev_roots] at hr
    rcases Multiset.mem_map.mp hr with ⟨s, hs, rfl⟩
    exact inv_lt_zero.mpr (hp.root_lt_zero hs)

/-- A univariate polynomial $p \in R[X]$ has strictly ultra-log-concave coefficients of order $d$
if $\deg(p) \le d$, $0 < p_i$ for all $i \le d$, and $(p_0, \dots, p_d)$ is strictly
ultra-log-concave of order $d$. -/
def HasStrictUltraLogConcaveCoeffsAt {R : Type*} [CommSemiring R] [Preorder R] (d : ℕ)
    (p : R[X]) : Prop :=
  p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 < p.coeff i) ∧
    IsStrictUltraLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i)

lemma hasStrictUltraLogConcaveCoeffsAt_def {R : Type*} [CommSemiring R] [Preorder R] (d : ℕ)
    (p : R[X]) : p.HasStrictUltraLogConcaveCoeffsAt d =
      (p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 < p.coeff i) ∧
        IsStrictUltraLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i)) := rfl

@[simp, grind =]
lemma hasStrictUltraLogConcaveCoeffsAt_iff {R : Type*} [CommSemiring R] [Preorder R] {d : ℕ}
    {p : R[X]} : p.HasStrictUltraLogConcaveCoeffsAt d ↔
      p.degree ≤ d ∧ (∀ i : Fin (d + 1), 0 < p.coeff i) ∧
        IsStrictUltraLogConcaveFin (fun i : Fin (d + 1) ↦ p.coeff i) := Iff.rfl

/-- Every polynomial with strictly ultra-log-concave coefficients of order `d` has
ultra-log-concave coefficients of order `d`. -/
theorem HasStrictUltraLogConcaveCoeffsAt.hasUltraLogConcaveCoeffsAt {R : Type*} [CommSemiring R]
    [Preorder R] {d : ℕ} {p : R[X]} (hp : p.HasStrictUltraLogConcaveCoeffsAt d) :
    p.HasUltraLogConcaveCoeffsAt d :=
  ⟨hp.1, fun i ↦ le_of_lt (hp.2.1 i), hasNoInternalZerosFin_of_pos hp.2.1,
    hp.2.2.isUltraLogConcaveFin⟩

/-- Every polynomial with strictly ultra-log-concave coefficients of order `d` over a linearly
ordered integral domain has unimodal coefficients `(p_0, …, p_d)`. -/
theorem HasStrictUltraLogConcaveCoeffsAt.isUnimodalFin {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {p : R[X]} (hp : p.HasStrictUltraLogConcaveCoeffsAt d) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i) := by
  obtain ⟨_, h0, hnoz, hlc⟩ := hp.hasUltraLogConcaveCoeffsAt.hasLogConcaveCoeffsAt
  exact hlc.isUnimodalFin (Nat.succ_pos d) h0 hnoz

/-- Division form of `HasStrictUltraLogConcaveCoeffsAt` over `ℝ`. -/
theorem HasStrictUltraLogConcaveCoeffsAt.div_mul_div_lt_sq_div {d : ℕ} {p : ℝ[X]}
    (hp : p.HasStrictUltraLogConcaveCoeffsAt d) {i : ℕ} (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) :
    (p.coeff (i - 1) / (d.choose (i - 1) : ℝ)) * (p.coeff (i + 1) / (d.choose (i + 1) : ℝ)) <
      (p.coeff i / (d.choose i : ℝ)) ^ 2 :=
  hp.2.2.div_mul_div_lt_sq_div hi1 hid

private lemma quad_discriminant_pos_of_hasSimpleNegRoots {q : ℝ[X]} (hq : q.HasSimpleNegRoots)
    (hdeg : q.natDegree = 2) : 4 * q.coeff 0 * q.coeff 2 < q.coeff 1 ^ 2 := by
  have hlen : q.sortedRootsDesc.length = 2 := by
    rw [length_sortedRootsDesc_of_splits hq.splits, hdeg]
  set r₀ : ℝ := q.sortedRootsDesc[0]'(by omega)
  set r₁ : ℝ := q.sortedRootsDesc[1]'(by omega)
  have hlt : r₁ < r₀ := sortedRootsDesc_strictAnti_of_nodup hq.nodup_roots (by omega) (by omega)
    Nat.zero_lt_one
  have hlist : q.sortedRootsDesc = [r₀, r₁] := List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
    rcases i with _ | _ | i <;> [rfl; rfl; omega]
  have hq_eq : q = C q.leadingCoeff * ((X - C r₀) * (X - C r₁)) := by
    rw [hq.splits.eq_prod_roots, ← coe_sortedRootsDesc q, hlist]
    simp [Multiset.map_coe, Multiset.prod_coe]
  have hc0 : q.coeff 0 = q.leadingCoeff * (r₀ * r₁) := by
    conv_lhs => rw [hq_eq]
    simp [mul_sub, sub_mul]
  have hc1 : q.coeff 1 = -q.leadingCoeff * (r₀ + r₁) := by
    conv_lhs => rw [hq_eq]
    simp [mul_sub, sub_mul]; ring
  have hc2 : q.coeff 2 = q.leadingCoeff := by rw [← hdeg]; rfl
  rw [hc0, hc1, hc2]
  have hdiff : 0 < (q.leadingCoeff * (r₀ - r₁)) ^ 2 :=
    sq_pos_of_pos (mul_pos hq.leadingCoeff_pos (sub_pos.mpr hlt))
  nlinarith

/-- **Strict Newton Ultra-Log-Concavity**: every real polynomial `p` with simple negative real
roots has strictly ultra-log-concave coefficients of order `p.natDegree`. -/
theorem HasSimpleNegRoots.hasStrictUltraLogConcaveCoeffsAt {p : ℝ[X]} (hp : p.HasSimpleNegRoots) :
    p.HasStrictUltraLogConcaveCoeffsAt p.natDegree := by
  set d := p.natDegree
  refine ⟨degree_le_natDegree, fun i ↦ hp.coeff_pos (Nat.lt_succ_iff.mp i.isLt), fun k hk ↦ ?_⟩
  obtain ⟨hp1, hp1_deg⟩ := HasSimpleNegRoots.iterate_derivative hp (k := k) (by omega)
  obtain ⟨hp2, hp2_deg⟩ := hp1.reverse
  obtain ⟨hq, hq_deg⟩ := HasSimpleNegRoots.iterate_derivative hp2 (k := d - k - 2) (by omega)
  set q := Polynomial.derivative^[d - k - 2] (Polynomial.derivative^[k] p).reverse
  have hq2 : q.natDegree = 2 := by omega
  have hdisc := quad_discriminant_pos_of_hasSimpleNegRoots hq hq2
  have hq_coeff : ∀ m ≤ 2,
      q.coeff m = (((m + (d - k - 2)).descFactorial (d - k - 2) *
        (2 - m + k).descFactorial k : ℕ) : ℝ) * p.coeff (2 - m + k) := fun m hm ↦ by
    change (Polynomial.derivative^[d - k - 2] (Polynomial.derivative^[k] p).reverse).coeff m = _
    rw [coeff_iterate_derivative, coeff_reverse, hp1_deg, revAt_le (by omega),
      show d - k - (m + (d - k - 2)) = 2 - m by omega, coeff_iterate_derivative]
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  have hf0 : 2 * ((d - k - 2).descFactorial (d - k - 2) * (k + 2).descFactorial k) =
      (d - k - 2).factorial * (k + 2).factorial := by
    have h := Nat.factorial_mul_descFactorial (n := k + 2) (k := k) (by omega)
    rw [show k + 2 - k = 2 by omega] at h
    rw [Nat.descFactorial_self]
    have h2 : (2 : ℕ).factorial = 2 := rfl
    rw [h2] at h; rw [mul_left_comm, h]
  have hf1 : (1 + (d - k - 2)).descFactorial (d - k - 2) * (k + 1).descFactorial k =
      (d - k - 1).factorial * (k + 1).factorial := by
    have h1 := Nat.factorial_mul_descFactorial (n := d - k - 1) (k := d - k - 2) (by omega)
    have h2 := Nat.factorial_mul_descFactorial (n := k + 1) (k := k) (by omega)
    rw [show d - k - 1 - (d - k - 2) = 1 by omega, Nat.factorial_one, one_mul] at h1
    rw [show k + 1 - k = 1 by omega, Nat.factorial_one, one_mul] at h2
    rw [show 1 + (d - k - 2) = d - k - 1 by omega, h1, h2]
  have hf2 : 2 * ((2 + (d - k - 2)).descFactorial (d - k - 2) * k.descFactorial k) =
      (d - k).factorial * k.factorial := by
    have h := Nat.factorial_mul_descFactorial (n := d - k) (k := d - k - 2) (by omega)
    rw [show d - k - (d - k - 2) = 2 by omega] at h
    have h2 : (2 : ℕ).factorial = 2 := rfl
    rw [h2] at h
    rw [Nat.descFactorial_self, show 2 + (d - k - 2) = d - k by omega, ← mul_assoc, h]
  have h2q0 : 2 * q.coeff 0 =
      ((d - k - 2).factorial * (k + 2).factorial : ℕ) * p.coeff (k + 2) := by
    rw [hq_coeff 0 (by omega)]; simp only [Nat.zero_add, Nat.sub_zero, add_comm 2 k]
    rw [← mul_assoc, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hf0]
  have hq1 : q.coeff 1 =
      ((d - k - 1).factorial * (k + 1).factorial : ℕ) * p.coeff (k + 1) := by
    rw [hq_coeff 1 (by omega)]; simp only [show 2 - 1 = 1 by omega, add_comm 1 k]
    rw [hf1]
  have h2q2 : 2 * q.coeff 2 =
      ((d - k).factorial * k.factorial : ℕ) * p.coeff k := by
    rw [hq_coeff 2 le_rfl]; simp only [Nat.sub_self, Nat.zero_add]
    rw [← mul_assoc, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hf2]
  have hch_k : (d.choose k : ℝ) * ((d - k).factorial * k.factorial : ℕ) = (d.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ d)
    have h' : d.choose k * ((d - k).factorial * k.factorial) = d.factorial := by
      rw [mul_comm (d - k).factorial, ← mul_assoc]; exact h
    exact_mod_cast h'
  have hch_k1 : (d.choose (k + 1) : ℝ) * ((d - k - 1).factorial * (k + 1).factorial : ℕ) =
      (d.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ d)
    have h' : d.choose (k + 1) * ((d - k - 1).factorial * (k + 1).factorial) = d.factorial := by
      rw [mul_comm (d - k - 1).factorial, show d - k - 1 = d - (k + 1) by omega, ← mul_assoc]
      exact h
    exact_mod_cast h'
  have hch_k2 : (d.choose (k + 2) : ℝ) * ((d - k - 2).factorial * (k + 2).factorial : ℕ) =
      (d.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 2 ≤ d)
    have h' : d.choose (k + 2) * ((d - k - 2).factorial * (k + 2).factorial) = d.factorial := by
      rw [mul_comm (d - k - 2).factorial, show d - k - 2 = d - (k + 2) by omega, ← mul_assoc]
      exact h
    exact_mod_cast h'
  have hscale_pos : (0 : ℝ) <
      (d.choose k : ℝ) * (d.choose (k + 2) : ℝ) * ((d.choose (k + 1) : ℝ) ^ 2) := by
    have hck : (0 : ℝ) < d.choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have hck1 : (0 : ℝ) < d.choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have hck2 : (0 : ℝ) < d.choose (k + 2) := by exact_mod_cast Nat.choose_pos (by omega)
    positivity
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) ^ 2 := by
    exact_mod_cast pow_pos (Nat.factorial_pos d) 2
  have hscaled := mul_lt_mul_of_pos_left hdisc hscale_pos
  have hlhs : ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ) * ((d.choose (k + 1) : ℝ) ^ 2)) *
      (4 * q.coeff 0 * q.coeff 2) =
      ((d.factorial : ℝ) ^ 2) *
        (((d.choose (k + 1) : ℝ) ^ 2) * (p.coeff k * p.coeff (k + 2))) := by
    calc ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ) * ((d.choose (k + 1) : ℝ) ^ 2)) *
          (4 * q.coeff 0 * q.coeff 2)
        = ((d.choose k : ℝ) * (2 * q.coeff 2)) * ((d.choose (k + 2) : ℝ) * (2 * q.coeff 0)) *
            ((d.choose (k + 1) : ℝ) ^ 2) := by ring
      _ = ((d.choose k : ℝ) * ((d - k).factorial * k.factorial : ℕ) * p.coeff k) *
            ((d.choose (k + 2) : ℝ) * ((d - k - 2).factorial * (k + 2).factorial : ℕ) *
              p.coeff (k + 2)) * ((d.choose (k + 1) : ℝ) ^ 2) := by rw [h2q0, h2q2]; ring
      _ = ((d.factorial : ℝ) ^ 2) *
            (((d.choose (k + 1) : ℝ) ^ 2) * (p.coeff k * p.coeff (k + 2))) := by
          rw [hch_k, hch_k2]; ring
  have hrhs : ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ) * ((d.choose (k + 1) : ℝ) ^ 2)) *
      (q.coeff 1 ^ 2) =
      ((d.factorial : ℝ) ^ 2) *
        (((d.choose k : ℝ) * (d.choose (k + 2) : ℝ)) * (p.coeff (k + 1) ^ 2)) := by
    calc ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ) * ((d.choose (k + 1) : ℝ) ^ 2)) *
          (q.coeff 1 ^ 2)
        = ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ)) *
            (((d.choose (k + 1) : ℝ) *
              ((d - k - 1).factorial * (k + 1).factorial : ℕ)) * p.coeff (k + 1)) ^ 2 := by
          rw [hq1]; ring
      _ = ((d.factorial : ℝ) ^ 2) *
            (((d.choose k : ℝ) * (d.choose (k + 2) : ℝ)) * (p.coeff (k + 1) ^ 2)) := by
          rw [hch_k1]; ring
  rw [hlhs, hrhs] at hscaled
  exact lt_of_mul_lt_mul_left hscaled hfac_pos.le

/-- **Newton Ultra-Log-Concavity**: every nonpositive real-rooted polynomial `p` with
`p.natDegree ≤ d` has ultra-log-concave coefficients of order `d`. -/
theorem IsNonposRealRooted.hasUltraLogConcaveCoeffsAt {p : ℝ[X]} (hp : p.IsNonposRealRooted)
    {d : ℕ} (hd : p.natDegree ≤ d) : p.HasUltraLogConcaveCoeffsAt d := by
  set m := p.natDegree
  have hlen : p.sortedRootsDesc.length = m := length_sortedRootsDesc_of_splits hp.splits
  let u : Fin d → ℝ := fun s ↦ if s.val < m then 1 else 0
  let v : Fin d → ℝ := fun s ↦ if h : s.val < m then -p.sortedRootsDesc[s.val]'(by omega) else 1
  have hu : ∀ s, 0 ≤ u s := fun s ↦ by dsimp [u]; split_ifs <;> norm_num
  have hv : ∀ s, 0 ≤ v s := fun s ↦ by
    dsimp [v]; split_ifs with h
    · exact neg_nonneg.mpr (hp.root_le_zero (mem_sortedRootsDesc.mp (List.getElem_mem (by omega))))
    · exact zero_le_one
  have hprod_eq : p = C p.leadingCoeff * ∏ s : Fin d, (C (u s) * X + C (v s)) := by
    have hsplit : ∏ s : Fin d, (C (u s) * X + C (v s)) =
        ∏ s : Fin m, (X - C (p.sortedRootsDesc[s.val]'(by omega))) := by
      have hsub : (Finset.univ.filter fun s : Fin d ↦ s.val < m).prod
          (fun s ↦ C (u s) * X + C (v s)) =
          ∏ s : Fin d, (C (u s) * X + C (v s)) := by
        refine Finset.prod_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
        have hnot : ¬ s.val < m := by simpa using hs
        simp [u, v, hnot]
      rw [← hsub]
      refine Finset.prod_bij (fun s hs ↦ (⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, by simp [j.isLt], rfl⟩)
        (fun s hs ↦ ?_)
      have hs' : s.val < m := (Finset.mem_filter.mp hs).2
      simp [u, v, hs', sub_eq_add_neg]
    rw [hsplit]
    conv_lhs => rw [hp.splits.eq_prod_roots, ← coe_sortedRootsDesc p]
    congr 1
    simp only [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
  have hmonic := hasUltraLogConcaveCoeffsAt_prod_linear d u v hu hv
  have hc : 0 < p.leadingCoeff := hp.leadingCoeff_pos
  rw [hprod_eq]
  set q : ℝ[X] := ∏ s : Fin d, (C (u s) * X + C (v s))
  have hdeg : (C p.leadingCoeff * q).degree ≤ (d : WithBot ℕ) :=
    (degree_mul_le _ _).trans (by simpa using add_le_add degree_C_le hmonic.1)
  refine ⟨hdeg, fun i ↦ by rw [coeff_C_mul]; exact mul_nonneg hc.le (hmonic.2.1 i),
    fun i j k hij hjk hi hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [coeff_C_mul] at hi hk ⊢
    exact mul_pos hc (hmonic.2.2.1 hij hjk (pos_of_mul_pos_right hi hc.le)
      (pos_of_mul_pos_right hk hc.le))
  · simp only [coeff_C_mul]
    have hstep := mul_le_mul_of_nonneg_left (hmonic.2.2.2 k hk) (sq_nonneg p.leadingCoeff)
    linarith

/-- Unimodality of coefficients of any nonpositive real-rooted polynomial. -/
theorem IsNonposRealRooted.isUnimodalFin {p : ℝ[X]} (hp : p.IsNonposRealRooted)
    {d : ℕ} (hd : p.natDegree ≤ d) : IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i) := by
  obtain ⟨_, h0, hnoz, hlc⟩ := (hp.hasUltraLogConcaveCoeffsAt hd).hasLogConcaveCoeffsAt
  exact hlc.isUnimodalFin (Nat.succ_pos d) h0 hnoz

/-- Positive witness for `HasStrictUltraLogConcaveCoeffsAt` over `ℝ`. -/
theorem exists_nontrivial_hasStrictUltraLogConcaveCoeffsAt :
    ∃ p : ℝ[X], Nontrivial ℝ[X] ∧ p.HasStrictUltraLogConcaveCoeffsAt 2 :=
  ⟨(X + C 1) * (X + C 2), inferInstance, by
    have h := hasSimpleNegRoots_X_add_one_mul_X_add_two.hasStrictUltraLogConcaveCoeffsAt
    rwa [natDegree_mul (isPosLeadRealRooted_X_add_C 1).ne_zero
      (isPosLeadRealRooted_X_add_C 2).ne_zero, natDegree_X_add_C, natDegree_X_add_C] at h⟩

/-- Negative witness for `HasStrictUltraLogConcaveCoeffsAt` over `ℝ`. -/
theorem exists_nontrivial_not_hasStrictUltraLogConcaveCoeffsAt :
    ∃ p : ℝ[X], Nontrivial ℝ[X] ∧ ¬ p.HasStrictUltraLogConcaveCoeffsAt 2 := by
  refine ⟨(X + C 1) ^ 2, inferInstance, fun h ↦ ?_⟩
  have h0 := h.2.2 0 le_rfl
  have hexp : ((X + C 1) ^ 2 : ℝ[X]) = X ^ 2 + C 2 * X + 1 := by
    simp only [map_one, map_ofNat]; ring
  have hc0 : ((X + C 1) ^ 2 : ℝ[X]).coeff 0 = 1 := by rw [hexp]; simp
  have hc1 : ((X + C 1) ^ 2 : ℝ[X]).coeff 1 = 2 := by rw [hexp]; simp [coeff_one]
  have hc2 : ((X + C 1) ^ 2 : ℝ[X]).coeff 2 = 1 := by rw [hexp]; simp [coeff_one]
  simp only [hc0, hc1, hc2] at h0
  norm_num [Nat.choose] at h0

end SimpleNegRoots

end Polynomial
