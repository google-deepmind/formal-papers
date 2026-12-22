module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Analysis.Polynomial.BernsteinLax

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Self-Inversive Polynomials, Schinzel–Lakatos Dominance, and Trigonometric Variation Criteria

This module develops unit-circle root location and simplicity criteria for self-inversive complex
polynomials and symmetric real polynomials:
1. **Self-inversive polynomials (`Polynomial.IsSelfInversive`)**: $p^{*, \deg p} = \omega p$
   ($\|\omega\| = 1$), coefficient symmetry, real self-reciprocal embedding, peripheral norm
   equality, conjugate-inverse root symmetry $z \mapsto (\overline{z})^{-1}$, and product closure.
2. **Schinzel's (2005) dominance theorem**: `Polynomial.schinzelSum`, `Polynomial.schinzelInf`,
   compact attainment, and an algebraic Blaschke proof of unit-circle root location ($\le \|a_k\|$)
   and separability / root simplicity ($< \|a_k\|$).
3. **Lakatos's (2002) theorem**: real self-reciprocal specialization at $c = d = 1$.
4. **Trigonometric total-variation criteria**: U-shaped total-variation identity, simple unit-circle
   roots away from $1$ under variation $< 2 a_0$, and nonreal unit-circle roots for $q(X^2)$.
5. **Sharpness witnesses**: $X^2 + (1 + \mathrm{i}/2) X + 1 \in \mathbb{C}[X]$ and
   $(X + 1)^2 \in \mathbb{R}[X]$.

## Main declarations

- `Polynomial.IsSelfInversive`, `Polynomial.isSelfInversive_iff_coeff`,
  `Polynomial.IsSelfReciprocal.isSelfInversive_map_real`,
  `Polynomial.IsSelfInversive.isRoot_inv_conj`, `Polynomial.IsSelfInversive.mul`.
- `Polynomial.schinzelSum`, `Polynomial.schinzelInf`,
  `Polynomial.exists_schinzelSum_eq_schinzelInf`,
  `Polynomial.IsSelfInversive.norm_eq_one_of_schinzelSum_le`,
  `Polynomial.IsSelfInversive.norm_eq_one_of_schinzelInf_le`,
  `Polynomial.IsSelfInversive.separable_of_schinzelSum_lt`,
  `Polynomial.IsSelfInversive.norm_eq_one_and_rootMultiplicity_eq_one_of_schinzelSum_lt`,
  `Polynomial.IsSelfInversive.separable_of_schinzelInf_lt`,
  `Polynomial.IsSelfInversive.norm_eq_one_and_rootMultiplicity_eq_one_of_schinzelInf_lt`.
- `Polynomial.IsSelfReciprocal.norm_eq_one_of_lakatos`,
  `Polynomial.IsSelfReciprocal.separable_of_lakatos_lt`,
  `Polynomial.IsSelfReciprocal.norm_eq_one_and_rootMultiplicity_eq_one_of_lakatos_lt`.
- `Polynomial.sum_Icc_abs_sub_eq_two_mul_sub_of_antitone_half`,
  `Polynomial.sum_Icc_abs_sub_lt_two_mul_of_antitone_half`,
  `Polynomial.trig_variation_unit_circle_roots_simple`,
  `Polynomial.trig_variation_even_poly_roots_nonreal_unit_circle_simple`.
- `Polynomial.complexReciprocalCounterexample`,
  `Polynomial.not_isSelfInversive_complexReciprocalCounterexample`,
  `Polynomial.norm_ne_one_of_isRoot_complexReciprocalCounterexample`,
  `Polynomial.lakatos_sum_X_add_one_sq_eq`, `Polynomial.rootMultiplicity_neg_one_X_add_one_sq`.

## References

* Bibekananda Maji, Tithi Sarkar, *Zeros of Ramanujan-type Polynomials*, arXiv:2306.10283 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

namespace Polynomial

section IsSelfInversive

/-- A complex polynomial `p : ℂ[X]` is *self-inversive* if `p.conjReverse p.natDegree = C ω * p`
for some unimodular scalar `ω : ℂ` (`‖ω‖ = 1`). -/
def IsSelfInversive (p : ℂ[X]) : Prop :=
  ∃ ω : ℂ, ‖ω‖ = 1 ∧ p.conjReverse p.natDegree = C ω * p

/-- Definitional unfolding equation for `Polynomial.IsSelfInversive`. -/
theorem isSelfInversive_def (p : ℂ[X]) :
    p.IsSelfInversive = (∃ ω : ℂ, ‖ω‖ = 1 ∧ p.conjReverse p.natDegree = C ω * p) := rfl

/-- Equivalence unfolding `Polynomial.IsSelfInversive`. -/
theorem isSelfInversive_iff {p : ℂ[X]} :
    p.IsSelfInversive ↔ ∃ ω : ℂ, ‖ω‖ = 1 ∧ p.conjReverse p.natDegree = C ω * p := Iff.rfl

/-- Coefficient characterization of `Polynomial.IsSelfInversive`. -/
theorem isSelfInversive_iff_coeff {p : ℂ[X]} :
    p.IsSelfInversive ↔ ∃ ω : ℂ, ‖ω‖ = 1 ∧
      ∀ j ≤ p.natDegree, starRingEnd ℂ (p.coeff (p.natDegree - j)) = ω * p.coeff j := by
  rw [isSelfInversive_iff]
  refine exists_congr fun ω ↦ and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · simpa [coeff_conjReverse, hj] using congrArg (fun q : ℂ[X] ↦ q.coeff j) h
  · ext j
    rw [coeff_conjReverse, coeff_C_mul]
    split_ifs with hj
    · exact h j hj
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj), mul_zero]

@[simp] theorem isSelfInversive_zero : (0 : ℂ[X]).IsSelfInversive := ⟨1, norm_one, by simp⟩

@[simp] theorem isSelfInversive_C (a : ℂ) : (C a : ℂ[X]).IsSelfInversive := by
  by_cases ha : a = 0
  · subst ha; simp
  · refine ⟨starRingEnd ℂ a / a, ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ha)]
    · rw [natDegree_C, conjReverse_C, monomial_zero_left, ← C_mul, div_mul_cancel₀ _ ha]

@[simp] theorem isSelfInversive_one : (1 : ℂ[X]).IsSelfInversive := by
  simpa using isSelfInversive_C 1

/-- Mapping any real self-reciprocal polynomial `p : ℝ[X]` into `ℂ[X]` yields a self-inversive
polynomial. -/
theorem IsSelfReciprocal.isSelfInversive_map_real {p : ℝ[X]} (hp : p.IsSelfReciprocal) :
    (p.map (algebraMap ℝ ℂ)).IsSelfInversive := by
  rw [isSelfInversive_iff_coeff]; refine ⟨1, norm_one, fun j hj ↦ ?_⟩
  rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p] at hj ⊢
  rw [coeff_map, coeff_map, one_mul, ← hp.coeff_natDegree_sub hj]; exact Complex.conj_ofReal _

/-- Every self-inversive polynomial has constant term and leading coefficient of equal modulus. -/
theorem IsSelfInversive.norm_coeff_zero_eq_norm_leadingCoeff {p : ℂ[X]} (hp : p.IsSelfInversive) :
    ‖p.coeff 0‖ = ‖p.leadingCoeff‖ := by
  obtain ⟨ω, hω, hcoeff⟩ := isSelfInversive_iff_coeff.mp hp
  have h0 := congrArg norm (hcoeff 0 (Nat.zero_le p.natDegree))
  rwa [Nat.sub_zero, Complex.norm_conj, ← leadingCoeff, norm_mul, hω, one_mul, eq_comm] at h0

/-- Every nonzero self-inversive polynomial has nonzero constant coefficient. -/
theorem IsSelfInversive.coeff_zero_ne_zero {p : ℂ[X]} (hp : p.IsSelfInversive) (hp0 : p ≠ 0) :
    p.coeff 0 ≠ 0 := by
  rw [← norm_ne_zero_iff, hp.norm_coeff_zero_eq_norm_leadingCoeff, norm_ne_zero_iff]
  exact leadingCoeff_ne_zero.mpr hp0

/-- Every nonzero self-inversive polynomial does not vanish at `0`. -/
theorem IsSelfInversive.not_isRoot_zero {p : ℂ[X]} (hp : p.IsSelfInversive) (hp0 : p ≠ 0) :
    ¬ p.IsRoot 0 := by rw [IsRoot.def, ← coeff_zero_eq_eval_zero]; exact hp.coeff_zero_ne_zero hp0

/-- Conjugate-inverse root symmetry: if `z ≠ 0` is a root of a self-inversive polynomial `p`, then
`(starRingEnd ℂ z)⁻¹` is also a root of `p`. -/
theorem IsSelfInversive.isRoot_inv_conj {p : ℂ[X]} (hp : p.IsSelfInversive) {z : ℂ} (hz0 : z ≠ 0)
    (hz : p.IsRoot z) : p.IsRoot (starRingEnd ℂ z)⁻¹ := by
  obtain ⟨ω, _, hcr⟩ := isSelfInversive_iff.mp hp
  rw [IsRoot.def, ← eval_conjReverse_eq_zero_iff (fun _ hj ↦ coeff_eq_zero_of_natDegree_lt hj) hz0,
    hcr, eval_mul, eval_C, hz.eq_zero, mul_zero]

/-- The product of two self-inversive complex polynomials is self-inversive. -/
theorem IsSelfInversive.mul {p q : ℂ[X]} (hp : p.IsSelfInversive) (hq : q.IsSelfInversive) :
    (p * q).IsSelfInversive := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  obtain ⟨ω₁, hω₁, hcr₁⟩ := isSelfInversive_iff.mp hp
  obtain ⟨ω₂, hω₂, hcr₂⟩ := isSelfInversive_iff.mp hq
  refine ⟨ω₁ * ω₂, by rw [norm_mul, hω₁, hω₂, mul_one], ?_⟩
  rw [natDegree_mul hp0 hq0, conjReverse_mul (fun _ hj ↦ coeff_eq_zero_of_natDegree_lt hj)
    (fun _ hj ↦ coeff_eq_zero_of_natDegree_lt hj), hcr₁, hcr₂, C_mul]; ring

/-- Every natural power of a self-inversive complex polynomial is self-inversive. -/
theorem IsSelfInversive.pow {p : ℂ[X]} (hp : p.IsSelfInversive) (n : ℕ) :
    (p ^ n).IsSelfInversive := by
  induction n with | zero => simp | succ n ih => rw [pow_succ]; exact ih.mul hp

end IsSelfInversive

section SchinzelDominance

/-- Schinzel's coefficient dominance functional
$\mathcal{S}_p(c, d) = \sum_{j=0}^{\deg p} \|c a_j - d^{\deg p - j} a_{\deg p}\|$. -/
def schinzelSum (p : ℂ[X]) (c d : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    ‖c * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff‖

theorem schinzelSum_def (p : ℂ[X]) (c d : ℂ) :
    p.schinzelSum c d = ∑ j ∈ Finset.range (p.natDegree + 1),
      ‖c * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff‖ := rfl

@[simp, grind =] theorem schinzelSum_zero (c d : ℂ) : (0 : ℂ[X]).schinzelSum c d = 0 := by
  simp [schinzelSum_def]

/-- `Polynomial.schinzelSum` is everywhere nonnegative. -/
theorem schinzelSum_nonneg (p : ℂ[X]) (c d : ℂ) : 0 ≤ p.schinzelSum c d :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma schinzelSum_zero_left {p : ℂ[X]} {d : ℂ} (hd : ‖d‖ = 1) :
    p.schinzelSum 0 d = ((p.natDegree : ℝ) + 1) * ‖p.leadingCoeff‖ := by
  rw [schinzelSum_def, Finset.sum_congr rfl fun j _ ↦ by
    rw [zero_mul, zero_sub, norm_neg, norm_mul, norm_pow, hd, one_pow, one_mul]]
  simp [nsmul_eq_mul]

/-- Schinzel's infimal dominance constant
$\mathcal{S}_*(p) = \inf \{ \mathcal{S}_p(c, d) : c, d \in \mathbb{C},\, \|d\| = 1 \}$. -/
def schinzelInf (p : ℂ[X]) : ℝ :=
  sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧ r = p.schinzelSum c d}

theorem schinzelInf_def (p : ℂ[X]) :
    p.schinzelInf = sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧ r = p.schinzelSum c d} := rfl

/-- The set of values `{p.schinzelSum c d | ‖d‖ = 1}` is bounded below by `0`. -/
theorem bddBelow_schinzelSum_set (p : ℂ[X]) :
    BddBelow {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧ r = p.schinzelSum c d} :=
  ⟨0, fun _ ⟨c, d, _, hr⟩ ↦ hr ▸ p.schinzelSum_nonneg c d⟩

/-- `Polynomial.schinzelInf` is nonnegative for every `p : ℂ[X]`. -/
theorem schinzelInf_nonneg (p : ℂ[X]) : 0 ≤ p.schinzelInf :=
  le_csInf ⟨p.schinzelSum 0 1, 0, 1, norm_one, rfl⟩ fun _ ⟨c, d, _, hr⟩ ↦
    hr ▸ p.schinzelSum_nonneg c d

/-- For every `c : ℂ` and unimodular `d : ℂ` (`‖d‖ = 1`), `p.schinzelInf ≤ p.schinzelSum c d`. -/
theorem schinzelInf_le_schinzelSum {p : ℂ[X]} (c : ℂ) {d : ℂ} (hd : ‖d‖ = 1) :
    p.schinzelInf ≤ p.schinzelSum c d :=
  csInf_le (bddBelow_schinzelSum_set p) ⟨c, d, hd, rfl⟩

@[simp, grind =] theorem schinzelInf_zero : (0 : ℂ[X]).schinzelInf = 0 :=
  le_antisymm ((schinzelInf_le_schinzelSum 0 norm_one).trans_eq (schinzelSum_zero 0 1))
    (schinzelInf_nonneg 0)

/-- Compactness attainment: for every `p : ℂ[X]`, there exist `c, d : ℂ` with `‖d‖ = 1` attaining
`p.schinzelSum c d = p.schinzelInf`. -/
theorem exists_schinzelSum_eq_schinzelInf (p : ℂ[X]) :
    ∃ c d : ℂ, ‖d‖ = 1 ∧ p.schinzelSum c d = p.schinzelInf := by
  rcases eq_or_ne p 0 with rfl | hp0; · exact ⟨0, 1, norm_one, by simp⟩
  let R : ℝ := (p.natDegree : ℝ) + 2
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) R ×ˢ Metric.sphere (0 : ℂ) 1
  have h01 : ((0 : ℂ), (1 : ℂ)) ∈ K :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; positivity, by simp⟩
  have hcont : Continuous (fun x : ℂ × ℂ ↦ p.schinzelSum x.1 x.2) := by
    dsimp only [schinzelSum]; fun_prop
  obtain ⟨⟨c₀, d₀⟩, hmem, hmin⟩ := ((isCompact_closedBall (0 : ℂ) R).prod
    (isCompact_sphere (0 : ℂ) 1)).exists_isMinOn ⟨(0, 1), h01⟩ hcont.continuousOn
  have hd₀ : ‖d₀‖ = 1 := mem_sphere_zero_iff_norm.mp hmem.2
  refine ⟨c₀, d₀, hd₀, le_antisymm (le_csInf ⟨p.schinzelSum 0 1, 0, 1, norm_one, rfl⟩ ?_)
    (schinzelInf_le_schinzelSum c₀ hd₀)⟩
  rintro _ ⟨c, d, hd, rfl⟩
  by_cases hc : ‖c‖ ≤ R
  · exact hmin (a := (c, d))
      ⟨by rwa [Metric.mem_closedBall, dist_zero_right], mem_sphere_zero_iff_norm.mpr hd⟩
  · push Not at hc
    have hle01 := (hmin h01).trans_eq (schinzelSum_zero_left norm_one)
    have hterm : ‖c * p.coeff p.natDegree - d ^ (p.natDegree - p.natDegree) * p.leadingCoeff‖ ≤
        p.schinzelSum c d := by
      rw [schinzelSum_def]
      exact Finset.single_le_sum
        (f := fun j ↦ ‖c * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self p.natDegree))
    rw [Nat.sub_self, pow_zero, one_mul, coeff_natDegree,
      show c * p.leadingCoeff - p.leadingCoeff = (c - 1) * p.leadingCoeff by ring,
      norm_mul] at hterm
    have hc1 : (p.natDegree : ℝ) + 1 < ‖c - 1‖ := by
      have htri := norm_sub_norm_le c 1; rw [norm_one] at htri; dsimp only [R] at hc; linarith
    exact hle01.trans ((mul_lt_mul_of_pos_right hc1
      (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp0))).le.trans hterm)

private lemma conj_mul_self_eq_one {u : ℂ} (hu : ‖u‖ = 1) : starRingEnd ℂ u * u = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

private lemma mul_conj_self_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u * starRingEnd ℂ u = 1 := by
  rw [mul_comm, conj_mul_self_eq_one hu]

private lemma norm_sq_sub_one_sub_conj_mul_sq (z α : ℂ) :
    ‖z - α‖ ^ 2 - ‖1 - starRingEnd ℂ α * z‖ ^ 2 = (‖z‖ ^ 2 - 1) * (1 - ‖α‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]; ring

private lemma norm_pow_mul_prod_inv_conj_sub {z : ℂ} (hz : z ≠ 0) (s : Multiset ℂ) :
    ‖z‖ ^ s.card * ‖(s.map fun α ↦ (starRingEnd ℂ z)⁻¹ - α).prod‖ =
      (s.map fun α ↦ ‖1 - starRingEnd ℂ α * z‖).prod := by
  have hzbar0 : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have hfac : ‖z‖ * ‖(starRingEnd ℂ z)⁻¹ - α‖ = ‖1 - starRingEnd ℂ α * z‖ := by
      rw [← Complex.norm_conj z, ← norm_mul, mul_sub, mul_inv_cancel₀ hzbar0,
        ← Complex.norm_conj (1 - _)]; simp [mul_comm]
    calc ‖z‖ * ‖z‖ ^ s.card * (‖(starRingEnd ℂ z)⁻¹ - α‖ *
            ‖(s.map fun α ↦ (starRingEnd ℂ z)⁻¹ - α).prod‖)
        = (‖z‖ * ‖(starRingEnd ℂ z)⁻¹ - α‖) *
            (‖z‖ ^ s.card * ‖(s.map fun α ↦ (starRingEnd ℂ z)⁻¹ - α).prod‖) := by ring
      _ = _ := by rw [hfac, ih]

private lemma multiset_prod_pos {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) : 0 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_pos (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private lemma multiset_prod_lt_prod_of_exists_lt {s : Multiset ℂ} {f g : ℂ → ℝ}
    (hf0 : ∀ α ∈ s, 0 ≤ f α) (hg_pos : ∀ α ∈ s, 0 < g α) (hle : ∀ α ∈ s, f α ≤ g α)
    (hlt : ∃ α₀ ∈ s, f α₀ < g α₀) : (s.map f).prod < (s.map g).prod := by
  classical
  obtain ⟨α₀, hα₀, hlt₀⟩ := hlt
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hα₀
  simp only [Multiset.map_cons, Multiset.prod_cons]
  have ht_le := Multiset.prod_map_le_prod_map₀ f g
    (fun α hα ↦ hf0 α (Multiset.mem_cons_of_mem hα))
    (fun α hα ↦ hle α (Multiset.mem_cons_of_mem hα))
  have ht_pos : 0 < (t.map g).prod := multiset_prod_pos fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    exact hg_pos α (Multiset.mem_cons_of_mem hα)
  exact (mul_le_mul_of_nonneg_left ht_le (hf0 α₀ (Multiset.mem_cons_self α₀ t))).trans_lt
    (mul_lt_mul_of_pos_right hlt₀ ht_pos)

private lemma X_sub_C_mul_geom_sum (d : ℂ) (k : ℕ) :
    (X - C d) * (∑ j ∈ Finset.range (k + 1), C (d ^ (k - j)) * X ^ j) =
      X ^ (k + 1) - C (d ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, C_1, one_mul]
    have hsplit : ∑ j ∈ Finset.range (m + 1), C (d ^ (m + 1 - j)) * X ^ j =
        C d * ∑ j ∈ Finset.range (m + 1), C (d ^ (m - j)) * X ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ', C_mul]; ring
    calc (X - C d) * ((∑ j ∈ Finset.range (m + 1), C (d ^ (m + 1 - j)) * X ^ j) + X ^ (m + 1))
        = C d * ((X - C d) * ∑ j ∈ Finset.range (m + 1), C (d ^ (m - j)) * X ^ j) +
            (X - C d) * X ^ (m + 1) := by rw [hsplit]; ring
      _ = X ^ (m + 1 + 1) - C (d ^ (m + 1 + 1)) := by rw [ih, pow_succ' d (m + 1), C_mul]; ring

private lemma separable_complex_of_no_double_root {F : ℂ[X]} (hF0 : F ≠ 0)
    (h : ∀ z : ℂ, ¬ (F.IsRoot z ∧ F.derivative.IsRoot z)) : F.Separable := by
  classical
  rw [← nodup_roots_iff_of_splits hF0 (IsAlgClosed.splits F), Multiset.nodup_iff_count_le_one]
  intro z; rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot hF0]; exact h z

private lemma exists_symmetrized_schinzel_param {p : ℂ[X]} (hp : p.IsSelfInversive)
    {c d : ℂ} (hd : ‖d‖ = 1) (hdom : p.schinzelSum c d ≤ ‖p.leadingCoeff‖)
    (hk : 1 ≤ p.natDegree) :
    ∃ (c_sym v : ℂ), ‖v‖ = 1 ∧ c_sym ≠ 0 ∧ p.schinzelSum c_sym d ≤ p.schinzelSum c d ∧
      v = p.leadingCoeff * d ^ p.natDegree / starRingEnd ℂ p.leadingCoeff ∧
      ∀ j ≤ p.natDegree,
        starRingEnd ℂ (c_sym * p.coeff (p.natDegree - j) - d ^ j * p.leadingCoeff) =
          starRingEnd ℂ v *
            (c_sym * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hk
  have hak : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hak_conj : starRingEnd ℂ p.leadingCoeff ≠ 0 := star_ne_zero.mpr hak
  obtain ⟨ω, hω, hinv⟩ := isSelfInversive_iff_coeff.mp hp
  let v : ℂ := p.leadingCoeff * d ^ p.natDegree / starRingEnd ℂ p.leadingCoeff
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_div, norm_mul, norm_pow, hd, one_pow, mul_one, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hak)]
  let c' : ℂ := starRingEnd ℂ c * ω * v
  have hterm_c' : ∀ x : ℂ, ∀ j ≤ p.natDegree,
      (starRingEnd ℂ x * ω * v) * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff =
        v * starRingEnd ℂ (x * p.coeff (p.natDegree - j) - d ^ j * p.leadingCoeff) :=
    fun x j hj ↦ by
      have hj2 : v * ((starRingEnd ℂ d) ^ j * starRingEnd ℂ p.leadingCoeff) =
          d ^ (p.natDegree - j) * p.leadingCoeff := by
        have hdk : d ^ p.natDegree = d ^ (p.natDegree - j) * d ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hj]
        calc v * ((starRingEnd ℂ d) ^ j * starRingEnd ℂ p.leadingCoeff)
            = (v * starRingEnd ℂ p.leadingCoeff) * (starRingEnd ℂ d) ^ j := by ring
          _ = p.leadingCoeff * d ^ p.natDegree * (starRingEnd ℂ d) ^ j := by
              dsimp only [v]; rw [div_mul_cancel₀ _ hak_conj]
          _ = p.leadingCoeff * d ^ (p.natDegree - j) * (d * starRingEnd ℂ d) ^ j := by
              rw [hdk, mul_pow d (starRingEnd ℂ d) j]; ring
          _ = d ^ (p.natDegree - j) * p.leadingCoeff := by
              rw [mul_conj_self_eq_one hd, one_pow, mul_one, mul_comm]
      calc (starRingEnd ℂ x * ω * v) * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff
          = v * (starRingEnd ℂ x * (ω * p.coeff j)) -
              v * ((starRingEnd ℂ d) ^ j * starRingEnd ℂ p.leadingCoeff) := by rw [← hj2]; ring
        _ = v * starRingEnd ℂ (x * p.coeff (p.natDegree - j) - d ^ j * p.leadingCoeff) := by
            rw [← hinv j hj]; simp only [map_sub, map_mul, map_pow]; ring
  have hsum_c' : p.schinzelSum c' d = p.schinzelSum c d := by
    rw [schinzelSum_def, schinzelSum_def, ← Finset.sum_range_reflect
      (fun j ↦ ‖c * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff‖) (p.natDegree + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, show p.natDegree - (p.natDegree - j) = j by omega,
      hterm_c' c j hjk, norm_mul, hv_norm, one_mul, Complex.norm_conj]
  let c_sym : ℂ := (c + c') / 2
  have hsum_sym : p.schinzelSum c_sym d ≤ p.schinzelSum c d := by
    have hhalf : p.schinzelSum c_sym d ≤ (p.schinzelSum c d + p.schinzelSum c' d) / 2 := by
      rw [schinzelSum_def, schinzelSum_def, schinzelSum_def, ← Finset.sum_add_distrib,
        Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show c_sym * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff =
          ((c * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff) +
            (c' * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff)) / 2 by
        dsimp only [c_sym]; ring, norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    linarith [hsum_c']
  have hc_sym_ne : c_sym ≠ 0 := fun h0 ↦ by
    have h0_le := (h0 ▸ hsum_sym).trans hdom; rw [schinzelSum_zero_left hd] at h0_le
    have hk_ge : (2 : ℝ) ≤ (p.natDegree : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    nlinarith [norm_pos_iff.mpr hak]
  have hfix : starRingEnd ℂ c_sym * ω * v = c_sym := by
    dsimp only [c_sym, c']; simp only [map_div₀, map_add, map_mul, Complex.conj_conj,
      Complex.conj_ofNat]
    have hωv : (starRingEnd ℂ ω * ω) * (starRingEnd ℂ v * v) = 1 := by
      rw [conj_mul_self_eq_one hω, conj_mul_self_eq_one hv_norm, mul_one]
    linear_combination (c / 2) * hωv
  refine ⟨c_sym, v, hv_norm, hc_sym_ne, hsum_sym, rfl, fun j hj ↦ ?_⟩
  have hmul := congrArg (starRingEnd ℂ v * ·) (hfix ▸ hterm_c' c_sym j hj)
  simpa [← mul_assoc, conj_mul_self_eq_one hv_norm] using hmul.symm

private lemma exists_schinzel_blaschke_poly {p : ℂ[X]} (hp : p.IsSelfInversive)
    {c d : ℂ} (hd : ‖d‖ = 1) (hdom : p.schinzelSum c d ≤ ‖p.leadingCoeff‖)
    (hk : 1 ≤ p.natDegree) :
    ∃ (G : ℂ[X]) (u c_sym : ℂ),
      ‖u‖ = 1 ∧ c_sym ≠ 0 ∧ G ≠ 0 ∧
      G.natDegree = p.natDegree + 1 ∧ G.leadingCoeff = p.leadingCoeff ∧
      ‖G.eval 0‖ < ‖p.leadingCoeff‖ ∧
      (∀ z : ℂ, 1 < ‖z‖ → G.eval z ≠ 0) ∧
      (p.schinzelSum c d < ‖p.leadingCoeff‖ → ∀ z : ℂ, 1 ≤ ‖z‖ → G.eval z ≠ 0) ∧
      G - C u * G.conjReverse (p.natDegree + 1) = C c_sym * (X - C d) * p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hk
  have hak : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hak_pos : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr hak
  obtain ⟨c_sym, v, hv_norm, hc_sym_ne, hsum_le, hv_eq, hsym_b⟩ :=
    exists_symmetrized_schinzel_param hp hd hdom hk
  let b : ℕ → ℂ := fun j ↦ c_sym * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff
  obtain ⟨R, hR_def⟩ : ∃ R : ℂ[X], R = ∑ j ∈ Finset.range (p.natDegree + 1), C (b j) * X ^ j :=
    ⟨_, rfl⟩
  have hR_coeff : ∀ j : ℕ, R.coeff j = if j ≤ p.natDegree then b j else 0 := fun j ↦ by
    rw [hR_def, finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j ≤ p.natDegree
    · rw [Finset.sum_ite_eq (Finset.range (p.natDegree + 1)) j]; simp [hj, Nat.lt_succ_of_le hj]
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right (by rw [Finset.mem_range] at hm; omega)
  obtain ⟨G, hG_def⟩ : ∃ G : ℂ[X], G = C p.leadingCoeff * X ^ (p.natDegree + 1) - C d * R :=
    ⟨_, rfl⟩
  have hG_coeff : ∀ m : ℕ, G.coeff m = if m = p.natDegree + 1 then p.leadingCoeff
      else if m ≤ p.natDegree then -d * b m else 0 := fun m ↦ by
    rw [hG_def, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C_mul, hR_coeff]
    split_ifs <;> first | omega | ring
  have hG_deg : G.natDegree = p.natDegree + 1 :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        rw [hG_coeff]; split_ifs <;> first | omega | rfl)
      (le_natDegree_of_ne_zero (by rw [hG_coeff, ite_eq_left rfl]; exact hak))
  have hG0 : G ≠ 0 := fun h0 ↦ by simp [h0] at hG_deg
  have hG_lc : G.leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff, hG_deg, hG_coeff, ite_eq_left rfl]
  have hb_sym_norm : ‖b p.natDegree‖ = ‖b 0‖ := by
    have h0 := congrArg norm (hsym_b 0 (Nat.zero_le p.natDegree))
    rw [Nat.sub_zero, Complex.norm_conj, norm_mul, Complex.norm_conj, hv_norm, one_mul] at h0
    dsimp only [b]; rw [Nat.sub_self]; exact h0
  have hb0_lt : ‖b 0‖ < ‖p.leadingCoeff‖ := by
    have htwo : ‖b 0‖ + ‖b p.natDegree‖ ≤ p.schinzelSum c_sym d := by
      rw [schinzelSum_def]
      exact Finset.add_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ p.natDegree))
        (Finset.mem_range.mpr (Nat.lt_succ_self p.natDegree)) (by omega)
    linarith [hsum_le.trans hdom, hb_sym_norm]
  have hG_eval0 : ‖G.eval 0‖ < ‖p.leadingCoeff‖ := by
    rw [← coeff_zero_eq_eval_zero, hG_coeff, ite_eq_right (Nat.zero_ne_add_one _),
      ite_eq_left (Nat.zero_le _), neg_mul, norm_neg, norm_mul, hd, one_mul]; exact hb0_lt
  let u : ℂ := d * v
  have hu_norm : ‖u‖ = 1 := by dsimp only [u]; rw [norm_mul, hd, hv_norm, mul_one]
  have hcr_eq : C u * G.conjReverse (p.natDegree + 1) =
      C (p.leadingCoeff * d ^ (p.natDegree + 1)) - X * R := by
    ext m; rw [coeff_C_mul, coeff_conjReverse, coeff_sub, coeff_C]
    by_cases hm0 : m = 0
    · subst hm0; rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero, hG_coeff, ite_eq_left rfl,
        ite_eq_left rfl, coeff_X_mul_zero, sub_zero]; dsimp only [u]; rw [hv_eq]
      have hak_conj : starRingEnd ℂ p.leadingCoeff ≠ 0 := star_ne_zero.mpr hak
      rw [mul_assoc d, div_mul_cancel₀ _ hak_conj, pow_succ']; ring
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [ite_eq_right (Nat.succ_ne_zero j), zero_sub, coeff_X_mul, hR_coeff]
      by_cases hjk : j ≤ p.natDegree
      · rw [ite_eq_left (Nat.succ_le_succ hjk), Nat.succ_sub_succ_eq_sub, hG_coeff,
          ite_eq_right (by omega), ite_eq_left (Nat.sub_le _ j), map_mul, map_neg, ite_eq_left hjk]
        dsimp only [b, u]; rw [show p.natDegree - (p.natDegree - j) = j by omega, hsym_b j hjk]
        calc d * v * (-starRingEnd ℂ d * (starRingEnd ℂ v *
                (c_sym * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff)))
            = -((d * starRingEnd ℂ d) * (v * starRingEnd ℂ v)) *
                (c_sym * p.coeff j - d ^ (p.natDegree - j) * p.leadingCoeff) := by ring
          _ = _ := by rw [mul_conj_self_eq_one hd, mul_conj_self_eq_one hv_norm]; ring
      · rw [ite_eq_right (by omega), ite_eq_right hjk, mul_zero, neg_zero]
  let Sgeom : ℂ[X] := ∑ j ∈ Finset.range (p.natDegree + 1), C (d ^ (p.natDegree - j)) * X ^ j
  have hR_decomp : R = C c_sym * p - C p.leadingCoeff * Sgeom := by
    rw [hR_def]; dsimp only [b, Sgeom]; conv_rhs => enter [1, 2]; rw [as_sum_range_C_mul_X_pow p]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [C_sub, C_mul]; ring
  have hF_eq : G - C u * G.conjReverse (p.natDegree + 1) = C c_sym * (X - C d) * p := by
    have hgeom : (X - C d) * (C p.leadingCoeff * Sgeom) =
        C p.leadingCoeff * (X ^ (p.natDegree + 1) - C (d ^ (p.natDegree + 1))) := by
      calc (X - C d) * (C p.leadingCoeff * Sgeom)
          = C p.leadingCoeff * ((X - C d) * Sgeom) := by ring
        _ = _ := by rw [X_sub_C_mul_geom_sum]
    rw [hcr_eq, hG_def, C_mul, hR_decomp]; linear_combination -hgeom
  have hR_bound : ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖(C d * R).eval z‖ ≤ p.schinzelSum c_sym d * ‖z‖ ^ p.natDegree := fun z hz ↦ by
    rw [eval_mul, eval_C, norm_mul, hd, one_mul, schinzelSum_def, Finset.sum_mul, hR_def,
      eval_finsetSum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (norm_nonneg _)
  have hG_ext : ∀ z : ℂ, 1 < ‖z‖ → G.eval z ≠ 0 := fun z hz h0 ↦ by
    have heq : p.leadingCoeff * z ^ (p.natDegree + 1) = (C d * R).eval z :=
      sub_eq_zero.mp (by simpa [hG_def] using h0)
    have hle := (congrArg norm heq).trans_le ((hR_bound z hz.le).trans
      (mul_le_mul_of_nonneg_right (hsum_le.trans hdom) (by positivity)))
    rw [norm_mul, norm_pow, pow_succ, ← mul_assoc] at hle
    have hpos := mul_pos hak_pos (pow_pos (zero_lt_one.trans hz) p.natDegree)
    linarith [mul_lt_mul_of_pos_left hz hpos]
  have hG_strict : p.schinzelSum c d < ‖p.leadingCoeff‖ → ∀ z : ℂ, 1 ≤ ‖z‖ → G.eval z ≠ 0 :=
    fun hlt z hz h0 ↦ by
      have heq : p.leadingCoeff * z ^ (p.natDegree + 1) = (C d * R).eval z :=
        sub_eq_zero.mp (by simpa [hG_def] using h0)
      have hle := (congrArg norm heq).trans_le (hR_bound z hz)
      rw [norm_mul, norm_pow, pow_succ, ← mul_assoc] at hle
      have h1 := mul_lt_mul_of_pos_right (hsum_le.trans_lt hlt)
        (pow_pos (zero_lt_one.trans_le hz) p.natDegree)
      have h2 := le_mul_of_one_le_right
        (mul_nonneg hak_pos.le (pow_nonneg (norm_nonneg z) p.natDegree)) hz
      linarith
  exact ⟨G, u, c_sym, hu_norm, hc_sym_ne, hG0, hG_deg, hG_lc, hG_eval0, hG_ext, hG_strict, hF_eq⟩

private lemma norm_eq_one_of_eval_sub_conjReverse_eq_zero {n : ℕ} {G : ℂ[X]} {u : ℂ}
    (hu : ‖u‖ = 1) (hG0 : G ≠ 0) (hG_deg : G.natDegree = n)
    (hG0_lt : ‖G.eval 0‖ < ‖G.leadingCoeff‖) (hG_ext : ∀ w : ℂ, 1 < ‖w‖ → G.eval w ≠ 0)
    {z : ℂ} (hz : (G - C u * G.conjReverse n).eval z = 0) : ‖z‖ = 1 := by
  have hak_pos : 0 < ‖G.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hG0)
  have hdeg_coeff : ∀ j > n, G.coeff j = 0 := fun _ hj ↦
    coeff_eq_zero_of_natDegree_lt (hG_deg ▸ hj)
  have hfac_eval : ∀ w : ℂ, G.eval w = G.leadingCoeff * (G.roots.map fun α ↦ w - α).prod := by
    intro w; conv_lhs => rw [(IsAlgClosed.splits G).eq_prod_roots]
    simp [eval_multiset_prod, Multiset.map_map]
  have hroots_le : ∀ α ∈ G.roots, ‖α‖ ≤ 1 := fun α hα ↦ by
    by_contra! hgt; exact hG_ext α hgt ((mem_roots hG0).mp hα)
  obtain ⟨α₀, hα₀, hlt₀⟩ : ∃ α₀ ∈ G.roots, ‖α₀‖ < 1 := by
    by_contra! hall_ge
    have hprod1 : (G.roots.map norm).prod = 1 := Multiset.prod_eq_one fun r hr ↦ by
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hr
      exact le_antisymm (hroots_le α hα) (hall_ge α hα)
    have hev0 := congrArg norm (hfac_eval 0)
    rw [norm_mul, Multiset.norm_prod, Multiset.map_map] at hev0
    simp only [Function.comp_def, zero_sub, norm_neg, hprod1, mul_one] at hev0
    exact hG0_lt.ne hev0
  have heq_norm : ‖G.eval z‖ = ‖(G.conjReverse n).eval z‖ := by
    have heq : G.eval z = u * (G.conjReverse n).eval z := sub_eq_zero.mp (by simpa using hz)
    rw [heq, norm_mul, hu, one_mul]
  by_cases hz0 : z = 0
  · subst hz0
    have hcr0 : ‖(G.conjReverse n).eval 0‖ = ‖G.leadingCoeff‖ := by
      rw [← coeff_zero_eq_eval_zero, coeff_conjReverse, ite_eq_left (Nat.zero_le n), Nat.sub_zero,
        Complex.norm_conj, ← hG_deg, leadingCoeff]
    linarith [heq_norm, hcr0]
  have hcard : G.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hG_deg
  have hG_norm : ‖G.eval z‖ = ‖G.leadingCoeff‖ * (G.roots.map fun α ↦ ‖z - α‖).prod := by
    rw [hfac_eval z, norm_mul, Multiset.norm_prod, Multiset.map_map]; rfl
  have hcr_norm : ‖(G.conjReverse n).eval z‖ =
      ‖G.leadingCoeff‖ * (G.roots.map fun α ↦ ‖1 - starRingEnd ℂ α * z‖).prod := by
    rw [eval_conjReverse_of_ne_zero hdeg_coeff hz0, norm_mul, norm_pow, Complex.norm_conj,
      hfac_eval (starRingEnd ℂ z)⁻¹, norm_mul, ← mul_left_comm ‖G.leadingCoeff‖, ← hcard,
      norm_pow_mul_prod_inv_conj_sub hz0]
  by_contra hne1
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
  · have hstrict := multiset_prod_lt_prod_of_exists_lt (s := G.roots)
      (f := fun α ↦ ‖z - α‖) (g := fun α ↦ ‖1 - starRingEnd ℂ α * z‖)
      (fun _ _ ↦ norm_nonneg _)
      (fun α hα ↦ by
        have htri := norm_sub_norm_le 1 (starRingEnd ℂ α * z)
        rw [norm_one, norm_mul, Complex.norm_conj] at htri
        linarith [mul_le_mul_of_nonneg_right (hroots_le α hα) (norm_nonneg z)])
      (fun α hα ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        nlinarith [norm_sq_sub_one_sub_conj_mul_sq z α,
          (by nlinarith [norm_nonneg z] : ‖z‖ ^ 2 - 1 ≤ 0),
          (by nlinarith [norm_nonneg α, hroots_le α hα] : 0 ≤ 1 - ‖α‖ ^ 2)])
      ⟨α₀, hα₀, (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        nlinarith [norm_sq_sub_one_sub_conj_mul_sq z α₀,
          (by nlinarith [norm_nonneg z] : ‖z‖ ^ 2 - 1 < 0),
          (by nlinarith [norm_nonneg α₀] : 0 < 1 - ‖α₀‖ ^ 2)]⟩
    linarith [mul_lt_mul_of_pos_left hstrict hak_pos, heq_norm, hG_norm, hcr_norm]
  · have hstrict := multiset_prod_lt_prod_of_exists_lt (s := G.roots)
      (f := fun α ↦ ‖1 - starRingEnd ℂ α * z‖) (g := fun α ↦ ‖z - α‖)
      (fun _ _ ↦ norm_nonneg _)
      (fun α hα ↦ by linarith [norm_sub_norm_le z α, hroots_le α hα])
      (fun α hα ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        nlinarith [norm_sq_sub_one_sub_conj_mul_sq z α,
          (by nlinarith [norm_nonneg z] : 0 ≤ ‖z‖ ^ 2 - 1),
          (by nlinarith [norm_nonneg α, hroots_le α hα] : 0 ≤ 1 - ‖α‖ ^ 2)])
      ⟨α₀, hα₀, (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        nlinarith [norm_sq_sub_one_sub_conj_mul_sq z α₀,
          (by nlinarith [norm_nonneg z] : 0 < ‖z‖ ^ 2 - 1),
          (by nlinarith [norm_nonneg α₀] : 0 < 1 - ‖α₀‖ ^ 2)]⟩
    linarith [mul_lt_mul_of_pos_left hstrict hak_pos, heq_norm, hG_norm, hcr_norm]

/-- **Schinzel's (2005) theorem (witness form)**: if `p : ℂ[X]` is a nonzero self-inversive
polynomial and `p.schinzelSum c d ≤ ‖p.leadingCoeff‖` for some `c, d : ℂ` with `‖d‖ = 1`, then
every complex root `z` of `p` satisfies `‖z‖ = 1`. -/
theorem IsSelfInversive.norm_eq_one_of_schinzelSum_le {p : ℂ[X]} (hp : p.IsSelfInversive)
    (hp0 : p ≠ 0) {c d : ℂ} (hd : ‖d‖ = 1) (hdom : p.schinzelSum c d ≤ ‖p.leadingCoeff‖)
    {z : ℂ} (hz : p.IsRoot z) : ‖z‖ = 1 := by
  rcases Nat.eq_zero_or_pos p.natDegree with hk0 | hk
  · exfalso
    have hpC := eq_C_of_natDegree_eq_zero hk0
    have hev := hz.eq_zero; rw [hpC, eval_C] at hev; exact hp0 (by rw [hpC, hev, map_zero])
  · obtain ⟨G, u, c_sym, hu, _, hG0, hG_deg, hG_lc, hG0_lt, hG_ext, _, hF_eq⟩ :=
      exists_schinzel_blaschke_poly hp hd hdom hk
    refine norm_eq_one_of_eval_sub_conjReverse_eq_zero hu hG0 hG_deg (hG_lc.symm ▸ hG0_lt) hG_ext
      (by rw [hF_eq, eval_mul, hz.eq_zero, mul_zero])

/-- **Schinzel's (2005) theorem (infimum form)**: if `p : ℂ[X]` is a nonzero self-inversive
polynomial with `p.schinzelInf ≤ ‖p.leadingCoeff‖`, then every complex root `z` of `p` satisfies
`‖z‖ = 1`. -/
theorem IsSelfInversive.norm_eq_one_of_schinzelInf_le {p : ℂ[X]} (hp : p.IsSelfInversive)
    (hp0 : p ≠ 0) (hdom : p.schinzelInf ≤ ‖p.leadingCoeff‖) {z : ℂ} (hz : p.IsRoot z) :
    ‖z‖ = 1 := by
  obtain ⟨c, d, hd, hmin⟩ := exists_schinzelSum_eq_schinzelInf p
  exact hp.norm_eq_one_of_schinzelSum_le hp0 hd (hmin.trans_le hdom) hz

private lemma half_lt_re_div_sub_of_norm_eq_one_of_norm_lt_one {z₀ α : ℂ} (hz₀ : ‖z₀‖ = 1)
    (hα : ‖α‖ < 1) : (1 : ℝ) / 2 < (z₀ / (z₀ - α)).re := by
  have hzα : z₀ - α ≠ 0 := sub_ne_zero.mpr fun heq ↦ by linarith [heq ▸ hz₀]
  set q : ℂ := z₀ / (z₀ - α)
  have hre_id := congrArg Complex.re (show (2 * q - 1) * (Complex.normSq (z₀ - α) : ℂ) =
      (z₀ + α) * starRingEnd ℂ (z₀ - α) by
    rw [← Complex.mul_conj (z₀ - α), ← mul_assoc,
      show (2 * q - 1) * (z₀ - α) = z₀ + α by dsimp only [q]; field_simp [hzα]; ring])
  have hrhs : ((z₀ + α) * starRingEnd ℂ (z₀ - α)).re = 1 - ‖α‖ ^ 2 := by
    have hnsq : ((z₀ + α) * starRingEnd ℂ (z₀ - α)).re =
        Complex.normSq z₀ - Complex.normSq α := by
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
    rw [hnsq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz₀, one_pow]
  have hlhs : ((2 * q - 1) * (Complex.normSq (z₀ - α) : ℂ)).re =
      (2 * q.re - 1) * Complex.normSq (z₀ - α) := by simp [Complex.mul_re, Complex.sub_re]
  rw [hlhs, hrhs] at hre_id
  have h2q : 0 < 2 * q.re - 1 := pos_of_mul_pos_left
    (hre_id.symm ▸ by nlinarith [norm_nonneg α]) (Complex.normSq_pos.mpr hzα).le
  linarith

/-- **Schinzel's strict dominance separability theorem (witness form)**: if `p : ℂ[X]` is a nonzero
self-inversive polynomial and `p.schinzelSum c d < ‖p.leadingCoeff‖` for some `c, d : ℂ` with
`‖d‖ = 1`, then `p` is separable. -/
theorem IsSelfInversive.separable_of_schinzelSum_lt {p : ℂ[X]} (hp : p.IsSelfInversive)
    (hp0 : p ≠ 0) {c d : ℂ} (hd : ‖d‖ = 1) (hdom : p.schinzelSum c d < ‖p.leadingCoeff‖) :
    p.Separable := by
  rcases Nat.eq_zero_or_pos p.natDegree with hk0 | hk
  · rw [eq_C_of_natDegree_eq_zero hk0, separable_C]; exact (hp.coeff_zero_ne_zero hp0).isUnit
  · obtain ⟨G, u, c_sym, hu, hc_sym_ne, hG0, hG_deg, hG_lc, hG0_lt, hG_ext, hG_strict, hF_eq⟩ :=
      exists_schinzel_blaschke_poly hp hd hdom.le hk
    set n := p.natDegree + 1
    let F : ℂ[X] := G - C u * G.conjReverse n
    have hF0 : F ≠ 0 := by
      change G - C u * G.conjReverse (p.natDegree + 1) ≠ 0; rw [hF_eq]
      exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc_sym_ne) (X_sub_C_ne_zero d)) hp0
    have hF_sep : F.Separable := by
      refine separable_complex_of_no_double_root hF0 ?_
      rintro z₀ ⟨hz₀_root, hz₀_deriv⟩
      have hz₀_norm : ‖z₀‖ = 1 :=
        norm_eq_one_of_eval_sub_conjReverse_eq_zero hu hG0 hG_deg (hG_lc.symm ▸ hG0_lt) hG_ext
          hz₀_root
      have hGz₀ : G.eval z₀ ≠ 0 := hG_strict hdom z₀ hz₀_norm.ge
      have hdeg_coeff : ∀ j > n, G.coeff j = 0 := fun _ hj ↦
        coeff_eq_zero_of_natDegree_lt (hG_deg ▸ hj)
      have hev_eq : G.eval z₀ = u * (G.conjReverse n).eval z₀ :=
        sub_eq_zero.mp (by simpa [F] using hz₀_root)
      have hder_eq : G.derivative.eval z₀ = u * (G.conjReverse n).derivative.eval z₀ :=
        sub_eq_zero.mp (by simpa [F] using hz₀_deriv)
      obtain ⟨W, hW_def⟩ : ∃ W : ℂ, W = z₀ * (G.derivative.eval z₀ / G.eval z₀) := ⟨_, rfl⟩
      have hGW : G.eval z₀ * W = z₀ * G.derivative.eval z₀ := by rw [hW_def]; field_simp [hGz₀]
      have hcr_ev : u * z₀ ^ n * starRingEnd ℂ (G.eval z₀) = G.eval z₀ := by
        rw [mul_assoc, ← eval_conjReverse_of_norm_eq_one hdeg_coeff hz₀_norm, hev_eq]
      have hduality := congrArg (u * ·)
        (mul_eval_derivative_conjReverse_of_norm_eq_one hdeg_coeff hz₀_norm)
      have hW_sum : W + starRingEnd ℂ W = (n : ℂ) := by
        have hrel : G.eval z₀ * (W + starRingEnd ℂ W - (n : ℂ)) = 0 := by
          calc G.eval z₀ * (W + starRingEnd ℂ W - (n : ℂ))
              = G.eval z₀ * W + (u * z₀ ^ n * starRingEnd ℂ (G.eval z₀)) * starRingEnd ℂ W -
                  (n : ℂ) * G.eval z₀ := by rw [hcr_ev]; ring
            _ = z₀ * G.derivative.eval z₀ + u * z₀ ^ n * starRingEnd ℂ (G.eval z₀ * W) -
                  (n : ℂ) * (u * (G.conjReverse n).eval z₀) := by rw [map_mul, hGW, hev_eq]; ring
            _ = u * (z₀ * (G.conjReverse n).derivative.eval z₀) -
                  u * ((n : ℂ) * (G.conjReverse n).eval z₀ -
                    z₀ ^ n * starRingEnd ℂ (z₀ * G.derivative.eval z₀)) := by
                rw [hGW, hder_eq]; ring
            _ = 0 := sub_eq_zero.mpr hduality
        exact sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left hGz₀)
      have h2re_eq : 2 * W.re = (n : ℝ) := by
        simpa [Complex.add_re, Complex.conj_re, two_mul] using congrArg Complex.re hW_sum
      have hW_roots : W = (G.roots.map fun α ↦ z₀ / (z₀ - α)).sum := by
        rw [hW_def, (IsAlgClosed.splits G).eval_derivative_div_eval_of_ne_zero hGz₀,
          ← Multiset.sum_map_mul_left]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ _ ↦ by ring)
      have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s ↦ by
        induction s using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]
      have hterm_gt : ∀ α ∈ G.roots, (1 : ℝ) / 2 < (z₀ / (z₀ - α)).re := fun α hα ↦
        half_lt_re_div_sub_of_norm_eq_one_of_norm_lt_one hz₀_norm
          (by by_contra! hge; exact hG_strict hdom α hge ((mem_roots hG0).mp hα))
      have hcard_n : G.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hG_deg
      have hn_pos : 0 < G.roots.card := by rw [hcard_n]; exact Nat.succ_pos _
      obtain ⟨α₁, hα₁⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hn_pos)
      obtain ⟨t, hroots_cons⟩ := Multiset.exists_cons_of_mem hα₁
      have hsum_gt : (n : ℝ) * (1 / 2) < W.re := by
        rw [← hcard_n, hW_roots, hre_sum, Multiset.map_map, Function.comp_def]
        rw [hroots_cons] at hterm_gt ⊢
        simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
          Multiset.sum_cons]
        have h1 := hterm_gt α₁ (Multiset.mem_cons_self α₁ t)
        have h2 : (t.card : ℝ) * (1 / 2) ≤ (t.map fun α ↦ (z₀ / (z₀ - α)).re).sum := by
          simpa using Multiset.sum_map_le_sum_map (fun _ : ℂ ↦ (1 : ℝ) / 2)
            (fun α ↦ (z₀ / (z₀ - α)).re) fun α hα ↦
              (hterm_gt α (Multiset.mem_cons_of_mem hα)).le
        linarith
      linarith
    exact hF_sep.of_dvd ⟨C c_sym * (X - C d), by simpa [F, mul_comm] using hF_eq⟩

/-- **Schinzel's strict dominance theorem (witness form, root simplicity)**. -/
theorem IsSelfInversive.norm_eq_one_and_rootMultiplicity_eq_one_of_schinzelSum_lt {p : ℂ[X]}
    (hp : p.IsSelfInversive) (hp0 : p ≠ 0) {c d : ℂ} (hd : ‖d‖ = 1)
    (hdom : p.schinzelSum c d < ‖p.leadingCoeff‖) {z : ℂ} (hz : p.IsRoot z) :
    ‖z‖ = 1 ∧ p.rootMultiplicity z = 1 :=
  ⟨hp.norm_eq_one_of_schinzelSum_le hp0 hd hdom.le hz,
    le_antisymm
      (rootMultiplicity_le_one_of_separable (hp.separable_of_schinzelSum_lt hp0 hd hdom) z)
      ((rootMultiplicity_pos hp0).mpr hz)⟩

/-- **Schinzel's strict dominance separability theorem (infimum form)**. -/
theorem IsSelfInversive.separable_of_schinzelInf_lt {p : ℂ[X]} (hp : p.IsSelfInversive)
    (hp0 : p ≠ 0) (hdom : p.schinzelInf < ‖p.leadingCoeff‖) : p.Separable := by
  obtain ⟨c, d, hd, hmin⟩ := exists_schinzelSum_eq_schinzelInf p
  exact hp.separable_of_schinzelSum_lt hp0 hd (hmin.trans_lt hdom)

/-- **Schinzel's strict dominance theorem (infimum form, root simplicity)**. -/
theorem IsSelfInversive.norm_eq_one_and_rootMultiplicity_eq_one_of_schinzelInf_lt {p : ℂ[X]}
    (hp : p.IsSelfInversive) (hp0 : p ≠ 0) (hdom : p.schinzelInf < ‖p.leadingCoeff‖) {z : ℂ}
    (hz : p.IsRoot z) : ‖z‖ = 1 ∧ p.rootMultiplicity z = 1 := by
  obtain ⟨c, d, hd, hmin⟩ := exists_schinzelSum_eq_schinzelInf p
  exact hp.norm_eq_one_and_rootMultiplicity_eq_one_of_schinzelSum_lt hp0 hd (hmin.trans_lt hdom) hz

end SchinzelDominance

section Lakatos

private lemma schinzelSum_map_real_one_one (p : ℝ[X]) :
    (p.map (algebraMap ℝ ℂ)).schinzelSum 1 1 =
      ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i - p.leadingCoeff| := by
  rw [schinzelSum_def, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p,
    leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective p]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_mul, one_pow, one_mul, coeff_map]
  change ‖((p.coeff i : ℂ) - (p.leadingCoeff : ℂ))‖ = |p.coeff i - p.leadingCoeff|
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_leadingCoeff_map_real (p : ℝ[X]) :
    ‖(p.map (algebraMap ℝ ℂ)).leadingCoeff‖ = |p.leadingCoeff| := by
  rw [leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective p]
  exact (Complex.norm_real p.leadingCoeff).trans (Real.norm_eq_abs _)

/-- **Lakatos's (2002) theorem**: if `p : ℝ[X]` is a nonzero self-reciprocal polynomial satisfying
$\sum_{i=0}^{\deg p} |a_i - a_{\deg p}| \le |a_{\deg p}|$, then every complex root `z` of `p` lies
on the unit circle (`‖z‖ = 1`). -/
theorem IsSelfReciprocal.norm_eq_one_of_lakatos {p : ℝ[X]} (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0)
    (hdom : ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i - p.leadingCoeff| ≤
      |p.leadingCoeff|)
    {z : ℂ} (hz : p.aeval z = 0) : ‖z‖ = 1 :=
  hp.isSelfInversive_map_real.norm_eq_one_of_schinzelSum_le (Polynomial.map_ne_zero hp0) norm_one
    (by rwa [schinzelSum_map_real_one_one, norm_leadingCoeff_map_real])
    (by rwa [IsRoot.def, eval_map_algebraMap])

/-- **Lakatos's strict dominance separability theorem**. -/
theorem IsSelfReciprocal.separable_of_lakatos_lt {p : ℝ[X]} (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0)
    (hdom : ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i - p.leadingCoeff| <
      |p.leadingCoeff|) : p.Separable :=
  (separable_map (algebraMap ℝ ℂ)).mp <|
    hp.isSelfInversive_map_real.separable_of_schinzelSum_lt (Polynomial.map_ne_zero hp0) norm_one
      (by rwa [schinzelSum_map_real_one_one, norm_leadingCoeff_map_real])

/-- **Lakatos's strict dominance theorem (root simplicity)**. -/
theorem IsSelfReciprocal.norm_eq_one_and_rootMultiplicity_eq_one_of_lakatos_lt {p : ℝ[X]}
    (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0)
    (hdom : ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i - p.leadingCoeff| <
      |p.leadingCoeff|)
    {z : ℂ} (hz : p.aeval z = 0) :
    ‖z‖ = 1 ∧ (p.map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 :=
  hp.isSelfInversive_map_real.norm_eq_one_and_rootMultiplicity_eq_one_of_schinzelSum_lt
    (Polynomial.map_ne_zero hp0) norm_one
    (by rwa [schinzelSum_map_real_one_one, norm_leadingCoeff_map_real])
    (by rwa [IsRoot.def, eval_map_algebraMap])

end Lakatos

section TrigTotalVariation

private lemma sum_Icc_sub_pred (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (a (j - 1) - a j) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]; simp

/-- Exact total-variation identity for a symmetric profile decreasing on its first half:
$\sum_{j=1}^m |a_j - a_{j-1}| = 2 (a_0 - a_{\lfloor m/2 \rfloor})$. -/
theorem sum_Icc_abs_sub_eq_two_mul_sub_of_antitone_half {m : ℕ} {a : ℕ → ℝ}
    (hsym : ∀ j ≤ m, a (m - j) = a j)
    (hanti : ∀ j, 1 ≤ j → j ≤ m / 2 → a j ≤ a (j - 1)) :
    ∑ j ∈ Finset.Icc 1 m, |a j - a (j - 1)| = 2 * (a 0 - a (m / 2)) := by
  set h := m / 2
  have h_lower : ∑ j ∈ Finset.Icc 1 h, |a j - a (j - 1)| = a 0 - a h := by
    have hcongr : ∀ j ∈ Finset.Icc 1 h, |a j - a (j - 1)| = a (j - 1) - a j := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [abs_of_nonpos (sub_nonpos.mpr (hanti j hj.1 hj.2)), neg_sub]
    rw [Finset.sum_congr rfl hcongr, sum_Icc_sub_pred]
  have h_upper : ∑ j ∈ Finset.Icc (m - h + 1) m, |a j - a (j - 1)| = a 0 - a h := by
    rw [← h_lower]
    refine Finset.sum_bij (fun j _ ↦ m + 1 - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨m + 1 - k, by rw [Finset.mem_Icc] at hk ⊢; omega,
        by rw [Finset.mem_Icc] at hk; omega⟩) fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [← hsym j hj.2, ← hsym (j - 1) (by omega), show m + 1 - j - 1 = m - j by omega,
      show m - (j - 1) = m + 1 - j by omega, abs_sub_comm]
  rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
  · have hkh : h = k := by dsimp [h]; omega
    rw [show m - h = h by omega] at h_upper
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) m) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by rw [Finset.mem_Icc] at hx₁ hx₂; omega
    have hunion : Finset.Icc 1 h ∪ Finset.Icc (h + 1) m = Finset.Icc 1 m := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj, h_lower, h_upper]; ring
  · have hkh : h = k := by dsimp [h]; omega
    have hmid_zero : |a (h + 1) - a (h + 1 - 1)| = 0 := by
      have hs := hsym (h + 1) (by omega)
      rw [show m - (h + 1) = h by omega] at hs
      rw [Nat.add_sub_cancel, ← hs, sub_self, abs_zero]
    have hdisj1 : Disjoint (Finset.Icc 1 h) {h + 1} := by simp
    have hunion1 : Finset.Icc 1 h ∪ {h + 1} = Finset.Icc 1 (h + 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 (h + 1)) (Finset.Icc (h + 2) m) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by rw [Finset.mem_Icc] at hx₁ hx₂; omega
    have hunion2 : Finset.Icc 1 (h + 1) ∪ Finset.Icc (h + 2) m = Finset.Icc 1 m := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion2, Finset.sum_union hdisj2, ← hunion1, Finset.sum_union hdisj1,
      Finset.sum_singleton, hmid_zero, add_zero, h_lower,
      show h + 2 = m - h + 1 by omega, h_upper]; ring

/-- **U-shaped symmetric total-variation bound**: if `a (m - j) = a j` (`j ≤ m`), `0 < a (m / 2)`,
and `a j ≤ a (j - 1)` (`1 ≤ j ≤ m / 2`), then $\sum_{j=1}^m |a_j - a_{j-1}| < 2 a_0$. -/
theorem sum_Icc_abs_sub_lt_two_mul_of_antitone_half {m : ℕ} {a : ℕ → ℝ}
    (hsym : ∀ j ≤ m, a (m - j) = a j) (hmid : 0 < a (m / 2))
    (hanti : ∀ j, 1 ≤ j → j ≤ m / 2 → a j ≤ a (j - 1)) :
    ∑ j ∈ Finset.Icc 1 m, |a j - a (j - 1)| < 2 * a 0 := by
  linarith [sum_Icc_abs_sub_eq_two_mul_sub_of_antitone_half hsym hanti]

private lemma sum_range_mul_sub_succ (a s : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), a j * (s j - s (j + 1)) =
      a 0 * s 0 - a m * s (m + 1) + ∑ j ∈ Finset.Icc 1 m, (a j - a (j - 1)) * s j := by
  induction m with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    simp only [Nat.add_sub_cancel]; ring

private lemma coeff_sum_sym_poly (m : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (m - j) : ℝ[X]).coeff k =
      if k ≤ m then a (m - k) else 0 := by
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ m
  · rw [Finset.sum_eq_single (m - k)]
    · rw [ite_eq_left (by omega), ite_eq_left hk]
    · intro j hj _; rw [Finset.mem_range] at hj; exact ite_eq_right (by omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hk, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)

private lemma eq_of_exp_mul_I_eq {x y : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * Real.pi)
    (hy0 : 0 ≤ y) (hy2 : y < 2 * Real.pi)
    (heq : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I)) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : x = y + (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.ext_iff, mul_assoc] using congrArg Complex.im hn
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [(by exact_mod_cast Int.le_sub_one_of_lt hlt : (n : ℝ) ≤ -1), Real.pi_pos]
    · nlinarith [(by exact_mod_cast hgt : (1 : ℝ) ≤ n), Real.pi_pos]
  subst hn0; simpa using him

private lemma trig_cos_sum_identities {m : ℕ} {a : ℕ → ℝ} (hsym : ∀ j ≤ m, a (m - j) = a j)
    (θ : ℝ) :
    let q : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (m - j)
    let F : ℝ := ∑ j ∈ Finset.range (m + 1), a j * Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ / 2)
    Complex.exp (-((m : ℂ) * (θ : ℂ) / 2) * Complex.I) *
        q.aeval (Complex.exp ((θ : ℂ) * Complex.I)) = (F : ℂ) ∧
      2 * Real.sin (θ / 2) * F =
        2 * a 0 * Real.sin (((m : ℝ) + 1) * θ / 2) +
          ∑ j ∈ Finset.Icc 1 m,
            (a j - a (j - 1)) * Real.sin (((m : ℝ) + 1 - 2 * (j : ℝ)) * θ / 2) := by
  dsimp only
  let S : ℂ := ∑ j ∈ Finset.range (m + 1),
    (a j : ℂ) * Complex.exp (((((m : ℝ) - 2 * (j : ℝ)) * θ / 2 : ℝ) : ℂ) * Complex.I)
  refine ⟨?_, ?_⟩
  · have h1 : Complex.exp (-((m : ℂ) * (θ : ℂ) / 2) * Complex.I) *
        (∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (m - j) : ℝ[X]).aeval
          (Complex.exp ((θ : ℂ) * Complex.I)) = S := by
      dsimp only [S]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_mul, aeval_C, map_pow, aeval_X]
      change Complex.exp (-((m : ℂ) * (θ : ℂ) / 2) * Complex.I) *
        ((a j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (m - j)) = _
      rw [← Complex.exp_natCast_mul]
      calc Complex.exp (-((m : ℂ) * (θ : ℂ) / 2) * Complex.I) *
              ((a j : ℂ) * Complex.exp ((↑(m - j) : ℂ) * ((θ : ℂ) * Complex.I)))
          = (a j : ℂ) * (Complex.exp (-((m : ℂ) * (θ : ℂ) / 2) * Complex.I) *
              Complex.exp ((↑(m - j) : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; rw [Nat.cast_sub hjm]; push_cast; ring
    have hS_refl : S = ∑ j ∈ Finset.range (m + 1),
        (a j : ℂ) * Complex.exp (-((((m : ℝ) - 2 * (j : ℝ)) * θ / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [S]
      conv_lhs => rw [← Finset.sum_range_reflect
        (fun j ↦ (a j : ℂ) *
          Complex.exp (((((m : ℝ) - 2 * (j : ℝ)) * θ / 2 : ℝ) : ℂ) * Complex.I)) (m + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hsym j hjm]
      congr 2; rw [Nat.cast_sub hjm]; push_cast; ring
    have h2S : 2 * S = 2 * ((∑ j ∈ Finset.range (m + 1),
        a j * Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ / 2) : ℝ) : ℂ) := by
      have hsum : S + S = ∑ j ∈ Finset.range (m + 1), (a j : ℂ) *
          (Complex.exp (((((m : ℝ) - 2 * (j : ℝ)) * θ / 2 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-((((m : ℝ) - 2 * (j : ℝ)) * θ / 2 : ℝ) : ℂ) * Complex.I)) := by
        conv_lhs => rhs; rw [hS_refl]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm
      have hcos : ∀ φ : ℝ, Complex.exp ((φ : ℂ) * Complex.I) +
          Complex.exp (-(φ : ℂ) * Complex.I) = 2 * (Real.cos φ : ℂ) := fun φ ↦ by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          Complex.ofReal_cos]; ring
      rw [two_mul, hsum, Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hcos, Complex.ofReal_mul]; ring
    exact h1.trans (mul_left_cancel₀ (two_ne_zero' ℂ) h2S)
  · let s : ℕ → ℝ := fun j ↦ Real.sin (((m : ℝ) + 1 - 2 * (j : ℝ)) * θ / 2)
    have htrig : ∀ j : ℕ, 2 * Real.sin (θ / 2) * Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ / 2) =
        s j - s (j + 1) := fun j ↦ by
      dsimp only [s]
      rw [show ((m : ℝ) + 1 - 2 * (j : ℝ)) * θ / 2 =
            ((m : ℝ) - 2 * (j : ℝ)) * θ / 2 + θ / 2 by ring,
        show ((m : ℝ) + 1 - 2 * ((j + 1 : ℕ) : ℝ)) * θ / 2 =
            ((m : ℝ) - 2 * (j : ℝ)) * θ / 2 - θ / 2 by push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ by rw [← mul_left_comm (a j), htrig],
      sum_range_mul_sub_succ]
    have hs0 : s 0 = Real.sin (((m : ℝ) + 1) * θ / 2) := by simp [s]
    have hsm1 : s (m + 1) = -Real.sin (((m : ℝ) + 1) * θ / 2) := by
      dsimp only [s]
      rw [show ((m : ℝ) + 1 - 2 * ((m + 1 : ℕ) : ℝ)) * θ / 2 =
          -(((m : ℝ) + 1) * θ / 2) by push_cast; ring, Real.sin_neg]
    rw [hs0, hsm1, show a m = a 0 by simpa using hsym 0 (Nat.zero_le m)]; ring

/-- **Trigonometric total-variation unit-circle root simplicity criterion**: for a symmetric
coefficient sequence `a : ℕ → ℝ` (`a (m - j) = a j` for `j ≤ m`) with `0 < a 0` and
$\sum_{j=1}^m |a_j - a_{j-1}| < 2 a_0$, $q(X) = \sum_{j=0}^m a_j X^{m-j} \in \mathbb{R}[X]$ is
nonzero, self-reciprocal of exact degree `m`, and separable, and every complex root `w` of `q`
satisfies `‖w‖ = 1`, `w ≠ 1`, and multiplicity `1` in `q.map (algebraMap ℝ ℂ)`. -/
theorem trig_variation_unit_circle_roots_simple {m : ℕ} {a : ℕ → ℝ}
    (hsym : ∀ j ≤ m, a (m - j) = a j) (ha0 : 0 < a 0)
    (htv : ∑ j ∈ Finset.Icc 1 m, |a j - a (j - 1)| < 2 * a 0) :
    let q : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (m - j)
    q ≠ 0 ∧ q.natDegree = m ∧ q.IsSelfReciprocal ∧ q.Separable ∧
      ∀ w : ℂ, q.aeval w = 0 →
        ‖w‖ = 1 ∧ w ≠ 1 ∧ (q.map (algebraMap ℝ ℂ)).rootMultiplicity w = 1 := by
  classical
  dsimp only
  set q : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (m - j)
  have hqm : q.coeff m = a 0 := by rw [coeff_sum_sym_poly, ite_eq_left le_rfl, Nat.sub_self]
  have hq0 : q ≠ 0 := fun h0 ↦ ha0.ne' (by simpa [h0] using hqm.symm)
  have hq_deg : q.natDegree = m := le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_sum_sym_poly, ite_eq_right (by omega)])
    (le_natDegree_of_ne_zero (hqm ▸ ha0.ne'))
  have hq_sr : q.IsSelfReciprocal := by
    rw [isSelfReciprocal_iff_coeff, hq_deg]; intro k hk
    rw [coeff_sum_sym_poly, coeff_sum_sym_poly, ite_eq_left hk, ite_eq_left (Nat.sub_le m k),
      show m - (m - k) = k by omega, hsym k hk]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hqC : q = C (a 0) := by simp [q]
    refine ⟨hq0, hq_deg, hq_sr, by rw [hqC, separable_C]; exact ha0.ne'.isUnit, fun w hw ↦ ?_⟩
    exact absurd (by simpa [hqC] using hw : (a 0 : ℂ) = 0) (Complex.ofReal_ne_zero.mpr ha0.ne')
  · set Q : ℂ[X] := q.map (algebraMap ℝ ℂ)
    have hQ0 : Q ≠ 0 := Polynomial.map_ne_zero hq0
    have hQ_deg : Q.natDegree = m :=
      (natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective q).trans hq_deg
    let F : ℝ → ℝ := fun θ ↦
      ∑ j ∈ Finset.range (m + 1), a j * Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ / 2)
    have hF_cont : Continuous F := by dsimp only [F]; fun_prop
    let θ : ℕ → ℝ := fun r ↦ (2 * (r : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hθ_pos : ∀ r : ℕ, 0 < θ r := fun _ ↦ by dsimp only [θ]; positivity
    have hθ_lt : ∀ r ≤ m, θ r < 2 * Real.pi := fun r hr ↦ by
      dsimp only [θ]; rw [div_lt_iff₀ hm1_pos]
      nlinarith [Real.pi_pos, (Nat.cast_le.mpr hr : (r : ℝ) ≤ m)]
    have hθ_strictMono : StrictMono θ := fun r₁ r₂ hlt ↦ by
      dsimp only [θ]; have hr_lt : (r₁ : ℝ) < r₂ := Nat.cast_lt.mpr hlt
      exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hm1_pos
    have hsign_pos : ∀ r ≤ m, 0 < (-1 : ℝ) ^ r * F (θ r) := fun r hr ↦ by
      have hsin_half : 0 < Real.sin (θ r / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (half_pos (hθ_pos r)) (by linarith [hθ_lt r hr])
      have hsin_main : Real.sin (((m : ℝ) + 1) * θ r / 2) = (-1 : ℝ) ^ r := by
        rw [show ((m : ℝ) + 1) * θ r / 2 = (r : ℝ) * Real.pi + Real.pi / 2 by
          dsimp only [θ]; field_simp [hm1_pos.ne'],
          Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, mul_one, zero_add,
          Real.cos_nat_mul_pi]
      have htel := congrArg ((-1 : ℝ) ^ r * ·) (trig_cos_sum_identities hsym (θ r)).2
      rw [hsin_main] at htel
      have hsq1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
      have hrem_abs : |(-1 : ℝ) ^ r * ∑ j ∈ Finset.Icc 1 m,
          (a j - a (j - 1)) * Real.sin (((m : ℝ) + 1 - 2 * (j : ℝ)) * θ r / 2)| < 2 * a 0 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ htv)
        exact Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have hrew : 2 * Real.sin (θ r / 2) * ((-1 : ℝ) ^ r * F (θ r)) =
          2 * a 0 + (-1 : ℝ) ^ r * ∑ j ∈ Finset.Icc 1 m,
            (a j - a (j - 1)) * Real.sin (((m : ℝ) + 1 - 2 * (j : ℝ)) * θ r / 2) := by
        calc 2 * Real.sin (θ r / 2) * ((-1 : ℝ) ^ r * F (θ r))
            = (-1 : ℝ) ^ r * (2 * Real.sin (θ r / 2) * F (θ r)) := by ring
          _ = 2 * a 0 * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) + (-1 : ℝ) ^ r * ∑ j ∈ Finset.Icc 1 m,
                (a j - a (j - 1)) * Real.sin (((m : ℝ) + 1 - 2 * (j : ℝ)) * θ r / 2) := by
              rw [htel]; ring
          _ = _ := by rw [hsq1]; ring
      have hmul_pos : 0 < (2 * Real.sin (θ r / 2)) * ((-1 : ℝ) ^ r * F (θ r)) := by
        rw [hrew]; linarith [(abs_lt.mp hrem_abs).1]
      exact pos_of_mul_pos_right hmul_pos (by positivity)
    have hex_ψ : ∀ r : Fin m, ∃ ψ : ℝ, θ r.val < ψ ∧ ψ < θ (r.val + 1) ∧ F ψ = 0 := fun r ↦ by
      let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (r.val + 1) * F t
      have hg_left : g (θ r.val) < 0 := by
        dsimp only [g]; rw [pow_succ', neg_one_mul, neg_mul]
        exact neg_lt_zero.mpr (hsign_pos r.val (Nat.le_of_lt r.isLt))
      have hg_right : 0 < g (θ (r.val + 1)) := hsign_pos (r.val + 1) (Nat.succ_le_of_lt r.isLt)
      obtain ⟨ψ, hψ_mem, hψ0⟩ := intermediate_value_Icc
        (hθ_strictMono (Nat.lt_succ_self r.val)).le (continuous_const.mul hF_cont).continuousOn
        ⟨hg_left.le, hg_right.le⟩
      exact ⟨ψ, lt_of_le_of_ne hψ_mem.1 (fun heq ↦ hg_left.ne (heq.symm ▸ hψ0)),
        lt_of_le_of_ne hψ_mem.2 (fun heq ↦ hg_right.ne' (heq ▸ hψ0)),
        (mul_eq_zero.mp hψ0).resolve_left (pow_ne_zero _ (by norm_num))⟩
    choose ψ hψ_gt hψ_lt hψ_zero using hex_ψ
    have hψ_pos : ∀ r : Fin m, 0 < ψ r := fun r ↦ (hθ_pos r.val).trans (hψ_gt r)
    have hψ_lt2 : ∀ r : Fin m, ψ r < 2 * Real.pi := fun r ↦
      (hψ_lt r).trans (hθ_lt (r.val + 1) (Nat.succ_le_of_lt r.isLt))
    have hψ_mono : StrictMono ψ := fun r₁ r₂ hlt ↦
      ((hψ_lt r₁).trans_le (hθ_strictMono.monotone (Nat.succ_le_of_lt hlt))).trans (hψ_gt r₂)
    let w : Fin m → ℂ := fun r ↦ Complex.exp ((ψ r : ℂ) * Complex.I)
    have hw_inj : Function.Injective w := fun r₁ r₂ heq ↦ hψ_mono.injective
      (eq_of_exp_mul_I_eq (hψ_pos r₁).le (hψ_lt2 r₁) (hψ_pos r₂).le (hψ_lt2 r₂) heq)
    have hw_ne_one : ∀ r : Fin m, w r ≠ 1 := fun r h1 ↦ (hψ_pos r).ne' <|
      eq_of_exp_mul_I_eq (hψ_pos r).le (hψ_lt2 r) le_rfl (by positivity) (by simpa using h1)
    have hw_root : ∀ r : Fin m, Q.IsRoot (w r) := fun r ↦ by
      rw [IsRoot.def, eval_map_algebraMap]
      have hev := (trig_cos_sum_identities hsym (ψ r)).1
      change Complex.exp _ * q.aeval (w r) = (F (ψ r) : ℂ) at hev
      rw [hψ_zero r, Complex.ofReal_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left (Complex.exp_ne_zero _)
    let S : Finset ℂ := Finset.univ.image w
    have hS_card : S.card = m := by rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
    have hS_le_roots : S.val ≤ Q.roots := Multiset.le_iff_count.mpr fun z ↦ by
      by_cases hz : z ∈ S
      · rw [Multiset.count_eq_one_of_mem S.nodup hz, count_roots]
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        exact (rootMultiplicity_pos hQ0).mpr (hw_root r)
      · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
    have hQ_roots_eq : Q.roots = S.val := by
      obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.mp hS_le_roots
      have hcard_le : Q.roots.card ≤ m := (card_roots' Q).trans_eq hQ_deg
      rw [hT, Multiset.card_add] at hcard_le; change S.card + T.card ≤ m at hcard_le
      rw [hT, Multiset.card_eq_zero.mp (by omega : T.card = 0), add_zero]
    have hQ_sep : Q.Separable :=
      (nodup_roots_iff_of_splits hQ0 (IsAlgClosed.splits Q)).mp (hQ_roots_eq ▸ S.nodup)
    refine ⟨hq0, hq_deg, hq_sr, (separable_map (algebraMap ℝ ℂ)).mp hQ_sep, fun z hz ↦ ?_⟩
    have hzS : z ∈ S := by
      change z ∈ S.val; rw [← hQ_roots_eq, mem_roots hQ0, IsRoot.def, eval_map_algebraMap]; exact hz
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hzS
    exact ⟨Complex.norm_exp_ofReal_mul_I (ψ r), hw_ne_one r, by
      rw [← count_roots, hQ_roots_eq, Multiset.count_eq_one_of_mem S.nodup hzS]⟩

/-- **Even-power total-variation unit-circle root simplicity corollary**: under the hypotheses of
`Polynomial.trig_variation_unit_circle_roots_simple`, the even-power polynomial
$H(X) = \sum_{j=0}^m a_j X^{2(m-j)} = q(X^2) \in \mathbb{R}[X]$ is nonzero of exact degree
`2 * m`, has separable complexification, has no real roots, and every complex root `z` of `H`
satisfies `z.im ≠ 0`, `‖z‖ = 1`, and multiplicity `1` in `H.map (algebraMap ℝ ℂ)`. -/
theorem trig_variation_even_poly_roots_nonreal_unit_circle_simple {m : ℕ} {a : ℕ → ℝ}
    (hsym : ∀ j ≤ m, a (m - j) = a j) (ha0 : 0 < a 0)
    (htv : ∑ j ∈ Finset.Icc 1 m, |a j - a (j - 1)| < 2 * a 0) :
    let H : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (2 * (m - j))
    H ≠ 0 ∧ H.natDegree = 2 * m ∧ (H.map (algebraMap ℝ ℂ)).Separable ∧
      (∀ x : ℝ, ¬ H.IsRoot x) ∧
      ∀ z : ℂ, H.aeval z = 0 →
        z.im ≠ 0 ∧ ‖z‖ = 1 ∧ (H.map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 := by
  dsimp only
  obtain ⟨hq0, hq_deg, _, hq_sep, hq_roots⟩ := trig_variation_unit_circle_roots_simple hsym ha0 htv
  set q : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (m - j)
  set H : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (a j) * X ^ (2 * (m - j))
  have hH_comp : H = q.comp (X ^ 2) := by
    dsimp only [H, q]; rw [sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
  have hH_deg : H.natDegree = 2 * m := by
    rw [hH_comp, natDegree_comp, hq_deg, natDegree_X_pow, mul_comm]
  have hH0 : H ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show H = C (a 0) by simp [H]]; exact C_ne_zero.mpr ha0.ne'
    · intro h0; rw [h0, natDegree_zero] at hH_deg; omega
  have hH_aeval : ∀ z : ℂ, H.aeval z = q.aeval (z ^ 2) := fun z ↦ by
    rw [hH_comp, aeval_comp, map_pow, aeval_X]
  have hz_props : ∀ z : ℂ, H.aeval z = 0 → z.im ≠ 0 ∧ ‖z‖ = 1 := fun z hz ↦ by
    obtain ⟨hnorm_sq, hne1, _⟩ := hq_roots (z ^ 2) ((hH_aeval z).symm.trans hz)
    have hz_norm : ‖z‖ = 1 := by rw [norm_pow] at hnorm_sq; nlinarith [norm_nonneg z]
    refine ⟨fun him0 ↦ hne1 ?_, hz_norm⟩
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
    have habs : |z.re| = 1 := by
      have hn := hz_norm; rwa [hz_eq, Complex.norm_real, Real.norm_eq_abs] at hn
    rw [hz_eq, ← Complex.ofReal_pow, ← sq_abs, habs, one_pow, Complex.ofReal_one]
  have hno_real : ∀ x : ℝ, ¬ H.IsRoot x := fun x hx ↦ by
    have haev : H.aeval (x : ℂ) = 0 := by
      change H.aeval (algebraMap ℝ ℂ x) = 0
      rw [aeval_algebraMap_apply, coe_aeval_eq_eval, hx.eq_zero, map_zero]
    exact (hz_props (x : ℂ) haev).1 (Complex.ofReal_im x)
  set HC : ℂ[X] := H.map (algebraMap ℝ ℂ)
  set QC : ℂ[X] := q.map (algebraMap ℝ ℂ)
  have hHC0 : HC ≠ 0 := Polynomial.map_ne_zero hH0
  have hQC0 : QC ≠ 0 := Polynomial.map_ne_zero hq0
  have hHC_comp : HC = QC.comp (X ^ 2) := by
    dsimp only [HC, QC]; rw [hH_comp, map_comp, Polynomial.map_pow, map_X]
  have hHC_sep : HC.Separable := by
    refine separable_complex_of_no_double_root hHC0 ?_
    rintro z₀ ⟨hz₀_root, hz₀_deriv⟩
    have hz₀_aev : H.aeval z₀ = 0 := by rwa [← eval_map_algebraMap]
    have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp ((hz_props z₀ hz₀_aev).2.symm ▸ one_ne_zero)
    have hQ_root : QC.IsRoot (z₀ ^ 2) := by simpa [IsRoot.def, hHC_comp, eval_comp] using hz₀_root
    have hQ_deriv : QC.derivative.IsRoot (z₀ ^ 2) := by
      have hd : HC.derivative = QC.derivative.comp (X ^ 2) * (C 2 * X) := by
        rw [hHC_comp, derivative_comp, derivative_X_pow]; simp only [Nat.cast_ofNat]; ring
      have hevd : QC.derivative.eval (z₀ ^ 2) * (2 * z₀) = 0 := by
        simpa [IsRoot.def, hd, eval_mul, eval_comp] using hz₀_deriv
      exact (mul_eq_zero.mp hevd).resolve_right (mul_ne_zero two_ne_zero hz₀_ne)
    exact absurd ((one_lt_rootMultiplicity_iff_isRoot hQC0).mpr ⟨hQ_root, hQ_deriv⟩)
      (not_lt_of_ge (rootMultiplicity_le_one_of_separable hq_sep.map (z₀ ^ 2)))
  refine ⟨hH0, hH_deg, hHC_sep, hno_real, fun z hz ↦ ?_⟩
  obtain ⟨him, hnorm⟩ := hz_props z hz
  exact ⟨him, hnorm, le_antisymm (rootMultiplicity_le_one_of_separable hHC_sep z)
    ((rootMultiplicity_pos hHC0).mpr (by rwa [IsRoot.def, eval_map_algebraMap]))⟩

end TrigTotalVariation

section SharpnessWitnesses

/-- Complex self-reciprocal non-self-inversive quadratic witness
$P(X) = X^2 + (1 + \mathrm{i}/2) X + 1 \in \mathbb{C}[X]$. -/
def complexReciprocalCounterexample : ℂ[X] :=
  X ^ 2 + C (1 + Complex.I / 2) * X + 1

theorem complexReciprocalCounterexample_def :
    complexReciprocalCounterexample = X ^ 2 + C (1 + Complex.I / 2) * X + 1 := rfl

@[simp, grind =] theorem coeff_complexReciprocalCounterexample_zero :
    complexReciprocalCounterexample.coeff 0 = 1 := by simp [complexReciprocalCounterexample_def]

@[simp, grind =] theorem coeff_complexReciprocalCounterexample_one :
    complexReciprocalCounterexample.coeff 1 = 1 + Complex.I / 2 := by
  simp [complexReciprocalCounterexample_def, coeff_one]

@[simp, grind =] theorem coeff_complexReciprocalCounterexample_two :
    complexReciprocalCounterexample.coeff 2 = 1 := by
  simp [complexReciprocalCounterexample_def, coeff_one]

/-- `Polynomial.complexReciprocalCounterexample` has exact degree `2`. -/
@[simp, grind =] theorem natDegree_complexReciprocalCounterexample :
    complexReciprocalCounterexample.natDegree = 2 := by
  rw [complexReciprocalCounterexample_def]; compute_degree!

@[simp, grind =] theorem leadingCoeff_complexReciprocalCounterexample :
    complexReciprocalCounterexample.leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_complexReciprocalCounterexample,
    coeff_complexReciprocalCounterexample_two]

/-- `Polynomial.complexReciprocalCounterexample` is self-reciprocal (`P.reverse = P`). -/
theorem isSelfReciprocal_complexReciprocalCounterexample :
    complexReciprocalCounterexample.IsSelfReciprocal := by
  rw [isSelfReciprocal_iff_coeff, natDegree_complexReciprocalCounterexample]
  intro k hk; interval_cases k <;> simp

/-- `Polynomial.complexReciprocalCounterexample` is *not* self-inversive. -/
theorem not_isSelfInversive_complexReciprocalCounterexample :
    ¬ complexReciprocalCounterexample.IsSelfInversive := by
  rw [isSelfInversive_iff_coeff, natDegree_complexReciprocalCounterexample]
  rintro ⟨ω, _, hcoeff⟩
  have h0 := hcoeff 0 (by omega); have h1 := hcoeff 1 (by omega)
  simp only [Nat.sub_zero, coeff_complexReciprocalCounterexample_two,
    coeff_complexReciprocalCounterexample_zero, map_one, mul_one] at h0; subst h0
  simp only [show 2 - 1 = 1 by rfl, coeff_complexReciprocalCounterexample_one, one_mul] at h1
  have him := congrArg Complex.im h1
  simp only [Complex.conj_im, Complex.add_im, Complex.one_im, zero_add, Complex.div_ofNat_im,
    Complex.I_im] at him; linarith

/-- At `(c, d) = (1, 1)`, `complexReciprocalCounterexample.schinzelSum 1 1 = 1 / 2`. -/
theorem schinzelSum_complexReciprocalCounterexample_one_one :
    complexReciprocalCounterexample.schinzelSum 1 1 = 1 / 2 := by
  rw [schinzelSum_def, natDegree_complexReciprocalCounterexample,
    leadingCoeff_complexReciprocalCounterexample]
  simp [Finset.sum_range_succ, add_sub_cancel_left]

/-- `complexReciprocalCounterexample` satisfies `schinzelInf < ‖leadingCoeff‖`. -/
theorem schinzelInf_lt_norm_leadingCoeff_complexReciprocalCounterexample :
    complexReciprocalCounterexample.schinzelInf <
      ‖complexReciprocalCounterexample.leadingCoeff‖ := by
  calc complexReciprocalCounterexample.schinzelInf
      ≤ complexReciprocalCounterexample.schinzelSum 1 1 := schinzelInf_le_schinzelSum 1 norm_one
    _ = 1 / 2 := schinzelSum_complexReciprocalCounterexample_one_one
    _ < 1 := by norm_num
    _ = ‖complexReciprocalCounterexample.leadingCoeff‖ := by simp

/-- Every complex root of `Polynomial.complexReciprocalCounterexample` lies off the unit circle. -/
theorem norm_ne_one_of_isRoot_complexReciprocalCounterexample (z : ℂ)
    (hz : complexReciprocalCounterexample.IsRoot z) : ‖z‖ ≠ 1 := by
  intro hz1
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
  have hzbar : z⁻¹ = starRingEnd ℂ z := inv_eq_of_mul_eq_one_left (conj_mul_self_eq_one hz1)
  have hev : z ^ 2 + (1 + Complex.I / 2) * z + 1 = 0 := by
    simpa [IsRoot.def, complexReciprocalCounterexample_def] using hz
  have hdiv : z + z⁻¹ + (1 + Complex.I / 2) = 0 := mul_left_cancel₀ hz0 <| by
    calc z * (z + z⁻¹ + (1 + Complex.I / 2))
        = z ^ 2 + z * z⁻¹ + (1 + Complex.I / 2) * z := by ring
      _ = z ^ 2 + (1 + Complex.I / 2) * z + 1 := by rw [mul_inv_cancel₀ hz0]; ring
      _ = z * 0 := by rw [hev, mul_zero]
  have him := congrArg Complex.im hdiv; rw [hzbar] at him
  simp only [Complex.add_im, Complex.conj_im, add_neg_cancel, zero_add, Complex.one_im,
    Complex.div_ofNat_im, Complex.I_im, Complex.zero_im] at him; linarith

/-- Sharpness of strict `<` in Lakatos's theorem: `(X + 1) ^ 2 : ℝ[X]` attains equality (`= 1`) in
Lakatos's non-strict bound. -/
theorem lakatos_sum_X_add_one_sq_eq :
    (∑ i ∈ Finset.range (((X + 1) ^ 2 : ℝ[X]).natDegree + 1),
        |((X + 1) ^ 2 : ℝ[X]).coeff i - ((X + 1) ^ 2 : ℝ[X]).leadingCoeff|) =
      |((X + 1) ^ 2 : ℝ[X]).leadingCoeff| := by
  have hexp : ((X + 1) ^ 2 : ℝ[X]) = X ^ 2 + C 2 * X + 1 := by simp only [C_ofNat]; ring
  have hdeg : ((X + 1) ^ 2 : ℝ[X]).natDegree = 2 := by rw [hexp]; compute_degree!
  have hlc : ((X + 1) ^ 2 : ℝ[X]).leadingCoeff = 1 := by
    rw [leadingCoeff, hdeg, hexp]; simp [coeff_one]
  rw [hdeg, hlc, hexp]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, coeff_add,
    coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]; norm_num

/-- `(X + 1) ^ 2 : ℝ[X]` has a double root at `-1` (`rootMultiplicity (-1) = 2`). -/
theorem rootMultiplicity_neg_one_X_add_one_sq :
    ((X + 1) ^ 2 : ℝ[X]).rootMultiplicity (-1) = 2 := by
  rw [show (X + 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg], rootMultiplicity_X_sub_C_pow]

/-- `(X + 1) ^ 2 : ℝ[X]` is not separable. -/
theorem not_separable_X_add_one_sq : ¬ ((X + 1) ^ 2 : ℝ[X]).Separable := fun hsep ↦ by
  have hle := rootMultiplicity_le_one_of_separable hsep (-1)
  rw [rootMultiplicity_neg_one_X_add_one_sq] at hle; omega

end SharpnessWitnesses

end Polynomial

end
