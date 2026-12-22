module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div

/-!
# Stride-$l$ Polynomial Decomposition

This module develops the stride-$l$ polynomial decomposition
$f(X) = \sum_{j = 0}^{l - 1} X^j f_j(X^l)$ over an arbitrary semiring or commutative ring $R$,
which partitions the support and divisibility by powers of $X^l - 1$ of a univariate polynomial
across residue classes modulo $l$ — a standard tool in the study of repeated-root cyclic codes of
length $l p^e$.

## Main declarations

* `InformationTheory.stridePoly`, `InformationTheory.stridePoly_def`,
  `InformationTheory.coeff_stridePoly`, `InformationTheory.stridePoly_zero`,
  `InformationTheory.stridePoly_add`, `InformationTheory.stridePoly_sum`,
  `InformationTheory.stridePoly_C_mul`, `InformationTheory.stridePoly_sub`,
  `InformationTheory.stridePoly_monomial`: definition and algebraic linearity of the $j$-th
  stride-$l$ component.
* `InformationTheory.sum_X_pow_mul_comp_stridePoly`,
  `InformationTheory.stridePoly_sum_X_pow_mul_comp_X_pow`,
  `InformationTheory.card_support_eq_sum_card_support_stridePoly`,
  `InformationTheory.natDegree_stridePoly_lt`: existence, uniqueness, support-cardinality
  partition, and degree bound for the stride-$l$ decomposition.
* `InformationTheory.stridePoly_comp_X_pow_mul`,
  `InformationTheory.stridePoly_X_pow_sub_one_pow_mul`,
  `InformationTheory.X_pow_sub_one_pow_dvd_iff_forall_stridePoly`,
  `InformationTheory.eval_one_stridePoly_eq_coeff_modByMonic`,
  `InformationTheory.stridePoly_modByMonic_X_pow_mul`: compatibility with $g(X^l)$
  multiplication, divisibility by $(X^l - 1)^t$, evaluation at $1$, and reduction modulo
  $X^{l N} - 1$.
* `InformationTheory.stridePoly_witness_split_zmod_five`,
  `InformationTheory.stridePoly_witness_cubed_zmod_seven`: concrete non-vacuity witnesses over
  `ZMod 5` and `ZMod 7`.

## References

* Junru Ma, Jinquan Luo, *MDS Symbol-Pair Codes from Repeated-Root Cyclic Codes*,
  arXiv:2012.05050 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace InformationTheory

section StridePoly

private lemma coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

/-- The `j`-th stride-`l` component of `f`, with `k`-th coefficient `f.coeff (k * l + j)`. -/
noncomputable def stridePoly {R : Type*} [Semiring R] (l j : ℕ) (f : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (f.coeff (k * l + j))

/-- Definitional expansion of `stridePoly`. -/
theorem stridePoly_def {R : Type*} [Semiring R] (l j : ℕ) (f : R[X]) :
    stridePoly l j f =
      ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (f.coeff (k * l + j)) := by
  rfl

/-- For `0 < l`, the `k`-th coefficient of `stridePoly l j f` is `f.coeff (k * l + j)`. -/
@[simp, grind =] theorem coeff_stridePoly {R : Type*} [Semiring R] {l : ℕ} (hl : 0 < l)
    (j : ℕ) (f : R[X]) (k : ℕ) :
    (stridePoly l j f).coeff k = f.coeff (k * l + j) := by
  rw [stridePoly_def, coeff_sum]
  simp only [coeff_monomial]
  by_cases hk : k < f.natDegree + 1
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk])
      (fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem)]
    simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
      simp [hmk]]
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hkl : k * 1 ≤ k * l := Nat.mul_le_mul_left k hl
    omega

/-- The stride polynomial of `0` is `0`. -/
@[simp] theorem stridePoly_zero {R : Type*} [Semiring R] (l j : ℕ) :
    stridePoly l j (0 : R[X]) = 0 := by
  simp [stridePoly_def]

/-- `stridePoly l j` is additive for `0 < l`. -/
theorem stridePoly_add {R : Type*} [Semiring R] {l : ℕ} (hl : 0 < l) (j : ℕ) (f g : R[X]) :
    stridePoly l j (f + g) = stridePoly l j f + stridePoly l j g := by
  ext k; simp [coeff_stridePoly hl]

/-- `stridePoly l j` commutes with finite sums for `0 < l`. -/
theorem stridePoly_sum {R ι : Type*} [Semiring R] {l : ℕ} (hl : 0 < l) (j : ℕ) (s : Finset ι)
    (f : ι → R[X]) :
    stridePoly l j (∑ i ∈ s, f i) = ∑ i ∈ s, stridePoly l j (f i) := by
  ext k
  rw [coeff_stridePoly hl, coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (coeff_stridePoly hl j (f i) k).symm

/-- `stridePoly l j` commutes with left scalar multiplication by `C a` for `0 < l`. -/
theorem stridePoly_C_mul {R : Type*} [Semiring R] {l : ℕ} (hl : 0 < l) (j : ℕ) (a : R)
    (f : R[X]) :
    stridePoly l j (C a * f) = C a * stridePoly l j f := by
  ext k; simp [coeff_stridePoly hl]

/-- `stridePoly l j` commutes with subtraction for `0 < l`. -/
theorem stridePoly_sub {R : Type*} [Ring R] {l : ℕ} (hl : 0 < l) (j : ℕ) (f g : R[X]) :
    stridePoly l j (f - g) = stridePoly l j f - stridePoly l j g := by
  ext k; simp [coeff_stridePoly hl]

/-- For `j < l`, `stridePoly l j (monomial m a)` is `monomial (m / l) a` if `m % l = j` else
`0`. -/
theorem stridePoly_monomial {R : Type*} [Semiring R] {l j : ℕ} (hl : 0 < l) (hj : j < l)
    (m : ℕ) (a : R) :
    stridePoly l j (Polynomial.monomial m a) =
      if m % l = j then Polynomial.monomial (m / l) a else 0 := by
  ext k
  rw [coeff_stridePoly hl, coeff_monomial, Finsupp.single_apply]
  have hiff : k * l + j = m ↔ m % l = j ∧ k = m / l :=
    ⟨fun h ↦
      ⟨by rw [← h, add_comm (k * l) j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj],
       by rw [← h, add_comm (k * l) j, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hj,
         zero_add]⟩,
     fun ⟨hmod, hdiv_eq⟩ ↦ by
      have hdiv := Nat.div_add_mod m l
      rwa [hmod, ← hdiv_eq, mul_comm] at hdiv⟩
  by_cases h1 : k * l + j = m
  · obtain ⟨h2, h3⟩ := hiff.mp h1
    rw [ite_eq_left h1, ite_eq_left h2, coeff_monomial, Finsupp.single_apply, ite_eq_left h3]
  · by_cases h2 : m % l = j
    · have h3 : k ≠ m / l := fun hk ↦ h1 (hiff.mpr ⟨h2, hk⟩)
      rw [ite_eq_right h1, ite_eq_left h2, coeff_monomial, Finsupp.single_apply, ite_eq_right h3]
    · rw [ite_eq_right h1, ite_eq_right h2, coeff_zero]

private lemma coeff_X_pow_mul_comp_X_pow {R : Type*} [Semiring R] {l j : ℕ} (hl : 0 < l)
    (hj : j < l) (g : R[X]) (m : ℕ) :
    (X ^ j * g.comp (X ^ l)).coeff m = if m % l = j then g.coeff (m / l) else 0 := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, mul_add, coeff_add, ihp, ihq, coeff_add]
    split_ifs with h <;> simp
  | monomial k a =>
    have hcomp : X ^ j * (Polynomial.monomial k a).comp (X ^ l) =
        Polynomial.monomial (k * l + j) a := by
      rw [monomial_comp, ← C_mul_X_pow_eq_monomial, ← pow_mul, mul_comm l k, ← mul_assoc,
        X_pow_mul, mul_assoc, ← pow_add, add_comm j]
    rw [hcomp, coeff_monomial, coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : m = k * l + j ↔ m % l = j ∧ m / l = k :=
      ⟨fun h ↦
        ⟨by rw [h, add_comm (k * l) j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj],
         by rw [h, add_comm (k * l) j, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hj,
           zero_add]⟩,
       fun ⟨hmod, hdiv_eq⟩ ↦ by
        have hdiv := (Nat.div_add_mod m l).symm
        rwa [hmod, hdiv_eq, mul_comm] at hdiv⟩
    by_cases h1 : m = k * l + j
    · obtain ⟨h2, h3⟩ := hiff.mp h1
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
    · by_cases h2 : m % l = j
      · have h3 : m / l ≠ k := fun hk ↦ h1 (hiff.mpr ⟨h2, hk⟩)
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
      · rw [ite_eq_right h1, ite_eq_right h2]

/-- Stride-`l` decomposition: `∑ j ∈ Finset.range l, X ^ j * (stridePoly l j f).comp (X ^ l) = f`.
-/
theorem sum_X_pow_mul_comp_stridePoly {R : Type*} [Semiring R] {l : ℕ} (hl : 0 < l) (f : R[X]) :
    ∑ j ∈ Finset.range l, X ^ j * (stridePoly l j f).comp (X ^ l) = f := by
  ext m
  rw [coeff_sum, Finset.sum_eq_single (m % l)]
  · have hlt : m % l < l := Nat.mod_lt m hl
    rw [coeff_X_pow_mul_comp_X_pow hl hlt]
    simp only [↓reduceIte, coeff_stridePoly hl]
    have hdiv := Nat.div_add_mod m l
    rw [mul_comm] at hdiv
    rw [hdiv]
  · intro j hj hne
    rw [coeff_X_pow_mul_comp_X_pow hl (Finset.mem_range.mp hj)]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.mod_lt m hl)) hmem

/-- Uniqueness of stride-`l` components for `f = ∑ r ∈ range l, X ^ r * (g r).comp (X ^ l)`. -/
theorem stridePoly_sum_X_pow_mul_comp_X_pow {R : Type*} [Semiring R] {l j : ℕ} (hl : 0 < l)
    (hj : j < l) (g : ℕ → R[X]) :
    stridePoly l j (∑ r ∈ Finset.range l, X ^ r * (g r).comp (X ^ l)) = g j := by
  ext k
  have hmod : (k * l + j) % l = j := by
    rw [add_comm (k * l) j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hdiv : (k * l + j) / l = k := by
    rw [add_comm (k * l) j, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hj, zero_add]
  rw [coeff_stridePoly hl, coeff_sum, Finset.sum_eq_single j]
  · rw [coeff_X_pow_mul_comp_X_pow hl hj, hmod]
    simp only [↓reduceIte, hdiv]
  · intro r hr hrj
    rw [coeff_X_pow_mul_comp_X_pow hl (Finset.mem_range.mp hr), hmod]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hrj
  · intro hmem
    exact absurd (Finset.mem_range.mpr hj) hmem

/-- The support cardinality of `f` equals `∑ j ∈ range l, (stridePoly l j f).support.card`. -/
theorem card_support_eq_sum_card_support_stridePoly {R : Type*} [Semiring R] {l : ℕ}
    (hl : 0 < l) (f : R[X]) :
    f.support.card = ∑ j ∈ Finset.range l, (stridePoly l j f).support.card := by
  classical
  have hsupp : f.support =
      (Finset.range l).biUnion fun j ↦ (stridePoly l j f).support.image fun k ↦ k * l + j := by
    ext m
    rw [mem_support_iff, Finset.mem_biUnion]
    constructor
    · intro hm
      refine ⟨m % l, Finset.mem_range.mpr (Nat.mod_lt m hl), ?_⟩
      have hdiv := Nat.div_add_mod m l
      rw [mul_comm] at hdiv
      exact Finset.mem_image.mpr ⟨m / l, by rwa [mem_support_iff, coeff_stridePoly hl, hdiv], hdiv⟩
    · rintro ⟨j, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      rwa [mem_support_iff, coeff_stridePoly hl] at hk
  rw [hsupp, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_image_of_injective _ fun k₁ k₂ h ↦ ?_
    exact Nat.mul_right_cancel hl (Nat.add_right_cancel h)
  · intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint ((stridePoly l j₁ f).support.image fun k ↦ k * l + j₁)
      ((stridePoly l j₂ f).support.image fun k ↦ k * l + j₂)
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_image.mp hm₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨k₂, _, h2⟩
    apply hne
    have hmod₁ : (k₁ * l + j₁) % l = j₁ := by
      rw [add_comm (k₁ * l) j₁, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj₁)]
    have hmod₂ : (k₂ * l + j₂) % l = j₂ := by
      rw [add_comm (k₂ * l) j₂, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj₂)]
    rw [← hmod₁, ← h2, hmod₂]

/-- If `f.degree < l * m` (`0 < l`), then `(stridePoly l j f).degree < m`. -/
theorem natDegree_stridePoly_lt {R : Type*} [Semiring R] {l m j : ℕ} (hl : 0 < l) {f : R[X]}
    (hf : f.degree < ((l * m : ℕ) : WithBot ℕ)) :
    (stridePoly l j f).degree < (m : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero] at hf ⊢
  intro k hk
  rw [coeff_stridePoly hl]
  apply hf
  calc
    l * m = m * l := Nat.mul_comm l m
    _ ≤ k * l := Nat.mul_le_mul_right l hk
    _ ≤ k * l + j := Nat.le_add_right _ _

/-- Multiplying `v` by `A.comp (X ^ l)` multiplies each `stridePoly l j v` (`j < l`) by `A`. -/
theorem stridePoly_comp_X_pow_mul {R : Type*} [CommSemiring R] {l j : ℕ} (hl : 0 < l) (hj : j < l)
    (A v : R[X]) :
    stridePoly l j (A.comp (X ^ l) * v) = A * stridePoly l j v := by
  conv_lhs => rw [← sum_X_pow_mul_comp_stridePoly hl v, Finset.mul_sum]
  have hsum :
      (∑ r ∈ Finset.range l, A.comp (X ^ l) * (X ^ r * (stridePoly l r v).comp (X ^ l))) =
        ∑ r ∈ Finset.range l, X ^ r * (A * stridePoly l r v).comp (X ^ l) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [mul_comp, mul_left_comm]
  rw [hsum, stridePoly_sum_X_pow_mul_comp_X_pow hl hj]

/-- For `j < l`, `stridePoly l j ((X ^ l - 1) ^ t * v) = (X - 1) ^ t * stridePoly l j v`. -/
theorem stridePoly_X_pow_sub_one_pow_mul {R : Type*} [CommRing R] {l t j : ℕ} (hl : 0 < l)
    (hj : j < l) (v : R[X]) :
    stridePoly l j ((X ^ l - 1) ^ t * v) = (X - 1) ^ t * stridePoly l j v := by
  have hcomp : ((X - 1 : R[X]) ^ t).comp (X ^ l) = (X ^ l - 1) ^ t := by
    rw [pow_comp, sub_comp, X_comp, one_comp]
  rw [← hcomp, stridePoly_comp_X_pow_mul hl hj]

/-- `(X ^ l - 1) ^ t ∣ f` if and only if `(X - 1) ^ t ∣ stridePoly l j f` for all `j < l`. -/
theorem X_pow_sub_one_pow_dvd_iff_forall_stridePoly {R : Type*} [CommRing R] {l t : ℕ}
    (hl : 0 < l) (f : R[X]) :
    (X ^ l - 1) ^ t ∣ f ↔ ∀ j < l, (X - 1) ^ t ∣ stridePoly l j f := by
  constructor
  · rintro ⟨v, rfl⟩ j hj
    rw [stridePoly_X_pow_sub_one_pow_mul hl hj]
    exact dvd_mul_right _ _
  · intro h
    rw [← sum_X_pow_mul_comp_stridePoly hl f]
    refine Finset.dvd_sum fun j hj ↦ ?_
    obtain ⟨q, hq⟩ := h j (Finset.mem_range.mp hj)
    exact ⟨X ^ j * q.comp (X ^ l), by
      rw [hq, mul_comp, pow_comp, sub_comp, X_comp, one_comp]; ring⟩

/-- Evaluating `stridePoly l j v` at `1` (`j < l`) yields `(v %ₘ (X ^ l - 1)).coeff j`. -/
theorem eval_one_stridePoly_eq_coeff_modByMonic {R : Type*} [CommRing R] {l j : ℕ} (hl : 0 < l)
    (hj : j < l) (v : R[X]) :
    (stridePoly l j v).eval 1 = (v %ₘ (X ^ l - 1)).coeff j := by
  nontriviality R
  have hmon : (X ^ l - 1 : R[X]).Monic := by
    have : NeZero l := ⟨Nat.ne_of_gt hl⟩
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne l)
  let r0 : R[X] := ∑ r ∈ Finset.range l, Polynomial.monomial r ((stridePoly l r v).eval 1)
  have hdvd : X ^ l - 1 ∣ v - r0 := by
    have hv_eq := (sum_X_pow_mul_comp_stridePoly hl v).symm
    have hsub_eq : v - r0 = ∑ r ∈ Finset.range l,
        (X ^ r * (stridePoly l r v).comp (X ^ l) -
          Polynomial.monomial r ((stridePoly l r v).eval 1)) := by
      rw [Finset.sum_sub_distrib, ← hv_eq]
    rw [hsub_eq]
    refine Finset.dvd_sum fun r _ ↦ ?_
    have hroot : X - 1 ∣ stridePoly l r v - C ((stridePoly l r v).eval 1) := by
      rw [← C_1, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
    obtain ⟨q, hq⟩ := hroot
    refine ⟨X ^ r * q.comp (X ^ l), ?_⟩
    have hcomp := congrArg (fun p : R[X] ↦ p.comp (X ^ l)) hq
    simp only [sub_comp, C_comp, mul_comp, X_comp, one_comp] at hcomp
    rw [← C_mul_X_pow_eq_monomial, mul_comm (C _), ← mul_sub, hcomp]
    ring
  have hdeg_r0 : r0.degree < (X ^ l - 1 : R[X]).degree := by
    have hdeg_Xl : (X ^ l - 1 : R[X]).degree = (l : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C hl (1 : R)
    rw [hdeg_Xl, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hne : r ≠ m := Nat.ne_of_lt ((Finset.mem_range.mp hr).trans_le hm)
    simp [coeff_monomial, hne]
  have hmod_eq : v %ₘ (X ^ l - 1) = r0 := by
    obtain ⟨q, hq⟩ := hdvd
    have hv_eq : v = r0 + (X ^ l - 1) * q := eq_add_of_sub_eq' hq
    have hq_mod : ((X ^ l - 1) * q) %ₘ (X ^ l - 1) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_right _ _)
    rw [hv_eq, Polynomial.add_modByMonic, hq_mod, add_zero,
      (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg_r0]
  rw [hmod_eq, coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro r _ hrj; simp [coeff_monomial, hrj]
  · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem

/-- For `r < l`, `stridePoly l r (P %ₘ (X ^ (l * N) - 1)) = (stridePoly l r P) %ₘ (X ^ N - 1)`. -/
theorem stridePoly_modByMonic_X_pow_mul {R : Type*} [CommRing R] {l N r : ℕ} (hl : 0 < l)
    (hN : 0 < N) (hr : r < l) (P : R[X]) :
    stridePoly l r (P %ₘ (X ^ (l * N) - 1)) = (stridePoly l r P) %ₘ (X ^ N - 1) := by
  nontriviality R
  have hmon_N : (X ^ N - 1 : R[X]).Monic := by
    have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne N)
  have hmon_lN : (X ^ (l * N) - 1 : R[X]).Monic := by
    have : NeZero (l * N) := ⟨Nat.ne_of_gt (Nat.mul_pos hl hN)⟩
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne (l * N))
  have hdiv : P = P %ₘ (X ^ (l * N) - 1) +
      (X ^ N - 1 : R[X]).comp (X ^ l) * (P /ₘ (X ^ (l * N) - 1)) := by
    have hcomp : (X ^ N - 1 : R[X]).comp (X ^ l) = X ^ (l * N) - 1 := by
      rw [sub_comp, pow_comp, X_comp, one_comp, ← pow_mul]
    rw [hcomp, Polynomial.modByMonic_add_div]
  have hstr := congrArg (stridePoly l r) hdiv
  rw [stridePoly_add hl, stridePoly_comp_X_pow_mul hl hr] at hstr
  have hdeg_rem : (P %ₘ (X ^ (l * N) - 1)).degree < ((l * N : ℕ) : WithBot ℕ) := by
    have hdeg_lN : (X ^ (l * N) - 1 : R[X]).degree = ((l * N : ℕ) : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C (Nat.mul_pos hl hN) (1 : R)
    rw [← hdeg_lN]
    exact Polynomial.degree_modByMonic_lt P hmon_lN
  have hdeg_str : (stridePoly l r (P %ₘ (X ^ (l * N) - 1))).degree < (X ^ N - 1 : R[X]).degree := by
    have hdeg_N : (X ^ N - 1 : R[X]).degree = (N : WithBot ℕ) := by
      simpa only [C_1] using degree_X_pow_sub_C hN (1 : R)
    rw [hdeg_N]
    exact natDegree_stridePoly_lt hl hdeg_rem
  have hq_mod :
      ((X ^ N - 1) * stridePoly l r (P /ₘ (X ^ (l * N) - 1))) %ₘ (X ^ N - 1) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmon_N).mpr (dvd_mul_right _ _)
  rw [hstr, Polynomial.add_modByMonic, hq_mod, add_zero,
    (Polynomial.modByMonic_eq_self_iff hmon_N).mpr hdeg_str]

end StridePoly

section Witnesses

/-- Non-vacuity witness over `ZMod 5`: splitting `1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3` at stride
`l = 2` yields components `1 + 3 * X` and `2 + 4 * X`, preserves total support cardinality (`4`),
and matches evaluation at `1` against reduction modulo `X ^ 2 - 1`. -/
theorem stridePoly_witness_split_zmod_five :
    let f : (ZMod 5)[X] := 1 + C 2 * X + C 3 * X ^ 2 + C 4 * X ^ 3
    stridePoly 2 0 f = 1 + C 3 * X ∧
      stridePoly 2 1 f = C 2 + C 4 * X ∧
      f.support.card = 4 ∧
      (stridePoly 2 1 f).eval 1 = (f %ₘ (X ^ 2 - 1)).coeff 1 := by
  intro f
  have hfeq : f = ∑ j ∈ Finset.range 2, X ^ j *
      ((if j = 0 then (1 + C 3 * X : (ZMod 5)[X]) else C 2 + C 4 * X)).comp (X ^ 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, pow_zero, one_mul, add_comp, one_comp, C_comp, mul_comp,
      X_comp, pow_one, one_ne_zero]
    dsimp [f]
    ring
  have hs0 : stridePoly 2 0 f = 1 + C 3 * X := by
    rw [hfeq, stridePoly_sum_X_pow_mul_comp_X_pow (by decide) (by decide)]
    simp
  have hs1 : stridePoly 2 1 f = C 2 + C 4 * X := by
    rw [hfeq, stridePoly_sum_X_pow_mul_comp_X_pow (by decide) (by decide)]
    simp
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have h4 : (4 : ZMod 5) ≠ 0 := by decide
  have hs0_card : (stridePoly 2 0 f).support.card = 2 := by
    rw [hs0]
    have hsupp : (1 + C (3 : ZMod 5) * X).support = {0, 1} := by
      ext k; rcases k with _ | _ | k <;> simp [coeff_one, coeff_X, h1, h3]
    rw [hsupp, Finset.card_pair (by decide)]
  have hs1_card : (stridePoly 2 1 f).support.card = 2 := by
    rw [hs1]
    have hsupp : (C (2 : ZMod 5) + C 4 * X).support = {0, 1} := by
      ext k; rcases k with _ | _ | k <;> simp [coeff_X, h2, h4]
    rw [hsupp, Finset.card_pair (by decide)]
  have hcard : f.support.card = 4 := by
    rw [card_support_eq_sum_card_support_stridePoly (l := 2) (by decide) f,
      Finset.sum_range_succ, Finset.sum_range_one, hs0_card, hs1_card]
  have heval : (stridePoly 2 1 f).eval 1 = (f %ₘ (X ^ 2 - 1)).coeff 1 :=
    eval_one_stridePoly_eq_coeff_modByMonic (by decide) (by decide) f
  exact ⟨hs0, hs1, hcard, heval⟩

/-- Non-vacuity witness over `ZMod 7`: for `f = (X ^ 3 - 1) ^ 2 * (X + C 2)`, the stride-`3`
components are `(X - 1) ^ 2 * C 2`, `(X - 1) ^ 2`, and `0`, and `(X ^ 3 - 1) ^ 2 ∣ f` via the
stride-`3` divisibility criterion. -/
theorem stridePoly_witness_cubed_zmod_seven :
    let f : (ZMod 7)[X] := (X ^ 3 - 1) ^ 2 * (X + C 2)
    stridePoly 3 0 f = (X - 1) ^ 2 * C 2 ∧
      stridePoly 3 1 f = (X - 1) ^ 2 ∧
      stridePoly 3 2 f = 0 ∧
      (X ^ 3 - 1 : (ZMod 7)[X]) ^ 2 ∣ f := by
  intro f
  have hf_sum : f = ∑ j ∈ Finset.range 3, X ^ j *
      ((if j = 0 then (X - 1) ^ 2 * C 2 else if j = 1 then (X - 1) ^ 2 else 0 :
        (ZMod 7)[X])).comp (X ^ 3) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, pow_zero, one_mul, mul_comp, pow_comp, sub_comp, X_comp, one_comp,
      C_comp, zero_comp, mul_zero, add_zero, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, pow_one]
    dsimp [f]
    ring
  have hs0 : stridePoly 3 0 f = (X - 1) ^ 2 * C 2 := by
    rw [hf_sum, stridePoly_sum_X_pow_mul_comp_X_pow (by decide) (by decide)]
    simp
  have hs1 : stridePoly 3 1 f = (X - 1) ^ 2 := by
    rw [hf_sum, stridePoly_sum_X_pow_mul_comp_X_pow (by decide) (by decide)]
    simp
  have hs2 : stridePoly 3 2 f = 0 := by
    rw [hf_sum, stridePoly_sum_X_pow_mul_comp_X_pow (by decide) (by decide)]
    simp
  have hdvd : (X ^ 3 - 1 : (ZMod 7)[X]) ^ 2 ∣ f := by
    rw [X_pow_sub_one_pow_dvd_iff_forall_stridePoly (by decide)]
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hs0]; exact dvd_mul_right _ _
    · rw [hs1]
    · rw [hs2]; exact dvd_zero _
  exact ⟨hs0, hs1, hs2, hdvd⟩

end Witnesses

end InformationTheory
