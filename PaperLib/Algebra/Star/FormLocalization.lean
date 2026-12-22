module

public import PaperLib.Algebra.Star.FormParameter
public import PaperLib.RingTheory.OreLocalization.CentralSubmonoid
public import PaperLib.RingTheory.OreLocalization.SelfAdjointSubmonoid

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NoncommRing

/-!
# Polynomial and Central Self-Adjoint Ore-Localized Form Parameters

This module extends Bak's theory of symmetry elements and form parameters over arbitrary unital
star rings to polynomial rings `R[X]` in a central self-adjoint indeterminate `X` and to Ore
localizations `R[S⁻¹]` at central self-adjoint multiplicative submonoids `S ⊆ R`:

Coefficientwise conjugation fixing `X` equips `R[X]` with `StarRing` and `StarModule` structures,
lifting Bak form parameters `Λ ≤ R` to `Λ[X] ≤ R[X]` with scalar, affine, and bivariate shift
closure. Over central self-adjoint Ore submonoids `S ⊆ R`, `Λ_S = {a /ₒ (star s * s)} ≤ R[S⁻¹]`
forms a localized form parameter with universal functoriality and polynomial denominator clearing.

## Main declarations

* `Polynomial.instStar`, `Polynomial.instStarRing`, `Polynomial.instTrivialStar`,
  `Polynomial.instStarModule`, `Polynomial.isLambdaSymmetry_C`: star structures on `R[X]`.
* `AddSubgroup.polyFormParameter`, `AddSubgroup.IsFormParameter.polyFormParameter`,
  `AddSubgroup.eval₂_C_X_add_C_mem_polyFormParameter`: Bak's polynomial form parameters `Λ[X]`.
* `OreLocalization.formParameter`, `OreLocalization.isFormParameter_formParameter`,
  `OreLocalization.exists_clear_denom_mem_polyFormParameter`,
  `OreLocalization.exists_pow_clear_denom_mem_polyFormParameter`: localized form parameters `Λ_S`.
-/

@[expose] public section

section PolynomialStarRing
namespace Polynomial
section StarAddMonoid
variable {R : Type*} [Semiring R] [StarAddMonoid R]

/-- Canonical coefficientwise star operation on `R[X]` fixing `X`, sending `∑ n, a_n X^n` to
`∑ n, (star a_n) X^n`. -/
noncomputable instance instStar : Star R[X] where
  star p := p.sum fun n a ↦ monomial n (star a)

/-- Explicit sum formula for the coefficientwise star operation on `R[X]`. -/
lemma star_def (p : R[X]) : star p = p.sum fun n a ↦ monomial n (star a) := rfl

/-- The `n`-th coefficient of `star p` in `R[X]` is `star (p.coeff n)`. -/
@[simp, grind =] lemma coeff_star (p : R[X]) (n : ℕ) : (star p).coeff n = star (p.coeff n) := by
  classical
  rw [star_def, coeff_sum, sum_def, Finset.sum_eq_single n]
  · exact coeff_monomial_same n (star (p.coeff n))
  · exact fun b _ hb ↦ coeff_monomial_of_ne (star (p.coeff b)) hb.symm
  · intro hn; rw [notMem_support_iff.mp hn, star_zero, monomial_zero_right, coeff_zero]

/-- When the star operation on `R` is trivial, the induced star operation on `R[X]` is trivial. -/
instance instTrivialStar [TrivialStar R] : TrivialStar R[X] where
  star_trivial p := by ext n; simp

/-- Coefficientwise conjugation sends `Polynomial.monomial n a` to `Polynomial.monomial n (star a)`.
-/
@[simp, grind =] lemma star_monomial (n : ℕ) (a : R) :
    star (monomial n a) = monomial n (star a) := by
  classical
  ext k
  rw [coeff_star, coeff_monomial_apply, coeff_monomial_apply]
  split_ifs; exacts [rfl, star_zero R]

/-- Coefficientwise conjugation commutes with `Polynomial.C`. -/
@[simp, grind =] lemma star_C (a : R) : star (C a) = C (star a) := by
  rw [← monomial_zero_left, star_monomial, monomial_zero_left]
end StarAddMonoid

/-- Conjugate-linear `StarModule` structure of `k` on `R[X]` induced coefficientwise from
`StarModule k R` (in particular for any `k`-algebra `R` over a commutative star semiring `k`). -/
instance instStarModule {k R : Type*} [Star k] [Semiring R] [StarAddMonoid R]
    [SMulZeroClass k R] [StarModule k R] : StarModule k R[X] where
  star_smul c p := by
    ext n
    rw [coeff_star, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      coeff_star, star_smul]

section StarRing
variable {R : Type*} [Semiring R] [StarRing R]

/-- Canonical `StarRing` structure on `R[X]` induced by `StarRing R`, conjugating coefficients and
fixing the central indeterminate `X`. -/
noncomputable instance instStarRing : StarRing R[X] where
  star_involutive p := by ext n; simp
  star_mul p q := by
    ext n; rw [coeff_star, coeff_mul, coeff_mul, star_sum, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun ij _ ↦ by simp [StarMul.star_mul]
  star_add p q := by ext n; simp

/-- The indeterminate `Polynomial.X` in `R[X]` is self-adjoint. -/
@[simp, grind =] lemma star_X : star (X : R[X]) = X := by
  rw [← monomial_one_one_eq_X, star_monomial, star_one, monomial_one_one_eq_X]

/-- Every power `X ^ n` in `R[X]` is self-adjoint. -/
lemma star_X_pow (n : ℕ) : star (X ^ n : R[X]) = X ^ n := by rw [star_pow, star_X]
end StarRing

/-- If `ε ∈ R` is a Bak symmetry element, then `Polynomial.C ε` is a symmetry element in `R[X]`. -/
theorem isLambdaSymmetry_C {R : Type*} [Ring R] [StarRing R] {ε : R}
    (hε : StarAlgebra.IsLambdaSymmetry R ε) : StarAlgebra.IsLambdaSymmetry R[X] (C ε) := by
  rw [StarAlgebra.isLambdaSymmetry_iff]
  refine ⟨Subring.mem_center_iff.mpr fun p ↦ ?_, by rw [star_C, ← C_mul, hε.mul_star, C_1]⟩
  ext n; rw [coeff_mul_C, coeff_C_mul, (hε.comm (p.coeff n)).symm]
end Polynomial
end PolynomialStarRing

section PolyFormParameterRing
namespace AddSubgroup
open Polynomial

/-- Bak's polynomial additive subgroup `{p ∈ R[X] | ∀ k, p.coeff k ∈ Λ}` induced by `Λ ≤ R`. -/
def polyFormParameter {R : Type*} [Ring R] (Λ : AddSubgroup R) : AddSubgroup R[X] where
  carrier := {p : R[X] | ∀ k : ℕ, p.coeff k ∈ Λ}
  zero_mem' k := by rw [coeff_zero]; exact Λ.zero_mem
  add_mem' {p q} hp hq k := by rw [coeff_add]; exact Λ.add_mem (hp k) (hq k)
  neg_mem' {p} hp k := by rw [coeff_neg]; exact Λ.neg_mem (hp k)

variable {R : Type*} [Ring R]

/-- Explicit carrier description of `AddSubgroup.polyFormParameter`. -/
lemma polyFormParameter_def (Λ : AddSubgroup R) :
    (Λ.polyFormParameter : Set R[X]) = {p : R[X] | ∀ k : ℕ, p.coeff k ∈ Λ} := rfl

/-- A polynomial `p : R[X]` belongs to `Λ.polyFormParameter` if and only if every coefficient
`p.coeff k` lies in `Λ`. -/
@[simp, grind =] lemma mem_polyFormParameter_iff {Λ : AddSubgroup R} {p : R[X]} :
    p ∈ Λ.polyFormParameter ↔ ∀ k : ℕ, p.coeff k ∈ Λ := Iff.rfl

/-- A constant polynomial `Polynomial.C a` belongs to `Λ.polyFormParameter` if and only if
`a ∈ Λ`. -/
@[grind =] lemma C_mem_polyFormParameter_iff {Λ : AddSubgroup R} {a : R} :
    C a ∈ Λ.polyFormParameter ↔ a ∈ Λ := by
  classical
  refine ⟨fun h ↦ by simpa using h 0, fun ha k ↦ ?_⟩
  rw [coeff_C]; split_ifs; exacts [ha, Λ.zero_mem]

/-- A monomial `Polynomial.monomial n a` belongs to `Λ.polyFormParameter` if and only if `a ∈ Λ`. -/
@[grind =] lemma monomial_mem_polyFormParameter_iff {Λ : AddSubgroup R} {n : ℕ} {a : R} :
    monomial n a ∈ Λ.polyFormParameter ↔ a ∈ Λ := by
  classical
  refine ⟨fun h ↦ by simpa using h n, fun ha k ↦ ?_⟩
  rw [coeff_monomial_apply]; split_ifs; exacts [ha, Λ.zero_mem]

/-- Evaluation at `X = 0` maps `Λ.polyFormParameter` into `Λ`. -/
theorem eval_zero_mem_of_mem_polyFormParameter {Λ : AddSubgroup R} {p : R[X]}
    (hp : p ∈ Λ.polyFormParameter) : p.eval 0 ∈ Λ := by
  rw [eval_eq_sum, sum_def]; refine AddSubgroup.sum_mem Λ fun k _ ↦ ?_
  cases k with
  | zero => rw [pow_zero, mul_one]; exact hp 0
  | succ k => rw [zero_pow (Nat.succ_ne_zero k), mul_zero]; exact Λ.zero_mem

/-- Evaluation at `X = 1` maps `Λ.polyFormParameter` into `Λ`. -/
theorem eval_one_mem_of_mem_polyFormParameter {Λ : AddSubgroup R} {p : R[X]}
    (hp : p ∈ Λ.polyFormParameter) : p.eval 1 ∈ Λ := by
  rw [eval_eq_sum, sum_def]
  exact AddSubgroup.sum_mem Λ fun k _ ↦ by rw [one_pow, mul_one]; exact hp k

/-- Power substitution `X ↦ X ^ d` via `Polynomial.eval₂` preserves `Λ.polyFormParameter`. -/
theorem eval₂_C_X_pow_mem_polyFormParameter {Λ : AddSubgroup R} {p : R[X]}
    (hp : p ∈ Λ.polyFormParameter) (d : ℕ) : p.eval₂ C (X ^ d : R[X]) ∈ Λ.polyFormParameter := by
  rw [eval₂_eq_sum, sum_def]; refine AddSubgroup.sum_mem Λ.polyFormParameter fun k _ ↦ ?_
  rw [← pow_mul, C_mul_X_pow_eq_monomial, monomial_mem_polyFormParameter_iff]; exact hp k

/-- Right multiplication by `X` preserves `Λ.polyFormParameter`. -/
theorem mul_X_mem_polyFormParameter {Λ : AddSubgroup R} {q : R[X]}
    (hq : q ∈ Λ.polyFormParameter) : q * X ∈ Λ.polyFormParameter := fun k ↦ by
  cases k with
  | zero => rw [coeff_mul_X_zero]; exact Λ.zero_mem
  | succ k => rw [coeff_mul_X]; exact hq k
end AddSubgroup
end PolyFormParameterRing

section PolyFormParameterStarRing
namespace AddSubgroup
open Polynomial
variable {R : Type*} [Ring R] [StarRing R]

/-- Compatibility of `AddSubgroup.polyFormParameter` with `AddSubgroup.starDual`. -/
@[simp, grind =] theorem polyFormParameter_starDual (Λ : AddSubgroup R) :
    Λ.polyFormParameter.starDual = Λ.starDual.polyFormParameter := by ext p; simp

/-- Dilation `X ↦ C b * X` by `b ∈ Λ.formScalarSubring` preserves `Λ.polyFormParameter`. -/
theorem eval₂_C_C_mul_X_mem_polyFormParameter {Λ : AddSubgroup R} {b : R}
    (hb : b ∈ Λ.formScalarSubring) {p : R[X]} (hp : p ∈ Λ.polyFormParameter) :
    p.eval₂ C (C b * X : R[X]) ∈ Λ.polyFormParameter := by
  rcases mem_formScalarSubring_iff.mp hb with ⟨hb_cent, _, hb_mem⟩
  have hpow : ∀ (k : ℕ) {a : R}, a ∈ Λ → a * b ^ k ∈ Λ := fun k ↦ by
    induction k with
    | zero => intro a ha; rwa [pow_zero, mul_one]
    | succ k ih =>
      intro a ha; rw [pow_succ, ← mul_assoc, Subring.mem_center_iff.mp hb_cent (a * b ^ k)]
      exact hb_mem (a * b ^ k) (ih ha)
  rw [eval₂_eq_sum, sum_def]; refine AddSubgroup.sum_mem Λ.polyFormParameter fun k _ ↦ ?_
  rw [(commute_X (C b)).symm.mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
    monomial_mem_polyFormParameter_iff]
  exact hpow k (hp k)

private lemma coeff_star_mul_mul_mem {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε)
    {p : R[X]} (hp : p ∈ Λ.polyFormParameter) (g : R[X]) (n : ℕ) :
    (star g * p * g).coeff n ∈ Λ := by
  classical
  rw [coeff_mul]; simp_rw [coeff_mul, Finset.sum_mul, coeff_star]
  let T : Finset (ℕ × ℕ × ℕ) := (Finset.antidiagonal n).biUnion fun uv ↦
    (Finset.antidiagonal uv.1).image fun ik ↦ (ik.1, ik.2, uv.2)
  have hsum_eq :
      (∑ uv ∈ Finset.antidiagonal n, ∑ ik ∈ Finset.antidiagonal uv.1,
        star (g.coeff ik.1) * p.coeff ik.2 * g.coeff uv.2) =
      ∑ t ∈ T, star (g.coeff t.1) * p.coeff t.2.1 * g.coeff t.2.2 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun uv _ ↦ ?_
      rw [Finset.sum_image]; intro a _ b _ h
      injection h with h1 h2; injection h2 with h2 _; exact Prod.ext h1 h2
    · intro uv₁ _ uv₂ _ huv; refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
      rw [Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨⟨i₁, k₁⟩, hik₁, rfl⟩; rcases ht₂ with ⟨⟨i₂, k₂⟩, hik₂, h_eq⟩
      injection h_eq with hi hk_uv; injection hk_uv with hk huv2; subst hi hk
      rw [Finset.mem_antidiagonal] at hik₁ hik₂
      exact huv (Prod.ext (hik₁.symm.trans hik₂) huv2.symm)
  rw [hsum_eq]
  have hmem_T : ∀ i k j : ℕ, (i, k, j) ∈ T ↔ i + k + j = n := fun i k j ↦ by
    simp only [T, Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_image, Prod.exists]
    refine ⟨?_, fun h ↦ ⟨i + k, j, h, i, k, rfl, rfl⟩⟩
    rintro ⟨u, v, huv, i', k', hik, h_eq⟩
    injection h_eq with hi hk_v; injection hk_v with hk hv; subst hi hk hv; omega
  let T_diag := T.filter fun t ↦ t.1 = t.2.2
  let T_lt := T.filter fun t ↦ t.1 < t.2.2
  let T_gt := T.filter fun t ↦ t.2.2 < t.1
  have hT_union : T = T_diag ∪ (T_lt ∪ T_gt) := by
    ext ⟨i, k, j⟩; simp only [T_diag, T_lt, T_gt, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨h, hlt⟩)
    · exact Or.inl ⟨h, heq⟩
    · exact Or.inr (Or.inr ⟨h, hgt⟩)
  have hdisj1 : Disjoint T_diag (T_lt ∪ T_gt) := Finset.disjoint_left.mpr fun ⟨i, k, j⟩ h1 h2 ↦ by
    simp only [T_diag, T_lt, T_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have hdisj2 : Disjoint T_lt T_gt := Finset.disjoint_left.mpr fun ⟨i, k, j⟩ h1 h2 ↦ by
    simp only [T_lt, T_gt, Finset.mem_filter] at h1 h2; omega
  rw [hT_union, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  refine Λ.add_mem (AddSubgroup.sum_mem Λ fun t ht ↦ ?_) ?_
  · simp only [T_diag, Finset.mem_filter] at ht
    rw [ht.2]; exact hΛ.conj_mem (hp t.2.1) (g.coeff t.2.2)
  · have hbij :
        ∑ t ∈ T_gt, star (g.coeff t.1) * p.coeff t.2.1 * g.coeff t.2.2 =
          ∑ t ∈ T_lt, star (g.coeff t.2.2) * p.coeff t.2.1 * g.coeff t.1 := by
      refine Finset.sum_bij (fun t _ ↦ (t.2.2, t.2.1, t.1)) ?_ ?_ ?_ fun _ _ ↦ rfl
      · rintro ⟨i, k, j⟩ ht
        simp only [T_gt, T_lt, Finset.mem_filter, hmem_T] at ht ⊢; exact ⟨by omega, ht.2⟩
      · rintro ⟨i₁, k₁, j₁⟩ _ ⟨i₂, k₂, j₂⟩ _ h
        injection h with hj hk_i; injection hk_i with hk hi; subst hj hk hi; rfl
      · rintro ⟨i, k, j⟩ ht; refine ⟨(j, k, i), ?_, rfl⟩
        simp only [T_gt, T_lt, Finset.mem_filter, hmem_T] at ht ⊢; exact ⟨by omega, ht.2⟩
    rw [hbij, ← Finset.sum_add_distrib]
    refine AddSubgroup.sum_mem Λ fun ⟨i, k, j⟩ _ ↦ ?_
    let u := star (g.coeff i) * p.coeff k * g.coeff j
    have hpair :
        star (g.coeff i) * p.coeff k * g.coeff j +
          star (g.coeff j) * p.coeff k * g.coeff i = u - ε * star u := by
      dsimp only [u]
      rw [hΛ.isLambdaSymmetry.mul_star_conj_eq (g.coeff i) (p.coeff k) (g.coeff j)]
      calc star (g.coeff i) * p.coeff k * g.coeff j + star (g.coeff j) * p.coeff k * g.coeff i
          = star (g.coeff i) * p.coeff k * g.coeff j +
              star (g.coeff j) * -(ε * star (p.coeff k)) * g.coeff i := by
            rw [← hΛ.eq_neg_mul_star (hp k)]
        _ = star (g.coeff i) * p.coeff k * g.coeff j -
              star (g.coeff j) * (ε * star (p.coeff k)) * g.coeff i := by noncomm_ring
    dsimp only; rw [hpair]; exact hΛ.sub_mul_star_mem u

/-- Bak's polynomial form parameter theorem: if `Λ` is an `ε`-form parameter on `R`, then
`Λ.polyFormParameter` is a `Polynomial.C ε`-form parameter on `R[X]`. -/
theorem IsFormParameter.polyFormParameter {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) :
    Λ.polyFormParameter.IsFormParameter (C ε) := by
  rw [isFormParameter_iff]
  refine ⟨Polynomial.isLambdaSymmetry_C hΛ.isLambdaSymmetry, ?_, ?_,
    fun p hp g k ↦ coeff_star_mul_mul_mem hΛ hp g k⟩
  · intro y hy; rcases mem_minSymm_iff.mp hy with ⟨p, rfl⟩
    intro k; rw [coeff_sub, coeff_C_mul, coeff_star]; exact hΛ.sub_mul_star_mem (p.coeff k)
  · intro p hp; rw [mem_maxSymm_iff]; ext k
    rw [coeff_neg, coeff_C_mul, coeff_star]; exact hΛ.eq_neg_mul_star (hp k)

/-- The central indeterminate `X` belongs to `Λ.polyFormParameter.formScalarSubring`. -/
theorem X_mem_formScalarSubring_polyFormParameter (Λ : AddSubgroup R) :
    (X : R[X]) ∈ Λ.polyFormParameter.formScalarSubring := by
  rw [mem_formScalarSubring_iff]
  refine ⟨Subring.mem_center_iff.mpr fun p ↦ (commute_X p).symm, star_X, fun p hp ↦ ?_⟩
  rw [(commute_X p).eq]; exact mul_X_mem_polyFormParameter hp

/-- If `c ∈ Λ.formScalarSubring`, then `Polynomial.C c ∈ Λ.polyFormParameter.formScalarSubring`. -/
theorem C_mem_formScalarSubring_polyFormParameter {Λ : AddSubgroup R} {c : R}
    (hc : c ∈ Λ.formScalarSubring) : C c ∈ Λ.polyFormParameter.formScalarSubring := by
  rcases mem_formScalarSubring_iff.mp hc with ⟨hc_cent, hc_sa, hc_mem⟩
  rw [mem_formScalarSubring_iff]
  refine ⟨Subring.mem_center_iff.mpr fun p ↦ ?_, by rw [star_C, hc_sa], fun p hp k ↦ ?_⟩
  · ext k; rw [coeff_mul_C, coeff_C_mul, Subring.mem_center_iff.mp hc_cent (p.coeff k)]
  · rw [coeff_C_mul]; exact hc_mem (p.coeff k) (hp k)

/-- Affine translation `X ↦ X + C t` by `t ∈ Λ.formScalarSubring` preserves
`Λ.polyFormParameter`. -/
theorem eval₂_C_X_add_C_mem_polyFormParameter {Λ : AddSubgroup R} {t : R}
    (ht : t ∈ Λ.formScalarSubring) {p : R[X]} (hp : p ∈ Λ.polyFormParameter) :
    p.eval₂ C (X + C t : R[X]) ∈ Λ.polyFormParameter := by
  rcases mem_formScalarSubring_iff.mp ht with ⟨ht_cent, _, ht_mem⟩
  have hmul_C : ∀ q : R[X], q ∈ Λ.polyFormParameter → q * C t ∈ Λ.polyFormParameter :=
    fun q hq k ↦ by
      rw [coeff_mul_C, Subring.mem_center_iff.mp ht_cent (q.coeff k)]
      exact ht_mem (q.coeff k) (hq k)
  have hpow : ∀ (m : ℕ) {a : R}, a ∈ Λ → C a * (X + C t : R[X]) ^ m ∈ Λ.polyFormParameter := by
    intro m; induction m with
    | zero => intro a ha; rwa [pow_zero, mul_one, C_mem_polyFormParameter_iff]
    | succ m ih =>
      intro a ha; rw [pow_succ, ← mul_assoc, mul_add]
      exact Λ.polyFormParameter.add_mem
        (mul_X_mem_polyFormParameter (ih ha)) (hmul_C _ (ih ha))
  rw [eval₂_eq_sum, sum_def]
  exact AddSubgroup.sum_mem Λ.polyFormParameter fun m _ ↦ hpow m (hp m)

/-- Bivariate shift `X ↦ X + C T` in `(R[T])[X]` preserves `(Λ[T])[X]`. -/
theorem eval₂_C_X_add_T_mem_bivariate_polyFormParameter {Λ : AddSubgroup R} {P : (R[X])[X]}
    (hP : P ∈ Λ.polyFormParameter.polyFormParameter) :
    P.eval₂ C (X + C (X : R[X])) ∈ Λ.polyFormParameter.polyFormParameter :=
  eval₂_C_X_add_C_mem_polyFormParameter (X_mem_formScalarSubring_polyFormParameter Λ) hP

/-- Univariate-to-bivariate shift `p(X) ↦ p(X + T)` maps `Λ[X]` into `(Λ[T])[X]`. -/
theorem eval₂_CC_X_add_T_mem_polyFormParameter {Λ : AddSubgroup R} {p : R[X]}
    (hp : p ∈ Λ.polyFormParameter) :
    p.eval₂ (C.comp C) (X + C (X : R[X]) : (R[X])[X]) ∈
      Λ.polyFormParameter.polyFormParameter := by
  rw [← eval₂_map]
  exact eval₂_C_X_add_T_mem_bivariate_polyFormParameter fun k ↦ by
    rw [coeff_map, C_mem_polyFormParameter_iff]; exact hp k
end AddSubgroup
end PolyFormParameterStarRing

section OreSubmonoidLe
namespace OreLocalization
/-- Any ring homomorphism `φ : R[S₁⁻¹] →+* R[S₂⁻¹]` over `S₁ ≤ S₂` commuting with
`OreLocalization.numeratorRingHom` sends `r /ₒ s` to `r /ₒ ⟨s, h s.2⟩`. -/
theorem map_oreDiv_of_numeratorRingHom_eq {R : Type*} [Semiring R] {S₁ S₂ : Submonoid R}
    [OreSet S₁] [OreSet S₂] (h : S₁ ≤ S₂) (φ : R[S₁⁻¹] →+* R[S₂⁻¹])
    (hφ : ∀ a : R, φ (numeratorRingHom (S := S₁) a) = numeratorRingHom (S := S₂) a)
    (r : R) (s : S₁) : φ (r /ₒ s) = r /ₒ ⟨(s : R), h s.property⟩ := by
  rw [submonoidLeRingHom_unique h φ hφ, submonoidLeRingHom_oreDiv]

/-- Negating an Ore fraction negates its numerator: `-(a /ₒ s) = (-a) /ₒ s`. -/
theorem neg_oreDiv {R : Type*} [Ring R] {S : Submonoid R} [OreSet S] (a : R) (s : S) :
    -(a /ₒ s : R[S⁻¹]) = (-a) /ₒ s := OreLocalization.neg_def a s

/-- Over a central Ore submonoid `S ⊆ R`, fractions multiply coordinatewise. -/
theorem oreDiv_mul_oreDiv_of_isCentralSubmonoid {R : Type*} [Monoid R] {S : Submonoid R}
    [OreSet S] (hS_cent : IsCentralSubmonoid S) (a b : R) (s₁ s₂ : S) :
    (a /ₒ s₁ : R[S⁻¹]) * (b /ₒ s₂) = (a * b) /ₒ (s₁ * s₂) := by
  have hst : s₁ * s₂ = s₂ * s₁ := Subtype.ext (hS_cent.mul_comm s₁.property (s₂ : R))
  rw [oreDiv_mul_char a b s₁ s₂ a s₂ (hS_cent.mul_comm s₂.property a), hst]

private lemma mul_sq_comm_cent {R : Type*} [Ring R] {S : Submonoid R}
    (hS_cent : IsCentralSubmonoid S) (s t : S) :
    (t : R) * ((s : R) * (s : R)) * (t : R) = ((s : R) * (t : R)) * ((s : R) * (t : R)) := by
  calc (t : R) * ((s : R) * (s : R)) * (t : R)
      = (s : R) * ((s : R) * (t : R)) * (t : R) := by
          rw [hS_cent.mul_comm t.property ((s : R) * (s : R))]; noncomm_ring
    _ = (s : R) * ((t : R) * (s : R)) * (t : R) := by rw [hS_cent.mul_comm s.property (t : R)]
    _ = ((s : R) * (t : R)) * ((s : R) * (t : R)) := by noncomm_ring
end OreLocalization
end OreSubmonoidLe

section OreLocalizationFormParameter
namespace OreLocalization
section SemiringStar
variable {R : Type*} [Semiring R] [StarRing R]

/-- Over a central self-adjoint Ore submonoid `S ⊆ R`, any `StarRing` structure on `R[S⁻¹]`
agreeing with `OreLocalization.starOfSelfAdjoint` satisfies `star (a /ₒ s) = star a /ₒ s`. -/
theorem star_oreDiv_of_central_selfAdjoint {S : Submonoid R} [OreSet S]
    (hS_cent : IsCentralSubmonoid S) (hS_sa : IsSelfAdjointSubmonoid S) [StarRing R[S⁻¹]]
    (hstar : ∀ x : R[S⁻¹], star x = starOfSelfAdjoint hS_sa x) (a : R) (s : S) :
    star (a /ₒ s) = star a /ₒ s := by
  rw [hstar, starOfSelfAdjoint_oreDiv_of_central hS_sa hS_cent.le_center]

/-- Over a self-adjoint Ore submonoid `S ⊆ R`, `OreLocalization.numeratorRingHom` commutes with any
`StarRing` structure on `R[S⁻¹]` agreeing with `OreLocalization.starOfSelfAdjoint`. -/
theorem numeratorRingHom_star {S : Submonoid R} [OreSet S]
    (hS_sa : IsSelfAdjointSubmonoid S) [StarRing R[S⁻¹]]
    (hstar : ∀ x : R[S⁻¹], star x = starOfSelfAdjoint hS_sa x) (a : R) :
    numeratorRingHom (S := S) (star a) = star (numeratorRingHom (S := S) a) := by
  rw [numeratorRingHom_apply, numeratorRingHom_apply, hstar, starOfSelfAdjoint_oreDiv,
    ← OreLocalization.one_def, mul_one]

/-- Over an inclusion `S₁ ≤ S₂` of central self-adjoint Ore submonoids, any ring homomorphism
`φ : R[S₁⁻¹] →+* R[S₂⁻¹]` commuting with `OreLocalization.numeratorRingHom` preserves `star`. -/
theorem map_star_of_numeratorRingHom_eq {S₁ S₂ : Submonoid R} [OreSet S₁] [OreSet S₂]
    (h : S₁ ≤ S₂) (hS₁_cent : IsCentralSubmonoid S₁) (hS₁_sa : IsSelfAdjointSubmonoid S₁)
    (hS₂_cent : IsCentralSubmonoid S₂) (hS₂_sa : IsSelfAdjointSubmonoid S₂)
    [StarRing R[S₁⁻¹]] [StarRing R[S₂⁻¹]]
    (hstar₁ : ∀ y : R[S₁⁻¹], star y = starOfSelfAdjoint hS₁_sa y)
    (hstar₂ : ∀ z : R[S₂⁻¹], star z = starOfSelfAdjoint hS₂_sa z)
    (φ : R[S₁⁻¹] →+* R[S₂⁻¹])
    (hφ : ∀ a : R, φ (numeratorRingHom (S := S₁) a) = numeratorRingHom (S := S₂) a)
    (x : R[S₁⁻¹]) : φ (star x) = star (φ x) := by
  induction x using OreLocalization.ind with | _ r s =>
  rw [star_oreDiv_of_central_selfAdjoint hS₁_cent hS₁_sa hstar₁ r s,
    map_oreDiv_of_numeratorRingHom_eq h φ hφ, map_oreDiv_of_numeratorRingHom_eq h φ hφ,
    star_oreDiv_of_central_selfAdjoint hS₂_cent hS₂_sa hstar₂ r ⟨(s : R), h s.property⟩]
end SemiringStar

section RingStar
variable {R : Type*} [Ring R] [StarRing R]

private lemma star_prod_self_eq {S : Submonoid R} (hS_cent : IsCentralSubmonoid S)
    (hS_sa : IsSelfAdjointSubmonoid S) (s₁ s₂ : S) :
    star ((s₁ * s₂ : S) : R) * ((s₁ * s₂ : S) : R) =
      (star (s₂ : R) * (s₂ : R)) * (star (s₁ : R) * (s₁ : R)) := by
  rw [hS_sa (s₁ * s₂), hS_sa s₁, hS_sa s₂]; simp only [Submonoid.coe_mul]
  calc (s₁ : R) * (s₂ : R) * ((s₁ : R) * (s₂ : R))
      = (s₁ : R) * ((s₂ : R) * (s₁ : R)) * (s₂ : R) := by noncomm_ring
    _ = ((s₁ : R) * (s₁ : R)) * ((s₂ : R) * (s₂ : R)) := by
          rw [hS_cent.mul_comm s₂.property (s₁ : R)]; noncomm_ring
    _ = ((s₂ : R) * (s₂ : R)) * ((s₁ : R) * (s₁ : R)) :=
          hS_cent.mul_comm (s₁ * s₁).property ((s₂ : R) * (s₂ : R))

private lemma star_self_mul_eq_conj {S : Submonoid R} (hS_cent : IsCentralSubmonoid S)
    (hS_sa : IsSelfAdjointSubmonoid S) (s : S) (a : R) :
    (star (s : R) * (s : R)) * a = star (s : R) * a * (s : R) := by
  calc (star (s : R) * (s : R)) * a = (s : R) * ((s : R) * a) := by rw [hS_sa s, mul_assoc]
    _ = (s : R) * (a * (s : R)) := by rw [hS_cent.mul_comm s.property a]
    _ = star (s : R) * a * (s : R) := by rw [hS_sa s, mul_assoc]

/-- Bak's localized form subgroup `{a /ₒ (star s * s) | a ∈ Λ, s ∈ S}` in `R[S⁻¹]` over a central
self-adjoint Ore submonoid `S ⊆ R`. -/
def formParameter {S : Submonoid R} [OreSet S] (hS_cent : IsCentralSubmonoid S)
    (hS_sa : IsSelfAdjointSubmonoid S) (Λ : AddSubgroup R)
    (hconj : ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ) : AddSubgroup R[S⁻¹] where
  carrier := {x : R[S⁻¹] | ∃ a ∈ Λ, ∃ s : S,
    x = a /ₒ ⟨star (s : R) * (s : R), by rw [hS_sa s]; exact (s * s).property⟩}
  zero_mem' := ⟨0, Λ.zero_mem, 1, by simp⟩
  add_mem' {x₁ x₂} hx₁ hx₂ := by
    rcases hx₁ with ⟨a₁, ha₁, s₁, rfl⟩; rcases hx₂ with ⟨a₂, ha₂, s₂, rfl⟩
    let d₁ : S := ⟨star (s₁ : R) * (s₁ : R), by rw [hS_sa s₁]; exact (s₁ * s₁).property⟩
    let d₂ : S := ⟨star (s₂ : R) * (s₂ : R), by rw [hS_sa s₂]; exact (s₂ * s₂).property⟩
    refine ⟨star (s₂ : R) * a₁ * (s₂ : R) + star (s₁ : R) * a₂ * (s₁ : R),
      Λ.add_mem (hconj a₁ ha₁ (s₂ : R)) (hconj a₂ ha₂ (s₁ : R)), s₁ * s₂, ?_⟩
    have hd12 :
        (⟨star ((s₁ * s₂ : S) : R) * ((s₁ * s₂ : S) : R),
          by rw [hS_sa (s₁ * s₂)]; exact ((s₁ * s₂) * (s₁ * s₂)).property⟩ : S) = d₂ * d₁ :=
      Subtype.ext (star_prod_self_eq hS_cent hS_sa s₁ s₂)
    have hadd := oreDiv_add_char (r := a₁) (r' := a₂) d₁ d₂ (d₁ : R) d₂
      (hS_cent.mul_comm d₂.property (d₁ : R))
    simp only [Submonoid.smul_def, smul_eq_mul, d₁, d₂,
      star_self_mul_eq_conj hS_cent hS_sa] at hadd
    rw [hd12]; exact hadd
  neg_mem' {x} hx := by rcases hx with ⟨a, ha, s, rfl⟩; exact ⟨-a, Λ.neg_mem ha, s, neg_oreDiv a _⟩

/-- Explicit carrier description of `OreLocalization.formParameter`. -/
lemma formParameter_def {S : Submonoid R} [OreSet S] (hS_cent : IsCentralSubmonoid S)
    (hS_sa : IsSelfAdjointSubmonoid S) (Λ : AddSubgroup R)
    (hconj : ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ) :
    (formParameter hS_cent hS_sa Λ hconj : Set R[S⁻¹]) =
      {x : R[S⁻¹] | ∃ a ∈ Λ, ∃ s : S,
        x = a /ₒ ⟨star (s : R) * (s : R), by rw [hS_sa s]; exact (s * s).property⟩} := rfl

/-- Membership characterization for `OreLocalization.formParameter`: `x ∈ R[S⁻¹]` lies in the
localized form parameter if and only if `x = a /ₒ (star s * s)` for some `a ∈ Λ` and `s : S`. -/
@[simp, grind =] lemma mem_formParameter_iff {S : Submonoid R} [OreSet S]
    (hS_cent : IsCentralSubmonoid S) (hS_sa : IsSelfAdjointSubmonoid S) (Λ : AddSubgroup R)
    (hconj : ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ) {x : R[S⁻¹]} :
    x ∈ formParameter hS_cent hS_sa Λ hconj ↔
      ∃ a ∈ Λ, ∃ s : S,
        x = a /ₒ ⟨star (s : R) * (s : R), by rw [hS_sa s]; exact (s * s).property⟩ := Iff.rfl

/-- Membership characterization for `OreLocalization.formParameter` via squared denominators. -/
lemma mem_formParameter_iff_exists_sq {S : Submonoid R} [OreSet S]
    (hS_cent : IsCentralSubmonoid S) (hS_sa : IsSelfAdjointSubmonoid S) (Λ : AddSubgroup R)
    (hconj : ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ) {x : R[S⁻¹]} :
    x ∈ formParameter hS_cent hS_sa Λ hconj ↔ ∃ a ∈ Λ, ∃ s : S, x = a /ₒ (s * s) := by
  rw [mem_formParameter_iff]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ exists_congr fun s ↦ ?_
  have hs : (⟨star (s : R) * (s : R), by rw [hS_sa s]; exact (s * s).property⟩ : S) = s * s :=
    Subtype.ext (by dsimp; rw [hS_sa s])
  rw [hs]

/-- Canonical inclusion of `Λ` into `OreLocalization.formParameter`. -/
theorem numeratorRingHom_mem_formParameter {S : Submonoid R} [OreSet S]
    (hS_cent : IsCentralSubmonoid S) (hS_sa : IsSelfAdjointSubmonoid S) (Λ : AddSubgroup R)
    (hconj : ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ) {a : R} (ha : a ∈ Λ) :
    numeratorRingHom (S := S) a ∈ formParameter hS_cent hS_sa Λ hconj := by
  rw [mem_formParameter_iff_exists_sq]
  exact ⟨a, ha, 1, by rw [mul_one, numeratorRingHom_apply]⟩

/-- If `ε` is a symmetry element on `R` and `S ⊆ R` is a self-adjoint Ore submonoid, then
`numeratorRingHom ε` is a symmetry element on `R[S⁻¹]` under `OreLocalization.starOfSelfAdjoint`. -/
theorem isLambdaSymmetry_numeratorRingHom {S : Submonoid R} [OreSet S]
    (hS_sa : IsSelfAdjointSubmonoid S) [StarRing R[S⁻¹]]
    (hstar : ∀ x : R[S⁻¹], star x = starOfSelfAdjoint hS_sa x)
    {ε : R} (hε : StarAlgebra.IsLambdaSymmetry R ε) :
    StarAlgebra.IsLambdaSymmetry R[S⁻¹] (numeratorRingHom (S := S) ε) := by
  rw [StarAlgebra.isLambdaSymmetry_iff]
  exact ⟨numeratorRingHom_mem_center hε.mem_center,
    by rw [← numeratorRingHom_star hS_sa hstar, ← map_mul, hε.mul_star, map_one]⟩

/-- Over a central self-adjoint Ore submonoid `S ⊆ R`, `OreLocalization.formParameter` induces a
`numeratorRingHom ε`-form parameter on `R[S⁻¹]` under `OreLocalization.starOfSelfAdjoint`. -/
theorem isFormParameter_formParameter {S : Submonoid R} [OreSet S]
    (hS_cent : IsCentralSubmonoid S) (hS_sa : IsSelfAdjointSubmonoid S)
    [StarRing R[S⁻¹]] (hstar : ∀ x : R[S⁻¹], star x = starOfSelfAdjoint hS_sa x)
    {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) :
    (formParameter hS_cent hS_sa Λ (fun _ ha x ↦ hΛ.conj_mem ha x)).IsFormParameter
      (numeratorRingHom (S := S) ε) := by
  rw [AddSubgroup.isFormParameter_iff]
  refine ⟨isLambdaSymmetry_numeratorRingHom hS_sa hstar hΛ.isLambdaSymmetry, ?_, ?_, ?_⟩
  · intro y hy; rcases AddSubgroup.mem_minSymm_iff.mp hy with ⟨q, rfl⟩
    induction q using OreLocalization.ind with | _ r s =>
    rw [mem_formParameter_iff_exists_sq]
    refine ⟨(s : R) * r - ε * star ((s : R) * r), hΛ.sub_mul_star_mem ((s : R) * r), s, ?_⟩
    have hsr : ((s : R) * r) /ₒ (s * s) = r /ₒ s := by
      simpa only [Submonoid.smul_def, smul_eq_mul] using (OreLocalization.expand' r s s).symm
    have hmul_eps :
        numeratorRingHom (S := S) ε * star (r /ₒ s) =
          (ε * star ((s : R) * r)) /ₒ (s * s) := by
      rw [star_oreDiv_of_central_selfAdjoint hS_cent hS_sa hstar r s, numeratorRingHom_apply,
        oreDiv_mul_oreDiv_of_isCentralSubmonoid hS_cent, one_mul, StarMul.star_mul, hS_sa s]
      have hexp := OreLocalization.expand' (ε * star r) s s
      rw [Submonoid.smul_def, smul_eq_mul] at hexp; rw [hexp]; congr 1
      rw [← mul_assoc, hS_cent.mul_comm s.property ε, mul_assoc, hS_cent.mul_comm s.property
          (star r)]
    rw [hmul_eps, ← hsr, sub_eq_add_neg, neg_oreDiv, add_oreDiv, ← sub_eq_add_neg]
  · intro x hx; rw [mem_formParameter_iff_exists_sq] at hx
    rcases hx with ⟨a, ha, s, rfl⟩
    rw [AddSubgroup.mem_maxSymm_iff,
      star_oreDiv_of_central_selfAdjoint hS_cent hS_sa hstar a (s * s), numeratorRingHom_apply,
      oreDiv_mul_oreDiv_of_isCentralSubmonoid hS_cent, one_mul, neg_oreDiv,
      ← hΛ.eq_neg_mul_star ha]
  · intro x hx q; rw [mem_formParameter_iff_exists_sq] at hx ⊢
    rcases hx with ⟨a, ha, s, rfl⟩
    induction q using OreLocalization.ind with | _ r t =>
    refine ⟨star r * a * r, hΛ.conj_mem ha r, s * t, ?_⟩
    rw [star_oreDiv_of_central_selfAdjoint hS_cent hS_sa hstar r t,
      oreDiv_mul_oreDiv_of_isCentralSubmonoid hS_cent,
      oreDiv_mul_oreDiv_of_isCentralSubmonoid hS_cent]
    exact congrArg _ (Subtype.ext (mul_sq_comm_cent hS_cent s t))

/-- Universal lifting property for localized form parameters along
`OreLocalization.universalHom`. -/
theorem universalHom_mem_of_mem_formParameter {T : Type*} [Ring T] [StarRing T] {S : Submonoid R}
    [OreSet S] (hS_cent : IsCentralSubmonoid S) (hS_sa : IsSelfAdjointSubmonoid S)
    (Λ : AddSubgroup R) (hconj : ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ) (φ : R →+* T)
    (hφ_star : ∀ r : R, φ (star r) = star (φ r)) (φS : S →* Tˣ)
    (hφS : ∀ s : S, φ (s : R) = φS s)
    (hφS_cent : ∀ s : S, ((φS s : Tˣ) : T) ∈ Subring.center T) {Λ_T : AddSubgroup T}
    (hΛ_map : ∀ a ∈ Λ, φ a ∈ Λ_T) (hconj_T : ∀ b ∈ Λ_T, ∀ y : T, star y * b * y ∈ Λ_T)
    {x : R[S⁻¹]} (hx : x ∈ formParameter hS_cent hS_sa Λ hconj) :
    universalHom φ φS hφS x ∈ Λ_T := by
  rw [mem_formParameter_iff_exists_sq] at hx; rcases hx with ⟨a, ha, s, rfl⟩
  rw [universalHom_apply, map_mul, mul_inv_rev, Units.val_mul]
  let u : Tˣ := φS s
  have hu_sa : star (u : T) = (u : T) := by
    dsimp only [u]; rw [← hφS s, ← hφ_star (s : R), hS_sa s]
  have hinv_sa : star (↑u⁻¹ : T) = (↑u⁻¹ : T) := by
    have h1 : (u : T) * star (↑u⁻¹ : T) = 1 := by
      rw [← hu_sa, ← StarMul.star_mul, Units.inv_mul, star_one]
    rw [← one_mul (star (↑u⁻¹ : T)), ← Units.inv_mul u, mul_assoc, h1, mul_one]
  have hinv_comm : (↑u⁻¹ : T) * φ a = φ a * (↑u⁻¹ : T) := by
    calc (↑u⁻¹ : T) * φ a
        = (↑u⁻¹ : T) * ((φ a * (u : T)) * (↑u⁻¹ : T)) := by
            nth_rw 1 [← mul_one (φ a), ← Units.mul_inv u]; noncomm_ring
      _ = ((↑u⁻¹ : T) * (u : T)) * (φ a * (↑u⁻¹ : T)) := by
            rw [Subring.mem_center_iff.mp (hφS_cent s) (φ a)]; noncomm_ring
      _ = φ a * (↑u⁻¹ : T) := by rw [Units.inv_mul, one_mul]
  have heq : (↑(φS s)⁻¹ * ↑(φS s)⁻¹ : T) * φ a = star (↑u⁻¹ : T) * φ a * (↑u⁻¹ : T) := by
    dsimp only [u]; rw [mul_assoc, hinv_comm, hinv_sa, mul_assoc]
  rw [heq]; exact hconj_T (φ a) (hΛ_map a ha) (↑u⁻¹ : T)

/-- Submonoid-inclusion functoriality of `OreLocalization.formParameter` over `S₁ ≤ S₂`. -/
theorem map_mem_formParameter_of_numeratorRingHom_eq {S₁ S₂ : Submonoid R} [OreSet S₁] [OreSet S₂]
    (h : S₁ ≤ S₂) (hS₁_cent : IsCentralSubmonoid S₁) (hS₁_sa : IsSelfAdjointSubmonoid S₁)
    (hS₂_cent : IsCentralSubmonoid S₂) (hS₂_sa : IsSelfAdjointSubmonoid S₂) (Λ : AddSubgroup R)
    (hconj : ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ) (φ : R[S₁⁻¹] →+* R[S₂⁻¹])
    (hφ : ∀ a : R, φ (numeratorRingHom (S := S₁) a) = numeratorRingHom (S := S₂) a)
    {x : R[S₁⁻¹]} (hx : x ∈ formParameter hS₁_cent hS₁_sa Λ hconj) :
    φ x ∈ formParameter hS₂_cent hS₂_sa Λ hconj := by
  rcases (mem_formParameter_iff_exists_sq hS₁_cent hS₁_sa Λ hconj).mp hx with ⟨a, ha, s, rfl⟩
  exact (mem_formParameter_iff_exists_sq hS₂_cent hS₂_sa Λ hconj).mpr
    ⟨a, ha, ⟨(s : R), h s.property⟩, map_oreDiv_of_numeratorRingHom_eq h φ hφ a (s * s)⟩
end RingStar
end OreLocalization
end OreLocalizationFormParameter

section OreLocalizationDenomClearing
namespace OreLocalization
variable {R : Type*} [Ring R] [StarRing R]

/-- Common-denominator clearing for `P ∈ Λ_S[X] ≤ (R[S⁻¹])[X]`: there exist `s ∈ S` and
`q ∈ Λ[X]` with `C (numeratorRingHom (star s * s)) * P = Polynomial.map numeratorRingHom q`. -/
theorem exists_clear_denom_mem_polyFormParameter {S : Submonoid R} [OreSet S]
    (hS_cent : IsCentralSubmonoid S) (hS_sa : IsSelfAdjointSubmonoid S)
    (Λ : AddSubgroup R) (hconj : ∀ a ∈ Λ, ∀ x : R, star x * a * x ∈ Λ)
    {P : Polynomial R[S⁻¹]}
    (hP : P ∈ (formParameter hS_cent hS_sa Λ hconj).polyFormParameter) :
    ∃ (s : S) (q : Polynomial R), q ∈ Λ.polyFormParameter ∧
      Polynomial.C (numeratorRingHom (S := S) (star (s : R) * (s : R))) * P =
        Polynomial.map (numeratorRingHom (S := S)) q := by
  classical
  have hfin :
      ∀ B : Finset ℕ, ∃ (s : S) (q : Polynomial R), q ∈ Λ.polyFormParameter ∧
        Polynomial.C (numeratorRingHom (S := S) (star (s : R) * (s : R))) *
          (∑ k ∈ B, Polynomial.monomial k (P.coeff k)) =
            Polynomial.map (numeratorRingHom (S := S)) q := fun B ↦ by
    induction B using Finset.induction with
    | empty => exact ⟨1, 0, Λ.polyFormParameter.zero_mem, by simp⟩
    | @insert n B hn ih =>
      rcases ih with ⟨s₁, q₁, hq₁, heq₁⟩
      rcases (mem_formParameter_iff_exists_sq hS_cent hS_sa Λ hconj).mp (hP n) with
        ⟨a, ha, s₂, hcoeff_eq⟩
      refine ⟨s₁ * s₂, Polynomial.monomial n (star (s₁ : R) * a * (s₁ : R)) +
        Polynomial.C (star (s₂ : R) * (s₂ : R)) * q₁, ?_, ?_⟩
      · refine Λ.polyFormParameter.add_mem ?_ fun k ↦ ?_
        · rw [AddSubgroup.monomial_mem_polyFormParameter_iff]; exact hconj a ha (s₁ : R)
        · rw [Polynomial.coeff_C_mul, star_self_mul_eq_conj hS_cent hS_sa]
          exact hconj (q₁.coeff k) (hq₁ k) (s₂ : R)
      · have hs12 := star_prod_self_eq hS_cent hS_sa s₁ s₂
        rw [Finset.sum_insert hn, mul_add, Polynomial.map_add]; congr 1
        · rw [hcoeff_eq, Polynomial.C_mul_monomial, Polynomial.map_monomial]; congr 1
          have hs12' :
              star ((s₁ * s₂ : S) : R) * ((s₁ * s₂ : S) : R) =
                ((s₁ : R) * (s₁ : R)) * ((s₂ * s₂ : S) : R) := by
            rw [hs12, hS_sa s₁, hS_sa s₂, Submonoid.coe_mul]
            exact hS_cent.mul_comm (s₂ * s₂).property ((s₁ : R) * (s₁ : R))
          rw [hs12', ← star_self_mul_eq_conj hS_cent hS_sa s₁ a, hS_sa s₁, map_mul, mul_assoc,
            numeratorRingHom_coe_mul_oreDiv, ← map_mul]
        · rw [hs12, map_mul, Polynomial.C_mul, mul_assoc, heq₁, Polynomial.map_mul,
            Polynomial.map_C]
  rcases hfin P.support with ⟨s, q, hq, heq⟩
  have hP_eq : (∑ k ∈ P.support, Polynomial.monomial k (P.coeff k)) = P := by
    ext m; rw [Polynomial.finsetSum_coeff]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m (fun b _ hb ↦ Polynomial.coeff_monomial_of_ne _ hb.symm)
        (fun hnot ↦ False.elim (hnot hm)), Polynomial.coeff_monomial_same]
    · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hm]
      exact fun b hb ↦ Polynomial.coeff_monomial_of_ne (P.coeff b) fun h ↦ hm (h ▸ hb)
  exact ⟨s, q, hq, hP_eq ▸ heq⟩

/-- Degree-scaled denominator clearing for `P ∈ Λ_S[X]`: there exist `s ∈ S` and `q ∈ Λ[X]` with
`numeratorRingHom ((star s * s) ^ k) * P.coeff k = numeratorRingHom (q.coeff k)` for `k ≥ 1`. -/
theorem exists_pow_clear_denom_mem_polyFormParameter {S : Submonoid R} [OreSet S]
    (hS_cent : IsCentralSubmonoid S) (hS_sa : IsSelfAdjointSubmonoid S)
    {ε : R} {Λ : AddSubgroup R} (hΛ : Λ.IsFormParameter ε) {P : Polynomial R[S⁻¹]}
    (hP : P ∈ (formParameter hS_cent hS_sa Λ (fun _ ha x ↦ hΛ.conj_mem ha x)).polyFormParameter) :
    ∃ (s : S) (q : Polynomial R), q ∈ Λ.polyFormParameter ∧
      ∀ k : ℕ, 1 ≤ k →
        numeratorRingHom (S := S) ((star (s : R) * (s : R)) ^ k) * P.coeff k =
          numeratorRingHom (S := S) (q.coeff k) := by
  rcases exists_clear_denom_mem_polyFormParameter hS_cent hS_sa Λ
    (fun _ ha x ↦ hΛ.conj_mem ha x) hP with ⟨s, q₀, hq₀, hclear⟩
  let u : R := star (s : R) * (s : R)
  have hu_sq : u = (s : R) ^ 2 := by dsimp only [u]; rw [hS_sa s, sq]
  have hu_form : u ∈ Λ.formScalarSubring :=
    hu_sq ▸ hΛ.sq_mem_formScalarSubring (hS_cent.mem_subringCenter s.property) (hS_sa s)
  let q : Polynomial R := q₀.sum fun k a ↦
    if k = 0 then 0 else Polynomial.monomial k (u ^ (k - 1) * a)
  refine ⟨s, q, ?_, fun k hk ↦ ?_⟩
  · dsimp only [q]; rw [Polynomial.sum_def]
    refine AddSubgroup.sum_mem Λ.polyFormParameter fun k _ ↦ ?_
    split_ifs
    · exact Λ.polyFormParameter.zero_mem
    · rw [AddSubgroup.monomial_mem_polyFormParameter_iff]
      exact (AddSubgroup.mem_formScalarSubring_iff.mp
        (Λ.formScalarSubring.pow_mem hu_form (k - 1))).2.2 (q₀.coeff k) (hq₀ k)
  · have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
    have hcoeff :
        numeratorRingHom (S := S) u * P.coeff k = numeratorRingHom (S := S) (q₀.coeff k) := by
      simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_map, u] using
        congrArg (fun f ↦ f.coeff k) hclear
    have hq : q.coeff k = u ^ (k - 1) * q₀.coeff k := by
      classical
      dsimp only [q]; rw [Polynomial.coeff_sum, Polynomial.sum_def, Finset.sum_eq_single k]
      · rw [ite_eq_right hk0, Polynomial.coeff_monomial_same]
      · intro b _ hb; split_ifs
        exacts [Polynomial.coeff_zero k, Polynomial.coeff_monomial_of_ne _ hb.symm]
      · intro hn
        rw [Polynomial.notMem_support_iff.mp hn, mul_zero, ite_eq_right hk0,
          Polynomial.monomial_zero_right, Polynomial.coeff_zero]
    cases k with
    | zero => contradiction
    | succ m => rw [hq, Nat.add_sub_cancel, pow_succ, map_mul, mul_assoc, hcoeff, ← map_mul]
end OreLocalization
end OreLocalizationDenomClearing

section NonVacuityWitnesses
open scoped Matrix

private abbrev MatTwoInt := Matrix (Fin 2) (Fin 2) ℤ

private def matE01 : MatTwoInt := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private lemma mat_mul_ne_comm : ∃ x y : MatTwoInt, x * y ≠ y * x := by
  refine ⟨matE01, star matE01, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0
  simp [matE01, Matrix.mul_apply, Matrix.star_apply] at h00

private lemma skewElem_mem_minSymm :
    matE01 - (1 : MatTwoInt) * star matE01 ∈ AddSubgroup.minSymm MatTwoInt (1 : MatTwoInt) :=
  AddSubgroup.sub_mul_star_mem_minSymm (1 : MatTwoInt) matE01

private lemma skewElem_ne_zero : matE01 - (1 : MatTwoInt) * star matE01 ≠ 0 := fun h ↦ by
  have h01 := congr_fun (congr_fun h 0) 1; simp [matE01, Matrix.star_apply] at h01

private lemma two_mat_zero_zero : (2 : MatTwoInt) 0 0 = 2 := by
  rw [(by norm_num : (2 : MatTwoInt) = 1 + 1), Matrix.add_apply]; decide

private lemma two_mat_isRegularSubmonoid :
    OreLocalization.IsRegularSubmonoid (Submonoid.powers (2 : MatTwoInt)) := by
  rw [OreLocalization.isRegularSubmonoid_iff]; rintro _ ⟨n, rfl⟩
  have htwo_reg : IsRegular (2 : MatTwoInt) := by
    refine ⟨fun M₁ M₂ h ↦ ?_, fun M₁ M₂ h ↦ ?_⟩
    · ext i j; have hij := congr_fun (congr_fun h i) j; dsimp only at hij
      have h2l : ∀ M : MatTwoInt, ((2 : MatTwoInt) * M) i j = 2 * M i j := fun M ↦ by
        rw [(by norm_num : (2 : MatTwoInt) = 1 + 1), add_mul, one_mul, Matrix.add_apply, two_mul]
      rw [h2l, h2l] at hij; omega
    · ext i j; have hij := congr_fun (congr_fun h i) j; dsimp only at hij
      have h2r : ∀ M : MatTwoInt, (M * (2 : MatTwoInt)) i j = 2 * M i j := fun M ↦ by
        rw [(by norm_num : (2 : MatTwoInt) = 1 + 1), mul_add, mul_one, Matrix.add_apply, two_mul]
      rw [h2r, h2r] at hij; omega
  exact (htwo_reg.pow n).mem_nonZeroDivisors

private def powersTwoMat : Submonoid MatTwoInt := Submonoid.powers (2 : MatTwoInt)

private lemma powersTwoMat_cent : OreLocalization.IsCentralSubmonoid powersTwoMat :=
  OreLocalization.IsCentralSubmonoid.powers fun M ↦ by noncomm_ring

private lemma powersTwoMat_sa : OreLocalization.IsSelfAdjointSubmonoid powersTwoMat :=
  OreLocalization.IsSelfAdjointSubmonoid.powers (by simp [IsSelfAdjoint])

private lemma powersTwoMat_nontrivial : Nontrivial powersTwoMat := by
  refine ⟨⟨⟨1, 0, pow_zero 2⟩, ⟨2, 1, pow_one 2⟩, fun h ↦ ?_⟩⟩
  have h00 := congr_fun (congr_fun (Subtype.mk.inj h) 0) 0
  rw [two_mat_zero_zero, Matrix.one_apply_eq] at h00; omega

private lemma powersTwoMat_numeratorHom_inj :
    @Function.Injective MatTwoInt (@OreLocalization _ _ powersTwoMat powersTwoMat_cent.oreSet
      MatTwoInt _) (@OreLocalization.numeratorRingHom _ _ powersTwoMat powersTwoMat_cent.oreSet) :=
  @OreLocalization.numeratorHom_inj _ _ powersTwoMat powersTwoMat_cent.oreSet
    two_mat_isRegularSubmonoid.le_nonZeroDivisorsLeft

private lemma powersTwoMat_loc_nontrivial :
    Nontrivial (@OreLocalization _ _ powersTwoMat powersTwoMat_cent.oreSet MatTwoInt _) := by
  let : OreLocalization.OreSet powersTwoMat := powersTwoMat_cent.oreSet
  exact ⟨⟨0, 1, fun h01 ↦ zero_ne_one
    (powersTwoMat_numeratorHom_inj ((map_zero _).trans (h01.trans (map_one _).symm)))⟩⟩

namespace AddSubgroup
/-- Positive noncommutative `[Nontrivial]` witness for `AddSubgroup.polyFormParameter` and
`AddSubgroup.IsFormParameter.polyFormParameter` on `M₂(ℤ)[X]` under matrix transpose. -/
theorem exists_polyFormParameter_isFormParameter :
    ∃ (B : Type) (instRing : Ring B) (instStar : StarRing B),
      (∃ x y : B, x * y ≠ y * x) ∧
      ∃ (ε : B) (Λ : AddSubgroup B),
        Nontrivial Λ.polyFormParameter ∧
        @IsFormParameter (Polynomial B) _ (@Polynomial.instStarRing B instRing.toSemiring instStar)
          (Polynomial.C ε) Λ.polyFormParameter := by
  let Λ := minSymm MatTwoInt (1 : MatTwoInt)
  have hΛ : Λ.IsFormParameter (1 : MatTwoInt) :=
    StarAlgebra.isLambdaSymmetry_one.isFormParameter_minSymm
  let p : Polynomial MatTwoInt := Polynomial.monomial 1 (matE01 - (1 : MatTwoInt) * star matE01)
  have hp_mem : p ∈ Λ.polyFormParameter :=
    monomial_mem_polyFormParameter_iff.mpr skewElem_mem_minSymm
  have hp_ne : (⟨0, Λ.polyFormParameter.zero_mem⟩ : Λ.polyFormParameter) ≠ ⟨p, hp_mem⟩ := fun h ↦ by
    have hc := congrArg (fun f : Polynomial MatTwoInt ↦ f.coeff 1) (congrArg Subtype.val h)
    rw [Polynomial.coeff_zero, Polynomial.coeff_monomial_same] at hc
    exact skewElem_ne_zero hc.symm
  exact ⟨MatTwoInt, inferInstance, inferInstance, mat_mul_ne_comm, 1, Λ,
    ⟨⟨⟨0, Λ.polyFormParameter.zero_mem⟩, ⟨p, hp_mem⟩, hp_ne⟩⟩, hΛ.polyFormParameter⟩

/-- Negative noncommutative `[Nontrivial]` witness for `AddSubgroup.polyFormParameter`: on
`M₂(ℤ)[X]` under matrix transpose, `X` does not lie in `(minSymm M₂(ℤ) 1)[X]`. -/
theorem exists_notMem_polyFormParameter :
    ∃ (B : Type) (instRing : Ring B) (instStar : StarRing B),
      Nontrivial B ∧
      ∃ (ε : B) (Λ : AddSubgroup B) (q : Polynomial B),
        @IsFormParameter B instRing instStar ε Λ ∧ q ∉ Λ.polyFormParameter := by
  let Λ := minSymm MatTwoInt (1 : MatTwoInt)
  have hΛ : Λ.IsFormParameter (1 : MatTwoInt) :=
    StarAlgebra.isLambdaSymmetry_one.isFormParameter_minSymm
  refine ⟨MatTwoInt, inferInstance, inferInstance, inferInstance, 1, Λ, Polynomial.X, hΛ,
    fun hX ↦ ?_⟩
  have h1 : (1 : MatTwoInt) ∈ Λ := by simpa using mem_polyFormParameter_iff.mp hX 1
  have heq := hΛ.eq_neg_mul_star h1; rw [star_one, mul_one] at heq
  have h00 := congr_fun (congr_fun heq 0) 0; simp at h00
end AddSubgroup

namespace OreLocalization
private lemma minSymm_mat_isFormParameter :
    (AddSubgroup.minSymm MatTwoInt (1 : MatTwoInt)).IsFormParameter (1 : MatTwoInt) :=
  StarAlgebra.isLambdaSymmetry_one.isFormParameter_minSymm

private def locFormParamMat :
    AddSubgroup (@OreLocalization _ _ powersTwoMat powersTwoMat_cent.oreSet MatTwoInt _) :=
  let _ : OreSet powersTwoMat := powersTwoMat_cent.oreSet
  formParameter powersTwoMat_cent powersTwoMat_sa (AddSubgroup.minSymm MatTwoInt (1 : MatTwoInt))
    fun _ ha x ↦ minSymm_mat_isFormParameter.conj_mem ha x

private lemma locFormParamMat_isFormParameter :
    @AddSubgroup.IsFormParameter
      (@OreLocalization _ _ powersTwoMat powersTwoMat_cent.oreSet MatTwoInt _) _
      (@instStarRingOfSelfAdjoint _ _ _ powersTwoMat powersTwoMat_cent.oreSet powersTwoMat_sa)
      (@numeratorRingHom _ _ powersTwoMat powersTwoMat_cent.oreSet (1 : MatTwoInt))
      locFormParamMat := by
  let _ : OreSet powersTwoMat := powersTwoMat_cent.oreSet
  let _ : StarRing (MatTwoInt[powersTwoMat⁻¹]) := instStarRingOfSelfAdjoint powersTwoMat_sa
  exact isFormParameter_formParameter powersTwoMat_cent powersTwoMat_sa (fun _ ↦ rfl)
    minSymm_mat_isFormParameter

/-- Positive noncommutative `[Nontrivial]` witness for `OreLocalization.formParameter` and
`OreLocalization.isFormParameter_formParameter` on `M₂(ℤ)[{2^n}⁻¹]` under matrix transpose. -/
theorem exists_formParameter_isFormParameter :
    ∃ (B : Type) (instRing : Ring B) (instStar : StarRing B),
      (∃ x y : B, x * y ≠ y * x) ∧
      ∃ (S : Submonoid B) (instOre : OreSet S)
        (hS_cent : @IsCentralSubmonoid B instRing.toMonoid S)
        (hS_sa : @IsSelfAdjointSubmonoid B instRing.toMulOneClass instStar.toStar S)
        (ε : B) (Λ : AddSubgroup B) (hΛ : @AddSubgroup.IsFormParameter B instRing instStar ε Λ),
        Nontrivial S ∧ Nontrivial (@OreLocalization B _ S instOre B _) ∧
        Nontrivial (@formParameter B instRing instStar S instOre hS_cent hS_sa Λ
          (fun _ ha x ↦ hΛ.conj_mem ha x)) ∧
        @AddSubgroup.IsFormParameter (@OreLocalization B _ S instOre B _) _
          (@instStarRingOfSelfAdjoint B instRing.toSemiring instStar S instOre hS_sa)
          (@numeratorRingHom B instRing.toSemiring S instOre ε)
          (@formParameter B instRing instStar S instOre hS_cent hS_sa Λ
            (fun _ ha x ↦ hΛ.conj_mem ha x)) := by
  let _ : OreSet powersTwoMat := powersTwoMat_cent.oreSet
  let a : MatTwoInt := matE01 - (1 : MatTwoInt) * star matE01
  have ha_mem : numeratorRingHom (S := powersTwoMat) a ∈ locFormParamMat :=
    numeratorRingHom_mem_formParameter powersTwoMat_cent powersTwoMat_sa _
      (fun _ ha x ↦ minSymm_mat_isFormParameter.conj_mem ha x) skewElem_mem_minSymm
  have ha_ne : (⟨0, locFormParamMat.zero_mem⟩ : locFormParamMat) ≠
      ⟨numeratorRingHom (S := powersTwoMat) a, ha_mem⟩ := fun h ↦
    skewElem_ne_zero
      (powersTwoMat_numeratorHom_inj ((congrArg Subtype.val h).symm.trans (map_zero _).symm))
  exact ⟨MatTwoInt, inferInstance, inferInstance, mat_mul_ne_comm, powersTwoMat,
    powersTwoMat_cent.oreSet, powersTwoMat_cent, powersTwoMat_sa, 1, _, minSymm_mat_isFormParameter,
    powersTwoMat_nontrivial, powersTwoMat_loc_nontrivial,
    ⟨⟨⟨0, locFormParamMat.zero_mem⟩, ⟨numeratorRingHom (S := powersTwoMat) a, ha_mem⟩, ha_ne⟩⟩,
    locFormParamMat_isFormParameter⟩

/-- Negative noncommutative `[Nontrivial]` witness for `OreLocalization.formParameter`: in
`M₂(ℤ)[{2^n}⁻¹]`, `1` does not belong to `(minSymm M₂(ℤ) 1)_S`. -/
theorem exists_notMem_formParameter :
    ∃ (B : Type) (instRing : Ring B) (instStar : StarRing B) (S : Submonoid B)
      (instOre : OreSet S) (hS_cent : @IsCentralSubmonoid B instRing.toMonoid S)
      (hS_sa : @IsSelfAdjointSubmonoid B instRing.toMulOneClass instStar.toStar S)
      (ε : B) (Λ : AddSubgroup B) (hΛ : @AddSubgroup.IsFormParameter B instRing instStar ε Λ),
      Nontrivial S ∧ Nontrivial (@OreLocalization B _ S instOre B _) ∧
      ∃ q : @OreLocalization B _ S instOre B _,
        q ∉ @formParameter B instRing instStar S instOre hS_cent hS_sa Λ
          (fun _ ha x ↦ hΛ.conj_mem ha x) := by
  let _ : OreSet powersTwoMat := powersTwoMat_cent.oreSet
  let _ : StarRing (MatTwoInt[powersTwoMat⁻¹]) := instStarRingOfSelfAdjoint powersTwoMat_sa
  refine ⟨MatTwoInt, inferInstance, inferInstance, powersTwoMat, powersTwoMat_cent.oreSet,
    powersTwoMat_cent, powersTwoMat_sa, 1, _, minSymm_mat_isFormParameter,
    powersTwoMat_nontrivial, powersTwoMat_loc_nontrivial, 1, fun h1 ↦ ?_⟩
  have heq := locFormParamMat_isFormParameter.eq_neg_mul_star h1
  rw [map_one, star_one, mul_one] at heq
  have h2zero : numeratorRingHom (S := powersTwoMat) (2 : MatTwoInt) = 0 := by
    rw [(by norm_num : (2 : MatTwoInt) = 1 + 1), map_add, map_one]
    nth_rw 2 [heq]; exact add_neg_cancel 1
  have h00 := congr_fun (congr_fun
    (powersTwoMat_numeratorHom_inj (h2zero.trans (map_zero _).symm)) 0) 0
  rw [two_mat_zero_zero, Matrix.zero_apply] at h00; omega
end OreLocalization
end NonVacuityWitnesses
