module

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.AndrewsBivariate
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Tactic

/-!
# Andrews's Bivariate Series for the Generalized Göllnitz–Gordon Theorem

This module develops Andrews's bivariate generating series `andrewsGGH R k i` and
`andrewsGGJ R k i` in `(Polynomial R)⟦X⟧` over an arbitrary commutative ring `R`, together with
the twice-shifted bivariate endomorphism `f(x, q) ↦ f(x q^2, q)`, formal infinite products
`(-x q; q^2)_∞` and `(x q^2; q^2)_∞`, their `x = 0` and `x = 1` specializations, and Andrews's
coupled `q`-difference recurrences for the generalized Göllnitz–Gordon theorem.

## Main declarations
- `PowerSeries.shiftXQ2`: the bivariate shift endomorphism `f(x, q) ↦ f(x q^2, q)`.
- `PowerSeries.qPochNegXQOddInf`, `PowerSeries.qPochXQ2EvenInf`: formal bivariate infinite
  products `(-x q; q^2)_∞` and `(x q^2; q^2)_∞`.
- `PowerSeries.map_eval_one_qPochInfRatio`: evaluation of `(-x q; q^2)_∞ / (x q^2; q^2)_∞`
  at `x = 1` to `Nat.Partition.notTwoModFourSeries`.
- `PowerSeries.andrewsGGA`, `PowerSeries.andrewsGGB`, `PowerSeries.andrewsGGH`,
  `PowerSeries.andrewsGGJ`: Andrews's bivariate series for even-modulus Göllnitz–Gordon
  partitions.
- `PowerSeries.andrewsGGH_one_eq`, `PowerSeries.andrewsGGH_sub_pred`,
  `PowerSeries.andrewsGGJ_one_eq`, `PowerSeries.andrewsGGJ_sub_pred`: coupled `q`-difference
  recurrences for `andrewsGGH` and `andrewsGGJ`.

## References

* Mohammed L. Nadji, Moussa Ahmia, *$s$-Modular, $s$-congruent and $s$-duplicate partitions*,
  arXiv:2408.13589 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped PowerSeries.WithPiTopology

namespace PowerSeries

section ShiftAndProducts

variable (R : Type*) [CommRing R]

/-- The bivariate shift endomorphism `f(x, q) ↦ f(x q^2, q)` on `(Polynomial R)⟦X⟧`,
defined as the square of `shiftXQ R`. -/
@[expose] noncomputable def shiftXQ2 : (Polynomial R)⟦X⟧ →+* (Polynomial R)⟦X⟧ :=
  (shiftXQ R).comp (shiftXQ R)

/-- Definitional composition formula for `PowerSeries.shiftXQ2`. -/
theorem shiftXQ2_def : shiftXQ2 R = (shiftXQ R).comp (shiftXQ R) := rfl

/-- Evaluation formula for `PowerSeries.shiftXQ2` as `shiftXQ R (shiftXQ R f)`. -/
theorem shiftXQ2_apply (f : (Polynomial R)⟦X⟧) :
    shiftXQ2 R f = shiftXQ R (shiftXQ R f) := rfl

/-- Bivariate coefficient extraction for `PowerSeries.shiftXQ2`. -/
@[simp]
theorem coeff_coeff_shiftXQ2 (f : (Polynomial R)⟦X⟧) (n k : ℕ) :
    (coeff n (shiftXQ2 R f)).coeff k =
      if 2 * k ≤ n then (coeff (n - 2 * k) f).coeff k else 0 := by
  rw [shiftXQ2_apply, coeff_coeff_shiftXQ, coeff_coeff_shiftXQ]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    by_cases hkn2 : k ≤ n - k
    · have h2kn : 2 * k ≤ n := by
        have := Nat.add_le_of_le_sub hkn hkn2
        omega
      simp only [hkn2, ↓reduceIte, Nat.sub_sub, ← two_mul, h2kn]
    · have h2kn : ¬ 2 * k ≤ n := fun h ↦ hkn2 (Nat.le_sub_of_add_le (by omega))
      simp only [hkn2, ↓reduceIte, h2kn]
  · have h2kn : ¬ 2 * k ≤ n := fun h ↦ hkn (by omega)
    simp only [hkn, ↓reduceIte, h2kn]

/-- `PowerSeries.shiftXQ2` fixes `X` (`q ↦ q`). -/
@[simp]
theorem shiftXQ2_X : shiftXQ2 R (X : (Polynomial R)⟦X⟧) = X := by
  simp [shiftXQ2_apply]

/-- `PowerSeries.shiftXQ2` maps `C Polynomial.X` to `C Polynomial.X * X ^ 2` (`x ↦ x q^2`). -/
@[simp]
theorem shiftXQ2_C_X :
    shiftXQ2 R (C (Polynomial.X : Polynomial R)) = C Polynomial.X * X ^ 2 := by
  simp [shiftXQ2_apply, pow_two, mul_assoc]

/-- `PowerSeries.shiftXQ2` fixes scalar constants `C (Polynomial.C c)`. -/
@[simp]
theorem shiftXQ2_C_C (c : R) :
    shiftXQ2 R (C (Polynomial.C c)) = C (Polynomial.C c) := by
  simp [shiftXQ2_apply]

/-- Coefficient agreement up to `n` transfers through `PowerSeries.shiftXQ2`. -/
theorem coeff_shiftXQ2_eq_of_forall_le {f g : (Polynomial R)⟦X⟧} {n : ℕ}
    (h : ∀ m ≤ n, coeff m f = coeff m g) :
    coeff n (shiftXQ2 R f) = coeff n (shiftXQ2 R g) := by
  ext k
  rw [coeff_coeff_shiftXQ2, coeff_coeff_shiftXQ2]
  split_ifs with hk
  · rw [h (n - 2 * k) (Nat.sub_le n (2 * k))]
  · rfl

/-- Constant coefficient preservation (`= 1`) under `PowerSeries.shiftXQ2`. -/
theorem constantCoeff_shiftXQ2_eq_one {f : (Polynomial R)⟦X⟧}
    (hf : constantCoeff f = 1) :
    constantCoeff (shiftXQ2 R f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff] at hf ⊢
  ext k
  rw [coeff_coeff_shiftXQ2]
  cases k with
  | zero => simp [hf]
  | succ k => simp [Polynomial.coeff_one]

/-- Divisibility by `X ^ m` is preserved under `PowerSeries.shiftXQ2`. -/
theorem X_pow_dvd_shiftXQ2 {f : (Polynomial R)⟦X⟧} {m : ℕ} (h : X ^ m ∣ f) :
    X ^ m ∣ shiftXQ2 R f := by
  rcases h with ⟨g, rfl⟩
  exact ⟨shiftXQ2 R g, by simp⟩

/-- The formal infinite product `(-x q; q^2)_∞ = ∏_{m ≥ 0} (1 + x q^{2m+1})` in
`(Polynomial R)⟦X⟧`, defined via degree-`n` finite cutoffs. -/
@[expose] noncomputable def qPochNegXQOddInf : (Polynomial R)⟦X⟧ :=
  mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
    (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 1)))

/-- Definitional formula for `PowerSeries.qPochNegXQOddInf`. -/
theorem qPochNegXQOddInf_def :
    qPochNegXQOddInf R = mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
      (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 1))) :=
  rfl

/-- The formal infinite product `(x q^2; q^2)_∞ = ∏_{m ≥ 0} (1 - x q^{2m+2})` in
`(Polynomial R)⟦X⟧`, defined via degree-`n` finite cutoffs. -/
@[expose] noncomputable def qPochXQ2EvenInf : (Polynomial R)⟦X⟧ :=
  mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
    (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 2)))

/-- Definitional formula for `PowerSeries.qPochXQ2EvenInf`. -/
theorem qPochXQ2EvenInf_def :
    qPochXQ2EvenInf R = mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
      (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 2))) :=
  rfl

/-- Constant coefficient of `PowerSeries.qPochNegXQOddInf` is `1`. -/
@[simp]
theorem constantCoeff_qPochNegXQOddInf : constantCoeff (qPochNegXQOddInf R) = 1 := by
  simp [qPochNegXQOddInf]

/-- Constant coefficient of `PowerSeries.qPochXQ2EvenInf` is `1`. -/
@[simp]
theorem constantCoeff_qPochXQ2EvenInf : constantCoeff (qPochXQ2EvenInf R) = 1 := by
  simp [qPochXQ2EvenInf]

/-- Invertibility of `PowerSeries.qPochNegXQOddInf` as a unit in `(Polynomial R)⟦X⟧`. -/
theorem isUnit_qPochNegXQOddInf : IsUnit (qPochNegXQOddInf R) :=
  (isUnit_iff_constantCoeff).mpr (by simp)

/-- Invertibility of `PowerSeries.qPochXQ2EvenInf` as a unit in `(Polynomial R)⟦X⟧`. -/
theorem isUnit_qPochXQ2EvenInf : IsUnit (qPochXQ2EvenInf R) :=
  (isUnit_iff_constantCoeff).mpr (by simp)

private theorem coeff_mul_eq_of_X_pow_dvd {A : Type*} [CommRing A]
    (g h : A⟦X⟧) {n : ℕ} (hh : X ^ (n + 1) ∣ h - 1) :
    coeff n (g * h) = coeff n g := by
  rcases hh with ⟨u, hu⟩
  have h1 : h = 1 + (h - 1) := by ring
  have hu' : g * (X ^ (n + 1) * u) = g * u * X ^ (n + 1) := by ring
  rw [h1, mul_add, mul_one, map_add, hu, hu', coeff_mul_X_pow',
    ite_eq_right_iff.mpr (fun hle ↦ by omega), add_zero]

private theorem coeff_prod_eq_of_X_pow_dvd {A : Type*} [CommRing A]
    (f : ℕ → A⟦X⟧) (hf : ∀ m, X ^ (m + 1) ∣ f m - 1) {n N : ℕ} (hN : n ≤ N) :
    coeff n (∏ m ∈ Finset.range N, f m) = coeff n (∏ m ∈ Finset.range n, f m) := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [Finset.prod_range_succ, coeff_mul_eq_of_X_pow_dvd _ _
      (dvd_trans (pow_dvd_pow X (by omega)) (hf k)), ih]

private theorem coeff_eq_coeff_prod_of_hasProd {A : Type*} [CommRing A]
    [TopologicalSpace A] [DiscreteTopology A]
    {f : ℕ → A⟦X⟧} {L : A⟦X⟧} (hL : HasProd f L)
    (hf : ∀ m, X ^ (m + 1) ∣ f m - 1) (n : ℕ) :
    coeff n L = coeff n (∏ m ∈ Finset.range n, f m) := by
  have ht : Filter.Tendsto (fun s : Finset ℕ ↦ coeff n (∏ m ∈ s, f m))
      Filter.atTop (nhds (coeff n L)) :=
    ((WithPiTopology.continuous_coeff A n).continuousAt.tendsto).comp hL
  rw [nhds_discrete, Filter.tendsto_pure] at ht
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp ht
  let N := max n (s₀.sup id + 1)
  have hsub : s₀ ⊆ Finset.range N := fun a ha ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) ha) (by omega))
  rw [← hs₀ (Finset.range N) hsub]
  exact coeff_prod_eq_of_X_pow_dvd f hf (le_max_left n _)

/-- Coefficient stabilization for `qPochNegXQOddInf R` against finite products of length `N ≥ n`. -/
theorem coeff_qPochNegXQOddInf_eq_coeff_prod {n N : ℕ} (hN : n ≤ N) :
    coeff n (qPochNegXQOddInf R) = coeff n (∏ m ∈ Finset.range N,
      (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 1))) := by
  rw [qPochNegXQOddInf_def, coeff_mk]
  refine (coeff_prod_eq_of_X_pow_dvd _ (fun m ↦ ?_) hN).symm
  exact ⟨C Polynomial.X * X ^ m, by rw [add_sub_cancel_left]; ring⟩

/-- Coefficient stabilization for `qPochXQ2EvenInf R` against finite products of length `N ≥ n`. -/
theorem coeff_qPochXQ2EvenInf_eq_coeff_prod {n N : ℕ} (hN : n ≤ N) :
    coeff n (qPochXQ2EvenInf R) = coeff n (∏ m ∈ Finset.range N,
      (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 2))) := by
  rw [qPochXQ2EvenInf_def, coeff_mk]
  refine (coeff_prod_eq_of_X_pow_dvd _ (fun m ↦ ?_) hN).symm
  exact ⟨-(C Polynomial.X * X ^ (m + 1)), by rw [sub_sub_cancel_left]; ring⟩

/-- Shift functional equation `(-x q; q^2)_∞ = (1 + x q) (-x q^3; q^2)_∞`. -/
theorem qPochNegXQOddInf_eq_mul_shiftXQ2 :
    qPochNegXQOddInf R = (1 + C Polynomial.X * X) * shiftXQ2 R (qPochNegXQOddInf R) := by
  ext1 n
  have hL := coeff_qPochNegXQOddInf_eq_coeff_prod R (n := n) (N := n + 1) (Nat.le_succ n)
  rw [hL]
  have hR : coeff n ((1 + C Polynomial.X * X) * shiftXQ2 R (qPochNegXQOddInf R)) =
      coeff n ((1 + C Polynomial.X * X) * shiftXQ2 R
        (∏ m ∈ Finset.range n,
          (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 1)))) := by
    simp only [coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha2 : a.2 ≤ n := by have := Finset.mem_antidiagonal.mp ha; omega
    congr 1
    apply coeff_shiftXQ2_eq_of_forall_le
    intro m hm
    exact coeff_qPochNegXQOddInf_eq_coeff_prod R (hm.trans ha2)
  have hmap : shiftXQ2 R (∏ m ∈ Finset.range n,
      (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 1))) =
      ∏ m ∈ Finset.range n,
        (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * (m + 1) + 1)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro m _
    simp only [map_add, map_one, map_mul, map_pow, shiftXQ2_C_X, shiftXQ2_X]
    ring
  have hprod : (1 + C Polynomial.X * X) * ∏ m ∈ Finset.range n,
      (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * (m + 1) + 1)) =
      ∏ m ∈ Finset.range (n + 1),
        (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 1)) := by
    rw [Finset.prod_range_succ' (n := n), mul_comm]
    simp only [mul_zero, zero_add, pow_one]
  rw [hR, hmap, hprod]

/-- Shift functional equation `(x q^2; q^2)_∞ = (1 - x q^2) (x q^4; q^2)_∞`. -/
theorem qPochXQ2EvenInf_eq_mul_shiftXQ2 :
    qPochXQ2EvenInf R = (1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (qPochXQ2EvenInf R) := by
  ext1 n
  have hL := coeff_qPochXQ2EvenInf_eq_coeff_prod R (n := n) (N := n + 1) (Nat.le_succ n)
  rw [hL]
  have hR : coeff n ((1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (qPochXQ2EvenInf R)) =
      coeff n ((1 - C Polynomial.X * X ^ 2) * shiftXQ2 R
        (∏ m ∈ Finset.range n,
          (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 2)))) := by
    simp only [coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha2 : a.2 ≤ n := by have := Finset.mem_antidiagonal.mp ha; omega
    congr 1
    apply coeff_shiftXQ2_eq_of_forall_le
    intro m hm
    exact coeff_qPochXQ2EvenInf_eq_coeff_prod R (hm.trans ha2)
  have hmap : shiftXQ2 R (∏ m ∈ Finset.range n,
      (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 2))) =
      ∏ m ∈ Finset.range n,
        (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * (m + 1) + 2)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro m _
    simp only [map_sub, map_one, map_mul, map_pow, shiftXQ2_C_X, shiftXQ2_X]
    ring
  have hprod : (1 - C Polynomial.X * X ^ 2) * ∏ m ∈ Finset.range n,
      (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * (m + 1) + 2)) =
      ∏ m ∈ Finset.range (n + 1),
        (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (2 * m + 2)) := by
    rw [Finset.prod_range_succ' (n := n), mul_comm]
  rw [hR, hmap, hprod]

private theorem eq_invOfUnit_one_of_mul {A : Type*} [CommRing A] {f g : A⟦X⟧}
    (hf : constantCoeff f = 1) (h : f * g = 1) : g = invOfUnit f 1 := by
  calc
    g = invOfUnit f 1 * f * g := by rw [invOfUnit_mul f 1 (by simpa using hf), one_mul]
    _ = invOfUnit f 1 * (f * g) := by rw [mul_assoc]
    _ = invOfUnit f 1 := by rw [h, mul_one]

private theorem map_invOfUnit_one {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    map φ (invOfUnit f 1) = invOfUnit (map φ f) 1 := by
  apply eq_invOfUnit_one_of_mul
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hf, map_one]
  · rw [← map_mul, mul_invOfUnit f 1 (by simpa using hf), map_one]

private theorem shiftXQ2_invOfUnit_one {f : (Polynomial R)⟦X⟧}
    (hf : constantCoeff f = 1) :
    shiftXQ2 R (invOfUnit f 1) = invOfUnit (shiftXQ2 R f) 1 := by
  apply eq_invOfUnit_one_of_mul (constantCoeff_shiftXQ2_eq_one R hf)
  rw [← map_mul, mul_invOfUnit f 1 (by simp [hf]), map_one]

private theorem invOfUnit_one_one {A : Type*} [CommRing A] :
    invOfUnit (1 : A⟦X⟧) 1 = 1 :=
  (eq_invOfUnit_one_of_mul (by simp) (one_mul 1)).symm

/-- The `shiftXQ2` image of `invOfUnit (qPochXQ2EvenInf R) 1` factors out `(1 - x q^2)`. -/
theorem shiftXQ2_invOfUnit_qPochXQ2EvenInf :
    shiftXQ2 R (invOfUnit (qPochXQ2EvenInf R) 1) =
      (1 - C Polynomial.X * X ^ 2) * invOfUnit (qPochXQ2EvenInf R) 1 := by
  have hs : constantCoeff (shiftXQ2 R (qPochXQ2EvenInf R)) = 1 :=
    constantCoeff_shiftXQ2_eq_one R (constantCoeff_qPochXQ2EvenInf R)
  have h4 : shiftXQ2 R (qPochXQ2EvenInf R) *
      ((1 - C Polynomial.X * X ^ 2) * invOfUnit (qPochXQ2EvenInf R) 1) = 1 := by
    calc
      shiftXQ2 R (qPochXQ2EvenInf R) *
          ((1 - C Polynomial.X * X ^ 2) * invOfUnit (qPochXQ2EvenInf R) 1)
          = ((1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (qPochXQ2EvenInf R)) *
            invOfUnit (qPochXQ2EvenInf R) 1 := by ring
      _ = qPochXQ2EvenInf R * invOfUnit (qPochXQ2EvenInf R) 1 := by
          rw [← qPochXQ2EvenInf_eq_mul_shiftXQ2 R]
      _ = 1 := mul_invOfUnit _ 1 (by simp)
  rw [shiftXQ2_invOfUnit_one R (constantCoeff_qPochXQ2EvenInf R)]
  exact (eq_invOfUnit_one_of_mul hs h4).symm

/-- Functional equation for the ratio `(-x q; q^2)_∞ / (x q^2; q^2)_∞` under `shiftXQ2`. -/
theorem one_sub_C_X_mul_X_sq_mul_qPochInfRatio :
    (1 - C Polynomial.X * X ^ 2) *
      (qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1) =
      (1 + C Polynomial.X * X) *
        shiftXQ2 R (qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1) := by
  rw [map_mul, shiftXQ2_invOfUnit_qPochXQ2EvenInf R]
  nth_rw 1 [qPochNegXQOddInf_eq_mul_shiftXQ2 R]
  ring

/-- Evaluating `qPochNegXQOddInf R` at `x = 1` gives `Nat.Partition.oddDistinctsSeries R`. -/
theorem map_eval_one_qPochNegXQOddInf :
    map (Polynomial.evalRingHom (1 : R)) (qPochNegXQOddInf R) =
      Nat.Partition.oddDistinctsSeries R := by
  let topR : TopologicalSpace R := ⊥
  have discR : DiscreteTopology R := ⟨rfl⟩
  ext n
  rw [coeff_map, qPochNegXQOddInf_def, coeff_mk, ← coeff_map, map_prod]
  simp only [map_add, map_one, map_mul, map_pow, map_C, map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, one_mul]
  symm
  refine coeff_eq_coeff_prod_of_hasProd (Nat.Partition.hasProd_oddDistinctsSeries R) (fun m ↦ ?_) n
  exact ⟨X ^ m, by rw [add_sub_cancel_left]; ring⟩

/-- Evaluating `qPochXQ2EvenInf R` at `x = 1` gives the dilated pentagonal series
`(q^2; q^2)_∞`. -/
theorem map_eval_one_qPochXQ2EvenInf :
    map (Polynomial.evalRingHom (1 : R)) (qPochXQ2EvenInf R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  let topR : TopologicalSpace R := ⊥
  have discR : DiscreteTopology R := ⟨rfl⟩
  ext n
  rw [coeff_map, qPochXQ2EvenInf_def, coeff_mk, ← coeff_map, map_prod]
  simp only [map_sub, map_one, map_mul, map_pow, map_C, map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, one_mul]
  have hp : HasProd (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * m + 2)))
      (expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by
    have h0 := hasProd_one_sub_pow_succ (q := (X ^ 2 : R⟦X⟧)) (by simp)
    have ht : (mk fun n ↦ coeff n (∏ i ∈ Finset.range n,
        (1 - (X ^ 2 : R⟦X⟧) ^ (i + 1)))) =
        expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
      rw [← h0.tprod_eq, expand_pentagonalSeries_eq_tprod (NeZero.ne 2)]
      congr 1; funext m; ring
    have hfun : (fun m : ℕ ↦ (1 - (X ^ 2 : R⟦X⟧) ^ (m + 1))) =
        (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * m + 2))) := by
      funext m; ring
    rw [ht, hfun] at h0
    exact h0
  symm
  refine coeff_eq_coeff_prod_of_hasProd hp (fun m ↦ ?_) n
  exact ⟨-(X ^ (m + 1)), by rw [sub_sub_cancel_left]; ring⟩

/-- Evaluating `(-x q; q^2)_∞ / (x q^2; q^2)_∞` at `x = 1` yields
`Nat.Partition.notTwoModFourSeries R`. -/
theorem map_eval_one_qPochInfRatio :
    map (Polynomial.evalRingHom (1 : R))
        (qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1) =
      Nat.Partition.notTwoModFourSeries R := by
  rw [map_mul, map_eval_one_qPochNegXQOddInf, map_invOfUnit_one _ (constantCoeff_qPochXQ2EvenInf R),
    map_eval_one_qPochXQ2EvenInf]
  rw [Nat.Partition.notTwoModFourSeries_eq_podSeries]
  have hc : constantCoeff (expand 2 (NeZero.ne 2) (pentagonalSeries R)) = 1 := by
    rw [constantCoeff_expand, constantCoeff_pentagonalSeries]
  calc
    Nat.Partition.oddDistinctsSeries R * invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1
        = (Nat.Partition.podSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 := by
        rw [Nat.Partition.podSeries_mul_expand_two_pentagonalSeries]
    _ = Nat.Partition.podSeries R := by
        rw [mul_assoc, mul_invOfUnit _ 1 (by simp [hc]), mul_one]

/-- Evaluating `qPochNegXQOddInf R` at `x = 0` yields `1`. -/
theorem map_eval_zero_qPochNegXQOddInf :
    map (Polynomial.evalRingHom (0 : R)) (qPochNegXQOddInf R) = 1 := by
  ext n
  rw [coeff_map, qPochNegXQOddInf_def, coeff_mk, ← coeff_map, map_prod]
  simp only [map_add, map_one, map_mul, map_pow, map_C, map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, map_zero, zero_mul, add_zero, Finset.prod_const_one, coeff_one]

/-- Evaluating `qPochXQ2EvenInf R` at `x = 0` yields `1`. -/
theorem map_eval_zero_qPochXQ2EvenInf :
    map (Polynomial.evalRingHom (0 : R)) (qPochXQ2EvenInf R) = 1 := by
  ext n
  rw [coeff_map, qPochXQ2EvenInf_def, coeff_mk, ← coeff_map, map_prod]
  simp only [map_sub, map_one, map_mul, map_pow, map_C, map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, map_zero, zero_mul, sub_zero, Finset.prod_const_one, coeff_one]

/-- Evaluating `invOfUnit (qPochXQ2EvenInf R) 1` at `x = 0` yields `1`. -/
theorem map_eval_zero_invOfUnit_qPochXQ2EvenInf :
    map (Polynomial.evalRingHom (0 : R)) (invOfUnit (qPochXQ2EvenInf R) 1) = 1 := by
  rw [map_invOfUnit_one _ (constantCoeff_qPochXQ2EvenInf R), map_eval_zero_qPochXQ2EvenInf]
  exact invOfUnit_one_one

end ShiftAndProducts

section AndrewsBivariateGG

variable (R : Type*) [CommRing R]

private theorem constantCoeff_qPochhammer_of_zero {A : Type*} [CommRing A]
    {a q : A⟦X⟧} (ha : constantCoeff a = 0) (r : ℕ) :
    constantCoeff (QAnalogue.qPochhammer a q r) = 1 := by
  induction r with
  | zero => simp [QAnalogue.qPochhammer_zero]
  | succ r ih =>
    rw [QAnalogue.qPochhammer_succ_right, map_mul, ih, one_mul, map_sub, map_one,
      map_mul, ha, zero_mul, sub_zero]

private theorem constantCoeff_neg_X :
    constantCoeff (-X : (Polynomial R)⟦X⟧) = 0 := by
  rw [map_neg, constantCoeff_X, neg_zero]

private theorem constantCoeff_neg_C_X_mul_X :
    constantCoeff (-C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧)) = 0 := by
  rw [map_mul, constantCoeff_X, mul_zero]

private theorem constantCoeff_neg_C_X_mul_X_mul_X_sq :
    constantCoeff (-C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) * X ^ 2) = 0 := by
  rw [map_mul, map_pow, constantCoeff_X, zero_pow (NeZero.ne 2), mul_zero]

private theorem constantCoeff_X_sq :
    constantCoeff (X ^ 2 : (Polynomial R)⟦X⟧) = 0 := by
  rw [map_pow, constantCoeff_X, zero_pow (NeZero.ne 2)]

/-- The first summand family `A_{k, i, r}(x, q)` in Andrews's bivariate series for the
generalized Göllnitz–Gordon theorem. -/
@[expose] noncomputable def andrewsGGA (k i r : ℕ) : (Polynomial R)⟦X⟧ :=
  (-1 : (Polynomial R)⟦X⟧) ^ r *
    QAnalogue.qPochhammer (-X) (X ^ 2) r *
    QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r *
    invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r) 1 *
    invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1 *
    C (Polynomial.X : Polynomial R) ^ (k * r) *
    X ^ (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r)

/-- Definitional formula for `PowerSeries.andrewsGGA`. -/
theorem andrewsGGA_def (k i r : ℕ) :
    andrewsGGA R k i r =
      (-1 : (Polynomial R)⟦X⟧) ^ r *
        QAnalogue.qPochhammer (-X) (X ^ 2) r *
        QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r *
        invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r) 1 *
        invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1 *
        C (Polynomial.X : Polynomial R) ^ (k * r) *
        X ^ (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r) :=
  rfl

/-- The second summand family `B_{k, i, r}(x, q)` in Andrews's bivariate series for the
generalized Göllnitz–Gordon theorem, vanishing at `r = 0`. -/
@[expose] noncomputable def andrewsGGB (k i : ℕ) : ℕ → (Polynomial R)⟦X⟧
  | 0 => 0
  | r + 1 =>
    (-1 : (Polynomial R)⟦X⟧) ^ (r + 1) *
      QAnalogue.qPochhammer (-X) (X ^ 2) (r + 1) *
      QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r *
      invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 *
      invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1 *
      C (Polynomial.X : Polynomial R) ^ (k * r + i) *
      X ^ ((2 * k * r + (2 * i - 1)) * (r + 1))

/-- Base case `B_{k, i, 0}(x, q) = 0`. -/
@[simp]
theorem andrewsGGB_zero (k i : ℕ) : andrewsGGB R k i 0 = 0 := rfl

/-- Successor formula for `PowerSeries.andrewsGGB`. -/
theorem andrewsGGB_succ (k i r : ℕ) :
    andrewsGGB R k i (r + 1) =
      (-1 : (Polynomial R)⟦X⟧) ^ (r + 1) *
        QAnalogue.qPochhammer (-X) (X ^ 2) (r + 1) *
        QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r *
        invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 *
        invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1 *
        C (Polynomial.X : Polynomial R) ^ (k * r + i) *
        X ^ ((2 * k * r + (2 * i - 1)) * (r + 1)) :=
  rfl

/-- Divisibility bound `X ^ r ∣ andrewsGGA R k i r`. -/
theorem X_pow_dvd_andrewsGGA (k i r : ℕ) :
    (X : (Polynomial R)⟦X⟧) ^ r ∣ andrewsGGA R k i r := by
  have hexp : r ≤ 2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r := by
    have h1 : 1 ≤ 2 * k - 2 * i + 1 := by omega
    calc
      r = 1 * r := (one_mul r).symm
      _ ≤ (2 * k - 2 * i + 1) * r := Nat.mul_le_mul_right r h1
      _ ≤ 2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r := Nat.le_add_left _ _
  exact dvd_mul_of_dvd_right (pow_dvd_pow X hexp) _

/-- Divisibility bound `X ^ r ∣ andrewsGGB R k i r` when `1 ≤ i`. -/
theorem X_pow_dvd_andrewsGGB {k i r : ℕ} (hi1 : 1 ≤ i) :
    (X : (Polynomial R)⟦X⟧) ^ r ∣ andrewsGGB R k i r := by
  cases r with
  | zero => simp [andrewsGGB_zero]
  | succ r =>
    have hexp : r + 1 ≤ (2 * k * r + (2 * i - 1)) * (r + 1) := by
      have h1 : 1 ≤ 2 * k * r + (2 * i - 1) := by omega
      calc
        r + 1 = 1 * (r + 1) := (one_mul _).symm
        _ ≤ (2 * k * r + (2 * i - 1)) * (r + 1) := Nat.mul_le_mul_right _ h1
    exact dvd_mul_of_dvd_right (pow_dvd_pow X hexp) _

/-- Andrews's bivariate `H_{k, i}(x, q)` series for the generalized Göllnitz–Gordon theorem. -/
@[expose] noncomputable def andrewsGGH (k i : ℕ) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦ coeff n (∑ r ∈ Finset.range (n + 1), (andrewsGGA R k i r + andrewsGGB R k i r))

/-- Definitional formula for `PowerSeries.andrewsGGH`. -/
theorem andrewsGGH_def (k i : ℕ) :
    andrewsGGH R k i = mk fun n ↦ coeff n (∑ r ∈ Finset.range (n + 1),
      (andrewsGGA R k i r + andrewsGGB R k i r)) :=
  rfl

/-- Coefficient extraction for `PowerSeries.andrewsGGH`. -/
@[simp]
theorem coeff_andrewsGGH (k i n : ℕ) :
    coeff n (andrewsGGH R k i) =
      coeff n (∑ r ∈ Finset.range (n + 1), (andrewsGGA R k i r + andrewsGGB R k i r)) := by
  rw [andrewsGGH_def, coeff_mk]

/-- Andrews's bivariate `J_{k, i}(x, q) = H_{k, i}(x, q) (-x q; q^2)_∞ / (x q^2; q^2)_∞`
series for the generalized Göllnitz–Gordon theorem. -/
@[expose] noncomputable def andrewsGGJ (k i : ℕ) : (Polynomial R)⟦X⟧ :=
  andrewsGGH R k i * qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1

/-- Definitional formula for `PowerSeries.andrewsGGJ`. -/
theorem andrewsGGJ_def (k i : ℕ) :
    andrewsGGJ R k i = andrewsGGH R k i * qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1 :=
  rfl

/-- Extended finite-cutoff formula for coefficients of `PowerSeries.andrewsGGH` when `1 ≤ i`. -/
theorem coeff_andrewsGGH_eq_sum {k i n N : ℕ} (hi1 : 1 ≤ i) (hN : n + 1 ≤ N) :
    coeff n (andrewsGGH R k i) =
      coeff n (∑ r ∈ Finset.range N, (andrewsGGA R k i r + andrewsGGB R k i r)) := by
  rw [andrewsGGH_def, coeff_mk]
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    conv_rhs => rw [Finset.sum_range_succ, map_add, ← ih]
    have hA : coeff n (andrewsGGA R k i m) = 0 := by
      rcases dvd_trans (pow_dvd_pow X hm) (X_pow_dvd_andrewsGGA R k i m) with ⟨u, hu⟩
      rw [hu, coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun hle ↦ by omega
    have hB : coeff n (andrewsGGB R k i m) = 0 := by
      rcases dvd_trans (pow_dvd_pow X hm) (X_pow_dvd_andrewsGGB R hi1 (k := k) (r := m)) with
        ⟨u, hu⟩
      rw [hu, coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun hle ↦ by omega
    rw [map_add, hA, hB, add_zero, add_zero]

private theorem coeff_andrewsGGH_eq_sum_le {k i m n : ℕ} (hi1 : 1 ≤ i) (hmn : m ≤ n) :
    coeff m (andrewsGGH R k i) =
      coeff m (∑ r ∈ Finset.range (n + 1), (andrewsGGA R k i r + andrewsGGB R k i r)) :=
  coeff_andrewsGGH_eq_sum R hi1 (by omega)

private theorem coeff_andrewsGGH_eq_sum_shift_le {k i m n : ℕ} (hi1 : 1 ≤ i) (hmn : m ≤ n) :
    coeff m (andrewsGGH R k i) =
      coeff m (∑ r ∈ Finset.range (n + 1), (andrewsGGA R k i r + andrewsGGB R k i (r + 1))) := by
  rw [coeff_andrewsGGH_eq_sum_le R hi1 hmn]
  have hB0 : ∑ r ∈ Finset.range (n + 1), andrewsGGB R k i r + andrewsGGB R k i (n + 1) =
      ∑ r ∈ Finset.range (n + 1), andrewsGGB R k i (r + 1) := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ', andrewsGGB_zero, add_zero]
  have hsum : ∑ r ∈ Finset.range (n + 1), (andrewsGGA R k i r + andrewsGGB R k i r) +
      andrewsGGB R k i (n + 1) =
      ∑ r ∈ Finset.range (n + 1), (andrewsGGA R k i r + andrewsGGB R k i (r + 1)) := by
    simp only [Finset.sum_add_distrib, add_assoc, hB0]
  have hB : coeff m (andrewsGGB R k i (n + 1)) = 0 := by
    rcases dvd_trans (pow_dvd_pow X (show m + 1 ≤ n + 1 by omega))
        (X_pow_dvd_andrewsGGB R hi1 (k := k) (r := n + 1)) with ⟨u, hu⟩
    rw [hu, coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun hle ↦ by omega
  rw [← hsum, map_add, hB, add_zero]

/-- Constant coefficient of `andrewsGGH R k i` is `1`. -/
@[simp]
theorem constantCoeff_andrewsGGH (k i : ℕ) : constantCoeff (andrewsGGH R k i) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, andrewsGGH_def, coeff_mk, Finset.sum_range_one,
    andrewsGGB_zero, add_zero, andrewsGGA_def]
  simp [QAnalogue.qPochhammer_zero, invOfUnit_one_one]

/-- Constant coefficient of `andrewsGGJ R k i` is `1`. -/
@[simp]
theorem constantCoeff_andrewsGGJ (k i : ℕ) : constantCoeff (andrewsGGJ R k i) = 1 := by
  rw [andrewsGGJ_def, map_mul, map_mul, constantCoeff_andrewsGGH, constantCoeff_qPochNegXQOddInf,
    one_mul, one_mul]
  have hc := constantCoeff_qPochXQ2EvenInf R
  have hmul := mul_invOfUnit (qPochXQ2EvenInf R) 1 (by simp [hc])
  have hcm := congrArg constantCoeff hmul
  rw [map_mul, hc, one_mul, map_one] at hcm
  exact hcm

/-- Specialization of `andrewsGGH R k i` at `x = 0` is `1` when `1 ≤ i ≤ k`. -/
theorem map_eval_zero_andrewsGGH {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    map (Polynomial.evalRingHom (0 : R)) (andrewsGGH R k i) = 1 := by
  ext n
  rw [coeff_map, coeff_andrewsGGH_eq_sum R hi1 (le_refl (n + 1)), ← coeff_map, map_sum]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      map (Polynomial.evalRingHom (0 : R)) (andrewsGGA R k i r + andrewsGGB R k i r) =
        if r = 0 then 1 else 0 := by
    intro r _
    rw [map_add]
    have hB : map (Polynomial.evalRingHom (0 : R)) (andrewsGGB R k i r) = 0 := by
      cases r with
      | zero => simp [andrewsGGB_zero]
      | succ r =>
        rw [andrewsGGB_succ]
        simp only [map_mul, map_pow, map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X,
          map_zero, zero_pow (show k * r + i ≠ 0 by omega), mul_zero, zero_mul]
    rw [hB, add_zero]
    cases r with
    | zero =>
      rw [andrewsGGA_def]
      simp [QAnalogue.qPochhammer_zero, invOfUnit_one_one]
    | succ r =>
      have hk : k ≠ 0 := by omega
      rw [andrewsGGA_def]
      simp only [map_mul, map_pow, map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        map_zero, zero_pow (Nat.mul_ne_zero hk (Nat.succ_ne_zero r)), mul_zero, zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r)).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h)]

/-- Specialization of `andrewsGGJ R k i` at `x = 0` is `1` when `1 ≤ i ≤ k`. -/
theorem map_eval_zero_andrewsGGJ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    map (Polynomial.evalRingHom (0 : R)) (andrewsGGJ R k i) = 1 := by
  rw [andrewsGGJ_def, map_mul, map_mul, map_eval_zero_andrewsGGH R hi1 hik,
    map_eval_zero_qPochNegXQOddInf, map_eval_zero_invOfUnit_qPochXQ2EvenInf, one_mul, one_mul]

private noncomputable def commonGGPrefix (r : ℕ) : (Polynomial R)⟦X⟧ :=
  (-1 : (Polynomial R)⟦X⟧) ^ r *
    QAnalogue.qPochhammer (-X) (X ^ 2) r *
    QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r *
    invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 *
    invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1

private theorem invOfUnit_qPoch_negXQ_succ (r : ℕ) :
    invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r) 1 =
      (1 + C Polynomial.X * (X : (Polynomial R)⟦X⟧) ^ (2 * r + 1)) *
        invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 := by
  have hc : constantCoeff (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r) = 1 :=
    constantCoeff_qPochhammer_of_zero (constantCoeff_neg_C_X_mul_X R) r
  have hc1 : constantCoeff (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) = 1 :=
    constantCoeff_qPochhammer_of_zero (constantCoeff_neg_C_X_mul_X R) (r + 1)
  have hsucc : QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1) =
      QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r *
        (1 + C Polynomial.X * (X : (Polynomial R)⟦X⟧) ^ (2 * r + 1)) := by
    rw [QAnalogue.qPochhammer_succ_right]
    congr 1; ring
  symm
  apply eq_invOfUnit_one_of_mul hc
  calc
    QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r *
        ((1 + C Polynomial.X * (X : (Polynomial R)⟦X⟧) ^ (2 * r + 1)) *
          invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1)
        = (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r *
            (1 + C Polynomial.X * (X : (Polynomial R)⟦X⟧) ^ (2 * r + 1))) *
          invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 := by ring
    _ = QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1) *
          invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 := by
        rw [← hsucc]
    _ = 1 := mul_invOfUnit _ 1 (by rw [hc1]; rfl)

private theorem shiftXQ2_invOfUnit_qPoch_negXQ (r : ℕ) :
    shiftXQ2 R (invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r) 1) =
      (1 + C Polynomial.X * X) *
        invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 := by
  have hc : constantCoeff (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r) = 1 :=
    constantCoeff_qPochhammer_of_zero (constantCoeff_neg_C_X_mul_X R) r
  have hc1 : constantCoeff (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) = 1 :=
    constantCoeff_qPochhammer_of_zero (constantCoeff_neg_C_X_mul_X R) (r + 1)
  have hmap : shiftXQ2 R (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r) =
      QAnalogue.qPochhammer (-C Polynomial.X * X * X ^ 2) (X ^ 2) r := by
    simp only [QAnalogue.qPochhammer_def, map_prod, map_sub, map_one, map_mul, map_neg,
      map_pow, shiftXQ2_C_X, shiftXQ2_X]
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hsucc : (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧)) *
      QAnalogue.qPochhammer (-C Polynomial.X * X * X ^ 2) (X ^ 2) r =
      QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1) := by
    rw [QAnalogue.qPochhammer_succ_left]
    congr 1; ring
  rw [shiftXQ2_invOfUnit_one R hc, hmap]
  have hs : constantCoeff (QAnalogue.qPochhammer (-C Polynomial.X * X * X ^ 2) (X ^ 2) r) = 1 :=
    constantCoeff_qPochhammer_of_zero (constantCoeff_neg_C_X_mul_X_mul_X_sq R) r
  symm
  apply eq_invOfUnit_one_of_mul hs
  calc
    QAnalogue.qPochhammer (-C Polynomial.X * X * X ^ 2) (X ^ 2) r *
        ((1 + C Polynomial.X * X) *
          invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1)
        = ((1 + C Polynomial.X * X) *
            QAnalogue.qPochhammer (-C Polynomial.X * X * X ^ 2) (X ^ 2) r) *
          invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 := by ring
    _ = 1 := by
        rw [hsucc]
        exact mul_invOfUnit _ 1 (by rw [hc1]; rfl)

private theorem invOfUnit_qPoch_Q_succ (r : ℕ) :
    invOfUnit (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r) 1 =
      (1 - (X : (Polynomial R)⟦X⟧) ^ (2 * r + 2)) *
        invOfUnit (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) (r + 1)) 1 := by
  have hc : constantCoeff (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r) = 1 :=
    constantCoeff_qPochhammer_of_zero (constantCoeff_X_sq R) r
  have hc1 : constantCoeff
      (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) (r + 1)) = 1 :=
    constantCoeff_qPochhammer_of_zero (constantCoeff_X_sq R) (r + 1)
  have hsucc : QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) (r + 1) =
      QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r *
        (1 - (X : (Polynomial R)⟦X⟧) ^ (2 * r + 2)) := by
    rw [QAnalogue.qPochhammer_succ_right]
    congr 1; ring
  symm
  apply eq_invOfUnit_one_of_mul hc
  calc
    QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r *
        ((1 - (X : (Polynomial R)⟦X⟧) ^ (2 * r + 2)) *
          invOfUnit (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) (r + 1)) 1)
        = (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r *
            (1 - (X : (Polynomial R)⟦X⟧) ^ (2 * r + 2))) *
          invOfUnit (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) (r + 1)) 1 := by ring
    _ = QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) (r + 1) *
          invOfUnit (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) (r + 1)) 1 := by
        rw [← hsucc]
    _ = 1 := mul_invOfUnit _ 1 (by simp [hc1])

private theorem shiftXQ2_qPoch_negX (r : ℕ) :
    shiftXQ2 R (QAnalogue.qPochhammer (-X) (X ^ 2) r) =
      QAnalogue.qPochhammer (-X) (X ^ 2) r := by
  simp [QAnalogue.qPochhammer_def]

private theorem shiftXQ2_invOfUnit_qPoch_Q (r : ℕ) :
    shiftXQ2 R (invOfUnit (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r) 1) =
      invOfUnit (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r) 1 := by
  have hc : constantCoeff (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r) = 1 :=
    constantCoeff_qPochhammer_of_zero (constantCoeff_X_sq R) r
  rw [shiftXQ2_invOfUnit_one R hc]
  congr 1
  simp [QAnalogue.qPochhammer_def]

private theorem one_sub_mul_shiftXQ2_qPoch_xQ (r : ℕ) :
    (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r) =
      QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r *
        (1 - C Polynomial.X * (X : (Polynomial R)⟦X⟧) ^ (2 * r + 2)) := by
  have hmap : shiftXQ2 R (QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r) =
      QAnalogue.qPochhammer (C Polynomial.X * X ^ 2 * X ^ 2) (X ^ 2) r := by
    simp only [QAnalogue.qPochhammer_def, map_prod, map_sub, map_one, map_mul, map_pow,
      shiftXQ2_C_X, shiftXQ2_X]
  rw [hmap, ← QAnalogue.qPochhammer_succ_left, QAnalogue.qPochhammer_succ_right]
  congr 1; ring

private theorem one_sub_mul_shiftXQ2_qPoch_xQ_succ (r : ℕ) :
    (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r) =
      QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) (r + 1) := by
  rw [one_sub_mul_shiftXQ2_qPoch_xQ, QAnalogue.qPochhammer_succ_right]
  congr 1; ring

private theorem mul_andrewsGGA_eq_prefix (k i r : ℕ) :
    (1 + C Polynomial.X * X) * andrewsGGA R k i r =
      commonGGPrefix R r * (1 + C Polynomial.X * X) *
        (1 + C Polynomial.X * X ^ (2 * r + 1)) *
        C (Polynomial.X : Polynomial R) ^ (k * r) *
        X ^ (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r) := by
  rw [andrewsGGA_def, invOfUnit_qPoch_negXQ_succ, commonGGPrefix]
  ring

private theorem mul_andrewsGGB_succ_eq_prefix (k i r : ℕ) :
    (1 + C Polynomial.X * X) * andrewsGGB R k i (r + 1) =
      commonGGPrefix R r * (-(1 + C Polynomial.X * X) * (1 + X ^ (2 * r + 1))) *
        C (Polynomial.X : Polynomial R) ^ (k * r + i) *
        X ^ ((2 * k * r + (2 * i - 1)) * (r + 1)) := by
  rw [andrewsGGB_succ, commonGGPrefix, pow_succ, QAnalogue.qPochhammer_succ_right]
  have h1 : (1 - (-X : (Polynomial R)⟦X⟧) * (X ^ 2) ^ r) = 1 + X ^ (2 * r + 1) := by ring
  rw [h1]
  ring

private theorem mul_shiftXQ2_andrewsGGA_eq_prefix (k i r : ℕ) :
    (1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGA R k i r) =
      commonGGPrefix R r * (1 + C Polynomial.X * X) *
        (1 - C Polynomial.X * X ^ (2 * r + 2)) *
        C (Polynomial.X : Polynomial R) ^ (k * r) *
        X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r)) := by
  rw [andrewsGGA_def]
  simp only [map_mul, map_pow, map_neg, map_one, shiftXQ2_qPoch_negX,
    shiftXQ2_invOfUnit_qPoch_negXQ, shiftXQ2_invOfUnit_qPoch_Q, shiftXQ2_C_X, shiftXQ2_X]
  calc
    (1 - C Polynomial.X * X ^ 2) *
        ((-1 : (Polynomial R)⟦X⟧) ^ r * QAnalogue.qPochhammer (-X) (X ^ 2) r *
          shiftXQ2 R (QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r) *
          ((1 + C Polynomial.X * X) *
            invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1) *
          invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1 *
          (C Polynomial.X * X ^ 2) ^ (k * r) *
          X ^ (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r))
        = (-1 : (Polynomial R)⟦X⟧) ^ r * QAnalogue.qPochhammer (-X) (X ^ 2) r *
            ((1 - C Polynomial.X * X ^ 2) *
              shiftXQ2 R (QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r)) *
            invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1)) 1 *
            invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1 *
            (1 + C Polynomial.X * X) * (C Polynomial.X * X ^ 2) ^ (k * r) *
            X ^ (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r) := by ring
    _ = commonGGPrefix R r * (1 + C Polynomial.X * X) *
          (1 - C Polynomial.X * X ^ (2 * r + 2)) *
          C (Polynomial.X : Polynomial R) ^ (k * r) *
          X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r)) := by
        rw [one_sub_mul_shiftXQ2_qPoch_xQ, commonGGPrefix, mul_pow, pow_add]
        have hpow : (X ^ 2 : (Polynomial R)⟦X⟧) ^ (k * r) = X ^ (2 * k * r) := by
          rw [← pow_mul]; ring
        rw [hpow]
        ring

private theorem mul_shiftXQ2_andrewsGGB_succ_eq_prefix (k i r : ℕ) :
    (1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGB R k i (r + 1)) =
      commonGGPrefix R (r + 1) * (1 + C Polynomial.X * X) *
        (1 - (X : (Polynomial R)⟦X⟧) ^ (2 * r + 2)) *
        C (Polynomial.X : Polynomial R) ^ (k * r + i) *
        X ^ (2 * (k * r + i) + (2 * k * r + (2 * i - 1)) * (r + 1)) := by
  rw [andrewsGGB_succ]
  simp only [map_mul, map_pow, map_neg, map_one, shiftXQ2_qPoch_negX,
    shiftXQ2_invOfUnit_qPoch_negXQ, shiftXQ2_invOfUnit_qPoch_Q, shiftXQ2_C_X, shiftXQ2_X]
  calc
    (1 - C Polynomial.X * X ^ 2) *
        ((-1 : (Polynomial R)⟦X⟧) ^ (r + 1) * QAnalogue.qPochhammer (-X) (X ^ 2) (r + 1) *
          shiftXQ2 R (QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r) *
          ((1 + C Polynomial.X * X) *
            invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1 + 1)) 1) *
          invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1 *
          (C Polynomial.X * X ^ 2) ^ (k * r + i) *
          X ^ ((2 * k * r + (2 * i - 1)) * (r + 1)))
        = (-1 : (Polynomial R)⟦X⟧) ^ (r + 1) * QAnalogue.qPochhammer (-X) (X ^ 2) (r + 1) *
            ((1 - C Polynomial.X * X ^ 2) *
              shiftXQ2 R (QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r)) *
            invOfUnit (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) (r + 1 + 1)) 1 *
            invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r) 1 *
            (1 + C Polynomial.X * X) * (C Polynomial.X * X ^ 2) ^ (k * r + i) *
            X ^ ((2 * k * r + (2 * i - 1)) * (r + 1)) := by ring
    _ = commonGGPrefix R (r + 1) * (1 + C Polynomial.X * X) *
          (1 - (X : (Polynomial R)⟦X⟧) ^ (2 * r + 2)) *
          C (Polynomial.X : Polynomial R) ^ (k * r + i) *
          X ^ (2 * (k * r + i) + (2 * k * r + (2 * i - 1)) * (r + 1)) := by
        rw [one_sub_mul_shiftXQ2_qPoch_xQ_succ, invOfUnit_qPoch_Q_succ, commonGGPrefix,
          mul_pow, pow_add]
        have hpow : (X ^ 2 : (Polynomial R)⟦X⟧) ^ (k * r + i) = X ^ (2 * (k * r + i)) := by
          rw [← pow_mul]
        rw [hpow]
        ring

private theorem term_one_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (1 + C Polynomial.X * X) * (andrewsGGA R k 1 r + andrewsGGB R k 1 (r + 1)) =
      (1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGA R k k r + andrewsGGB R k k r) := by
  rw [mul_add, map_add, mul_add, mul_andrewsGGA_eq_prefix, mul_andrewsGGB_succ_eq_prefix,
    mul_shiftXQ2_andrewsGGA_eq_prefix]
  cases r with
  | zero =>
    simp only [andrewsGGB_zero, map_zero, mul_zero, add_zero, zero_add, pow_zero, pow_one,
      mul_one, Nat.reduceSub]
    ring
  | succ m =>
    rw [mul_shiftXQ2_andrewsGGB_succ_eq_prefix]
    have h2k : 1 ≤ 2 * k := by omega
    have h2k2 : 2 ≤ 2 * k := by omega
    have he1 : 2 * k * (m + 1) ^ 2 + (2 * k - 2 * 1 + 1) * (m + 1) =
        2 * k * (m + 1) ^ 2 + (2 * k - 1) * (m + 1) := by
      zify [h2k, h2k2]; ring
    have he2 : (2 * k * (m + 1) + (2 * 1 - 1)) * (m + 1 + 1) =
        (2 * k * (m + 1) ^ 2 + (2 * k - 1) * (m + 1)) + (2 * (m + 1) + 1) := by
      zify [h2k]; ring
    have he3 : 2 * k * (m + 1) + (2 * k * (m + 1) ^ 2 + (2 * k - 2 * k + 1) * (m + 1)) =
        (2 * k * (m + 1) ^ 2 + (2 * k - 1) * (m + 1)) + 2 * (m + 1) := by
      rw [Nat.sub_self]; zify [h2k]; ring
    have he4 : 2 * (k * m + k) + (2 * k * m + (2 * k - 1)) * (m + 1) =
        2 * k * (m + 1) ^ 2 + (2 * k - 1) * (m + 1) := by
      zify [h2k]; ring
    have hx4 : k * m + k = k * (m + 1) := by ring
    rw [he1, he2, he3, he4, hx4]
    have hpowA : (X : (Polynomial R)⟦X⟧) ^ (2 * (m + 1) + 1) = X ^ (2 * m + 2) * X := by
      rw [← pow_succ]; ring_nf
    have hpowB : (X : (Polynomial R)⟦X⟧) ^ ((2 * k * (m + 1) ^ 2 + (2 * k - 1) * (m + 1)) +
        (2 * (m + 1) + 1)) =
        X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 1) * (m + 1)) * (X ^ (2 * m + 2) * X) := by
      rw [pow_add, hpowA]
    have hpowR : (X : (Polynomial R)⟦X⟧) ^ ((2 * k * (m + 1) ^ 2 + (2 * k - 1) * (m + 1)) +
        2 * (m + 1)) =
        X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 1) * (m + 1)) * X ^ (2 * m + 2) := by
      rw [pow_add]; ring_nf
    have hpow2 : (X : (Polynomial R)⟦X⟧) ^ (2 * (m + 1) + 2) = X ^ (2 * m + 2) * X ^ 2 := by
      rw [← pow_add]; ring_nf
    have hpowx : C (Polynomial.X : Polynomial R) ^ (k * (m + 1) + 1) =
        C Polynomial.X ^ (k * (m + 1)) * C Polynomial.X := by rw [pow_succ]
    rw [hpowA, hpowB, hpowR, hpow2, hpowx]
    ring

private theorem term_sub_pred_A {k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) (r : ℕ) :
    (1 + C Polynomial.X * X) * (andrewsGGA R k i r - andrewsGGA R k (i - 1) r) =
      C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) * (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (X * andrewsGGB R k (k - i + 1) r + andrewsGGB R k (k - i + 2) r) := by
  cases r with
  | zero =>
    simp [andrewsGGA_def, andrewsGGB_zero, QAnalogue.qPochhammer_zero]
  | succ m =>
    rw [mul_sub, mul_andrewsGGA_eq_prefix, mul_andrewsGGA_eq_prefix, map_add, map_mul,
      shiftXQ2_X]
    have hmul : (1 - C (Polynomial.X : Polynomial R) * X ^ 2) *
        (X * shiftXQ2 R (andrewsGGB R k (k - i + 1) (m + 1)) +
          shiftXQ2 R (andrewsGGB R k (k - i + 2) (m + 1))) =
        X * ((1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGB R k (k - i + 1) (m + 1))) +
          (1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGB R k (k - i + 2) (m + 1)) := by
      ring
    rw [mul_assoc (C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3)) (1 - C Polynomial.X * X ^ 2),
      hmul, mul_shiftXQ2_andrewsGGB_succ_eq_prefix, mul_shiftXQ2_andrewsGGB_succ_eq_prefix]
    have hA1 : 2 * k * (m + 1) ^ 2 + (2 * k - 2 * (i - 1) + 1) * (m + 1) =
        (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) + (2 * m + 2) := by
      zify [hi2, hik, show 1 ≤ i by omega, show 2 * i ≤ 2 * k by omega,
        show 2 * (i - 1) ≤ 2 * k by omega]
      ring
    have hR1 : (2 * i - 3) + 1 + (2 * (k * m + (k - i + 1)) +
        (2 * k * m + (2 * (k - i + 1) - 1)) * (m + 1)) =
        2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1) := by
      zify [hi2, hik, show 3 ≤ 2 * i by omega, show i ≤ k by omega,
        show 1 ≤ 2 * (k - i + 1) by omega, show 2 * i ≤ 2 * k by omega]
      ring
    have hR2 : (2 * i - 3) + (2 * (k * m + (k - i + 2)) +
        (2 * k * m + (2 * (k - i + 2) - 1)) * (m + 1)) =
        (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) + (2 * m + 3) := by
      zify [hi2, hik, show 3 ≤ 2 * i by omega, show i ≤ k by omega,
        show 1 ≤ 2 * (k - i + 2) by omega, show 2 * i ≤ 2 * k by omega]
      ring
    have hi1 : 1 ≤ i := by omega
    have hx1 : (i - 1) + (k * m + (k - i + 1)) = k * (m + 1) := by zify [hi1, hik]; ring
    have hx2 : (i - 1) + (k * m + (k - i + 2)) = k * (m + 1) + 1 := by zify [hi1, hik]; ring
    set P := commonGGPrefix R (m + 1)
    have hrhs1 : C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
        (X * (P * (1 + C Polynomial.X * X) *
          (1 - (X : (Polynomial R)⟦X⟧) ^ (2 * m + 2)) *
          C Polynomial.X ^ (k * m + (k - i + 1)) *
          X ^ (2 * (k * m + (k - i + 1)) + (2 * k * m + (2 * (k - i + 1) - 1)) * (m + 1)))) =
        P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
          C Polynomial.X ^ (k * (m + 1)) *
          X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) := by
      have hX : C (Polynomial.X : Polynomial R) ^ (i - 1) *
          C Polynomial.X ^ (k * m + (k - i + 1)) =
          C Polynomial.X ^ (k * (m + 1)) := by rw [← pow_add, hx1]
      have hQ : (X : (Polynomial R)⟦X⟧) ^ (2 * i - 3) * X *
          X ^ (2 * (k * m + (k - i + 1)) + (2 * k * m + (2 * (k - i + 1) - 1)) * (m + 1)) =
          X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) := by
        rw [← pow_succ, ← pow_add, hR1]
      calc
        C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
            (X * (P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
              C Polynomial.X ^ (k * m + (k - i + 1)) *
              X ^ (2 * (k * m + (k - i + 1)) +
                (2 * k * m + (2 * (k - i + 1) - 1)) * (m + 1))))
            = P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
                (C Polynomial.X ^ (i - 1) * C Polynomial.X ^ (k * m + (k - i + 1))) *
                (X ^ (2 * i - 3) * X * X ^ (2 * (k * m + (k - i + 1)) +
                  (2 * k * m + (2 * (k - i + 1) - 1)) * (m + 1))) := by ring
        _ = P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
              C Polynomial.X ^ (k * (m + 1)) *
              X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) := by
          rw [hX, hQ]
    have hrhs2 : C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
        (P * (1 + C Polynomial.X * X) *
          (1 - (X : (Polynomial R)⟦X⟧) ^ (2 * m + 2)) *
          C Polynomial.X ^ (k * m + (k - i + 2)) *
          X ^ (2 * (k * m + (k - i + 2)) + (2 * k * m + (2 * (k - i + 2) - 1)) * (m + 1))) =
        P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
          C Polynomial.X ^ (k * (m + 1)) *
          X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) *
          (C Polynomial.X * X ^ (2 * m + 3)) := by
      have hX : C (Polynomial.X : Polynomial R) ^ (i - 1) *
          C Polynomial.X ^ (k * m + (k - i + 2)) =
          C Polynomial.X ^ (k * (m + 1)) * C Polynomial.X := by
        rw [← pow_add, hx2, pow_succ]
      have hQ : (X : (Polynomial R)⟦X⟧) ^ (2 * i - 3) *
          X ^ (2 * (k * m + (k - i + 2)) + (2 * k * m + (2 * (k - i + 2) - 1)) * (m + 1)) =
          X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) * X ^ (2 * m + 3) := by
        rw [← pow_add, hR2, pow_add]
      calc
        C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
            (P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
              C Polynomial.X ^ (k * m + (k - i + 2)) *
              X ^ (2 * (k * m + (k - i + 2)) +
                (2 * k * m + (2 * (k - i + 2) - 1)) * (m + 1)))
            = P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
                (C Polynomial.X ^ (i - 1) * C Polynomial.X ^ (k * m + (k - i + 2))) *
                (X ^ (2 * i - 3) * X ^ (2 * (k * m + (k - i + 2)) +
                  (2 * k * m + (2 * (k - i + 2) - 1)) * (m + 1))) := by ring
        _ = P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
              C Polynomial.X ^ (k * (m + 1)) *
              X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) *
              (C Polynomial.X * X ^ (2 * m + 3)) := by
          rw [hX, hQ]; ring
    rw [hA1, pow_add _ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) (2 * m + 2)]
    have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [h2m]
    clear hA1 hR1 hR2 hx1 hx2 h2m hi1
    clear_value P
    have halg : P * (1 + C Polynomial.X * X) * (1 + C Polynomial.X * X ^ (2 * m + 3)) *
          C Polynomial.X ^ (k * (m + 1)) *
          X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) -
        P * (1 + C Polynomial.X * X) * (1 + C Polynomial.X * X ^ (2 * m + 3)) *
          C Polynomial.X ^ (k * (m + 1)) *
          (X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) * X ^ (2 * m + 2)) =
        P * (1 + C Polynomial.X * X) * (1 - X ^ (2 * m + 2)) *
          C Polynomial.X ^ (k * (m + 1)) *
          X ^ (2 * k * (m + 1) ^ 2 + (2 * k - 2 * i + 1) * (m + 1)) *
          (1 + C Polynomial.X * X ^ (2 * m + 3)) := by ring
    rw [halg]
    conv_rhs => rw [mul_add, hrhs1, hrhs2]
    ring

private theorem term_sub_pred_B {k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) (r : ℕ) :
    (1 + C Polynomial.X * X) * (andrewsGGB R k i (r + 1) - andrewsGGB R k (i - 1) (r + 1)) =
      C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) * (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (X * andrewsGGA R k (k - i + 1) r + andrewsGGA R k (k - i + 2) r) := by
  rw [mul_sub, mul_andrewsGGB_succ_eq_prefix, mul_andrewsGGB_succ_eq_prefix, map_add, map_mul,
    shiftXQ2_X]
  have hmul : (1 - C (Polynomial.X : Polynomial R) * X ^ 2) *
      (X * shiftXQ2 R (andrewsGGA R k (k - i + 1) r) +
        shiftXQ2 R (andrewsGGA R k (k - i + 2) r)) =
      X * ((1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGA R k (k - i + 1) r)) +
        (1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGA R k (k - i + 2) r) := by
    ring
  rw [mul_assoc (C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3)) (1 - C Polynomial.X * X ^ 2),
    hmul, mul_shiftXQ2_andrewsGGA_eq_prefix, mul_shiftXQ2_andrewsGGA_eq_prefix]
  have hBi : (2 * k * r + (2 * i - 1)) * (r + 1) =
      (2 * k * r + (2 * (i - 1) - 1)) * (r + 1) + (2 * r + 2) := by
    zify [hi2, show 1 ≤ i by omega, show 1 ≤ 2 * i by omega, show 1 ≤ 2 * (i - 1) by omega]; ring
  have hR1 : (2 * i - 3) + 1 + (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 1) + 1) * r)) =
      (2 * k * r + (2 * (i - 1) - 1)) * (r + 1) + (2 * r + 1) := by
    zify [hi2, hik, show 1 ≤ i by omega, show 3 ≤ 2 * i by omega, show 1 ≤ 2 * (i - 1) by omega,
      show i ≤ k by omega, show 2 * (k - i + 1) ≤ 2 * k by omega]
    ring
  have hR2 : (2 * i - 3) + (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 2) + 1) * r)) =
      (2 * k * r + (2 * (i - 1) - 1)) * (r + 1) := by
    zify [hi2, hik, show 1 ≤ i by omega, show 3 ≤ 2 * i by omega, show 1 ≤ 2 * (i - 1) by omega,
      show i ≤ k by omega, show 2 * (k - i + 2) ≤ 2 * k by omega]
    ring
  have hx0 : k * r + (i - 1) + 1 = k * r + i := by omega
  set P := commonGGPrefix R r
  have hrhs1 : C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
      (X * (P * (1 + C Polynomial.X * X) *
        (1 - C Polynomial.X * X ^ (2 * r + 2)) * C Polynomial.X ^ (k * r) *
        X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 1) + 1) * r)))) =
      P * (1 + C Polynomial.X * X) * (1 - C Polynomial.X * X ^ (2 * r + 2)) *
        C Polynomial.X ^ (k * r + (i - 1)) *
        X ^ ((2 * k * r + (2 * (i - 1) - 1)) * (r + 1)) * X ^ (2 * r + 1) := by
    have hX : C (Polynomial.X : Polynomial R) ^ (i - 1) * C Polynomial.X ^ (k * r) =
        C Polynomial.X ^ (k * r + (i - 1)) := by rw [← pow_add, add_comm]
    have hQ : (X : (Polynomial R)⟦X⟧) ^ (2 * i - 3) * X *
        X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 1) + 1) * r)) =
        X ^ ((2 * k * r + (2 * (i - 1) - 1)) * (r + 1)) * X ^ (2 * r + 1) := by
      rw [← pow_succ, ← pow_add, hR1, pow_add]
    calc
      C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
          (X * (P * (1 + C Polynomial.X * X) *
            (1 - C Polynomial.X * X ^ (2 * r + 2)) * C Polynomial.X ^ (k * r) *
            X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 1) + 1) * r))))
          = P * (1 + C Polynomial.X * X) * (1 - C Polynomial.X * X ^ (2 * r + 2)) *
              (C Polynomial.X ^ (i - 1) * C Polynomial.X ^ (k * r)) *
              (X ^ (2 * i - 3) * X *
                X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 1) + 1) * r))) := by
            ring
      _ = P * (1 + C Polynomial.X * X) * (1 - C Polynomial.X * X ^ (2 * r + 2)) *
            C Polynomial.X ^ (k * r + (i - 1)) *
            X ^ ((2 * k * r + (2 * (i - 1) - 1)) * (r + 1)) * X ^ (2 * r + 1) := by
          rw [hX, hQ, ← mul_assoc]
  have hrhs2 : C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
      (P * (1 + C Polynomial.X * X) *
        (1 - C Polynomial.X * X ^ (2 * r + 2)) * C Polynomial.X ^ (k * r) *
        X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 2) + 1) * r))) =
      P * (1 + C Polynomial.X * X) * (1 - C Polynomial.X * X ^ (2 * r + 2)) *
        C Polynomial.X ^ (k * r + (i - 1)) *
        X ^ ((2 * k * r + (2 * (i - 1) - 1)) * (r + 1)) := by
    have hX : C (Polynomial.X : Polynomial R) ^ (i - 1) * C Polynomial.X ^ (k * r) =
        C Polynomial.X ^ (k * r + (i - 1)) := by rw [← pow_add, add_comm]
    have hQ : (X : (Polynomial R)⟦X⟧) ^ (2 * i - 3) *
        X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 2) + 1) * r)) =
        X ^ ((2 * k * r + (2 * (i - 1) - 1)) * (r + 1)) := by
      rw [← pow_add, hR2]
    calc
      C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
          (P * (1 + C Polynomial.X * X) *
            (1 - C Polynomial.X * X ^ (2 * r + 2)) * C Polynomial.X ^ (k * r) *
            X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 2) + 1) * r)))
          = P * (1 + C Polynomial.X * X) * (1 - C Polynomial.X * X ^ (2 * r + 2)) *
              (C Polynomial.X ^ (i - 1) * C Polynomial.X ^ (k * r)) *
              (X ^ (2 * i - 3) *
                X ^ (2 * k * r + (2 * k * r ^ 2 + (2 * k - 2 * (k - i + 2) + 1) * r))) := by
            ring
      _ = P * (1 + C Polynomial.X * X) * (1 - C Polynomial.X * X ^ (2 * r + 2)) *
            C Polynomial.X ^ (k * r + (i - 1)) *
            X ^ ((2 * k * r + (2 * (i - 1) - 1)) * (r + 1)) := by
          rw [hX, hQ]
  rw [hBi, pow_add (X : (Polynomial R)⟦X⟧) _ (2 * r + 2), ← hx0, pow_succ (C Polynomial.X)]
  clear hBi hR1 hR2 hx0
  generalize commonGGPrefix R r = P₀ at hrhs1 hrhs2 ⊢
  conv_rhs => rw [mul_add, hrhs1, hrhs2]
  ring

/-- Coupled `q`-difference boundary identity `H_{k,1}(x, q)` in terms of `H_{k,k}(x q^2, q)`
for `1 ≤ k`. -/
theorem andrewsGGH_one_eq {k : ℕ} (hk : 1 ≤ k) :
    (1 + C Polynomial.X * X) * andrewsGGH R k 1 =
      (1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGH R k k) := by
  ext1 n
  have hL : coeff n ((1 + C Polynomial.X * X) * andrewsGGH R k 1) =
      coeff n ((1 + C Polynomial.X * X) *
        ∑ r ∈ Finset.range (n + 1), (andrewsGGA R k 1 r + andrewsGGB R k 1 (r + 1))) := by
    simp only [coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha2 : a.2 ≤ n := by have := Finset.mem_antidiagonal.mp ha; omega
    congr 1
    exact coeff_andrewsGGH_eq_sum_shift_le R (le_refl 1) ha2
  have hR : coeff n ((1 - C Polynomial.X * X ^ 2) * shiftXQ2 R (andrewsGGH R k k)) =
      coeff n ((1 - C Polynomial.X * X ^ 2) * shiftXQ2 R
        (∑ r ∈ Finset.range (n + 1), (andrewsGGA R k k r + andrewsGGB R k k r))) := by
    simp only [coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha2 : a.2 ≤ n := by have := Finset.mem_antidiagonal.mp ha; omega
    congr 1
    apply coeff_shiftXQ2_eq_of_forall_le
    intro m hm
    exact coeff_andrewsGGH_eq_sum_le R hk (hm.trans ha2)
  have hmain : (1 + C (Polynomial.X : Polynomial R) * X) *
      ∑ r ∈ Finset.range (n + 1), (andrewsGGA R k 1 r + andrewsGGB R k 1 (r + 1)) =
      (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (∑ r ∈ Finset.range (n + 1), (andrewsGGA R k k r + andrewsGGB R k k r)) := by
    rw [Finset.mul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ term_one_eq R hk r
  rw [hL, hR, hmain]

/-- Coupled `q`-difference recurrence for `andrewsGGH` when `2 ≤ i ≤ k`. -/
theorem andrewsGGH_sub_pred {k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) :
    (1 + C Polynomial.X * X) * (andrewsGGH R k i - andrewsGGH R k (i - 1)) =
      C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) * (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (X * andrewsGGH R k (k - i + 1) + andrewsGGH R k (k - i + 2)) := by
  ext1 n
  have hi1 : 1 ≤ i := by omega
  have hip1 : 1 ≤ i - 1 := by omega
  have hj1a : 1 ≤ k - i + 1 := by omega
  have hj2a : 1 ≤ k - i + 2 := by omega
  have hL : coeff n ((1 + C Polynomial.X * X) * (andrewsGGH R k i - andrewsGGH R k (i - 1))) =
      coeff n ((1 + C Polynomial.X * X) * ∑ r ∈ Finset.range (n + 1),
        ((andrewsGGA R k i r - andrewsGGA R k (i - 1) r) +
          (andrewsGGB R k i (r + 1) - andrewsGGB R k (i - 1) (r + 1)))) := by
    simp only [coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha2 : a.2 ≤ n := by have := Finset.mem_antidiagonal.mp ha; omega
    refine congrArg (coeff a.1 (1 + C Polynomial.X * X) * ·) ?_
    rw [map_sub, coeff_andrewsGGH_eq_sum_shift_le R hi1 ha2,
      coeff_andrewsGGH_eq_sum_shift_le R hip1 ha2, ← map_sub, ← Finset.sum_sub_distrib]
    exact congrArg (coeff a.2)
      (Finset.sum_congr rfl fun r _ ↦ (sub_add_sub_comm _ _ _ _).symm)
  have hR : coeff n (C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) * (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (X * andrewsGGH R k (k - i + 1) + andrewsGGH R k (k - i + 2))) =
      coeff n (C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) * (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (∑ r ∈ Finset.range (n + 1),
          (X * (andrewsGGA R k (k - i + 1) r + andrewsGGB R k (k - i + 1) r) +
            (andrewsGGA R k (k - i + 2) r + andrewsGGB R k (k - i + 2) r)))) := by
    simp only [coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha2 : a.2 ≤ n := by have := Finset.mem_antidiagonal.mp ha; omega
    refine congrArg _ ?_
    apply coeff_shiftXQ2_eq_of_forall_le
    intro m hm
    rw [map_add, Finset.sum_add_distrib, ← Finset.mul_sum, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← pow_one (X : (Polynomial R)⟦X⟧), coeff_X_pow_mul', coeff_X_pow_mul']
      split_ifs with h1m
      · exact coeff_andrewsGGH_eq_sum_le R hj1a (by omega)
      · rfl
    · exact coeff_andrewsGGH_eq_sum_le R hj2a (hm.trans ha2)
  have hmain : (1 + C (Polynomial.X : Polynomial R) * X) * ∑ r ∈ Finset.range (n + 1),
      ((andrewsGGA R k i r - andrewsGGA R k (i - 1) r) +
        (andrewsGGB R k i (r + 1) - andrewsGGB R k (i - 1) (r + 1))) =
      C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) * (1 - C Polynomial.X * X ^ 2) *
        shiftXQ2 R (∑ r ∈ Finset.range (n + 1),
          (X * (andrewsGGA R k (k - i + 1) r + andrewsGGB R k (k - i + 1) r) +
            (andrewsGGA R k (k - i + 2) r + andrewsGGB R k (k - i + 2) r))) := by
    rw [Finset.mul_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_add, term_sub_pred_A R hi2 hik r, term_sub_pred_B R hi2 hik r]
    simp only [map_add, map_mul, shiftXQ2_X]
    ring
  rw [hL, hR, hmain]

/-- Coupled `q`-difference boundary identity `J_{k,1}(x, q) = J_{k,k}(x q^2, q)` for `1 ≤ k`. -/
theorem andrewsGGJ_one_eq {k : ℕ} (hk : 1 ≤ k) :
    andrewsGGJ R k 1 = shiftXQ2 R (andrewsGGJ R k k) := by
  have hu : IsUnit (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧)) :=
    (isUnit_iff_constantCoeff).mpr (by simp)
  apply hu.mul_left_cancel
  calc
    (1 + C Polynomial.X * X) * andrewsGGJ R k 1
        = ((1 + C Polynomial.X * X) * andrewsGGH R k 1) *
            (qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1) := by
          rw [andrewsGGJ_def]; ring
    _ = (shiftXQ2 R (andrewsGGH R k k)) *
          ((1 - C Polynomial.X * X ^ 2) *
            (qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1)) := by
          rw [andrewsGGH_one_eq R hk]; ring
    _ = (1 + C Polynomial.X * X) * shiftXQ2 R (andrewsGGJ R k k) := by
          rw [one_sub_C_X_mul_X_sq_mul_qPochInfRatio, andrewsGGJ_def]
          simp only [map_mul]
          ring

/-- Coupled `q`-difference recurrence for `andrewsGGJ` when `2 ≤ i ≤ k`:
`J_{k,i}(x,q) - J_{k,i-1}(x,q) = x^{i-1} q^{2i-2} J_{k,k-i+1}(x q^2, q) +
x^{i-1} q^{2i-3} J_{k,k-i+2}(x q^2, q)`. -/
theorem andrewsGGJ_sub_pred {k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) :
    andrewsGGJ R k i - andrewsGGJ R k (i - 1) =
      C Polynomial.X ^ (i - 1) * X ^ (2 * i - 2) *
          shiftXQ2 R (andrewsGGJ R k (k - i + 1)) +
        C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
          shiftXQ2 R (andrewsGGJ R k (k - i + 2)) := by
  have hu : IsUnit (1 + C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧)) :=
    (isUnit_iff_constantCoeff).mpr (by simp)
  apply hu.mul_left_cancel
  have h2i : 2 * i - 2 = (2 * i - 3) + 1 := by omega
  calc
    (1 + C Polynomial.X * X) * (andrewsGGJ R k i - andrewsGGJ R k (i - 1))
        = ((1 + C Polynomial.X * X) * (andrewsGGH R k i - andrewsGGH R k (i - 1))) *
            (qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1) := by
          rw [andrewsGGJ_def, andrewsGGJ_def]; ring
    _ = C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
          shiftXQ2 R (X * andrewsGGH R k (k - i + 1) + andrewsGGH R k (k - i + 2)) *
          ((1 - C Polynomial.X * X ^ 2) *
            (qPochNegXQOddInf R * invOfUnit (qPochXQ2EvenInf R) 1)) := by
          rw [andrewsGGH_sub_pred R hi2 hik]; ring
    _ = (1 + C Polynomial.X * X) *
          (C Polynomial.X ^ (i - 1) * X ^ (2 * i - 2) *
              shiftXQ2 R (andrewsGGJ R k (k - i + 1)) +
            C Polynomial.X ^ (i - 1) * X ^ (2 * i - 3) *
              shiftXQ2 R (andrewsGGJ R k (k - i + 2))) := by
          rw [one_sub_C_X_mul_X_sq_mul_qPochInfRatio, andrewsGGJ_def, andrewsGGJ_def, h2i, pow_succ]
          simp only [map_add, map_mul, shiftXQ2_X]
          ring

end AndrewsBivariateGG

end PowerSeries

end
