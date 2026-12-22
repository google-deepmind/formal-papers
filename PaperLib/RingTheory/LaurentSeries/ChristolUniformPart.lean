module

public import PaperLib.RingTheory.LaurentSeries.AnalyticElement
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import PaperLib.RingTheory.LaurentSeries.DworkRobbaBound
import PaperLib.RingTheory.LaurentSeries.OpenDiscWeierstrass
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.OpenDisc.Derivative
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Christol Regular-Singular Uniform Part and Generic-Disc Transfer

Formal existence, uniqueness, and Christol's generic-disc transfer equivalence for the
regular-singular uniform part of a $p$-adic linear differential system with nilpotent residue
matrix at the origin, strictly under standard Lean axioms.

## Main declarations

* `LaurentSeries.ChristolUniformPart.exists_uniformPart` and `eq_of_eulerDeriv_eq_mul_sub_mul`:
  existence and uniqueness of formal solutions $Y$ to $X Y' = A Y - Y A(0)$ when $A(0)^n = 0$.
* `LaurentSeries.ChristolUniformPart.exists_rootsOfUnity_primePow` and
  `norm_sub_one_le_of_pow_prime_eq_one`: prime-power roots of unity, orthogonality, and distance to
  $1$.
* `LaurentSeries.ChristolUniformPart.hasGenericDiscSolution_iff_exists_onOpenDisc_uniformPart_core`:
  equivalence between invertible generic-disc solutions and open-unit-disc analyticity of $Y$.

## Formalization notes

None.
-/

public section

universe u

open Filter
open scoped Topology PowerSeries Polynomial

namespace LaurentSeries.ChristolUniformPart

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

private noncomputable abbrev Od (R : Type*) [NormedCommRing R] := PowerSeries.OnOpenDisc.subring R 1

/-! ### Section 1: Formal uniform part -/

private def adEnd {L : Type u} [CommRing L] {n : ℕ} (A₀ : Mat n L) : Module.End L (Mat n L) :=
  { toFun := fun M ↦ A₀ * M - M * A₀
    map_add' := fun _ _ ↦ by rw [mul_add, add_mul]; abel
    map_smul' := fun _ _ ↦ by simp [smul_sub] }

private lemma adEnd_pow_two_mul_eq_zero {L : Type u} [CommRing L] {n : ℕ} {A₀ : Mat n L}
    (hnil : A₀ ^ n = 0) : (adEnd A₀) ^ (2 * n) = 0 := by
  let lM : Module.End L (Mat n L) :=
    { toFun := (A₀ * ·), map_add' := mul_add A₀, map_smul' := fun _ _ ↦ by simp }
  let rM : Module.End L (Mat n L) :=
    { toFun := (· * A₀), map_add' := fun _ _ ↦ add_mul _ _ A₀, map_smul' := fun _ _ ↦ by simp }
  have hlPow : ∀ k M, (lM ^ k) M = A₀ ^ k * M := fun k M ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]; rfl
  have hrPow : ∀ k M, (rM ^ k) M = M * A₀ ^ k := fun k M ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]; change (M * A₀ ^ k) * A₀ = _; rw [pow_succ, mul_assoc]
  have hcomm : Commute lM (-rM) := LinearMap.ext fun M ↦ by simp [lM, rM, mul_assoc]
  rw [show adEnd A₀ = lM + -rM from LinearMap.ext fun M ↦ by simp [adEnd, lM, rM, sub_eq_add_neg],
    hcomm.add_pow]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hle : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hApow : ∀ m, n ≤ m → A₀ ^ m = 0 := fun m hm ↦ by
    rw [← Nat.add_sub_of_le hm, pow_add, hnil, zero_mul]
  by_cases hjn : n ≤ j
  · simp [show lM ^ j = 0 from LinearMap.ext fun M ↦ by simp [hlPow, hApow j hjn]]
  · have hR0 : rM ^ (2 * n - j) = 0 :=
      LinearMap.ext fun M ↦ by simp [hrPow, hApow (2 * n - j) (by omega)]
    simp [show (-rM) ^ (2 * n - j) = 0 by rw [← neg_one_smul L rM, smul_pow, hR0, smul_zero]]

private noncomputable def shiftAdInv {L : Type u} [Field L] {n : ℕ} (A₀ : Mat n L) (c : L) :
    Module.End L (Mat n L) := c⁻¹ • ∑ r ∈ Finset.range (2 * n), (c⁻¹ • adEnd A₀) ^ r

private lemma shiftAd_inv_spec {L : Type u} [Field L] {n : ℕ} {A₀ : Mat n L} (hnil : A₀ ^ n = 0)
    {c : L} (hc : c ≠ 0) :
    (c • (1 : Module.End L (Mat n L)) - adEnd A₀) * shiftAdInv A₀ c = 1 ∧
    shiftAdInv A₀ c * (c • (1 : Module.End L (Mat n L)) - adEnd A₀) = 1 := by
  let x : Module.End L (Mat n L) := c⁻¹ • adEnd A₀
  have h1 : c • (1 : Module.End L _) - adEnd A₀ = c • (1 - x) := by
    simp [x, smul_sub, smul_smul, mul_inv_cancel₀ hc]
  have h0 : x ^ (2 * n) = 0 := by simp [x, smul_pow, adEnd_pow_two_mul_eq_zero hnil]
  refine ⟨?_, ?_⟩
  · have h := mul_geom_sum x (2 * n); rw [sub_mul, one_mul] at h
    rw [h1, shiftAdInv, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
      show (1 - x) * ∑ r ∈ Finset.range (2 * n), x ^ r = 1 - x ^ (2 * n) by
        rw [sub_mul, one_mul, ← neg_sub (x ^ (2 * n)) 1, ← h, neg_sub], h0, sub_zero]
  · have h := geom_sum_mul x (2 * n); rw [mul_sub, mul_one] at h
    rw [h1, shiftAdInv, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
      show (∑ r ∈ Finset.range (2 * n), x ^ r) * (1 - x) = 1 - x ^ (2 * n) by
        rw [mul_sub, mul_one, ← neg_sub (x ^ (2 * n)) 1, ← h, neg_sub], h0, sub_zero]

private lemma coeff_X_mul_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    (PowerSeries.X * PowerSeries.derivative f).coeff m = (m : R) * f.coeff m := by
  rcases m with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private lemma coeff_matrix_mul {R : Type*} [CommRing R] {n : ℕ} (M N : Mat n R⟦X⟧) (m : ℕ)
    (i j : Fin n) : ((M * N) i j).coeff m = ∑ k ∈ Finset.range (m + 1),
      ((M.map (PowerSeries.coeff k)) * (N.map (PowerSeries.coeff (m - k)))) i j := by
  rw [Matrix.mul_apply, map_sum, Finset.sum_congr rfl fun l _ ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (M i l).coeff a * (N l j).coeff b) m], Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mul_apply]

private lemma coeff_matrix_mul_C {R : Type*} [CommRing R] {n : ℕ} (M : Mat n R⟦X⟧) (B : Mat n R)
    (m : ℕ) (i j : Fin n) :
    ((M * B.map PowerSeries.C) i j).coeff m = ((M.map (PowerSeries.coeff m)) * B) i j := by
  rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.map_apply, PowerSeries.coeff_mul_C, Matrix.map_apply]

private noncomputable def uniformPartCoeff {L : Type u} [Field L] {n : ℕ} (A : Mat n L⟦X⟧) :
    ℕ → Mat n L :=
  Nat.strongRec fun m ih ↦ match m with
    | 0 => 1
    | m + 1 => shiftAdInv (A.map PowerSeries.constantCoeff) ((m + 1 : ℕ) : L)
        (∑ k ∈ Finset.range (m + 1), A.map (PowerSeries.coeff (k + 1)) * ih (m - k) (by omega))

/-- Formal existence of the normalized regular-singular uniform-part matrix
$Y \in \mathrm{Mat}_n(L\llbracket X \rrbracket)$ solving $X Y' = A Y - Y A(0)$ with $Y(0) = I$
when $A(0)^n = 0$. -/
theorem exists_uniformPart {L : Type u} [Field L] [CharZero L] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) L⟦X⟧) (hnil : (A.map PowerSeries.constantCoeff) ^ n = 0) :
    ∃ Y : Matrix (Fin n) (Fin n) L⟦X⟧, Y.map PowerSeries.constantCoeff = 1 ∧
      Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
        A * Y - Y * (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff g)) := by
  let Y := Matrix.of fun i j ↦ PowerSeries.mk fun m ↦ uniformPartCoeff A m i j
  have hYc : ∀ m, Y.map (PowerSeries.coeff m) = uniformPartCoeff A m := fun m ↦ by ext i j; simp [Y]
  have h0u : uniformPartCoeff A 0 = 1 := by rw [uniformPartCoeff, Nat.strongRec]
  have hA0 : A.map (PowerSeries.coeff 0) = A.map PowerSeries.constantCoeff := by
    ext a b; simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hY0 : Y.map PowerSeries.constantCoeff = 1 := by
    ext i j
    simpa [PowerSeries.coeff_zero_eq_constantCoeff, h0u] using congrFun (congrFun (hYc 0) i) j
  refine ⟨Y, hY0, Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ ?_⟩
  simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, coeff_X_mul_derivative]
  rw [show (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff g)) =
      (A.map PowerSeries.constantCoeff).map PowerSeries.C by ext a b; simp,
    coeff_matrix_mul_C, coeff_matrix_mul]
  rcases m with _ | m
  · simp [hY0]
  · rw [Finset.sum_range_succ', Nat.sub_zero, hA0, hYc (m + 1)]
    let rhs := ∑ k ∈ Finset.range (m + 1),
      A.map (PowerSeries.coeff (k + 1)) * uniformPartCoeff A (m - k)
    have hsucc : uniformPartCoeff A (m + 1) =
        shiftAdInv (A.map PowerSeries.constantCoeff) ((m + 1 : ℕ) : L) rhs := by
      conv_lhs => rw [uniformPartCoeff, Nat.strongRec]
      rfl
    have hrec := congrArg (fun f : Module.End L _ ↦ f rhs)
      (shiftAd_inv_spec hnil (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).1
    rw [mul_apply_eq_comp, one_apply_eq_self, ← hsucc] at hrec
    have hentry := congrFun (congrFun hrec i) j
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, adEnd,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    rw [show (∑ k ∈ Finset.range (m + 1),
          (A.map (PowerSeries.coeff (k + 1)) * Y.map (PowerSeries.coeff (m + 1 - (k + 1)))) i j) =
          rhs i j by
        simp only [rhs, Matrix.sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show m + 1 - (k + 1) = m - k by omega, hYc],
      show (Y i j).coeff (m + 1) = uniformPartCoeff A (m + 1) i j by simp [Y]]
    linear_combination hentry

/-- Uniqueness of formal power series solutions to $X Y' = A Y - Y A(0)$ with prescribed constant
term when $A(0)^n = 0$. -/
theorem eq_of_eulerDeriv_eq_mul_sub_mul {L : Type u} [Field L] [CharZero L] {n : ℕ}
    {A Y₁ Y₂ : Matrix (Fin n) (Fin n) L⟦X⟧} (hnil : (A.map PowerSeries.constantCoeff) ^ n = 0)
    (h0 : Y₁.map PowerSeries.constantCoeff = Y₂.map PowerSeries.constantCoeff)
    (h1 : Y₁.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
      A * Y₁ - Y₁ * (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff g)))
    (h2 : Y₂.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
      A * Y₂ - Y₂ * (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff g))) : Y₁ = Y₂ := by
  let D : Mat n L⟦X⟧ := Y₁ - Y₂
  suffices hD : ∀ m : ℕ, D.map (PowerSeries.coeff m) = 0 from
    Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ sub_eq_zero.mp <| by
      simpa [D] using congrFun (congrFun (hD m) i) j
  have hDode : D.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
      A * D - D * (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff g)) :=
    Matrix.ext fun i j ↦ by
      have h1' := congrFun (congrFun h1 i) j; have h2' := congrFun (congrFun h2 i) j
      simp only [D, Matrix.map_apply, Matrix.sub_apply, map_sub, mul_sub, sub_mul] at h1' h2' ⊢
      rw [h1', h2']; ring
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
  rcases m with _ | m
  · ext i j; simpa [D, PowerSeries.coeff_zero_eq_constantCoeff, sub_eq_zero] using
      congrFun (congrFun h0 i) j
  · have hlin : (((m + 1 : ℕ) : L) • (1 : Module.End L (Mat n L)) -
        adEnd (A.map PowerSeries.constantCoeff)) (D.map (PowerSeries.coeff (m + 1))) = 0 := by
      ext i j; have hij := congrArg (PowerSeries.coeff (m + 1)) (congrFun (congrFun hDode i) j)
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, coeff_X_mul_derivative] at hij
      rw [show (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff g)) =
          (A.map PowerSeries.constantCoeff).map PowerSeries.C by ext a b; simp,
        coeff_matrix_mul_C, coeff_matrix_mul, Finset.sum_range_succ', Nat.sub_zero,
        show A.map (PowerSeries.coeff 0) = A.map PowerSeries.constantCoeff by
          ext a b; simp [PowerSeries.coeff_zero_eq_constantCoeff],
        Finset.sum_eq_zero fun k _ ↦ by rw [ih _ (by omega), mul_zero, Matrix.zero_apply],
        zero_add] at hij
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, adEnd,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, Matrix.map_apply]; linear_combination hij
    have happ := congrArg (shiftAdInv (A.map PowerSeries.constantCoeff) ((m + 1 : ℕ) : L)) hlin
    rwa [← mul_apply_eq_comp, (shiftAd_inv_spec hnil (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).2,
      one_apply_eq_self, map_zero] at happ

/-! ### Section 2: Prime-power roots of unity and ultrametric distance to `1` -/

private lemma charZero_of_normedAlgebra_padic (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [NormedAlgebra ℚ_[p] L] : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective

private lemma norm_natCast_prime (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [NormedAlgebra ℚ_[p] L] : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
  rw [show (p : L) = algebraMap ℚ_[p] L (p : ℚ_[p]) by simp, norm_algebraMap', Padic.norm_p]

private lemma norm_natCast_le_inv_prime_of_dvd (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L] {m : ℕ} (hm : p ∣ m) :
    ‖(m : L)‖ ≤ (p : ℝ)⁻¹ := by
  have h1 : ∀ k : ℕ, ‖(k : L)‖ ≤ 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  obtain ⟨k, rfl⟩ := hm; rw [Nat.cast_mul, norm_mul, norm_natCast_prime p]
  exact mul_le_of_le_one_right (by positivity) (h1 k)

private lemma norm_sum_le_ultra {α E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {s : Finset α} {f : α → E} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x ∈ s, ‖f x‖ ≤ B) :
    ‖∑ x ∈ s, f x‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (IsUltrametricDist.norm_add_le_max _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s)) (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma norm_eq_one_of_pow_eq_one {L : Type u} [NormedField L] {m : ℕ} (hm : m ≠ 0)
    {ζ : L} (hζ : ζ ^ m = 1) : ‖ζ‖ = 1 := by
  have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ, norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg ζ) hlt hm).ne h1
  · exact (one_lt_pow₀ hgt hm).ne' h1

/-- Existence of the $p^h$-th roots of unity in an algebraically closed ultrametric extension of
$\mathbb{Q}_p$, together with their character orthogonality relation. -/
theorem exists_rootsOfUnity_primePow (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsAlgClosed L] [NormedAlgebra ℚ_[p] L] (h : ℕ) :
    ∃ S : Finset L, S.card = p ^ h ∧ (∀ ζ ∈ S, ζ ^ (p ^ h) = 1) ∧
      (∀ m : ℤ, ∑ ζ ∈ S, ζ ^ m = if ((p ^ h : ℕ) : ℤ) ∣ m then ((p ^ h : ℕ) : L) else 0) := by
  classical
  have : CharZero L := charZero_of_normedAlgebra_padic p
  let N : ℕ := p ^ h; have hNpos : 0 < N := pow_pos (Fact.out : p.Prime).pos h
  let P : L[X] := Polynomial.X ^ N - Polynomial.C 1
  have hPsep : P.Separable := ⟨-1, Polynomial.C (N : L)⁻¹ * Polynomial.X, by
    rw [show Polynomial.derivative P = Polynomial.C (N : L) * Polynomial.X ^ (N - 1) by
      simp [P, Polynomial.derivative_X_pow]]
    have hX : (Polynomial.X : L[X]) * Polynomial.X ^ (N - 1) = Polynomial.X ^ N := by
      rw [← pow_succ', Nat.sub_add_cancel hNpos]
    have hC : Polynomial.C (N : L)⁻¹ * Polynomial.C (N : L) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNpos.ne'), map_one]
    simp only [P, map_one]
    linear_combination (Polynomial.C (N : L)⁻¹ * Polynomial.C (N : L)) * hX +
      Polynomial.X ^ N * hC⟩
  let S : Finset L := P.roots.toFinset
  have hmem : ∀ ζ : L, ζ ∈ S ↔ ζ ^ N = 1 := fun ζ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hNpos 1)]
    simp [sub_eq_zero]
  have hcard : S.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPsep),
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P),
      Polynomial.natDegree_X_pow_sub_C (n := N) (1 : L)]
  refine ⟨S, hcard, fun ζ hζ ↦ (hmem ζ).mp hζ, fun m ↦ ?_⟩
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    rw [Finset.sum_congr rfl fun ζ hζ ↦ by
      rw [zpow_mul, zpow_natCast, (hmem ζ).mp hζ, one_zpow], Finset.sum_const, hcard,
      nsmul_eq_mul, mul_one]
  · let r : ℕ := (m % (N : ℤ)).toNat
    have hN_int : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hNpos
    have hmod_nn := Int.emod_nonneg m hN_int.ne'; have hmod_lt := Int.emod_lt_of_pos m hN_int
    have hr_pos : 0 < r := by
      have : m % (N : ℤ) ≠ 0 := fun h0 ↦ hd (Int.dvd_of_emod_eq_zero h0); omega
    obtain ⟨ξ, hξS, hξr⟩ : ∃ ξ ∈ S, ξ ^ r ≠ 1 := by
      by_contra hall; push Not at hall
      have hsub : S ⊆ (Polynomial.X ^ r - Polynomial.C (1 : L)).roots.toFinset := fun ζ hζ ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hr_pos 1)]
        simp [hall ζ hζ]
      have hle : N ≤ r := (hcard.symm.le.trans (Finset.card_le_card hsub)).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
          (Polynomial.natDegree_X_pow_sub_C (n := r) (1 : L))))
      omega
    have hξ0 : ξ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← (hmem ξ).mp hξS, h0, zero_pow hNpos.ne'])
    have hpow_r : ξ ^ m = ξ ^ r := by
      rw [show m = (N : ℤ) * (m / (N : ℤ)) + (r : ℤ) by
          have := Int.mul_ediv_add_emod m (N : ℤ); omega,
        zpow_add₀ hξ0, zpow_mul, zpow_natCast, (hmem ξ).mp hξS, one_zpow, one_mul, zpow_natCast]
    have hshift : ξ ^ m * ∑ ζ ∈ S, ζ ^ m = ∑ ζ ∈ S, ζ ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_bij (fun ζ _ ↦ ξ * ζ)
        (fun ζ hζ ↦ (hmem _).mpr (by rw [mul_pow, (hmem ξ).mp hξS, (hmem ζ).mp hζ, mul_one]))
        (fun _ _ _ _ h ↦ mul_left_cancel₀ hξ0 h)
        (fun ζ hζ ↦ ⟨ξ⁻¹ * ζ, (hmem _).mpr (by
          rw [mul_pow, inv_pow, (hmem ξ).mp hξS, inv_one, (hmem ζ).mp hζ, one_mul]), by simp [hξ0]⟩)
        (fun ζ _ ↦ (mul_zpow ξ ζ m).symm)
    exact (mul_eq_zero.mp (show (ξ ^ m - 1) * ∑ ζ ∈ S, ζ ^ m = 0 by
      rw [sub_mul, one_mul, hshift, sub_self])).resolve_left (sub_ne_zero.mpr (by rwa [hpow_r]))

private lemma add_one_pow_sub_one_eq {L : Type u} [CommRing L] {p : ℕ} (hp : 0 < p) (y : L) :
    (y + 1) ^ p - 1 = y ^ p + ∑ r ∈ Finset.Ioo 0 p, (p.choose r : L) * y ^ r := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [show Finset.range p = insert 0 (Finset.Ioo 0 p) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega,
    Finset.sum_insert (by simp), pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Finset.sum_congr rfl fun r _ ↦ mul_comm (y ^ r) (p.choose r : L)]
  ring

private lemma norm_choose_sum_le_of_le_one (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
    {a : ℕ} {y : L} (hy : ‖y‖ ≤ 1) :
    ‖∑ r ∈ Finset.Ioo a p, (p.choose r : L) * y ^ (r - a)‖ ≤ (p : ℝ)⁻¹ * ‖y‖ :=
  norm_sum_le_ultra (by positivity) fun r hr ↦ by
    simp only [Finset.mem_Ioo] at hr; rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_natCast_le_inv_prime_of_dvd p
        (Nat.Prime.dvd_choose_self Fact.out (by omega) hr.2))
      ((pow_le_pow_of_le_one (norm_nonneg y) hy (by omega)).trans_eq (pow_one _))
      (by positivity) (by positivity)

/-- Sharp ultrametric bound $\lVert \zeta - 1 \rVert \le p^{-1 / (p^{h - 1}(p - 1))}$ for every
$p^h$-th root of unity $\zeta$ with $h \ge 1$. -/
theorem norm_sub_one_le_of_pow_prime_eq_one (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
    {h : ℕ} (hh : 1 ≤ h) {ζ : L} (hζ : ζ ^ (p ^ h) = 1) :
    ‖ζ - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ (h - 1) * ((p : ℝ) - 1))) := by
  have hp : p.Prime := Fact.out; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1_lt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1_lt
  have hle1 : ∀ {m : ℕ} {u : L}, m ≠ 0 → u ^ m = 1 → ‖u - 1‖ ≤ 1 := fun hm hu ↦ by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (by simp [norm_eq_one_of_pow_eq_one hm hu])
  obtain ⟨d, rfl⟩ : ∃ d, h = d + 1 := ⟨h - 1, by omega⟩
  clear hh; rw [Nat.add_sub_cancel]
  induction d generalizing ζ with
  | zero =>
    rw [pow_zero, one_mul]; rw [zero_add, pow_one] at hζ
    by_cases hζ1 : ζ = 1
    · rw [hζ1, sub_self, norm_zero]; exact Real.rpow_nonneg hp_pos.le _
    · let y : L := ζ - 1; let S : L := ∑ r ∈ Finset.Ioo 1 p, (p.choose r : L) * y ^ (r - 1)
      have hy_le : ‖y‖ ≤ 1 := hle1 hp.ne_zero hζ
      have hbin : y ^ (p - 1) = -((p : L) + S) := by
        have hexp := add_one_pow_sub_one_eq hp.pos y
        rw [sub_add_cancel, hζ, sub_self, show Finset.Ioo 0 p = insert 1 (Finset.Ioo 1 p) by
            ext r; simp only [Finset.mem_Ioo, Finset.mem_insert]; have := hp.two_le; omega,
          Finset.sum_insert (by simp), Nat.choose_one_right, pow_one,
          show y ^ p = y * y ^ (p - 1) by conv_lhs => rw [← Nat.sub_add_cancel hp.pos, pow_succ'],
          show ∑ r ∈ Finset.Ioo 1 p, (p.choose r : L) * y ^ r = y * S by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr1 : 1 ≤ r := by simp only [Finset.mem_Ioo] at hr; omega
            rw [show y ^ r = y * y ^ (r - 1) by
              conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']]; ring] at hexp
        linear_combination (mul_eq_zero.mp (by linear_combination -hexp :
          y * (y ^ (p - 1) + (p : L) + S) = 0)).resolve_left (sub_ne_zero.mpr hζ1)
      have hpow_le : ‖y‖ ^ ((p : ℝ) - 1) ≤ (p : ℝ) ^ (-1 : ℝ) := by
        rw [show (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hp.pos, Nat.cast_one],
          Real.rpow_natCast, ← norm_pow, hbin, norm_neg, Real.rpow_neg_one]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_natCast_prime p])
          ((norm_choose_sum_le_of_le_one p (a := 1) hy_le).trans
            (mul_le_of_le_one_right (by positivity) hy_le)))
      calc ‖y‖ = (‖y‖ ^ ((p : ℝ) - 1)) ^ (((p : ℝ) - 1)⁻¹) := by
            rw [← Real.rpow_mul (norm_nonneg y), mul_inv_cancel₀ hp1_pos.ne', Real.rpow_one]
        _ ≤ ((p : ℝ) ^ (-1 : ℝ)) ^ (((p : ℝ) - 1)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hpow_le (inv_nonneg.mpr hp1_pos.le)
        _ = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
            rw [← Real.rpow_mul hp_pos.le, div_eq_mul_inv]
  | succ d ih =>
    let y : L := ζ - 1; let B : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ d * ((p : ℝ) - 1)))
    have hy_le : ‖y‖ ≤ 1 := hle1 (pow_ne_zero _ hp.ne_zero) hζ
    have hpinv : (p : ℝ)⁻¹ ≤ B := by
      have hden : (1 : ℝ) ≤ (p : ℝ) ^ d * ((p : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
        nlinarith [one_le_pow₀ (n := d) hp1_lt.le]
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hp1_lt.le
        (by rw [neg_div, neg_le_neg_iff]; exact div_le_one_of_le₀ hden (by linarith))
    have hpow_le : ‖y‖ ^ (p : ℝ) ≤ B := by
      have hbin : y ^ p = (ζ ^ p - 1) + -(∑ r ∈ Finset.Ioo 0 p, (p.choose r : L) * y ^ r) := by
        have h := add_one_pow_sub_one_eq hp.pos y; rw [sub_add_cancel] at h; linear_combination -h
      rw [Real.rpow_natCast, ← norm_pow, hbin]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (ih (by rw [← pow_mul, ← pow_succ', hζ])) ?_)
      rw [norm_neg]
      exact (by simpa using norm_choose_sum_le_of_le_one p (a := 0) hy_le :
        ‖∑ r ∈ Finset.Ioo 0 p, (p.choose r : L) * y ^ r‖ ≤ (p : ℝ)⁻¹ * ‖y‖).trans
        ((mul_le_of_le_one_right (by positivity) hy_le).trans hpinv)
    calc ‖y‖ = (‖y‖ ^ (p : ℝ)) ^ ((p : ℝ)⁻¹) := by
          rw [← Real.rpow_mul (norm_nonneg y), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
      _ ≤ B ^ ((p : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
      _ = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ (d + 1) * ((p : ℝ) - 1))) := by
          rw [← Real.rpow_mul hp_pos.le]; congr 1; rw [pow_succ]; field_simp

/-! ### Section 3: Constant-term exponential `expNilpotent` and logarithm vanishing on roots -/

private noncomputable def constOd {L : Type u} [NormedField L] : L →+* Od L where
  toFun c := ⟨PowerSeries.C c, PowerSeries.OnOpenDisc.mem_subring.mpr (PowerSeries.onOpenDisc_C c)⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)

private noncomputable def logOd (L : Type u) [NormedField L] [CharZero L] : Od L :=
  ⟨PowerSeries.log L, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_log⟩

private lemma eq_of_shiftedEulerDeriv_eq_mul {R : Type*} [Field R] [CharZero R] {n : ℕ}
    {B U V : Mat n R⟦X⟧} (h0 : U.map PowerSeries.constantCoeff = V.map PowerSeries.constantCoeff)
    (hU : U.map (fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f) = B * U)
    (hV : V.map (fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f) = B * V) : U = V := by
  let D := U - V
  suffices hall : ∀ k : ℕ, D.map (PowerSeries.coeff k) = 0 from Matrix.ext fun i j ↦
    PowerSeries.ext fun k ↦ sub_eq_zero.mp <| by simpa [D] using congrFun (congrFun (hall k) i) j
  have hD : D.map (fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f) = B * D :=
    Matrix.ext fun i j ↦ by
      have hu := congrFun (congrFun hU i) j; have hv := congrFun (congrFun hV i) j
      simp only [D, Matrix.map_apply, Matrix.sub_apply, map_sub, mul_sub] at hu hv ⊢; rw [hu, hv]
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  rcases k with _ | k
  · ext i j; simpa [D, PowerSeries.coeff_zero_eq_constantCoeff, sub_eq_zero] using
      congrFun (congrFun h0 i) j
  · ext i j; have hij := congrArg (PowerSeries.coeff k) (congrFun (congrFun hD i) j)
    simp only [Matrix.map_apply, add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
      coeff_X_mul_derivative, coeff_matrix_mul] at hij
    rw [Finset.sum_eq_zero fun r _ ↦ by rw [ih _ (by omega), mul_zero, Matrix.zero_apply],
      show (D i j).coeff k = 0 by
        simpa [Matrix.map_apply] using congrFun (congrFun (ih k (Nat.lt_succ_self k)) i) j,
      mul_zero, add_zero] at hij
    exact (mul_eq_zero.mp hij).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)

private lemma matrix_map_shiftedEulerDeriv_eq {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) {U B : Mat n R⟦X⟧} {B' : Mat n S⟦X⟧}
    (hode : U.map (fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f) = B * U)
    (hB : B.map (PowerSeries.map φ) = B') :
    (U.map (PowerSeries.map φ)).map (fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f) =
      B' * U.map (PowerSeries.map φ) := by
  rw [← hB]; have hm := congrArg (PowerSeries.map φ).mapMatrix hode
  rw [map_mul] at hm; simp only [RingHom.mapMatrix_apply] at hm; rw [← hm]
  refine Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ ?_
  simp only [Matrix.map_apply, add_mul, one_mul, map_add, map_mul, map_one, PowerSeries.map_X,
    PowerSeries.coeff_map, PowerSeries.coeff_derivative, coeff_X_mul_derivative]
  rcases k with _ | k
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, PowerSeries.coeff_derivative,
      mul_comm]

private lemma evalAt_log_mul_add {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [CharZero L] {a b : L} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (PowerSeries.log L).evalAt ((1 + a) * (1 + b) - 1) =
      (PowerSeries.log L).evalAt a + (PowerSeries.log L).evalAt b := by
  have h1a : ‖(1 : L) + a‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using ha.ne'),
      norm_one, max_eq_left ha.le]
  have h1a1 : ‖(1 : L) + a‖ * (1 : ℝ) ≤ 1 := by rw [h1a, one_mul]
  let aff := TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha h1a1
  let g : L⟦X⟧ := (aff (logOd L) : L⟦X⟧) - PowerSeries.C ((PowerSeries.log L).evalAt a)
  have hg_eq : g = PowerSeries.log L := by
    let xOd : Od L := PowerSeries.OnOpenDisc.polynomialHom Polynomial.X
    have hres_1X : (aff (1 + xOd) : L⟦X⟧) = PowerSeries.C (1 + a) * (1 + PowerSeries.X) := by
      rw [map_add, map_one, Subring.coe_add, OneMemClass.coe_one,
        show (aff xOd : L⟦X⟧) = PowerSeries.C a + PowerSeries.C (1 + a) * PowerSeries.X by
          have hX := congrArg Subtype.val (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom_X ha h1a1)
          rw [show xOd = PowerSeries.OnOpenDisc.polynomialHom Polynomial.X from rfl, hX]
          simp only [Subring.coe_add, Subring.coe_mul,
            PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X]
          rfl]
      rw [map_add, map_one]; ring
    have hmul := congrArg (fun x : Od L ↦ (aff x : L⟦X⟧))
      (Subtype.ext (by
          simpa [xOd, logOd, PowerSeries.OnOpenDisc.coe_polynomialHom,
            TauCeti.PowerSeries.OnOpenDisc.coe_derivative] using
            (mul_comm _ _).trans (PowerSeries.derivative_log_mul_one_add_X (A := L))) :
        (1 + xOd) * TauCeti.PowerSeries.OnOpenDisc.derivative (logOd L) = 1)
    rw [map_mul, Subring.coe_mul, hres_1X, map_one, OneMemClass.coe_one] at hmul
    have hdg : PowerSeries.derivative g =
        PowerSeries.C (1 + a) *
          (aff (TauCeti.PowerSeries.OnOpenDisc.derivative (logOd L)) : L⟦X⟧) := by
      have hd := congrArg Subtype.val
        (TauCeti.PowerSeries.OnOpenDisc.derivative_affineAlgHom ha h1a1 (logOd L))
      rw [TauCeti.PowerSeries.OnOpenDisc.coe_derivative] at hd
      simp only [g, map_sub, PowerSeries.derivative_C, sub_zero]; rw [hd]
      exact PowerSeries.smul_eq_C_mul _ _
    have hderiv0 : PowerSeries.derivative (g - PowerSeries.log L) = 0 :=
      (mul_eq_zero.mp (by
        simp only [map_sub, mul_sub, mul_comm (1 + PowerSeries.X) (PowerSeries.derivative
          (PowerSeries.log L)), PowerSeries.derivative_log_mul_one_add_X, hdg]
        linear_combination hmul :
          (1 + PowerSeries.X) * PowerSeries.derivative (g - PowerSeries.log L) = 0)).resolve_left
        fun h0 ↦ (one_ne_zero (α := L)) (by simpa using congrArg PowerSeries.constantCoeff h0)
    refine sub_eq_zero.mp (PowerSeries.ext fun k ↦ ?_)
    rcases k with _ | k
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, g, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_log, sub_zero]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,
        TauCeti.PowerSeries.OnOpenDisc.coe_affineAlgHom ha h1a1 (logOd L),
        PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_taylor]; simp [logOd]
    · have hk := congrArg (PowerSeries.coeff k) hderiv0
      rw [PowerSeries.coeff_derivative, map_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)
  have hlogb : (PowerSeries.log L).evalAt b =
      (PowerSeries.log L).evalAt ((1 + a) * (1 + b) - 1) - (PowerSeries.log L).evalAt a := by
    rw [congrArg (fun f : L⟦X⟧ ↦ f.evalAt b) hg_eq.symm,
      show g = (aff (logOd L) : L⟦X⟧) + PowerSeries.C (-((PowerSeries.log L).evalAt a))
        by simp [g, map_neg, sub_eq_add_neg],
      PowerSeries.OnOpenDisc.evalAt_add
        (PowerSeries.OnOpenDisc.mem_subring.mp (aff (logOd L)).property)
        (PowerSeries.onOpenDisc_C _) hb, PowerSeries.evalAt_C, Algebra.algebraMap_self,
      RingHom.id_apply, ← sub_eq_add_neg,
      TauCeti.PowerSeries.OnOpenDisc.coe_affineAlgHom ha h1a1 (logOd L),
      show (logOd L : L⟦X⟧) = PowerSeries.log L from rfl,
      PowerSeries.OnOpenDisc.evalAt_rescale_taylor (u := 1 + a) (b := b)
        PowerSeries.onOpenDisc_log ha (by rw [h1a, one_mul]; exact hb),
      show (1 + a) * b + a = (1 + a) * (1 + b) - 1 by ring]
  linear_combination -hlogb

private lemma evalAt_log_root_sub_one {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [CharZero L] {m : ℕ} (hm : m ≠ 0) {ζ : L} (hζ : ζ ^ m = 1)
    (hlt : ‖ζ - 1‖ < 1) : (PowerSeries.log L).evalAt (ζ - 1) = 0 := by
  have h1a : ‖(1 : L) + (ζ - 1)‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hlt.ne'),
      norm_one, max_eq_left hlt.le]
  have hpow : ∀ k : ℕ, ‖(1 + (ζ - 1)) ^ k - 1‖ < 1 ∧
      (PowerSeries.log L).evalAt ((1 + (ζ - 1)) ^ k - 1) =
        (k : L) * (PowerSeries.log L).evalAt (ζ - 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [show (1 + (ζ - 1)) ^ (k + 1) - 1 = ((1 + (ζ - 1)) ^ k - 1) * (1 + (ζ - 1)) + (ζ - 1)
          by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (by rw [norm_mul, h1a, mul_one]; exact ih.1) hlt)
      · have hstep := evalAt_log_mul_add ih.1 hlt
        rw [show (1 + ((1 + (ζ - 1)) ^ k - 1)) * (1 + (ζ - 1)) - 1 =
          (1 + (ζ - 1)) ^ (k + 1) - 1 by ring, ih.2] at hstep
        rw [hstep, Nat.cast_succ]; ring
  have h := (hpow m).2; have h0 : (PowerSeries.log L).evalAt (0 : L) = 0 :=
    (PowerSeries.onOpenDisc_log (K := L)).hasSum_evalAt (A := L) (by simp) |>.unique
      (hasSum_zero.congr_fun fun n ↦ by cases n <;> simp [PowerSeries.coeff_log])
  rw [add_sub_cancel, hζ, sub_self, h0] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hm)

private noncomputable def expNilpotent {L : Type u} [NormedField L] {n : ℕ} (A₀ : Mat n L)
    (t : Od L) : Mat n (Od L) :=
  ∑ j ∈ Finset.range n, (constOd (j.factorial : L)⁻¹ * t ^ j) • (A₀.map constOd) ^ j

private noncomputable def expNilpotentLogUnit {L : Type u} [NormedField L] [CharZero L] {n : ℕ}
    {A₀ : Mat n L} (hnil : A₀ ^ n = 0) : (Mat n (Od L))ˣ :=
  let B := A₀.map constOd; let R := ∑ k ∈ Finset.range (n - 1),
    (constOd ((k + 1).factorial : L)⁻¹ * logOd L ^ (k + 1)) • B ^ k
  let N := B * R
  have hinv : expNilpotent A₀ (logOd L) * (∑ r ∈ Finset.range n, (-N) ^ r) = 1 ∧
      (∑ r ∈ Finset.range n, (-N) ^ r) * expNilpotent A₀ (logOd L) = 1 := by
    rcases n with _ | n
    · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · have hsplit : expNilpotent A₀ (logOd L) = 1 - (-N) := by
        rw [sub_neg_eq_add, expNilpotent, Finset.sum_range_succ', add_comm (1 : Mat _ _)]
        congr 1
        · simp only [N, R, Nat.add_sub_cancel, Finset.mul_sum, Matrix.mul_smul, ← pow_succ']; rfl
        · simp
      have hcomm : Commute B R := by
        simp only [Commute, SemiconjBy, R, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
          Matrix.smul_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_succ', ← pow_succ]
      have hNnil : (-N) ^ (n + 1) = 0 := by
        rw [← neg_one_smul (Od L) N, smul_pow, hcomm.mul_pow,
          show B ^ (n + 1) = 0 by
            rw [show B ^ (n + 1) = (A₀ ^ (n + 1)).map constOd from
              (map_pow constOd.mapMatrix A₀ (n + 1)).symm, hnil]; ext i j; simp,
          zero_mul, smul_zero]
      exact ⟨by rw [hsplit, ← neg_sub (-N) 1, neg_mul, mul_geom_sum, neg_sub, hNnil, sub_zero],
        by rw [hsplit, ← neg_sub (-N) 1, mul_neg, geom_sum_mul, neg_sub, hNnil, sub_zero]⟩
  Units.mk (expNilpotent A₀ (logOd L)) (∑ r ∈ Finset.range n, (-N) ^ r) hinv.1 hinv.2

private lemma expNilpotent_map_eq_one {L : Type u} [NormedField L] {n : ℕ} (A₀ : Mat n L)
    (t : Od L) (φ : Od L →+* L) (hφt : φ t = 0) : (expNilpotent A₀ t).map φ = 1 := by
  rcases n with _ | n
  · exact Subsingleton.elim _ _
  · ext i j; rw [Matrix.map_apply, expNilpotent, Matrix.sum_apply, map_sum, Finset.sum_range_succ',
      Finset.sum_eq_zero fun k _ ↦ by
        simp [Matrix.smul_apply, smul_eq_mul, hφt, zero_pow (Nat.succ_ne_zero k)], zero_add]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private lemma expNilpotentLog_ode {L : Type u} [NormedField L] [CharZero L] {n : ℕ} {A₀ : Mat n L}
    (hnil : A₀ ^ n = 0) :
    ((expNilpotent A₀ (logOd L)).map fun g ↦
      (1 + PowerSeries.X) * PowerSeries.derivative (g : L⟦X⟧)) =
      (A₀.map PowerSeries.C) * (expNilpotent A₀ (logOd L)).map Subtype.val := by
  rcases n with _ | n
  · exact Subsingleton.elim _ _
  · let B := A₀.map PowerSeries.C
    let c : ℕ → L⟦X⟧ := fun k ↦ PowerSeries.C (k.factorial : L)⁻¹ * PowerSeries.log L ^ k
    have hB_C : ∀ k : ℕ, B ^ k = (A₀ ^ k).map PowerSeries.C := fun k ↦
      (map_pow (PowerSeries.C (R := L)).mapMatrix A₀ k).symm
    have hval : (expNilpotent A₀ (logOd L)).map Subtype.val =
        ∑ j ∈ Finset.range (n + 1), c j • B ^ j := Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, expNilpotent, Matrix.sum_apply, Matrix.sum_apply]
      change (PowerSeries.OnOpenDisc.subring L 1).subtype (∑ k ∈ Finset.range (n + 1),
        ((constOd (k.factorial : L)⁻¹ * logOd L ^ k) • (A₀.map constOd) ^ k) i j) = _
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpk : (((A₀.map constOd) ^ k) i j : L⟦X⟧) = (B ^ k) i j := by
        rw [show (A₀.map constOd) ^ k = (A₀ ^ k).map constOd from
          (map_pow constOd.mapMatrix A₀ k).symm, hB_C k]; rfl
      simpa [c, Matrix.smul_apply, smul_eq_mul, constOd, logOd] using congrArg (c k * ·) hpk
    rw [hval, Finset.mul_sum]; refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.map_apply, Matrix.sum_apply,
      show ((expNilpotent A₀ (logOd L)) i j : L⟦X⟧) =
          ∑ k ∈ Finset.range (n + 1), c k * (B ^ k) i j by
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hval i) j,
      map_sum, Finset.mul_sum, Finset.sum_range_succ',
      show (1 + PowerSeries.X) * PowerSeries.derivative (c 0 * (B ^ 0) i j) = 0 by
        rw [hB_C 0, pow_zero, Matrix.map_apply]; simp [c], add_zero,
      Finset.sum_congr rfl fun k _ ↦ show (1 + PowerSeries.X) *
          PowerSeries.derivative (c (k + 1) * (B ^ (k + 1)) i j) = c k * (B * B ^ k) i j by
        rw [hB_C (k + 1), Matrix.map_apply, Derivation.leibniz, PowerSeries.derivative_C, smul_zero,
          zero_add, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
          PowerSeries.derivative_pow, Nat.add_sub_cancel, ← Matrix.map_apply (f := PowerSeries.C),
          ← hB_C (k + 1), smul_eq_mul, smul_eq_mul, pow_succ',
          show ((k + 1 : ℕ) : L⟦X⟧) = PowerSeries.C ((k + 1 : ℕ) : L) by simp]
        rw [show (1 + PowerSeries.X) * ((B * B ^ k) i j * (PowerSeries.C ((k + 1).factorial : L)⁻¹ *
            (PowerSeries.C ((k + 1 : ℕ) : L) * PowerSeries.log L ^ k *
              PowerSeries.derivative (PowerSeries.log L)))) =
            (PowerSeries.C (((k + 1).factorial : L)⁻¹ * ((k + 1 : ℕ) : L)) *
              PowerSeries.log L ^ k) * (PowerSeries.derivative (PowerSeries.log L) *
              (1 + PowerSeries.X)) * (B * B ^ k) i j by rw [map_mul]; ring,
          show ((k + 1).factorial : L)⁻¹ * ((k + 1 : ℕ) : L) = (k.factorial : L)⁻¹ by
            rw [Nat.factorial_succ, Nat.cast_mul]
            field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)],
          PowerSeries.derivative_log_mul_one_add_X, mul_one],
      Finset.sum_range_succ, show (B * (c n • B ^ n)) i j = 0 by
        rw [Matrix.mul_smul, ← pow_succ', show B ^ (n + 1) = 0 by rw [hB_C, hnil]; ext a b; simp,
          smul_zero, Matrix.zero_apply], add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-! ### Section 4: Shared analytic helpers and forward transfer direction -/

private lemma norm_hasSum_le_ultra {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {f : ℕ → E} {s : E} (hf : HasSum f s) {B : ℝ} (hB : 0 ≤ B) (h : ∀ k, ‖f k‖ ≤ B) : ‖s‖ ≤ B :=
  le_of_tendsto hf.norm (Eventually.of_forall fun _ ↦ norm_sum_le_ultra hB fun k _ ↦ h k)

private lemma pow_mul_pow_le_factorial_div {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (d m : ℕ) :
    (m : ℝ) ^ d * r ^ m ≤ (d.factorial : ℝ) / (-Real.log r) ^ d := by
  have hδ : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  have hrm : 0 < r ^ m := pow_pos hr m
  have hexp : ((m : ℝ) * (-Real.log r)) ^ d / (d.factorial : ℝ) ≤ (r ^ m)⁻¹ := by
    have h1 := (Finset.single_le_sum
      (f := fun i ↦ ((m : ℝ) * (-Real.log r)) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (d + 1))
    rwa [show Real.exp ((m : ℝ) * (-Real.log r)) = (r ^ m)⁻¹ by
      rw [mul_neg, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hr]] at h1
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp hrm.le
  rw [mul_right_comm, inv_mul_cancel₀ hrm.ne', one_mul, mul_pow] at hmul
  rw [le_div_iff₀ (pow_pos hδ d)]; linarith

private lemma onOpenDisc_one_of_norm_coeff_le_poly {K : Type u} [NormedField K]
    {f : K⟦X⟧} {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → ‖f.coeff m‖ ≤ C * (m : ℝ) ^ d) : f.OnOpenDisc 1 := by
  refine PowerSeries.onOpenDisc_iff.mpr fun r hr hr1 ↦ ?_
  rw [PowerSeries.isRestricted_iff']
  let K₀ : ℝ := C * ((d + 1).factorial : ℝ) / (-Real.log r) ^ (d + 1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    (by simpa [K₀] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul K₀)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := pow_mul_pow_le_factorial_div hr hr1 (d + 1) m; rw [pow_succ] at h1
  have hrm : (m : ℝ) ^ d * r ^ m ≤
      (((d + 1).factorial : ℝ) / (-Real.log r) ^ (d + 1)) * (m : ℝ)⁻¹ :=
    (show (m : ℝ) ^ d * r ^ m = ((m : ℝ) ^ d * (m : ℝ) * r ^ m) * (m : ℝ)⁻¹ by
      field_simp [hm_pos.ne']).trans_le (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hm_pos.le))
  exact (by nlinarith [h m hm, pow_nonneg hr.le m] :
    ‖f.coeff m‖ * r ^ m ≤ C * ((m : ℝ) ^ d * r ^ m)).trans <|
    (mul_le_mul_of_nonneg_left hrm hC).trans_eq (by ring)

private lemma mul_deriv_matrix_mul {R : Type*} [CommRing R] {n : ℕ} (q : R⟦X⟧) (M N : Mat n R⟦X⟧) :
    (M * N).map (fun f ↦ q * PowerSeries.derivative f) =
      M.map (fun f ↦ q * PowerSeries.derivative f) * N +
        M * N.map (fun f ↦ q * PowerSeries.derivative f) := by
  ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Derivation.leibniz, smul_eq_mul]; ring

private lemma matrix_map_ps_constCoeff_one {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) {U : Mat n R⟦X⟧} (hU : U.map PowerSeries.constantCoeff = 1) :
    (U.map (PowerSeries.map φ)).map PowerSeries.constantCoeff = 1 := by
  ext i j; have h := congrFun (congrFun hU i) j
  simp only [Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map] at h ⊢
  rw [h]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

section Disc

variable {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] {n : ℕ}

private noncomputable def discToOd [IsAlgClosed L] : DiscAnalyticElement L L →+* Od L where
  toFun g := ⟨DiscAnalyticElement.toPowerSeries (fun _ ↦ rfl) g,
    PowerSeries.OnOpenDisc.mem_subring.mpr <|
      PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨‖(g : AnalyticElement L)‖, by
        rintro _ ⟨m, rfl⟩; dsimp only; rw [DiscAnalyticElement.coeff_toPowerSeries]
        exact (AmiceRing.norm_le_iff.mp le_rfl) m⟩⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)

private lemma norm_iota_coeff_le_matrix_sum (ι : AnalyticElement L →+* Od (AnalyticElement L))
    (hι_norm : ∀ (f : AnalyticElement L) (k : ℕ), ‖((ι f : (AnalyticElement L)⟦X⟧).coeff k)‖ ≤ ‖f‖)
    (A : Mat n (DiscAnalyticElement L L)) (i j : Fin n) (k : ℕ) :
    ‖((ι (A i j).val : (AnalyticElement L)⟦X⟧).coeff k)‖ ≤
      1 + ∑ a : Fin n, ∑ b : Fin n, ‖(A a b : AnalyticElement L)‖ := by
  have hle := (hι_norm (A i j).val k).trans <|
    (Finset.single_le_sum (f := fun b ↦ ‖(A i b : AnalyticElement L)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ b : Fin n, ‖(A a b : AnalyticElement L)‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
  linarith

private lemma hasSum_coeff_evalAt_analytic {f : (AnalyticElement L)⟦X⟧} (hf : f.OnOpenDisc 1)
    {c : L} (hc : ‖c‖ < 1) (m : ℤ) : HasSum (fun k : ℕ ↦ (f.coeff k).val.coeff m * c ^ k)
      ((f.evalAt (algebraMap L (AnalyticElement L) c)).val.coeff m) := by
  have hsum : HasSum (fun k ↦ f.coeff k * (algebraMap L (AnalyticElement L) c) ^ k)
      (f.evalAt (algebraMap L (AnalyticElement L) c)) := by
    simpa [smul_eq_mul] using hf.hasSum_evalAt (A := AnalyticElement L) (by rwa [norm_algebraMap'])
  let φ : AnalyticElement L →+ L :=
    { toFun := fun g ↦ g.val.coeff m, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  have hcont : Continuous φ := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    change ‖x.val.coeff m - y.val.coeff m‖ ≤ ‖x - y‖
    rw [← AmiceRing.coeff_sub, ← AnalyticElement.val_sub]
    exact (AmiceRing.norm_le_iff.mp (le_refl ‖(x - y).val‖)) m).continuous
  refine (hsum.map φ hcont).congr_fun fun k ↦ ?_
  change (f.coeff k).val.coeff m * c ^ k =
    (f.coeff k * (algebraMap L (AnalyticElement L) c) ^ k).val.coeff m
  rw [← map_pow, mul_comm (f.coeff k), ← Algebra.smul_def, AnalyticElement.val_smul,
    AmiceRing.coeff_smul, mul_comm]

private lemma evalAt_mem_disc_of_coeff_mem [IsAlgClosed L] {f : (AnalyticElement L)⟦X⟧}
    (hf : f.OnOpenDisc 1) (hmem : ∀ k, f.coeff k ∈ DiscAnalyticElement L L) {c : L} (hc : ‖c‖ < 1) :
    f.evalAt (algebraMap L (AnalyticElement L) c) ∈ DiscAnalyticElement L L := by
  rw [LaurentSeries.mem_discAnalyticElement_iff (fun _ ↦ rfl)]; intro m hm
  exact (hasSum_coeff_evalAt_analytic hf hc m).unique (hasSum_zero.congr_fun fun k ↦ by
    simpa [AnalyticElement.toAmice_apply] using congrArg (· * c ^ k)
      ((LaurentSeries.mem_discAnalyticElement_iff (fun _ ↦ rfl) _).mp (hmem k) m hm))

private lemma eulerDeriv_evalAt_analytic {f : (AnalyticElement L)⟦X⟧} (hf : f.OnOpenDisc 1)
    {c : L} (hc : ‖c‖ < 1) :
    AnalyticElement.eulerDeriv (f.evalAt (algebraMap L (AnalyticElement L) c)) =
      (PowerSeries.mk fun k ↦ AnalyticElement.eulerDeriv (f.coeff k)).evalAt
        (algebraMap L (AnalyticElement L) c) := by
  have ha : ‖algebraMap L (AnalyticElement L) c‖ < 1 := by rwa [norm_algebraMap']
  have hsum : HasSum (fun k ↦ f.coeff k * (algebraMap L (AnalyticElement L) c) ^ k)
      (f.evalAt (algebraMap L (AnalyticElement L) c)) := by
    simpa [smul_eq_mul] using hf.hasSum_evalAt (A := AnalyticElement L) ha
  have hcont : Continuous (AnalyticElement.eulerDeriv (K := L)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
      exact AnalyticElement.norm_eulerDeriv_le (x - y)).continuous
  have hmk_od : (PowerSeries.mk fun k ↦ AnalyticElement.eulerDeriv (f.coeff k)).OnOpenDisc 1 :=
    PowerSeries.onOpenDisc_iff.mpr fun r hr hr1 ↦ by
      have hfr := PowerSeries.onOpenDisc_iff.mp hf r hr hr1
      rw [PowerSeries.isRestricted_iff'] at hfr ⊢
      exact squeeze_zero (fun _ ↦ by positivity) (fun k ↦ mul_le_mul_of_nonneg_right
        (by simpa using AnalyticElement.norm_eulerDeriv_le (f.coeff k)) (pow_nonneg hr.le k)) hfr
  have h2 : HasSum (fun k ↦ AnalyticElement.eulerDeriv (f.coeff k) *
        (algebraMap L (AnalyticElement L) c) ^ k)
      ((PowerSeries.mk fun k ↦ AnalyticElement.eulerDeriv (f.coeff k)).evalAt
        (algebraMap L (AnalyticElement L) c)) := by
    simpa [smul_eq_mul] using hmk_od.hasSum_evalAt (A := AnalyticElement L) ha
  refine (hsum.map AnalyticElement.eulerDeriv.toAddMonoidHom hcont).unique (h2.congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  change AnalyticElement.eulerDeriv (f.coeff k * (algebraMap L (AnalyticElement L) c) ^ k) = _
  rw [← map_pow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add, smul_eq_mul,
    mul_comm]

private noncomputable def formalShiftedCoeff (B : ℕ → Mat n (DiscAnalyticElement L L)) :
    ℕ → Mat n (DiscAnalyticElement L L) :=
  Nat.strongRec fun k ih ↦ match k with
    | 0 => 1
    | k + 1 => (((k + 1 : ℕ) : L)⁻¹ : L) •
        ((∑ r ∈ Finset.range (k + 1), B r * ih (k - r) (by omega)) - (k : L) • ih k (by omega))

private noncomputable def formalShiftedSol (B : ℕ → Mat n (DiscAnalyticElement L L)) :
    Mat n (DiscAnalyticElement L L)⟦X⟧ :=
  Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ formalShiftedCoeff B k i j

private lemma formalShiftedSol_spec [CharZero L] (B : ℕ → Mat n (DiscAnalyticElement L L)) :
    (formalShiftedSol B).map PowerSeries.constantCoeff = 1 ∧
      (formalShiftedSol B).map (fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f) =
        (Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ B k i j) * formalShiftedSol B := by
  have h0 : formalShiftedCoeff B 0 = 1 := by rw [formalShiftedCoeff, Nat.strongRec]
  refine ⟨by ext i j; simp [formalShiftedSol, ← PowerSeries.coeff_zero_eq_constantCoeff, h0],
    Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ Subtype.ext ?_⟩
  simp only [Matrix.map_apply, add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
    coeff_X_mul_derivative, coeff_matrix_mul]
  have hs : formalShiftedCoeff B (k + 1) = (((k + 1 : ℕ) : L)⁻¹ : L) •
      ((∑ r ∈ Finset.range (k + 1), B r * formalShiftedCoeff B (k - r)) -
        (k : L) • formalShiftedCoeff B k) := by
    conv_lhs => rw [formalShiftedCoeff, Nat.strongRec]
    rfl
  have hmul0 := congrArg (((k + 1 : ℕ) : L) • ·) hs
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_smul] at hmul0
  have hmul := congrArg (fun x : DiscAnalyticElement L L ↦ x.val) (congrFun (congrFun hmul0 i) j)
  have hsm : ∀ (m : ℕ) (x : DiscAnalyticElement L L),
      ((m : L) • x).val = (m : AnalyticElement L) * x.val := fun m x ↦ by
    rw [show ((m : L) • x).val = (m : L) • x.val from rfl, Algebra.smul_def, map_natCast]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Subalgebra.coe_sub, hsm] at hmul
  rw [show ((∑ r ∈ Finset.range (k + 1), B r * formalShiftedCoeff B (k - r)) i j).val =
      (∑ r ∈ Finset.range (k + 1),
        ((Matrix.of fun a b ↦ PowerSeries.mk fun m ↦ B m a b).map (PowerSeries.coeff r) *
          (formalShiftedSol B).map (PowerSeries.coeff (k - r))) i j).val by
    congr 1; rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [formalShiftedSol]] at hmul
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, OneMemClass.coe_one,
    formalShiftedSol, Matrix.of_apply, PowerSeries.coeff_mk] at hmul ⊢
  push_cast at hmul ⊢; linear_combination hmul

private lemma forward_fourier_onOpenDisc [IsAlgClosed L] (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] L] {M : ℝ} (hM : 0 ≤ M) (U₁ : Mat n (Od (AnalyticElement L)))
    (Y : Mat n L⟦X⟧) (hY0 : Y.map PowerSeries.constantCoeff = 1)
    (hDR : ∀ (i j : Fin n) (k : ℕ),
      ‖(U₁ i j).val.coeff k‖ ≤ M ^ (n - 1) * ((k + 1 : ℕ) : ℝ) ^ (n - 1))
    (U₁_at : L → Mat n (DiscAnalyticElement L L))
    (hU₁_at : ∀ {ζ : L}, ‖ζ - 1‖ < 1 → ∀ i j, (U₁_at ζ i j : AnalyticElement L) =
        (U₁ i j).val.evalAt (algebraMap L (AnalyticElement L) (ζ - 1)))
    (hU₁_at_mul_Y : ∀ {h : ℕ}, 1 ≤ h → ∀ {ζ : L}, ζ ^ (p ^ h) = 1 →
      (U₁_at ζ).map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y =
        Y.map (PowerSeries.rescale ζ)) : ∀ i j : Fin n, (Y i j).OnOpenDisc 1 := by
  have : CharZero L := charZero_of_normedAlgebra_padic p; have hp : p.Prime := Fact.out
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  let d : ℕ := n - 1
  let C₀ : ℝ := M ^ d * (p : ℝ) ^ 2 * (d.factorial : ℝ) * (((p : ℝ) - 1) / Real.log (p : ℝ)) ^ d
  refine fun i j ↦ onOpenDisc_one_of_norm_coeff_le_poly (C := C₀) (by positivity) (d + 1)
    fun m hm ↦ ?_
  let h : ℕ := Nat.log p m + 1; have hh : 1 ≤ h := Nat.succ_le_succ (Nat.zero_le _)
  have hpow_le : p ^ (h - 1) ≤ m := Nat.pow_log_le_self p (by omega)
  have hm_lt : m < p ^ h := Nat.lt_pow_succ_log_self hp.one_lt m
  obtain ⟨S, _, hS_root, hS_orth⟩ := exists_rootsOfUnity_primePow p (L := L) h
  let M_hm : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L) :=
    ((p ^ h : ℕ) : L)⁻¹ • ∑ ζ ∈ S, (ζ ^ (-(m : ℤ))) • U₁_at ζ
  let M_ps := M_hm.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl)
  have hprod_coeff : ∀ (a b : Fin n) (k : ℕ), ((M_ps * Y) a b).coeff k =
      if ((p ^ h : ℕ) : ℤ) ∣ ((k : ℤ) - (m : ℤ)) then (Y a b).coeff k else 0 := fun a b k ↦ by
    rw [show M_ps = ((p ^ h : ℕ) : L)⁻¹ • ∑ ζ ∈ S, (ζ ^ (-(m : ℤ))) •
          (U₁_at ζ).map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) by
        ext r s; simp [M_ps, M_hm, Matrix.smul_apply, Matrix.sum_apply, map_sum, map_smul],
      Matrix.smul_mul, Finset.sum_mul]
    simp_rw [Matrix.smul_mul]
    rw [Finset.sum_congr rfl fun ζ hζ ↦ by rw [hU₁_at_mul_Y hh (hS_root ζ hζ)], Matrix.smul_apply,
      Matrix.sum_apply, map_smul, map_sum, Finset.sum_congr rfl fun ζ hζ ↦ by
        have hζ0 : ζ ≠ 0 := fun h0 ↦
          zero_ne_one (by rw [← hS_root ζ hζ, h0, zero_pow (pow_ne_zero h hp.ne_zero)])
        simp only [Matrix.smul_apply, map_smul, Matrix.map_apply, PowerSeries.coeff_rescale,
          smul_eq_mul]
        rw [show ζ ^ (-(m : ℤ)) * (ζ ^ k * (Y a b).coeff k) =
          ζ ^ ((k : ℤ) - (m : ℤ)) * (Y a b).coeff k by
            rw [sub_eq_add_neg, zpow_add₀ hζ0, zpow_natCast]; ring],
      ← Finset.sum_mul, hS_orth ((k : ℤ) - (m : ℤ)), smul_eq_mul]
    split_ifs
    · rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero h hp.ne_zero)), one_mul]
    · simp
  have hY0_c : Y.map (PowerSeries.coeff 0) = 1 := by
    ext r s; simpa [PowerSeries.coeff_zero_eq_constantCoeff] using congrFun (congrFun hY0 r) s
  have hM_lt : ∀ k < m, M_ps.map (PowerSeries.coeff k) = 0 := fun k ↦
    Nat.strong_induction_on k fun k ih hkm ↦ Matrix.ext fun a b ↦ by
      have h0 := hprod_coeff a b k; have : (m : ℤ) < ((p ^ h : ℕ) : ℤ) := Int.ofNat_lt.mpr hm_lt
      have hndvd : ¬ ((p ^ h : ℕ) : ℤ) ∣ ((k : ℤ) - (m : ℤ)) := fun hd ↦
        not_le_of_gt (show (m : ℤ) - (k : ℤ) < ((p ^ h : ℕ) : ℤ) by omega)
          (Int.le_of_dvd (by omega) (dvd_neg.mp (by simpa [neg_sub] using hd)))
      rw [ite_eq_right_iff.mpr fun h ↦ (hndvd h).elim, coeff_matrix_mul, Finset.sum_range_succ,
        Finset.sum_eq_zero fun r hr ↦ by
          rw [ih r (Finset.mem_range.mp hr) (lt_trans (Finset.mem_range.mp hr) hkm), zero_mul,
            Matrix.zero_apply], zero_add, Nat.sub_self, hY0_c, mul_one] at h0
      simpa using h0
  have hYm : (Y i j).coeff m = (M_hm i j).val.val.coeff m := by
    have hm_eq := hprod_coeff i j m; simp only [sub_self, dvd_zero, ↓reduceIte] at hm_eq
    rw [coeff_matrix_mul, Finset.sum_range_succ, Finset.sum_eq_zero fun r hr ↦ by
        rw [hM_lt r (Finset.mem_range.mp hr), zero_mul, Matrix.zero_apply],
      zero_add, Nat.sub_self, hY0_c, mul_one] at hm_eq
    simpa [M_ps] using hm_eq.symm
  let r_h : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ (h - 1) * ((p : ℝ) - 1)))
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ (h - 1) * ((p : ℝ) - 1) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hp.pos) _) hp1_pos
  have hr_pos : 0 < r_h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
  have hr_lt : r_h < 1 := Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt)
    (by rw [neg_div, neg_lt_zero]; exact div_pos one_pos hden_pos)
  let δ : ℝ := Real.log (p : ℝ) / ((p : ℝ) ^ (h - 1) * ((p : ℝ) - 1))
  have hrh_inv_le : r_h⁻¹ ≤ (p : ℝ) := by
    have hp1_le : (1 : ℝ) ≤ (p : ℝ) := (Nat.one_lt_cast.mpr hp.one_lt).le
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (h - 1) * ((p : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
      nlinarith [one_le_pow₀ (n := h - 1) hp1_le]
    exact (by simp only [r_h, ← Real.rpow_neg (Nat.cast_pos.mpr hp.pos).le, neg_div, neg_neg] :
        r_h⁻¹ = (p : ℝ) ^ (1 / ((p : ℝ) ^ (h - 1) * ((p : ℝ) - 1)))).trans_le <|
      (Real.rpow_le_rpow_of_exponent_le hp1_le (div_le_one_of_le₀ h1 hden_pos.le)).trans_eq
        (Real.rpow_one _)
  let B_h : ℝ := M ^ d * (p : ℝ) * (d.factorial : ℝ) / δ ^ d
  have hMhm_le : ‖(M_hm i j : AnalyticElement L)‖ ≤ (p : ℝ) ^ h * B_h := by
    rw [show (M_hm i j : AnalyticElement L) = (((p ^ h : ℕ) : L)⁻¹ : L) •
          ∑ ζ ∈ S, (ζ ^ (-(m : ℤ))) • (U₁_at ζ i j : AnalyticElement L) by
        change (DiscAnalyticElement L L).val (M_hm i j) = _
        simp [M_hm, Matrix.smul_apply, Matrix.sum_apply, map_sum],
      norm_smul, norm_inv, Nat.cast_pow, norm_pow, norm_natCast_prime p, inv_pow, inv_inv]
    refine mul_le_mul_of_nonneg_left
      (norm_sum_le_ultra (by positivity) fun ζ hζ ↦ ?_) (by positivity)
    rw [norm_smul, norm_zpow, norm_eq_one_of_pow_eq_one (pow_ne_zero h hp.ne_zero) (hS_root ζ hζ),
      one_zpow, one_mul]
    have hζ_le : ‖ζ - 1‖ ≤ r_h := norm_sub_one_le_of_pow_prime_eq_one p hh (hS_root ζ hζ)
    have hlt : ‖ζ - 1‖ < 1 := hζ_le.trans_lt hr_lt
    have ha : ‖algebraMap L (AnalyticElement L) (ζ - 1)‖ < 1 := by rwa [norm_algebraMap']
    have hsum : HasSum (fun k ↦ (U₁ i j).val.coeff k *
        (algebraMap L (AnalyticElement L) (ζ - 1)) ^ k) (U₁_at ζ i j : AnalyticElement L) := by
      rw [hU₁_at hlt i j]; simpa [smul_eq_mul] using
        (PowerSeries.OnOpenDisc.mem_subring.mp (U₁ i j).property).hasSum_evalAt
          (A := AnalyticElement L) ha
    refine norm_hasSum_le_ultra hsum (by positivity) fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_algebraMap']
    have hkr1 : ((k + 1 : ℕ) : ℝ) ^ d * r_h ^ (k + 1) ≤ (d.factorial : ℝ) / δ ^ d := by
      simpa [show -Real.log r_h = δ by
        simp only [r_h, Real.log_rpow (Nat.cast_pos.mpr hp.pos), δ]; ring] using
        pow_mul_pow_le_factorial_div hr_pos hr_lt d (k + 1)
    have hkr : ((k + 1 : ℕ) : ℝ) ^ d * r_h ^ k ≤ (p : ℝ) * (d.factorial : ℝ) / δ ^ d :=
      (show ((k + 1 : ℕ) : ℝ) ^ d * r_h ^ k = r_h⁻¹ * (((k + 1 : ℕ) : ℝ) ^ d * r_h ^ (k + 1)) by
        rw [pow_succ]; field_simp [hr_pos.ne']).trans_le <|
        (mul_le_mul hrh_inv_le hkr1 (by positivity) (Nat.cast_pos.mpr hp.pos).le).trans_eq (by ring)
    have hmul := mul_le_mul (hDR i j k) (pow_le_pow_left₀ (norm_nonneg _) hζ_le k)
      (by positivity) (by positivity)
    exact (by linarith : ‖(U₁ i j).val.coeff k‖ * ‖ζ - 1‖ ^ k ≤
      M ^ d * (((k + 1 : ℕ) : ℝ) ^ d * r_h ^ k)).trans <|
      (mul_le_mul_of_nonneg_left hkr (by positivity)).trans_eq (by simp [B_h]; ring)
  have hph_le : (p : ℝ) ^ h ≤ (p : ℝ) * (m : ℝ) := by
    have : p ^ h = p * p ^ (h - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
    exact (by exact_mod_cast this : (p : ℝ) ^ h = (p : ℝ) * (p : ℝ) ^ (h - 1)).trans_le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpow_le) (by positivity))
  have hδ_inv : δ⁻¹ ≤ (m : ℝ) * (((p : ℝ) - 1) / Real.log (p : ℝ)) := by
    rw [show δ⁻¹ = (p : ℝ) ^ (h - 1) * (((p : ℝ) - 1) / Real.log (p : ℝ)) by simp [δ]; ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_le) (by positivity)
  calc ‖(Y i j).coeff m‖ ≤ ‖(M_hm i j : AnalyticElement L)‖ := by
        rw [hYm]; exact (AmiceRing.norm_le_iff.mp le_rfl) m
    _ ≤ (p : ℝ) ^ h * (M ^ d * (p : ℝ) * (d.factorial : ℝ) * (δ⁻¹) ^ d) := by
        simpa [B_h, div_eq_mul_inv, inv_pow] using hMhm_le
    _ ≤ ((p : ℝ) * (m : ℝ)) * (M ^ d * (p : ℝ) * (d.factorial : ℝ) *
          ((m : ℝ) * (((p : ℝ) - 1) / Real.log (p : ℝ))) ^ d) :=
        mul_le_mul hph_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδ_inv d)
          (by positivity)) (by positivity) (by positivity)
    _ = C₀ * (m : ℝ) ^ (d + 1) := by simp [C₀, mul_pow, pow_succ]; ring

/-! ### Section 5: Christol's regular-singular transfer equivalence -/

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
  (ι : AnalyticElement L →+* PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1)
  (hι_norm : ∀ (f : AnalyticElement L) (k : ℕ), ‖((ι f : (AnalyticElement L)⟦X⟧).coeff k)‖ ≤ ‖f‖)
  (hι_disc : ∀ (g : DiscAnalyticElement L L) (k : ℕ),
    ((ι g.val : (AnalyticElement L)⟦X⟧).coeff k) ∈ DiscAnalyticElement L L)
  (hι_coeff : ∀ (g : DiscAnalyticElement L L) (k m : ℕ),
    (((ι g.val : (AnalyticElement L)⟦X⟧).coeff k).val.coeff (m : ℤ)) =
      (m.choose k : L) * g.val.val.coeff (m : ℤ))
  (A : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L))
  (hnil : (A.map (fun g ↦ (g : AnalyticElement L).val.coeff 0)) ^ n = 0)

private noncomputable def iotaDisc (k : ℕ) : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L) :=
  Matrix.of fun i j ↦ ⟨((ι (A i j).val : (AnalyticElement L)⟦X⟧).coeff k), hι_disc (A i j) k⟩

private lemma iotaDisc_map :
    (Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ iotaDisc ι hι_disc A k i j).map
      (PowerSeries.map (DiscAnalyticElement L L).val.toRingHom) =
      ((A.map Subtype.val).map ι).map Subtype.val :=
  Matrix.ext fun _ _ ↦ PowerSeries.ext fun _ ↦ by simp [iotaDisc]

private noncomputable def matBound : ℝ :=
  1 + ∑ i : Fin n, ∑ j : Fin n, ‖(A i j : AnalyticElement L)‖

private lemma one_le_matBound : 1 ≤ matBound A :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

variable [IsAlgClosed L]
include p hι_norm hι_disc hι_coeff hnil

private lemma forward_transfer
    (hι0 : ∀ f, PowerSeries.constantCoeff (ι f : (AnalyticElement L)⟦X⟧) = f)
    (hι_deriv : ∀ f, (1 + PowerSeries.X) * PowerSeries.derivative (ι f : (AnalyticElement L)⟦X⟧) =
      (ι (AnalyticElement.eulerDeriv f) : (AnalyticElement L)⟦X⟧))
    (U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1))ˣ)
    (hU : (U.val.map fun g ↦
        (1 + PowerSeries.X) * PowerSeries.derivative (g : (AnalyticElement L)⟦X⟧)) =
        ((A.map Subtype.val).map ι * U.val).map Subtype.val) :
    ∃ Y : Matrix (Fin n) (Fin n) L⟦X⟧, (∀ i j : Fin n, (Y i j).OnOpenDisc 1) ∧
      Y.map PowerSeries.constantCoeff = 1 ∧
      Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
        A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y -
          Y * (A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0))) := by
  classical
  have : CharZero L := charZero_of_normedAlgebra_padic p; have hp : p.Prime := Fact.out
  have : CharZero (AnalyticElement L) :=
    charZero_of_injective_algebraMap (algebraMap L (AnalyticElement L)).injective
  let toPS := DiscAnalyticElement.toPowerSeries (K := L) (L := L) fun _ ↦ rfl
  let dX : (AnalyticElement L)⟦X⟧ → (AnalyticElement L)⟦X⟧ :=
    fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f
  let eXL : L⟦X⟧ → L⟦X⟧ := fun f ↦ PowerSeries.X * PowerSeries.derivative f
  let A₀ := A.map fun g ↦ (g : AnalyticElement L).val.coeff 0; let A_ps := A.map toPS
  let ιA_ps := ((A.map Subtype.val).map ι).map Subtype.val
  let ιA_d := iotaDisc ι hι_disc A; let U_d := formalShiftedSol ιA_d
  obtain ⟨hUd0, hUd_ode⟩ := formalShiftedSol_spec ιA_d
  let toAE := (PowerSeries.map (DiscAnalyticElement L L).val.toRingHom).mapMatrix (m := Fin n)
  let subAE := (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1).subtype.mapMatrix (m := Fin n)
  let M := matBound A; have hM : 1 ≤ M := one_le_matBound A
  obtain ⟨Y, hY0, hYode⟩ := exists_uniformPart A_ps (by
    rwa [show A_ps.map PowerSeries.constantCoeff = A₀ by
      ext i j; simp [A_ps, toPS, A₀, ← PowerSeries.coeff_zero_eq_constantCoeff]])
  have hYode' : Y.map eXL = A_ps * Y - Y * A₀.map PowerSeries.C := by
    rwa [show A_ps.map (fun g ↦ PowerSeries.C (PowerSeries.constantCoeff g)) = A₀.map PowerSeries.C
      by ext i j; simp [A_ps, toPS, A₀, ← PowerSeries.coeff_zero_eq_constantCoeff]] at hYode
  refine ⟨Y, ?_, hY0, hYode'⟩
  let constE := PowerSeries.constantCoeff.comp
    (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1).subtype
  let u0 := Units.map constE.mapMatrix.toMonoidHom U
  let u0InvOd := Units.map (constOd (L := AnalyticElement L)).mapMatrix.toMonoidHom u0⁻¹
  let U₁ := U * u0InvOd
  have hU₁0 : (U₁.val.map fun g ↦ PowerSeries.constantCoeff (g : (AnalyticElement L)⟦X⟧)) = 1 := by
    change constE.mapMatrix (U.val * u0InvOd.val) = 1
    rw [map_mul, show constE.mapMatrix u0InvOd.val = u0⁻¹.val by
      ext i j; simp [u0InvOd, constE, constOd]]; exact u0.mul_inv
  have hU₁_ode : (U₁.val.map fun g ↦ dX g.val) = ιA_ps * U₁.val.map Subtype.val := by
    have hU' : (U.val.map Subtype.val).map dX = ιA_ps * U.val.map Subtype.val :=
      hU.trans (map_mul subAE _ _)
    change (subAE (U.val * u0InvOd.val)).map dX = _
    rw [map_mul, mul_deriv_matrix_mul,
      show (subAE u0InvOd.val).map dX = 0 by ext i j; simp [dX, subAE, u0InvOd, constOd],
      mul_zero, add_zero]
    change (U.val.map Subtype.val).map dX * subAE u0InvOd.val = ιA_ps * subAE (U.val * u0InvOd.val)
    rw [hU', map_mul, mul_assoc]; rfl
  let algP : Algebra ℚ_[p] (AnalyticElement L) :=
    RingHom.toAlgebra ((algebraMap L (AnalyticElement L)).comp (algebraMap ℚ_[p] L))
  let _ : NormedAlgebra ℚ_[p] (AnalyticElement L) :=
    { norm_smul_le := fun a x ↦ by
        change ‖algebraMap L (AnalyticElement L) (algebraMap ℚ_[p] L a) * x‖ ≤ ‖a‖ * ‖x‖
        rw [norm_mul, norm_algebraMap', norm_algebraMap'] }
  have hDR := DworkRobba.norm_coeff_le_of_shiftedEulerDeriv_eq_mul p hM ιA_ps
    (fun i j m ↦ norm_iota_coeff_le_matrix_sum ι hι_norm A i j m) U₁ hU₁0 hU₁_ode
  have hU₁_eq_Ud : U₁.val.map Subtype.val = toAE U_d :=
    eq_of_shiftedEulerDeriv_eq_mul (B := ιA_ps)
      (Eq.trans (by simpa [Matrix.map_map, Function.comp_def] using hU₁0)
        (matrix_map_ps_constCoeff_one _ hUd0).symm)
      (by simpa [Matrix.map_map, Function.comp_def] using hU₁_ode)
      (matrix_map_shiftedEulerDeriv_eq (DiscAnalyticElement L L).val.toRingHom hUd_ode
        (iotaDisc_map ι hι_disc A))
  have hU₁_disc : ∀ k i j, ((U₁.val i j : (AnalyticElement L)⟦X⟧).coeff k) ∈
      DiscAnalyticElement L L := fun k i j ↦ by
    have h := congrArg (PowerSeries.coeff k) (congrFun (congrFun hU₁_eq_Ud i) j)
    simp only [Matrix.map_apply, toAE, RingHom.mapMatrix_apply, PowerSeries.coeff_map] at h
    rw [h]; exact ((U_d i j).coeff k).property
  let δZ : (AnalyticElement L)⟦X⟧ →+ (AnalyticElement L)⟦X⟧ :=
    { toFun := fun f ↦ PowerSeries.mk fun k ↦ AnalyticElement.eulerDeriv (f.coeff k)
      map_zero' := by ext k; simp, map_add' := fun f g ↦ by ext k; simp }
  have hδZ_mul : ∀ f g : (AnalyticElement L)⟦X⟧, δZ (f * g) = δZ f * g + f * δZ g := fun f g ↦
    PowerSeries.ext fun k ↦ by
      simp only [δZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, map_add,
        PowerSeries.coeff_mul, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Derivation.leibniz, smul_eq_mul]; ring
  have hδZ_dX : ∀ f, δZ (dX f) = dX (δZ f) := fun f ↦ PowerSeries.ext fun k ↦ by
    simp only [dX, δZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, add_mul,
      one_mul, map_add, PowerSeries.coeff_derivative, coeff_X_mul_derivative]
    rw [show f.coeff (k + 1) * ((k : AnalyticElement L) + 1) =
          ((k + 1 : ℕ) : L) • f.coeff (k + 1) by
        rw [Algebra.smul_def, map_natCast]; push_cast; ring,
      show (k : AnalyticElement L) * f.coeff k = (k : L) • f.coeff k by
        rw [Algebra.smul_def, map_natCast],
      AnalyticElement.eulerDeriv.map_smul, AnalyticElement.eulerDeriv.map_smul,
      Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast]; push_cast; ring
  have hδZ_ιA : ιA_ps.map δZ = ιA_ps.map dX := Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ by
    simp only [Matrix.map_apply, ιA_ps, dX, δZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      PowerSeries.coeff_mk]; rw [hι_deriv (A i j).val]
    let g' : DiscAnalyticElement L L := ⟨AnalyticElement.eulerDeriv (A i j).val,
      DiscAnalyticElement.eulerDeriv_mem (fun _ ↦ rfl) (A i j).property⟩
    exact congrArg Subtype.val <| DiscAnalyticElement.toPowerSeries_injective (fun _ ↦ rfl)
      (show toPS ⟨AnalyticElement.eulerDeriv ((ι (A i j).val : (AnalyticElement L)⟦X⟧).coeff k),
          DiscAnalyticElement.eulerDeriv_mem (fun _ ↦ rfl) (hι_disc (A i j) k)⟩ =
        toPS ⟨((ι g'.val : (AnalyticElement L)⟦X⟧).coeff k), hι_disc g' k⟩ from
        PowerSeries.ext fun m ↦ by
          simp only [toPS, DiscAnalyticElement.coeff_toPowerSeries, AnalyticElement.toAmice_apply,
            g', AnalyticElement.val_eulerDeriv, AmiceRing.coeff_eulerDeriv,
            hι_coeff (A i j) k m, hι_coeff g' k m]; ring)
  let U₁_ps := U₁.val.map Subtype.val; let A_C := A.map fun g ↦ PowerSeries.C g.val
  have hδZ_U₁ : U₁_ps.map δZ = ιA_ps * U₁_ps - U₁_ps * A_C := by
    let D := U₁_ps.map δZ - ιA_ps * U₁_ps + U₁_ps * A_C
    suffices hD0 : D = 0 from Matrix.ext fun i j ↦ by
      have hij := congrFun (congrFun hD0 i) j
      simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
      linear_combination hij
    have hU0 : U₁_ps.map PowerSeries.constantCoeff = 1 := by
      simpa [U₁_ps, Matrix.map_map, Function.comp_def] using hU₁0
    have hU₁' : U₁_ps.map dX = ιA_ps * U₁_ps := by
      simpa [U₁_ps, Matrix.map_map, Function.comp_def] using hU₁_ode
    refine eq_of_shiftedEulerDeriv_eq_mul (B := ιA_ps) (V := 0) ?_ ?_ (Matrix.ext fun _ _ ↦ by simp)
    · change (PowerSeries.constantCoeff (R := AnalyticElement L)).mapMatrix D = _
      simp only [D, map_add, map_sub, map_mul]
      change (U₁_ps.map δZ).map PowerSeries.constantCoeff -
          ιA_ps.map PowerSeries.constantCoeff * U₁_ps.map PowerSeries.constantCoeff +
          U₁_ps.map PowerSeries.constantCoeff * A_C.map PowerSeries.constantCoeff = _
      rw [show (U₁_ps.map δZ).map PowerSeries.constantCoeff = 0 by
            ext a b; have hu := congrFun (congrFun hU0 a) b
            simp only [Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff, δZ,
              AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk] at hu ⊢
            rw [hu]; by_cases hab : a = b <;> simp [hab, Matrix.one_apply],
        show ιA_ps.map PowerSeries.constantCoeff = A.map Subtype.val by ext a b; simp [ιA_ps, hι0],
        hU0, show A_C.map PowerSeries.constantCoeff = A.map Subtype.val by ext a b; simp [A_C],
        mul_one, one_mul, zero_sub, neg_add_cancel]; ext a b; simp
    · have hδU : (U₁_ps.map δZ).map dX = ιA_ps.map δZ * U₁_ps + ιA_ps * U₁_ps.map δZ := by
        rw [show (U₁_ps.map δZ).map dX = (U₁_ps.map dX).map δZ from
          Matrix.ext fun a b ↦ by simp [hδZ_dX], hU₁']
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ hδZ_mul _ _
      change D.map dX = ιA_ps * D
      rw [show D.map dX = (U₁_ps.map δZ).map dX - (ιA_ps * U₁_ps).map dX + (U₁_ps * A_C).map dX from
          Matrix.ext fun i j ↦ by simp [D, dX, mul_add, mul_sub], hδU, hδZ_ιA,
        show (ιA_ps * U₁_ps).map dX = ιA_ps.map dX * U₁_ps + ιA_ps * U₁_ps.map dX from
          mul_deriv_matrix_mul _ _ _,
        show (U₁_ps * A_C).map dX = U₁_ps.map dX * A_C + U₁_ps * A_C.map dX from
          mul_deriv_matrix_mul _ _ _, hU₁', mul_assoc,
        show A_C.map dX = 0 from Matrix.ext fun a b ↦ by simp [A_C, dX], mul_zero, add_zero]
      simp only [D]; noncomm_ring
  let φ₀ := PowerSeries.constantCoeff.comp toPS.toRingHom; let W_Z0 := U_d.map (PowerSeries.map φ₀)
  have hW_coeff (i j) (k) : (W_Z0 i j).coeff k = ((U₁.val i j).val.coeff k).val.coeff 0 := by
    have h := congrArg (PowerSeries.coeff k) (congrFun (congrFun hU₁_eq_Ud i) j)
    simp only [Matrix.map_apply, toAE, RingHom.mapMatrix_apply, PowerSeries.coeff_map] at h
    rw [h]; simp [W_Z0, φ₀, toPS, ← PowerSeries.coeff_zero_eq_constantCoeff]
  have hW_Z0_eq : W_Z0 = (expNilpotent A₀ (logOd L)).map Subtype.val :=
    eq_of_shiftedEulerDeriv_eq_mul (B := A₀.map PowerSeries.C)
      ((matrix_map_ps_constCoeff_one φ₀ hUd0).trans (expNilpotent_map_eq_one A₀ (logOd L)
        (PowerSeries.constantCoeff.comp (PowerSeries.OnOpenDisc.subring L 1).subtype)
        PowerSeries.constantCoeff_log).symm)
      (matrix_map_shiftedEulerDeriv_eq φ₀ hUd_ode <| Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ by
        simp only [Matrix.map_apply, PowerSeries.coeff_map, ιA_d, iotaDisc, Matrix.of_apply,
          PowerSeries.coeff_mk, φ₀, toPS, RingHom.coe_comp, Function.comp_apply, A₀,
          PowerSeries.coeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff]
        change (DiscAnalyticElement.toPowerSeries (fun _ ↦ rfl) _).coeff 0 = _
        rw [DiscAnalyticElement.coeff_toPowerSeries, AnalyticElement.toAmice_apply]
        change (((ι (A i j).val : (AnalyticElement L)⟦X⟧).coeff k).val.coeff (0 : ℕ)) = _
        rw [hι_coeff (A i j) k 0]; cases k <;> simp) (expNilpotentLog_ode hnil)
  let U₁_at : L → Matrix (Fin n) (Fin n) (DiscAnalyticElement L L) := fun ζ ↦
    if hlt : ‖ζ - 1‖ < 1 then Matrix.of fun i j ↦
      ⟨(U₁.val i j).val.evalAt (algebraMap L (AnalyticElement L) (ζ - 1)),
        evalAt_mem_disc_of_coeff_mem (PowerSeries.OnOpenDisc.mem_subring.mp (U₁.val i j).property)
          (fun k ↦ hU₁_disc k i j) hlt⟩ else 0
  refine forward_fourier_onOpenDisc p (by positivity : 0 ≤ M) U₁.val Y hY0 hDR U₁_at
    (fun hlt i j ↦ by simp [U₁_at, hlt]) fun {h} hh {ζ} hζ ↦ ?_
  have hlt : ‖ζ - 1‖ < 1 := (norm_sub_one_le_of_pow_prime_eq_one p hh hζ).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt) (by
      rw [neg_div, neg_lt_zero]; exact div_pos one_pos (mul_pos
        (pow_pos (Nat.cast_pos.mpr hp.pos) _) (sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)))))
  have ha : ‖algebraMap L (AnalyticElement L) (ζ - 1)‖ < 1 := by rwa [norm_algebraMap']
  let evA := PowerSeries.OnOpenDisc.evalAtHom (AnalyticElement L) (A := AnalyticElement L) ha
  let Uζ_d := U₁_at ζ; have hZ0 : Uζ_d.map (fun g ↦ (g : AnalyticElement L).val.coeff 0) = 1 := by
    ext i j; have hW_od : (W_Z0 i j).OnOpenDisc 1 := by
      rw [hW_Z0_eq]
      exact PowerSeries.OnOpenDisc.mem_subring.mp ((expNilpotent A₀ (logOd L)) i j).property
    have hev : (Uζ_d i j : AnalyticElement L).val.coeff 0 = (W_Z0 i j).evalAt (ζ - 1) := by
      simpa [Uζ_d, U₁_at, hlt] using (hasSum_coeff_evalAt_analytic
        (PowerSeries.OnOpenDisc.mem_subring.mp (U₁.val i j).property) hlt 0).unique
        (by simpa [hW_coeff i j, smul_eq_mul] using hW_od.hasSum_evalAt (A := L) hlt)
    rw [Matrix.map_apply, hev, hW_Z0_eq, Matrix.map_apply]
    simpa [PowerSeries.OnOpenDisc.evalAtHom_apply] using congrFun (congrFun
      (expNilpotent_map_eq_one A₀ (logOd L) (PowerSeries.OnOpenDisc.evalAtHom L (A := L) hlt)
        (by rw [PowerSeries.OnOpenDisc.evalAtHom_apply]
            exact evalAt_log_root_sub_one (pow_ne_zero h hp.ne_zero) hζ hlt)) i) j
  have hev_ι : ∀ g : DiscAnalyticElement L L, evA (ι g.val) ∈ DiscAnalyticElement L L ∧
      ∀ m : ℕ, (evA (ι g.val)).val.coeff (m : ℤ) = ζ ^ m * g.val.val.coeff (m : ℤ) := fun g ↦
    ⟨by rw [PowerSeries.OnOpenDisc.evalAtHom_apply]
        exact evalAt_mem_disc_of_coeff_mem
          (PowerSeries.OnOpenDisc.mem_subring.mp (ι g.val).property)
          (hι_disc g) hlt, fun m ↦ by
      rw [PowerSeries.OnOpenDisc.evalAtHom_apply]
      refine (hasSum_coeff_evalAt_analytic
        (PowerSeries.OnOpenDisc.mem_subring.mp (ι g.val).property) hlt m).unique ?_
      rw [← show ∑ k ∈ Finset.range (m + 1),
          ((ι g.val : (AnalyticElement L)⟦X⟧).coeff k).val.coeff m * (ζ - 1) ^ k =
          ζ ^ m * g.val.val.coeff m by
        have hb := add_pow (ζ - 1) (1 : L) m; rw [sub_add_cancel] at hb; rw [hb, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hι_coeff g k m, one_pow, mul_one]; ring]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [hι_coeff g k m, Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero,
          zero_mul, zero_mul]⟩
  let Uζ_ps := Uζ_d.map toPS; let Aζ_ps := A_ps.map (PowerSeries.rescale ζ)
  have hUζ_ode : Uζ_ps.map eXL = Aζ_ps * Uζ_ps - Uζ_ps * A_ps := by
    let Aζ_disc : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L) :=
      Matrix.of fun a b ↦ ⟨evA (ι (A a b).val), (hev_ι (A a b)).1⟩
    have hev_ode : (Uζ_d.map fun g ↦ AnalyticElement.eulerDeriv g.val) =
        Aζ_disc.map Subtype.val * Uζ_d.map Subtype.val -
          Uζ_d.map Subtype.val * A.map Subtype.val := by
      rw [← show evA.mapMatrix (A.map fun g ↦ constOd g.val) = A.map Subtype.val from
            Matrix.ext fun i j ↦ by
              simp [evA, PowerSeries.OnOpenDisc.evalAtHom_apply, constOd, PowerSeries.evalAt_C],
        ← show evA.mapMatrix ((A.map Subtype.val).map ι) = Aζ_disc.map Subtype.val from
            Matrix.ext fun i j ↦ by simp [Aζ_disc],
        ← show evA.mapMatrix U₁.val = Uζ_d.map Subtype.val from
            Matrix.ext fun i j ↦ by
              simp [Uζ_d, U₁_at, hlt, evA, PowerSeries.OnOpenDisc.evalAtHom_apply],
        ← map_mul, ← map_mul, ← map_sub]
      have hsub_ae : subAE (((A.map Subtype.val).map ι) * U₁.val -
          U₁.val * (A.map fun g ↦ constOd g.val)) = ιA_ps * U₁_ps - U₁_ps * A_C := by
        rw [map_sub, map_mul, map_mul]; rfl
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.map_apply, show (Uζ_d i j).val = (U₁.val i j).val.evalAt
            (algebraMap L (AnalyticElement L) (ζ - 1)) by simp [Uζ_d, U₁_at, hlt],
        eulerDeriv_evalAt_analytic
          (PowerSeries.OnOpenDisc.mem_subring.mp (U₁.val i j).property) hlt]
      change ((U₁_ps.map δZ) i j).evalAt _ = _
      rw [congrFun (congrFun hδZ_U₁ i) j, RingHom.mapMatrix_apply, Matrix.map_apply,
        PowerSeries.OnOpenDisc.evalAtHom_apply]
      congr 1; exact (congrFun (congrFun hsub_ae i) j).symm
    have htoPS : (Aζ_disc * Uζ_d - Uζ_d * A).map toPS = Aζ_ps * Uζ_ps - Uζ_ps * A_ps := by
      change toPS.toRingHom.mapMatrix (Aζ_disc * Uζ_d - Uζ_d * A) = _
      rw [map_sub, map_mul, map_mul, show toPS.toRingHom.mapMatrix Aζ_disc = Aζ_ps by
        ext a b k; simp [toPS, Aζ_disc, Aζ_ps, A_ps, PowerSeries.coeff_rescale,
          (hev_ι (A a b)).2 k]]; rfl
    have hval_mat : (Aζ_disc * Uζ_d - Uζ_d * A).map Subtype.val =
        Aζ_disc.map Subtype.val * Uζ_d.map Subtype.val -
          Uζ_d.map Subtype.val * A.map Subtype.val := by
      change (DiscAnalyticElement L L).val.toRingHom.mapMatrix (Aζ_disc * Uζ_d - Uζ_d * A) = _
      rw [map_sub, map_mul, map_mul]; rfl
    refine Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ ?_
    have hsub := congrArg (fun x : AnalyticElement L ↦ x.val.coeff m)
      (congrFun (congrFun hev_ode i) j); rw [Matrix.map_apply] at hsub
    rw [show (Uζ_ps.map eXL i j).coeff m = (AnalyticElement.eulerDeriv (Uζ_d i j).val).val.coeff m
          by simp [Uζ_ps, eXL, toPS, coeff_X_mul_derivative, AnalyticElement.val_eulerDeriv,
            AmiceRing.coeff_eulerDeriv],
      hsub, ← congrArg (PowerSeries.coeff m) (congrFun (congrFun htoPS i) j), Matrix.map_apply,
      DiscAnalyticElement.coeff_toPowerSeries, AnalyticElement.toAmice_apply]
    exact (congrArg (fun x : AnalyticElement L ↦ x.val.coeff m)
      (congrFun (congrFun hval_mat i) j)).symm
  have hAζ0 : Aζ_ps.map PowerSeries.constantCoeff = A₀ := by
    ext i j; simp [Aζ_ps, A_ps, toPS, A₀, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_rescale]
  have hAζC : (Aζ_ps.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff g)) =
      A₀.map PowerSeries.C :=
    Matrix.ext fun i j ↦ congrArg PowerSeries.C (congrFun (congrFun hAζ0 i) j)
  change Uζ_ps * Y = Y.map (PowerSeries.rescale ζ)
  refine eq_of_eulerDeriv_eq_mul_sub_mul (A := Aζ_ps) (by rwa [hAζ0]) ?_ ?_ ?_
  · rw [show (Uζ_ps * Y).map PowerSeries.constantCoeff =
        Uζ_ps.map PowerSeries.constantCoeff * Y.map PowerSeries.constantCoeff from
        map_mul (PowerSeries.constantCoeff (R := L)).mapMatrix _ _,
      show Uζ_ps.map PowerSeries.constantCoeff = 1 by
        ext i j; simpa [Uζ_ps, toPS, ← PowerSeries.coeff_zero_eq_constantCoeff] using
          congrFun (congrFun hZ0 i) j, hY0, one_mul]
    ext i j; simpa [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale] using
      (congrFun (congrFun hY0 i) j).symm
  · change (Uζ_ps * Y).map eXL = _; rw [mul_deriv_matrix_mul, hUζ_ode, hYode', hAζC]; noncomm_ring
  · change (Y.map (PowerSeries.rescale ζ)).map eXL = _
    rw [show (Y.map (PowerSeries.rescale ζ)).map eXL = (Y.map eXL).map (PowerSeries.rescale ζ)
          from Matrix.ext fun i j ↦ PowerSeries.ext fun m ↦ by
            simp only [Matrix.map_apply, eXL, coeff_X_mul_derivative, PowerSeries.coeff_rescale]
            ring, hYode', hAζC]
    change (PowerSeries.rescale ζ).mapMatrix (A_ps * Y - Y * A₀.map PowerSeries.C) = _
    rw [map_sub, map_mul, map_mul]; congr 2; ext i j k; cases k <;> simp

private lemma converse_transfer
    (Y : Matrix (Fin n) (Fin n) L⟦X⟧) (hY_disc : ∀ i j : Fin n, (Y i j).OnOpenDisc 1)
    (hY0 : Y.map PowerSeries.constantCoeff = 1)
    (hYode : Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
      A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y -
        Y * (A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0)))) :
    ∃ U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1))ˣ,
      (U.val.map fun g ↦
        (1 + PowerSeries.X) * PowerSeries.derivative (g : (AnalyticElement L)⟦X⟧)) =
        ((A.map Subtype.val).map ι * U.val).map Subtype.val := by
  classical
  have : CharZero L := charZero_of_normedAlgebra_padic p
  let toPS := DiscAnalyticElement.toPowerSeries (K := L) (L := L) fun _ ↦ rfl
  let dXL : L⟦X⟧ → L⟦X⟧ := fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f
  let A₀ := A.map fun g ↦ (g : AnalyticElement L).val.coeff 0
  let ιA_ps := ((A.map Subtype.val).map ι).map Subtype.val; let ιA_d := iotaDisc ι hι_disc A
  let ιA_d_ps := Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ ιA_d k i j
  let U_d := formalShiftedSol ιA_d; obtain ⟨hUd0, hUd_ode⟩ := formalShiftedSol_spec ιA_d
  let toAE := (PowerSeries.map (DiscAnalyticElement L L).val.toRingHom).mapMatrix (m := Fin n)
  let subAE := (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1).subtype.mapMatrix (m := Fin n)
  let M := matBound A; have hM : 1 ≤ M := one_le_matBound A; let A_od := A.map discToOd
  let Y_od : Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring L 1) :=
    Matrix.of fun i j ↦ ⟨Y i j, PowerSeries.OnOpenDisc.mem_subring.mpr (hY_disc i j)⟩
  obtain ⟨uY, huY⟩ := (Matrix.isUnit_iff_isUnit_det Y_od).mpr <|
    OpenDiscWeierstrass.isUnit_det_of_eulerDeriv_eq_mul_sub_mul A_od Y_od
      (by rwa [show A_od.map (fun g ↦ PowerSeries.constantCoeff (g : L⟦X⟧)) = A₀ by
        ext i j; simp [A_od, discToOd, A₀, ← PowerSeries.coeff_zero_eq_constantCoeff]]) hY0
      (by rw [show A_od.map (fun g ↦ PowerSeries.C (PowerSeries.constantCoeff (g : L⟦X⟧))) =
            A.map fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0) by
            ext i j; simp [A_od, discToOd, ← PowerSeries.coeff_zero_eq_constantCoeff]]; exact hYode)
  obtain ⟨uU_d, huU_d⟩ := (Matrix.isUnit_iff_isUnit_det U_d).mpr <|
    PowerSeries.isUnit_iff_constantCoeff.mpr <| by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hUd0, Matrix.det_one]; exact isUnit_one
  let V_d := uU_d⁻¹.val; let U_form := toAE U_d; let V_form := toAE V_d
  have hVU_d : V_d * U_d = 1 := by rw [← huU_d]; exact uU_d.inv_mul
  have hUV_d : U_d * V_d = 1 := by rw [← huU_d]; exact uU_d.mul_inv
  have hU_ode : U_form.map (fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f) =
      ιA_ps * U_form := matrix_map_shiftedEulerDeriv_eq
    (DiscAnalyticElement L L).val.toRingHom hUd_ode (iotaDisc_map ι hι_disc A)
  have hGH_eval : ∀ (a : L), 0 < ‖a‖ → ‖a‖ < 1 → ∀ (i j : Fin n) (k : ℕ),
      ‖(toPS ((U_d i j).coeff k)).evalAt a‖ ≤ M ^ (n - 1) * ((k + 1 : ℕ) : ℝ) ^ (n - 1) ∧
      ‖(toPS ((V_d i j).coeff k)).evalAt a‖ ≤ M ^ (n - 1) * ((k + 1 : ℕ) : ℝ) ^ (n - 1) := by
    intro a _ ha
    have ha1 : ‖a‖ * (1 : ℝ) ≤ 1 := by simpa using ha.le
    let mulA : PowerSeries.OnOpenDisc.subring L 1 →+* PowerSeries.OnOpenDisc.subring L 1 :=
      (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha ha1).toRingHom
    let evA := PowerSeries.OnOpenDisc.evalAtHom L (A := L) ha
    let uU₀ := expNilpotentLogUnit hnil; let uY_mul := Units.map mulA.mapMatrix.toMonoidHom uY
    let uY_ev_inv := Units.map (constOd.comp evA).mapMatrix.toMonoidHom uY⁻¹
    let U_a := uY_mul * uU₀ * uY_ev_inv
    let φc := PowerSeries.constantCoeff.comp (PowerSeries.OnOpenDisc.subring L 1).subtype
    have hUa0 : (U_a.val.map fun g ↦ PowerSeries.constantCoeff (g : L⟦X⟧)) = 1 := by
      change φc.mapMatrix (uY_mul.val * uU₀.val * uY_ev_inv.val) = 1
      rw [map_mul, map_mul, show φc.mapMatrix uY_mul.val = evA.mapMatrix uY.val by
          ext i j; change PowerSeries.constantCoeff (mulA (uY.val i j)).val = evA (uY.val i j)
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
            show (mulA (uY.val i j) : L⟦X⟧) =
              PowerSeries.rescale a (PowerSeries.taylor a (uY.val i j : L⟦X⟧)) from
              TauCeti.PowerSeries.OnOpenDisc.coe_affineAlgHom ha ha1 (uY.val i j),
            PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_taylor,
            PowerSeries.hasseDeriv_zero, LinearMap.id_apply,
            PowerSeries.OnOpenDisc.evalAtHom_apply],
        show φc.mapMatrix uU₀.val = 1 from
          expNilpotent_map_eq_one A₀ (logOd L) φc PowerSeries.constantCoeff_log,
        mul_one, show φc.mapMatrix uY_ev_inv.val = evA.mapMatrix uY⁻¹.val by
          ext i j; simp [φc, uY_ev_inv, constOd], ← map_mul, uY.mul_inv, map_one]
    have hUaInv0 : (U_a⁻¹.val.map fun g ↦ PowerSeries.constantCoeff (g : L⟦X⟧)) = 1 := by
      have hm := congrArg φc.mapMatrix U_a.inv_mul
      rwa [map_mul, map_one, show φc.mapMatrix U_a.val = 1 from hUa0, mul_one] at hm
    let A_mul := (A_od.map mulA).map Subtype.val
    let subM := (PowerSeries.OnOpenDisc.subring L 1).subtype.mapMatrix (m := Fin n)
    have hUa_ode : (U_a.val.map fun g ↦ dXL g.val) = A_mul * U_a.val.map Subtype.val := by
      have hYmul_ode : (subM uY_mul.val).map dXL =
          A_mul * subM uY_mul.val - subM uY_mul.val * A₀.map PowerSeries.C := by
        have hmul_C : ∀ c : L, mulA (constOd c) = constOd c := fun c ↦
          (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha ha1).commutes c
        let dY : Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring L 1) :=
          Y_od.map fun g ↦ ⟨PowerSeries.X * PowerSeries.derivative g.val,
            PowerSeries.OnOpenDisc.mem_subring.mpr (PowerSeries.onOpenDisc_X.mul
              (PowerSeries.OnOpenDisc.mem_subring.mp g.property).derivative)⟩
        rw [show (subM uY_mul.val).map dXL = subM (mulA.mapMatrix dY) from Matrix.ext fun i j ↦ by
              simpa [dXL, uY_mul, huY, dY, subM, mulA] using
                OpenDiscWeierstrass.shiftedEulerDeriv_affineAlgHom ha (Y_od i j),
          show dY = A_od * Y_od - Y_od * A₀.map constOd from Matrix.ext fun i j ↦ Subtype.ext <| by
            change (Y.map fun f ↦ PowerSeries.X * PowerSeries.derivative f) i j =
              (subM (A_od * Y_od - Y_od * A₀.map constOd)) i j
            rw [congrFun (congrFun hYode i) j, map_sub, map_mul, map_mul]; rfl,
          map_sub, map_mul, map_mul, map_sub, map_mul, map_mul,
          show subM (mulA.mapMatrix (A₀.map constOd)) = A₀.map PowerSeries.C from
            Matrix.ext fun i j ↦ by
              simp only [subM, RingHom.mapMatrix_apply, Matrix.map_apply, Subring.coe_subtype,
                hmul_C]; rfl]
        simp [A_mul, uY_mul, huY, subM]
      change (subM (uY_mul.val * uU₀.val * uY_ev_inv.val)).map dXL = _
      rw [map_mul, map_mul, mul_deriv_matrix_mul,
        show (subM uY_ev_inv.val).map dXL = 0 by ext i j; simp [dXL, subM, uY_ev_inv, constOd],
        mul_zero, add_zero, mul_deriv_matrix_mul, hYmul_ode,
        show (subM uU₀.val).map dXL = A₀.map PowerSeries.C * subM uU₀.val from
          expNilpotentLog_ode hnil]
      change _ = A_mul * subM (uY_mul.val * uU₀.val * uY_ev_inv.val)
      rw [map_mul, map_mul]; noncomm_ring
    have hUaInv_ode : (U_a⁻¹.val.map fun g ↦ dXL g.val) = -(U_a⁻¹.val.map Subtype.val * A_mul) := by
      have h0 : (subM U_a⁻¹.val * subM U_a.val).map dXL = 0 := by
        rw [← map_mul, U_a.inv_mul, map_one]; ext i j; by_cases hij : i = j <;> simp [dXL, hij]
      rw [mul_deriv_matrix_mul, show (subM U_a.val).map dXL = A_mul * subM U_a.val from
        by simpa [subM, Matrix.map_map, Function.comp_def] using hUa_ode] at h0
      have hmul := congrArg (· * subM U_a⁻¹.val) h0
      rw [zero_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, ← map_mul, U_a.mul_inv, map_one,
        mul_one, mul_one] at hmul
      simpa [subM, Matrix.map_map, Function.comp_def] using eq_neg_of_add_eq_zero_left hmul
    let evDisc := evA.comp discToOd; let evM := (PowerSeries.map evDisc).mapMatrix (m := Fin n)
    have hev_hasSum : ∀ g : DiscAnalyticElement L L,
        HasSum (fun m ↦ (toPS g).coeff m * a ^ m) ((toPS g).evalAt a) := fun g ↦ by
      simpa [discToOd, toPS, smul_eq_mul] using
        (PowerSeries.OnOpenDisc.mem_subring.mp (discToOd g).property).hasSum_evalAt (A := L) ha
    have hAmul_eq : evM ιA_d_ps = A_mul := Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ by
      simpa [evM, ιA_d_ps, evDisc, evA, discToOd, A_mul, A_od, mulA, toPS,
        PowerSeries.OnOpenDisc.evalAtHom_apply] using
        ((OpenDiscWeierstrass.hasSum_coeff_affineAlgHom ha (discToOd (A i j)) k).unique
          ((hev_hasSum (ιA_d k i j)).congr_fun fun m ↦ by
            simp [toPS, discToOd, ιA_d, iotaDisc, hι_coeff (A i j) k m])).symm
    have hAmul_bdd : ∀ i j k, ‖(A_mul i j).coeff k‖ ≤ M := fun i j k ↦ by
      rw [← hAmul_eq, show (evM ιA_d_ps i j).coeff k = (toPS (ιA_d k i j)).evalAt a by
        simp [evM, ιA_d_ps, evDisc, evA, discToOd, toPS, PowerSeries.OnOpenDisc.evalAtHom_apply]]
      refine norm_hasSum_le_ultra (hev_hasSum (ιA_d k i j)) (by linarith) fun m ↦ ?_
      rw [norm_mul, norm_pow, DiscAnalyticElement.coeff_toPowerSeries]
      exact (mul_le_mul_of_nonneg_right (((AmiceRing.norm_le_iff.mp le_rfl) m).trans
        (norm_iota_coeff_le_matrix_sum ι hι_norm A i j k)) (pow_nonneg (norm_nonneg a) m)).trans
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg a) ha.le))
    have hUev_eq : evM U_d = U_a.val.map Subtype.val := eq_of_shiftedEulerDeriv_eq_mul (B := A_mul)
      ((matrix_map_ps_constCoeff_one evDisc hUd0).trans
        (by simpa [Matrix.map_map, Function.comp_def] using hUa0.symm))
      (matrix_map_shiftedEulerDeriv_eq evDisc hUd_ode hAmul_eq)
      (by simpa [Matrix.map_map, Function.comp_def] using hUa_ode)
    have hVev_eq : evM V_d = U_a⁻¹.val.map Subtype.val := by
      have h1 : evM V_d * subM U_a.val = 1 := by
        change evM V_d * U_a.val.map Subtype.val = 1; rw [← hUev_eq, ← map_mul, hVU_d, map_one]
      calc evM V_d = evM V_d * (subM U_a.val * subM U_a⁻¹.val) := by
            rw [← map_mul, U_a.mul_inv, map_one, mul_one]
        _ = U_a⁻¹.val.map Subtype.val := by rw [← mul_assoc, h1, one_mul]; rfl
    intro i j k; have hev_c : ∀ W : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L)⟦X⟧,
        (evM W i j).coeff k = (toPS ((W i j).coeff k)).evalAt a := fun W ↦ by
      simp [evM, evDisc, evA, discToOd, toPS, PowerSeries.OnOpenDisc.evalAtHom_apply]
    exact ⟨by rw [← hev_c, hUev_eq]; exact (DworkRobba.norm_coeff_le_of_shiftedEulerDeriv_eq_mul
        p hM A_mul hAmul_bdd U_a hUa0 hUa_ode i j k),
      by rw [← hev_c, hVev_eq]; exact (DworkRobba.norm_coeff_le_of_shiftedEulerDeriv_eq_neg_mul
        p hM A_mul hAmul_bdd U_a⁻¹ hUaInv0 hUaInv_ode i j k)⟩
  let mkOd (W : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L)⟦X⟧)
      (hW : ∀ (a : L), 0 < ‖a‖ → ‖a‖ < 1 → ∀ i j k,
        ‖(toPS ((W i j).coeff k)).evalAt a‖ ≤ M ^ (n - 1) * ((k + 1 : ℕ) : ℝ) ^ (n - 1)) :
      Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1) :=
    Matrix.of fun i j ↦ ⟨toAE W i j, PowerSeries.OnOpenDisc.mem_subring.mpr <|
      onOpenDisc_one_of_norm_coeff_le_poly (C := M ^ (n - 1) * 2 ^ (n - 1)) (by positivity) (n - 1)
        fun k hk ↦ by
          have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; push_cast; linarith
          simpa [toAE] using (OpenDiscWeierstrass.norm_le_of_forall_evalAt_le p ((W i j).coeff k)
            (by positivity) fun a ha0 ha1 ↦ hW a ha0 ha1 i j k).trans
            ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _)
              (by positivity)).trans_eq (by rw [mul_pow]; ring))⟩
  let U_od := mkOd U_d fun a h0 h1 i j k ↦ (hGH_eval a h0 h1 i j k).1
  let V_od := mkOd V_d fun a h0 h1 i j k ↦ (hGH_eval a h0 h1 i j k).2
  have hmul1 (P Q : Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1))
      (P' Q' : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L)⟦X⟧)
      (hP : subAE P = toAE P') (hQ : subAE Q = toAE Q') (h1 : P' * Q' = 1) : P * Q = 1 :=
    Matrix.ext fun i j ↦ Subtype.ext <| by
      change subAE (P * Q) i j = _; rw [map_mul, hP, hQ, ← map_mul, h1, map_one]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  refine ⟨Units.mk U_od V_od (hmul1 U_od V_od U_d V_d rfl rfl hUV_d)
    (hmul1 V_od U_od V_d U_d rfl rfl hVU_d), ?_⟩
  change U_form.map (fun f ↦ (1 + PowerSeries.X) * PowerSeries.derivative f) = _
  rw [hU_ode]; exact (map_mul subAE ((A.map Subtype.val).map ι) U_od).symm

end Disc

/-- Christol's regular-singular transfer equivalence: a first-order differential system over
`DiscAnalyticElement L L` with nilpotent residue matrix `A(0)` has an invertible generic-disc
solution over `AnalyticElement L` if and only if its normalized formal uniform-part matrix `Y` is
analytic on the open unit disc. -/
theorem hasGenericDiscSolution_iff_exists_onOpenDisc_uniformPart_core
    (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] {n : ℕ}
    (ι : AnalyticElement L →+* PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1)
    (hι0 : ∀ f : AnalyticElement L, PowerSeries.constantCoeff (ι f : (AnalyticElement L)⟦X⟧) = f)
    (hι_deriv : ∀ f : AnalyticElement L,
      (1 + PowerSeries.X) * PowerSeries.derivative (ι f : (AnalyticElement L)⟦X⟧) =
        (ι (AnalyticElement.eulerDeriv f) : (AnalyticElement L)⟦X⟧))
    (hι_norm : ∀ (f : AnalyticElement L) (k : ℕ),
      ‖((ι f : (AnalyticElement L)⟦X⟧).coeff k)‖ ≤ ‖f‖)
    (hι_disc : ∀ (g : DiscAnalyticElement L L) (k : ℕ),
      ((ι g.val : (AnalyticElement L)⟦X⟧).coeff k) ∈ DiscAnalyticElement L L)
    (hι_coeff : ∀ (g : DiscAnalyticElement L L) (k m : ℕ),
      (((ι g.val : (AnalyticElement L)⟦X⟧).coeff k).val.coeff (m : ℤ)) =
        (m.choose k : L) * g.val.val.coeff (m : ℤ))
    (A : Matrix (Fin n) (Fin n) (DiscAnalyticElement L L))
    (hnil : (A.map (fun g ↦ (g : AnalyticElement L).val.coeff 0)) ^ n = 0) :
    (∃ U : (Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring (AnalyticElement L) 1))ˣ,
      (U.val.map fun g ↦
        (1 + PowerSeries.X) * PowerSeries.derivative (g : (AnalyticElement L)⟦X⟧)) =
        ((A.map Subtype.val).map ι * U.val).map Subtype.val) ↔
      ∃ Y : Matrix (Fin n) (Fin n) L⟦X⟧, (∀ i j : Fin n, (Y i j).OnOpenDisc 1) ∧
        Y.map PowerSeries.constantCoeff = 1 ∧
        Y.map (fun f ↦ PowerSeries.X * PowerSeries.derivative f) =
          A.map (DiscAnalyticElement.toPowerSeries fun _ ↦ rfl) * Y -
            Y * (A.map (fun g ↦ PowerSeries.C ((g : AnalyticElement L).val.coeff 0))) :=
  ⟨fun ⟨U, hU⟩ ↦ forward_transfer p ι hι_norm hι_disc hι_coeff A hnil hι0 hι_deriv U hU,
    fun ⟨Y, hYd, hY0, hYo⟩ ↦ converse_transfer p ι hι_norm hι_disc hι_coeff A hnil Y hYd hY0 hYo⟩

end LaurentSeries.ChristolUniformPart
