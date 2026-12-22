/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Hasse–Schmidt Derivations and Universal Jet Algebras

Over any commutative ring $k$, this module develops truncated polynomial units and square-zero
extensions, order-$m$ Hasse–Schmidt derivations, universal $m$-th Hasse–Schmidt algebras
$\mathrm{HS}^m_{A/k}$, universal adjunctions, and localization compatibility.

## Main declarations
* `AdjoinRoot.truncCoeff`, `AdjoinRoot.truncEquivPi`, `AdjoinRoot.isUnit_iff_truncCoeff_zero`,
  `AdjoinRoot.truncQuot`, `AdjoinRoot.truncStep`, `AdjoinRoot.kerTruncStepEquiv`
* `Algebra.HasseSchmidtDeriv`, `Algebra.HasseSchmidtAlgebra`, `Algebra.HasseSchmidtAlgebra.jetGen`
* `Algebra.HasseSchmidtAlgebra.algHomEquivDeriv`,
  `Algebra.HasseSchmidtAlgebra.derivEquivAlgHomTrunc`,
  `Algebra.HasseSchmidtAlgebra.algHomEquivTrunc`,
  `Algebra.HasseSchmidtAlgebra.hasseSchmidtZeroEquiv`
* `Algebra.HasseSchmidtAlgebra.isLocalization_away`,
  `Algebra.HasseSchmidtAlgebra.localizationAwayEquiv`
-/

@[expose] public section
noncomputable section
open Polynomial
universe u v

namespace AdjoinRoot
section Truncated
variable {R : Type*} [CommRing R]
/-- The `i`-th coefficient `R`-linear map on the truncated polynomial algebra `R[t]/(t^n)`,
defined via Euclidean remainder modulo the monic polynomial `X ^ n`. -/
def truncCoeff (n i : ℕ) : AdjoinRoot ((X : R[X]) ^ n) →ₗ[R] R :=
  (Polynomial.lcoeff R i).comp (modByMonicHom (monic_X_pow n))

/-- Definitional unfolding of `truncCoeff n i` via `modByMonicHom`. -/
theorem truncCoeff_def (n i : ℕ) (u : AdjoinRoot ((X : R[X]) ^ n)) :
    truncCoeff n i u = (modByMonicHom (monic_X_pow n) u).coeff i := rfl

/-- The `i`-th truncated coefficient of `mk (X ^ n) p` is `p.coeff i` for `i < n` and `0` else. -/
@[simp, grind =] theorem truncCoeff_mk (n i : ℕ) (p : R[X]) :
    truncCoeff n i (mk ((X : R[X]) ^ n) p) = if i < n then p.coeff i else 0 := by
  nontriviality R
  rw [truncCoeff_def, modByMonicHom_mk]
  split_ifs with hi
  · have hdvd := (X_pow_dvd_iff.mp (dvd_modByMonic_sub p ((X : R[X]) ^ n))) i hi
    rwa [coeff_sub, sub_eq_zero] at hdvd
  · refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt p (monic_X_pow n)).trans_le ?_)
    rw [degree_X_pow]; exact Nat.cast_le.mpr (not_lt.mp hi)

/-- The `i`-th truncated coefficient of a scalar `of (X ^ n) r`. -/
@[simp, grind =] theorem truncCoeff_of (n i : ℕ) (r : R) :
    truncCoeff n i (of ((X : R[X]) ^ n) r) = if i = 0 ∧ 0 < n then r else 0 := by
  rw [← mk_C, truncCoeff_mk, coeff_C]; split_ifs <;> first | rfl | omega

/-- The `i`-th truncated coefficient of `algebraMap R (R[t]/(t^n)) r`. -/
theorem truncCoeff_algebraMap (n i : ℕ) (r : R) :
    truncCoeff n i (algebraMap R (AdjoinRoot ((X : R[X]) ^ n)) r) =
      if i = 0 ∧ 0 < n then r else 0 := truncCoeff_of n i r

/-- The `i`-th truncated coefficient of `1` in `R[t]/(t^n)`. -/
@[simp, grind =] theorem truncCoeff_one (n i : ℕ) :
    truncCoeff n i (1 : AdjoinRoot ((X : R[X]) ^ n)) = if i = 0 ∧ 0 < n then 1 else 0 := by
  rw [← map_one (of ((X : R[X]) ^ n)), truncCoeff_of]

/-- The `i`-th truncated coefficient of `t̄^d` in `R[t]/(t^n)`. -/
@[simp, grind =] theorem truncCoeff_root_pow (n i d : ℕ) :
    truncCoeff n i (root ((X : R[X]) ^ n) ^ d) = if i = d ∧ i < n then 1 else 0 := by
  rw [← mk_X, ← map_pow, truncCoeff_mk, coeff_X_pow]; split_ifs <;> first | rfl | omega

/-- The `i`-th truncated coefficient of the generator `t̄` in `R[t]/(t^n)`. -/
@[simp, grind =] theorem truncCoeff_root (n i : ℕ) :
    truncCoeff n i (root ((X : R[X]) ^ n)) = if i = 1 ∧ i < n then 1 else 0 := by
  simpa using truncCoeff_root_pow (R := R) n i 1

/-- For `d < n`, the `d`-th truncated coefficient of `of (X ^ n) r * t̄^d` is `r`. -/
@[simp] theorem truncCoeff_of_mul_root_pow {n d : ℕ} (hd : d < n) (r : R) :
    truncCoeff n d (of ((X : R[X]) ^ n) r * root ((X : R[X]) ^ n) ^ d) = r := by
  rw [← mk_C, ← mk_X, ← map_pow, ← map_mul, truncCoeff_mk, C_mul_X_pow_eq_monomial, coeff_monomial]
  simp [hd]

/-- For `d < n`, the `d`-th truncated coefficient of `algebraMap R _ r * t̄^d` is `r`. -/
theorem truncCoeff_algebraMap_mul_root_pow {n d : ℕ} (hd : d < n) (r : R) :
    truncCoeff n d (algebraMap R _ r * root ((X : R[X]) ^ n) ^ d) = r :=
  truncCoeff_of_mul_root_pow hd r

/-- Cauchy product formula for coefficients in `R[t]/(t^n)` below the truncation degree `n`. -/
theorem truncCoeff_mul {n i : ℕ} (hi : i < n) (u v : AdjoinRoot ((X : R[X]) ^ n)) :
    truncCoeff n i (u * v) =
      ∑ pq ∈ Finset.antidiagonal i, truncCoeff n pq.1 u * truncCoeff n pq.2 v := by
  induction u using AdjoinRoot.induction_on with | ih p =>
    induction v using AdjoinRoot.induction_on with | ih q =>
      simp only [← map_mul, truncCoeff_mk, hi, ↓reduceIte, coeff_mul]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hsum : pq.1 + pq.2 = i := Finset.mem_antidiagonal.mp hpq
      simp [show pq.1 < n by omega, show pq.2 < n by omega]

/-- Two elements of `R[t]/(t^n)` are equal iff their coefficients of degree `< n` agree. -/
theorem trunc_ext {n : ℕ} {u v : AdjoinRoot ((X : R[X]) ^ n)}
    (h : ∀ i < n, truncCoeff n i u = truncCoeff n i v) : u = v := by
  induction u using AdjoinRoot.induction_on with | ih p =>
    induction v using AdjoinRoot.induction_on with | ih q =>
      rw [mk_eq_mk, X_pow_dvd_iff]; intro d hd; have hd' := h d hd
      simp only [truncCoeff_mk, hd, ↓reduceIte] at hd'; rwa [coeff_sub, sub_eq_zero]

/-- Canonical `R`-linear isomorphism `R[t]/(t^(m+1)) ≃ₗ[R] (Fin (m + 1) → R)` reading off the
coefficients of `1, t̄, …, t̄^m`. -/
def truncEquivPi (m : ℕ) : AdjoinRoot ((X : R[X]) ^ (m + 1)) ≃ₗ[R] (Fin (m + 1) → R) where
  toFun u i := truncCoeff (m + 1) i u
  invFun r := ∑ i : Fin (m + 1), r i • root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ)
  map_add' u v := funext fun i ↦ map_add (truncCoeff (m + 1) i) u v
  map_smul' c u := funext fun i ↦ map_smul (truncCoeff (m + 1) i) c u
  left_inv u := trunc_ext fun i hi ↦ by
    rw [map_sum]; simp only [map_smul, truncCoeff_root_pow, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp [hi]
    · intro j _ hj; simp [show i ≠ (j : ℕ) from fun heq ↦ hj (Fin.ext heq.symm)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  right_inv r := funext fun i ↦ by
    dsimp only; rw [map_sum]; simp only [map_smul, truncCoeff_root_pow, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [i.isLt]
    · intro j _ hj; simp [Fin.val_ne_of_ne hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Evaluation of `truncEquivPi m` at index `i` gives the `i`-th truncated coefficient. -/
@[simp, grind =] theorem truncEquivPi_apply (m : ℕ) (u : AdjoinRoot ((X : R[X]) ^ (m + 1)))
    (i : Fin (m + 1)) : truncEquivPi m u i = truncCoeff (m + 1) i u := rfl

/-- Inverse of `truncEquivPi m` sends a tuple `r` to `∑ i, algebraMap R _ (r i) * t̄^i`. -/
@[simp, grind =] theorem truncEquivPi_symm_apply (m : ℕ) (r : Fin (m + 1) → R) :
    (truncEquivPi m).symm r =
      ∑ i : Fin (m + 1), algebraMap R _ (r i) * root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ) := by
  simp only [truncEquivPi, LinearEquiv.coe_symm_mk, Algebra.smul_def]

/-- Extracting the `i`-th coefficient from a finite polynomial sum in `R[t]/(t^(m+1))`. -/
theorem truncCoeff_sum_root_pow (m : ℕ) (r : Fin (m + 1) → R) (i : Fin (m + 1)) :
    truncCoeff (m + 1) i
        (∑ j : Fin (m + 1), algebraMap R _ (r j) * root ((X : R[X]) ^ (m + 1)) ^ (j : ℕ)) =
      r i := by rw [← truncEquivPi_symm_apply, ← truncEquivPi_apply, LinearEquiv.apply_symm_apply]

/-- Sum of `i`-th coefficients of `of (X ^ (m + 1)) (r j) * t̄^j` over `j` equals `r i`. -/
@[simp] theorem truncCoeff_sum_of_mul_root_pow (m : ℕ) (r : Fin (m + 1) → R) (i : Fin (m + 1)) :
    (∑ j : Fin (m + 1), truncCoeff (m + 1) i (of ((X : R[X]) ^ (m + 1)) (r j) *
        root ((X : R[X]) ^ (m + 1)) ^ (j : ℕ))) = r i := by
  rw [← map_sum]; exact truncCoeff_sum_root_pow m r i

/-- Every element of `R[t]/(t^(m+1))` expands as `∑_{i=0}^m r_i t̄^i` with `r_i = truncCoeff`. -/
theorem eq_sum_truncCoeff (m : ℕ) (u : AdjoinRoot ((X : R[X]) ^ (m + 1))) : u = ∑ i : Fin (m + 1),
      algebraMap R _ (truncCoeff (m + 1) i u) * root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ) := by
  have h := (truncEquivPi (R := R) m).symm_apply_apply u
  rw [truncEquivPi_symm_apply] at h; exact h.symm

/-- Unique polynomial expansion in `R[t]/(t^(m+1))`. -/
theorem existsUnique_eq_sum_root_pow (m : ℕ) (u : AdjoinRoot ((X : R[X]) ^ (m + 1))) :
    ∃! r : Fin (m + 1) → R,
      u = ∑ i : Fin (m + 1), algebraMap R _ (r i) * root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ) := by
  refine ⟨truncEquivPi m u, eq_sum_truncCoeff m u, fun r hr ↦ (truncEquivPi m).symm.injective ?_⟩
  rw [truncEquivPi_symm_apply, ← hr, LinearEquiv.symm_apply_apply]

/-- Constant-term `R`-algebra homomorphism `R[t]/(t^n) →ₐ[R] R` for `n ≠ 0`. -/
def truncEvalZero (n : ℕ) [NeZero n] : AdjoinRoot ((X : R[X]) ^ n) →ₐ[R] R :=
  liftAlgHom ((X : R[X]) ^ n) (Algebra.ofId R R) 0 (by simp [NeZero.ne n])

/-- Evaluating `truncEvalZero n` computes the degree-`0` truncated coefficient. -/
@[simp, grind =] theorem truncEvalZero_apply (n : ℕ) [NeZero n]
    (u : AdjoinRoot ((X : R[X]) ^ n)) : truncEvalZero n u = truncCoeff n 0 u := by
  induction u using AdjoinRoot.induction_on with | ih p =>
    simp [truncEvalZero, coeff_zero_eq_eval_zero, Nat.pos_of_ne_zero (NeZero.ne n)]

/-- Constant-term evaluation `truncEvalZero n : R[t]/(t^n) →ₐ[R] R` is surjective. -/
theorem truncEvalZero_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (truncEvalZero (R := R) n) := fun r ↦
  ⟨algebraMap R _ r, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩

/-- Unit characterization in `R[t]/(t^(m+1))`: `u` is a unit iff `r_0` is a unit in `R`. -/
theorem isUnit_iff_truncCoeff_zero {m : ℕ} {u : AdjoinRoot ((X : R[X]) ^ (m + 1))} :
    IsUnit u ↔ IsUnit (truncCoeff (m + 1) 0 u) := by
  refine ⟨fun hu ↦ truncEvalZero_apply (m + 1) u ▸ hu.map (truncEvalZero (m + 1)), fun hr₀ ↦ ?_⟩
  set c := truncCoeff (m + 1) 0 u
  have hnil : IsNilpotent (u - algebraMap R _ c) := by
    induction u using AdjoinRoot.induction_on with | ih p =>
      obtain ⟨q, hq⟩ := X_dvd_iff.mpr (show (p - C c).coeff 0 = 0 by simp [c])
      rw [algebraMap_eq, ← mk_C, ← map_sub, hq, map_mul, mk_X]
      exact (Commute.all _ _).isNilpotent_mul_right (TauCeti.isNilpotent_root_X_pow (m + 1))
  have hsum := hnil.isUnit_add_left_of_commute (hr₀.map (algebraMap R _)) (Commute.all _ _)
  rwa [add_sub_cancel] at hsum

/-- Canonical truncation `R`-algebra homomorphism `R[t]/(t^n') →ₐ[R] R[t]/(t^n)` for `n ≤ n'`. -/
def truncQuot {n n' : ℕ} (h : n ≤ n') :
    AdjoinRoot ((X : R[X]) ^ n') →ₐ[R] AdjoinRoot ((X : R[X]) ^ n) :=
  algHomOfDvd R ((X : R[X]) ^ n') ((X : R[X]) ^ n) (pow_dvd_pow X h)

/-- Definitional unfolding of `truncQuot h` via `algHomOfDvd`. -/
theorem truncQuot_def {n n' : ℕ} (h : n ≤ n') :
    truncQuot (R := R) h = algHomOfDvd R ((X : R[X]) ^ n') ((X : R[X]) ^ n) (pow_dvd_pow X h) := rfl

/-- Action of `truncQuot h` on polynomial classes `mk (X ^ n') p`. -/
@[simp, grind =] theorem truncQuot_mk {n n' : ℕ} (h : n ≤ n') (p : R[X]) :
    truncQuot h (mk ((X : R[X]) ^ n') p) = mk ((X : R[X]) ^ n) p := by
  have heq : (truncQuot (R := R) h).toRingHom.comp (mk ((X : R[X]) ^ n')) = mk ((X : R[X]) ^ n) :=
    Polynomial.ringHom_ext' (by ext r; simp [truncQuot, algHomOfDvd]) (by simp [truncQuot])
  exact RingHom.congr_fun heq p

/-- `truncQuot h` sends the generator `t̄` of `R[t]/(t^n')` to that of `R[t]/(t^n)`. -/
@[simp, grind =] theorem truncQuot_root {n n' : ℕ} (h : n ≤ n') :
    truncQuot h (root ((X : R[X]) ^ n')) = root ((X : R[X]) ^ n) := by simp [truncQuot]

/-- Truncation `truncQuot (le_refl n)` is the identity `R`-algebra homomorphism. -/
@[simp] theorem truncQuot_refl (n : ℕ) :
    truncQuot (R := R) (le_refl n) = AlgHom.id R (AdjoinRoot ((X : R[X]) ^ n)) :=
  AdjoinRoot.algHom_ext (R := R) (by simp)

/-- Composition of truncation homomorphisms `truncQuot`. -/
@[simp] theorem truncQuot_comp_truncQuot {n₁ n₂ n₃ : ℕ} (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) :
    (truncQuot (R := R) h₁₂).comp (truncQuot h₂₃) = truncQuot (h₁₂.trans h₂₃) :=
  AdjoinRoot.algHom_ext (R := R) (by simp)

/-- Truncation homomorphism `truncQuot h` is surjective. -/
theorem truncQuot_surjective {n n' : ℕ} (h : n ≤ n') :
    Function.Surjective (truncQuot (R := R) h) := fun u ↦ by
  induction u using AdjoinRoot.induction_on with | ih p => exact ⟨mk _ p, truncQuot_mk h p⟩

/-- Truncation preserves coefficients of degree `i < n`. -/
@[simp, grind =] theorem truncCoeff_truncQuot_of_lt {n n' i : ℕ} (h : n ≤ n') (hi : i < n)
    (u : AdjoinRoot ((X : R[X]) ^ n')) : truncCoeff n i (truncQuot h u) = truncCoeff n' i u := by
  induction u using AdjoinRoot.induction_on with | ih p => simp [hi, lt_of_lt_of_le hi h]

/-- Single-step truncation `τ_m : R[t]/(t^(m+1)) →ₐ[R] R[t]/(t^m)`. -/
def truncStep (m : ℕ) : AdjoinRoot ((X : R[X]) ^ (m + 1)) →ₐ[R] AdjoinRoot ((X : R[X]) ^ m) :=
  truncQuot (Nat.le_succ m)

/-- Definitional unfolding of `truncStep m` as `truncQuot (Nat.le_succ m)`. -/
theorem truncStep_def (m : ℕ) : truncStep (R := R) m = truncQuot (Nat.le_succ m) := rfl

/-- Action of single-step truncation `truncStep m` on polynomial classes. -/
@[simp, grind =] theorem truncStep_mk (m : ℕ) (p : R[X]) :
    truncStep m (mk ((X : R[X]) ^ (m + 1)) p) = mk ((X : R[X]) ^ m) p :=
  truncQuot_mk (Nat.le_succ m) p

/-- Single-step truncation `truncStep m` maps `t̄` to `t̄`. -/
@[simp, grind =] theorem truncStep_root (m : ℕ) :
    truncStep m (root ((X : R[X]) ^ (m + 1))) = root ((X : R[X]) ^ m) :=
  truncQuot_root (Nat.le_succ m)

/-- Single-step truncation `truncStep m` annihilates `t̄^m`. -/
@[simp, grind =] theorem truncStep_root_pow_self (m : ℕ) :
    truncStep m (root ((X : R[X]) ^ (m + 1)) ^ m) = 0 := by
  rw [map_pow, truncStep_root, ← mk_X, ← map_pow, mk_self]

/-- Single-step truncation `τ_m` is surjective. -/
theorem truncStep_surjective (m : ℕ) : Function.Surjective (truncStep (R := R) m) :=
  truncQuot_surjective (Nat.le_succ m)

/-- The kernel of `τ_m` is generated by `t̄^m`. -/
theorem ker_truncStep (m : ℕ) : RingHom.ker (truncStep (R := R) m).toRingHom =
      Ideal.span {root ((X : R[X]) ^ (m + 1)) ^ m} := by
  refine le_antisymm (fun u hu ↦ ?_) (Ideal.span_le.mpr fun _ h ↦ h ▸ truncStep_root_pow_self m)
  induction u using AdjoinRoot.induction_on with | ih p =>
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      truncStep_mk, mk_eq_zero] at hu
    obtain ⟨q, rfl⟩ := hu; rw [map_mul, map_pow, mk_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- Powers `t̄^d` vanish in `R[t]/(t^n)` whenever `n ≤ d`. -/
theorem root_pow_eq_zero_of_le {n d : ℕ} (hd : n ≤ d) : (root ((X : R[X]) ^ n)) ^ d = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd; rw [pow_add, ← mk_X, ← map_pow, mk_self, zero_mul]

/-- For `m ≥ 1`, the kernel `J_m = ker(τ_m)` has square zero. -/
theorem ker_truncStep_sq_eq_bot {m : ℕ} (hm : 1 ≤ m) :
    RingHom.ker (truncStep (R := R) m).toRingHom ^ 2 = ⊥ := by
  rw [ker_truncStep, Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_eq_bot]
  exact root_pow_eq_zero_of_le (by omega)

/-- Multiplication in `R[t]/(t^(m+1))` by `r · t̄^m` depends only on the constant coefficient. -/
theorem mul_algebraMap_mul_root_pow_self (m : ℕ) (u : AdjoinRoot ((X : R[X]) ^ (m + 1))) (r : R) :
    u * (algebraMap R _ r * root ((X : R[X]) ^ (m + 1)) ^ m) =
      algebraMap R _ (truncCoeff (m + 1) 0 u * r) * root ((X : R[X]) ^ (m + 1)) ^ m := by
  conv_lhs => rw [eq_sum_truncCoeff m u]
  rw [Finset.sum_mul, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [mul_assoc]
  · intro i _ hi
    have hpos : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
    have hpow : root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ) * root ((X : R[X]) ^ (m + 1)) ^ m = 0 := by
      rw [← pow_add]; exact root_pow_eq_zero_of_le (by omega)
    calc algebraMap R _ (truncCoeff (m + 1) i u) * root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ) *
            (algebraMap R _ r * root ((X : R[X]) ^ (m + 1)) ^ m)
        = algebraMap R _ (truncCoeff (m + 1) i u) * algebraMap R _ r *
            (root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ) * root ((X : R[X]) ^ (m + 1)) ^ m) := by ring
      _ = 0 := by rw [hpow, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Explicit `R`-linear isomorphism `R ≃ₗ[R] ker(τ_m)` sending `r ↦ r · t̄^m`. -/
def kerTruncStepEquiv (m : ℕ) : R ≃ₗ[R] RingHom.ker (truncStep (R := R) m).toRingHom where
  toFun r := ⟨r • root ((X : R[X]) ^ (m + 1)) ^ m, by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_smul, truncStep_root_pow_self, smul_zero]⟩
  invFun x := truncCoeff (m + 1) m x.val
  map_add' r s := Subtype.ext (add_smul r s _)
  map_smul' c r := Subtype.ext (mul_smul c r _)
  left_inv r := by simp
  right_inv x := by
    ext1; dsimp only; have hx : truncStep m x.val = 0 := x.property
    conv_rhs => rw [eq_sum_truncCoeff m x.val]
    rw [Algebra.smul_def, Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro i _ hi
      have hzero : truncCoeff (m + 1) i x.val = 0 := by
        rw [← truncCoeff_truncQuot_of_lt (Nat.le_succ m) (Fin.val_lt_last hi), ← truncStep_def, hx,
          map_zero]
      simp [hzero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Coercion of `kerTruncStepEquiv m r` into `R[t]/(t^(m+1))` is `algebraMap R _ r * t̄^m`. -/
@[grind =] theorem kerTruncStepEquiv_apply_coe (m : ℕ) (r : R) :
    ((kerTruncStepEquiv m r : RingHom.ker (truncStep (R := R) m).toRingHom) :
      AdjoinRoot ((X : R[X]) ^ (m + 1))) =
      algebraMap R _ r * root ((X : R[X]) ^ (m + 1)) ^ m := Algebra.smul_def r _

/-- Inverse of `kerTruncStepEquiv m` extracts the degree-`m` coefficient. -/
@[grind =] theorem kerTruncStepEquiv_symm_apply (m : ℕ)
    (x : RingHom.ker (truncStep (R := R) m).toRingHom) :
    (kerTruncStepEquiv m).symm x = truncCoeff (m + 1) m x.val := rfl
section MapAlg
variable {k S T : Type*} [CommRing k] [Algebra k R] [CommRing S] [Algebra k S]
  [CommRing T] [Algebra k T]
/-- Functoriality of `R[t]/(t^n)` along a `k`-algebra homomorphism `R →ₐ[k] S`. -/
def truncMapAlgHom (n : ℕ) (f : R →ₐ[k] S) :
    AdjoinRoot ((X : R[X]) ^ n) →ₐ[k] AdjoinRoot ((X : S[X]) ^ n) :=
  mapAlgHom f ((X : R[X]) ^ n) ((X : S[X]) ^ n) (by simp)

/-- Action of `truncMapAlgHom n f` on polynomial classes `mk (X ^ n) p`. -/
@[simp, grind =] theorem truncMapAlgHom_mk (n : ℕ) (f : R →ₐ[k] S) (p : R[X]) :
    truncMapAlgHom n f (mk ((X : R[X]) ^ n) p) = mk ((X : S[X]) ^ n) (p.map f.toRingHom) := by
  have heq : (truncMapAlgHom n f).toRingHom.comp (mk ((X : R[X]) ^ n)) =
      (mk ((X : S[X]) ^ n)).comp (Polynomial.mapRingHom f.toRingHom) :=
    Polynomial.ringHom_ext' (by ext r; simp [truncMapAlgHom]) (by simp [truncMapAlgHom])
  exact RingHom.congr_fun heq p

/-- `truncMapAlgHom n f` sends the generator `t̄` to `t̄`. -/
@[simp, grind =] theorem truncMapAlgHom_root (n : ℕ) (f : R →ₐ[k] S) :
    truncMapAlgHom n f (root ((X : R[X]) ^ n)) = root ((X : S[X]) ^ n) := by simp [truncMapAlgHom]

/-- `truncMapAlgHom n f` acts on constant scalars `of (X ^ n) r` via `f`. -/
@[simp, grind =] theorem truncMapAlgHom_of (n : ℕ) (f : R →ₐ[k] S) (r : R) :
    truncMapAlgHom n f (of ((X : R[X]) ^ n) r) = of ((X : S[X]) ^ n) (f r) := by
  rw [← mk_C, truncMapAlgHom_mk, map_C, mk_C]; rfl

/-- `truncMapAlgHom n f` commutes with taking the `i`-th truncated coefficient. -/
@[simp, grind =] theorem truncCoeff_truncMapAlgHom (n i : ℕ) (f : R →ₐ[k] S)
    (u : AdjoinRoot ((X : R[X]) ^ n)) :
    truncCoeff n i (truncMapAlgHom n f u) = f (truncCoeff n i u) := by
  induction u using AdjoinRoot.induction_on with | ih p =>
    rw [truncMapAlgHom_mk, truncCoeff_mk, truncCoeff_mk]; split_ifs <;> simp

/-- `truncMapAlgHom n` sends the identity homomorphism to the identity homomorphism. -/
@[simp] theorem truncMapAlgHom_id (n : ℕ) :
    truncMapAlgHom n (AlgHom.id k R) = AlgHom.id k (AdjoinRoot ((X : R[X]) ^ n)) :=
  AlgHom.ext fun x ↦ by induction x using AdjoinRoot.induction_on with | ih p => simp

/-- `truncMapAlgHom n` respects composition of `k`-algebra homomorphisms. -/
@[simp] theorem truncMapAlgHom_comp (n : ℕ) (g : S →ₐ[k] T) (f : R →ₐ[k] S) :
    (truncMapAlgHom n g).comp (truncMapAlgHom n f) = truncMapAlgHom n (g.comp f) :=
  AlgHom.ext fun x ↦ by induction x using AdjoinRoot.induction_on with | ih p =>
    simp only [AlgHom.comp_apply, truncMapAlgHom_mk, Polynomial.map_map]; rfl

/-- Naturality square relating `truncQuot h` and `truncMapAlgHom`. -/
theorem truncQuot_comp_truncMapAlgHom {n n' : ℕ} (h : n ≤ n') (f : R →ₐ[k] S) :
    ((truncQuot (R := S) h).restrictScalars k).comp (truncMapAlgHom n' f) =
      (truncMapAlgHom n f).comp ((truncQuot (R := R) h).restrictScalars k) :=
  AlgHom.ext fun x ↦ by induction x using AdjoinRoot.induction_on with | ih p => simp
end MapAlg

end Truncated

end AdjoinRoot

namespace Algebra
section LiftAway
variable {k R S P : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [CommRing P] [Algebra k P]
/-- Lifting a `k`-algebra homomorphism `R →ₐ[k] P` across `IsLocalization.Away x S`. -/
def liftAwayAlgHom (x : R) [IsLocalization.Away x S] (g : R →ₐ[k] P) (hg : IsUnit (g x)) :
    S →ₐ[k] P where
  __ := IsLocalization.Away.lift x (g := g.toRingHom) hg
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k R S]
    exact (IsLocalization.Away.lift_eq x hg (algebraMap k R c)).trans (g.commutes c)

/-- `liftAwayAlgHom` agrees with `g` on the image of `algebraMap R S`. -/
@[simp] theorem liftAwayAlgHom_algebraMap (x : R) [IsLocalization.Away x S] (g : R →ₐ[k] P)
    (hg : IsUnit (g x)) (r : R) :
    liftAwayAlgHom x g hg (algebraMap R S r) = g r := IsLocalization.Away.lift_eq x hg r

/-- Composition of `liftAwayAlgHom` with `IsScalarTower.toAlgHom k R S` recovers `g`. -/
@[simp] theorem liftAwayAlgHom_comp (x : R) [IsLocalization.Away x S] (g : R →ₐ[k] P)
    (hg : IsUnit (g x)) : (liftAwayAlgHom x g hg).comp (IsScalarTower.toAlgHom k R S) = g :=
  AlgHom.ext (liftAwayAlgHom_algebraMap x g hg)
end LiftAway
/-- Finset of index pairs `(p, q) ∈ Fin (m + 1) × Fin (m + 1)` with `p + q = i` in `ℕ`. -/
def finAntidiag (m : ℕ) (i : Fin (m + 1)) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  Finset.univ.filter fun pq ↦ (pq.1 : ℕ) + (pq.2 : ℕ) = (i : ℕ)

/-- Membership criterion for `finAntidiag m i`. -/
@[simp, grind =] theorem mem_finAntidiag {m : ℕ} {i : Fin (m + 1)}
    {pq : Fin (m + 1) × Fin (m + 1)} :
    pq ∈ finAntidiag m i ↔ (pq.1 : ℕ) + (pq.2 : ℕ) = (i : ℕ) := by simp [finAntidiag]

/-- The antidiagonal at index `0` consists solely of `(0, 0)`. -/
@[simp] theorem finAntidiag_zero (m : ℕ) : finAntidiag m 0 = {(0, 0)} := by
  ext ⟨p, q⟩
  simp only [mem_finAntidiag, Fin.val_zero, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; omega

/-- Reindexing a sum over `finAntidiag m i` as a sum over `Finset.antidiagonal (i : ℕ)`. -/
theorem sum_finAntidiag_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M] {m : ℕ}
    (i : Fin (m + 1)) (f : ℕ → ℕ → M) :
    (∑ pq ∈ finAntidiag m i, f pq.1 pq.2) = ∑ pq ∈ Finset.antidiagonal (i : ℕ), f pq.1 pq.2 := by
  refine Finset.sum_bij (fun pq _ ↦ ((pq.1 : ℕ), (pq.2 : ℕ)))
    (fun pq hpq ↦ Finset.mem_antidiagonal.mpr (mem_finAntidiag.mp hpq))
    (fun pq₁ _ pq₂ _ heq ↦ Prod.ext (Fin.ext (Prod.mk.inj heq).1) (Fin.ext (Prod.mk.inj heq).2))
    (fun pq hpq ↦ ?_) (fun _ _ ↦ rfl)
  have hsum : pq.1 + pq.2 = (i : ℕ) := Finset.mem_antidiagonal.mp hpq
  have hi := i.isLt; exact ⟨(⟨pq.1, by omega⟩, ⟨pq.2, by omega⟩), mem_finAntidiag.mpr hsum, rfl⟩

/-- Reindexing `finAntidiag` along `Fin.castLE` for `m ≤ m'`. -/
theorem sum_finAntidiag_castLE {M : Type*} [AddCommMonoid M] {m m' : ℕ} (h : m ≤ m')
    (i : Fin (m + 1)) (f : Fin (m' + 1) → Fin (m' + 1) → M) : (∑ pq ∈ finAntidiag m i,
      f (Fin.castLE (Nat.succ_le_succ h) pq.1) (Fin.castLE (Nat.succ_le_succ h) pq.2)) =
      ∑ pq ∈ finAntidiag m' (Fin.castLE (Nat.succ_le_succ h) i), f pq.1 pq.2 := by
  refine Finset.sum_bij
    (fun pq _ ↦ (Fin.castLE (Nat.succ_le_succ h) pq.1, Fin.castLE (Nat.succ_le_succ h) pq.2))
    (by simp) (fun pq₁ _ pq₂ _ heq ↦ Prod.ext (Fin.castLE_injective _ (Prod.mk.inj heq).1)
      (Fin.castLE_injective _ (Prod.mk.inj heq).2))
    (fun pq hpq ↦ ?_) (fun _ _ ↦ rfl)
  have hsum : (pq.1 : ℕ) + (pq.2 : ℕ) = (i : ℕ) := mem_finAntidiag.mp hpq
  have hi := i.isLt; exact ⟨(⟨pq.1, by omega⟩, ⟨pq.2, by omega⟩), mem_finAntidiag.mpr hsum,
    Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩

/-- An order-`m` Hasse–Schmidt derivation from `A` to `R` over `k`. -/
@[ext]
structure HasseSchmidtDeriv (k : Type*) [CommRing k] (m : ℕ) (A R : Type*)
    [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] where
  /-- Component `k`-linear maps `D_0, …, D_m : A →ₗ[k] R`. -/
  toFun : Fin (m + 1) → A →ₗ[k] R
  /-- Normalization `D_0(1) = 1`. -/
  map_one_zero' : toFun 0 1 = 1
  /-- Vanishing `D_j(1) = 0` for `1 ≤ j ≤ m`. -/
  map_one_succ' : ∀ j : Fin m, toFun j.succ 1 = 0
  /-- Higher-order Leibniz identity `D_i(ab) = ∑_{p+q=i} D_p(a) D_q(b)`. -/
  map_mul' : ∀ (i : Fin (m + 1)) (a b : A),
    toFun i (a * b) = ∑ pq ∈ finAntidiag m i, toFun pq.1 a * toFun pq.2 b

namespace HasseSchmidtDeriv
variable {k A B R S : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {m : ℕ}
/-- Coercion of an order-`m` Hasse–Schmidt derivation to its indexed family of `k`-linear maps. -/
instance instCoeFun : CoeFun (HasseSchmidtDeriv k m A R) (fun _ ↦ Fin (m + 1) → A →ₗ[k] R) :=
  ⟨HasseSchmidtDeriv.toFun⟩

/-- Evaluation of a constructed `HasseSchmidtDeriv` recovers its underlying linear-map family. -/
@[simp] theorem mk_apply (f : Fin (m + 1) → A →ₗ[k] R) (h₀ h₁ hm) (i : Fin (m + 1)) :
    (⟨f, h₀, h₁, hm⟩ : HasseSchmidtDeriv k m A R) i = f i := rfl

/-- Two order-`m` Hasse–Schmidt derivations are equal iff they agree at every index and element. -/
@[ext] theorem ext_apply {D₁ D₂ : HasseSchmidtDeriv k m A R}
    (h : ∀ (i : Fin (m + 1)) (a : A), D₁ i a = D₂ i a) : D₁ = D₂ :=
  HasseSchmidtDeriv.ext (funext fun i ↦ LinearMap.ext (h i))

/-- Normalization `D 0 1 = 1` for an order-`m` Hasse–Schmidt derivation. -/
@[simp, grind =] theorem apply_one_zero (D : HasseSchmidtDeriv k m A R) : D 0 1 = 1 :=
  D.map_one_zero'

/-- Higher components `D j.succ` of an order-`m` Hasse–Schmidt derivation vanish at `1`. -/
@[simp, grind =] theorem apply_one_succ (D : HasseSchmidtDeriv k m A R) (j : Fin m) :
    D j.succ 1 = 0 := D.map_one_succ' j

/-- Value of `D i 1` across all indices `i : Fin (m + 1)`. -/
theorem apply_one (D : HasseSchmidtDeriv k m A R) (i : Fin (m + 1)) :
    D i 1 = if i = 0 then 1 else 0 := Fin.cases (by simp) (fun j ↦ by simp) i

/-- Degree-`0` component `D 0` preserves `k`-scalars. -/
@[simp, grind =] theorem apply_algebraMap_zero (D : HasseSchmidtDeriv k m A R) (c : k) :
    D 0 (algebraMap k A c) = algebraMap k R c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, apply_one_zero, Algebra.algebraMap_eq_smul_one]

/-- Higher components `D j.succ` annihilate `k`-scalars. -/
@[simp, grind =] theorem apply_algebraMap_succ (D : HasseSchmidtDeriv k m A R) (j : Fin m)
    (c : k) : D j.succ (algebraMap k A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, apply_one_succ, smul_zero]

/-- Higher-order Leibniz product rule `D i (a * b) = ∑_{p+q=i} D p a * D q b`. -/
@[grind =] theorem apply_mul (D : HasseSchmidtDeriv k m A R) (i : Fin (m + 1)) (a b : A) :
    D i (a * b) = ∑ pq ∈ finAntidiag m i, D pq.1 a * D pq.2 b := D.map_mul' i a b

/-- The degree-`0` component `D 0` is multiplicative. -/
theorem apply_zero_mul (D : HasseSchmidtDeriv k m A R) (a b : A) :
    D 0 (a * b) = D 0 a * D 0 b := by rw [apply_mul, finAntidiag_zero, Finset.sum_singleton]

/-- The `0`-th component of an order-`m` Hasse–Schmidt derivation as a `k`-algebra homomorphism. -/
def zeroAlgHom (D : HasseSchmidtDeriv k m A R) : A →ₐ[k] R where
  toFun a := D 0 a
  map_one' := D.apply_one_zero
  map_mul' := D.apply_zero_mul
  map_zero' := map_zero (D 0)
  map_add' := map_add (D 0)
  commutes' := D.apply_algebraMap_zero

/-- Evaluation of `D.zeroAlgHom` at `a` equals `D 0 a`. -/
@[simp, grind =] theorem zeroAlgHom_apply (D : HasseSchmidtDeriv k m A R) (a : A) :
    D.zeroAlgHom a = D 0 a := rfl

/-- Postcomposition of an order-`m` Hasse–Schmidt derivation with a `k`-algebra map `R →ₐ[k] S`. -/
def compAlgHom (D : HasseSchmidtDeriv k m A R) (f : R →ₐ[k] S) : HasseSchmidtDeriv k m A S where
  toFun i := f.toLinearMap.comp (D i)
  map_one_zero' := by simp
  map_one_succ' j := by simp
  map_mul' i a b := by simp [apply_mul, map_sum]

/-- Componentwise evaluation of `D.compAlgHom f`. -/
@[simp, grind =] theorem compAlgHom_apply (D : HasseSchmidtDeriv k m A R) (f : R →ₐ[k] S)
    (i : Fin (m + 1)) (a : A) : D.compAlgHom f i a = f (D i a) := rfl

/-- Precomposition of an order-`m` Hasse–Schmidt derivation with a `k`-algebra map `A →ₐ[k] B`. -/
def precompAlgHom (D : HasseSchmidtDeriv k m B R) (g : A →ₐ[k] B) : HasseSchmidtDeriv k m A R where
  toFun i := (D i).comp g.toLinearMap
  map_one_zero' := by simp
  map_one_succ' j := by simp
  map_mul' i a b := by simp [apply_mul]

/-- Componentwise evaluation of `D.precompAlgHom g`. -/
@[simp, grind =] theorem precompAlgHom_apply (D : HasseSchmidtDeriv k m B R) (g : A →ₐ[k] B)
    (i : Fin (m + 1)) (a : A) : D.precompAlgHom g i a = D i (g a) := rfl

/-- Truncation of an order-`m'` Hasse–Schmidt derivation to order `m` for `m ≤ m'`. -/
def truncLE {m m' : ℕ} (h : m ≤ m') (D : HasseSchmidtDeriv k m' A R) :
    HasseSchmidtDeriv k m A R where
  toFun i := D (Fin.castLE (Nat.succ_le_succ h) i)
  map_one_zero' := D.apply_one_zero
  map_one_succ' j := D.apply_one_succ (Fin.castLE h j)
  map_mul' i a b := (D.apply_mul _ a b).trans
    (sum_finAntidiag_castLE h i fun p q ↦ D p a * D q b).symm

/-- Componentwise evaluation of `D.truncLE h`. -/
@[simp, grind =] theorem truncLE_apply {m m' : ℕ} (h : m ≤ m') (D : HasseSchmidtDeriv k m' A R)
    (i : Fin (m + 1)) (a : A) : D.truncLE h i a = D (Fin.castLE (Nat.succ_le_succ h) i) a := rfl

/-- The identity `A →ₗ[k] A` viewed as an order-`0` Hasse–Schmidt derivation. -/
def idZero : HasseSchmidtDeriv k 0 A A where
  toFun _ := LinearMap.id
  map_one_zero' := rfl
  map_one_succ' j := Fin.elim0 j
  map_mul' i a b := by rw [Fin.eq_zero i, finAntidiag_zero, Finset.sum_singleton]; rfl

/-- Evaluation of `idZero` at any index `i : Fin 1` is the identity. -/
@[simp, grind =] theorem idZero_apply (i : Fin 1) (a : A) : idZero (k := k) i a = a := rfl

/-- The `k`-algebra homomorphism `A →ₐ[k] R[t]/(t^(m+1))` sending `a ↦ ∑_{i=0}^m D_i(a) t̄^i`. -/
def toTruncAlgHom (D : HasseSchmidtDeriv k m A R) : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) where
  toFun a :=
    ∑ i : Fin (m + 1), algebraMap R _ (D i a) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ)
  map_one' := AdjoinRoot.trunc_ext fun i hi ↦ by
    rw [AdjoinRoot.truncCoeff_sum_root_pow m (fun j ↦ D j 1) ⟨i, hi⟩,
      AdjoinRoot.truncCoeff_one, D.apply_one]
    simp [Fin.ext_iff]
  map_mul' a b := AdjoinRoot.trunc_ext fun i hi ↦ by
    rw [AdjoinRoot.truncCoeff_sum_root_pow m (fun j ↦ D j (a * b)) ⟨i, hi⟩,
      AdjoinRoot.truncCoeff_mul hi, D.apply_mul]
    refine Finset.sum_bij (fun pq _ ↦ ((pq.1 : ℕ), (pq.2 : ℕ)))
      (fun pq hpq ↦ Finset.mem_antidiagonal.mpr (mem_finAntidiag.mp hpq))
      (fun pq₁ _ pq₂ _ heq ↦ Prod.ext (Fin.ext (Prod.mk.inj heq).1) (Fin.ext (Prod.mk.inj heq).2))
      (fun pq hpq ↦ ?_) (fun pq _ ↦ ?_)
    · have hsum : pq.1 + pq.2 = i := Finset.mem_antidiagonal.mp hpq
      exact ⟨(⟨pq.1, by omega⟩, ⟨pq.2, by omega⟩), mem_finAntidiag.mpr hsum, rfl⟩
    · rw [AdjoinRoot.truncCoeff_sum_root_pow m (fun j ↦ D j a) pq.1,
        AdjoinRoot.truncCoeff_sum_root_pow m (fun j ↦ D j b) pq.2]
  map_zero' := by simp
  map_add' a b := by simp [map_add, add_mul, Finset.sum_add_distrib]
  commutes' c := AdjoinRoot.trunc_ext fun i hi ↦ by
    rw [AdjoinRoot.truncCoeff_sum_root_pow m (fun j ↦ D j (algebraMap k A c)) ⟨i, hi⟩,
      IsScalarTower.algebraMap_apply k R (AdjoinRoot ((X : R[X]) ^ (m + 1))),
      AdjoinRoot.truncCoeff_algebraMap]
    cases i with
    | zero => simp
    | succ j =>
      have hj : (⟨j + 1, hi⟩ : Fin (m + 1)) = (⟨j, Nat.lt_of_succ_lt_succ hi⟩ : Fin m).succ := rfl
      rw [hj, D.apply_algebraMap_succ]; simp

/-- Polynomial expansion formula for `D.toTruncAlgHom a` in `R[t]/(t^(m+1))`. -/
@[grind =] theorem toTruncAlgHom_apply (D : HasseSchmidtDeriv k m A R) (a : A) :
    D.toTruncAlgHom a = ∑ i : Fin (m + 1),
        algebraMap R _ (D i a) * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ (i : ℕ) := rfl

/-- The `i`-th truncated coefficient of `D.toTruncAlgHom a` equals `D i a`. -/
@[simp, grind =] theorem truncCoeff_toTruncAlgHom (D : HasseSchmidtDeriv k m A R)
    (i : Fin (m + 1)) (a : A) : AdjoinRoot.truncCoeff (m + 1) i (D.toTruncAlgHom a) = D i a :=
  AdjoinRoot.truncCoeff_sum_root_pow m (fun j ↦ D j a) i

/-- Order-`m` Hasse–Schmidt derivation extracted from a `k`-algebra map `A →ₐ[k] R[t]/(t^(m+1))`. -/
def ofTruncAlgHom (ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1))) : HasseSchmidtDeriv k m A R where
  toFun i := ((AdjoinRoot.truncCoeff (R := R) (m + 1) i).restrictScalars k).comp ψ.toLinearMap
  map_one_zero' := by simp
  map_one_succ' j := by simp
  map_mul' i a b := by
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
      AlgHom.toLinearMap_apply, map_mul, AdjoinRoot.truncCoeff_mul i.isLt]
    exact (sum_finAntidiag_eq_sum_antidiagonal i (fun p q ↦ AdjoinRoot.truncCoeff (m + 1) p (ψ a) *
        AdjoinRoot.truncCoeff (m + 1) q (ψ b))).symm

/-- Componentwise evaluation of `ofTruncAlgHom ψ` extracts truncated coefficients of `ψ`. -/
@[simp, grind =] theorem ofTruncAlgHom_apply (ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)))
    (i : Fin (m + 1)) (a : A) : ofTruncAlgHom ψ i a = AdjoinRoot.truncCoeff (m + 1) i (ψ a) := rfl

end HasseSchmidtDeriv
/-- Defining polynomial relations of `HS^m_{A/k}`. -/
inductive HasseSchmidtRel (k : Type*) [CommRing k] (m : ℕ) (A : Type*)
    [CommRing A] [Algebra k A] : MvPolynomial (A × Fin (m + 1)) k → Prop
  /-- Additivity relation `X(a + b, i) - X(a, i) - X(b, i)`. -/
  | add (a b : A) (i : Fin (m + 1)) : HasseSchmidtRel k m A
        (MvPolynomial.X (a + b, i) - MvPolynomial.X (a, i) - MvPolynomial.X (b, i))
  /-- Scalar-linearity relation `X(c • a, i) - c • X(a, i)`. -/
  | smul (c : k) (a : A) (i : Fin (m + 1)) :
      HasseSchmidtRel k m A (MvPolynomial.X (c • a, i) - c • MvPolynomial.X (a, i))
  /-- Higher-order Leibniz relation `X(a * b, i) - ∑_{p+q=i} X(a, p) * X(b, q)`. -/
  | mul (a b : A) (i : Fin (m + 1)) : HasseSchmidtRel k m A
        (MvPolynomial.X (a * b, i) -
          ∑ pq ∈ finAntidiag m i, MvPolynomial.X (a, pq.1) * MvPolynomial.X (b, pq.2))
  /-- Degree-`0` unit normalization relation `X(1, 0) - 1`. -/
  | one_zero : HasseSchmidtRel k m A (MvPolynomial.X (1, 0) - 1)
  /-- Higher-degree unit vanishing relation `X(1, j + 1)`. -/
  | one_succ (j : Fin m) : HasseSchmidtRel k m A (MvPolynomial.X (1, j.succ))

/-- Defining ideal of `HS^m_{A/k}`. -/
def hasseSchmidtIdeal (k : Type*) [CommRing k] (m : ℕ) (A : Type*) [CommRing A] [Algebra k A] :
    Ideal (MvPolynomial (A × Fin (m + 1)) k) := Ideal.span {p | HasseSchmidtRel k m A p}

/-- The universal `m`-th Hasse–Schmidt algebra `HS^m_{A/k}`. -/
def HasseSchmidtAlgebra (k : Type u) [CommRing k] (m : ℕ) (A : Type v)
    [CommRing A] [Algebra k A] : Type (max u v) :=
  MvPolynomial (A × Fin (m + 1)) k ⧸ hasseSchmidtIdeal k m A

namespace HasseSchmidtAlgebra
variable {k : Type*} [CommRing k] {m m' : ℕ} {A B C R S : Type*}
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
variable (k m A) in
/-- Commutative ring structure on `HS^m_{A/k}`. -/
instance instCommRing : CommRing (HasseSchmidtAlgebra k m A) :=
  inferInstanceAs (CommRing (MvPolynomial (A × Fin (m + 1)) k ⧸ hasseSchmidtIdeal k m A))

variable (k m A) in
/-- Canonical `k`-algebra structure on `HS^m_{A/k}`. -/
instance instAlgebraBase : Algebra k (HasseSchmidtAlgebra k m A) :=
  inferInstanceAs (Algebra k (MvPolynomial (A × Fin (m + 1)) k ⧸ hasseSchmidtIdeal k m A))

variable (k m A) in
/-- The universal `i`-th jet element `a^{(i)} ∈ HS^m_{A/k}`. -/
def jetGen (i : Fin (m + 1)) (a : A) : HasseSchmidtAlgebra k m A :=
  Ideal.Quotient.mkₐ k (hasseSchmidtIdeal k m A) (MvPolynomial.X (a, i))

/-- Definitional unfolding of `jetGen` as a quotient class of `MvPolynomial.X (a, i)`. -/
theorem jetGen_def (i : Fin (m + 1)) (a : A) :
    jetGen k m A i a = Ideal.Quotient.mk (hasseSchmidtIdeal k m A) (MvPolynomial.X (a, i)) := rfl

private theorem mk_eq_zero_of_rel {p : MvPolynomial (A × Fin (m + 1)) k}
    (hp : HasseSchmidtRel k m A p) : Ideal.Quotient.mkₐ k (hasseSchmidtIdeal k m A) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

/-- Universal jet generators are additive in `A`. -/
@[simp, grind =] theorem jetGen_add (i : Fin (m + 1)) (a b : A) :
    jetGen k m A i (a + b) = jetGen k m A i a + jetGen k m A i b := by
  have h := mk_eq_zero_of_rel (HasseSchmidtRel.add (k := k) (m := m) a b i)
  simp only [map_sub] at h
  change jetGen k m A i (a + b) - jetGen k m A i a - jetGen k m A i b = 0 at h; linear_combination h

/-- Universal jet generators are `k`-homogeneous. -/
@[simp, grind =] theorem jetGen_smul (i : Fin (m + 1)) (c : k) (a : A) :
    jetGen k m A i (c • a) = c • jetGen k m A i a := by
  have h := mk_eq_zero_of_rel (HasseSchmidtRel.smul (k := k) (m := m) c a i)
  simp only [map_sub, map_smul] at h; exact sub_eq_zero.mp h

/-- Universal jet generators vanish at `0`. -/
@[simp, grind =] theorem jetGen_zero (i : Fin (m + 1)) : jetGen k m A i (0 : A) = 0 := by
  simpa using jetGen_smul (k := k) (m := m) (A := A) i (0 : k) (0 : A)

/-- Universal jet generators commute with negation. -/
@[simp, grind =] theorem jetGen_neg (i : Fin (m + 1)) (a : A) :
    jetGen k m A i (-a) = -jetGen k m A i a := by
  simpa using jetGen_smul (k := k) (m := m) i (-1 : k) a

/-- Universal jet generators commute with subtraction. -/
@[simp, grind =] theorem jetGen_sub (i : Fin (m + 1)) (a b : A) :
    jetGen k m A i (a - b) = jetGen k m A i a - jetGen k m A i b := by
  rw [sub_eq_add_neg, jetGen_add, jetGen_neg, sub_eq_add_neg]

/-- The degree-`0` jet generator of `1` equals `1`. -/
@[simp, grind =] theorem jetGen_one_zero : jetGen k m A 0 (1 : A) = 1 := by
  have h := mk_eq_zero_of_rel (HasseSchmidtRel.one_zero (k := k) (m := m) (A := A))
  simp only [map_sub, map_one] at h; exact sub_eq_zero.mp h

/-- Higher-degree jet generators of `1` vanish. -/
@[simp, grind =] theorem jetGen_one_succ (j : Fin m) : jetGen k m A j.succ (1 : A) = 0 :=
  mk_eq_zero_of_rel (HasseSchmidtRel.one_succ j)

/-- Higher-order Leibniz product rule for universal jet generators `jetGen`. -/
@[grind =] theorem jetGen_mul (i : Fin (m + 1)) (a b : A) :
    jetGen k m A i (a * b) = ∑ pq ∈ finAntidiag m i, jetGen k m A pq.1 a * jetGen k m A pq.2 b := by
  have h := mk_eq_zero_of_rel (HasseSchmidtRel.mul (k := k) (m := m) a b i)
  simp only [map_sub, map_sum, map_mul] at h; exact sub_eq_zero.mp h

variable (k m A) in
/-- Universal order-`m` Hasse–Schmidt derivation `A → HS^m_{A/k}`. -/
def universalDeriv : HasseSchmidtDeriv k m A (HasseSchmidtAlgebra k m A) where
  toFun i := { toFun := jetGen k m A i, map_add' := jetGen_add i, map_smul' := jetGen_smul i }
  map_one_zero' := jetGen_one_zero
  map_one_succ' := jetGen_one_succ
  map_mul' := jetGen_mul

/-- Componentwise evaluation of `universalDeriv` yields `jetGen`. -/
@[simp, grind =] theorem universalDeriv_apply (i : Fin (m + 1)) (a : A) :
    universalDeriv k m A i a = jetGen k m A i a := rfl

variable (k m A) in
/-- Degree-zero `k`-algebra homomorphism `A →ₐ[k] HS^m_{A/k}` sending `a ↦ a^{(0)}`. -/
def ofBaseAlgHom : A →ₐ[k] HasseSchmidtAlgebra k m A := (universalDeriv k m A).zeroAlgHom

/-- Evaluation of `ofBaseAlgHom` sends `a` to `jetGen k m A 0 a`. -/
@[simp, grind =] theorem ofBaseAlgHom_apply (a : A) : ofBaseAlgHom k m A a = jetGen k m A 0 a := rfl

variable (k m A) in
/-- Canonical `A`-algebra structure on `HS^m_{A/k}` via `a ↦ a^{(0)}`. -/
instance (priority := 900) instAlgebraSelf : Algebra A (HasseSchmidtAlgebra k m A) :=
  (ofBaseAlgHom k m A).toRingHom.toAlgebra

/-- The structure map `algebraMap A (HS^m_{A/k})` sends `a` to `jetGen k m A 0 a`. -/
theorem algebraMap_self_apply (a : A) :
    algebraMap A (HasseSchmidtAlgebra k m A) a = jetGen k m A 0 a := rfl

variable (k m A) in
/-- Scalar tower compatibility `k → A → HS^m_{A/k}`. -/
instance instIsScalarTower : IsScalarTower k A (HasseSchmidtAlgebra k m A) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ ((ofBaseAlgHom k m A).commutes c).symm

/-- Two `k`-algebra maps out of `HS^m_{A/k}` are equal iff they agree on all `jetGen` elements. -/
@[ext] theorem algHom_ext {f g : HasseSchmidtAlgebra k m A →ₐ[k] R}
    (h : ∀ (i : Fin (m + 1)) (a : A), f (jetGen k m A i a) = g (jetGen k m A i a)) : f = g :=
  Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun ai ↦ h ai.2 ai.1)

/-- Universal lift of an order-`m` Hasse–Schmidt derivation to `HS^m_{A/k} →ₐ[k] R`. -/
def lift (D : HasseSchmidtDeriv k m A R) : HasseSchmidtAlgebra k m A →ₐ[k] R :=
  Ideal.Quotient.liftₐ (hasseSchmidtIdeal k m A)
    (MvPolynomial.aeval fun ai : A × Fin (m + 1) ↦ D ai.2 ai.1) <| by
      change hasseSchmidtIdeal k m A ≤
        RingHom.ker (MvPolynomial.aeval fun ai : A × Fin (m + 1) ↦ D ai.2 ai.1).toRingHom
      rw [hasseSchmidtIdeal, Ideal.span_le]
      rintro p (⟨a, b, i⟩ | ⟨c, a, i⟩ | ⟨a, b, i⟩ | ⟨⟩ | ⟨j⟩) <;>
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          map_sub, map_sum, map_mul, map_smul, map_one, MvPolynomial.aeval_X]
      · rw [map_add]; ring
      · exact sub_self _
      · rw [D.apply_mul, sub_self]
      · rw [D.apply_one_zero, sub_self]
      · exact D.apply_one_succ j

/-- Evaluating `lift D` on a universal jet generator `jetGen k m A i a` recovers `D i a`. -/
@[simp, grind =] theorem lift_jetGen (D : HasseSchmidtDeriv k m A R) (i : Fin (m + 1)) (a : A) :
    lift D (jetGen k m A i a) = D i a := MvPolynomial.aeval_X _ (a, i)

/-- Evaluating `lift D` on `algebraMap A (HS^m_{A/k}) a` recovers `D 0 a`. -/
@[simp] theorem lift_algebraMap_self (D : HasseSchmidtDeriv k m A R) (a : A) :
    lift D (algebraMap A (HasseSchmidtAlgebra k m A) a) = D 0 a := lift_jetGen D 0 a

/-- Functoriality of `HS^m_{A/k}` along a `k`-algebra homomorphism `A →ₐ[k] B`. -/
def map (m : ℕ) (f : A →ₐ[k] B) : HasseSchmidtAlgebra k m A →ₐ[k] HasseSchmidtAlgebra k m B :=
  lift ((universalDeriv k m B).precompAlgHom f)

/-- Action of `map m f` on universal jet generators `jetGen`. -/
@[simp, grind =] theorem map_jetGen (m : ℕ) (f : A →ₐ[k] B) (i : Fin (m + 1)) (a : A) :
    map m f (jetGen k m A i a) = jetGen k m B i (f a) := lift_jetGen _ i a

/-- `map m f` intertwines the canonical base inclusions `algebraMap A _` and `algebraMap B _`. -/
@[simp] theorem map_algebraMap_self (m : ℕ) (f : A →ₐ[k] B) (a : A) :
    map m f (algebraMap A (HasseSchmidtAlgebra k m A) a) =
      algebraMap B (HasseSchmidtAlgebra k m B) (f a) := map_jetGen m f 0 a

/-- `map m` preserves the identity `k`-algebra homomorphism. -/
@[simp] theorem map_id (m : ℕ) :
    map m (AlgHom.id k A) = AlgHom.id k (HasseSchmidtAlgebra k m A) := by ext i a; simp

/-- `map m` preserves composition of `k`-algebra homomorphisms. -/
@[simp] theorem map_comp (m : ℕ) (g : B →ₐ[k] C) (f : A →ₐ[k] B) :
    map m (g.comp f) = (map m g).comp (map m f) := by ext i a; simp

/-- Canonical transition `k`-algebra map `HS^m_{A/k} →ₐ[k] HS^{m'}_{A/k}` for `m ≤ m'`. -/
def iotaLE (h : m ≤ m') : HasseSchmidtAlgebra k m A →ₐ[k] HasseSchmidtAlgebra k m' A :=
  lift ((universalDeriv k m' A).truncLE h)

/-- Action of `iotaLE h` on universal jet generators `jetGen`. -/
@[simp, grind =] theorem iotaLE_jetGen (h : m ≤ m') (i : Fin (m + 1)) (a : A) :
    iotaLE h (jetGen k m A i a) = jetGen k m' A (Fin.castLE (Nat.succ_le_succ h) i) a :=
  lift_jetGen _ i a

/-- `iotaLE h` preserves the base inclusion `algebraMap A _`. -/
@[simp] theorem iotaLE_algebraMap_self (h : m ≤ m') (a : A) :
    iotaLE h (algebraMap A (HasseSchmidtAlgebra k m A) a) =
      algebraMap A (HasseSchmidtAlgebra k m' A) a := iotaLE_jetGen h 0 a

/-- The reflexive transition map `iotaLE (le_refl m)` is the identity. -/
@[simp] theorem iotaLE_refl (m : ℕ) :
    iotaLE (k := k) (A := A) (le_refl m) = AlgHom.id k (HasseSchmidtAlgebra k m A) := by
  ext i a; simp

/-- Composition of transition maps `iotaLE`. -/
@[simp] theorem iotaLE_comp_iotaLE {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (iotaLE (k := k) (A := A) h₂₃).comp (iotaLE h₁₂) = iotaLE (h₁₂.trans h₂₃) := by ext i a; simp

/-- Naturality square relating `map` and `iotaLE h`. -/
theorem map_comp_iotaLE (h : m ≤ m') (f : A →ₐ[k] B) :
    (map m' f).comp (iotaLE h) = (iotaLE h).comp (map m f) := by ext i a; simp

variable (k m A R) in
/-- Canonical bijection `Hom_{Alg_k}(HS^m_{A/k}, R) ≃ HS^m_k(A, R)`. -/
def algHomEquivDeriv : (HasseSchmidtAlgebra k m A →ₐ[k] R) ≃ HasseSchmidtDeriv k m A R where
  toFun φ := (universalDeriv k m A).compAlgHom φ
  invFun := lift
  left_inv φ := algHom_ext fun i a ↦ lift_jetGen ((universalDeriv k m A).compAlgHom φ) i a
  right_inv D := HasseSchmidtDeriv.ext_apply fun i a ↦ lift_jetGen D i a

/-- Componentwise evaluation of `algHomEquivDeriv`. -/
@[simp, grind =] theorem algHomEquivDeriv_apply (φ : HasseSchmidtAlgebra k m A →ₐ[k] R)
    (i : Fin (m + 1)) (a : A) : algHomEquivDeriv k m A R φ i a = φ (jetGen k m A i a) := rfl

/-- Inverse of `algHomEquivDeriv` is the universal `lift`. -/
@[simp, grind =] theorem algHomEquivDeriv_symm_apply (D : HasseSchmidtDeriv k m A R) :
    (algHomEquivDeriv k m A R).symm D = lift D := rfl

variable (k m A R) in
/-- Canonical bijection `HS^m_k(A, R) ≃ Hom_{Alg_k}(A, R[t]/(t^(m+1)))`. -/
def derivEquivAlgHomTrunc :
    HasseSchmidtDeriv k m A R ≃ (A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1))) where
  toFun := HasseSchmidtDeriv.toTruncAlgHom
  invFun := HasseSchmidtDeriv.ofTruncAlgHom
  left_inv D := HasseSchmidtDeriv.ext_apply fun i a ↦ D.truncCoeff_toTruncAlgHom i a
  right_inv ψ := AlgHom.ext fun a ↦ (AdjoinRoot.eq_sum_truncCoeff m (ψ a)).symm

/-- Forward direction of `derivEquivAlgHomTrunc` is `toTruncAlgHom`. -/
@[simp, grind =] theorem derivEquivAlgHomTrunc_apply (D : HasseSchmidtDeriv k m A R) :
    derivEquivAlgHomTrunc k m A R D = D.toTruncAlgHom := rfl

/-- Inverse direction of `derivEquivAlgHomTrunc` is `ofTruncAlgHom`. -/
@[simp, grind =] theorem derivEquivAlgHomTrunc_symm_apply
    (ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1))) :
    (derivEquivAlgHomTrunc k m A R).symm ψ = HasseSchmidtDeriv.ofTruncAlgHom ψ := rfl

variable (k m A R) in
/-- Combined universal bijection `Hom_{Alg_k}(HS^m_{A/k}, R) ≃ Hom_{Alg_k}(A, R[t]/(t^(m+1)))`. -/
def algHomEquivTrunc :
    (HasseSchmidtAlgebra k m A →ₐ[k] R) ≃ (A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1))) :=
  (algHomEquivDeriv k m A R).trans (derivEquivAlgHomTrunc k m A R)

/-- The `i`-th truncated coefficient of `algHomEquivTrunc φ a` equals `φ (jetGen k m A i a)`. -/
@[simp] theorem truncCoeff_algHomEquivTrunc (φ : HasseSchmidtAlgebra k m A →ₐ[k] R)
    (i : Fin (m + 1)) (a : A) :
    AdjoinRoot.truncCoeff (m + 1) i (algHomEquivTrunc k m A R φ a) = φ (jetGen k m A i a) :=
  HasseSchmidtDeriv.truncCoeff_toTruncAlgHom _ i a

/-- Inverse of `algHomEquivTrunc` evaluates on `jetGen` via `AdjoinRoot.truncCoeff`. -/
@[simp] theorem algHomEquivTrunc_symm_jetGen (ψ : A →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)))
    (i : Fin (m + 1)) (a : A) :
    (algHomEquivTrunc k m A R).symm ψ (jetGen k m A i a) = AdjoinRoot.truncCoeff (m + 1) i (ψ a) :=
  lift_jetGen _ i a

/-- Naturality of `algHomEquivTrunc` under precomposition with `map m f`. -/
@[simp] theorem algHomEquivTrunc_comp_map (f : A →ₐ[k] B) (φ : HasseSchmidtAlgebra k m B →ₐ[k] R) :
    algHomEquivTrunc k m A R (φ.comp (map m f)) = (algHomEquivTrunc k m B R φ).comp f := by
  ext a; refine AdjoinRoot.trunc_ext fun i hi ↦ ?_
  change AdjoinRoot.truncCoeff (m + 1) (⟨i, hi⟩ : Fin (m + 1)) _ =
    AdjoinRoot.truncCoeff (m + 1) (⟨i, hi⟩ : Fin (m + 1)) ((algHomEquivTrunc k m B R φ) (f a))
  rw [truncCoeff_algHomEquivTrunc, truncCoeff_algHomEquivTrunc, AlgHom.comp_apply, map_jetGen]

/-- Naturality of `algHomEquivTrunc` under postcomposition with `g : R →ₐ[k] S`. -/
theorem algHomEquivTrunc_postcomp (g : R →ₐ[k] S) (φ : HasseSchmidtAlgebra k m A →ₐ[k] R) :
    algHomEquivTrunc k m A S (g.comp φ) =
      (AdjoinRoot.truncMapAlgHom (m + 1) g).comp (algHomEquivTrunc k m A R φ) := by
  ext a; refine AdjoinRoot.trunc_ext fun i hi ↦ ?_
  rw [AlgHom.comp_apply, AdjoinRoot.truncCoeff_truncMapAlgHom]
  exact (truncCoeff_algHomEquivTrunc (g.comp φ) ⟨i, hi⟩ a).trans
    (congrArg g (truncCoeff_algHomEquivTrunc φ ⟨i, hi⟩ a).symm)

/-- Naturality of `algHomEquivTrunc` under precomposition with `iotaLE h`. -/
@[simp] theorem algHomEquivTrunc_comp_iotaLE (h : m ≤ m') (φ : HasseSchmidtAlgebra k m' A →ₐ[k] R) :
    algHomEquivTrunc k m A R (φ.comp (iotaLE h)) =
      ((AdjoinRoot.truncQuot (Nat.succ_le_succ h)).restrictScalars k).comp
        (algHomEquivTrunc k m' A R φ) := by
  ext a; refine AdjoinRoot.trunc_ext fun i hi ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
    AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.succ_le_succ h) hi]
  exact (truncCoeff_algHomEquivTrunc (φ.comp (iotaLE h)) ⟨i, hi⟩ a).trans
    ((congrArg φ (iotaLE_jetGen h ⟨i, hi⟩ a)).trans
      (truncCoeff_algHomEquivTrunc φ (Fin.castLE (Nat.succ_le_succ h) ⟨i, hi⟩) a).symm)

variable (k A) in
/-- In degree `m = 0`, `HS^0_{A/k} ≃ₐ[k] A` via the canonical structure map `A → HS^0_{A/k}`. -/
def hasseSchmidtZeroEquiv : HasseSchmidtAlgebra k 0 A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (lift (HasseSchmidtDeriv.idZero (k := k) (A := A))) (ofBaseAlgHom k 0 A)
    (AlgHom.ext fun a ↦ lift_jetGen (HasseSchmidtDeriv.idZero (k := k) (A := A)) 0 a)
    (algHom_ext fun i a ↦ by
      rw [Fin.eq_zero i, AlgHom.comp_apply, lift_jetGen, HasseSchmidtDeriv.idZero_apply,
        ofBaseAlgHom_apply, AlgHom.id_apply])

/-- `hasseSchmidtZeroEquiv` evaluates on degree-`0` jet generators to the underlying element. -/
@[simp, grind =] theorem hasseSchmidtZeroEquiv_jetGen (i : Fin 1) (a : A) :
    hasseSchmidtZeroEquiv k A (jetGen k 0 A i a) = a :=
  lift_jetGen (HasseSchmidtDeriv.idZero (k := k) (A := A)) i a

/-- Inverse of `hasseSchmidtZeroEquiv` sends `a` to `jetGen k 0 A 0 a`. -/
@[simp, grind =] theorem hasseSchmidtZeroEquiv_symm_apply (a : A) :
    (hasseSchmidtZeroEquiv k A).symm a = jetGen k 0 A 0 a := rfl

/-- Localization isomorphism `(HS^m_{A/k})_{s^{(0)}} ≃ₐ[k] HS^m_{B/k}` away from `s`. -/
def localizationAwayEquiv (m : ℕ) (s : A) [Algebra A B] [IsScalarTower k A B]
    [IsLocalization.Away s B] : Localization.Away (algebraMap A (HasseSchmidtAlgebra k m A) s) ≃ₐ[k]
      HasseSchmidtAlgebra k m B := by
  set s₀ : HasseSchmidtAlgebra k m A := algebraMap A (HasseSchmidtAlgebra k m A) s
  let f : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let φ₀ : HasseSchmidtAlgebra k m A →ₐ[k] HasseSchmidtAlgebra k m B := map m f
  have hs₀ : IsUnit (φ₀ s₀) := by
    rw [show φ₀ s₀ = algebraMap B (HasseSchmidtAlgebra k m B) (algebraMap A B s) from
      map_algebraMap_self m f s]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) s).map (algebraMap B _)
  let L := Localization.Away s₀
  let ιL : HasseSchmidtAlgebra k m A →ₐ[k] L :=
    IsScalarTower.toAlgHom k (HasseSchmidtAlgebra k m A) L
  let g₁ : L →ₐ[k] HasseSchmidtAlgebra k m B := liftAwayAlgHom s₀ φ₀ hs₀
  let ψA : A →ₐ[k] AdjoinRoot ((X : L[X]) ^ (m + 1)) := algHomEquivTrunc k m A L ιL
  have hψA : IsUnit (ψA s) := by
    rw [AdjoinRoot.isUnit_iff_truncCoeff_zero]
    change IsUnit (AdjoinRoot.truncCoeff (m + 1) (0 : Fin (m + 1)) (algHomEquivTrunc k m A L ιL s))
    rw [truncCoeff_algHomEquivTrunc]; exact IsLocalization.Away.algebraMap_isUnit (S := L) s₀
  let ψB : B →ₐ[k] AdjoinRoot ((X : L[X]) ^ (m + 1)) := liftAwayAlgHom s ψA hψA
  let g₂ : HasseSchmidtAlgebra k m B →ₐ[k] L := (algHomEquivTrunc k m B L).symm ψB
  have hg₂φ₀ : g₂.comp φ₀ = ιL := by
    apply (algHomEquivTrunc k m A L).injective
    rw [algHomEquivTrunc_comp_map, show algHomEquivTrunc k m B L g₂ = ψB from
      (algHomEquivTrunc k m B L).apply_symm_apply ψB]
    exact liftAwayAlgHom_comp s ψA hψA
  refine AlgEquiv.ofAlgHom g₁ g₂ ?_ ?_
  · apply (algHomEquivTrunc k m B (HasseSchmidtAlgebra k m B)).injective
    have hEq : (algHomEquivTrunc k m B _ (g₁.comp g₂)).comp f =
        (algHomEquivTrunc k m B _ (AlgHom.id k _)).comp f := by
      rw [← algHomEquivTrunc_comp_map, ← algHomEquivTrunc_comp_map,
        AlgHom.comp_assoc, hg₂φ₀, liftAwayAlgHom_comp s₀ φ₀ hs₀, AlgHom.id_comp]
    exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers s)
      (RingHom.ext fun r ↦ DFunLike.congr_fun hEq r))
  · have hEq : (g₂.comp g₁).comp ιL = (AlgHom.id k L).comp ιL := by
      rw [AlgHom.comp_assoc, liftAwayAlgHom_comp s₀ φ₀ hs₀, hg₂φ₀, AlgHom.id_comp]
    exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers s₀)
      (RingHom.ext fun r ↦ DFunLike.congr_fun hEq r))

/-- Action of `localizationAwayEquiv` on elements from `HS^m_{A/k}` agrees with `map m`. -/
@[simp] theorem localizationAwayEquiv_algebraMap (m : ℕ) (s : A) [Algebra A B]
    [IsScalarTower k A B] [IsLocalization.Away s B] (x : HasseSchmidtAlgebra k m A) :
    localizationAwayEquiv (k := k) (B := B) m s (algebraMap (HasseSchmidtAlgebra k m A)
      (Localization.Away (algebraMap A (HasseSchmidtAlgebra k m A) s)) x) =
      map m (IsScalarTower.toAlgHom k A B) x := by
  have hs₀ : IsUnit (map m (IsScalarTower.toAlgHom k A B)
      (algebraMap A (HasseSchmidtAlgebra k m A) s)) :=
    map_algebraMap_self m (IsScalarTower.toAlgHom k A B) s ▸
      (IsLocalization.Away.algebraMap_isUnit (S := B) s).map (algebraMap B _)
  exact liftAwayAlgHom_algebraMap _ _ hs₀ x

/-- If `B` is localized away from `s`, `HS^m_{B/k}` is localized away from `s^{(0)}`. -/
theorem isLocalization_away (m : ℕ) (s : A) [Algebra A B] [IsScalarTower k A B]
    [IsLocalization.Away s B] :
    let : Algebra (HasseSchmidtAlgebra k m A) (HasseSchmidtAlgebra k m B) :=
      (map m (IsScalarTower.toAlgHom k A B)).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap A (HasseSchmidtAlgebra k m A) s)
      (HasseSchmidtAlgebra k m B) := by
  let : Algebra (HasseSchmidtAlgebra k m A) (HasseSchmidtAlgebra k m B) :=
    (map m (IsScalarTower.toAlgHom k A B)).toRingHom.toAlgebra
  set s₀ := algebraMap A (HasseSchmidtAlgebra k m A) s
  let e : Localization.Away s₀ ≃ₐ[HasseSchmidtAlgebra k m A] HasseSchmidtAlgebra k m B :=
    AlgEquiv.ofCommutes (localizationAwayEquiv (k := k) (B := B) m s).toRingEquiv
      fun x ↦ localizationAwayEquiv_algebraMap (B := B) m s x
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers s₀) e

/-- Over `ℚ`, the space of first-order Hasse–Schmidt derivations on `ℚ[x]` is nontrivial. -/
scoped instance instNontrivialDerivRatPoly :
    Nontrivial (HasseSchmidtDeriv ℚ 1 (MvPolynomial Unit ℚ) ℚ) := by
  let ψ₁ : MvPolynomial Unit ℚ →ₐ[ℚ] AdjoinRoot ((X : ℚ[X]) ^ 2) :=
    MvPolynomial.aeval fun _ ↦ AdjoinRoot.root ((X : ℚ[X]) ^ 2)
  let ψ₂ : MvPolynomial Unit ℚ →ₐ[ℚ] AdjoinRoot ((X : ℚ[X]) ^ 2) := MvPolynomial.aeval fun _ ↦ 0
  refine ⟨(derivEquivAlgHomTrunc ℚ 1 (MvPolynomial Unit ℚ) ℚ).symm ψ₁,
    (derivEquivAlgHomTrunc ℚ 1 (MvPolynomial Unit ℚ) ℚ).symm ψ₂, fun h ↦ ?_⟩
  have h1 := congrArg (fun D ↦ D 1 (MvPolynomial.X ())) h; simp [ψ₁, ψ₂] at h1

/-- Over `ℚ`, the first-order jet algebra `HS^1_{ℚ[x]/ℚ}` is nontrivial. -/
theorem nontrivial_hasseSchmidtAlgebra_rat_poly :
    Nontrivial (HasseSchmidtAlgebra ℚ 1 (MvPolynomial Unit ℚ)) :=
  let φ : HasseSchmidtAlgebra ℚ 1 (MvPolynomial Unit ℚ) →ₐ[ℚ] ℚ :=
    (algHomEquivTrunc ℚ 1 (MvPolynomial Unit ℚ) ℚ).symm
      (MvPolynomial.aeval fun _ ↦ AdjoinRoot.root ((X : ℚ[X]) ^ 2))
  ⟨0, 1, fun h ↦ zero_ne_one (α := ℚ) (by simpa using congrArg φ h)⟩

/-- Positive and negative witnesses for the Hasse–Schmidt axioms on `ℚ[x] →ₗ[ℚ] ℚ`. -/
theorem exists_linear_pair_hasseSchmidt_and_not : (∃ f : Fin 2 → MvPolynomial Unit ℚ →ₗ[ℚ] ℚ,
      f 0 1 = 1 ∧ (∀ j : Fin 1, f j.succ 1 = 0) ∧ ∀ (i : Fin 2) (a b : MvPolynomial Unit ℚ),
          f i (a * b) = ∑ pq ∈ finAntidiag 1 i, f pq.1 a * f pq.2 b) ∧
    (∃ g : Fin 2 → MvPolynomial Unit ℚ →ₗ[ℚ] ℚ, ¬ g 0 1 = 1) := by
  refine ⟨?_, ⟨fun _ ↦ 0, by simp⟩⟩
  obtain ⟨D⟩ : Nonempty (HasseSchmidtDeriv ℚ 1 (MvPolynomial Unit ℚ) ℚ) := inferInstance
  exact ⟨D, D.apply_one_zero, D.apply_one_succ, D.apply_mul⟩

end HasseSchmidtAlgebra

end Algebra
end
