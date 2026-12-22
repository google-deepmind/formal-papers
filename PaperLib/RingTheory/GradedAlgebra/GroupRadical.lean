module

public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Units
public import TauCeti.RingTheory.Jacobson.Basic
public import TauCeti.RingTheory.Semisimple.Trace.Form

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Group-Graded Radicals, Nilpotent Idempotent Lifting, and Graded Division Algebras

Reusable Layer 3 foundations for noncommutative group-graded rings and finite-dimensional algebras:
1. Bernstein--Bézout polynomials and nilpotent idempotent lifting (`Polynomial.idempotentLiftPoly`,
   `IsIdempotentElem.liftOfNilpotent`, `IsIdempotentElem.lift_of_nilpotent`).
2. Gordienko's theorem: `Algebra.regularTraceFormKer K A = Ring.jacobson A` under
   `CharZero K ∨ Module.finrank K A < ringChar K`, unconditional homogeneity of
   `regularTraceFormKer K A`, and homogeneity of `Ring.jacobson A`.
3. Homogeneity of `TauCeti.commutatorSubmodule K A` and the two-sided commutator ideal under any
   `AddCommMonoid` grading.
4. Graded division algebras (`GradedAlgebra.IsGradedDivision`), support subgroups, graded
   equivalence with `TauCeti.twistedMonoidAlgebra` when `finrank K (𝒜 0) = 1`, and homogeneous
   free bases for finite-dimensional graded left modules.
5. Concrete `[Nontrivial]` witnesses on `ℚ × ℚ` and `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## Main declarations

- `Polynomial.idempotentLiftPoly`, `IsIdempotentElem.liftOfNilpotent`,
  `IsIdempotentElem.lift_of_nilpotent`, `IsIdempotentElem.exists_idempotent_lift_of_isNilpotent`,
  `IsIdempotentElem.exists_idempotent_lift_of_isNilpotent_algebra`.
- `Algebra.regularTraceFormKer`, `Algebra.trace_lmul_of_isIdempotentElem`,
  `Algebra.eq_zero_of_trace_lmul_eq_zero`, `Algebra.regularTraceFormKer_eq_jacobson`,
  `Algebra.regularTraceForm_ker_eq_jacobson`.
- `GradedAlgebra.trace_lmul_eq_zero_of_mem_graded_ne_zero`,
  `GradedAlgebra.isHomogeneous_regularTraceFormKer`,
  `GradedAlgebra.isHomogeneous_jacobson_of_charZero_or_finrank_lt_char`.
- `Ideal.isTwoSided_span_commutators`,
  `GradedAlgebra.isHomogeneous_commutatorSubmodule_of_addCommMonoid`,
  `GradedAlgebra.isHomogeneous_commutatorIdeal_of_addCommMonoid`.
- `GradedAlgebra.twistedSubgroupGrading`, `GradedAlgebra.IsGradedDivision`,
  `GradedAlgebra.IsGradedDivision.supportSubgroup`,
  `GradedAlgebra.IsGradedDivision.eq_bot_or_eq_top_of_isHomogeneous_ideal`,
  `GradedAlgebra.IsGradedDivision.finrank_eq_finrank_zero_of_ne_bot`,
  `GradedAlgebra.IsGradedDivision.exists_twistedGradedAlgEquiv_of_family`,
  `GradedAlgebra.IsGradedDivision.exists_twistedGradedAlgEquiv`,
  `GradedAlgebra.IsGradedDivision.extend_homogeneous_basis`,
  `GradedAlgebra.IsGradedDivision.exists_homogeneous_basis`,
  `GradedAlgebra.IsGradedDivision.exists_free_rank_of_gradedModule`.
- `GradedAlgebra.ratProdDiagGrading`, `GradedAlgebra.ratProdTrivialGrading`,
  `Algebra.regularTraceForm_matrix_fin2_zmod2_eq_zero`,
  `Algebra.regularTraceFormKer_ne_jacobson_matrix_fin2_zmod2`.
-/

@[expose] public section

open scoped Polynomial

/-! ### 1. Bernstein--Bézout polynomials and nilpotent idempotent lifting -/

namespace Polynomial

/-- The `m`-th Bernstein--Bézout polynomial over `ℤ`, lifting idempotents modulo nilpotent ideals
in any (possibly noncommutative) ring regardless of characteristic. -/
noncomputable def idempotentLiftPoly (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc m (2 * m), ((2 * m).choose k : ℤ) • (X ^ k * (1 - X) ^ (2 * m - k))

theorem idempotentLiftPoly_def (m : ℕ) : idempotentLiftPoly m =
    ∑ k ∈ Finset.Icc m (2 * m), ((2 * m).choose k : ℤ) • (X ^ k * (1 - X) ^ (2 * m - k)) := rfl

@[simp]
theorem idempotentLiftPoly_zero : idempotentLiftPoly 0 = 1 := by simp [idempotentLiftPoly]

/-- `X ^ m` divides `idempotentLiftPoly m` in `ℤ[X]`. -/
theorem X_pow_dvd_idempotentLiftPoly (m : ℕ) : X ^ m ∣ idempotentLiftPoly m :=
  Finset.dvd_sum fun _ hk ↦ by
    rw [zsmul_eq_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow X (Finset.mem_Icc.mp hk).1) _) _

/-- For `0 < m`, `X` divides `idempotentLiftPoly m` in `ℤ[X]`. -/
theorem X_dvd_idempotentLiftPoly {m : ℕ} (hm : 0 < m) : X ∣ idempotentLiftPoly m :=
  (dvd_pow_self X hm.ne').trans (X_pow_dvd_idempotentLiftPoly m)

@[simp]
theorem idempotentLiftPoly_eval_zero {m : ℕ} (hm : 0 < m) : (idempotentLiftPoly m).eval 0 = 0 := by
  obtain ⟨q, hq⟩ := X_dvd_idempotentLiftPoly hm; simp [hq]

/-- The complementary Bernstein sum equals `1 - idempotentLiftPoly m` in `ℤ[X]`. -/
theorem one_sub_idempotentLiftPoly (m : ℕ) :
    1 - idempotentLiftPoly m =
      ∑ k ∈ Finset.range m, ((2 * m).choose k : ℤ) • (X ^ k * (1 - X) ^ (2 * m - k)) := by
  have hbinom : (1 : Polynomial ℤ) = ∑ k ∈ Finset.range (2 * m + 1),
      ((2 * m).choose k : ℤ) • (X ^ k * (1 - X) ^ (2 * m - k)) := by
    have h := add_pow (X : Polynomial ℤ) (1 - X) (2 * m)
    rw [add_sub_cancel, one_pow] at h
    exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by rw [zsmul_eq_mul, mul_comm]; simp)
  have hsplit : Finset.range (2 * m + 1) = Finset.range m ∪ Finset.Icc m (2 * m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Icc m (2 * m)) := Finset.disjoint_left.mpr
    fun k h1 h2 ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  exact (congrArg (· - idempotentLiftPoly m) hbinom).trans (by
    rw [hsplit, Finset.sum_union hdisj, ← idempotentLiftPoly_def, add_sub_cancel_right])

/-- `(1 - X) ^ m` divides `1 - idempotentLiftPoly m` in `ℤ[X]`. -/
theorem one_sub_X_pow_dvd_one_sub_idempotentLiftPoly (m : ℕ) :
    (1 - X) ^ m ∣ 1 - idempotentLiftPoly m := by
  rw [one_sub_idempotentLiftPoly]
  refine Finset.dvd_sum fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  rw [zsmul_eq_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow (1 - X) (by omega)) _) _

@[simp]
theorem idempotentLiftPoly_eval_one (m : ℕ) : (idempotentLiftPoly m).eval 1 = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨q, hq⟩ :=
      (dvd_pow_self (1 - X) hm.ne').trans (one_sub_X_pow_dvd_one_sub_idempotentLiftPoly m)
    have hval := congrArg (eval 1) hq
    simp only [eval_sub, eval_one, eval_mul, eval_X, sub_self, zero_mul] at hval; linarith

/-- `(X * (1 - X)) ^ m` divides `idempotentLiftPoly m * (1 - idempotentLiftPoly m)` in `ℤ[X]`. -/
theorem idempotentLiftPoly_mul_one_sub_dvd (m : ℕ) :
    (X * (1 - X)) ^ m ∣ idempotentLiftPoly m * (1 - idempotentLiftPoly m) := by
  rw [mul_pow]
  exact mul_dvd_mul (X_pow_dvd_idempotentLiftPoly m)
    (one_sub_X_pow_dvd_one_sub_idempotentLiftPoly m)

/-- For `0 < m`, `X * (1 - X)` divides `idempotentLiftPoly m - X` in `ℤ[X]`. -/
theorem mul_one_sub_dvd_idempotentLiftPoly_sub_X {m : ℕ} (hm : 0 < m) :
    X * (1 - X) ∣ idempotentLiftPoly m - X := by
  obtain ⟨q, hq⟩ := dvd_sub (X_dvd_idempotentLiftPoly hm) (dvd_refl X)
  obtain ⟨r, hr⟩ : (1 - X) ∣ idempotentLiftPoly m - X := by
    rw [show idempotentLiftPoly m - X = (1 - X) - (1 - idempotentLiftPoly m) by ring]
    exact dvd_sub dvd_rfl
      ((dvd_pow_self (1 - X) hm.ne').trans (one_sub_X_pow_dvd_one_sub_idempotentLiftPoly m))
  refine ⟨q + r, ?_⟩
  have hkey : q = (1 - X) * (q + r) := by
    calc q = X * q + (1 - X) * q := by ring
      _ = (1 - X) * r + (1 - X) * q := by rw [← hq, hr]
      _ = (1 - X) * (q + r) := by ring
  rw [hq, mul_assoc]; exact congrArg (X * ·) hkey

end Polynomial

namespace IsIdempotentElem

variable {R : Type*} [Ring R]

/-- Explicit Bernstein--Bézout idempotent lift `aeval x (Polynomial.idempotentLiftPoly m)` in an
arbitrary (possibly noncommutative) ring `R`. -/
noncomputable def liftOfNilpotent (m : ℕ) (x : R) : R :=
  Polynomial.aeval x (Polynomial.idempotentLiftPoly m)

theorem liftOfNilpotent_def (m : ℕ) (x : R) :
    liftOfNilpotent m x = Polynomial.aeval x (Polynomial.idempotentLiftPoly m) := rfl

@[simp]
theorem liftOfNilpotent_zero (x : R) : liftOfNilpotent 0 x = 1 := by simp [liftOfNilpotent]

/-- If `(x * x - x) ^ m = 0`, then `liftOfNilpotent m x` is idempotent. -/
theorem isIdempotentElem_liftOfNilpotent {m : ℕ} {x : R}
    (hx : (x * x - x) ^ m = 0) : IsIdempotentElem (liftOfNilpotent m x) := by
  obtain ⟨t, ht⟩ := Polynomial.idempotentLiftPoly_mul_one_sub_dvd m
  have heval := congrArg (Polynomial.aeval x) ht
  simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X] at heval
  rw [show x * (1 - x) = -(x * x - x) by noncomm_ring, neg_pow, hx, mul_zero, zero_mul] at heval
  exact (sub_eq_zero.mp (by
    rw [show liftOfNilpotent m x - liftOfNilpotent m x * liftOfNilpotent m x =
      liftOfNilpotent m x * (1 - liftOfNilpotent m x) by noncomm_ring]; exact heval)).symm

/-- For `0 < m` and any left ideal `I : Ideal R` with `x * x - x ∈ I`,
`liftOfNilpotent m x - x ∈ I`. -/
theorem liftOfNilpotent_sub_mem {I : Ideal R} {m : ℕ} (hm : 0 < m) {x : R}
    (hx : x * x - x ∈ I) : liftOfNilpotent m x - x ∈ I := by
  obtain ⟨s, hs⟩ := Polynomial.mul_one_sub_dvd_idempotentLiftPoly_sub_X hm
  have heval := congrArg (Polynomial.aeval x)
    (show Polynomial.idempotentLiftPoly m - Polynomial.X =
      s * (Polynomial.X * (1 - Polynomial.X)) by rw [mul_comm, ← hs])
  simp only [map_sub, map_mul, map_one, Polynomial.aeval_X] at heval
  rw [liftOfNilpotent_def, heval, show Polynomial.aeval x s * (x * (1 - x)) =
    (-Polynomial.aeval x s) * (x * x - x) by noncomm_ring]
  exact I.mul_mem_left _ hx

/-- For `0 < m`, `liftOfNilpotent m x` factors as `x * aeval x q` for some `q : Polynomial ℤ`. -/
theorem exists_eq_mul_aeval_liftOfNilpotent {m : ℕ} (hm : 0 < m) (x : R) :
    ∃ q : Polynomial ℤ, liftOfNilpotent m x = x * Polynomial.aeval x q :=
  let ⟨q, hq⟩ := Polynomial.X_dvd_idempotentLiftPoly hm
  ⟨q, by simpa [liftOfNilpotent_def] using congrArg (Polynomial.aeval x) hq⟩

/-- For `0 < m`, `liftOfNilpotent m x` lies in the left ideal generated by `x`. -/
theorem liftOfNilpotent_mem_ideal_span {m : ℕ} (hm : 0 < m) (x : R) :
    liftOfNilpotent m x ∈ Ideal.span ({x} : Set R) := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_idempotentLiftPoly hm
  have heval := congrArg (Polynomial.aeval x)
    (show Polynomial.idempotentLiftPoly m = q * Polynomial.X by rw [mul_comm, hq])
  simp only [map_mul, Polynomial.aeval_X] at heval
  rw [liftOfNilpotent_def, heval]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- For `0 < m`, `liftOfNilpotent m x` lies in `Submodule.span ℤ {x ^ (k + 1)}`. -/
theorem liftOfNilpotent_mem_span_int_pow {m : ℕ} (hm : 0 < m) (x : R) :
    liftOfNilpotent m x ∈ Submodule.span ℤ (Set.range fun k : ℕ ↦ x ^ (k + 1)) := by
  obtain ⟨q, hq⟩ := exists_eq_mul_aeval_liftOfNilpotent hm x
  rw [hq, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  exact Submodule.sum_mem _ fun k _ ↦ by
    rw [mul_smul_comm, ← pow_succ']; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Over any commutative ring `K` acting on `R`, `liftOfNilpotent m x` lies in
`Submodule.span K (Set.range fun k : ℕ ↦ x ^ (k + 1))` whenever `0 < m`. -/
theorem liftOfNilpotent_mem_span_pow {K : Type*} [CommRing K] [Algebra K R]
    {m : ℕ} (hm : 0 < m) (x : R) :
    liftOfNilpotent m x ∈ Submodule.span K (Set.range fun k : ℕ ↦ x ^ (k + 1)) :=
  (Submodule.span_le.mpr fun _ hy ↦ Submodule.subset_span hy :
    Submodule.span ℤ _ ≤ (Submodule.span K _).restrictScalars ℤ)
      (liftOfNilpotent_mem_span_int_pow hm x)

/-- **Nilpotent idempotent lifting via the Bernstein--Bézout polynomial.** -/
theorem lift_of_nilpotent (I : Ideal R) [I.IsTwoSided] {m : ℕ} (hm : 0 < m)
    (hI : I ^ m = ⊥) {x : R} (hx : x * x - x ∈ I) :
    let e := liftOfNilpotent m x
    IsIdempotentElem e ∧ e - x ∈ I ∧ Ideal.Quotient.mk I e = Ideal.Quotient.mk I x ∧
      (∃ q : Polynomial ℤ, e = x * Polynomial.aeval x q) ∧
      e ∈ Submodule.span ℤ (Set.range fun k : ℕ ↦ x ^ (k + 1)) := by
  have hpow : (x * x - x) ^ m = 0 := by
    have hmem := Ideal.pow_mem_pow hx m; rwa [hI, Ideal.mem_bot] at hmem
  have hsub := liftOfNilpotent_sub_mem hm hx
  exact ⟨isIdempotentElem_liftOfNilpotent hpow, hsub,
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsub),
    exists_eq_mul_aeval_liftOfNilpotent hm x, liftOfNilpotent_mem_span_int_pow hm x⟩

/-- Every element idempotent modulo a nilpotent two-sided ideal `I` of `R` lifts to an idempotent
in `Ideal.span {x}` and `Submodule.span ℤ (Set.range fun k ↦ x ^ (k + 1))`. -/
theorem exists_idempotent_lift_of_isNilpotent (I : Ideal R) [I.IsTwoSided]
    (hI : IsNilpotent I) {x : R} (hx : x * x - x ∈ I) :
    ∃ e : R, IsIdempotentElem e ∧ e - x ∈ I ∧ e ∈ Ideal.span ({x} : Set R) ∧
      e ∈ Submodule.span ℤ (Set.range fun k : ℕ ↦ x ^ (k + 1)) := by
  obtain ⟨m, hm⟩ := hI
  have hm' : I ^ (m + 1) = ⊥ :=
    le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.le_succ m)).trans_eq (hm.trans Ideal.zero_eq_bot))
  have hlift := lift_of_nilpotent I (Nat.succ_pos m) hm' hx
  exact ⟨liftOfNilpotent (m + 1) x, hlift.1, hlift.2.1,
    liftOfNilpotent_mem_ideal_span (Nat.succ_pos m) x, hlift.2.2.2.2⟩

/-- Algebra version of `exists_idempotent_lift_of_isNilpotent`. -/
theorem exists_idempotent_lift_of_isNilpotent_algebra {K : Type*} [CommRing K] [Algebra K R]
    (I : Ideal R) [I.IsTwoSided] (hI : IsNilpotent I) {x : R} (hx : x * x - x ∈ I) :
    ∃ e : R, IsIdempotentElem e ∧ e - x ∈ I ∧ e ∈ Ideal.span ({x} : Set R) ∧
      e ∈ Submodule.span K (Set.range fun k : ℕ ↦ x ^ (k + 1)) := by
  obtain ⟨e, he, hsub, hspan, hint⟩ := exists_idempotent_lift_of_isNilpotent I hI hx
  exact ⟨e, he, hsub, hspan, (Submodule.span_le.mpr fun _ hy ↦ Submodule.subset_span hy :
    Submodule.span ℤ _ ≤ (Submodule.span K _).restrictScalars ℤ) hint⟩

end IsIdempotentElem

/-! ### 2. Gordienko's theorem: homogeneity of the Jacobson radical via regular trace -/

namespace Algebra

section RegularTraceKerDef
variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

variable (K A) in
/-- The right radical `{x : A | ∀ y : A, Algebra.regularTraceForm K A y x = 0}` of the regular
trace form, bundled as an ideal of `A`. -/
def regularTraceFormKer : Ideal A where
  carrier := {x | ∀ y : A, Algebra.regularTraceForm K A y x = 0}
  add_mem' hx hx' y := by rw [map_add, hx y, hx' y, add_zero]
  zero_mem' _ := map_zero _
  smul_mem' c _ hx y := by simpa [smul_eq_mul, mul_assoc] using hx (y * c)

@[simp]
theorem mem_regularTraceFormKer {x : A} :
    x ∈ regularTraceFormKer K A ↔ ∀ y : A, Algebra.regularTraceForm K A y x = 0 := Iff.rfl

/-- `regularTraceFormKer K A` is a two-sided ideal of `A`, by cyclicity of the trace. -/
instance instIsTwoSidedRegularTraceFormKer : (regularTraceFormKer K A).IsTwoSided where
  mul_mem_of_left {x} c hx y := by
    have h := hx (c * y)
    rw [Algebra.regularTraceForm_apply] at h ⊢
    rw [← mul_assoc y x c, map_mul, LinearMap.trace_mul_comm, ← map_mul, ← mul_assoc]; exact h
end RegularTraceKerDef

section RegularTraceRadical
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Over any field, `Ring.jacobson A` lies in the kernel of the regular trace form. -/
theorem jacobson_le_regularTraceFormKer : Ring.jacobson A ≤ regularTraceFormKer K A :=
  fun _ hx y ↦ TauCeti.regularTraceForm_eq_zero_of_mem_jacobson hx y

variable [FiniteDimensional K A]

/-- For an idempotent element `e` of a finite-dimensional `K`-algebra `A`, the trace of left
multiplication by `e` equals the `K`-dimension of its range cast into `K`. -/
theorem trace_lmul_of_isIdempotentElem {e : A} (he : IsIdempotentElem e) :
    LinearMap.trace K A (Algebra.lmul K A e) =
      (Module.finrank K (LinearMap.range (Algebra.lmul K A e)) : K) :=
  (LinearMap.IsIdempotentElem.isProj_range (Algebra.lmul K A e) (he.map (Algebra.lmul K A))).trace

/-- Under `CharZero K ∨ Module.finrank K A < ringChar K`, an idempotent element `e : A` whose
regular trace vanishes must be zero. -/
theorem eq_zero_of_trace_lmul_eq_zero
    (hchar : CharZero K ∨ Module.finrank K A < ringChar K) {e : A} (he : IsIdempotentElem e)
    (htr : LinearMap.trace K A (Algebra.lmul K A e) = 0) : e = 0 := by
  rw [trace_lmul_of_isIdempotentElem he] at htr
  have hrank : Module.finrank K (LinearMap.range (Algebra.lmul K A e)) = 0 :=
    hchar.elim (fun _ ↦ Nat.cast_eq_zero.mp htr) fun hp ↦
      Nat.eq_zero_of_dvd_of_lt (ringChar.dvd htr) (lt_of_le_of_lt (Submodule.finrank_le _) hp)
  have hmem : e ∈ LinearMap.range (Algebra.lmul K A e) := ⟨1, by simp⟩
  rwa [Submodule.finrank_eq_zero.mp hrank, Submodule.mem_bot] at hmem

/-- **Characterization of the Jacobson radical via the regular trace form.**
If `CharZero K ∨ Module.finrank K A < ringChar K`, then `regularTraceFormKer K A = Ring.jacobson A`.
-/
theorem regularTraceFormKer_eq_jacobson
    (hchar : CharZero K ∨ Module.finrank K A < ringChar K) :
    regularTraceFormKer K A = Ring.jacobson A := by
  refine le_antisymm ?_ jacobson_le_regularTraceFormKer
  let J : Ideal A := Ring.jacobson A
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : Module.Finite K (A ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K J).toLinearMap Ideal.Quotient.mk_surjective
  have : IsArtinianRing (A ⧸ J) := IsArtinianRing.of_finite K (A ⧸ J)
  have : IsSemisimpleRing (A ⧸ J) := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (by simp [J])
  let π : A →+* A ⧸ J := Ideal.Quotient.mk J
  let Ibar : Ideal (A ⧸ J) := Ideal.map π (regularTraceFormKer K A)
  obtain ⟨ē, hē, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent Ibar
  obtain ⟨x, hxI, hxπ⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp
    (hspan ▸ Ideal.subset_span rfl)
  have hdef : x * x - x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp <| by
    change π (x * x - x) = 0; rw [map_sub, map_mul, hxπ, hē.eq, sub_self]
  obtain ⟨e, he, hex, he_span, _⟩ := IsIdempotentElem.exists_idempotent_lift_of_isNilpotent J
    (IsArtinianRing.isNilpotent_jacobson A) hdef
  have heI : e ∈ regularTraceFormKer K A :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI)) he_span
  have he0 : e = 0 := eq_zero_of_trace_lmul_eq_zero hchar he
    (by simpa [Algebra.regularTraceForm_apply] using (mem_regularTraceFormKer.mp heI) 1)
  have hē0 : ē = 0 := by
    have hdiff : π e - π x = 0 := by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hex
    simpa [he0, hxπ] using hdiff
  have hIbar_bot : Ibar = ⊥ := by rw [hspan, hē0, Ideal.span_singleton_eq_bot]
  intro z hz
  have hzπ : π z ∈ Ibar := Ideal.mem_map_of_mem π hz
  rw [hIbar_bot, Submodule.mem_bot] at hzπ; exact Ideal.Quotient.eq_zero_iff_mem.mp hzπ

/-- Elementwise form of `regularTraceFormKer_eq_jacobson`. -/
theorem regularTraceForm_ker_eq_jacobson
    (hchar : CharZero K ∨ Module.finrank K A < ringChar K) (x : A) :
    x ∈ Ring.jacobson A ↔ ∀ y : A, Algebra.regularTraceForm K A y x = 0 := by
  rw [← regularTraceFormKer_eq_jacobson hchar, mem_regularTraceFormKer]
end RegularTraceRadical

end Algebra

namespace GradedAlgebra

section TraceAndJacobson
variable {ι K A : Type*} [DecidableEq ι] [Field K] [Ring A] [Algebra K A]

/-- Left multiplication by any homogeneous element of nonzero degree in a finite-dimensional graded
`K`-algebra has trace `0` (for any right-cancellative grading monoid `ι`, e.g. `Additive G`). -/
theorem trace_lmul_eq_zero_of_mem_graded_ne_zero [AddMonoid ι] [IsRightCancelAdd ι]
    [FiniteDimensional K A] (𝒜 : ι → Submodule K A) [GradedAlgebra 𝒜]
    {g : ι} {a : A} (ha : a ∈ 𝒜 g) (hg : g ≠ 0) :
    LinearMap.trace K A (Algebra.lmul K A a) = 0 := by
  classical
  let b := Module.finBasis K A
  let S : Finset ι := Finset.univ.biUnion fun j ↦ (DirectSum.decompose 𝒜 (b j)).support
  have hsum_id : ∑ i ∈ S, proj 𝒜 i = (1 : Module.End K A) := b.ext fun j ↦ by
    simp only [LinearMap.sum_apply, one_apply_eq_self, proj_apply]
    have hsub := Finset.subset_biUnion_of_mem
      (fun k ↦ (DirectSum.decompose 𝒜 (b k)).support) (Finset.mem_univ j)
    rw [← Finset.sum_subset hsub fun i _ hi ↦ by rw [DFinsupp.notMem_support_iff.mp hi]; rfl]
    exact DirectSum.sum_support_decompose 𝒜 (b j)
  have hproj_idem (i : ι) : proj 𝒜 i * proj 𝒜 i = proj 𝒜 i :=
    LinearMap.ext fun x ↦
      TauCeti.GradedAlgebra.proj_of_mem_same (TauCeti.GradedAlgebra.proj_mem 𝒜 i x)
  rw [← one_mul (Algebra.lmul K A a), ← hsum_id, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  calc LinearMap.trace K A (proj 𝒜 i * Algebra.lmul K A a)
      = LinearMap.trace K A (proj 𝒜 i * (proj 𝒜 i * Algebra.lmul K A a)) := by
        rw [← mul_assoc, hproj_idem]
    _ = LinearMap.trace K A (proj 𝒜 i * Algebra.lmul K A a * proj 𝒜 i) :=
        LinearMap.trace_mul_comm K (proj 𝒜 i) (proj 𝒜 i * Algebra.lmul K A a)
    _ = LinearMap.trace K A 0 := congrArg (LinearMap.trace K A) <| LinearMap.ext fun x ↦ by
        change proj 𝒜 i (a * proj 𝒜 i x) = 0
        exact TauCeti.GradedAlgebra.proj_of_mem_ne
          (SetLike.mul_mem_graded ha (TauCeti.GradedAlgebra.proj_mem 𝒜 i x))
          fun h ↦ hg (add_right_cancel (h.trans (zero_add i).symm))
    _ = 0 := map_zero _

/-- Over **any** field `K`, the kernel of the regular trace form of a finite-dimensional graded
`K`-algebra graded by a cancellative additive monoid is homogeneous. -/
theorem isHomogeneous_regularTraceFormKer [AddMonoid ι] [IsCancelAdd ι]
    [FiniteDimensional K A] (𝒜 : ι → Submodule K A) [GradedAlgebra 𝒜] :
    (Algebra.regularTraceFormKer K A).IsHomogeneous 𝒜 := by
  classical
  intro h x hx y
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 y]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  set yk : A := (DirectSum.decompose 𝒜 y k : A)
  by_cases hkh : k + h = 0
  · by_cases hh : h ∈ (DirectSum.decompose 𝒜 x).support
    · have hzero : Algebra.regularTraceForm K A yk x = 0 := hx yk
      rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum] at hzero
      rwa [Finset.sum_eq_single h (fun j _ hj ↦ by
          rw [Algebra.regularTraceForm_apply]
          exact trace_lmul_eq_zero_of_mem_graded_ne_zero 𝒜
            (SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _))
            fun heq ↦ hj (add_left_cancel (heq.trans hkh.symm)))
        (fun hnot ↦ absurd hh hnot)] at hzero
    · simp [DFinsupp.notMem_support_iff.mp hh]
  · rw [Algebra.regularTraceForm_apply]
    exact trace_lmul_eq_zero_of_mem_graded_ne_zero 𝒜
      (SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)) hkh

/-- **Gordienko's theorem (homogeneity of the Jacobson radical).** -/
theorem isHomogeneous_jacobson_of_charZero_or_finrank_lt_char [AddMonoid ι] [IsCancelAdd ι]
    [FiniteDimensional K A] (𝒜 : ι → Submodule K A) [GradedAlgebra 𝒜]
    (hchar : CharZero K ∨ Module.finrank K A < ringChar K) :
    (Ring.jacobson A).IsHomogeneous 𝒜 :=
  Algebra.regularTraceFormKer_eq_jacobson hchar ▸ isHomogeneous_regularTraceFormKer 𝒜
end TraceAndJacobson

end GradedAlgebra

/-! ### 3. Homogeneity of the commutator submodule and commutator ideal -/

/-- The left ideal of a ring `A` generated by all additive commutators `x * y - y * x` is
automatically two-sided, by the Leibniz identity `[x, y] * z = [x, y * z] - y * [x, z]`. -/
theorem Ideal.isTwoSided_span_commutators (A : Type*) [Ring A] :
    (Ideal.span {c : A | ∃ x y : A, c = x * y - y * x}).IsTwoSided where
  mul_mem_of_left {_} z ha := by
    induction ha using Submodule.span_induction with
    | mem _ hc =>
      obtain ⟨x, y, rfl⟩ := hc
      rw [show (x * y - y * x) * z = (x * (y * z) - (y * z) * x) - y * (x * z - z * x) by
        noncomm_ring]
      exact sub_mem (Ideal.subset_span ⟨x, y * z, rfl⟩)
        (Ideal.mul_mem_left _ y (Ideal.subset_span ⟨x, z, rfl⟩))
    | zero => rw [zero_mul]; exact zero_mem _
    | add _ _ _ _ hu hv => rw [add_mul]; exact add_mem hu hv
    | smul r _ _ hu => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hu

namespace GradedAlgebra

section CommutatorHomogeneity
variable {ι K A : Type*} [AddCommMonoid ι] [CommRing K] [Ring A] [Algebra K A]

/-- In a ring graded by a commutative additive monoid, the commutator of homogeneous elements of
degrees `i` and `j` is homogeneous of degree `i + j`. -/
theorem commutator_mem_graded (𝒜 : ι → Submodule K A) [SetLike.GradedMonoid 𝒜]
    {i j : ι} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : x * y - y * x ∈ 𝒜 (i + j) :=
  sub_mem (SetLike.mul_mem_graded hx hy) (add_comm j i ▸ SetLike.mul_mem_graded hy hx)

variable [DecidableEq ι]

private theorem commutator_eq_sum_graded (𝒜 : ι → Submodule K A) [GradedAlgebra 𝒜]
    [∀ i, DecidableEq (𝒜 i)] (x y : A) :
    x * y - y * x =
      ∑ i ∈ (DirectSum.decompose 𝒜 x).support, ∑ j ∈ (DirectSum.decompose 𝒜 y).support,
        ((DirectSum.decompose 𝒜 x i : A) * (DirectSum.decompose 𝒜 y j : A) -
          (DirectSum.decompose 𝒜 y j : A) * (DirectSum.decompose 𝒜 x i : A)) := by
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x, ← DirectSum.sum_support_decompose 𝒜 y]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (DirectSum.decompose 𝒜 y).support)]

/-- For any `AddCommMonoid`-graded `K`-algebra `A`, `TauCeti.commutatorSubmodule K A` is
homogeneous. -/
theorem isHomogeneous_commutatorSubmodule_of_addCommMonoid
    (𝒜 : ι → Submodule K A) [GradedAlgebra 𝒜] :
    (TauCeti.commutatorSubmodule K A).IsHomogeneous 𝒜 := by
  classical
  intro d c hc
  let f : A →ₗ[K] (A ⧸ TauCeti.commutatorSubmodule K A) :=
    (TauCeti.commutatorSubmodule K A).mkQ.comp (proj 𝒜 d)
  have hle : TauCeti.commutatorSubmodule K A ≤ LinearMap.ker f := by
    rw [TauCeti.commutatorSubmodule_le_ker_iff]
    intro x y
    rw [← sub_eq_zero, ← map_sub]
    change (TauCeti.commutatorSubmodule K A).mkQ (proj 𝒜 d (x * y - y * x)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, commutator_eq_sum_graded 𝒜 x y, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hmem := commutator_mem_graded 𝒜
      (SetLike.coe_mem (DirectSum.decompose 𝒜 x i)) (SetLike.coe_mem (DirectSum.decompose 𝒜 y j))
    by_cases hij : i + j = d
    · subst hij; rw [TauCeti.GradedAlgebra.proj_of_mem_same hmem]
      exact TauCeti.mul_sub_mul_mem_commutatorSubmodule K A _ _
    · rw [TauCeti.GradedAlgebra.proj_of_mem_ne hmem hij]; exact Submodule.zero_mem _
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp (hle hc))

/-- For any `AddCommMonoid`-graded `K`-algebra `A`, the two-sided commutator ideal is homogeneous.
-/
theorem isHomogeneous_commutatorIdeal_of_addCommMonoid
    (𝒜 : ι → Submodule K A) [GradedAlgebra 𝒜] :
    (Ideal.span {c : A | ∃ x y : A, c = x * y - y * x}).IsHomogeneous 𝒜 := by
  classical
  let H : Set A := {c : A | ∃ (i j : ι) (x y : A), x ∈ 𝒜 i ∧ y ∈ 𝒜 j ∧ c = x * y - y * x}
  have heq : Ideal.span {c : A | ∃ x y : A, c = x * y - y * x} = Ideal.span H :=
    le_antisymm (Ideal.span_le.mpr fun _ ⟨x, y, h⟩ ↦ by
      rw [h, commutator_eq_sum_graded 𝒜 x y]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Ideal.subset_span ⟨i, j, _, _, SetLike.coe_mem _, SetLike.coe_mem _, rfl⟩)
      (Ideal.span_mono fun _ ⟨_, _, x, y, _, _, h⟩ ↦ ⟨x, y, h⟩)
  rw [heq]
  exact Ideal.homogeneous_span 𝒜 H fun _ ⟨i, j, _, _, hx, hy, hc⟩ ↦
    ⟨i + j, hc ▸ commutator_mem_graded 𝒜 hx hy⟩
end CommutatorHomogeneity

/-! ### 4. Graded division algebras, twisted group algebras, and free graded modules -/

section TwistedGrading
open TauCeti (twistedMonoidAlgebra IsFactorSet)
open TauCeti.TwistedMonoidAlgebra (of of_one of_mul_of basis basis_apply)

variable (K : Type*) {G : Type*} [CommSemiring K] [Group G]
  (H : Subgroup G) (σ : H → H → Kˣ) [IsFactorSet σ]

/-- Canonical `Additive G`-grading on `TauCeti.twistedMonoidAlgebra K H σ`. -/
noncomputable def twistedSubgroupGrading (g : Additive G) :
    Submodule K (twistedMonoidAlgebra K H σ) :=
  ⨆ (h : H) (_ : Additive.ofMul (h : G) = g), Submodule.span K {(of h : twistedMonoidAlgebra K H σ)}

theorem twistedSubgroupGrading_ofMul (h : H) :
    twistedSubgroupGrading K H σ (Additive.ofMul (h : G)) =
      Submodule.span K {(of h : twistedMonoidAlgebra K H σ)} :=
  le_antisymm (iSup₂_le fun _ hh' ↦ by
    cases Subtype.ext (Additive.ofMul.injective hh'); exact le_rfl)
    (le_iSup₂ (f := fun (h' : H) (_ : Additive.ofMul (h' : G) = Additive.ofMul (h : G)) ↦
      Submodule.span K {(of h' : twistedMonoidAlgebra K H σ)}) h rfl)

theorem twistedSubgroupGrading_eq_bot_of_notMem {g : Additive G} (hg : Additive.toMul g ∉ H) :
    twistedSubgroupGrading K H σ g = ⊥ :=
  eq_bot_iff.mpr <| iSup₂_le fun h hh ↦
    False.elim (hg ((by rw [← hh]; rfl : Additive.toMul g = h) ▸ h.property))

theorem of_mem_twistedSubgroupGrading (h : H) :
    (of h : twistedMonoidAlgebra K H σ) ∈
      twistedSubgroupGrading K H σ (Additive.ofMul (h : G)) := by
  rw [twistedSubgroupGrading_ofMul]; exact Submodule.subset_span rfl

theorem mem_twistedSubgroupGrading_ofMul_iff (h : H) (x : twistedMonoidAlgebra K H σ) :
    x ∈ twistedSubgroupGrading K H σ (Additive.ofMul (h : G)) ↔
      ∃ c : K, c • (of h : twistedMonoidAlgebra K H σ) = x := by
  rw [twistedSubgroupGrading_ofMul, Submodule.mem_span_singleton]

noncomputable instance instGradedMonoidTwistedSubgroupGrading :
    SetLike.GradedMonoid (twistedSubgroupGrading K H σ) where
  one_mem := by
    rw [show (0 : Additive G) = Additive.ofMul ((1 : H) : G) from rfl, ← of_one (α := σ)]
    exact of_mem_twistedSubgroupGrading K H σ 1
  mul_mem i j x y hx hy := by
    by_cases hi : Additive.toMul i ∈ H
    · by_cases hj : Additive.toMul j ∈ H
      · let hi' : H := ⟨Additive.toMul i, hi⟩; let hj' : H := ⟨Additive.toMul j, hj⟩
        obtain ⟨c, rfl⟩ := (mem_twistedSubgroupGrading_ofMul_iff K H σ hi' x).mp hx
        obtain ⟨d, rfl⟩ := (mem_twistedSubgroupGrading_ofMul_iff K H σ hj' y).mp hy
        exact (mem_twistedSubgroupGrading_ofMul_iff K H σ (hi' * hj') _).mpr
          ⟨c * d * (σ hi' hj' : K), by rw [smul_mul_smul_comm, of_mul_of, smul_smul]⟩
      · rw [twistedSubgroupGrading_eq_bot_of_notMem K H σ hj, Submodule.mem_bot] at hy
        rw [hy, mul_zero]; exact zero_mem _
    · rw [twistedSubgroupGrading_eq_bot_of_notMem K H σ hi, Submodule.mem_bot] at hx
      rw [hx, zero_mul]; exact zero_mem _

noncomputable instance instDecompositionTwistedSubgroupGrading [DecidableEq G] :
    DirectSum.Decomposition (twistedSubgroupGrading K H σ) where
  decompose' x := ((basis K H σ).repr x).sum fun h c ↦
    DirectSum.of (fun g ↦ twistedSubgroupGrading K H σ g) (Additive.ofMul (h : G))
      ⟨c • of h, Submodule.smul_mem _ c (of_mem_twistedSubgroupGrading K H σ h)⟩
  left_inv x := by
    rw [map_finsuppSum]
    have hlin := (basis K H σ).linearCombination_repr x
    rw [Finsupp.linearCombination_apply] at hlin
    exact (Finsupp.sum_congr fun _ _ ↦ by simp).trans hlin
  right_inv y := by
    have hterm0 : ∀ h : H, DirectSum.of (fun g ↦ twistedSubgroupGrading K H σ g)
        (Additive.ofMul (h : G)) ⟨(0 : K) • of h,
          Submodule.smul_mem _ 0 (of_mem_twistedSubgroupGrading K H σ h)⟩ = 0 := fun h ↦ by
      rw [show (⟨(0 : K) • of h, _⟩ : twistedSubgroupGrading K H σ (Additive.ofMul (h : G))) = 0
        from Subtype.ext (zero_smul _ _), map_zero]
    induction y using DirectSum.induction_on with
    | zero => simp
    | of g z =>
      by_cases hg : Additive.toMul g ∈ H
      · let h : H := ⟨Additive.toMul g, hg⟩; rcases z with ⟨x, hx⟩
        obtain ⟨c, rfl⟩ := (mem_twistedSubgroupGrading_ofMul_iff K H σ h x).mp hx
        have hrepr : (basis K H σ).repr (c • of h) = Finsupp.single h c := by
          rw [← basis_apply K H σ h, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
            smul_eq_mul, mul_one]
        simp only [DirectSum.coeAddMonoidHom_of, hrepr]
        rw [Finsupp.sum_single_index (hterm0 h)]; rfl
      · have hz0 : z = 0 := Subtype.ext <| (Submodule.mem_bot K).mp <|
          twistedSubgroupGrading_eq_bot_of_notMem K H σ hg ▸ z.property
        subst hz0; simp
    | add _ _ hy₁ hy₂ =>
      simp only [map_add]
      rw [Finsupp.sum_add_index' hterm0 fun _ c₁ c₂ ↦ by
        rw [← map_add]; congr 1; exact Subtype.ext (add_smul c₁ c₂ _)]
      exact congrArg₂ (· + ·) hy₁ hy₂

noncomputable instance instGradedAlgebraTwistedSubgroupGrading [DecidableEq G] :
    GradedAlgebra (twistedSubgroupGrading K H σ) := {}
end TwistedGrading

/-- An internal `Additive G`-grading `𝒜` on a `K`-algebra `A` makes `A` a **graded division
algebra** if `A` is nontrivial and every nonzero homogeneous element is a unit in `A`. -/
def IsGradedDivision {K G A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (𝒜 : Additive G → Submodule K A) : Prop :=
  Nontrivial A ∧ ∀ g (x : A), x ∈ 𝒜 g → x ≠ 0 → IsUnit x

theorem isGradedDivision_iff {K G A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (𝒜 : Additive G → Submodule K A) :
    IsGradedDivision 𝒜 ↔ Nontrivial A ∧ ∀ g (x : A), x ∈ 𝒜 g → x ≠ 0 → IsUnit x := Iff.rfl

namespace IsGradedDivision
variable {K G A : Type*}

section Basic
variable [CommSemiring K] [Semiring A] [Algebra K A] {𝒜 : Additive G → Submodule K A}

theorem nontrivial (hdiv : IsGradedDivision 𝒜) : Nontrivial A := hdiv.1

theorem isUnit_of_mem_ne_zero (hdiv : IsGradedDivision 𝒜) {g : Additive G} {x : A}
    (hx : x ∈ 𝒜 g) (hne : x ≠ 0) : IsUnit x := hdiv.2 g x hx hne

/-- `IsGradedDivision` is invariant under graded `K`-algebra equivalences. -/
theorem congr {B : Type*} [DecidableEq G] [Group G] [Semiring B] [Algebra K B]
    {ℬ : Additive G → Submodule K B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (e : 𝒜 ≃ₐᵍ[K] ℬ) : IsGradedDivision 𝒜 ↔ IsGradedDivision ℬ := by
  refine ⟨fun hdiv ↦ ?_, fun hdiv ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hdiv.nontrivial
    refine ⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩, fun g z hz hne ↦ ?_⟩
    have hx : e.symm z ∈ 𝒜 g :=
      e.toAlgEquiv.symm_map_mem_of_graded 𝒜 ℬ (fun _ _ h ↦ e.map_mem h) hz
    simpa using (hdiv.isUnit_of_mem_ne_zero hx fun h0 ↦ hne (by
      have := congrArg e h0; rwa [e.apply_symm_apply, map_zero] at this)).map e.toAlgHom
  · obtain ⟨x, y, hxy⟩ := hdiv.nontrivial
    exact ⟨⟨e.symm x, e.symm y, fun h ↦ hxy (e.symm.injective h)⟩, fun _ _ hz hne ↦ by
      simpa using (hdiv.isUnit_of_mem_ne_zero (e.map_mem hz) fun h0 ↦
        hne (e.injective (by simpa using h0))).map e.symm.toAlgHom⟩
end Basic

section GroupGraded
variable [DecidableEq G] [Group G] [CommSemiring K] [Ring A] [Algebra K A]
  (𝒜 : Additive G → Submodule K A) [GradedAlgebra 𝒜]

/-- The support `{g : G | 𝒜 (Additive.ofMul g) ≠ ⊥}` of a graded division algebra, forming a
subgroup of `G`. -/
def supportSubgroup (hdiv : IsGradedDivision 𝒜) : Subgroup G where
  carrier := {g : G | 𝒜 (Additive.ofMul g) ≠ ⊥}
  one_mem' := by
    have := hdiv.nontrivial
    exact (Submodule.ne_bot_iff _).mpr ⟨1, SetLike.one_mem_graded 𝒜, one_ne_zero⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hg
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hh
    exact (Submodule.ne_bot_iff _).mpr ⟨x * y, SetLike.mul_mem_graded hx hy,
      fun h0 ↦ hy0 ((hdiv.isUnit_of_mem_ne_zero hx hx0).mul_right_eq_zero.mp h0)⟩
  inv_mem' {g} hg := by
    have := hdiv.nontrivial
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hg
    obtain ⟨u, rfl⟩ := hdiv.isUnit_of_mem_ne_zero hx hx0
    exact (Submodule.ne_bot_iff _).mpr ⟨(u⁻¹ : Aˣ), u.val_inv_mem_graded hx, u⁻¹.ne_zero⟩

@[simp] theorem mem_supportSubgroup_iff (hdiv : IsGradedDivision 𝒜) {g : G} :
    g ∈ hdiv.supportSubgroup 𝒜 ↔ 𝒜 (Additive.ofMul g) ≠ ⊥ := Iff.rfl

/-- The support subgroup coincides with `TauCeti.homogeneousUnitDegrees 𝒜`. -/
theorem mem_supportSubgroup_iff_mem_homogeneousUnitDegrees (hdiv : IsGradedDivision 𝒜) {g : G} :
    g ∈ hdiv.supportSubgroup 𝒜 ↔ Additive.ofMul g ∈ TauCeti.homogeneousUnitDegrees 𝒜 := by
  have := hdiv.nontrivial
  rw [mem_supportSubgroup_iff, TauCeti.mem_homogeneousUnitDegrees_iff, Submodule.ne_bot_iff]
  exact ⟨fun ⟨_, hx, hx0⟩ ↦ let ⟨u, hu⟩ := hdiv.isUnit_of_mem_ne_zero hx hx0; ⟨u, hu ▸ hx⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, hu, u.ne_zero⟩⟩

/-- Every homogeneous left ideal of a graded division algebra is `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_isHomogeneous_ideal (hdiv : IsGradedDivision 𝒜)
    {I : Ideal A} (hI : I.IsHomogeneous 𝒜) : I = ⊥ ∨ I = ⊤ := by
  classical
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have hsupp : (DirectSum.decompose 𝒜 x).support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hsum := DirectSum.sum_support_decompose 𝒜 x; rw [h, Finset.sum_empty] at hsum
      exact hx0 hsum.symm
    obtain ⟨g, hg⟩ := hsupp
    obtain ⟨u, hu⟩ := hdiv.isUnit_of_mem_ne_zero (SetLike.coe_mem _)
      fun h0 ↦ (DFinsupp.mem_support_iff.mp hg) (Subtype.ext h0)
    have h1 : (1 : A) ∈ I := by rw [← u.inv_mul, hu]; exact I.mul_mem_left (u⁻¹ : Aˣ) (hI g hxI)
    exact Ideal.eq_top_of_isUnit_mem I h1 isUnit_one

/-- Left multiplication by a homogeneous unit `u ∈ 𝒜 g` gives `𝒜 0 ≃ₗ[K] 𝒜 g`. -/
def linearEquivGradeZeroOfUnit {g : Additive G} (u : Aˣ) (hu : (u : A) ∈ 𝒜 g) :
    𝒜 0 ≃ₗ[K] 𝒜 g where
  toFun x := ⟨(u : A) * x, by simpa only [add_zero] using SetLike.mul_mem_graded hu x.property⟩
  invFun y := ⟨((u⁻¹ : Aˣ) : A) * y, by
    simpa only [neg_add_cancel] using SetLike.mul_mem_graded (u.val_inv_mem_graded hu) y.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c x := Subtype.ext (mul_smul_comm c (u : A) (x : A))
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
end GroupGraded

section FieldGradedDivision
open TauCeti (twistedMonoidAlgebra IsFactorSet)
open TauCeti.TwistedMonoidAlgebra (of lift lift_of basis)

variable [DecidableEq G] [Group G] [Field K] [Ring A] [Algebra K A]
  (𝒜 : Additive G → Submodule K A) [GradedAlgebra 𝒜]

/-- Every nonzero homogeneous component of a graded division algebra over `K` has the same
`K`-dimension as `𝒜 0`. -/
theorem finrank_eq_finrank_zero_of_ne_bot (hdiv : IsGradedDivision 𝒜) {g : Additive G}
    (hg : 𝒜 g ≠ ⊥) : Module.finrank K (𝒜 g) = Module.finrank K (𝒜 0) := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hg
  obtain ⟨u, rfl⟩ := hdiv.isUnit_of_mem_ne_zero hx hx0
  exact (linearEquivGradeZeroOfUnit 𝒜 u hx).finrank_eq.symm

/-- If `Module.finrank K (𝒜 0) = 1`, then every homogeneous component has dimension at most `1`. -/
theorem finrank_le_one_of_finrank_zero_eq_one (hdiv : IsGradedDivision 𝒜)
    (h0 : Module.finrank K (𝒜 0) = 1) (g : Additive G) : Module.finrank K (𝒜 g) ≤ 1 := by
  by_cases hg : 𝒜 g = ⊥
  · rw [hg, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_eq_finrank_zero_of_ne_bot 𝒜 hdiv hg, h0]

private theorem exists_unique_smul_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    (h1 : Module.finrank K V = 1) {v : V} (hv : v ≠ 0) (w : V) : ∃! c : K, c • v = w := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span K ({v} : Set V) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, h1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : w ∈ _)
  exact ⟨c, hc, fun c' hc' ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul, hc', hc, sub_self])).resolve_right hv)⟩

/-- Given a graded division `K`-algebra `A` with `Module.finrank K (𝒜 0) = 1` and a normalized
family `u : H → A` (`u 1 = 1`) of nonzero homogeneous elements on `H := supportSubgroup 𝒜`,
there exists a normalized factor set `σ : H → H → Kˣ` and a graded equivalence
`𝒜 ≃ₐᵍ[K] twistedSubgroupGrading K H σ` sending `u g` to `TwistedMonoidAlgebra.of g`. -/
theorem exists_twistedGradedAlgEquiv_of_family (hdiv : IsGradedDivision 𝒜)
    (h0 : Module.finrank K (𝒜 0) = 1) (u : hdiv.supportSubgroup 𝒜 → A)
    (hu1 : u 1 = 1) (humem : ∀ g : hdiv.supportSubgroup 𝒜, u g ∈ 𝒜 (Additive.ofMul (g : G)))
    (hune : ∀ g : hdiv.supportSubgroup 𝒜, u g ≠ 0) :
    ∃ (σ : hdiv.supportSubgroup 𝒜 → hdiv.supportSubgroup 𝒜 → Kˣ) (_ : IsFactorSet σ)
      (e : 𝒜 ≃ₐᵍ[K] twistedSubgroupGrading K (hdiv.supportSubgroup 𝒜) σ),
      ∀ g : hdiv.supportSubgroup 𝒜, e (u g) = of g := by
  let H := hdiv.supportSubgroup 𝒜
  have hfin1 : ∀ g : H, Module.finrank K (𝒜 (Additive.ofMul (g : G))) = 1 :=
    fun g ↦ by rw [finrank_eq_finrank_zero_of_ne_bot 𝒜 hdiv g.property, h0]
  have hscalar : ∀ g h : H, ∃ c : Kˣ, (c : K) • u (g * h) = u g * u h := fun g h ↦ by
    have hmul_ne : u g * u h ≠ 0 := fun hz ↦
      hune h ((hdiv.isUnit_of_mem_ne_zero (humem g) (hune g)).mul_right_eq_zero.mp hz)
    obtain ⟨c, hc, _⟩ := exists_unique_smul_of_finrank_eq_one (hfin1 (g * h))
      (v := ⟨u (g * h), humem (g * h)⟩) (fun hz ↦ hune (g * h) (congrArg Subtype.val hz))
      ⟨u g * u h, SetLike.mul_mem_graded (humem g) (humem h)⟩
    have hc' : c • u (g * h) = u g * u h := congrArg Subtype.val hc
    exact ⟨Units.mk0 c fun hcz ↦ hmul_ne (by simpa [hcz] using hc'.symm), hc'⟩
  let σ : H → H → Kˣ := fun g h ↦ (hscalar g h).choose
  have hσ_mul : ∀ g h : H, u g * u h = (σ g h : K) • u (g * h) :=
    fun g h ↦ (hscalar g h).choose_spec.symm
  have hfs : IsFactorSet σ :=
    { cocycle := fun g h j ↦ by
        have hL : (u g * u h) * u j = ((σ (g * h) j * σ g h : Kˣ) : K) • u (g * h * j) := by
          rw [hσ_mul g h, smul_mul_assoc, hσ_mul (g * h) j, smul_smul,
            Units.val_mul, mul_comm (σ (g * h) j : K)]
        have hR : u g * (u h * u j) = ((σ h j * σ g (h * j) : Kˣ) : K) • u (g * h * j) := by
          rw [hσ_mul h j, mul_smul_comm, hσ_mul g (h * j), smul_smul, mul_assoc, Units.val_mul]
        exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp (by
          rw [sub_smul, ← hL, mul_assoc, ← hR, sub_self])).resolve_right (hune _)))
      one_left := fun g ↦ by
        have h := hσ_mul 1 g; rw [hu1, one_mul, one_mul] at h
        have hsub : ((1 : K) - (σ 1 g : K)) • u g = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
        exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hune g))).symm }
  let φ : twistedMonoidAlgebra K H σ →ₐ[K] A := lift (α := σ) u hu1 hσ_mul
  have hφ_of : ∀ g : H, φ (of g) = u g := lift_of (α := σ) u hu1 hσ_mul
  have hφ_mem : ∀ ⦃i : Additive G⦄ ⦃x : twistedMonoidAlgebra K H σ⦄,
      x ∈ twistedSubgroupGrading K H σ i → φ x ∈ 𝒜 i := fun i x hx ↦ by
    by_cases hi : Additive.toMul i ∈ H
    · obtain ⟨c, rfl⟩ := (mem_twistedSubgroupGrading_ofMul_iff K H σ ⟨_, hi⟩ x).mp hx
      rw [map_smul, hφ_of]; exact Submodule.smul_mem _ c (humem ⟨_, hi⟩)
    · rw [twistedSubgroupGrading_eq_bot_of_notMem K H σ hi, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact zero_mem _
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun y hy ↦ by
    classical
    let b := basis K H σ
    have hlin := b.linearCombination_repr y; rw [Finsupp.linearCombination_apply] at hlin
    have hdecomp : y = (b.repr y).sum fun g c ↦ c • of g :=
      ((Finsupp.sum_congr fun _ _ ↦ by simp [b]).trans hlin).symm
    have hsum : (b.repr y).sum (fun g c ↦ c • u g) = 0 := by
      have h1 := congrArg φ hdecomp; rw [hy, map_finsuppSum] at h1
      simpa only [map_smul, hφ_of] using h1.symm
    suffices hcoeff : ∀ g : H, b.repr y g = 0 by
      have hr : b.repr y = 0 := Finsupp.ext hcoeff; rw [hdecomp, hr, Finsupp.sum_zero_index]
    intro g
    by_cases hg : g ∈ (b.repr y).support
    · have hproj := congrArg (proj 𝒜 (Additive.ofMul (g : G))) hsum
      rw [map_zero, Finsupp.sum, map_sum, Finset.sum_eq_single g (fun h _ hne ↦
          TauCeti.GradedAlgebra.proj_of_mem_ne (Submodule.smul_mem _ _ (humem h))
            fun heq ↦ hne (Subtype.ext (Additive.ofMul.injective heq)))
        (fun hnot ↦ absurd hg hnot),
        TauCeti.GradedAlgebra.proj_of_mem_same (Submodule.smul_mem _ _ (humem g))] at hproj
      exact (smul_eq_zero.mp hproj).resolve_right (hune g)
    · exact Finsupp.notMem_support_iff.mp hg
  have hφ_surj : Function.Surjective φ := fun a ↦ by
    classical
    suffices hhom : ∀ (g : Additive G) (z : A), z ∈ 𝒜 g → ∃ y, φ y = z by
      rw [← DirectSum.sum_support_decompose 𝒜 a]
      choose f hf using fun g ↦ hhom g (DirectSum.decompose 𝒜 a g : A) (SetLike.coe_mem _)
      exact ⟨∑ g ∈ (DirectSum.decompose 𝒜 a).support, f g,
        by rw [map_sum]; exact Finset.sum_congr rfl fun g _ ↦ hf g⟩
    intro g z hz
    by_cases hz0 : z = 0
    · exact ⟨0, by rw [map_zero, hz0]⟩
    · have hg : Additive.toMul g ∈ H := fun hbot ↦ by
        rw [show 𝒜 g = ⊥ from hbot, Submodule.mem_bot] at hz; exact hz0 hz
      let h : H := ⟨Additive.toMul g, hg⟩
      obtain ⟨c, hc, _⟩ := exists_unique_smul_of_finrank_eq_one (hfin1 h)
        (v := ⟨u h, humem h⟩) (fun h0 ↦ hune h (congrArg Subtype.val h0)) ⟨z, hz⟩
      exact ⟨c • of h, by rw [map_smul, hφ_of]; exact congrArg Subtype.val hc⟩
  let φg : twistedSubgroupGrading K H σ →ₐᵍ[K] 𝒜 :=
    { toAlgHom := φ, map_mem := fun hx ↦ hφ_mem hx }
  have hbij : Function.Bijective φg := ⟨fun _ _ h ↦ hφ_inj h, hφ_surj⟩
  refine ⟨σ, hfs, (GradedAlgEquiv.ofBijective φg hbij).symm, fun g ↦ ?_⟩
  change (GradedAlgEquiv.ofBijective φg hbij).symm (u g) = of g
  rw [← hφ_of g]; exact GradedAlgEquiv.ofBijective_symm_apply_apply φg hbij _

/-- Existential version: any graded division `K`-algebra with `Module.finrank K (𝒜 0) = 1` is
graded-isomorphic to a twisted group algebra on `supportSubgroup 𝒜`. -/
theorem exists_twistedGradedAlgEquiv (hdiv : IsGradedDivision 𝒜)
    (h0 : Module.finrank K (𝒜 0) = 1) :
    ∃ (σ : hdiv.supportSubgroup 𝒜 → hdiv.supportSubgroup 𝒜 → Kˣ) (_ : IsFactorSet σ),
      Nonempty (𝒜 ≃ₐᵍ[K] twistedSubgroupGrading K (hdiv.supportSubgroup 𝒜) σ) := by
  classical
  have := hdiv.nontrivial
  let H := hdiv.supportSubgroup 𝒜
  have hpick : ∀ g : H, ∃ x : A, x ∈ 𝒜 (Additive.ofMul (g : G)) ∧ x ≠ 0 :=
    fun g ↦ (Submodule.ne_bot_iff _).mp g.property
  let u : H → A := fun g ↦ if g = 1 then 1 else (hpick g).choose
  obtain ⟨σ, hfs, e, _⟩ := exists_twistedGradedAlgEquiv_of_family 𝒜 hdiv h0 u
    (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    (fun g ↦ by by_cases hg : g = 1; · subst hg; simpa [u] using SetLike.one_mem_graded 𝒜
                · simpa [u, hg] using (hpick g).choose_spec.1)
    (fun g ↦ by by_cases hg : g = 1; · subst hg; simp [u]
                · simpa [u, hg] using (hpick g).choose_spec.2)
  exact ⟨σ, hfs, ⟨e⟩⟩
end FieldGradedDivision

section FreeGradedModule
variable {M : Type*} [DecidableEq G] [Group G] [Field K] [Ring A] [Algebra K A]
  (𝒜 : Additive G → Submodule K A) [GradedAlgebra 𝒜]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
  (ℳ : Additive G → Submodule K M)

omit [IsScalarTower K A M] in
/-- One-step homogeneous extension of an `A`-linearly independent homogeneous family over a graded
division algebra `A`. -/
theorem linearIndependent_snoc_of_not_mem_span (hdiv : IsGradedDivision 𝒜)
    (hM : DirectSum.IsInternal ℳ)
    (hsmul : ∀ (g h : Additive G) (a : A) (m : M), a ∈ 𝒜 g → m ∈ ℳ h → a • m ∈ ℳ (g + h))
    {r : ℕ} {v : Fin r → M} {deg : Fin r → Additive G}
    (hvdeg : ∀ i, v i ∈ ℳ (deg i)) (hvli : LinearIndependent A v)
    {g : Additive G} {m : M} (hm : m ∈ ℳ g) (hmnot : m ∉ Submodule.span A (Set.range v)) :
    LinearIndependent A (Fin.snoc v m) := by
  classical
  let _ : DirectSum.Decomposition ℳ := hM.chooseDecomposition
  let projM (t : Additive G) : M →ₗ[K] M :=
    (ℳ t).subtype.comp ((DirectSum.component K (Additive G) (fun j ↦ ℳ j) t).comp
      (DirectSum.decomposeLinearEquiv ℳ).toLinearMap)
  have hproj_ne : ∀ {s t : Additive G} {x : M}, x ∈ ℳ s → s ≠ t → projM t x = 0 :=
    fun hx hne ↦ by
      change (DirectSum.decompose ℳ _ _ : M) = 0
      rw [DirectSum.decompose_of_mem_ne ℳ hx hne]
  have hproj_smul : ∀ (a : A) (d t : Additive G) (x : M), x ∈ ℳ d →
      projM t (a • x) = (DirectSum.decompose 𝒜 a (t - d) : A) • x := fun a d t x hx ↦ by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
    rw [Finset.sum_smul, map_sum]
    by_cases hmem : t - d ∈ (DirectSum.decompose 𝒜 a).support
    · rw [Finset.sum_eq_single (t - d)
        (fun j _ hj ↦ hproj_ne (hsmul j d _ _ (SetLike.coe_mem _) hx)
          fun heq ↦ hj (eq_sub_of_add_eq heq)) (fun hnot ↦ absurd hmem hnot)]
      exact DirectSum.decompose_of_mem_same ℳ
        (by simpa using hsmul (t - d) d _ _ (SetLike.coe_mem _) hx)
    · rw [Finset.sum_eq_zero fun j hj ↦ hproj_ne (hsmul j d _ _ (SetLike.coe_mem _) hx)
        fun heq ↦ hmem (eq_sub_of_add_eq heq ▸ hj), DFinsupp.notMem_support_iff.mp hmem]; simp
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_castSucc] at hc; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last r) = 0 := by
    by_contra hne
    have hsupp : (DirectSum.decompose 𝒜 (c (Fin.last r))).support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hsum := DirectSum.sum_support_decompose 𝒜 (c (Fin.last r))
      rw [h, Finset.sum_empty] at hsum; exact hne hsum.symm
    obtain ⟨k, hk⟩ := hsupp
    obtain ⟨u, hu⟩ := hdiv.isUnit_of_mem_ne_zero (SetLike.coe_mem _)
      fun h0 ↦ (DFinsupp.mem_support_iff.mp hk) (Subtype.ext h0)
    have hproj := congrArg (projM (k + g)) hc
    rw [map_add, map_sum, map_zero, hproj_smul _ g (k + g) m hm, add_sub_cancel_right] at hproj
    simp_rw [fun i : Fin r ↦ hproj_smul (c i.castSucc) (deg i) (k + g) (v i) (hvdeg i)] at hproj
    have hm_eq : (u : A) • m =
        -∑ i : Fin r, (DirectSum.decompose 𝒜 (c i.castSucc) (k + g - deg i) : A) • v i := by
      rw [hu]; exact eq_neg_of_add_eq_zero_right hproj
    apply hmnot
    rw [show m = ((u⁻¹ : Aˣ) : A) • ((u : A) • m) by simp [smul_smul], hm_eq, smul_neg,
      Finset.smul_sum]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ by
      rw [smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [hlast, zero_smul, add_zero] at hc
  exact Fin.lastCases hlast ((Fintype.linearIndependent_iff.mp hvli) (fun i ↦ c i.castSucc) hc)

/-- Every finite homogeneous `A`-linearly independent family in a finite-dimensional graded left
module over a graded division algebra extends to a homogeneous `A`-basis of `M`. -/
theorem extend_homogeneous_basis (hdiv : IsGradedDivision 𝒜) [FiniteDimensional K M]
    (hM : DirectSum.IsInternal ℳ)
    (hsmul : ∀ (g h : Additive G) (a : A) (m : M), a ∈ 𝒜 g → m ∈ ℳ h → a • m ∈ ℳ (g + h))
    {k : ℕ} (v : Fin k → M) (hv : ∀ i, ∃ g, v i ∈ ℳ g) (hvli : LinearIndependent A v) :
    ∃ (r : ℕ) (w : Fin (k + r) → M),
      (∀ i : Fin k, w (Fin.castAdd r i) = v i) ∧ (∀ i, ∃ g, w i ∈ ℳ g) ∧
      LinearIndependent A w ∧ Submodule.span A (Set.range w) = ⊤ := by
  classical
  let _ : DirectSum.Decomposition ℳ := hM.chooseDecomposition
  suffices ∀ (n : ℕ) {k : ℕ} (v : Fin k → M),
      Module.finrank K M - Module.finrank K ((Submodule.span A (Set.range v)).restrictScalars K) ≤
        n → (∀ i, ∃ g, v i ∈ ℳ g) → LinearIndependent A v →
      ∃ (r : ℕ) (w : Fin (k + r) → M),
        (∀ i : Fin k, w (Fin.castAdd r i) = v i) ∧ (∀ i, ∃ g, w i ∈ ℳ g) ∧
        LinearIndependent A w ∧ Submodule.span A (Set.range w) = ⊤ from this _ v le_rfl hv hvli
  intro n
  induction n with
  | zero =>
    intro k v hle hv hvli
    have htopK : (Submodule.span A (Set.range v)).restrictScalars K = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hle)))
    exact ⟨0, v, fun _ ↦ rfl, hv, hvli, eq_top_iff.mpr fun x _ ↦
      (htopK ▸ Submodule.mem_top : x ∈ (Submodule.span A _).restrictScalars K)⟩
  | succ n ih =>
    intro k v hle hv hvli
    by_cases htop : Submodule.span A (Set.range v) = ⊤
    · exact ⟨0, v, fun _ ↦ rfl, hv, hvli, htop⟩
    · have hex : ∃ (g : Additive G) (m : M), m ∈ ℳ g ∧ m ∉ Submodule.span A (Set.range v) := by
        by_contra hnone; push Not at hnone
        exact htop (eq_top_iff.mpr fun x _ ↦ by
          rw [← DirectSum.sum_support_decompose ℳ x]
          exact Submodule.sum_mem _ fun g _ ↦ hnone g _ (SetLike.coe_mem _))
      obtain ⟨g, m, hm, hmnot⟩ := hex
      choose deg hdeg using hv
      let v' : Fin (k + 1) → M := Fin.snoc v m
      have hlt : (Submodule.span A (Set.range v)).restrictScalars K <
          (Submodule.span A (Set.range v')).restrictScalars K :=
        lt_of_le_of_ne (fun _ hx ↦ Submodule.span_mono (by
          rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp [v']⟩) hx) fun heq ↦ by
            have hm' : m ∈ (Submodule.span A (Set.range v')).restrictScalars K :=
              Submodule.subset_span ⟨Fin.last k, by simp [v']⟩
            rw [← heq] at hm'; exact hmnot hm'
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := Submodule.finrank_le ((Submodule.span A (Set.range v')).restrictScalars K)
      obtain ⟨r, w, hw_ext, hw_hom, hw_li, hw_top⟩ := ih v' (by omega)
        (Fin.lastCases ⟨g, by simpa [v'] using hm⟩ fun j ↦ ⟨deg j, by simpa [v'] using hdeg j⟩)
        (linearIndependent_snoc_of_not_mem_span 𝒜 ℳ hdiv hM hsmul hdeg hvli hm hmnot)
      let eFin : Fin (k + (r + 1)) ≃ Fin ((k + 1) + r) := finCongr (by omega)
      refine ⟨r + 1, w ∘ eFin, fun i ↦ ?_, fun i ↦ hw_hom (eFin i),
        hw_li.comp eFin eFin.injective, ?_⟩
      · have hidx : eFin (Fin.castAdd (r + 1) i) = Fin.castAdd r i.castSucc := by ext; simp [eFin]
        simp only [Function.comp_apply, hidx, hw_ext, v', Fin.snoc_castSucc]
      · rw [Set.range_comp, eFin.range_eq_univ, Set.image_univ]; exact hw_top

/-- **Free graded module basis theorem.** Every finite-dimensional graded left module `M` over a
graded division algebra `A` admits a finite homogeneous `A`-basis. -/
theorem exists_homogeneous_basis (hdiv : IsGradedDivision 𝒜) [FiniteDimensional K M]
    (hM : DirectSum.IsInternal ℳ)
    (hsmul : ∀ (g h : Additive G) (a : A) (m : M), a ∈ 𝒜 g → m ∈ ℳ h → a • m ∈ ℳ (g + h)) :
    ∃ (r : ℕ) (v : Fin r → M),
      (∀ i, ∃ g, v i ∈ ℳ g) ∧ LinearIndependent A v ∧ Submodule.span A (Set.range v) = ⊤ := by
  obtain ⟨r, w, _, hw_hom, hw_li, hw_top⟩ :=
    extend_homogeneous_basis 𝒜 ℳ hdiv hM hsmul (k := 0) Fin.elim0
      (fun i ↦ i.elim0) linearIndependent_empty_type
  let eFin : Fin r ≃ Fin (0 + r) := finCongr (zero_add r).symm
  exact ⟨r, w ∘ eFin, fun i ↦ hw_hom (eFin i), hw_li.comp eFin eFin.injective,
    by rw [Set.range_comp, eFin.range_eq_univ, Set.image_univ]; exact hw_top⟩

/-- Dimension formula: if `M` has an `A`-basis of size `r`, then
`Module.finrank K M = Module.finrank K A * r`. -/
theorem finrank_eq_mul_of_homogeneous_basis [FiniteDimensional K M] {r : ℕ} {v : Fin r → M}
    (hli : LinearIndependent A v) (hspan : Submodule.span A (Set.range v) = ⊤) :
    Module.finrank K M = Module.finrank K A * r := by
  let b : Module.Basis (Fin r) A M := Module.Basis.mk hli (le_of_eq hspan.symm)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Subsingleton M := subsingleton_iff.mpr fun x y ↦ by
      have hbot : (⊤ : Submodule A M) = ⊥ := by
        rw [← hspan, Set.range_eq_empty, Submodule.span_empty]
      rw [(Submodule.mem_bot A).mp (hbot ▸ Submodule.mem_top : x ∈ ⊥),
        (Submodule.mem_bot A).mp (hbot ▸ Submodule.mem_top : y ∈ ⊥)]
    rw [mul_zero, Module.finrank_zero_of_subsingleton]
  · let fA : A →ₗ[K] M :=
      { toFun := fun a ↦ a • v ⟨0, hr⟩, map_add' := fun a₁ a₂ ↦ add_smul a₁ a₂ _,
        map_smul' := fun _ _ ↦ by simp [smul_assoc] }
    have hinj : Function.Injective fA := fun a₁ a₂ ha ↦ sub_eq_zero.mp <| by
      have h0 : (a₁ - a₂) • v ⟨0, hr⟩ = 0 := by rw [sub_smul, sub_eq_zero]; exact ha
      simpa using (Fintype.linearIndependent_iff.mp hli)
        (fun i ↦ if i = ⟨0, hr⟩ then a₁ - a₂ else 0) (by simpa using h0) ⟨0, hr⟩
    have : FiniteDimensional K A := Module.Finite.of_injective fA hinj
    rw [(b.equivFun.restrictScalars K).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Combined free-rank theorem for finite-dimensional graded left modules over a graded division
algebra `A`. -/
theorem exists_free_rank_of_gradedModule (hdiv : IsGradedDivision 𝒜) [FiniteDimensional K M]
    (hM : DirectSum.IsInternal ℳ)
    (hsmul : ∀ (g h : Additive G) (a : A) (m : M), a ∈ 𝒜 g → m ∈ ℳ h → a • m ∈ ℳ (g + h)) :
    Module.Free A M ∧
      ∃ (r : ℕ) (v : Fin r → M), (∀ i, ∃ g, v i ∈ ℳ g) ∧ LinearIndependent A v ∧
        Submodule.span A (Set.range v) = ⊤ ∧ Module.finrank K M = Module.finrank K A * r := by
  obtain ⟨r, v, hv_hom, hv_li, hv_top⟩ := exists_homogeneous_basis 𝒜 ℳ hdiv hM hsmul
  exact ⟨Module.Free.of_basis (Module.Basis.mk hv_li (le_of_eq hv_top.symm)),
    r, v, hv_hom, hv_li, hv_top, finrank_eq_mul_of_homogeneous_basis hv_li hv_top⟩
end FreeGradedModule

end IsGradedDivision

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section RatProdWitness

local notation "z2₁" => (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))

/-- Diagonal / anti-diagonal `ZMod 2`-grading on `ℚ × ℚ`, placing `ℚ ∙ (1, 1)` in degree `0` and
`ℚ ∙ (1, -1)` in degree `1`. -/
def ratProdDiagGrading (g : Additive (Multiplicative (ZMod 2))) : Submodule ℚ (ℚ × ℚ) :=
  if Additive.toMul g = Multiplicative.ofAdd (0 : ZMod 2) then
    Submodule.span ℚ {((1 : ℚ), (1 : ℚ))}
  else Submodule.span ℚ {((1 : ℚ), (-1 : ℚ))}

theorem mem_ratProdDiagGrading_zero {p : ℚ × ℚ} : p ∈ ratProdDiagGrading 0 ↔ p.1 = p.2 := by
  change p ∈ Submodule.span ℚ {((1 : ℚ), (1 : ℚ))} ↔ p.1 = p.2
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, ha⟩ ↦ by cases ha; simp, fun h ↦ ⟨p.1, Prod.ext (by simp) (by simp [h])⟩⟩

theorem mem_ratProdDiagGrading_one {p : ℚ × ℚ} : p ∈ ratProdDiagGrading z2₁ ↔ p.1 = -p.2 := by
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd (0 : ZMod 2) := by decide
  change p ∈ (if Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (0 : ZMod 2) then _
    else Submodule.span ℚ {((1 : ℚ), (-1 : ℚ))}) ↔ p.1 = -p.2
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Submodule.mem_span_singleton]
  exact ⟨fun ⟨_, ha⟩ ↦ by cases ha; simp, fun h ↦ ⟨p.1, Prod.ext (by simp) (by simp; linarith)⟩⟩

private theorem zmod2_cases (g : Additive (Multiplicative (ZMod 2))) : g = 0 ∨ g = z2₁ :=
  ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (Multiplicative.toAdd (Additive.toMul g))).elim
    (fun h ↦ Or.inl (Additive.toMul.injective (Multiplicative.toAdd.injective h)))
    (fun h ↦ Or.inr (Additive.toMul.injective (Multiplicative.toAdd.injective h)))

instance instGradedMonoidRatProdDiagGrading : SetLike.GradedMonoid ratProdDiagGrading where
  one_mem := mem_ratProdDiagGrading_zero.mpr rfl
  mul_mem i j _ _ hx hy := by
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
    · rw [mem_ratProdDiagGrading_zero] at hx hy
      simp [add_zero, mem_ratProdDiagGrading_zero, hx, hy]
    · rw [mem_ratProdDiagGrading_zero] at hx; rw [mem_ratProdDiagGrading_one] at hy
      simp [zero_add, mem_ratProdDiagGrading_one, hx, hy]
    · rw [mem_ratProdDiagGrading_one] at hx; rw [mem_ratProdDiagGrading_zero] at hy
      simp [add_zero, mem_ratProdDiagGrading_one, hx, hy]
    · rw [mem_ratProdDiagGrading_one] at hx hy
      rw [show z2₁ + z2₁ = 0 from Additive.toMul.injective (Multiplicative.toAdd.injective
        (by decide)), mem_ratProdDiagGrading_zero]; simp [hx, hy]

/-- Additive decomposition map for `ratProdDiagGrading`. -/
def ratProdDecomposeHom :
    ℚ × ℚ →+ DirectSum (Additive (Multiplicative (ZMod 2))) fun g ↦ ratProdDiagGrading g where
  toFun p :=
    DirectSum.of (fun g ↦ ratProdDiagGrading g) 0
      ⟨((p.1 + p.2) / 2, (p.1 + p.2) / 2), mem_ratProdDiagGrading_zero.mpr rfl⟩ +
    DirectSum.of (fun g ↦ ratProdDiagGrading g) z2₁
      ⟨((p.1 - p.2) / 2, -(p.1 - p.2) / 2), mem_ratProdDiagGrading_one.mpr (by ring)⟩
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero]
    rw [show (⟨((0 + 0) / 2, (0 + 0) / 2), mem_ratProdDiagGrading_zero.mpr rfl⟩ :
        ratProdDiagGrading 0) = 0 from Subtype.ext (Prod.ext (by norm_num) (by norm_num)),
      show (⟨((0 - 0) / 2, -(0 - 0) / 2), mem_ratProdDiagGrading_one.mpr (by ring)⟩ :
        ratProdDiagGrading z2₁) = 0 from Subtype.ext (Prod.ext (by norm_num) (by norm_num)),
      map_zero, map_zero, add_zero]
  map_add' p q := by
    rw [add_add_add_comm, ← map_add, ← map_add]
    congr 1 <;> congr 1 <;> exact Subtype.ext (Prod.ext (by simp; ring) (by simp; ring))

instance instDecompositionRatProdDiagGrading : DirectSum.Decomposition ratProdDiagGrading where
  decompose' := ratProdDecomposeHom
  left_inv p := by
    simp only [ratProdDecomposeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add,
      DirectSum.coeAddMonoidHom_of]
    exact Prod.ext (by simp; ring) (by simp; ring)
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of g z =>
      simp only [ratProdDecomposeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        DirectSum.coeAddMonoidHom_of]
      rcases zmod2_cases g with rfl | rfl
      · have hz := mem_ratProdDiagGrading_zero.mp z.property
        rw [show (⟨((z.val.1 - z.val.2) / 2, -(z.val.1 - z.val.2) / 2),
            mem_ratProdDiagGrading_one.mpr (by ring)⟩ : ratProdDiagGrading z2₁) = 0 from
            Subtype.ext (Prod.ext (by simp [hz]) (by simp [hz])), map_zero, add_zero]
        exact congrArg _ (Subtype.ext (Prod.ext (by dsimp; linarith) (by dsimp; linarith)))
      · have hz := mem_ratProdDiagGrading_one.mp z.property
        rw [show (⟨((z.val.1 + z.val.2) / 2, (z.val.1 + z.val.2) / 2),
            mem_ratProdDiagGrading_zero.mpr rfl⟩ : ratProdDiagGrading 0) = 0 from
            Subtype.ext (Prod.ext (by dsimp; linarith) (by dsimp; linarith)), map_zero, zero_add]
        exact congrArg _ (Subtype.ext (Prod.ext (by dsimp; linarith) (by dsimp; linarith)))
    | add _ _ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂]

instance instGradedAlgebraRatProdDiagGrading : GradedAlgebra ratProdDiagGrading := {}

/-- Positive witness: `ℚ × ℚ` with the diagonal/anti-diagonal `ZMod 2`-grading is a graded division
algebra. -/
theorem isGradedDivision_ratProdDiagGrading : IsGradedDivision ratProdDiagGrading := by
  refine ⟨inferInstance, fun g p hp hne ↦ ?_⟩
  have hunit : p.1 ≠ 0 → p.2 ≠ 0 → IsUnit p := fun h1 h2 ↦
    isUnit_iff_exists.mpr ⟨(p.1⁻¹, p.2⁻¹),
      Prod.ext (mul_inv_cancel₀ h1) (mul_inv_cancel₀ h2),
      Prod.ext (inv_mul_cancel₀ h1) (inv_mul_cancel₀ h2)⟩
  rcases zmod2_cases g with rfl | rfl
  · have heq := mem_ratProdDiagGrading_zero.mp hp
    exact hunit (fun h0 ↦ hne (Prod.ext h0 (by simp [← heq, h0])))
      (fun h0 ↦ hne (Prod.ext (by simp [heq, h0]) h0))
  · have heq := mem_ratProdDiagGrading_one.mp hp
    exact hunit (fun h0 ↦ hne (Prod.ext h0 (by simp only [Prod.snd_zero]; linarith)))
      (fun h0 ↦ hne (Prod.ext (by simp only [Prod.fst_zero]; linarith) h0))

/-- Full support, dimension `2`, and homogeneous zero Jacobson radical for `ratProdDiagGrading`. -/
theorem ratProdDiagGrading_witness :
    isGradedDivision_ratProdDiagGrading.supportSubgroup ratProdDiagGrading = ⊤ ∧
      Module.finrank ℚ (ℚ × ℚ) = 2 ∧ Ring.jacobson (ℚ × ℚ) = ⊥ ∧
      (Ring.jacobson (ℚ × ℚ)).IsHomogeneous ratProdDiagGrading := by
  refine ⟨eq_top_iff.mpr fun g _ ↦ ?_, by simp [Module.finrank_prod], ?_,
    isHomogeneous_jacobson_of_charZero_or_finrank_lt_char ratProdDiagGrading (Or.inl inferInstance)⟩
  · rw [IsGradedDivision.mem_supportSubgroup_iff, Submodule.ne_bot_iff]
    rcases zmod2_cases (Additive.ofMul g) with h0 | h1
    · rw [h0]; exact ⟨(1, 1), mem_ratProdDiagGrading_zero.mpr rfl, by decide⟩
    · rw [h1]; exact ⟨(1, -1), mem_ratProdDiagGrading_one.mpr (by ring), by decide⟩
  · have : IsArtinianRing (ℚ × ℚ) := IsArtinianRing.of_finite ℚ (ℚ × ℚ)
    exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mp inferInstance

/-- Trivial `ZMod 2`-grading on `ℚ × ℚ`, concentrating everything in degree `0`. -/
def ratProdTrivialGrading (g : Additive (Multiplicative (ZMod 2))) : Submodule ℚ (ℚ × ℚ) :=
  if g = 0 then ⊤ else ⊥

/-- Negative witness: on `ℚ × ℚ`, the trivial `ZMod 2`-grading fails `IsGradedDivision`. -/
theorem not_isGradedDivision_ratProdTrivialGrading : ¬ IsGradedDivision ratProdTrivialGrading := by
  intro hdiv
  obtain ⟨u, hu⟩ := hdiv.isUnit_of_mem_ne_zero (g := 0) (x := ((1 : ℚ), (0 : ℚ)))
    (by simp [ratProdTrivialGrading]) (by decide)
  have hmul := congrArg Prod.snd u.mul_inv; rw [hu] at hmul; simp at hmul
end RatProdWitness

end GradedAlgebra

namespace Algebra

section CharTwoTraceWitness

/-- Characteristic-sharpness witness: over `ZMod 2`, the regular trace form on
`Matrix (Fin 2) (Fin 2) (ZMod 2)` vanishes identically (`trace (lmul M) = 2 * M.trace = 0`). -/
theorem regularTraceForm_matrix_fin2_zmod2_eq_zero (y x : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    Algebra.regularTraceForm (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) y x = 0 := by
  rw [Algebra.regularTraceForm_apply]
  let b := Matrix.stdBasis (ZMod 2) (Fin 2) (Fin 2)
  rw [LinearMap.trace_eq_matrix_trace (ZMod 2) b, Matrix.trace]
  have hdiag : ∀ p : Fin 2 × Fin 2,
      (LinearMap.toMatrix b b (Algebra.lmul (ZMod 2) _ (y * x))) p p = (y * x) p.1 p.1 := by
    intro ⟨i, j⟩; rw [LinearMap.toMatrix_apply]
    change b.repr ((y * x) * b (i, j)) (i, j) = (y * x) i i
    rw [show (y * x) * b (i, j) = (y * x) * Matrix.single i j (1 : ZMod 2) by
      rw [Matrix.stdBasis_eq_single]]
    simp [b, Matrix.stdBasis, Matrix.mul_apply, Matrix.single]
  simp only [Matrix.diag_apply, hdiag, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [h2, h2, add_zero]

/-- `1` is not in the Jacobson radical of `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem one_not_mem_jacobson_matrix_fin2_zmod2 :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∉
      Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 2)) := fun h ↦
  (Ring.jacobson_lt_top (Matrix (Fin 2) (Fin 2) (ZMod 2))).ne
    (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)

/-- Sharpness witness for `regularTraceFormKer_eq_jacobson`: over `ZMod 2`, `regularTraceFormKer`
is strictly larger than `Ring.jacobson` on `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem regularTraceFormKer_ne_jacobson_matrix_fin2_zmod2 :
    regularTraceFormKer (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠
      Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 2)) := fun heq ↦
  one_not_mem_jacobson_matrix_fin2_zmod2 <|
    heq ▸ fun y ↦ regularTraceForm_matrix_fin2_zmod2_eq_zero y 1
end CharTwoTraceWitness

end Algebra
