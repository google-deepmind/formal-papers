/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSym
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Frame Coordinate Changes and Symmetric-Form Coefficients on `E₀(n)`

Develops invertible `3 × 3` linear frames (`LinearFrame`), polynomial coordinate changes
(`linearSubst`), monomial division (`divXPow`), coordinate evaluation (`evalX0Zero`), symmetric
polynomial coordinate changes (`symSubst`), Euler derivations (`eulerDeriv`), and frame
coefficients (`frameCoeff`, `ofFrameSymPoly`) on `E0 n = (Sym^{2n} Ω¹_{ℙ²})(6n)`.

## Main declarations

* `Projectivization.LinearFrame`
* `Projectivization.linearFrameOfNeZero`
* `Projectivization.linearFrameWithX2`
* `Projectivization.linearSubst`
* `Projectivization.divXPow`
* `Projectivization.evalX0Zero`
* `Projectivization.symSubst`
* `Projectivization.eulerDeriv`
* `Projectivization.frameCoeff`
* `Projectivization.ofFrameSymPoly`
* `Projectivization.mem_linearFormSubmodule_of_dvd`
-/

@[expose] public section

namespace Projectivization

/-- Abbreviation for the polynomial ring `ℂ[X₀, X₁, X₂]`. -/
abbrev Poly3 : Type := MvPolynomial (Fin 3) ℂ

/-- Abbreviation for the symmetric-form polynomial ring `ℂ[X₀, X₁, X₂][T₀, T₁, T₂]`. -/
abbrev SymPoly : Type := MvPolynomial (Fin 3) Poly3

/-! ### Part 1: Linear frames, polynomial coordinate changes, and monomial divisibility -/

/-- An invertible `3 × 3` linear frame `M` over `ℂ` whose first row is `a`, together with its
explicit inverse `B = M⁻¹`. -/
structure LinearFrame (a : Fin 3 → ℂ) where
  /-- Matrix whose rows define the linear forms `L₀, L₁, L₂`. -/
  M : Matrix (Fin 3) (Fin 3) ℂ
  /-- Inverse matrix `B = M⁻¹`. -/
  B : Matrix (Fin 3) (Fin 3) ℂ
  /-- Right inverse identity `M * B = 1`. -/
  mul_MB : M * B = 1
  /-- Left inverse identity `B * M = 1`. -/
  mul_BM : B * M = 1
  /-- The first row of `M` equals `a`. -/
  row0 : ∀ j, M 0 j = a j

/-- The `r`-th linear form `L_r = ∑ j, M_{r, j} X_j` of a linear frame `F`. -/
noncomputable def LinearFrame.form {a : Fin 3 → ℂ} (F : LinearFrame a) (r : Fin 3) : Poly3 :=
  linearFormPoly (F.M r)

@[simp] theorem LinearFrame.form_zero {a : Fin 3 → ℂ} (F : LinearFrame a) :
    F.form 0 = linearFormPoly a := by
  simp only [LinearFrame.form, linearFormPoly_def, F.row0]

theorem LinearFrame.form_isHomogeneous {a : Fin 3 → ℂ} (F : LinearFrame a) (r : Fin 3) :
    (F.form r).IsHomogeneous 1 :=
  linearFormPoly_isHomogeneous (F.M r)

theorem LinearFrame.sum_B_form {a : Fin 3 → ℂ} (F : LinearFrame a) (j : Fin 3) :
    F.B j 0 • F.form 0 + F.B j 1 • F.form 1 + F.B j 2 • F.form 2 = MvPolynomial.X j := by
  have hbm : ∀ k : Fin 3,
      F.B j 0 * F.M 0 k + F.B j 1 * F.M 1 k + F.B j 2 * F.M 2 k =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) j k := fun k ↦ by
    have := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X j k) F.mul_BM
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  simp only [LinearFrame.form, linearFormPoly_def, smul_add, smul_smul]
  have hre :
      (F.B j 0 * F.M 0 0) • (MvPolynomial.X 0 : Poly3) +
      (F.B j 0 * F.M 0 1) • (MvPolynomial.X 1 : Poly3) +
      (F.B j 0 * F.M 0 2) • (MvPolynomial.X 2 : Poly3) +
      ((F.B j 1 * F.M 1 0) • (MvPolynomial.X 0 : Poly3) +
      (F.B j 1 * F.M 1 1) • (MvPolynomial.X 1 : Poly3) +
      (F.B j 1 * F.M 1 2) • (MvPolynomial.X 2 : Poly3)) +
      ((F.B j 2 * F.M 2 0) • (MvPolynomial.X 0 : Poly3) +
      (F.B j 2 * F.M 2 1) • (MvPolynomial.X 1 : Poly3) +
      (F.B j 2 * F.M 2 2) • (MvPolynomial.X 2 : Poly3)) =
      (F.B j 0 * F.M 0 0 + F.B j 1 * F.M 1 0 + F.B j 2 * F.M 2 0) • (MvPolynomial.X 0 : Poly3) +
      (F.B j 0 * F.M 0 1 + F.B j 1 * F.M 1 1 + F.B j 2 * F.M 2 1) • (MvPolynomial.X 1 : Poly3) +
      (F.B j 0 * F.M 0 2 + F.B j 1 * F.M 1 2 + F.B j 2 * F.M 2 2) • (MvPolynomial.X 2 : Poly3) :=
    by simp only [add_smul]; abel
  rw [hre, hbm 0, hbm 1, hbm 2]
  fin_cases j <;> simp [Matrix.one_apply]

/-- Complete any linear form `a` with `a 0 ≠ 0 ∨ a 1 ≠ 0` to a linear frame whose third form is
`X₂`. -/
noncomputable def linearFrameWithX2 {a : Fin 3 → ℂ} (ha : a 0 ≠ 0 ∨ a 1 ≠ 0) : LinearFrame a :=
  if h0 : a 0 ≠ 0 then
    { M := Matrix.of ![![a 0, a 1, a 2], ![0, 1, 0], ![0, 0, 1]],
      B := Matrix.of ![![(a 0)⁻¹, -a 1 * (a 0)⁻¹, -a 2 * (a 0)⁻¹], ![0, 1, 0], ![0, 0, 1]],
      mul_MB := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h0] <;> ring,
      mul_BM := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h0] <;> ring,
      row0 := fun j ↦ by fin_cases j <;> rfl }
  else
    have h1 : a 1 ≠ 0 := ha.resolve_left h0
    { M := Matrix.of ![![a 0, a 1, a 2], ![1, 0, 0], ![0, 0, 1]],
      B := Matrix.of ![![0, 1, 0], ![(a 1)⁻¹, -a 0 * (a 1)⁻¹, -a 2 * (a 1)⁻¹], ![0, 0, 1]],
      mul_MB := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h1] <;> ring,
      mul_BM := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h1] <;> ring,
      row0 := fun j ↦ by fin_cases j <;> rfl }

theorem linearFrameWithX2_form_two {a : Fin 3 → ℂ} (ha : a 0 ≠ 0 ∨ a 1 ≠ 0) :
    (linearFrameWithX2 ha).form 2 = MvPolynomial.X 2 := by
  simp only [linearFrameWithX2, LinearFrame.form, linearFormPoly_def]
  split_ifs <;> simp

/-- Complete any nonzero vector `a : Fin 3 → ℂ` to a linear frame. -/
noncomputable def linearFrameOfNeZero {a : Fin 3 → ℂ} (ha : a ≠ 0) : LinearFrame a :=
  if h01 : a 0 ≠ 0 ∨ a 1 ≠ 0 then
    linearFrameWithX2 h01
  else
    have h2 : a 2 ≠ 0 := by
      intro h2; apply ha; ext j; fin_cases j
      · exact not_not.mp fun h ↦ h01 (Or.inl h)
      · exact not_not.mp fun h ↦ h01 (Or.inr h)
      · exact h2
    { M := Matrix.of ![![a 0, a 1, a 2], ![1, 0, 0], ![0, 1, 0]],
      B := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![(a 2)⁻¹, -a 0 * (a 2)⁻¹, -a 1 * (a 2)⁻¹]],
      mul_MB := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h2] <;> ring,
      mul_BM := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h2] <;> ring,
      row0 := fun j ↦ by fin_cases j <;> rfl }

/-- Linear substitution `X_i ↦ ∑ j, A_{i, j} X_j` as a `ℂ`-algebra endomorphism of `Poly3`. -/
noncomputable def linearSubst (A : Matrix (Fin 3) (Fin 3) ℂ) : Poly3 →ₐ[ℂ] Poly3 :=
  MvPolynomial.aeval fun i ↦ linearFormPoly (A i)

@[simp] theorem linearSubst_X (A : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    linearSubst A (MvPolynomial.X i) = linearFormPoly (A i) :=
  MvPolynomial.aeval_X _ i

theorem linearSubst_one (p : Poly3) : linearSubst 1 p = p := by
  have h : linearSubst 1 = AlgHom.id ℂ Poly3 := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> simp [linearSubst, linearFormPoly_def, Matrix.one_apply]
  exact congrArg (fun f : Poly3 →ₐ[ℂ] Poly3 ↦ f p) h

theorem linearSubst_comp (A B : Matrix (Fin 3) (Fin 3) ℂ) (p : Poly3) :
    linearSubst A (linearSubst B p) = linearSubst (B * A) p := by
  have h : (linearSubst A).comp (linearSubst B) = linearSubst (B * A) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, linearSubst_X, linearFormPoly_def, map_add, map_smul,
      smul_add, smul_smul, Matrix.mul_apply, Fin.sum_univ_three, add_smul]
    abel
  exact congrArg (fun f : Poly3 →ₐ[ℂ] Poly3 ↦ f p) h

theorem linearSubst_M_B {a : Fin 3 → ℂ} (F : LinearFrame a) (p : Poly3) :
    linearSubst F.M (linearSubst F.B p) = p := by
  rw [linearSubst_comp, F.mul_BM, linearSubst_one]

theorem linearSubst_B_M {a : Fin 3 → ℂ} (F : LinearFrame a) (p : Poly3) :
    linearSubst F.B (linearSubst F.M p) = p := by
  rw [linearSubst_comp, F.mul_MB, linearSubst_one]

@[simp] theorem linearSubst_B_form {a : Fin 3 → ℂ} (F : LinearFrame a) (r : Fin 3) :
    linearSubst F.B (F.form r) = MvPolynomial.X r := by
  have h : F.form r = linearSubst F.M (MvPolynomial.X r) := by simp [LinearFrame.form]
  rw [h, linearSubst_B_M]

theorem linearSubst_isHomogeneous (A : Matrix (Fin 3) (Fin 3) ℂ) {d : ℕ} {p : Poly3}
    (hp : p.IsHomogeneous d) : (linearSubst A p).IsHomogeneous d := by
  have hmon : ∀ e ∈ p.support,
      (linearSubst A (MvPolynomial.monomial e (p.coeff e))).IsHomogeneous d := by
    intro e he
    have hdeg : e 0 + e 1 + e 2 = d := by
      have := hp (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
        at this
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
      exact this
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, MvPolynomial.C_mul', map_smul, map_mul, map_mul, map_pow, map_pow,
      map_pow, linearSubst_X, linearSubst_X, linearSubst_X]
    have h0 := (linearFormPoly_isHomogeneous (A 0)).pow (e 0)
    have h1 := (linearFormPoly_isHomogeneous (A 1)).pow (e 1)
    have h2 := (linearFormPoly_isHomogeneous (A 2)).pow (e 2)
    have h012 : (linearFormPoly (A 0) ^ e 0 * linearFormPoly (A 1) ^ e 1 *
        linearFormPoly (A 2) ^ e 2).IsHomogeneous d := by
      have hmul := (h0.mul h1).mul h2
      rwa [one_mul, one_mul, one_mul, hdeg] at hmul
    simpa [MvPolynomial.C_mul'] using (MvPolynomial.isHomogeneous_C (Fin 3) (p.coeff e)).mul h012
  rw [p.as_sum, map_sum]
  exact MvPolynomial.IsHomogeneous.sum p.support _ _ hmon

private lemma X_pow_eq_monomial_poly3 (i : Fin 3) (m : ℕ) :
    (MvPolynomial.X i : Poly3) ^ m = MvPolynomial.monomial (Finsupp.single i m) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_single_index (h := fun n e ↦ (MvPolynomial.X n : Poly3) ^ e) (pow_zero _)]

theorem X_pow_dvd_iff (i : Fin 3) (m : ℕ) (p : Poly3) :
    MvPolynomial.X i ^ m ∣ p ↔ ∀ e ∈ p.support, m ≤ e i := by
  constructor
  · rintro ⟨q, rfl⟩ e he
    have hne : (MvPolynomial.X i ^ m * q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [X_pow_eq_monomial_poly3, MvPolynomial.coeff_monomial_mul'] at hne
    by_contra hlt
    apply hne
    have hnotle : ¬ Finsupp.single i m ≤ e := by
      intro hle
      have hle_i := hle i
      simp only [Finsupp.single_eq_same] at hle_i
      omega
    simp only [hnotle, ↓reduceIte]
  · intro h
    refine ⟨∑ e ∈ p.support, MvPolynomial.monomial (e - Finsupp.single i m) (p.coeff e), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hle : m ≤ e i := h e he
    rw [X_pow_eq_monomial_poly3, MvPolynomial.monomial_mul_monomial, one_mul]
    have hfeq : Finsupp.single i m + (e - Finsupp.single i m) = e := by
      ext j
      simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; omega
      · simp [hji]
    rw [hfeq]

/-- Exact quotient of `p` by `X_i^m` (valid whenever `X_i^m ∣ p`). -/
noncomputable def divXPow (i : Fin 3) (m : ℕ) (p : Poly3) : Poly3 :=
  ∑ e ∈ p.support, if m ≤ e i then MvPolynomial.monomial (e - Finsupp.single i m) (p.coeff e) else 0

@[simp] theorem divXPow_zero (i : Fin 3) (m : ℕ) : divXPow i m 0 = 0 := by
  simp [divXPow]

theorem X_pow_mul_divXPow {i : Fin 3} {m : ℕ} {p : Poly3} (h : MvPolynomial.X i ^ m ∣ p) :
    MvPolynomial.X i ^ m * divXPow i m p = p := by
  have hsup := (X_pow_dvd_iff i m p).mp h
  rw [divXPow, Finset.mul_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle := hsup e he
  simp only [hle, ↓reduceIte]
  rw [X_pow_eq_monomial_poly3, MvPolynomial.monomial_mul_monomial, one_mul]
  have hfeq : Finsupp.single i m + (e - Finsupp.single i m) = e := by
    ext j
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; omega
    · simp [hji]
  rw [hfeq]

theorem divXPow_mul_X_pow (i : Fin 3) (m : ℕ) (p : Poly3) :
    divXPow i m (MvPolynomial.X i ^ m * p) = p := by
  have hne : (MvPolynomial.X i : Poly3) ^ m ≠ 0 := pow_ne_zero m (MvPolynomial.X_ne_zero i)
  exact mul_left_cancel₀ hne (X_pow_mul_divXPow (dvd_mul_right _ _))

theorem divXPow_isHomogeneous {i : Fin 3} {m d : ℕ} {p : Poly3}
    (hp : p.IsHomogeneous d) (hd : m ≤ d) :
    (divXPow i m p).IsHomogeneous (d - m) := by
  rw [divXPow]
  refine MvPolynomial.IsHomogeneous.sum p.support _ _ fun e he ↦ ?_
  by_cases hle : m ≤ e i
  · simp only [hle, ↓reduceIte]
    have hdeg : e 0 + e 1 + e 2 = d := by
      have := hp (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
        at this
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
      exact this
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, mul_one, Finsupp.tsub_apply, Finsupp.single_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte, tsub_zero] at hle ⊢ <;> omega
  · simp only [hle, ↓reduceIte]
    exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ _

theorem X_pow_dvd_of_mul_X {i j : Fin 3} (hij : i ≠ j) {m : ℕ} {p : Poly3}
    (h : MvPolynomial.X i ^ m ∣ MvPolynomial.X j * p) : MvPolynomial.X i ^ m ∣ p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro e he
  have hne : (MvPolynomial.X j * p).coeff (e + Finsupp.single j 1) ≠ 0 := by
    rw [MvPolynomial.coeff_X_mul']
    have hmem : j ∈ (e + Finsupp.single j 1).support := by
      rw [Finsupp.mem_support_iff]; simp
    simp only [hmem, ↓reduceIte]
    have hsub : e + Finsupp.single j 1 - Finsupp.single j 1 = e := by
      ext t; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [hsub]
    exact MvPolynomial.mem_support_iff.mp he
  have hle := h (e + Finsupp.single j 1) (MvPolynomial.mem_support_iff.mpr hne)
  simpa [Finsupp.single_apply, hij.symm] using hle

/-- Evaluation at `X₀ = 0`, preserving `X₁` and `X₂`. -/
noncomputable def evalX0Zero : Poly3 →ₐ[ℂ] Poly3 :=
  MvPolynomial.aeval ![0, MvPolynomial.X 1, MvPolynomial.X 2]

@[simp] theorem evalX0Zero_X0 : evalX0Zero (MvPolynomial.X 0) = 0 := by
  simp [evalX0Zero]

@[simp] theorem evalX0Zero_X1 : evalX0Zero (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [evalX0Zero]

@[simp] theorem evalX0Zero_X2 : evalX0Zero (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  simp [evalX0Zero]

theorem evalX0Zero_coeff (p : Poly3) (e : Fin 3 →₀ ℕ) :
    (evalX0Zero p).coeff e = if e 0 = 0 then p.coeff e else 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
    split_ifs <;> simp
  | monomial u c =>
    conv_lhs =>
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, MvPolynomial.C_mul', map_smul, map_mul, map_mul, map_pow, map_pow,
        map_pow, evalX0Zero_X0, evalX0Zero_X1, evalX0Zero_X2]
    by_cases hu0 : u 0 = 0
    · rw [hu0, pow_zero, one_mul]
      have heq : c • (MvPolynomial.X 1 ^ u 1 * MvPolynomial.X 2 ^ u 2 : Poly3) =
          MvPolynomial.monomial u c := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, hu0, pow_zero, one_mul, MvPolynomial.C_mul']
      rw [heq, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rfl
      · subst h1; exact absurd hu0 h2
      · rfl
      · rfl
    · rw [zero_pow hu0, zero_mul, zero_mul, smul_zero, AddMonoidAlgebra.coeff_zero,
        MvPolynomial.coeff_monomial]
      split_ifs with h1 h2
      · subst h2; exact absurd h1 hu0
      · rfl
      · rfl

theorem evalX0Zero_eq_zero_iff (p : Poly3) : evalX0Zero p = 0 ↔ MvPolynomial.X 0 ∣ p := by
  rw [show (MvPolynomial.X 0 : Poly3) = MvPolynomial.X 0 ^ 1 by rw [pow_one], X_pow_dvd_iff]
  constructor
  · intro h0 e he
    by_contra hlt
    have he0 : e 0 = 0 := by omega
    have := congrArg (fun q : Poly3 ↦ q.coeff e) h0
    simp only [evalX0Zero_coeff, he0, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at this
    exact MvPolynomial.mem_support_iff.mp he this
  · intro h
    ext e
    rw [evalX0Zero_coeff, AddMonoidAlgebra.coeff_zero]
    split_ifs with he0
    · by_contra hne
      have := h e (MvPolynomial.mem_support_iff.mpr hne)
      omega
    · rfl

theorem evalX0Zero_isHomogeneous {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d) :
    (evalX0Zero p).IsHomogeneous d := by
  intro e he
  rw [evalX0Zero_coeff] at he
  split_ifs at he with he0
  · exact hp he
  · exact absurd rfl he

theorem form0_pow_dvd_iff {a : Fin 3 → ℂ} (F : LinearFrame a) (m : ℕ) (p : Poly3) :
    F.form 0 ^ m ∣ p ↔ MvPolynomial.X 0 ^ m ∣ linearSubst F.B p := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨linearSubst F.B q, by rw [map_mul, map_pow, linearSubst_B_form]⟩
  · rintro ⟨q, hq⟩
    refine ⟨linearSubst F.M q, ?_⟩
    have := congrArg (linearSubst F.M) hq
    rw [linearSubst_M_B, map_mul, map_pow, linearSubst_X] at this
    exact this

/-- Exact quotient of `p` by `F.form 0 ^ m` (valid whenever `F.form 0 ^ m ∣ p`). -/
noncomputable def divForm0Pow {a : Fin 3 → ℂ} (F : LinearFrame a) (m : ℕ) (p : Poly3) : Poly3 :=
  linearSubst F.M (divXPow 0 m (linearSubst F.B p))

theorem form0_pow_mul_divForm0Pow {a : Fin 3 → ℂ} (F : LinearFrame a) {m : ℕ} {p : Poly3}
    (h : F.form 0 ^ m ∣ p) : F.form 0 ^ m * divForm0Pow F m p = p := by
  have hB := (form0_pow_dvd_iff F m p).mp h
  have := congrArg (linearSubst F.M) (X_pow_mul_divXPow hB)
  rw [map_mul, map_pow, linearSubst_X, linearSubst_M_B] at this
  exact this

/-! ### Part 2: Symmetric polynomials, Euler derivations, and `frameCoeff` -/

/-- Multinomial coefficient `(N choose a) * ((N - a) choose b)` for `idx = (a, b, c)`. -/
def triMultinom (N : ℕ) (idx : TriIndex N) : ℕ :=
  N.choose (triA idx) * (N - triA idx).choose (triB idx)

theorem triMultinom_pos (N : ℕ) (idx : TriIndex N) : 0 < triMultinom N idx := by
  exact Nat.mul_pos (Nat.choose_pos (by have hsum := triA_add_triB_add_triC idx; omega))
    (Nat.choose_pos (by have := triA_add_triB_add_triC idx; omega))

theorem triMultinom_cZero (N a : ℕ) (ha : a ≤ N) :
    triMultinom N (mkTri N a (N - a) (by omega)) = N.choose a := by
  simp [triMultinom]

private lemma mul_triMultinom_inc0 (N a b c : ℕ) (h : a + b + c + 1 = N) :
    (a + 1) * triMultinom N (mkTri N (a + 1) b (by omega)) =
      N * triMultinom (N - 1) (mkTri (N - 1) a b (by omega)) := by
  simp only [triMultinom, triA_mkTri, triB_mkTri]
  have h1 : N * (N - 1).choose a = N.choose (a + 1) * (a + 1) := by
    have := Nat.add_one_mul_choose_eq (N - 1) a
    rwa [show N - 1 + 1 = N by omega] at this
  have h2 : N - (a + 1) = N - 1 - a := by omega
  rw [h2]
  calc
    (a + 1) * (N.choose (a + 1) * (N - 1 - a).choose b)
      = (N.choose (a + 1) * (a + 1)) * (N - 1 - a).choose b := by ring
    _ = (N * (N - 1).choose a) * (N - 1 - a).choose b := by rw [← h1]
    _ = N * ((N - 1).choose a * (N - 1 - a).choose b) := by ring

private lemma mul_triMultinom_inc1 (N a b c : ℕ) (h : a + b + c + 1 = N) :
    (b + 1) * triMultinom N (mkTri N a (b + 1) (by omega)) =
      N * triMultinom (N - 1) (mkTri (N - 1) a b (by omega)) := by
  simp only [triMultinom, triA_mkTri, triB_mkTri]
  have h1 : (N - a) * (N - a - 1).choose b = (N - a).choose (b + 1) * (b + 1) := by
    have := Nat.add_one_mul_choose_eq (N - a - 1) b
    rwa [show N - a - 1 + 1 = N - a by omega] at this
  have h2 : N * (N - 1).choose a = N.choose a * (N - a) := by
    have := Nat.add_one_mul_choose_eq (N - 1) (N - 1 - a)
    rw [show N - 1 + 1 = N by omega, show N - 1 - a + 1 = N - a by omega,
      Nat.choose_symm (by omega : a ≤ N - 1), Nat.choose_symm (by omega : a ≤ N)] at this
    exact this
  have h3 : N - 1 - a = N - a - 1 := by omega
  rw [h3]
  calc
    (b + 1) * (N.choose a * (N - a).choose (b + 1))
      = N.choose a * ((N - a).choose (b + 1) * (b + 1)) := by ring
    _ = N.choose a * ((N - a) * (N - a - 1).choose b) := by rw [← h1]
    _ = (N.choose a * (N - a)) * (N - a - 1).choose b := by ring
    _ = (N * (N - 1).choose a) * (N - a - 1).choose b := by rw [← h2]
    _ = N * ((N - 1).choose a * (N - a - 1).choose b) := by ring

private lemma mul_triMultinom_inc2 (N a b c : ℕ) (h : a + b + c + 1 = N) :
    (c + 1) * triMultinom N (mkTri N a b (by omega)) =
      N * triMultinom (N - 1) (mkTri (N - 1) a b (by omega)) := by
  simp only [triMultinom, triA_mkTri, triB_mkTri]
  have h1 : (N - a) * (N - a - 1).choose b = (N - a).choose b * (c + 1) := by
    have := Nat.add_one_mul_choose_eq (N - a - 1) (N - a - 1 - b)
    rw [show N - a - 1 + 1 = N - a by omega,
      show N - a - 1 - b + 1 = c + 1 by omega,
      Nat.choose_symm (by omega : b ≤ N - a - 1)] at this
    have hsym : (N - a).choose (c + 1) = (N - a).choose b := by
      rw [← Nat.choose_symm (by omega : b ≤ N - a)]
      congr 1; omega
    rwa [hsym] at this
  have h2 : N * (N - 1).choose a = N.choose a * (N - a) := by
    have := Nat.add_one_mul_choose_eq (N - 1) (N - 1 - a)
    rw [show N - 1 + 1 = N by omega, show N - 1 - a + 1 = N - a by omega,
      Nat.choose_symm (by omega : a ≤ N - 1), Nat.choose_symm (by omega : a ≤ N)] at this
    exact this
  have h3 : N - 1 - a = N - a - 1 := by omega
  rw [h3]
  calc
    (c + 1) * (N.choose a * (N - a).choose b)
      = N.choose a * ((N - a).choose b * (c + 1)) := by ring
    _ = N.choose a * ((N - a) * (N - a - 1).choose b) := by rw [← h1]
    _ = (N.choose a * (N - a)) * (N - a - 1).choose b := by ring
    _ = (N * (N - 1).choose a) * (N - a - 1).choose b := by rw [← h2]
    _ = N * ((N - 1).choose a * (N - a - 1).choose b) := by ring

/-- Convert a divided-coefficient tuple in `symCotangentAmbient N` to its symmetric polynomial
in `SymPoly`. -/
noncomputable def toSymPolyOf {N : ℕ} {k : ℤ} (f : (symCotangentAmbient N).piece k) : SymPoly :=
  ∑ idx : TriIndex N,
    MvPolynomial.monomial (triExp N idx) ((triMultinom N idx : ℂ) • (f idx).val)

/-- Convert a divided-coefficient tuple in `symAmbient n` to its symmetric polynomial in `SymPoly`.
-/
noncomputable abbrev toSymPoly {n : ℕ} {k : ℤ} (f : (symAmbient n).piece k) : SymPoly :=
  toSymPolyOf f

/-- Extract the divided coefficient at `idx : TriIndex N` from `P : SymPoly`. -/
noncomputable def symCoeffOf (N : ℕ) (P : SymPoly) (idx : TriIndex N) : Poly3 :=
  ((triMultinom N idx : ℂ)⁻¹) • P.coeff (triExp N idx)

/-- Extract the divided coefficient at `idx : TriIndex (2 * n)` from `P : SymPoly`. -/
noncomputable abbrev symCoeff (n : ℕ) (P : SymPoly) (idx : TriIndex (2 * n)) : Poly3 :=
  symCoeffOf (2 * n) P idx

theorem symCoeffOf_def (N : ℕ) (P : SymPoly) (idx : TriIndex N) :
    symCoeffOf N P idx = ((triMultinom N idx : ℂ)⁻¹) • P.coeff (triExp N idx) := rfl

theorem symCoeff_def (n : ℕ) (P : SymPoly) (idx : TriIndex (2 * n)) :
    symCoeff n P idx = ((triMultinom (2 * n) idx : ℂ)⁻¹) • P.coeff (triExp (2 * n) idx) := rfl

theorem symCoeffOf_toSymPolyOf {N : ℕ} {k : ℤ} (f : (symCotangentAmbient N).piece k)
    (idx : TriIndex N) :
    symCoeffOf N (toSymPolyOf f) idx = (f idx).val := by
  rw [symCoeffOf, toSymPolyOf, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single idx]
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, smul_smul]
    have hne : (triMultinom N idx : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (triMultinom_pos N idx).ne'
    rw [inv_mul_cancel₀ hne, one_smul]
  · intro j _ hji
    have hne : triExp N j ≠ triExp N idx := fun heq ↦ by
      apply hji
      ext
      · have := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 0) heq; simpa [triExp_zero, triExp_one] using this
      · have := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 1) heq; simpa [triExp_zero, triExp_one] using this
    simp only [MvPolynomial.coeff_monomial, hne.symm, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ idx) h

theorem symCoeff_toSymPoly {n : ℕ} {k : ℤ} (f : (symAmbient n).piece k) (idx : TriIndex (2 * n)) :
    symCoeff n (toSymPoly f) idx = (f idx).val :=
  symCoeffOf_toSymPolyOf f idx

theorem toSymPolyOf_isHomogeneous {N : ℕ} {k : ℤ} (f : (symCotangentAmbient N).piece k) :
    (toSymPolyOf f).IsHomogeneous N := by
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun idx _ ↦ ?_
  apply MvPolynomial.isHomogeneous_monomial
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  simp only [smul_eq_mul, mul_one]
  exact triExp_sum N idx

theorem toSymPoly_isHomogeneous {n : ℕ} {k : ℤ} (f : (symAmbient n).piece k) :
    (toSymPoly f).IsHomogeneous (2 * n) :=
  toSymPolyOf_isHomogeneous f

theorem toSymPolyOf_coeff_mem_homogSubmodule {N : ℕ} {k : ℤ}
    (f : (symCotangentAmbient N).piece k) (e : Fin 3 →₀ ℕ) :
    (toSymPolyOf f).coeff e ∈ homogSubmodule (k + 2 * (N : ℤ)) := by
  rw [toSymPolyOf, MvPolynomial.coeff_sum]
  refine Submodule.sum_mem _ fun idx _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact Submodule.smul_mem _ _ (f idx).property
  · exact Submodule.zero_mem _

theorem toSymPoly_coeff_mem_homogSubmodule {n : ℕ} {k : ℤ} (f : (symAmbient n).piece k)
    (e : Fin 3 →₀ ℕ) : (toSymPoly f).coeff e ∈ homogSubmodule (k + 4 * n) := by
  rw [show k + 4 * (n : ℤ) = k + 2 * ((2 * n : ℕ) : ℤ) by push_cast; ring]
  exact toSymPolyOf_coeff_mem_homogSubmodule f e

/-- Linear substitution on `SymPoly = Poly3[T₀, T₁, T₂]` by a `3 × 3` matrix `A`. -/
noncomputable def symSubst (A : Matrix (Fin 3) (Fin 3) ℂ) : SymPoly →ₐ[Poly3] SymPoly :=
  MvPolynomial.aeval fun i ↦
    MvPolynomial.C (MvPolynomial.C (A i 0)) * MvPolynomial.X 0 +
    MvPolynomial.C (MvPolynomial.C (A i 1)) * MvPolynomial.X 1 +
    MvPolynomial.C (MvPolynomial.C (A i 2)) * MvPolynomial.X 2

theorem symSubst_one (P : SymPoly) : symSubst 1 P = P := by
  have h : symSubst 1 = AlgHom.id Poly3 SymPoly := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> simp [symSubst, Matrix.one_apply]
  exact congrArg (fun f : SymPoly →ₐ[Poly3] SymPoly ↦ f P) h

theorem symSubst_comp (A B : Matrix (Fin 3) (Fin 3) ℂ) (P : SymPoly) :
    symSubst A (symSubst B P) = symSubst (B * A) P := by
  have h : (symSubst A).comp (symSubst B) = symSubst (B * A) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, symSubst, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  exact congrArg (fun f : SymPoly →ₐ[Poly3] SymPoly ↦ f P) h

theorem symSubst_M_B {a : Fin 3 → ℂ} (F : LinearFrame a) (P : SymPoly) :
    symSubst F.M (symSubst F.B P) = P := by
  rw [symSubst_comp, F.mul_BM, symSubst_one]

theorem symSubst_B_M {a : Fin 3 → ℂ} (F : LinearFrame a) (P : SymPoly) :
    symSubst F.B (symSubst F.M P) = P := by
  rw [symSubst_comp, F.mul_MB, symSubst_one]

theorem symSubst_monomial (A : Matrix (Fin 3) (Fin 3) ℂ) (e : Fin 3 →₀ ℕ) (r : Poly3) :
    symSubst A (MvPolynomial.monomial e r) =
      MvPolynomial.C r * MvPolynomial.map MvPolynomial.C
        (linearSubst A (MvPolynomial.monomial e 1)) := by
  have hC : symSubst A (MvPolynomial.C r) = MvPolynomial.C r := by simp [symSubst]
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_one, one_mul, map_mul, hC,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    map_prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, map_pow, map_pow]
  congr 1
  simp only [symSubst, linearSubst, linearFormPoly_def, MvPolynomial.aeval_X,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_X]

theorem symSubst_coeff (A : Matrix (Fin 3) (Fin 3) ℂ) (P : SymPoly) (e' : Fin 3 →₀ ℕ) :
    (symSubst A P).coeff e' =
      ∑ e ∈ P.support, ((linearSubst A (MvPolynomial.monomial e 1)).coeff e') • (P.coeff e) := by
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [symSubst_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm,
    MvPolynomial.C_mul']

theorem symSubst_isHomogeneous (A : Matrix (Fin 3) (Fin 3) ℂ) {N : ℕ} {P : SymPoly}
    (hP : P.IsHomogeneous N) : (symSubst A P).IsHomogeneous N := by
  intro e' he'
  rw [symSubst_coeff] at he'
  by_contra hdeg
  apply he'
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have he_deg : (MvPolynomial.monomial e (1 : ℂ)).IsHomogeneous N := by
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp he)
  have hlin := linearSubst_isHomogeneous A he_deg
  have hc0 : (linearSubst A (MvPolynomial.monomial e 1)).coeff e' = 0 := by
    by_contra hne
    exact hdeg (hlin hne)
  rw [hc0, zero_smul]

theorem symSubst_coeff_mem_homogSubmodule (A : Matrix (Fin 3) (Fin 3) ℂ) {d : ℤ} {P : SymPoly}
    (hP : ∀ e, P.coeff e ∈ homogSubmodule d) (e' : Fin 3 →₀ ℕ) :
    (symSubst A P).coeff e' ∈ homogSubmodule d := by
  rw [symSubst_coeff]
  exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (hP e)

/-- Euler directional derivation `v₀ ∂_{T₀} + v₁ ∂_{T₁} + v₂ ∂_{T₂}` on `SymPoly`. -/
noncomputable def eulerDeriv (v : Fin 3 → Poly3) : SymPoly →ₗ[Poly3] SymPoly where
  toFun P :=
    MvPolynomial.C (v 0) * MvPolynomial.pderiv 0 P +
    MvPolynomial.C (v 1) * MvPolynomial.pderiv 1 P +
    MvPolynomial.C (v 2) * MvPolynomial.pderiv 2 P
  map_add' P Q := by simp only [map_add]; ring
  map_smul' r P := by
    simp only [RingHom.id_apply, Derivation.map_smul, MvPolynomial.C_mul']
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring

theorem eulerDeriv_apply (v : Fin 3 → Poly3) (P : SymPoly) :
    eulerDeriv v P =
      MvPolynomial.C (v 0) * MvPolynomial.pderiv 0 P +
      MvPolynomial.C (v 1) * MvPolynomial.pderiv 1 P +
      MvPolynomial.C (v 2) * MvPolynomial.pderiv 2 P := rfl

theorem eulerDeriv_C (v : Fin 3 → Poly3) (r : Poly3) :
    eulerDeriv v (MvPolynomial.C r) = 0 := by
  simp [eulerDeriv_apply]

theorem eulerDeriv_X (v : Fin 3 → Poly3) (r : Fin 3) :
    eulerDeriv v (MvPolynomial.X r) = MvPolynomial.C (v r) := by
  fin_cases r <;> simp [eulerDeriv_apply]

theorem eulerDeriv_mul (v : Fin 3 → Poly3) (P Q : SymPoly) :
    eulerDeriv v (P * Q) = eulerDeriv v P * Q + P * eulerDeriv v Q := by
  simp only [eulerDeriv_apply, MvPolynomial.pderiv_mul]
  ring

theorem eulerDeriv_pow (v : Fin 3 → Poly3) (P : SymPoly) (m : ℕ) :
    eulerDeriv v (P ^ m) = (m : SymPoly) * P ^ (m - 1) * eulerDeriv v P := by
  simp only [eulerDeriv_apply, MvPolynomial.pderiv_pow]
  ring

theorem eulerDeriv_C_mul (v : Fin 3 → Poly3) (r : Poly3) (P : SymPoly) :
    eulerDeriv v (MvPolynomial.C r * P) = MvPolynomial.C r * eulerDeriv v P := by
  rw [eulerDeriv_mul, eulerDeriv_C, zero_mul, zero_add]

theorem eulerDerivX_symSubst_M {a : Fin 3 → ℂ} (F : LinearFrame a) (Q : SymPoly) :
    eulerDeriv MvPolynomial.X (symSubst F.M Q) = symSubst F.M (eulerDeriv F.form Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    simp only [symSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, eulerDeriv_C, map_zero]
  | add P R hP hR =>
    simp only [map_add, hP, hR]
  | mul_X P r ih =>
    have hXr : eulerDeriv MvPolynomial.X (symSubst F.M (MvPolynomial.X r)) =
        MvPolynomial.C (F.form r) := by
      simp only [symSubst, MvPolynomial.aeval_X, map_add, eulerDeriv_C_mul, eulerDeriv_X]
      simp only [LinearFrame.form, linearFormPoly_def, ← MvPolynomial.C_mul', map_add, map_mul]
    have hCr : symSubst F.M (MvPolynomial.C (F.form r)) = MvPolynomial.C (F.form r) := by
      simp [symSubst]
    rw [map_mul, eulerDeriv_mul, ih, eulerDeriv_mul, map_add, map_mul, map_mul,
      eulerDeriv_X, hCr, hXr]

theorem eulerDeriv_eq_zero_iff_of (N : ℕ) (v : Fin 3 → Poly3) {P : SymPoly}
    (hP : P.IsHomogeneous N) :
    eulerDeriv v P = 0 ↔
      ∀ (a b c : ℕ) (h : a + b + c + 1 = N),
        v 0 * symCoeffOf N P (mkTri N (a + 1) b (by omega)) +
        v 1 * symCoeffOf N P (mkTri N a (b + 1) (by omega)) +
        v 2 * symCoeffOf N P (mkTri N a b (by omega)) = 0 := by
  have hcoeff : ∀ (a b c : ℕ) (h : a + b + c + 1 = N),
      (eulerDeriv v P).coeff (triExp (N - 1) (mkTri (N - 1) a b (by omega))) =
        ((N * triMultinom (N - 1) (mkTri (N - 1) a b (by omega)) : ℕ) : ℂ) •
          (v 0 * symCoeffOf N P (mkTri N (a + 1) b (by omega)) +
           v 1 * symCoeffOf N P (mkTri N a (b + 1) (by omega)) +
           v 2 * symCoeffOf N P (mkTri N a b (by omega))) := by
    intro a b c h
    let e := triExp (N - 1) (mkTri (N - 1) a b (by omega))
    have he0 : e 0 = a := rfl
    have he1 : e 1 = b := rfl
    have he2 : e 2 = c := by change N - 1 - a - b = c; omega
    have hs0 : e + Finsupp.single 0 1 = triExp N (mkTri N (a + 1) b (by omega)) := by
      ext t; fin_cases t
      · simp only [Fin.zero_eta, add_apply, Finsupp.single_apply, ↓reduceIte, he0]; rfl
      · simp only [Fin.mk_one, add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, he1]; rfl
      · simp only [Fin.reduceFinMk, add_apply, Finsupp.single_apply, Fin.reduceEq,
          ↓reduceIte, add_zero, he2]
        change c = N - (a + 1) - b; omega
    have hs1 : e + Finsupp.single 1 1 = triExp N (mkTri N a (b + 1) (by omega)) := by
      ext t; fin_cases t
      · simp only [Fin.zero_eta, add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, he0]; rfl
      · simp only [Fin.mk_one, add_apply, Finsupp.single_apply, ↓reduceIte, he1]; rfl
      · simp only [Fin.reduceFinMk, add_apply, Finsupp.single_apply, Fin.reduceEq,
          ↓reduceIte, add_zero, he2]
        change c = N - a - (b + 1); omega
    have hs2 : e + Finsupp.single 2 1 = triExp N (mkTri N a b (by omega)) := by
      ext t; fin_cases t
      · simp only [Fin.zero_eta, add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, he0]; rfl
      · simp only [Fin.mk_one, add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, he1]; rfl
      · simp only [Fin.reduceFinMk, add_apply, Finsupp.single_apply, ↓reduceIte, he2]
        change c + 1 = N - a - b; omega
    have hm0 := mul_triMultinom_inc0 N a b c h
    have hm1 := mul_triMultinom_inc1 N a b c h
    have hm2 := mul_triMultinom_inc2 N a b c h
    have hpos0 : (triMultinom N (mkTri N (a + 1) b (by omega)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (triMultinom_pos _ _).ne'
    have hpos1 : (triMultinom N (mkTri N a (b + 1) (by omega)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (triMultinom_pos _ _).ne'
    have hpos2 : (triMultinom N (mkTri N a b (by omega)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (triMultinom_pos _ _).ne'
    change (eulerDeriv v P).coeff e = _
    rw [eulerDeriv_apply, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      he0, he1, he2, hs0, hs1, hs2]
    simp only [symCoeffOf, smul_add, mul_smul_comm, smul_smul]
    have hnat : ∀ (k : ℕ) (p : Poly3), p * ((k : Poly3) + 1) = ((k + 1 : ℕ) : ℂ) • p :=
      fun k p ↦ by
        rw [← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hnat, hnat, hnat, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    have hc0 : ((N * triMultinom (N - 1) (mkTri (N - 1) a b (by omega)) : ℕ) : ℂ) *
        (triMultinom N (mkTri N (a + 1) b (by omega)) : ℂ)⁻¹ = ((a + 1 : ℕ) : ℂ) := by
      rw [← hm0, Nat.cast_mul, mul_inv_cancel_right₀ hpos0]
    have hc1 : ((N * triMultinom (N - 1) (mkTri (N - 1) a b (by omega)) : ℕ) : ℂ) *
        (triMultinom N (mkTri N a (b + 1) (by omega)) : ℂ)⁻¹ = ((b + 1 : ℕ) : ℂ) := by
      rw [← hm1, Nat.cast_mul, mul_inv_cancel_right₀ hpos1]
    have hc2 : ((N * triMultinom (N - 1) (mkTri (N - 1) a b (by omega)) : ℕ) : ℂ) *
        (triMultinom N (mkTri N a b (by omega)) : ℂ)⁻¹ = ((c + 1 : ℕ) : ℂ) := by
      rw [← hm2, Nat.cast_mul, mul_inv_cancel_right₀ hpos2]
    rw [hc0, hc1, hc2]
  constructor
  · intro h0 a b c h
    have hc := hcoeff a b c h
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc
    have hne : ((N * triMultinom (N - 1)
        (mkTri (N - 1) a b (by omega)) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (triMultinom_pos _ _)).ne'
    exact (smul_eq_zero.mp hc.symm).resolve_left hne
  · intro hrel
    apply MvPolynomial.ext
    intro e
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases hsum : e 0 + e 1 + e 2 + 1 = N
    · have heq : e = triExp (N - 1) (mkTri (N - 1) (e 0) (e 1) (by omega)) := by
        ext t; fin_cases t
        · rfl
        · rfl
        · change e 2 = N - 1 - e 0 - e 1; omega
      rw [heq, hcoeff (e 0) (e 1) (e 2) hsum, hrel (e 0) (e 1) (e 2) hsum, smul_zero]; rfl
    · rw [eulerDeriv_apply, AddMonoidAlgebra.coeff_add, add_apply,
        AddMonoidAlgebra.coeff_add, add_apply,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      have hz : ∀ r : Fin 3, P.coeff (e + Finsupp.single r 1) = 0 := fun r ↦ by
        by_contra hne
        have hd := hP hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
          at hd
        simp only [Pi.one_apply, smul_eq_mul, mul_one, add_apply,
          Finsupp.single_apply] at hd
        fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          ↓reduceIte, add_zero] at hd <;> omega
      rw [hz 0, hz 1, hz 2]; simp

theorem eulerDeriv_eq_zero_iff (n : ℕ) (v : Fin 3 → Poly3) {P : SymPoly}
    (hP : P.IsHomogeneous (2 * n)) :
    eulerDeriv v P = 0 ↔
      ∀ (a b c : ℕ) (h : a + b + c + 1 = 2 * n),
        v 0 * symCoeff n P (mkTri (2 * n) (a + 1) b (by omega)) +
        v 1 * symCoeff n P (mkTri (2 * n) a (b + 1) (by omega)) +
        v 2 * symCoeff n P (mkTri (2 * n) a b (by omega)) = 0 :=
  eulerDeriv_eq_zero_iff_of (2 * n) v hP

/-- Transformed divided coefficients of `f ∈ (symCotangent N)_k` in the linear frame `F`. -/
noncomputable def frameCoeffOf {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (f : (symCotangent N).piece k) (idx : TriIndex N) : Poly3 :=
  symCoeffOf N (symSubst F.B (toSymPolyOf f.val)) idx

/-- Transformed divided coefficients of `f ∈ (E0 n)_k` in the linear frame `F`. -/
noncomputable abbrev frameCoeff {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (f : (E0 n).piece k) (idx : TriIndex (2 * n)) : Poly3 :=
  frameCoeffOf F f idx

theorem frameCoeffOf_def {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (f : (symCotangent N).piece k) (idx : TriIndex N) :
    frameCoeffOf F f idx = symCoeffOf N (symSubst F.B (toSymPolyOf f.val)) idx := rfl

theorem frameCoeff_def {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (f : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    frameCoeff F f idx = symCoeff n (symSubst F.B (toSymPoly f.val)) idx := rfl

theorem frameCoeffOf_mem_homogSubmodule {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (f : (symCotangent N).piece k) (idx : TriIndex N) :
    frameCoeffOf F f idx ∈ homogSubmodule (k + 2 * (N : ℤ)) :=
  Submodule.smul_mem _ _ (symSubst_coeff_mem_homogSubmodule F.B
    (toSymPolyOf_coeff_mem_homogSubmodule f.val) _)

theorem frameCoeff_mem_homogSubmodule {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (f : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    frameCoeff F f idx ∈ homogSubmodule (k + 4 * n) := by
  rw [show k + 4 * (n : ℤ) = k + 2 * ((2 * n : ℕ) : ℤ) by push_cast; ring]
  exact frameCoeffOf_mem_homogSubmodule F f idx

theorem frameCoeffOf_zero {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ) (k : ℤ)
    (idx : TriIndex N) : frameCoeffOf F (0 : (symCotangent N).piece k) idx = 0 := by
  have hz : toSymPolyOf ((0 : (symCotangent N).piece k).val) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change MvPolynomial.monomial _ ((triMultinom N j : ℂ) • (0 : Poly3)) = 0
    simp
  simp [frameCoeffOf, symCoeffOf, hz]

theorem frameCoeff_zero {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ) (k : ℤ)
    (idx : TriIndex (2 * n)) : frameCoeff F (0 : (E0 n).piece k) idx = 0 :=
  frameCoeffOf_zero F (2 * n) k idx

theorem frameCoeffOf_add {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (f g : (symCotangent N).piece k) (idx : TriIndex N) :
    frameCoeffOf F (f + g) idx = frameCoeffOf F f idx + frameCoeffOf F g idx := by
  have hadd : toSymPolyOf (f + g).val = toSymPolyOf f.val + toSymPolyOf g.val := by
    simp only [toSymPolyOf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change MvPolynomial.monomial _ ((triMultinom N j : ℂ) • ((f.val j).val + (g.val j).val)) = _
    rw [smul_add, map_add]
  simp only [frameCoeffOf, symCoeffOf, hadd, map_add, AddMonoidAlgebra.coeff_add,
    add_apply, smul_add]

theorem frameCoeff_add {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (f g : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    frameCoeff F (f + g) idx = frameCoeff F f idx + frameCoeff F g idx :=
  frameCoeffOf_add F f g idx

theorem frameCoeffOf_smul {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (c : ℂ) (f : (symCotangent N).piece k) (idx : TriIndex N) :
    frameCoeffOf F (c • f) idx = c • frameCoeffOf F f idx := by
  have hsm : toSymPolyOf (c • f).val = MvPolynomial.C (MvPolynomial.C c) * toSymPolyOf f.val := by
    simp only [toSymPolyOf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change MvPolynomial.monomial _ ((triMultinom N j : ℂ) • (c • (f.val j).val)) = _
    rw [MvPolynomial.C_mul_monomial, MvPolynomial.C_mul', smul_comm]
  have hC : symSubst F.B (MvPolynomial.C (MvPolynomial.C c)) = MvPolynomial.C (MvPolynomial.C c) :=
    by simp [symSubst]
  rw [frameCoeffOf, frameCoeffOf, symCoeffOf, symCoeffOf, hsm, map_mul, hC,
    MvPolynomial.coeff_C_mul, MvPolynomial.C_mul', smul_comm]

theorem frameCoeff_smul {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (c : ℂ) (f : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    frameCoeff F (c • f) idx = c • frameCoeff F f idx :=
  frameCoeffOf_smul F c f idx

theorem frameCoeffOf_act {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (j : Fin 3) (f : (symCotangent N).piece k) (idx : TriIndex N) :
    frameCoeffOf F ((symCotangent N).act j k f) idx = MvPolynomial.X j * frameCoeffOf F f idx := by
  have hact : toSymPolyOf ((symCotangent N).act j k f).val =
      MvPolynomial.C (MvPolynomial.X j) * toSymPolyOf f.val := by
    simp only [toSymPolyOf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [symCotangent_act_val, MvPolynomial.C_mul_monomial, mul_smul_comm]
  have hC : symSubst F.B (MvPolynomial.C (MvPolynomial.X j)) = MvPolynomial.C (MvPolynomial.X j) :=
    by simp [symSubst]
  rw [frameCoeffOf, frameCoeffOf, symCoeffOf, symCoeffOf, hact, map_mul, hC,
    MvPolynomial.coeff_C_mul, mul_smul_comm]

theorem frameCoeff_act {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (j : Fin 3) (f : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    frameCoeff F ((E0 n).act j k f) idx = MvPolynomial.X j * frameCoeff F f idx :=
  frameCoeffOf_act F j f idx

theorem frameCoeffOf_euler {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (f : (symCotangent N).piece k) (u v w : ℕ) (h : u + v + w + 1 = N) :
    F.form 0 * frameCoeffOf F f (mkTri N (u + 1) v (by omega)) +
    F.form 1 * frameCoeffOf F f (mkTri N u (v + 1) (by omega)) +
    F.form 2 * frameCoeffOf F f (mkTri N u v (by omega)) = 0 := by
  have hX0 : eulerDeriv MvPolynomial.X (toSymPolyOf f.val) = 0 := by
    rw [eulerDeriv_eq_zero_iff_of N MvPolynomial.X (toSymPolyOf_isHomogeneous f.val)]
    intro u' v' w' h'
    rw [symCoeffOf_toSymPolyOf, symCoeffOf_toSymPolyOf, symCoeffOf_toSymPolyOf]
    exact f.property u' v' w' h'
  have hQ0 : eulerDeriv F.form (symSubst F.B (toSymPolyOf f.val)) = 0 := by
    have hchain := eulerDerivX_symSubst_M F (symSubst F.B (toSymPolyOf f.val))
    rw [symSubst_M_B, hX0] at hchain
    have := congrArg (symSubst F.B) hchain.symm
    rwa [symSubst_B_M, map_zero] at this
  exact (eulerDeriv_eq_zero_iff_of N F.form
    (symSubst_isHomogeneous F.B (toSymPolyOf_isHomogeneous f.val))).mp hQ0 u v w h

theorem frameCoeff_euler {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (f : (E0 n).piece k) (u v w : ℕ) (h : u + v + w + 1 = 2 * n) :
    F.form 0 * frameCoeff F f (mkTri (2 * n) (u + 1) v (by omega)) +
    F.form 1 * frameCoeff F f (mkTri (2 * n) u (v + 1) (by omega)) +
    F.form 2 * frameCoeff F f (mkTri (2 * n) u v (by omega)) = 0 :=
  frameCoeffOf_euler F f u v w h

/-- Reconstruct an element of `(symCotangent N).piece k` from a frame-transformed symmetric
polynomial `Q`. -/
noncomputable def ofFrameSymPolyOf {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (Q : SymPoly) (hQ_deg : Q.IsHomogeneous N)
    (hQ_coeff : ∀ e, Q.coeff e ∈ homogSubmodule (k + 2 * (N : ℤ)))
    (hQ_eul : eulerDeriv F.form Q = 0) : (symCotangent N).piece k :=
  ⟨fun idx ↦ ⟨symCoeffOf N (symSubst F.M Q) idx,
      Submodule.smul_mem _ _ (symSubst_coeff_mem_homogSubmodule F.M hQ_coeff _)⟩,
    by
      have hX0 : eulerDeriv MvPolynomial.X (symSubst F.M Q) = 0 := by
        rw [eulerDerivX_symSubst_M, hQ_eul, map_zero]
      exact (eulerDeriv_eq_zero_iff_of N MvPolynomial.X
        (symSubst_isHomogeneous F.M hQ_deg)).mp hX0⟩

/-- Reconstruct an element of `(E0 n).piece k` from a frame-transformed symmetric polynomial `Q`. -/
noncomputable def ofFrameSymPoly {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (Q : SymPoly) (hQ_deg : Q.IsHomogeneous (2 * n))
    (hQ_coeff : ∀ e, Q.coeff e ∈ homogSubmodule (k + 4 * n))
    (hQ_eul : eulerDeriv F.form Q = 0) : (E0 n).piece k :=
  ofFrameSymPolyOf F Q hQ_deg
    (fun e ↦ by
      rw [show k + 2 * ((2 * n : ℕ) : ℤ) = k + 4 * (n : ℤ) by push_cast; ring]
      exact hQ_coeff e)
    hQ_eul

theorem frameCoeffOf_ofFrameSymPolyOf {a : Fin 3 → ℂ} (F : LinearFrame a) {N : ℕ} {k : ℤ}
    (Q : SymPoly) (hQ_deg : Q.IsHomogeneous N)
    (hQ_coeff : ∀ e, Q.coeff e ∈ homogSubmodule (k + 2 * (N : ℤ)))
    (hQ_eul : eulerDeriv F.form Q = 0) (idx : TriIndex N) :
    frameCoeffOf F (ofFrameSymPolyOf F Q hQ_deg hQ_coeff hQ_eul) idx = symCoeffOf N Q idx := by
  have hP : toSymPolyOf (ofFrameSymPolyOf F Q hQ_deg hQ_coeff hQ_eul).val = symSubst F.M Q := by
    apply MvPolynomial.ext
    intro e
    rw [toSymPolyOf, MvPolynomial.coeff_sum]
    by_cases hsum : e 0 + e 1 + e 2 = N
    · let idx₀ : TriIndex N := mkTri N (e 0) (e 1) (by omega)
      have heq : triExp N idx₀ = e := by
        ext t; fin_cases t
        · rfl
        · rfl
        · change N - e 0 - e 1 = e 2; omega
      rw [Finset.sum_eq_single idx₀]
      · simp only [MvPolynomial.coeff_monomial, heq, ↓reduceIte]
        change (triMultinom N idx₀ : ℂ) •
          ((triMultinom N idx₀ : ℂ)⁻¹ • (symSubst F.M Q).coeff (triExp N idx₀)) = _
        have hne : (triMultinom N idx₀ : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (triMultinom_pos _ _).ne'
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul, heq]
      · intro j _ hj0
        have hne : triExp N j ≠ e := fun hj ↦ by
          apply hj0
          rw [← heq] at hj
          ext
          · have := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 0) hj
            simpa [triExp_zero, triExp_one] using this
          · have := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 1) hj
            simpa [triExp_zero, triExp_one] using this
        simp only [MvPolynomial.coeff_monomial, hne.symm, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ idx₀) h
    · rw [Finset.sum_eq_zero]
      · symm; by_contra hne
        have := symSubst_isHomogeneous F.M hQ_deg hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
          at this
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
        exact hsum this
      · intro j _
        have hne : triExp N j ≠ e := fun hj ↦ by
          apply hsum; rw [← hj]; exact triExp_sum N j
        simp only [MvPolynomial.coeff_monomial, hne.symm, ↓reduceIte]
  rw [frameCoeffOf, hP, symSubst_B_M]

theorem frameCoeff_ofFrameSymPoly {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (Q : SymPoly) (hQ_deg : Q.IsHomogeneous (2 * n))
    (hQ_coeff : ∀ e, Q.coeff e ∈ homogSubmodule (k + 4 * n))
    (hQ_eul : eulerDeriv F.form Q = 0) (idx : TriIndex (2 * n)) :
    frameCoeff F (ofFrameSymPoly F Q hQ_deg hQ_coeff hQ_eul) idx = symCoeff n Q idx :=
  frameCoeffOf_ofFrameSymPolyOf F Q hQ_deg _ hQ_eul idx


/-- A homogeneous polynomial divisible by `linearFormPoly a` in `ℂ[X₀, X₁, X₂]` lies in the
graded submodule `linearFormSubmodule a d`. -/
theorem mem_linearFormSubmodule_of_dvd {a : Fin 3 → ℂ} (F : LinearFrame a)
    {d k : ℤ} {p : (twistedPoly d).piece k} (hdvd : linearFormPoly a ∣ p.val) :
    p ∈ (linearFormSubmodule a d).sub k := by
  rcases hdvd with ⟨r, hr⟩
  have hX0r : MvPolynomial.X 0 * linearSubst F.B r = linearSubst F.B p.val := by
    have := congrArg (linearSubst F.B) hr.symm
    rwa [map_mul, ← F.form_zero, linearSubst_B_form] at this
  have hhom_rB_zero : k + d ≤ 0 → linearSubst F.B r = 0 := by
    intro h0
    ext w
    rw [AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have hne' : (MvPolynomial.X 0 * linearSubst F.B r).coeff (w + Finsupp.single 0 1) ≠ 0 := by
      rw [MvPolynomial.coeff_X_mul']
      have hmem : (0 : Fin 3) ∈ (w + Finsupp.single 0 1).support := by
        rw [Finsupp.mem_support_iff]; simp
      simp only [hmem, ↓reduceIte]
      have hsub : w + Finsupp.single 0 1 - Finsupp.single 0 1 = w := by
        ext t; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rwa [hsub]
    rw [hX0r] at hne'
    have hp_hom : p.val.IsHomogeneous (k + d).toNat := by
      by_cases hneg : k + d < 0
      · have hsub : Subsingleton (HomogPoly (k + d)) := subsingleton_homogPoly_of_neg hneg
        have h0p : (p : HomogPoly (k + d)) = 0 := @Subsingleton.elim (HomogPoly (k + d)) hsub p 0
        rw [show p.val = 0 from congrArg Subtype.val h0p]
        exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ _
      · exact mem_homogSubmodule_iff_isHomogeneous.mp (by
          rw [Int.toNat_of_nonneg (by omega)]; exact p.property)
    have hdeg := linearSubst_isHomogeneous F.B hp_hom hne'
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
      at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one, add_apply, Finsupp.single_apply,
      Fin.reduceEq, ↓reduceIte, add_zero] at hdeg
    omega
  refine ⟨⟨r, ?_⟩, Subtype.ext hr.symm⟩
  intro u hu
  by_cases hpos : 1 ≤ k + d
  · have hp_hom : p.val.IsHomogeneous (k + d).toNat :=
      mem_homogSubmodule_iff_isHomogeneous.mp (by
        rw [Int.toNat_of_nonneg (by omega)]; exact p.property)
    have hhom_rB : (linearSubst F.B r).IsHomogeneous ((k + d).toNat - 1) := by
      rw [show linearSubst F.B r = divXPow 0 1 (MvPolynomial.X 0 ^ 1 * linearSubst F.B r) from
        (divXPow_mul_X_pow 0 1 _).symm, pow_one, hX0r]
      exact divXPow_isHomogeneous (linearSubst_isHomogeneous F.B hp_hom) (by omega)
    have hhom_r : r.IsHomogeneous ((k + d).toNat - 1) := by
      rw [← linearSubst_M_B F r]; exact linearSubst_isHomogeneous F.M hhom_rB
    have hmem := mem_homogSubmodule_iff_isHomogeneous.mpr hhom_r u hu
    omega
  · exfalso
    have hrB0 := hhom_rB_zero (by omega)
    have hr0 : r = 0 := by rw [← linearSubst_M_B F r, hrB0, map_zero]
    exact MvPolynomial.mem_support_iff.mp hu (by rw [hr0, AddMonoidAlgebra.coeff_zero]; rfl)

end Projectivization
