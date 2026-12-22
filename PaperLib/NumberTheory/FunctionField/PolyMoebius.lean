/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.FunctionField.PolyDirichletL
public import PaperLib.NumberTheory.FunctionField.PolyPrimeSums
public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Moebius

import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Square-Times-Squarefree Factorization, Polynomial Möbius Sieve, and Symmetric Reciprocity

Arithmetic factorization and Möbius sieve tools over polynomial rings $\mathbb{F}_q[X]$:

1. **Square-times-squarefree factorization** (`Polynomial.sqPart`, `Polynomial.sqFreePart`):
   constructive decomposition `f = sqPart f ^ 2 * sqFreePart f` for monic polynomials over a field,
   with uniqueness and square/squarefree characterizations.
2. **Polynomial Möbius wrapper** (`Polynomial.monicPolyMoebius`): factored onto the canonical
   `PaperLib.Polynomial.polyMoebius` from
   `PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Moebius`, giving $(-1)^{\omega(f)}$ on
   monic squarefree polynomials and $0$ otherwise, divisor cancellation, coprime multiplicativity,
   and the squarefree indicator sieve.
3. **Symmetric quadratic reciprocity** (`Polynomial.quadDirichletChar_eval_comm`):
   $\chi_A(B) = \chi_B(A)$ for monic $A, B \in \mathbb{F}_q[X]$ when
   $|\mathbb{F}_q| \equiv 1 \pmod{4}$.

## References

* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Chapters 2--3.
-/

public section

open scoped BigOperators

namespace Polynomial

private lemma associated_monicNormalize {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    (C f.leadingCoeff⁻¹ * f).Monic ∧ Associated f (C f.leadingCoeff⁻¹ * f) := by
  refine ⟨by rw [mul_comm]; exact monic_mul_leadingCoeff_inv hf,
    associated_of_dvd_dvd ⟨C f.leadingCoeff⁻¹, by ring⟩ ⟨C f.leadingCoeff, ?_⟩⟩
  calc f = (C f.leadingCoeff⁻¹ * C f.leadingCoeff) * f := by
        rw [← C.map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf), C_1, one_mul]
    _ = (C f.leadingCoeff⁻¹ * f) * C f.leadingCoeff := by ring

/-! ### 1. Square-Times-Squarefree Factorization -/

section SquareSquarefreeFactorization

open UniqueFactorizationMonoid
variable {F : Type*} [Field F]

private lemma monic_of_mem_normalizedFactors [DecidableEq F] {f P : F[X]}
    (hP : P ∈ normalizedFactors f) : P.Monic :=
  (normalize_eq_self_iff_monic (ne_zero_of_mem_normalizedFactors hP)).mp
    (normalize_normalized_factor P hP)

private lemma monic_prod_normalizedFactors_exp [DecidableEq F] {f : F[X]} (e : F[X] → ℕ) :
    (∏ P ∈ (normalizedFactors f).toFinset, P ^ e P).Monic :=
  monic_prod_of_monic _ _ fun P hP ↦
    (monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)).pow (e P)

private lemma squarefree_prod_monic_irreducibles_ens (T : Finset F[X])
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) : Squarefree (∏ P ∈ T, P) := by
  classical
  have hne : (∏ P ∈ T, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P hP ↦ (hT P hP).1.ne_zero
  rw [squarefree_iff_nodup_normalizedFactors hne]
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    obtain ⟨hPm, hPi⟩ := hT P (Finset.mem_insert_self P s)
    have hs_ne : (∏ Q ∈ s, Q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun Q hQ ↦ (hT Q (Finset.mem_insert_of_mem hQ)).1.ne_zero
    rw [Finset.prod_insert hPs, normalizedFactors_mul hPm.ne_zero hs_ne,
      normalizedFactors_irreducible hPi, hPm.normalize_eq_self]
    refine Multiset.nodup_add.mpr ⟨Multiset.nodup_singleton P,
      ih (fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ)) hs_ne,
      Multiset.disjoint_left.mpr fun {Q} hQP hQs ↦ ?_⟩
    rw [Multiset.mem_singleton.mp hQP] at hQs
    obtain ⟨R, hRs, hPR⟩ :=
      (Prime.dvd_finsetProd_iff hPi.prime id).mp (dvd_of_mem_normalizedFactors hQs)
    obtain ⟨hRm, hRi⟩ := hT R (Finset.mem_insert_of_mem hRs)
    exact hPs (eq_of_monic_of_associated hPm hRm (hPi.associated_of_dvd hRi hPR) ▸ hRs)

/-- The monic square part `A` in `f = lc(f) * A^2 * D` (`0` at `f = 0`). -/
noncomputable def sqPart (f : F[X]) : F[X] :=
  let _ := Classical.typeDecidableEq F; let _ := Classical.propDecidable (f = 0)
  if f = 0 then 0 else let M := normalizedFactors f; ∏ P ∈ M.toFinset, P ^ (M.count P / 2)

/-- The monic squarefree part `D` in `f = lc(f) * A^2 * D` (`0` at `f = 0`). -/
noncomputable def sqFreePart (f : F[X]) : F[X] :=
  let _ := Classical.typeDecidableEq F; let _ := Classical.propDecidable (f = 0)
  if f = 0 then 0 else let M := normalizedFactors f; ∏ P ∈ M.toFinset, P ^ (M.count P % 2)

/-- Definitional unfolding of `sqPart`. -/
theorem sqPart_def [DecidableEq F] (f : F[X]) [Decidable (f = 0)] :
    sqPart f = if f = 0 then 0 else
      let M := normalizedFactors f; ∏ P ∈ M.toFinset, P ^ (M.count P / 2) := by
  have h1 : ‹DecidableEq F› = Classical.typeDecidableEq F := Subsingleton.elim _ _
  have h2 : ‹Decidable (f = 0)› = Classical.propDecidable (f = 0) := Subsingleton.elim _ _
  subst h1; subst h2; rfl

/-- Definitional unfolding of `sqFreePart`. -/
theorem sqFreePart_def [DecidableEq F] (f : F[X]) [Decidable (f = 0)] :
    sqFreePart f = if f = 0 then 0 else
      let M := normalizedFactors f; ∏ P ∈ M.toFinset, P ^ (M.count P % 2) := by
  have h1 : ‹DecidableEq F› = Classical.typeDecidableEq F := Subsingleton.elim _ _
  have h2 : ‹Decidable (f = 0)› = Classical.propDecidable (f = 0) := Subsingleton.elim _ _
  subst h1; subst h2; rfl

@[simp, grind =] theorem sqPart_zero : sqPart (0 : F[X]) = 0 := by classical simp [sqPart_def]

@[simp, grind =] theorem sqFreePart_zero : sqFreePart (0 : F[X]) = 0 := by
  classical simp [sqFreePart_def]

@[simp, grind =] theorem sqPart_one : sqPart (1 : F[X]) = 1 := by classical simp [sqPart_def]

@[simp, grind =] theorem sqFreePart_one : sqFreePart (1 : F[X]) = 1 := by
  classical simp [sqFreePart_def]

/-- For nonzero `f`, `sqPart f` is monic. -/
theorem sqPart_monic {f : F[X]} (hf : f ≠ 0) : (sqPart f).Monic := by
  classical rw [sqPart_def, ite_eq_right hf]; exact monic_prod_normalizedFactors_exp _

/-- For nonzero `f`, `sqFreePart f` is monic. -/
theorem sqFreePart_monic {f : F[X]} (hf : f ≠ 0) : (sqFreePart f).Monic := by
  classical rw [sqFreePart_def, ite_eq_right hf]; exact monic_prod_normalizedFactors_exp _

/-- For nonzero `f`, `sqFreePart f` is squarefree. -/
theorem squarefree_sqFreePart {f : F[X]} (hf : f ≠ 0) : Squarefree (sqFreePart f) := by
  classical
  rw [sqFreePart_def, ite_eq_right hf]; set M := normalizedFactors f
  set T := M.toFinset.filter (fun P ↦ M.count P % 2 = 1)
  have hT : ∏ P ∈ T, P ^ (M.count P % 2) = ∏ P ∈ T, P :=
    Finset.prod_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2, pow_one]
  have hnot : ∏ P ∈ M.toFinset.filter (fun P ↦ ¬ M.count P % 2 = 1), P ^ (M.count P % 2) = 1 :=
    Finset.prod_eq_one fun P hP ↦ by
      have := (Finset.mem_filter.mp hP).2; rw [show M.count P % 2 = 0 by omega, pow_zero]
  rw [← Finset.prod_filter_mul_prod_filter_not M.toFinset (fun P ↦ M.count P % 2 = 1)
    (fun P ↦ P ^ (M.count P % 2)), hT, hnot, mul_one]
  refine squarefree_prod_monic_irreducibles_ens T fun P hP ↦ ?_
  have hm := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1
  exact ⟨monic_of_mem_normalizedFactors hm, irreducible_of_normalized_factor P hm⟩

/-- **Explicit square-times-squarefree decomposition**: `sqPart f ^ 2 * sqFreePart f = f`. -/
theorem monic_sq_mul_squarefree_part {f : F[X]} (hf : f.Monic) :
    sqPart f ^ 2 * sqFreePart f = f := by
  classical
  set M := normalizedFactors f
  rw [sqPart_def, ite_eq_right hf.ne_zero, sqFreePart_def, ite_eq_right hf.ne_zero]
  have hA_sq : (∏ P ∈ M.toFinset, P ^ (M.count P / 2)) ^ 2 =
      ∏ P ∈ M.toFinset, P ^ (2 * (M.count P / 2)) := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun P _ ↦ by rw [← pow_mul, mul_comm]
  have hprod : (∏ P ∈ M.toFinset, P ^ (M.count P / 2)) ^ 2 *
      ∏ P ∈ M.toFinset, P ^ (M.count P % 2) = M.prod := by
    rw [hA_sq, ← Finset.prod_mul_distrib]
    refine (Finset.prod_congr rfl fun P _ ↦ ?_).trans (Finset.prod_multiset_count M).symm
    rw [← pow_add, show 2 * (M.count P / 2) + M.count P % 2 = M.count P by omega]
  have hmul_monic : ((∏ P ∈ M.toFinset, P ^ (M.count P / 2)) ^ 2 *
      ∏ P ∈ M.toFinset, P ^ (M.count P % 2)).Monic := by
    rw [hA_sq, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun P _ ↦ (pow_add P _ _).symm]
    exact monic_prod_normalizedFactors_exp _
  rw [hprod] at hmul_monic ⊢
  exact eq_of_monic_of_associated hmul_monic hf (prod_normalizedFactors hf.ne_zero)

/-- Existence of a monic square-times-squarefree factorization `A ^ 2 * D = f` for monic `f`. -/
theorem exists_monic_sq_mul_squarefree {f : F[X]} (hf : f.Monic) :
    ∃ A D : F[X], A.Monic ∧ D.Monic ∧ Squarefree D ∧ A ^ 2 * D = f :=
  ⟨sqPart f, sqFreePart f, sqPart_monic hf.ne_zero, sqFreePart_monic hf.ne_zero,
    squarefree_sqFreePart hf.ne_zero, monic_sq_mul_squarefree_part hf⟩

/-- Uniqueness of the monic square-times-squarefree factorization `A ^ 2 * D`. -/
theorem monic_sq_mul_squarefree_unique' {A₁ A₂ D₁ D₂ : F[X]}
    (hA₁ : A₁.Monic) (hA₂ : A₂.Monic) (hD₁ : D₁.Monic) (hD₂ : D₂.Monic)
    (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂) (heq : A₁ ^ 2 * D₁ = A₂ ^ 2 * D₂) :
    A₁ = A₂ ∧ D₁ = D₂ := by
  classical
  have hfac := congrArg normalizedFactors heq
  rw [normalizedFactors_mul (pow_ne_zero 2 hA₁.ne_zero) hD₁.ne_zero,
    normalizedFactors_mul (pow_ne_zero 2 hA₂.ne_zero) hD₂.ne_zero,
    normalizedFactors_pow, normalizedFactors_pow] at hfac
  have hn₁ := (squarefree_iff_nodup_normalizedFactors hD₁.ne_zero).mp hs₁
  have hn₂ := (squarefree_iff_nodup_normalizedFactors hD₂.ne_zero).mp hs₂
  have hS : normalizedFactors A₁ = normalizedFactors A₂ := by
    ext P; have hc := congrArg (Multiset.count P) hfac
    simp only [Multiset.count_add, Multiset.count_nsmul] at hc
    have := Multiset.nodup_iff_count_le_one.mp hn₁ P
    have := Multiset.nodup_iff_count_le_one.mp hn₂ P; omega
  have hT : normalizedFactors D₁ = normalizedFactors D₂ := by
    ext P; have hc := congrArg (Multiset.count P) hfac
    simp only [Multiset.count_add, Multiset.count_nsmul, hS] at hc; omega
  exact ⟨eq_of_monic_of_associated hA₁ hA₂ ((prod_normalizedFactors hA₁.ne_zero).symm.trans
      (hS ▸ prod_normalizedFactors hA₂.ne_zero)), eq_of_monic_of_associated hD₁ hD₂
      ((prod_normalizedFactors hD₁.ne_zero).symm.trans (hT ▸ prod_normalizedFactors hD₂.ne_zero))⟩

/-- A monic polynomial `f` is a square iff it is the square of a monic polynomial. -/
theorem isSquare_monic_iff_exists_monic_sq {f : F[X]} (hf : f.Monic) :
    IsSquare f ↔ ∃ h : F[X], h.Monic ∧ h ^ 2 = f := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨h, _, hh⟩ ↦ ⟨h, hh ▸ sq h⟩⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hf.ne_zero (by simp [hg, h0])
  have hlc2 : g.leadingCoeff ^ 2 = 1 := by
    have h := congrArg leadingCoeff hg
    rw [hf.leadingCoeff, leadingCoeff_mul, ← sq] at h; exact h.symm
  refine ⟨C g.leadingCoeff⁻¹ * g, (associated_monicNormalize hg0).1, ?_⟩
  rw [mul_pow, ← C_pow, inv_pow, hlc2, inv_one, C_1, one_mul, sq, ← hg]

/-- A monic polynomial `f` is a square iff `sqFreePart f = 1`. -/
theorem isSquare_monic_iff_sqFreePart_eq_one {f : F[X]} (hf : f.Monic) :
    IsSquare f ↔ sqFreePart f = 1 := by
  rw [isSquare_monic_iff_exists_monic_sq hf]
  refine ⟨fun ⟨h, hhm, hh⟩ ↦ (monic_sq_mul_squarefree_unique' (sqPart_monic hf.ne_zero) hhm
      (sqFreePart_monic hf.ne_zero) monic_one (squarefree_sqFreePart hf.ne_zero) squarefree_one
      (by rw [monic_sq_mul_squarefree_part hf, mul_one, hh])).2,
    fun h1 ↦ ⟨sqPart f, sqPart_monic hf.ne_zero, by
      have hd := monic_sq_mul_squarefree_part hf; rwa [h1, mul_one] at hd⟩⟩

/-- If `f` is monic and not a square, then `1 ≤ (sqFreePart f).natDegree`. -/
theorem one_le_natDegree_sqFreePart_of_not_isSquare {f : F[X]} (hf : f.Monic)
    (hnsq : ¬ IsSquare f) : 1 ≤ (sqFreePart f).natDegree :=
  Nat.pos_of_ne_zero fun hdeg ↦ (isSquare_monic_iff_sqFreePart_eq_one hf).not.mp hnsq
    (eq_one_of_monic_natDegree_zero (sqFreePart_monic hf.ne_zero) hdeg)

/-- A monic polynomial `f` is squarefree iff `sqPart f = 1`. -/
theorem sqPart_eq_one_iff_squarefree {f : F[X]} (hf : f.Monic) :
    sqPart f = 1 ↔ Squarefree f := by
  refine ⟨fun h1 ↦ ?_, fun hsf ↦ (monic_sq_mul_squarefree_unique' (sqPart_monic hf.ne_zero)
      monic_one (sqFreePart_monic hf.ne_zero) hf (squarefree_sqFreePart hf.ne_zero) hsf
      (by rw [monic_sq_mul_squarefree_part hf, one_pow, one_mul])).1⟩
  have hd := monic_sq_mul_squarefree_part hf; rw [h1, one_pow, one_mul] at hd
  exact hd ▸ squarefree_sqFreePart hf.ne_zero

end SquareSquarefreeFactorization

/-! ### 2. Polynomial Möbius Function and Divisor Sieve -/

section PolyMoebius

open UniqueFactorizationMonoid
variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Polynomial Möbius function on `Fq[X]`, factored onto `PaperLib.Polynomial.polyMoebius`:
`(-1) ^ (monicIrredDivisors f).card` when `f` is monic and squarefree, and `0` otherwise. -/
@[expose] noncomputable def monicPolyMoebius (f : Fq[X]) : ℂ :=
  let _ := ‹Finite Fq›
  by classical exact if f.Monic then (PaperLib.Polynomial.polyMoebius f : ℂ) else 0

/-- On monic polynomials, `monicPolyMoebius` agrees with `PaperLib.Polynomial.polyMoebius`. -/
theorem monicPolyMoebius_eq_polyMoebius {f : Fq[X]} (hf : f.Monic) :
    monicPolyMoebius f = (PaperLib.Polynomial.polyMoebius f : ℂ) := by
  classical unfold monicPolyMoebius; exact ite_eq_left hf

private lemma card_monicIrredDivisors_eq_polyOmega {f : Fq[X]} (hf : f ≠ 0) :
    (monicIrredDivisors f).card = PaperLib.Polynomial.polyOmega f := by
  classical
  have heq : monicIrredDivisors f = (normalizedFactors f).toFinset := by
    ext P
    rw [mem_monicIrredDivisors hf, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
    exact ⟨fun ⟨hm, hi, hd⟩ ↦ ⟨hi, hm, hd⟩, fun ⟨hi, hm, hd⟩ ↦ ⟨hm, hi, hd⟩⟩
  rw [heq, PaperLib.Polynomial.polyOmega_def, ite_eq_right hf]

/-- Definitional unfolding of `monicPolyMoebius`. -/
theorem monicPolyMoebius_def (f : Fq[X]) [Decidable (f.Monic ∧ Squarefree f)] :
    monicPolyMoebius f =
      if f.Monic ∧ Squarefree f then (-1 : ℂ) ^ (monicIrredDivisors f).card else 0 := by
  classical
  by_cases hm : f.Monic
  · rw [monicPolyMoebius_eq_polyMoebius hm]
    by_cases hs : Squarefree f
    · rw [ite_eq_left (⟨hm, hs⟩ : f.Monic ∧ Squarefree f),
        PaperLib.Polynomial.polyMoebius_of_squarefree hm.ne_zero hs, Int.cast_pow, Int.cast_neg,
        Int.cast_one, ← PaperLib.Polynomial.polyOmega_eq_polyBigOmega_of_squarefree hs,
        card_monicIrredDivisors_eq_polyOmega hm.ne_zero]
    · rw [ite_eq_right (fun h : f.Monic ∧ Squarefree f ↦ hs h.2),
        PaperLib.Polynomial.polyMoebius_eq_zero_of_not_squarefree hs, Int.cast_zero]
  · unfold monicPolyMoebius; dsimp only
    rw [ite_eq_right hm, ite_eq_right (fun h : f.Monic ∧ Squarefree f ↦ hm h.1)]

@[simp, grind =] theorem monicPolyMoebius_of_not_monic {f : Fq[X]} (hf : ¬ f.Monic) :
    monicPolyMoebius f = 0 := by classical simp [monicPolyMoebius_def, hf]

@[simp, grind =] theorem monicPolyMoebius_of_not_squarefree {f : Fq[X]} (hf : ¬ Squarefree f) :
    monicPolyMoebius f = 0 := by classical simp [monicPolyMoebius_def, hf]

/-- Explicit value of `monicPolyMoebius` on monic squarefree polynomials. -/
theorem monicPolyMoebius_of_monic_squarefree {f : Fq[X]} (hm : f.Monic) (hs : Squarefree f) :
    monicPolyMoebius f = (-1 : ℂ) ^ (monicIrredDivisors f).card := by
  classical simp [monicPolyMoebius_def, hm, hs]

@[simp, grind =] theorem monicIrredDivisors_one : monicIrredDivisors (1 : Fq[X]) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro P hP
  have hm := (mem_monicIrredDivisors one_ne_zero).mp hP
  exact hm.2.1.not_isUnit (isUnit_of_dvd_one hm.2.2)

@[simp, grind =] theorem monicPolyMoebius_one : monicPolyMoebius (1 : Fq[X]) = 1 := by
  rw [monicPolyMoebius_eq_polyMoebius monic_one, PaperLib.Polynomial.polyMoebius_one, Int.cast_one]

/-- `‖monicPolyMoebius f‖ ≤ 1` for every `f : Fq[X]`. -/
theorem norm_monicPolyMoebius_le_one (f : Fq[X]) : ‖monicPolyMoebius f‖ ≤ 1 := by
  by_cases hf : f.Monic
  · rw [monicPolyMoebius_eq_polyMoebius hf, Complex.norm_intCast]
    exact_mod_cast PaperLib.Polynomial.abs_polyMoebius_le_one f
  · rw [monicPolyMoebius_of_not_monic hf, norm_zero]; exact zero_le_one

/-- `monicIrredDivisors P = {P}` for any monic irreducible `P`. -/
@[simp, grind =] theorem monicIrredDivisors_irreducible {P : Fq[X]} (hPm : P.Monic)
    (hPi : Irreducible P) : monicIrredDivisors P = {P} := by
  ext Q; rw [mem_monicIrredDivisors hPm.ne_zero, Finset.mem_singleton]
  exact ⟨fun ⟨hQm, hQi, hQP⟩ ↦ eq_of_monic_of_associated hQm hPm (hQi.associated_of_dvd hPi hQP),
    by rintro rfl; exact ⟨hPm, hPi, dvd_rfl⟩⟩

/-- `monicPolyMoebius P = -1` for any monic irreducible `P`. -/
@[simp, grind =] theorem monicPolyMoebius_irreducible {P : Fq[X]} (hPm : P.Monic)
    (hPi : Irreducible P) : monicPolyMoebius P = -1 := by
  rw [monicPolyMoebius_eq_polyMoebius hPm, PaperLib.Polynomial.polyMoebius_irreducible hPi,
    Int.cast_neg, Int.cast_one]

/-- Prime-power evaluation of `monicPolyMoebius`: `1` at `k = 0`, `-1` at `k = 1`, `0` at
`k ≥ 2`. -/
theorem monicPolyMoebius_prime_pow {P : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P) (k : ℕ) :
    monicPolyMoebius (P ^ k) = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  rw [monicPolyMoebius_eq_polyMoebius (hPm.pow k),
    PaperLib.Polynomial.polyMoebius_prime_pow hPi k]
  split_ifs <;> simp

/-- Multiplicativity of `monicPolyMoebius` on monic coprime polynomials. -/
theorem monicPolyMoebius_mul_of_isCoprime {f g : Fq[X]} (hf : f.Monic) (hg : g.Monic)
    (hcop : IsCoprime f g) :
    monicPolyMoebius (f * g) = monicPolyMoebius f * monicPolyMoebius g := by
  rw [monicPolyMoebius_eq_polyMoebius (hf.mul hg), monicPolyMoebius_eq_polyMoebius hf,
    monicPolyMoebius_eq_polyMoebius hg, PaperLib.Polynomial.polyMoebius_mul_of_isCoprime hcop,
    Int.cast_mul]

/-- The product of any subset of `monicIrredDivisors M` divides `M`. -/
theorem prod_dvd_of_subset_monicIrredDivisors {M : Fq[X]} (hM : M ≠ 0)
    {S : Finset Fq[X]} (hS : S ⊆ monicIrredDivisors M) : (∏ P ∈ S, P) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    have hPm := (mem_monicIrredDivisors hM).mp (hS (Finset.mem_insert_self P s))
    have hcop : IsCoprime P (∏ Q ∈ s, Q) := hPm.2.1.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      obtain ⟨Q, hQs, hPQ⟩ := (Prime.dvd_finsetProd_iff hPm.2.1.prime id).mp hdvd
      have hQm := (mem_monicIrredDivisors hM).mp (hS (Finset.mem_insert_of_mem hQs))
      exact hPs
        (eq_of_monic_of_associated hPm.1 hQm.1 (hPm.2.1.associated_of_dvd hQm.2.1 hPQ) ▸ hQs)
    rw [Finset.prod_insert hPs]
    exact hcop.mul_dvd hPm.2.2 (ih fun Q hQ ↦ hS (Finset.mem_insert_of_mem hQ))

/-- **Polynomial Möbius inversion on monic divisors**: for every monic `M : Fq[X]`,
`∑ C ∈ monicDivisors M, monicPolyMoebius C = if M = 1 then 1 else 0`. -/
theorem sum_monicDivisors_monicPolyMoebius {M : Fq[X]} (hM : M.Monic) [Decidable (M = 1)] :
    ∑ C ∈ monicDivisors M, monicPolyMoebius C = if M = 1 then 1 else 0 := by
  have hsum : ∑ C ∈ monicDivisors M, monicPolyMoebius C =
      ((∑ C ∈ monicDivisors M, PaperLib.Polynomial.polyMoebius C : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    exact monicPolyMoebius_eq_polyMoebius ((mem_monicDivisors_of_ne_zero hM.ne_zero).mp hC).1
  rw [hsum, PaperLib.Polynomial.sum_monicDivisors_polyMoebius hM.ne_zero]
  have hdeg : M.natDegree = 0 ↔ M = 1 :=
    ⟨eq_one_of_monic_natDegree_zero hM, by rintro rfl; simp⟩
  by_cases hM1 : M = 1
  · simp [hM1]
  · simp [hM1, mt hdeg.mp hM1]

/-- **Squarefree indicator via `monicPolyMoebius`**: for every monic `M : Fq[X]`,
`∑ C ∈ (monicDivisors M).filter (fun C ↦ C ^ 2 ∣ M), monicPolyMoebius C` equals `1` if
`Squarefree M` and `0` otherwise. -/
theorem sum_monicDivisors_sq_dvd_monicPolyMoebius {M : Fq[X]} (hM : M.Monic)
    [DecidablePred (fun C : Fq[X] ↦ C ^ 2 ∣ M)] [Decidable (Squarefree M)] :
    ∑ C ∈ (monicDivisors M).filter (fun C ↦ C ^ 2 ∣ M), monicPolyMoebius C =
      if Squarefree M then 1 else 0 := by
  have hsum : ∑ C ∈ (monicDivisors M).filter (fun C ↦ C ^ 2 ∣ M), monicPolyMoebius C =
      ((∑ C ∈ (monicDivisors M).filter (fun C ↦ C ^ 2 ∣ M),
        PaperLib.Polynomial.polyMoebius C : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    exact monicPolyMoebius_eq_polyMoebius
      ((mem_monicDivisors_of_ne_zero hM.ne_zero).mp (Finset.mem_filter.mp hC).1).1
  rw [hsum, PaperLib.Polynomial.sum_monicDivisors_sq_dvd_polyMoebius hM.ne_zero]
  split_ifs <;> simp

end PolyMoebius

/-! ### 3. Symmetric Quadratic Reciprocity -/

section QuadraticReciprocity

/-- **Polynomial quadratic reciprocity for `quadDirichletChar`**: when `Nat.card Fq % 4 = 1`,
for monic `A B : Fq[X]`,
`dirichletEval (quadDirichletChar A) B = dirichletEval (quadDirichletChar B) A`. -/
theorem quadDirichletChar_eval_comm {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) {A B : Fq[X]} (hA : A.Monic) (hB : B.Monic) :
    dirichletEval (quadDirichletChar A) B = dirichletEval (quadDirichletChar B) A := by
  have hq_odd : ¬ 2 ∣ Nat.card Fq := fun hd ↦ by omega
  have hsym : powerResidueSym 2 B A = powerResidueSym 2 A B := by
    rw [powerResidueSym_quadratic_reciprocity hq_odd hB hA,
      show (Nat.card Fq - 1) / 2 = 2 * ((Nat.card Fq - 1) / 4) by omega,
      mul_assoc, mul_assoc, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [quadDirichletChar_eval_of_monic hq_odd hA B,
    quadDirichletChar_eval_of_monic hq_odd hB A, hsym]

end QuadraticReciprocity


end Polynomial
