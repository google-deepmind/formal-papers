/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import TauCeti.RingTheory.ReesAlgebra.Grading

import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# Functoriality, Specializations, Veronese Subalgebras, and Permanence of Rees Algebras

For an ideal `I` of a commutative ring `R`, Mathlib defines the Rees algebra `reesAlgebra I` as the
`R`-subalgebra of `R[X]` consisting of polynomials whose `n`-th coefficient lies in `I ^ n`, and
`TauCeti.RingTheory.ReesAlgebra.Grading` equips it with its internal `ℕ`-grading
`reesAlgebra.grade I`. This module establishes:

1. **Boundary and lattice laws**: `reesAlgebra_bot`, `reesAlgebra.botEquiv`, `reesAlgebra_top`,
   `reesAlgebra.topEquiv`, monotonicity (`reesAlgebra.mono`, `reesAlgebra.inclusionAlgHom`),
   intersection laws (`reesAlgebra.le_inf`, `reesAlgebra.inf_eq_iff`,
   `reesAlgebra.inf_eq_of_isCoprime`), and the non-coprime strict containment witness in
   `MvPolynomial (Fin 2) ℤ`.
2. **Graded functoriality**: `reesAlgebra.mapRingHom`, `reesAlgebra.mapGradedRingHom`,
   `reesAlgebra.mapAlgHom`, identity and composition laws, injectivity and surjectivity criteria,
   `reesAlgebra.equivOfRingEquiv`, and `reesAlgebra.congr`.
3. **Scalar specializations**: `reesAlgebra.eval`, `reesAlgebra.evalZero` with kernel equal to
   `(HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).toIdeal` inducing
   `reesAlgebra.quotientIrrelevantEquiv`, and `reesAlgebra.evalOne` mapping the irrelevant ideal
   onto `I`.
4. **Veronese subalgebras and permanence**: `reesAlgebra.veroneseSubalgebra`,
   `reesAlgebra.veroneseExpand`, `reesAlgebra.veroneseEquiv`, permanence equivalences
   `nontrivial_reesAlgebra_iff`, `isReduced_reesAlgebra_iff`, and `isDomain_reesAlgebra_iff`, unit
   characterization `isUnit_reesAlgebra_iff` and `reesAlgebra.unitsEquiv` over integral domains, and
   `[Nontrivial]` witnesses over `ℤ` and `ZMod 4`.

## Main declarations

* `reesAlgebra_bot`, `reesAlgebra.botEquiv`, `reesAlgebra_top`, `reesAlgebra.topEquiv`,
  `reesAlgebra.mono`, `reesAlgebra.inclusionAlgHom`, `reesAlgebra.le_inf`,
  `reesAlgebra.inf_eq_iff`, `reesAlgebra.inf_eq_of_isCoprime`,
  `reesAlgebra.reesAlgebra_inf_lt_mvPolynomial`, `reesAlgebra.exists_reesAlgebra_inf_lt`.
* `reesAlgebra.map_mem_reesAlgebra`, `reesAlgebra.mapRingHom`, `reesAlgebra.mapGradedRingHom`,
  `reesAlgebra.mapAlgHom`, `reesAlgebra.mapRingHom_mem_grade`, `reesAlgebra.mapRingHom_id`,
  `reesAlgebra.mapRingHom_comp`, `reesAlgebra.mapRingHom_injective`,
  `reesAlgebra.mapRingHom_surjective`, `reesAlgebra.equivOfRingEquiv`, `reesAlgebra.congr`.
* `reesAlgebra.eval`, `reesAlgebra.evalZero`, `reesAlgebra.ker_evalZero_eq_irrelevant`,
  `reesAlgebra.quotientIrrelevantEquiv`, `reesAlgebra.evalOne`,
  `reesAlgebra.map_evalOne_irrelevant`.
* `reesAlgebra.veroneseSubalgebra`, `reesAlgebra.expand_mem_reesAlgebra`,
  `reesAlgebra.veroneseExpand`, `reesAlgebra.veroneseEquiv`, `reesAlgebra.instNontrivial`,
  `reesAlgebra.instIsReduced`, `reesAlgebra.instIsDomain`, `nontrivial_reesAlgebra_iff`,
  `isReduced_reesAlgebra_iff`, `isDomain_reesAlgebra_iff`, `isUnit_reesAlgebra_iff`,
  `reesAlgebra.unitsEquiv`.
-/

public section

open Polynomial

/-! ### Boundary identifications and lattice laws -/

section BoundaryTopLevel

/-- The Rees algebra of `(⊥ : Ideal R)` is the bottom scalar `R`-subalgebra of `R[X]`. -/
@[simp]
theorem reesAlgebra_bot (R : Type*) [CommRing R] : reesAlgebra (⊥ : Ideal R) = ⊥ := by
  refine le_antisymm (fun f hf ↦ Algebra.mem_bot.mpr ⟨f.coeff 0, ?_⟩) bot_le
  ext n; rw [Polynomial.algebraMap_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · exact coeff_C_zero
  · rw [coeff_C_of_ne_zero hn]
    have hmem : f.coeff n ∈ (0 : Ideal R) ^ n := (mem_reesAlgebra_iff ⊥ f).mp hf n
    rw [zero_pow hn] at hmem
    exact (Ideal.mem_bot.mp hmem).symm

/-- The Rees algebra of `(⊤ : Ideal R)` is the full polynomial algebra `⊤` inside `R[X]`. -/
@[simp]
theorem reesAlgebra_top (R : Type*) [CommRing R] : reesAlgebra (⊤ : Ideal R) = ⊤ := by
  ext f; simp only [mem_reesAlgebra_iff, Algebra.mem_top, iff_true]
  intro n; rw [← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]; exact Submodule.mem_top

end BoundaryTopLevel

namespace reesAlgebra

section LatticeAndBoundary

variable {R : Type*} [CommRing R]

private lemma coeff_eq_zero_of_mem_bot {f : reesAlgebra (⊥ : Ideal R)} {n : ℕ} (hn : n ≠ 0) :
    (f : R[X]).coeff n = 0 := by
  have hmem : (f : R[X]).coeff n ∈ (0 : Ideal R) ^ n :=
    (mem_reesAlgebra_iff ⊥ f.val).mp f.property n
  rw [zero_pow hn] at hmem; exact Ideal.mem_bot.mp hmem

variable (R) in
/-- Canonical `R`-algebra isomorphism `reesAlgebra (⊥ : Ideal R) ≃ₐ[R] R` via constant terms. -/
noncomputable def botEquiv : reesAlgebra (⊥ : Ideal R) ≃ₐ[R] R where
  toFun f := (f : R[X]).coeff 0
  invFun r := algebraMap R (reesAlgebra (⊥ : Ideal R)) r
  left_inv f := by
    ext n; rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · exact coeff_C_zero
    · rw [coeff_C_of_ne_zero hn, coeff_eq_zero_of_mem_bot hn]
  right_inv r := by simp only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, coeff_C_zero]
  map_mul' f g := by rw [Subalgebra.coe_mul, mul_coeff_zero]
  map_add' f g := by rw [Subalgebra.coe_add, coeff_add]
  map_smul' r f := by
    rw [SetLike.val_smul, smul_eq_C_mul, mul_coeff_zero, coeff_C_zero, smul_eq_mul]

@[simp, grind =]
theorem botEquiv_apply (f : reesAlgebra (⊥ : Ideal R)) : botEquiv R f = (f : R[X]).coeff 0 := (rfl)

@[simp, grind =]
theorem botEquiv_symm_apply (r : R) :
    (botEquiv R).symm r = algebraMap R (reesAlgebra (⊥ : Ideal R)) r := (rfl)

variable (R) in
/-- Canonical `R`-algebra isomorphism `reesAlgebra (⊤ : Ideal R) ≃ₐ[R] R[X]`. -/
noncomputable def topEquiv : reesAlgebra (⊤ : Ideal R) ≃ₐ[R] R[X] where
  toFun f := (f : R[X])
  invFun p := ⟨p, (reesAlgebra_top R).symm ▸ Algebra.mem_top⟩
  left_inv f := Subtype.ext (rfl : (f : R[X]) = f)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem topEquiv_apply (f : reesAlgebra (⊤ : Ideal R)) : topEquiv R f = (f : R[X]) := (rfl)

theorem topEquiv_symm_apply (p : R[X]) :
    (topEquiv R).symm p = ⟨p, (reesAlgebra_top R).symm ▸ Algebra.mem_top⟩ := (rfl)

@[simp, grind =]
theorem coe_topEquiv_symm_apply (p : R[X]) : ((topEquiv R).symm p : R[X]) = p := (rfl)

/-- Ideal inclusion induces inclusion of Rees subalgebras inside `R[X]`. -/
theorem mono {I J : Ideal R} (h : I ≤ J) : reesAlgebra I ≤ reesAlgebra J :=
  fun _ hf n ↦ Ideal.pow_right_mono h n (hf n)

/-- Canonical `R`-algebra inclusion `reesAlgebra I →ₐ[R] reesAlgebra J` associated to `I ≤ J`. -/
noncomputable def inclusionAlgHom {I J : Ideal R} (h : I ≤ J) :
    reesAlgebra I →ₐ[R] reesAlgebra J := Subalgebra.inclusion (mono h)

theorem inclusionAlgHom_def {I J : Ideal R} (h : I ≤ J) :
    inclusionAlgHom h = Subalgebra.inclusion (mono h) := (rfl)

@[simp, grind =]
theorem coe_inclusionAlgHom {I J : Ideal R} (h : I ≤ J) (f : reesAlgebra I) :
    (inclusionAlgHom h f : R[X]) = (f : R[X]) := (rfl)

@[simp]
theorem inclusionAlgHom_refl (I : Ideal R) :
    inclusionAlgHom (le_refl I) = AlgHom.id R (reesAlgebra I) := (rfl)

/-- Composition of `reesAlgebra.inclusionAlgHom` maps agrees with the transitive inclusion. -/
theorem inclusionAlgHom_comp {I J K : Ideal R} (hIJ : I ≤ J) (hJK : J ≤ K) :
    (inclusionAlgHom hJK).comp (inclusionAlgHom hIJ) = inclusionAlgHom (hIJ.trans hJK) := (rfl)

/-- The `R`-algebra inclusion `reesAlgebra.inclusionAlgHom h` is injective. -/
theorem inclusionAlgHom_injective {I J : Ideal R} (h : I ≤ J) :
    Function.Injective (inclusionAlgHom h) := Subalgebra.inclusion_injective (mono h)

/-- Canonical `R`-algebra congruence `reesAlgebra I ≃ₐ[R] reesAlgebra J` induced by `I = J`. -/
noncomputable def congr {I J : Ideal R} (h : I = J) : reesAlgebra I ≃ₐ[R] reesAlgebra J :=
  AlgEquiv.ofAlgHom (inclusionAlgHom h.le) (inclusionAlgHom h.ge) (by ext; rfl) (by ext; rfl)

theorem congr_def {I J : Ideal R} (h : I = J) :
    congr h = AlgEquiv.ofAlgHom (inclusionAlgHom h.le) (inclusionAlgHom h.ge)
      (by ext; rfl) (by ext; rfl) := (rfl)

@[simp, grind =]
theorem coe_congr_apply {I J : Ideal R} (h : I = J) (f : reesAlgebra I) :
    (congr h f : R[X]) = (f : R[X]) := (rfl)

@[grind =]
theorem coe_congr_symm_apply {I J : Ideal R} (h : I = J) (g : reesAlgebra J) :
    ((congr h).symm g : R[X]) = (g : R[X]) := (rfl)

@[simp]
theorem congr_symm {I J : Ideal R} (h : I = J) : (congr h).symm = congr h.symm := (rfl)

@[simp]
theorem congr_refl (I : Ideal R) : congr (rfl : I = I) = AlgEquiv.refl := (rfl)

/-- The Rees algebra of `I ⊓ J` is contained in `reesAlgebra I ⊓ reesAlgebra J`. -/
theorem le_inf (I J : Ideal R) : reesAlgebra (I ⊓ J) ≤ reesAlgebra I ⊓ reesAlgebra J :=
  fun _ hf ↦ ⟨mono inf_le_left hf, mono inf_le_right hf⟩

/-- `reesAlgebra (I ⊓ J) = reesAlgebra I ⊓ reesAlgebra J` holds if and only if
`(I ⊓ J) ^ n = I ^ n ⊓ J ^ n` for every `n : ℕ`. -/
theorem inf_eq_iff (I J : Ideal R) :
    reesAlgebra (I ⊓ J) = reesAlgebra I ⊓ reesAlgebra J ↔
      ∀ n : ℕ, (I ⊓ J) ^ n = I ^ n ⊓ J ^ n := by
  constructor
  · intro h n
    refine le_antisymm
      (fun a ha ↦ ⟨Ideal.pow_right_mono inf_le_left n ha, Ideal.pow_right_mono inf_le_right n ha⟩)
      fun a ⟨haI, haJ⟩ ↦ ?_
    have hmem : monomial n a ∈ (reesAlgebra I ⊓ reesAlgebra J : Subalgebra R R[X]) :=
      ⟨monomial_mem.mpr haI, monomial_mem.mpr haJ⟩
    rw [← h] at hmem; exact monomial_mem.mp hmem
  · refine fun h ↦ le_antisymm (le_inf I J) ?_
    rintro f ⟨hfI, hfJ⟩ n
    exact (h n).symm ▸ ⟨(mem_reesAlgebra_iff I f).mp hfI n, (mem_reesAlgebra_iff J f).mp hfJ n⟩

/-- For coprime ideals `I` and `J`, `reesAlgebra (I ⊓ J) = reesAlgebra I ⊓ reesAlgebra J`. -/
theorem inf_eq_of_isCoprime {I J : Ideal R} (h : IsCoprime I J) :
    reesAlgebra (I ⊓ J) = reesAlgebra I ⊓ reesAlgebra J := by
  rw [inf_eq_iff]; intro n
  rw [← Ideal.mul_eq_inf_of_isCoprime h, mul_pow, Ideal.mul_eq_inf_of_isCoprime h.pow]

end LatticeAndBoundary

/-! ### Non-coprime strict containment witness in `MvPolynomial (Fin 2) ℤ` -/

section NonCoprimeWitness

private def mvVanishingIdeal (P : (Fin 2 →₀ ℕ) → Prop)
    (hP : ∀ a b : Fin 2 →₀ ℕ, P (a + b) → P b) : Ideal (MvPolynomial (Fin 2) ℤ) where
  carrier := { g | ∀ d : Fin 2 →₀ ℕ, P d → g.coeff d = 0 }
  add_mem' {g₁ g₂} hg₁ hg₂ d hd := by simp [hg₁ d hd, hg₂ d hd]
  zero_mem' _ _ := by simp
  smul_mem' p g hg d hd := by
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    exact Finset.sum_eq_zero fun x hx ↦
      by rw [hg x.2 (hP x.1 x.2 (Finset.mem_antidiagonal.mp hx ▸ hd)), mul_zero]

private def mvLowDegIdeal (k : ℕ) : Ideal (MvPolynomial (Fin 2) ℤ) :=
  mvVanishingIdeal (fun d ↦ d 0 + d 1 < k) fun a b h ↦ by simp only [add_apply] at h; omega

private lemma span_sq_inf_span_mul_le_mvLowDegIdeal_three :
    Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℤ)) ⊓
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℤ)) ≤
        mvLowDegIdeal 3 := by
  have hI : Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} :
      Set (MvPolynomial (Fin 2) ℤ)) ≤
      mvVanishingIdeal (fun d ↦ d 0 < 2 ∧ d 1 < 2) (fun a b h ↦ by
        simp only [add_apply] at h; omega) := by
    rw [Ideal.span_le]
    rintro g (rfl | rfl) d ⟨h0, h1⟩ <;> rw [MvPolynomial.coeff_X_pow] <;> split_ifs with heq
    · subst heq; simp at h0
    · rfl
    · subst heq; simp at h1
    · rfl
  have hJ : Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℤ)) ≤
      mvVanishingIdeal (fun d ↦ d 0 = 0 ∨ d 1 = 0) (fun a b h ↦ by
        simp only [add_apply] at h; omega) := by
    rw [Ideal.span_le]; rintro g rfl d hd
    have hmon : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, MvPolynomial.coeff_monomial]; split_ifs with heq
    · subst heq; simp at hd
    · rfl
  intro g ⟨hgI, hgJ⟩ d hd
  exact if hlow : d 0 < 2 ∧ d 1 < 2 then hI hgI d hlow else hJ hgJ d (by omega)

private lemma mvLowDegIdeal_three_sq_le_six : (mvLowDegIdeal 3) ^ 2 ≤ mvLowDegIdeal 6 := by
  rw [sq, Submodule.mul_le]; intro f hf g hg d hd; rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  have hdeg : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) = d 0 + d 1 := by
    have h0 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 0) hsum
    have h1 := congr_arg (fun m : Fin 2 →₀ ℕ ↦ m 1) hsum
    simp only [add_apply] at h0 h1; omega
  by_cases hx1 : x.1 0 + x.1 1 < 3
  · rw [hf x.1 hx1, zero_mul]
  · rw [hg x.2 (by omega), mul_zero]

/-- In `MvPolynomial (Fin 2) ℤ`, `monomial 2 (X 0 ^ 2 * X 1 ^ 2)` belongs to
`reesAlgebra (span {X 0 ^ 2, X 1 ^ 2}) ⊓ reesAlgebra (span {X 0 * X 1})`. -/
theorem monomial_two_mem_inf_mvPolynomial :
    Polynomial.monomial 2 (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) ∈
      reesAlgebra (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}) ⊓
        reesAlgebra (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}) := by
  refine ⟨monomial_mem.mpr ?_, monomial_mem.mpr ?_⟩
  · rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · have hpow : (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) =
        (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 := by ring
    exact hpow ▸ Ideal.pow_mem_pow (Ideal.subset_span rfl) 2

/-- In `MvPolynomial (Fin 2) ℤ`, `monomial 2 (X 0 ^ 2 * X 1 ^ 2)` does not belong to
`reesAlgebra (span {X 0 ^ 2, X 1 ^ 2} ⊓ span {X 0 * X 1})`. -/
theorem monomial_two_notMem_reesAlgebra_inf_mvPolynomial :
    Polynomial.monomial 2 (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) ∉
      reesAlgebra
        (Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} :
            Set (MvPolynomial (Fin 2) ℤ)) ⊓
          Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}) := by
  intro hmem
  have hlow := mvLowDegIdeal_three_sq_le_six
    (Ideal.pow_right_mono span_sq_inf_span_mul_le_mvLowDegIdeal_three 2 (monomial_mem.mp hmem))
  let d22 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
  have hzero := hlow d22 (by simp [d22])
  have hone :
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).coeff d22 = 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  exact one_ne_zero (hone.symm.trans hzero)

/-- Explicit non-coprime strict containment `reesAlgebra (I ⊓ J) < reesAlgebra I ⊓ reesAlgebra J`
in `MvPolynomial (Fin 2) ℤ` for `I = span {X 0 ^ 2, X 1 ^ 2}` and `J = span {X 0 * X 1}`. -/
theorem reesAlgebra_inf_lt_mvPolynomial :
    reesAlgebra
        (Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} :
            Set (MvPolynomial (Fin 2) ℤ)) ⊓
          Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}) <
      reesAlgebra (Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}) ⊓
        reesAlgebra (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}) :=
  lt_of_le_not_ge (le_inf _ _) fun hge ↦
    monomial_two_notMem_reesAlgebra_inf_mvPolynomial (hge monomial_two_mem_inf_mvPolynomial)

/-- Over `MvPolynomial (Fin 2) ℤ`, there exist ideals `I` and `J` for which
`reesAlgebra (I ⊓ J) < reesAlgebra I ⊓ reesAlgebra J`. -/
theorem exists_reesAlgebra_inf_lt :
    ∃ I J : Ideal (MvPolynomial (Fin 2) ℤ),
      reesAlgebra (I ⊓ J) < reesAlgebra I ⊓ reesAlgebra J :=
  ⟨_, _, reesAlgebra_inf_lt_mvPolynomial⟩

end NonCoprimeWitness

/-! ### Graded functoriality along ideal-compatible homomorphisms -/

section Functoriality

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma map_pow_mem_of_le_comap {I : Ideal R} {J : Ideal S} (φ : R →+* S)
    (h : I ≤ J.comap φ) {n : ℕ} {a : R} (ha : a ∈ I ^ n) : φ a ∈ J ^ n := by
  have hmap : (I ^ n).map φ ≤ J ^ n :=
    Ideal.map_pow φ I n ▸ Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) n
  exact hmap (Ideal.mem_map_of_mem φ ha)

/-- If `φ : R →+* S` satisfies `I ≤ J.comap φ`, then coefficientwise polynomial mapping carries
`reesAlgebra I` into `reesAlgebra J`. -/
theorem map_mem_reesAlgebra {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ)
    (f : reesAlgebra I) : (f : R[X]).map φ ∈ reesAlgebra J := by
  rw [mem_reesAlgebra_iff]
  exact fun n ↦
    coeff_map φ n ▸ map_pow_mem_of_le_comap φ h ((mem_reesAlgebra_iff I f.val).mp f.property n)

/-- Ring homomorphism `reesAlgebra I →+* reesAlgebra J` induced by `φ : R →+* S` satisfying
`I ≤ J.comap φ`. -/
noncomputable def mapRingHom {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ) :
    reesAlgebra I →+* reesAlgebra J :=
  ((Polynomial.mapRingHom φ).comp (reesAlgebra I).val.toRingHom).codRestrict
    (reesAlgebra J).toSubring (map_mem_reesAlgebra φ h)

theorem mapRingHom_def {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ) :
    mapRingHom φ h = ((Polynomial.mapRingHom φ).comp (reesAlgebra I).val.toRingHom).codRestrict
      (reesAlgebra J).toSubring (map_mem_reesAlgebra φ h) := (rfl)

@[simp, grind =]
theorem coe_mapRingHom_apply {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ)
    (f : reesAlgebra I) : (mapRingHom φ h f : S[X]) = (f : R[X]).map φ := (rfl)

@[simp, grind =]
theorem mapRingHom_monomialDegreeOne {I : Ideal R} {J : Ideal S} (φ : R →+* S)
    (h : I ≤ J.comap φ) {a : R} (ha : a ∈ I) :
    mapRingHom φ h (monomialDegreeOne ha) = monomialDegreeOne (Ideal.mem_comap.mp (h ha)) := by
  ext1; rw [coe_mapRingHom_apply, coe_monomialDegreeOne, coe_monomialDegreeOne,
    Polynomial.map_monomial]

@[simp]
theorem mapRingHom_algebraMap {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ)
    (r : R) : mapRingHom φ h (algebraMap R (reesAlgebra I) r) =
      algebraMap S (reesAlgebra J) (φ r) := by ext1; simp

/-- `reesAlgebra.mapRingHom φ h` carries `reesAlgebra.grade I n` into `reesAlgebra.grade J n`. -/
theorem mapRingHom_mem_grade {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ)
    {n : ℕ} {f : reesAlgebra I} (hf : f ∈ grade I n) : mapRingHom φ h f ∈ grade J n := by
  obtain ⟨r, hr, hrf⟩ := mem_grade_iff.mp hf
  refine mem_grade_iff.mpr ⟨φ r, map_pow_mem_of_le_comap φ h hr, ?_⟩
  rw [coe_mapRingHom_apply, ← hrf, Polynomial.map_monomial]

/-- Graded ring homomorphism `reesAlgebra.grade I →+*ᵍ reesAlgebra.grade J` induced by `φ : R →+* S`
with `I ≤ J.comap φ`. -/
noncomputable def mapGradedRingHom {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ) :
    grade I →+*ᵍ grade J where
  toRingHom := mapRingHom φ h
  map_mem := mapRingHom_mem_grade φ h

theorem mapGradedRingHom_def {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ) :
    mapGradedRingHom φ h = ⟨mapRingHom φ h, mapRingHom_mem_grade φ h⟩ := (rfl)

@[simp, grind =]
theorem mapGradedRingHom_apply {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ)
    (f : reesAlgebra I) : mapGradedRingHom φ h f = mapRingHom φ h f := (rfl)

@[simp]
theorem mapGradedRingHom_toRingHom {I : Ideal R} {J : Ideal S} (φ : R →+* S) (h : I ≤ J.comap φ) :
    (mapGradedRingHom φ h).toRingHom = mapRingHom φ h := (rfl)

/-- Functorial identity law for `reesAlgebra.mapRingHom`. -/
@[simp]
theorem mapRingHom_id {I : Ideal R} (h : I ≤ I.comap (RingHom.id R) := le_rfl) :
    mapRingHom (RingHom.id R) h = RingHom.id (reesAlgebra I) :=
  RingHom.ext fun _ ↦ Subtype.ext Polynomial.map_id

@[simp]
theorem mapGradedRingHom_id {I : Ideal R} (h : I ≤ I.comap (RingHom.id R) := le_rfl) :
    mapGradedRingHom (RingHom.id R) h = GradedRingHom.id (grade I) :=
  GradedRingHom.ext fun f ↦ DFunLike.congr_fun (mapRingHom_id h) f

section Comp

variable {T : Type*} [CommRing T]

/-- Functorial composition law for `reesAlgebra.mapRingHom`. -/
theorem mapRingHom_comp {I : Ideal R} {J : Ideal S} {K : Ideal T}
    (φ : R →+* S) (hIJ : I ≤ J.comap φ) (ψ : S →+* T) (hJK : J ≤ K.comap ψ)
    (hIK : I ≤ K.comap (ψ.comp φ) := hIJ.trans (Ideal.comap_mono hJK)) :
    (mapRingHom ψ hJK).comp (mapRingHom φ hIJ) = mapRingHom (ψ.comp φ) hIK :=
  RingHom.ext fun _ ↦ Subtype.ext <| by
    rw [RingHom.comp_apply, coe_mapRingHom_apply, coe_mapRingHom_apply, coe_mapRingHom_apply,
      Polynomial.map_map]

/-- Functorial composition law for `reesAlgebra.mapGradedRingHom`. -/
theorem mapGradedRingHom_comp {I : Ideal R} {J : Ideal S} {K : Ideal T}
    (φ : R →+* S) (hIJ : I ≤ J.comap φ) (ψ : S →+* T) (hJK : J ≤ K.comap ψ)
    (hIK : I ≤ K.comap (ψ.comp φ) := hIJ.trans (Ideal.comap_mono hJK)) :
    (mapGradedRingHom ψ hJK).comp (mapGradedRingHom φ hIJ) = mapGradedRingHom (ψ.comp φ) hIK :=
  GradedRingHom.ext fun f ↦ DFunLike.congr_fun (mapRingHom_comp φ hIJ ψ hJK hIK) f

end Comp

/-- If `φ : R →+* S` is injective, then `reesAlgebra.mapRingHom φ h` is injective. -/
theorem mapRingHom_injective {I : Ideal R} {J : Ideal S} {φ : R →+* S} (h : I ≤ J.comap φ)
    (hφ : Function.Injective φ) : Function.Injective (mapRingHom φ h) :=
  fun _ _ hfg ↦ Subtype.ext (Polynomial.map_injective φ hφ (congr_arg Subtype.val hfg))

private lemma exists_mem_of_mem_map_of_surjective {K : Ideal R} {φ : R →+* S}
    (hφ : Function.Surjective φ) {b : S} (hb : b ∈ K.map φ) : ∃ a ∈ K, φ a = b := by
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact ⟨a, ha, rfl⟩
  | zero => exact ⟨0, K.zero_mem, map_zero φ⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, ha₁, rfl⟩ := hx; obtain ⟨a₂, ha₂, rfl⟩ := hy
    exact ⟨a₁ + a₂, K.add_mem ha₁ ha₂, map_add φ a₁ a₂⟩
  | smul s x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hφ s
    exact ⟨r * a, K.mul_mem_left r ha, map_mul φ r a⟩

/-- If `φ : R →+* S` is surjective and `I.map φ = J`, then `reesAlgebra.mapRingHom φ h` is
surjective. -/
theorem mapRingHom_surjective {I : Ideal R} {J : Ideal S} {φ : R →+* S} (h : I ≤ J.comap φ)
    (hφ : Function.Surjective φ) (hIJ : I.map φ = J) : Function.Surjective (mapRingHom φ h) := by
  classical
  intro g
  have hlift : ∀ n : ℕ, ∃ a ∈ I ^ n, φ a = (g : S[X]).coeff n := fun n ↦
    exists_mem_of_mem_map_of_surjective hφ
      (by rw [Ideal.map_pow, hIJ]; exact (mem_reesAlgebra_iff J g.val).mp g.property n)
  choose a ha hφa using hlift
  refine ⟨∑ n ∈ (g : S[X]).support, ⟨monomial n (a n), monomial_mem.mpr (ha n)⟩, Subtype.ext ?_⟩
  rw [coe_mapRingHom_apply, AddSubmonoidClass.coe_finsetSum, Polynomial.map_sum]
  conv_rhs => rw [Polynomial.as_sum_support (g : S[X])]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.map_monomial, hφa n]

private lemma le_comap_symm_of_map_eq {I : Ideal R} {J : Ideal S} (e : R ≃+* S)
    (h : I.map (e : R →+* S) = J) : J ≤ I.comap (e.symm : S →+* R) := by
  rw [← h, Ideal.map_le_iff_le_comap]; intro x hx; simp [hx]

/-- Ring isomorphism `reesAlgebra I ≃+* reesAlgebra J` induced by `e : R ≃+* S` with
`I.map (e : R →+* S) = J`. -/
noncomputable def equivOfRingEquiv {I : Ideal R} {J : Ideal S} (e : R ≃+* S)
    (h : I.map (e : R →+* S) = J) : reesAlgebra I ≃+* reesAlgebra J :=
  RingEquiv.ofRingHom
    (mapRingHom (e : R →+* S) (Ideal.map_le_iff_le_comap.mp h.le))
    (mapRingHom (e.symm : S →+* R) (le_comap_symm_of_map_eq e h))
    (RingHom.ext fun _ ↦ Subtype.ext <| by
      rw [RingHom.comp_apply, coe_mapRingHom_apply, coe_mapRingHom_apply, Polynomial.map_map]; simp)
    (RingHom.ext fun _ ↦ Subtype.ext <| by
      rw [RingHom.comp_apply, coe_mapRingHom_apply, coe_mapRingHom_apply, Polynomial.map_map]; simp)

theorem equivOfRingEquiv_def {I : Ideal R} {J : Ideal S} (e : R ≃+* S)
    (h : I.map (e : R →+* S) = J) :
    (equivOfRingEquiv e h : reesAlgebra I →+* reesAlgebra J) =
      mapRingHom (e : R →+* S) (Ideal.map_le_iff_le_comap.mp h.le) := (rfl)

@[simp, grind =]
theorem coe_equivOfRingEquiv_apply {I : Ideal R} {J : Ideal S} (e : R ≃+* S)
    (h : I.map (e : R →+* S) = J) (f : reesAlgebra I) :
    (equivOfRingEquiv e h f : S[X]) = (f : R[X]).map (e : R →+* S) := (rfl)

@[simp, grind =]
theorem coe_equivOfRingEquiv_symm_apply {I : Ideal R} {J : Ideal S} (e : R ≃+* S)
    (h : I.map (e : R →+* S) = J) (g : reesAlgebra J) :
    ((equivOfRingEquiv e h).symm g : R[X]) = (g : S[X]).map (e.symm : S →+* R) := (rfl)

@[simp]
theorem equivOfRingEquiv_refl (I : Ideal R) :
    equivOfRingEquiv (RingEquiv.refl R) (Ideal.map_id I) = RingEquiv.refl (reesAlgebra I) :=
  RingEquiv.ext fun _ ↦ Subtype.ext Polynomial.map_id

section AlgebraMap

variable [Algebra R S]

/-- Induced `R`-algebra homomorphism `reesAlgebra I →ₐ[R] reesAlgebra J` when
`I ≤ J.comap (algebraMap R S)`. -/
noncomputable def mapAlgHom {I : Ideal R} {J : Ideal S} (h : I ≤ J.comap (algebraMap R S)) :
    reesAlgebra I →ₐ[R] reesAlgebra J where
  __ := mapRingHom (algebraMap R S) h
  commutes' _ := by ext1; simp

theorem mapAlgHom_def {I : Ideal R} {J : Ideal S} (h : I ≤ J.comap (algebraMap R S)) :
    (mapAlgHom h).toRingHom = mapRingHom (algebraMap R S) h := (rfl)

@[simp, grind =]
theorem coe_mapAlgHom_apply {I : Ideal R} {J : Ideal S} (h : I ≤ J.comap (algebraMap R S))
    (f : reesAlgebra I) : (mapAlgHom h f : S[X]) = (f : R[X]).map (algebraMap R S) := (rfl)

@[simp, grind =]
theorem mapAlgHom_monomialDegreeOne {I : Ideal R} {J : Ideal S}
    (h : I ≤ J.comap (algebraMap R S)) {a : R} (ha : a ∈ I) :
    mapAlgHom h (monomialDegreeOne ha) = monomialDegreeOne (Ideal.mem_comap.mp (h ha)) :=
  mapRingHom_monomialDegreeOne (algebraMap R S) h ha

@[simp]
theorem mapAlgHom_id {I : Ideal R} (h : I ≤ I.comap (algebraMap R R)) :
    mapAlgHom h = AlgHom.id R (reesAlgebra I) :=
  AlgHom.ext fun f ↦ Subtype.ext <| by rw [coe_mapAlgHom_apply]; simp

end AlgebraMap

end Functoriality

/-! ### Scalar specializations at `r`, `0`, and `1` -/

section Specializations

variable {R : Type*} [CommRing R]

/-- Scalar specialization `reesAlgebra I →ₐ[R] R` at `r : R` via polynomial evaluation. -/
noncomputable def eval (I : Ideal R) (r : R) : reesAlgebra I →ₐ[R] R :=
  (Polynomial.aeval r).comp (reesAlgebra I).val

theorem eval_def (I : Ideal R) (r : R) :
    eval I r = (Polynomial.aeval r).comp (reesAlgebra I).val := (rfl)

@[simp, grind =]
theorem eval_apply {I : Ideal R} (r : R) (f : reesAlgebra I) : eval I r f = (f : R[X]).eval r :=
  (rfl)

/-- Scalar specialization `reesAlgebra.eval I r` maps `monomialDegreeOne ha` to `a * r`. -/
@[grind =]
theorem eval_monomialDegreeOne {I : Ideal R} (r : R) {a : R} (ha : a ∈ I) :
    eval I r (monomialDegreeOne ha) = a * r := by
  rw [eval_apply, coe_monomialDegreeOne, eval_monomial, pow_one]

/-- Every scalar specialization `reesAlgebra.eval I r : reesAlgebra I →ₐ[R] R` is surjective. -/
theorem eval_surjective (I : Ideal R) (r : R) : Function.Surjective (eval I r) :=
  fun c ↦ ⟨algebraMap R (reesAlgebra I) c, (eval I r).commutes c⟩

/-- Constant-term augmentation `reesAlgebra I →ₐ[R] R` sending `f` to `(f : R[X]).coeff 0`. -/
noncomputable def evalZero (I : Ideal R) : reesAlgebra I →ₐ[R] R := eval I 0

theorem evalZero_def (I : Ideal R) : evalZero I = eval I 0 := (rfl)

@[simp, grind =]
theorem evalZero_apply {I : Ideal R} (f : reesAlgebra I) : evalZero I f = (f : R[X]).coeff 0 := by
  rw [evalZero_def, eval_apply, ← coeff_zero_eq_eval_zero]

/-- The augmentation `reesAlgebra.evalZero I` vanishes on degree-one monomials. -/
@[grind =]
theorem evalZero_monomialDegreeOne {I : Ideal R} {a : R} (ha : a ∈ I) :
    evalZero I (monomialDegreeOne ha) = 0 := by
  rw [evalZero_apply, coe_monomialDegreeOne, coeff_monomial_of_ne a zero_ne_one]

/-- The augmentation `reesAlgebra.evalZero I` is surjective. -/
theorem evalZero_surjective (I : Ideal R) : Function.Surjective (evalZero I) := eval_surjective I 0

/-- Membership in `HomogeneousIdeal.irrelevant (reesAlgebra.grade I)` is equivalent to vanishing of
the constant coefficient. -/
theorem mem_irrelevant_grade_iff {I : Ideal R} {f : reesAlgebra I} :
    f ∈ HomogeneousIdeal.irrelevant (grade I) ↔ (f : R[X]).coeff 0 = 0 := by
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply, Subtype.ext_iff,
    coe_decompose_apply, ZeroMemClass.coe_zero, monomial_eq_zero_iff]

/-- The kernel of `reesAlgebra.evalZero I` equals the homogeneous irrelevant ideal
`(HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).toIdeal`. -/
theorem ker_evalZero_eq_irrelevant (I : Ideal R) :
    RingHom.ker (evalZero I : reesAlgebra I →+* R) =
      (HomogeneousIdeal.irrelevant (grade I)).toIdeal := by
  ext f; rw [RingHom.mem_ker, AlgHom.coe_toRingHom, evalZero_apply, HomogeneousIdeal.mem_iff,
    mem_irrelevant_grade_iff]

private lemma irrelevant_le_ker_evalZero (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (grade I)).toIdeal ≤
      RingHom.ker (evalZero I : reesAlgebra I →+* R) :=
  (ker_evalZero_eq_irrelevant I).ge

/-- Canonical `R`-algebra isomorphism `(reesAlgebra I ⧸ irrelevant) ≃ₐ[R] R` induced by
`reesAlgebra.evalZero I`. -/
noncomputable def quotientIrrelevantEquiv (I : Ideal R) :
    (reesAlgebra I ⧸ (HomogeneousIdeal.irrelevant (grade I)).toIdeal) ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (HomogeneousIdeal.irrelevant (grade I)).toIdeal (evalZero I)
      (fun f hf ↦ irrelevant_le_ker_evalZero I hf))
    (Algebra.ofId R (reesAlgebra I ⧸ (HomogeneousIdeal.irrelevant (grade I)).toIdeal))
    (AlgHom.ext fun r ↦ (evalZero I).commutes r)
    (by
      refine AlgHom.ext fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ ?_
      change Ideal.Quotient.mk (HomogeneousIdeal.irrelevant (grade I)).toIdeal
          (algebraMap R (reesAlgebra I) (evalZero I f)) =
        Ideal.Quotient.mk (HomogeneousIdeal.irrelevant (grade I)).toIdeal f
      rw [Ideal.Quotient.eq, ← ker_evalZero_eq_irrelevant, RingHom.mem_ker, map_sub,
        AlgHom.coe_toRingHom, (evalZero I).commutes, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self])

/-- `reesAlgebra.quotientIrrelevantEquiv I` maps the class of `f` to `(f : R[X]).coeff 0`. -/
@[grind =]
theorem quotientIrrelevantEquiv_mk (I : Ideal R) (f : reesAlgebra I) :
    quotientIrrelevantEquiv I
      (Ideal.Quotient.mk (HomogeneousIdeal.irrelevant (grade I)).toIdeal f) =
      (f : R[X]).coeff 0 := evalZero_apply f

@[grind =]
theorem quotientIrrelevantEquiv_symm_apply (I : Ideal R) (r : R) :
    (quotientIrrelevantEquiv I).symm r =
      algebraMap R (reesAlgebra I ⧸ (HomogeneousIdeal.irrelevant (grade I)).toIdeal) r := (rfl)

/-- Evaluation `reesAlgebra I →ₐ[R] R` at `X = 1`, summing the coefficients of `f`. -/
noncomputable def evalOne (I : Ideal R) : reesAlgebra I →ₐ[R] R := eval I 1

theorem evalOne_def (I : Ideal R) : evalOne I = eval I 1 := (rfl)

@[simp, grind =]
theorem evalOne_apply {I : Ideal R} (f : reesAlgebra I) : evalOne I f = (f : R[X]).eval 1 := (rfl)

/-- Evaluation `reesAlgebra.evalOne I` at `X = 1` maps `monomialDegreeOne ha` to `a`. -/
@[grind =]
theorem evalOne_monomialDegreeOne {I : Ideal R} {a : R} (ha : a ∈ I) :
    evalOne I (monomialDegreeOne ha) = a := by rw [evalOne_def, eval_monomialDegreeOne, mul_one]

/-- Evaluation `reesAlgebra.evalOne I : reesAlgebra I →ₐ[R] R` at `X = 1` is surjective. -/
theorem evalOne_surjective (I : Ideal R) : Function.Surjective (evalOne I) := eval_surjective I 1

/-- Evaluation `reesAlgebra.evalOne I` at `X = 1` maps the irrelevant ideal onto `I`. -/
theorem map_evalOne_irrelevant (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (grade I)).toIdeal.map (evalOne I : reesAlgebra I →+* R) = I := by
  refine le_antisymm ?_ fun a ha ↦ ?_
  · rw [Ideal.map_le_iff_le_comap]; intro f hf
    rw [HomogeneousIdeal.mem_iff, mem_irrelevant_grade_iff] at hf
    rw [Ideal.mem_comap, AlgHom.coe_toRingHom, evalOne_apply, eval_eq_sum, sum_def]
    refine Ideal.sum_mem I fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by rintro rfl; exact mem_support_iff.mp hn hf
    rw [one_pow,
      mul_one]; exact Ideal.pow_le_self hn0 ((mem_reesAlgebra_iff I f.val).mp f.property n)
  · have hmem : monomialDegreeOne ha ∈ (HomogeneousIdeal.irrelevant (grade I)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem (grade I) Nat.one_pos (monomialDegreeOne_mem_grade ha)
    simpa only [AlgHom.coe_toRingHom, evalOne_monomialDegreeOne] using
      Ideal.mem_map_of_mem (evalOne I : reesAlgebra I →+* R) hmem

end Specializations

/-! ### Veronese subalgebras and Veronese isomorphism -/

section Veronese

variable {R : Type*} [CommRing R]

/-- The `d`-th Veronese subalgebra of `reesAlgebra I`, consisting of elements whose `n`-th
coefficient vanishes whenever `¬ d ∣ n`. -/
noncomputable def veroneseSubalgebra (I : Ideal R) (d : ℕ) : Subalgebra R (reesAlgebra I) where
  carrier := { f : reesAlgebra I | ∀ n : ℕ, ¬ d ∣ n → (f : R[X]).coeff n = 0 }
  mul_mem' {f g} hf hg n hdn := by
    rw [Subalgebra.coe_mul, coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hd1 : d ∣ x.1
    · rw [hg x.2 (fun hd2 ↦ hdn (Finset.mem_antidiagonal.mp hx ▸ dvd_add hd1 hd2)), mul_zero]
    · rw [hf x.1 hd1, zero_mul]
  one_mem' n hdn := by
    rw [OneMemClass.coe_one, coeff_one]; split_ifs with hn
    · exact False.elim (hdn (hn ▸ dvd_zero d))
    · rfl
  add_mem' {f g} hf hg n hdn := by rw [Subalgebra.coe_add, coeff_add, hf n hdn, hg n hdn, add_zero]
  zero_mem' n _ := by rw [ZeroMemClass.coe_zero, coeff_zero]
  algebraMap_mem' r n hdn := by
    rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, coeff_C]; split_ifs with hn
    · exact False.elim (hdn (hn ▸ dvd_zero d))
    · rfl

theorem veroneseSubalgebra_def (I : Ideal R) (d : ℕ) :
    (veroneseSubalgebra I d : Set (reesAlgebra I)) =
      { f : reesAlgebra I | ∀ n : ℕ, ¬ d ∣ n → (f : R[X]).coeff n = 0 } := (rfl)

@[simp, grind =]
theorem mem_veroneseSubalgebra_iff {I : Ideal R} {d : ℕ} {f : reesAlgebra I} :
    f ∈ veroneseSubalgebra I d ↔ ∀ n : ℕ, ¬ d ∣ n → (f : R[X]).coeff n = 0 := Iff.rfl

/-- At `d = 0`, `reesAlgebra.veroneseSubalgebra I 0` is the scalar subalgebra `⊥`. -/
@[simp]
theorem veroneseSubalgebra_zero (I : Ideal R) : veroneseSubalgebra I 0 = ⊥ := by
  refine le_antisymm (fun (f : reesAlgebra I) hf ↦ Algebra.mem_bot.mpr ⟨(f : R[X]).coeff 0, ?_⟩)
    bot_le
  ext n; rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · exact coeff_C_zero
  · rw [coeff_C_of_ne_zero hn, hf n (by simpa only [zero_dvd_iff] using hn)]

/-- At `d = 1`, `reesAlgebra.veroneseSubalgebra I 1` is the whole Rees algebra `⊤`. -/
@[simp]
theorem veroneseSubalgebra_one (I : Ideal R) : veroneseSubalgebra I 1 = ⊤ := by ext f; simp

/-- For `d ≠ 0`, expanding `h ∈ reesAlgebra (I ^ d)` by `X ↦ X ^ d` lands in `reesAlgebra I`. -/
theorem expand_mem_reesAlgebra (I : Ideal R) {d : ℕ} (hd : d ≠ 0) (h : reesAlgebra (I ^ d)) :
    Polynomial.expand R d (h : R[X]) ∈ reesAlgebra I := by
  rw [mem_reesAlgebra_iff]; intro n; rw [coeff_expand (Nat.pos_of_ne_zero hd)]
  split_ifs with hdn
  · have hmem := (mem_reesAlgebra_iff (I ^ d) h.val).mp h.property (n / d)
    rwa [← pow_mul, Nat.mul_div_cancel' hdn] at hmem
  · exact (I ^ n).zero_mem

/-- The Veronese polynomial substitution `X ↦ X ^ d` as an `R`-algebra homomorphism
`reesAlgebra (I ^ d) →ₐ[R] reesAlgebra I` for `d ≠ 0`. -/
noncomputable def veroneseExpand (I : Ideal R) {d : ℕ} (hd : d ≠ 0) :
    reesAlgebra (I ^ d) →ₐ[R] reesAlgebra I :=
  ((Polynomial.expand R d).comp (reesAlgebra (I ^ d)).val).codRestrict (reesAlgebra I)
    (expand_mem_reesAlgebra I hd)

theorem veroneseExpand_def (I : Ideal R) {d : ℕ} (hd : d ≠ 0) :
    veroneseExpand I hd = ((Polynomial.expand R d).comp (reesAlgebra (I ^ d)).val).codRestrict
      (reesAlgebra I) (expand_mem_reesAlgebra I hd) := (rfl)

@[simp, grind =]
theorem coe_veroneseExpand_apply (I : Ideal R) {d : ℕ} (hd : d ≠ 0) (h : reesAlgebra (I ^ d)) :
    (veroneseExpand I hd h : R[X]) = Polynomial.expand R d (h : R[X]) := (rfl)

/-- `reesAlgebra.veroneseExpand I hd` maps `monomialDegreeOne ha` to `monomial d a`. -/
theorem coe_veroneseExpand_monomialDegreeOne (I : Ideal R) {d : ℕ} (hd : d ≠ 0) {a : R}
    (ha : a ∈ I ^ d) : (veroneseExpand I hd (monomialDegreeOne ha) : R[X]) = monomial d a := by
  rw [coe_veroneseExpand_apply, coe_monomialDegreeOne, expand_monomial, one_mul]

/-- For `d ≠ 0`, `reesAlgebra.veroneseExpand I hd` is injective. -/
theorem veroneseExpand_injective (I : Ideal R) {d : ℕ} (hd : d ≠ 0) :
    Function.Injective (veroneseExpand I hd) :=
  fun _ _ hfg ↦ Subtype.ext (expand_injective (Nat.pos_of_ne_zero hd) (congr_arg Subtype.val hfg))

/-- Every element in the image of `reesAlgebra.veroneseExpand I hd` belongs to
`reesAlgebra.veroneseSubalgebra I d`. -/
theorem veroneseExpand_mem_veroneseSubalgebra (I : Ideal R) {d : ℕ} (hd : d ≠ 0)
    (h : reesAlgebra (I ^ d)) : veroneseExpand I hd h ∈ veroneseSubalgebra I d := fun n hdn ↦ by
  rw [coe_veroneseExpand_apply, coeff_expand (Nat.pos_of_ne_zero hd), ite_eq_right_iff]
  exact fun hd' ↦ False.elim (hdn hd')

private lemma contract_mem_reesAlgebra_pow (I : Ideal R) {d : ℕ} (hd : d ≠ 0)
    (f : reesAlgebra I) : Polynomial.contract d (f : R[X]) ∈ reesAlgebra (I ^ d) :=
  (mem_reesAlgebra_iff _ _).mpr fun k ↦ by
    rw [coeff_contract hd, mul_comm k d,
      ← pow_mul]; exact (mem_reesAlgebra_iff I f.val).mp f.property _

private lemma expand_contract_of_mem_veroneseSubalgebra {I : Ideal R} {d : ℕ} (hd : d ≠ 0)
    {f : reesAlgebra I} (hf : f ∈ veroneseSubalgebra I d) :
    Polynomial.expand R d (Polynomial.contract d (f : R[X])) = (f : R[X]) := by
  ext n; rw [coeff_expand (Nat.pos_of_ne_zero hd)]
  split_ifs with hdn
  · rw [coeff_contract hd, Nat.div_mul_cancel hdn]
  · exact (hf n hdn).symm

/-- For `d ≠ 0`, `(veroneseExpand I hd).range = veroneseSubalgebra I d`. -/
theorem range_veroneseExpand (I : Ideal R) {d : ℕ} (hd : d ≠ 0) :
    (veroneseExpand I hd).range = veroneseSubalgebra I d := by
  refine le_antisymm ?_ fun f hf ↦ ?_
  · rintro _ ⟨h, rfl⟩; exact veroneseExpand_mem_veroneseSubalgebra I hd h
  · refine ⟨⟨Polynomial.contract d (f : R[X]), contract_mem_reesAlgebra_pow I hd f⟩, ?_⟩
    ext1; exact expand_contract_of_mem_veroneseSubalgebra hd hf

/-- Canonical `R`-algebra isomorphism `reesAlgebra (I ^ d) ≃ₐ[R] veroneseSubalgebra I d` for
`d ≠ 0`. -/
noncomputable def veroneseEquiv (I : Ideal R) {d : ℕ} (hd : d ≠ 0) :
    reesAlgebra (I ^ d) ≃ₐ[R] veroneseSubalgebra I d where
  toFun h := ⟨veroneseExpand I hd h, veroneseExpand_mem_veroneseSubalgebra I hd h⟩
  invFun f := ⟨Polynomial.contract d (f.val : R[X]), contract_mem_reesAlgebra_pow I hd f.val⟩
  left_inv h := Subtype.ext (contract_expand d (f := (h : R[X])) hd)
  right_inv f := Subtype.ext (Subtype.ext (expand_contract_of_mem_veroneseSubalgebra hd f.property))
  map_mul' f g := Subtype.ext (map_mul (veroneseExpand I hd) f g)
  map_add' f g := Subtype.ext (map_add (veroneseExpand I hd) f g)
  map_smul' r f := Subtype.ext (map_smul (veroneseExpand I hd) r f)

@[simp, grind =]
theorem coe_veroneseEquiv_apply (I : Ideal R) {d : ℕ} (hd : d ≠ 0) (h : reesAlgebra (I ^ d)) :
    (veroneseEquiv I hd h : reesAlgebra I) = veroneseExpand I hd h := (rfl)

@[simp, grind =]
theorem coe_veroneseEquiv_symm_apply (I : Ideal R) {d : ℕ} (hd : d ≠ 0)
    (f : veroneseSubalgebra I d) :
    ((veroneseEquiv I hd).symm f : R[X]) = Polynomial.contract d ((f : reesAlgebra I) : R[X]) :=
  (rfl)

theorem coeff_veroneseEquiv_symm_apply (I : Ideal R) {d : ℕ} (hd : d ≠ 0)
    (f : veroneseSubalgebra I d) (k : ℕ) :
    ((veroneseEquiv I hd).symm f : R[X]).coeff k = ((f : reesAlgebra I) : R[X]).coeff (k * d) :=
  coeff_contract hd ((f : reesAlgebra I) : R[X]) k

end Veronese

/-! ### Permanence of reducedness, domain structure, and units -/

section Permanence

variable {R : Type*} [CommRing R]

private lemma algebraMap_reesAlgebra_injective (I : Ideal R) :
    Function.Injective (algebraMap R (reesAlgebra I)) := fun _ _ hrs ↦ by
  simpa only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, coeff_C_zero] using
    congr_arg (fun f : reesAlgebra I ↦ (f : R[X]).coeff 0) hrs

/-- Over a nontrivial commutative ring `R`, `reesAlgebra I` is nontrivial. -/
instance instNontrivial [Nontrivial R] (I : Ideal R) : Nontrivial (reesAlgebra I) :=
  (algebraMap_reesAlgebra_injective I).nontrivial

/-- `reesAlgebra I` is nontrivial if and only if the base ring `R` is nontrivial. -/
@[simp]
theorem _root_.nontrivial_reesAlgebra_iff (I : Ideal R) :
    Nontrivial (reesAlgebra I) ↔ Nontrivial R :=
  ⟨fun _ ↦ ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := reesAlgebra I) <| by
    rw [← map_zero (algebraMap R (reesAlgebra I)), ← map_one (algebraMap R (reesAlgebra I)), h01]⟩⟩,
    fun _ ↦ inferInstance⟩

/-- Over a reduced commutative ring `R`, `reesAlgebra I` is reduced. -/
instance instIsReduced [IsReduced R] (I : Ideal R) : IsReduced (reesAlgebra I) :=
  ⟨fun _ hf ↦ Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦
    IsReduced.eq_zero _ ((Polynomial.isNilpotent_iff.mp
      (hf.map (reesAlgebra I).val.toRingHom)) n)⟩

/-- `reesAlgebra I` is reduced if and only if the base ring `R` is reduced. -/
theorem _root_.isReduced_reesAlgebra_iff (I : Ideal R) :
    IsReduced (reesAlgebra I) ↔ IsReduced R := by
  refine ⟨fun h ↦ ⟨fun r ⟨n, hrn⟩ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hpow : (algebraMap R (reesAlgebra I) r) ^ n = 0 := by rw [← map_pow, hrn, map_zero]
  exact algebraMap_reesAlgebra_injective I ((h.eq_zero _ ⟨n, hpow⟩).trans (map_zero _).symm)

/-- Over an integral domain `R`, `reesAlgebra I` is an integral domain. -/
instance instIsDomain [IsDomain R] (I : Ideal R) : IsDomain (reesAlgebra I) :=
  Subalgebra.isDomain (reesAlgebra I)

/-- `reesAlgebra I` is an integral domain if and only if the base ring `R` is an integral domain. -/
theorem _root_.isDomain_reesAlgebra_iff (I : Ideal R) :
    IsDomain (reesAlgebra I) ↔ IsDomain R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have : Nontrivial R := (nontrivial_reesAlgebra_iff I).mp h.toNontrivial
  have : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
    have hmul : algebraMap R (reesAlgebra I) a * algebraMap R (reesAlgebra I) b = 0 := by
      rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp hmul with ha | hb
    · exact Or.inl (algebraMap_reesAlgebra_injective I (ha.trans (map_zero _).symm))
    · exact Or.inr (algebraMap_reesAlgebra_injective I (hb.trans (map_zero _).symm))⟩
  exact IsDomain.mk

/-- Over an integral domain `R`, `f : reesAlgebra I` is a unit if and only if `(f : R[X]).coeff 0`
is a unit in `R` and `(f : R[X]).coeff n = 0` for all `n ≠ 0`. -/
theorem _root_.isUnit_reesAlgebra_iff [IsDomain R] {I : Ideal R} {f : reesAlgebra I} :
    IsUnit f ↔ IsUnit ((f : R[X]).coeff 0) ∧ ∀ n ≠ 0, (f : R[X]).coeff n = 0 := by
  refine ⟨fun hf ↦ ?_, fun ⟨h0, hn⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hCr⟩ := Polynomial.isUnit_iff.mp (hf.map (reesAlgebra I).val)
    change C r = (f : R[X]) at hCr
    exact ⟨by rwa [← hCr, coeff_C_zero], fun n hn0 ↦ by rw [← hCr, coeff_C_of_ne_zero hn0]⟩
  · have hconst : f = algebraMap R (reesAlgebra I) ((f : R[X]).coeff 0) := by
      ext n; rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq]
      rcases eq_or_ne n 0 with rfl | hn0
      · exact coeff_C_zero.symm
      · rw [coeff_C_of_ne_zero hn0, hn n hn0]
    exact hconst ▸ h0.map (algebraMap R (reesAlgebra I))

/-- Over an integral domain `R`, scalar inclusion and constant-term augmentation induce a
canonical multiplicative group isomorphism `Rˣ ≃* (reesAlgebra I)ˣ`. -/
noncomputable def unitsEquiv [IsDomain R] (I : Ideal R) : Rˣ ≃* (reesAlgebra I)ˣ where
  toFun := Units.map (algebraMap R (reesAlgebra I)).toMonoidHom
  invFun := Units.map (evalZero I).toRingHom.toMonoidHom
  left_inv u := Units.ext ((evalZero I).commutes (u : R))
  right_inv v := by
    obtain ⟨_, hn⟩ := isUnit_reesAlgebra_iff.mp v.isUnit
    refine Units.ext (Subtype.ext ?_); ext n
    change (algebraMap R R[X] (evalZero I v.val)).coeff n = (v.val : R[X]).coeff n
    rw [evalZero_apply, Polynomial.algebraMap_eq]
    rcases eq_or_ne n 0 with rfl | hn0
    · exact coeff_C_zero
    · rw [coeff_C_of_ne_zero hn0, hn n hn0]
  map_mul' u₁ u₂ := map_mul (Units.map (algebraMap R (reesAlgebra I)).toMonoidHom) u₁ u₂

theorem unitsEquiv_def [IsDomain R] (I : Ideal R) :
    (unitsEquiv I).toMonoidHom = Units.map (algebraMap R (reesAlgebra I)).toMonoidHom := (rfl)

@[simp, grind =]
theorem coe_unitsEquiv_apply [IsDomain R] (I : Ideal R) (u : Rˣ) :
    ((unitsEquiv I u : (reesAlgebra I)ˣ) : reesAlgebra I) =
      algebraMap R (reesAlgebra I) (u : R) := (rfl)

@[simp, grind =]
theorem coe_unitsEquiv_symm_apply [IsDomain R] (I : Ideal R) (v : (reesAlgebra I)ˣ) :
    (((unitsEquiv I).symm v : Rˣ) : R) = ((v : reesAlgebra I) : R[X]).coeff 0 :=
  evalZero_apply (v : reesAlgebra I)

end Permanence

/-! ### Domain-authentic `[Nontrivial]` witnesses over `ℤ` and `ZMod 4` -/

section Witnesses

/-- Over `ℤ`, `reesAlgebra` commutes with the intersection of the coprime ideals `(2)` and `(3)`. -/
theorem reesAlgebra_inf_span_two_three_int :
    reesAlgebra (Ideal.span {(2 : ℤ)} ⊓ Ideal.span {(3 : ℤ)}) =
      reesAlgebra (Ideal.span {(2 : ℤ)}) ⊓ reesAlgebra (Ideal.span {(3 : ℤ)}) := by
  refine inf_eq_of_isCoprime ?_
  rw [Ideal.isCoprime_span_singleton_iff]; exact ⟨-1, 1, by norm_num⟩

/-- Over `ℤ`, the `2`-nd Veronese subalgebra of `reesAlgebra (span {2})` lies strictly between
`⊥` and `⊤`. -/
theorem veroneseSubalgebra_two_span_two_int_strict_between :
    ⊥ < veroneseSubalgebra (Ideal.span {(2 : ℤ)}) 2 ∧
      veroneseSubalgebra (Ideal.span {(2 : ℤ)}) 2 < ⊤ := by
  have h4 : (4 : ℤ) ∈ Ideal.span {(2 : ℤ)} ^ 2 :=
    (by norm_num : (4 : ℤ) = 2 ^ 2) ▸ Ideal.pow_mem_pow (Ideal.subset_span rfl) 2
  let f2 : reesAlgebra (Ideal.span {(2 : ℤ)}) := ⟨monomial 2 4, monomial_mem.mpr h4⟩
  refine ⟨lt_of_le_not_ge bot_le fun hle ↦ ?_, lt_of_le_not_ge le_top fun hge ↦ ?_⟩
  · have hf2 : f2 ∈ veroneseSubalgebra (Ideal.span {(2 : ℤ)}) 2 := fun n hdn ↦
      coeff_monomial_of_ne 4 (fun h ↦ hdn (h.symm ▸ dvd_refl 2))
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hle hf2)
    have hc2 := congr_arg (fun g : reesAlgebra (Ideal.span {(2 : ℤ)}) ↦ (g : ℤ[X]).coeff 2) hc
    rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, coeff_C_of_ne_zero (by decide)] at hc2
    change 0 = (monomial 2 (4 : ℤ)).coeff 2 at hc2; rw [coeff_monomial_same] at hc2; omega
  · have h2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span rfl
    have hcoeff := hge (Algebra.mem_top : monomialDegreeOne h2 ∈ ⊤) 1 (by decide)
    simp at hcoeff

/-- Over `ZMod 4`, `reesAlgebra (span {2})` is `[Nontrivial]`, neither reduced nor an integral
domain, and contains the non-constant unit `1 + 2 X`. -/
theorem zmod_four_nonReduced_and_nonConstant_unit :
    Nontrivial (reesAlgebra (Ideal.span {(2 : ZMod 4)})) ∧
      ¬ IsReduced (reesAlgebra (Ideal.span {(2 : ZMod 4)})) ∧
      ¬ IsDomain (reesAlgebra (Ideal.span {(2 : ZMod 4)})) ∧
      ∃ f : reesAlgebra (Ideal.span {(2 : ZMod 4)}),
        IsUnit f ∧ (f : (ZMod 4)[X]).coeff 1 ≠ 0 := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have h2 : (2 : ZMod 4) ∈ Ideal.span {(2 : ZMod 4)} := Ideal.subset_span rfl
  have hnotRed : ¬ IsReduced (ZMod 4) := fun hred ↦ by
    have hzero : (2 : ZMod 4) = 0 := hred.eq_zero 2 ⟨2, by decide⟩
    revert hzero; decide
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [isReduced_reesAlgebra_iff]; exact hnotRed
  · rw [isDomain_reesAlgebra_iff]; exact fun _ ↦ hnotRed inferInstance
  · let u : reesAlgebra (Ideal.span {(2 : ZMod 4)}) := 1 + monomialDegreeOne h2
    have hu_sq : u * u = 1 := by
      ext1
      rw [Subalgebra.coe_mul, OneMemClass.coe_one, Subalgebra.coe_add, OneMemClass.coe_one,
        coe_monomialDegreeOne, add_mul, one_mul, mul_add, mul_one, monomial_mul_monomial,
        ← add_assoc, add_assoc 1, ← map_add (monomial 1), (by decide : (2 : ZMod 4) + 2 = 0),
        (by decide : (2 : ZMod 4) * 2 = 0), map_zero, map_zero, add_zero, add_zero]
    refine ⟨u, IsUnit.of_mul_eq_one u hu_sq, ?_⟩
    rw [Subalgebra.coe_add, OneMemClass.coe_one, coe_monomialDegreeOne, coeff_add, coeff_one,
      ite_eq_right_iff.mpr fun h01 ↦ False.elim (zero_ne_one h01.symm), zero_add,
      coeff_monomial_same]
    decide

end Witnesses

end reesAlgebra
