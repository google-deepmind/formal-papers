/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.SecondQuantization
public import PaperLib.Analysis.SymmetricFock.Core

/-!
# Bosonic Creation, Annihilation, Field Operators, CCR, and Energy Bounds

Unbounded Fock-space creation, annihilation, Segal field, and skew-Hermitian field operators on
$\mathcal{D}(N^{1/2})$, canonical commutation relations on $\mathcal{D}(N)$ and on sectors with
$\mathrm{d}\Gamma_n(A)$, higher-order $(N + 1)^{s/2}$ relative bounds, and energy-weighted
$\mathrm{d}\Gamma(A)^{1/2}$ bounds.

## Main declarations

* `SymmetricFock.annihilOp`, `SymmetricFock.norm_annihilOp_le`,
  `SymmetricFock.annihilOp_expVec`, `SymmetricFock.annihilOp_vacuum`,
  `SymmetricFock.numberOp_expVec_eq_createOp_expVec`
* `SymmetricFock.createOp`, `SymmetricFock.norm_sq_createOp`, `SymmetricFock.norm_createOp_le`,
  `SymmetricFock.inner_annihilOp_eq_inner_createOp`,
  `SymmetricFock.annihilOp_isFormalAdjoint_createOp`
* `SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp`,
  `SymmetricFock.annihilOp_comm_on_numberOp_domain`,
  `SymmetricFock.createOp_comm_on_numberOp_domain`
* `SymmetricFock.fieldOp`, `SymmetricFock.fieldOp_isSymmetric`, `SymmetricFock.norm_fieldOp_le`,
  `SymmetricFock.antiFieldOp`, `SymmetricFock.inner_antiFieldOp_left`,
  `SymmetricFock.norm_antiFieldOp_le`, `SymmetricFock.fieldOp_antiFieldOp_sub_antiFieldOp_fieldOp`,
  `SymmetricFock.inner_numberOpSqrt_expVec`
* `SymmetricFock.norm_rpow_numberOp_addBounded_one_annihilOp_le`,
  `SymmetricFock.norm_rpow_numberOp_addBounded_one_createOp_le`
* `SymmetricFock.symMap_createSector`, `SymmetricFock.dGammaSectorOp_createSector_sub`,
  `SymmetricFock.norm_annihilOp_le_dGamma_rpow_half`,
  `SymmetricFock.norm_sq_createOp_le_dGamma_rpow_half`

## References

* Nour-Eddine Abouelkhir, Hanane EL Hadfi, Abdallah Slaoui, Rachid Ahl Laamara, *A simple
  analytical expression of quantum Fisher and Skew information and their dynamics under
  decoherence channels*, arXiv:2209.15593 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Set Submodule TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

/-! ### 1. Creation and Annihilation Operators on $\mathcal{D}(N^{1/2})$ -/

section CreationAnnihilation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Square-summability of `(annihilSector n f (Ψ (n + 1)))_n` for `Ψ ∈ numberOpSqrt.domain`. -/
theorem memℓp_annihilOp (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    Memℓp (fun n : ℕ ↦ annihilSector n f ((Ψ : SymFock H) (n + 1))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖(Ψ : SymFock H) (n + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr ((mem_numberOpSqrt_domain_iff _).mp Ψ.property)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hs.mul_left (‖f‖ ^ 2))
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (((annihilSector n f).le_opNorm ((Ψ : SymFock H) (n + 1))).trans
      (mul_le_mul_of_nonneg_right (norm_annihilSector_le n f) (norm_nonneg _))) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq; push_cast; linarith

/-- Linear map on `numberOpSqrt.domain` underlying `annihilOp f`. -/
def annihilOpLinear (f : H) : (numberOpSqrt (H := H)).domain →ₗ[ℂ] SymFock H where
  toFun Ψ := ⟨fun n ↦ annihilSector n f ((Ψ : SymFock H) (n + 1)), memℓp_annihilOp f Ψ⟩
  map_add' Ψ Φ := lp.ext (funext fun n ↦
    map_add (annihilSector n f) ((Ψ : SymFock H) (n + 1)) ((Φ : SymFock H) (n + 1)))
  map_smul' c Ψ := lp.ext (funext fun n ↦
    map_smul (annihilSector n f) c ((Ψ : SymFock H) (n + 1)))

/-- Unbounded bosonic annihilation operator $a(f)$ on `SymFock H` with domain
`(numberOpSqrt (H := H)).domain`. -/
def annihilOp (f : H) : SymFock H →ₗ.[ℂ] SymFock H where
  domain := (numberOpSqrt (H := H)).domain
  toFun := annihilOpLinear f

@[simp, grind =] theorem annihilOp_domain (f : H) :
    (annihilOp f).domain = (numberOpSqrt (H := H)).domain := rfl

@[simp, grind =] theorem annihilOp_apply (f : H) (Ψ : (numberOpSqrt (H := H)).domain) (n : ℕ) :
    annihilOp f Ψ n = annihilSector n f ((Ψ : SymFock H) (n + 1)) := rfl

/-- Relative bound `‖annihilOp f Ψ‖ ≤ ‖f‖ * ‖numberOpSqrt Ψ‖`. -/
theorem norm_annihilOp_le (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖annihilOp f Ψ‖ ≤ ‖f‖ * ‖numberOpSqrt Ψ‖ := by
  dsimp only [annihilOp]; rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (annihilOpLinear f Ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  have hs_full := (mem_numberOpSqrt_domain_iff _).mp Ψ.property
  have hs := (summable_nat_add_iff 1).mpr hs_full
  have hbound : ∀ n : ℕ, ‖annihilOpLinear f Ψ n‖ ^ 2 ≤
      ‖f‖ ^ 2 * (((n + 1 : ℕ) : ℝ) * ‖(Ψ : SymFock H) (n + 1)‖ ^ 2) := fun n ↦ by
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (((annihilSector n f).le_opNorm ((Ψ : SymFock H) (n + 1))).trans
        (mul_le_mul_of_nonneg_right (norm_annihilSector_le n f) (norm_nonneg _))) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
    change ‖annihilSector n f ((Ψ : SymFock H) (n + 1))‖ ^ 2 ≤ _; push_cast; linarith
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound (hs.mul_left (‖f‖ ^ 2))
  calc
    ‖annihilOpLinear f Ψ‖ ^ 2 = ∑' n : ℕ, ‖annihilOpLinear f Ψ n‖ ^ 2 := h1
    _ ≤ ∑' n : ℕ, ‖f‖ ^ 2 * (((n + 1 : ℕ) : ℝ) * ‖(Ψ : SymFock H) (n + 1)‖ ^ 2) :=
      Summable.tsum_le_tsum hbound hsum_lhs (hs.mul_left (‖f‖ ^ 2))
    _ = (‖f‖ * ‖numberOpSqrt Ψ‖) ^ 2 := by
      rw [tsum_mul_left, show (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖(Ψ : SymFock H) (n + 1)‖ ^ 2) =
        ∑' n : ℕ, (n : ℝ) * ‖(Ψ : SymFock H) n‖ ^ 2 by rw [hs_full.tsum_eq_zero_add]; simp,
        ← norm_sq_numberOpSqrt, mul_pow]

/-- Relative bound `‖annihilOp f Ψ‖ ≤ ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖`. -/
theorem norm_annihilOp_le_shiftSqrt (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖annihilOp f Ψ‖ ≤ ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ :=
  (norm_annihilOp_le f Ψ).trans
    (mul_le_mul_of_nonneg_left (norm_numberOpSqrt_le_norm_numberOpShiftSqrt Ψ) (norm_nonneg f))

/-- Coherent vectors are exact eigenvectors of `annihilOp f` with eigenvalue `⟪f, g⟫_ℂ`. -/
@[simp, grind =] theorem annihilOp_expVec (f g : H) :
    annihilOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ = ⟪f, g⟫_ℂ • expVec g := by
  refine lp.ext (funext fun n ↦ ?_)
  change annihilSector n f (expVec g (n + 1)) = ⟪f, g⟫_ℂ • expVec g n
  rw [expVec_apply, expVec_apply, map_smul, annihilSector_symPow, smul_smul, smul_smul]; congr 1
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have hsqrt : (Real.sqrt ((n + 1).factorial : ℝ))⁻¹ * Real.sqrt (n + 1 : ℝ) =
      (Real.sqrt (n.factorial : ℝ))⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul h1.le,
      mul_inv, mul_comm ((Real.sqrt (n + 1 : ℝ))⁻¹), mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr h1).ne', mul_one]
  rw [← mul_assoc, ← Complex.ofReal_mul, hsqrt]; ring

/-- The Fock vacuum belongs to `(numberOp (H := H)).domain`. -/
theorem vacuum_mem_numberOp_domain : (vacuum : SymFock H) ∈ (numberOp (H := H)).domain := by
  rw [← expVec_zero_vec]; exact expVec_mem_numberOp_domain 0

/-- The Fock vacuum belongs to `(numberOpSqrt (H := H)).domain`. -/
theorem vacuum_mem_numberOpSqrt_domain : (vacuum : SymFock H) ∈ (numberOpSqrt (H := H)).domain :=
  numberOp_domain_le_numberOpSqrt_domain vacuum_mem_numberOp_domain

/-- `annihilOp f` annihilates the Fock vacuum. -/
@[simp, grind =] theorem annihilOp_vacuum (f : H) :
    annihilOp f ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ = 0 := by
  have h : (⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ : (annihilOp f).domain) =
      ⟨expVec 0, expVec_mem_numberOpSqrt_domain 0⟩ := Subtype.ext expVec_zero_vec.symm
  rw [h, annihilOp_expVec, inner_zero_right, zero_smul]

/-- Coordinatewise definition of the unbounded creation sequence on `SymFock H`. -/
def createSeq (f : H) (Ψ : SymFock H) : ∀ n : ℕ, SymSector H n
  | 0 => 0
  | n + 1 => createSector n f (Ψ n)

/-- Square-summability of `createSeq f Ψ` for `Ψ ∈ numberOpSqrt.domain`. -/
theorem memℓp_createOp (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    Memℓp (createSeq f (Ψ : SymFock H)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs := (mem_numberOpShiftSqrt_domain_iff (Ψ : SymFock H)).mp
      (mem_shiftSqrt_of_mem_sqrt Ψ.property)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hs.mul_left (‖f‖ ^ 2))
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (((createSector n f).le_opNorm ((Ψ : SymFock H) n)).trans
      (mul_le_mul_of_nonneg_right (norm_createSector_le n f) (norm_nonneg _))) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
  change ‖createSector n f ((Ψ : SymFock H) n)‖ ^ 2 ≤
    ‖f‖ ^ 2 * (((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2); linarith

/-- Linear map on `numberOpSqrt.domain` underlying `createOp f`. -/
def createOpLinear (f : H) : (numberOpSqrt (H := H)).domain →ₗ[ℂ] SymFock H where
  toFun Ψ := ⟨createSeq f (Ψ : SymFock H), memℓp_createOp f Ψ⟩
  map_add' Ψ Φ := lp.ext (funext fun n ↦ by
    cases n with
    | zero => rw [FunLike.coe_add, Pi.add_apply]; exact (add_zero 0).symm
    | succ m =>
      rw [FunLike.coe_add, Pi.add_apply]
      exact map_add (createSector m f) ((Ψ : SymFock H) m) ((Φ : SymFock H) m))
  map_smul' c Ψ := lp.ext (funext fun n ↦ by
    cases n with
    | zero => rw [FunLike.coe_smul, Pi.smul_apply]; exact (smul_zero c).symm
    | succ m =>
      rw [FunLike.coe_smul, Pi.smul_apply]
      exact map_smul (createSector m f) c ((Ψ : SymFock H) m))

/-- Unbounded bosonic creation operator $a^*(f)$ on `SymFock H` with domain
`(numberOpSqrt (H := H)).domain`. -/
def createOp (f : H) : SymFock H →ₗ.[ℂ] SymFock H where
  domain := (numberOpSqrt (H := H)).domain
  toFun := createOpLinear f

@[simp, grind =] theorem createOp_domain (f : H) :
    (createOp f).domain = (numberOpSqrt (H := H)).domain := rfl

@[simp, grind =] theorem createOp_apply_zero (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    createOp f Ψ 0 = 0 := rfl

@[simp, grind =] theorem createOp_apply_succ (f : H) (Ψ : (numberOpSqrt (H := H)).domain) (n : ℕ) :
    createOp f Ψ (n + 1) = createSector n f ((Ψ : SymFock H) n) := rfl

/-- On coherent vectors, `N(expVec f) = a^*(f)(expVec f)`. -/
theorem numberOp_expVec_eq_createOp_expVec (f : H) :
    numberOp ⟨expVec f, expVec_mem_numberOp_domain f⟩ =
      createOp f ⟨expVec f, expVec_mem_numberOpSqrt_domain f⟩ := by
  refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero =>
    rw [numberOp_apply,
      show (createOp f ⟨expVec f, expVec_mem_numberOpSqrt_domain f⟩) 0 = 0 from rfl]
    simp
  | succ m =>
    rw [numberOp_apply, show (createOp f ⟨expVec f, expVec_mem_numberOpSqrt_domain f⟩) (m + 1) =
        createSector m f (expVec f m) from rfl,
      expVec_apply, expVec_apply, map_smul, createSector_symPow_self, smul_smul, smul_smul]
    congr 1
    have h1 : (0 : ℝ) < m + 1 := by positivity
    have hsc : ((m + 1 : ℕ) : ℝ) * (Real.sqrt ((m + 1).factorial : ℝ))⁻¹ =
        (Real.sqrt (m.factorial : ℝ))⁻¹ * Real.sqrt (m + 1 : ℝ) := by
      have hsne : Real.sqrt (m + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
      have hsq : ((m : ℝ) + 1) = Real.sqrt (m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ) := by
        exact (Real.mul_self_sqrt h1.le).symm
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul h1.le,
        mul_inv]
      nth_rw 1 [hsq]
      field_simp [hsne]
    exact_mod_cast hsc

/-- Exact Pythagorean identity `‖a^*(f) Ψ‖ ^ 2 = ‖a(f) Ψ‖ ^ 2 + ‖f‖ ^ 2 * ‖Ψ‖ ^ 2`. -/
theorem norm_sq_createOp (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖createOp f Ψ‖ ^ 2 = ‖annihilOp f Ψ‖ ^ 2 + ‖f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 := by
  have hcr := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (createOp f Ψ)
  have han := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (annihilOp f Ψ)
  have hψ := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (Ψ : SymFock H)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hcr han hψ
  have hs_cr : Summable (fun n : ℕ ↦ ‖createOp f Ψ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (createOp f Ψ)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hs_an : Summable (fun n : ℕ ↦ ‖annihilOp f Ψ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (annihilOp f Ψ)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hs_ψ : Summable (fun n : ℕ ↦ ‖(Ψ : SymFock H) n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (Ψ : SymFock H)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have h0 : ‖createOp f Ψ 0‖ ^ 2 = 0 := by rw [createOp_apply_zero, norm_zero, zero_pow two_ne_zero]
  have h1 : ‖createOp f Ψ 1‖ ^ 2 = ‖f‖ ^ 2 * ‖(Ψ : SymFock H) 0‖ ^ 2 := by
    change ‖createOp f Ψ (0 + 1)‖ ^ 2 = _
    rw [createOp_apply_succ, ← Complex.ofReal_inj, Complex.ofReal_mul,
      ← inner_self_eq_ofReal_norm_sq, ← inner_self_eq_ofReal_norm_sq,
      ← inner_self_eq_ofReal_norm_sq, inner_createSector_left, annihilSector_createSector_zero,
      inner_smul_right]
  have hsucc : ∀ k : ℕ, ‖createOp f Ψ (k + 2)‖ ^ 2 =
      ‖annihilOp f Ψ k‖ ^ 2 + ‖f‖ ^ 2 * ‖(Ψ : SymFock H) (k + 1)‖ ^ 2 := fun k ↦ by
    change ‖createOp f Ψ ((k + 1) + 1)‖ ^ 2 = _
    rw [createOp_apply_succ, annihilOp_apply, ← Complex.ofReal_inj, Complex.ofReal_add,
      Complex.ofReal_mul, ← inner_self_eq_ofReal_norm_sq, ← inner_self_eq_ofReal_norm_sq,
      ← inner_self_eq_ofReal_norm_sq, ← inner_self_eq_ofReal_norm_sq]
    have heq : annihilSector (k + 1) f (createSector (k + 1) f ((Ψ : SymFock H) (k + 1))) =
        createSector k f (annihilSector k f ((Ψ : SymFock H) (k + 1))) +
          ⟪f, f⟫_ℂ • (Ψ : SymFock H) (k + 1) :=
      (sub_eq_iff_eq_add.mp (annihilSector_createSector_succ k f f ((Ψ : SymFock H) (k + 1)))).trans
        (add_comm _ _)
    rw [inner_createSector_left, heq, inner_add_right, inner_smul_right, inner_createSector_right]
  have hs_cr1 := (summable_nat_add_iff 1).mpr hs_cr
  have hs_ψ1 := (summable_nat_add_iff 1).mpr (hs_ψ.mul_left (‖f‖ ^ 2))
  calc
    ‖createOp f Ψ‖ ^ 2 = ∑' n : ℕ, ‖createOp f Ψ n‖ ^ 2 := hcr
    _ = ‖createOp f Ψ 0‖ ^ 2 + (‖createOp f Ψ 1‖ ^ 2 + ∑' k : ℕ, ‖createOp f Ψ (k + 2)‖ ^ 2) := by
      rw [hs_cr.tsum_eq_zero_add, hs_cr1.tsum_eq_zero_add]
    _ = ‖f‖ ^ 2 * ‖(Ψ : SymFock H) 0‖ ^ 2 +
        ∑' k : ℕ, (‖annihilOp f Ψ k‖ ^ 2 + ‖f‖ ^ 2 * ‖(Ψ : SymFock H) (k + 1)‖ ^ 2) := by
      rw [h0, zero_add, h1, tsum_congr hsucc]
    _ = (∑' k : ℕ, ‖annihilOp f Ψ k‖ ^ 2) +
        (‖f‖ ^ 2 * ‖(Ψ : SymFock H) 0‖ ^ 2 +
          ∑' k : ℕ, ‖f‖ ^ 2 * ‖(Ψ : SymFock H) (k + 1)‖ ^ 2) := by
      rw [hs_an.tsum_add hs_ψ1]; ring
    _ = ‖annihilOp f Ψ‖ ^ 2 + ‖f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 := by
      rw [han, ← (hs_ψ.mul_left (‖f‖ ^ 2)).tsum_eq_zero_add, tsum_mul_left, hψ]

/-- Relative bound `‖createOp f Ψ‖ ≤ ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖`. -/
theorem norm_createOp_le (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖createOp f Ψ‖ ≤ ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_createOp, mul_pow,
    norm_sq_toShiftSqrtDomain, mul_add]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_annihilOp_le f Ψ) 2).trans_eq
    (mul_pow ‖f‖ ‖numberOpSqrt Ψ‖ 2)

/-- Formal adjointness identity `⟪annihilOp f Ψ, Φ⟫_ℂ = ⟪Ψ, createOp f Φ⟫_ℂ` on
`numberOpSqrt.domain`. -/
theorem inner_annihilOp_eq_inner_createOp (f : H) (Ψ Φ : (numberOpSqrt (H := H)).domain) :
    ⟪annihilOp f Ψ, (Φ : SymFock H)⟫_ℂ = ⟪(Ψ : SymFock H), createOp f Φ⟫_ℂ := by
  have hrhs_sum := lp.summable_inner (𝕜 := ℂ) (Ψ : SymFock H) (createOp f Φ)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hrhs_sum.tsum_eq_zero_add,
    show createOp f Φ 0 = 0 from rfl, inner_zero_right, zero_add]
  exact tsum_congr fun n ↦
    (inner_createSector_right n f ((Ψ : SymFock H) (n + 1)) ((Φ : SymFock H) n)).symm

/-- `annihilOp f` and `createOp f` are formal adjoints on `numberOpSqrt.domain`. -/
theorem annihilOp_isFormalAdjoint_createOp (f : H) :
    (annihilOp f).IsFormalAdjoint (createOp f) :=
  fun Ψ Φ ↦ inner_annihilOp_eq_inner_createOp f Ψ Φ

/-- Symmetric partner `createOp f` is formally adjoint to `annihilOp f`. -/
theorem createOp_isFormalAdjoint_annihilOp (f : H) :
    (createOp f).IsFormalAdjoint (annihilOp f) :=
  (annihilOp_isFormalAdjoint_createOp f).symm

/-! ### 2. Exact CCR on $\mathcal{D}(N)$ and Field Operators -/

/-- `annihilOp g` maps `(numberOp (H := H)).domain` into `(numberOpSqrt (H := H)).domain`. -/
theorem annihilOp_mem_numberOpSqrt_domain (g : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    annihilOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := H)).domain := by
  rw [mem_numberOpSqrt_domain_iff]
  have hs := (summable_nat_add_iff 1).mpr ((mem_numberOp_domain_iff _).mp hΨ)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hs.mul_left (‖g‖ ^ 2))
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (((annihilSector n g).le_opNorm (Ψ (n + 1))).trans
      (mul_le_mul_of_nonneg_right (norm_annihilSector_le n g) (norm_nonneg _))) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
  change (n : ℝ) * ‖annihilSector n g (Ψ (n + 1))‖ ^ 2 ≤ _
  have hn : (n : ℝ) * ((n + 1 : ℝ) * ‖g‖ ^ 2 * ‖Ψ (n + 1)‖ ^ 2) ≤
      ‖g‖ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖Ψ (n + 1)‖ ^ 2) := by
    push_cast
    have hnn : (n : ℝ) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    nlinarith [mul_le_mul_of_nonneg_right hnn (mul_nonneg (sq_nonneg ‖g‖) (sq_nonneg ‖Ψ (n + 1)‖))]
  exact (mul_le_mul_of_nonneg_left h2 n.cast_nonneg).trans hn

/-- `createOp g` maps `(numberOp (H := H)).domain` into `(numberOpSqrt (H := H)).domain`. -/
theorem createOp_mem_numberOpSqrt_domain (g : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := H)).domain := by
  rw [mem_numberOpSqrt_domain_iff, ← summable_nat_add_iff 1]
  have hs1 := (mem_numberOp_domain_iff _).mp hΨ
  have hs2 : Summable (fun n : ℕ ↦ ‖Ψ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp Ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hmaj : Summable (fun n : ℕ ↦ ‖g‖ ^ 2 * (4 * (n : ℝ) ^ 2 * ‖Ψ n‖ ^ 2 + ‖Ψ n‖ ^ 2)) :=
    ((hs1.mul_left 4).congr (fun _ ↦ by ring) |>.add hs2).mul_left (‖g‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (((createSector n g).le_opNorm (Ψ n)).trans
      (mul_le_mul_of_nonneg_right (norm_createSector_le n g) (norm_nonneg _))) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
  change ((n + 1 : ℕ) : ℝ) * ‖createSector n g (Ψ n)‖ ^ 2 ≤ _
  have hn_le : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 + 1 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · norm_num
    · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith
  have hpoly : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℝ) * ‖g‖ ^ 2 * ‖Ψ n‖ ^ 2) ≤
      ‖g‖ ^ 2 * (4 * (n : ℝ) ^ 2 * ‖Ψ n‖ ^ 2 + ‖Ψ n‖ ^ 2) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn_le (mul_nonneg (sq_nonneg ‖g‖) (sq_nonneg ‖Ψ n‖))]
  exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (n + 1))).trans hpoly

/-- **Exact bosonic CCR on $\mathcal{D}(N)$**:
`[a(f), a^*(g)] Ψ = ⟪f, g⟫_ℂ • Ψ` for every `Ψ ∈ (numberOp (H := H)).domain`. -/
theorem annihilOp_createOp_sub_createOp_annihilOp (f g : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    annihilOp f ⟨createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain g hΨ⟩ -
      createOp g ⟨annihilOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain f hΨ⟩ =
      ⟪f, g⟫_ℂ • Ψ := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply]
  cases n with
  | zero =>
    change annihilSector 0 f (createSector 0 g (Ψ 0)) - 0 = ⟪f, g⟫_ℂ • Ψ 0
    rw [sub_zero]; exact annihilSector_createSector_zero f g (Ψ 0)
  | succ m => exact annihilSector_createSector_succ m f g (Ψ (m + 1))

/-- Annihilation operators commute on `(numberOp (H := H)).domain`. -/
theorem annihilOp_comm_on_numberOp_domain (f g : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    annihilOp f ⟨annihilOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain g hΨ⟩ =
      annihilOp g ⟨annihilOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain f hΨ⟩ :=
  lp.ext (funext fun n ↦ DFunLike.congr_fun (annihilSector_comm n f g) (Ψ (n + 2)))

/-- Creation operators commute on `(numberOp (H := H)).domain`. -/
theorem createOp_comm_on_numberOp_domain (f g : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    createOp f ⟨createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain g hΨ⟩ =
      createOp g ⟨createOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain f hΨ⟩ := by
  have h : ∀ n : ℕ,
      createOp f ⟨createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain g hΨ⟩ n =
      createOp g ⟨createOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        createOp_mem_numberOpSqrt_domain f hΨ⟩ n := by
    intro n
    cases n with
    | zero =>
      have hzL : createOp f ⟨createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          createOp_mem_numberOpSqrt_domain g hΨ⟩ 0 = 0 := rfl
      have hzR : createOp g ⟨createOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          createOp_mem_numberOpSqrt_domain f hΨ⟩ 0 = 0 := rfl
      rw [hzL, hzR]
    | succ m =>
      have hsL : createOp f ⟨createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          createOp_mem_numberOpSqrt_domain g hΨ⟩ (m + 1) =
          createSector m f (createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ m) := rfl
      have hsR : createOp g ⟨createOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          createOp_mem_numberOpSqrt_domain f hΨ⟩ (m + 1) =
          createSector m g (createOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ m) := rfl
      rw [hsL, hsR]
      cases m with
      | zero =>
        have h0g : createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ 0 = 0 := rfl
        have h0f : createOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ 0 = 0 := rfl
        rw [h0g, h0f, map_zero, map_zero]
      | succ k =>
        have hsg : createOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ (k + 1) =
            createSector k g (Ψ k) := rfl
        have hsf : createOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ (k + 1) =
            createSector k f (Ψ k) := rfl
        rw [hsg, hsf]
        exact DFunLike.congr_fun (createSector_comm k f g) (Ψ k)
  exact lp.ext (funext h)

/-- Unbounded Segal field operator $\Phi_S(f) = a^*(f) + a(f)$ on `(numberOpSqrt (H := H)).domain`.
-/
def fieldOp (f : H) : SymFock H →ₗ.[ℂ] SymFock H where
  domain := (numberOpSqrt (H := H)).domain
  toFun := createOpLinear f + annihilOpLinear f

@[simp, grind =] theorem fieldOp_domain (f : H) :
    (fieldOp f).domain = (numberOpSqrt (H := H)).domain := rfl

@[simp, grind =] theorem fieldOp_apply (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    fieldOp f Ψ = createOp f Ψ + annihilOp f Ψ := rfl

/-- `fieldOp f` is symmetric on `numberOpSqrt.domain`. -/
theorem fieldOp_isSymmetric (f : H) : (fieldOp f).IsFormalAdjoint (fieldOp f) := by
  intro Ψ Φ
  change ⟪createOp f Ψ + annihilOp f Ψ, (Φ : SymFock H)⟫_ℂ =
    ⟪(Ψ : SymFock H), createOp f Φ + annihilOp f Φ⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_annihilOp_eq_inner_createOp f Ψ Φ,
    ← inner_conj_symm (Ψ : SymFock H) (annihilOp f Φ),
    inner_annihilOp_eq_inner_createOp f Φ Ψ, inner_conj_symm]; abel

/-- Relative bound `‖fieldOp f Ψ‖ ≤ 2 * ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖`. -/
theorem norm_fieldOp_le (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖fieldOp f Ψ‖ ≤ 2 * ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := by
  rw [fieldOp_apply]
  exact (norm_add_le _ _).trans
    (by linarith [norm_createOp_le f Ψ, norm_annihilOp_le_shiftSqrt f Ψ])

/-- Skew-Hermitian field generator $A(f) = a^*(f) - a(f)$ of `t ↦ weylOp (t • f)` on
`(numberOpSqrt (H := H)).domain`. -/
def antiFieldOp (f : H) : SymFock H →ₗ.[ℂ] SymFock H where
  domain := (numberOpSqrt (H := H)).domain
  toFun := createOpLinear f - annihilOpLinear f

@[simp, grind =] theorem antiFieldOp_domain (f : H) :
    (antiFieldOp f).domain = (numberOpSqrt (H := H)).domain := rfl

@[simp, grind =] theorem antiFieldOp_apply (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    antiFieldOp f Ψ = createOp f Ψ - annihilOp f Ψ := rfl

/-- Skew-symmetry `⟪antiFieldOp f Ψ, Φ⟫_ℂ = -⟪Ψ, antiFieldOp f Φ⟫_ℂ` on `numberOpSqrt.domain`. -/
theorem inner_antiFieldOp_left (f : H) (Ψ Φ : (numberOpSqrt (H := H)).domain) :
    ⟪antiFieldOp f Ψ, (Φ : SymFock H)⟫_ℂ = -⟪(Ψ : SymFock H), antiFieldOp f Φ⟫_ℂ := by
  change ⟪createOp f Ψ - annihilOp f Ψ, (Φ : SymFock H)⟫_ℂ =
    -⟪(Ψ : SymFock H), createOp f Φ - annihilOp f Φ⟫_ℂ
  rw [inner_sub_left, inner_sub_right, inner_annihilOp_eq_inner_createOp f Ψ Φ,
    ← inner_conj_symm (Ψ : SymFock H) (annihilOp f Φ),
    inner_annihilOp_eq_inner_createOp f Φ Ψ, inner_conj_symm]; ring

/-- Relative bound `‖antiFieldOp f Ψ‖ ≤ 2 * ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖`. -/
theorem norm_antiFieldOp_le (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖antiFieldOp f Ψ‖ ≤ 2 * ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := by
  rw [antiFieldOp_apply]
  exact (norm_sub_le _ _).trans
    (by linarith [norm_createOp_le f Ψ, norm_annihilOp_le_shiftSqrt f Ψ])

theorem fieldOp_mem_numberOpSqrt_domain (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    fieldOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈ (numberOpSqrt (H := H)).domain :=
  (numberOpSqrt (H := H)).domain.add_mem
    (createOp_mem_numberOpSqrt_domain f hΨ) (annihilOp_mem_numberOpSqrt_domain f hΨ)

theorem antiFieldOp_mem_numberOpSqrt_domain (g : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    antiFieldOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := H)).domain :=
  (numberOpSqrt (H := H)).domain.sub_mem
    (createOp_mem_numberOpSqrt_domain g hΨ) (annihilOp_mem_numberOpSqrt_domain g hΨ)

/-- Field commutator on `numberOp.domain`:
`[fieldOp f, antiFieldOp g] Ψ = 2 * Re ⟪f, g⟫ • Ψ`. -/
theorem fieldOp_antiFieldOp_sub_antiFieldOp_fieldOp (f g : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    fieldOp f ⟨antiFieldOp g ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        antiFieldOp_mem_numberOpSqrt_domain g hΨ⟩ -
      antiFieldOp g ⟨fieldOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        fieldOp_mem_numberOpSqrt_domain f hΨ⟩ =
      ((2 * (⟪f, g⟫_ℂ).re : ℝ) : ℂ) • Ψ := by
  let Ψs : (numberOpSqrt (H := H)).domain := ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩
  have hcr_f := createOp_mem_numberOpSqrt_domain f hΨ
  have han_f := annihilOp_mem_numberOpSqrt_domain f hΨ
  have hcr_g := createOp_mem_numberOpSqrt_domain g hΨ
  have han_g := annihilOp_mem_numberOpSqrt_domain g hΨ
  have h1 : fieldOp f ⟨antiFieldOp g Ψs, antiFieldOp_mem_numberOpSqrt_domain g hΨ⟩ =
      createOp f ⟨createOp g Ψs, hcr_g⟩ - createOp f ⟨annihilOp g Ψs, han_g⟩ +
        (annihilOp f ⟨createOp g Ψs, hcr_g⟩ - annihilOp f ⟨annihilOp g Ψs, han_g⟩) := by
    change createOpLinear f ⟨createOpLinear g Ψs - annihilOpLinear g Ψs,
        antiFieldOp_mem_numberOpSqrt_domain g hΨ⟩ +
      annihilOpLinear f ⟨createOpLinear g Ψs - annihilOpLinear g Ψs,
        antiFieldOp_mem_numberOpSqrt_domain g hΨ⟩ = _
    rw [show (⟨createOpLinear g Ψs - annihilOpLinear g Ψs,
        antiFieldOp_mem_numberOpSqrt_domain g hΨ⟩ : (numberOpSqrt (H := H)).domain) =
      ⟨createOpLinear g Ψs, hcr_g⟩ - ⟨annihilOpLinear g Ψs, han_g⟩ from Subtype.ext rfl,
      map_sub, map_sub]
    rfl
  have h2 : antiFieldOp g ⟨fieldOp f Ψs, fieldOp_mem_numberOpSqrt_domain f hΨ⟩ =
      createOp g ⟨createOp f Ψs, hcr_f⟩ + createOp g ⟨annihilOp f Ψs, han_f⟩ -
        (annihilOp g ⟨createOp f Ψs, hcr_f⟩ + annihilOp g ⟨annihilOp f Ψs, han_f⟩) := by
    change createOpLinear g ⟨createOpLinear f Ψs + annihilOpLinear f Ψs,
        fieldOp_mem_numberOpSqrt_domain f hΨ⟩ -
      annihilOpLinear g ⟨createOpLinear f Ψs + annihilOpLinear f Ψs,
        fieldOp_mem_numberOpSqrt_domain f hΨ⟩ = _
    rw [show (⟨createOpLinear f Ψs + annihilOpLinear f Ψs,
        fieldOp_mem_numberOpSqrt_domain f hΨ⟩ : (numberOpSqrt (H := H)).domain) =
      ⟨createOpLinear f Ψs, hcr_f⟩ + ⟨annihilOpLinear f Ψs, han_f⟩ from Subtype.ext rfl,
      map_add, map_add]
    rfl
  change fieldOp f ⟨antiFieldOp g Ψs, antiFieldOp_mem_numberOpSqrt_domain g hΨ⟩ -
      antiFieldOp g ⟨fieldOp f Ψs, fieldOp_mem_numberOpSqrt_domain f hΨ⟩ = _
  rw [h1, h2]
  have hcr_comm : createOp f ⟨createOp g Ψs, hcr_g⟩ = createOp g ⟨createOp f Ψs, hcr_f⟩ :=
    createOp_comm_on_numberOp_domain f g hΨ
  have han_comm : annihilOp f ⟨annihilOp g Ψs, han_g⟩ =
      annihilOp g ⟨annihilOp f Ψs, han_f⟩ :=
    annihilOp_comm_on_numberOp_domain f g hΨ
  have hccr1 : annihilOp f ⟨createOp g Ψs, hcr_g⟩ -
      createOp g ⟨annihilOp f Ψs, han_f⟩ = ⟪f, g⟫_ℂ • Ψ :=
    annihilOp_createOp_sub_createOp_annihilOp f g hΨ
  have hccr2 : annihilOp g ⟨createOp f Ψs, hcr_f⟩ -
      createOp f ⟨annihilOp g Ψs, han_g⟩ = ⟪g, f⟫_ℂ • Ψ :=
    annihilOp_createOp_sub_createOp_annihilOp g f hΨ
  rw [hcr_comm, han_comm]
  have hre : ⟪f, g⟫_ℂ + ⟪g, f⟫_ℂ = ((2 * (⟪f, g⟫_ℂ).re : ℝ) : ℂ) := by
    rw [← inner_conj_symm g f, Complex.add_conj]
  calc
    (createOp g ⟨createOp f Ψs, hcr_f⟩ -
        createOp f ⟨annihilOp g Ψs, han_g⟩ +
        (annihilOp f ⟨createOp g Ψs, hcr_g⟩ -
          annihilOp g ⟨annihilOp f Ψs, han_f⟩)) -
      (createOp g ⟨createOp f Ψs, hcr_f⟩ +
        createOp g ⟨annihilOp f Ψs, han_f⟩ -
        (annihilOp g ⟨createOp f Ψs, hcr_f⟩ +
          annihilOp g ⟨annihilOp f Ψs, han_f⟩))
      = (annihilOp f ⟨createOp g Ψs, hcr_g⟩ -
          createOp g ⟨annihilOp f Ψs, han_f⟩) +
          (annihilOp g ⟨createOp f Ψs, hcr_f⟩ -
          createOp f ⟨annihilOp g Ψs, han_g⟩) := by
        abel
    _ = ⟪f, g⟫_ℂ • Ψ + ⟪g, f⟫_ℂ • Ψ := by rw [hccr1, hccr2]
    _ = ((2 * (⟪f, g⟫_ℂ).re : ℝ) : ℂ) • Ψ := by rw [← add_smul, hre]

/-- Inner product of `numberOpSqrt` on coherent vectors:
`⟪numberOpSqrt (expVec u), numberOpSqrt (expVec v)⟫_ℂ = ⟪u, v⟫_ℂ * exp ⟪u, v⟫_ℂ`. -/
theorem inner_numberOpSqrt_expVec (u v : H) :
    ⟪numberOpSqrt ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩,
      numberOpSqrt ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩⟫_ℂ =
      ⟪u, v⟫_ℂ * Complex.exp ⟪u, v⟫_ℂ := by
  have hs := lp.summable_inner (𝕜 := ℂ)
    (numberOpSqrt ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩)
    (numberOpSqrt ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩)
  rw [lp.inner_eq_tsum, hs.tsum_eq_zero_add]
  simp only [numberOpSqrt_apply, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul,
    inner_zero_left, zero_add]
  have hterm : (fun n : ℕ ↦
      ⟪(((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • expVec u (n + 1)),
        (((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • expVec v (n + 1))⟫_ℂ) =
      fun n : ℕ ↦ ⟪u, v⟫_ℂ * (⟪u, v⟫_ℂ ^ n / (n.factorial : ℂ)) := by
    ext n
    have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hsc : (Real.sqrt ((n + 1 : ℕ) : ℝ) * (Real.sqrt ((n + 1).factorial : ℝ))⁻¹) *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) * (Real.sqrt ((n + 1).factorial : ℝ))⁻¹) =
        (n.factorial : ℝ)⁻¹ := by
      have hsq : (Real.sqrt ((n + 1 : ℕ) : ℝ) * (Real.sqrt ((n + 1).factorial : ℝ))⁻¹) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) * (Real.sqrt ((n + 1).factorial : ℝ))⁻¹) =
          (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 * ((Real.sqrt ((n + 1).factorial : ℝ))⁻¹) ^ 2 := by ring
      rw [hsq, Real.sq_sqrt h1.le, inv_pow,
        Real.sq_sqrt (Nat.cast_pos.mpr (n + 1).factorial_pos).le,
        Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ h1.ne']
    rw [expVec_apply, expVec_apply, smul_smul, smul_smul, inner_smul_left, inner_smul_right,
      inner_symPow, pow_succ', ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.conj_ofReal, ← Complex.ofReal_mul,
      hsc, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]; ring
  rw [hterm, tsum_mul_left, Complex.exp_eq_exp_ℂ,
    (NormedSpace.expSeries_div_hasSum_exp ⟪u, v⟫_ℂ).tsum_eq]

end CreationAnnihilation

/-! ### 3. Higher-Order $(N + 1)^{s/2}$ Bounds and $\mathrm{d}\Gamma(A)^{1/2}$ Bounds -/

section EnergyBounds

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_rpow_numberOp_addBounded_one_sq (p : ℝ)
    (Ψ : (((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one) p).domain) :
    ‖((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one) p Ψ‖ ^ 2 =
      ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 * p) * ‖(Ψ : SymFock H) n‖ ^ 2 := by
  have heq := rpow_numberOp_addBounded_one_eq (H := H) p
  have hΨ' : (Ψ : SymFock H) ∈
      (fockWeightOp (H := H) (fun n : ℕ ↦ ((((n + 1 : ℝ) ^ p : ℝ) : ℂ)))).domain := by
    rw [← heq]; exact Ψ.property
  rw [linearPMap_congr_apply heq Ψ.property hΨ', norm_sq_fockWeightOp]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]

omit [CompleteSpace H] in
private lemma mem_rpow_numberOp_addBounded_one_domain_iff (p : ℝ) (Ψ : SymFock H) :
    Ψ ∈ (((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one) p).domain ↔
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * p) * ‖Ψ n‖ ^ 2) := by
  rw [rpow_numberOp_addBounded_one_eq, fockWeightOp_domain, mem_fockWeightDomain_iff_summable]
  refine summable_congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]

omit [CompleteSpace H] in
/-- Higher-order $(N + 1)^{s/2}$ domain preservation and bound for `annihilOp f` (`s ≥ 0`). -/
theorem norm_rpow_numberOp_addBounded_one_annihilOp_le {s : ℝ} (hs : 0 ≤ s) (f : H)
    {Ψ : SymFock H} (hΨ : Ψ ∈ (((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
      ((s + 1) / 2)).domain) :
    ∃ (hΨ_sqrt : Ψ ∈ (numberOpSqrt (H := H)).domain)
      (h_mem : annihilOp f ⟨Ψ, hΨ_sqrt⟩ ∈ (((numberOp (H := H)).addBounded 1).rpow
        ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
        ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
        (s / 2)).domain),
      ‖((numberOp (H := H)).addBounded 1).rpow
        ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
        ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
        (s / 2) ⟨annihilOp f ⟨Ψ, hΨ_sqrt⟩, h_mem⟩‖ ≤
      ‖f‖ * ‖((numberOp (H := H)).addBounded 1).rpow
        ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
        ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
        ((s + 1) / 2) ⟨Ψ, hΨ⟩‖ := by
  have hΨ_half : Ψ ∈ (((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
      (1 / 2)).domain :=
    LinearPMap.rpow_domain_le_of_le _ _ (by norm_num) (by linarith) hΨ
  have hΨ_sqrt : Ψ ∈ (numberOpSqrt (H := H)).domain := by
    rwa [numberOp_addBounded_one_rpow_half_eq_numberOpShiftSqrt,
      numberOpShiftSqrt_domain_eq_numberOpSqrt_domain] at hΨ_half
  have hs_orig := (mem_rpow_numberOp_addBounded_one_domain_iff ((s + 1) / 2) Ψ).mp hΨ
  have hs_shift : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) + 1) ^ (s + 1) * ‖Ψ (n + 1)‖ ^ 2) := by
    rw [show (fun n : ℕ ↦ ((n + 1 : ℝ) + 1) ^ (s + 1) * ‖Ψ (n + 1)‖ ^ 2) =
        fun n ↦ (((n + 1 : ℕ) : ℝ) + 1) ^ (2 * ((s + 1) / 2)) * ‖Ψ (n + 1)‖ ^ 2 by
      ext n; push_cast; ring_nf]
    exact (summable_nat_add_iff 1).mpr hs_orig
  have hterm : ∀ n : ℕ, ((n : ℝ) + 1) ^ (2 * (s / 2)) *
      ‖annihilOp f ⟨Ψ, hΨ_sqrt⟩ n‖ ^ 2 ≤
      ‖f‖ ^ 2 * (((n + 1 : ℝ) + 1) ^ (s + 1) * ‖Ψ (n + 1)‖ ^ 2) := fun n ↦ by
    have h2 := pow_le_pow_left₀ (norm_nonneg (annihilSector n f (Ψ (n + 1))))
      (((annihilSector n f).le_opNorm (Ψ (n + 1))).trans
        (mul_le_mul_of_nonneg_right (norm_annihilSector_le n f) (norm_nonneg _))) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
    have hrpow : ((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (s + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hmono : ((n : ℝ) + 1) ^ (s + 1) ≤ ((n + 1 : ℝ) + 1) ^ (s + 1) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    rw [show 2 * (s / 2) = s by ring]
    change ((n : ℝ) + 1) ^ s * ‖annihilSector n f (Ψ (n + 1))‖ ^ 2 ≤ _
    calc
      ((n : ℝ) + 1) ^ s * ‖annihilSector n f (Ψ (n + 1))‖ ^ 2
        ≤ ((n : ℝ) + 1) ^ s * (((n : ℝ) + 1) * ‖f‖ ^ 2 * ‖Ψ (n + 1)‖ ^ 2) := by gcongr
      _ = ‖f‖ ^ 2 * (((n : ℝ) + 1) ^ (s + 1) * ‖Ψ (n + 1)‖ ^ 2) := by
          rw [← hrpow]; ring
      _ ≤ ‖f‖ ^ 2 * (((n + 1 : ℝ) + 1) ^ (s + 1) * ‖Ψ (n + 1)‖ ^ 2) := by gcongr
  have hsum_an := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm
    (hs_shift.mul_left (‖f‖ ^ 2))
  have h_mem := (mem_rpow_numberOp_addBounded_one_domain_iff (s / 2) _).mpr hsum_an
  refine ⟨hΨ_sqrt, h_mem, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [norm_rpow_numberOp_addBounded_one_sq (s / 2), mul_pow,
    norm_rpow_numberOp_addBounded_one_sq ((s + 1) / 2)]
  calc
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 * (s / 2)) * ‖annihilOp f ⟨Ψ, hΨ_sqrt⟩ n‖ ^ 2
      ≤ ∑' n : ℕ, ‖f‖ ^ 2 * (((n + 1 : ℝ) + 1) ^ (s + 1) * ‖Ψ (n + 1)‖ ^ 2) :=
        Summable.tsum_le_tsum hterm hsum_an (hs_shift.mul_left (‖f‖ ^ 2))
    _ = ‖f‖ ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) + 1) ^ (s + 1) * ‖Ψ (n + 1)‖ ^ 2 := tsum_mul_left
    _ ≤ ‖f‖ ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 * ((s + 1) / 2)) * ‖Ψ n‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [hs_orig.tsum_eq_zero_add]
        refine le_add_of_nonneg_of_le (by positivity) (le_of_eq (tsum_congr fun n ↦ ?_))
        push_cast; ring_nf

omit [CompleteSpace H] in
/-- Higher-order $(N + 1)^{s/2}$ domain preservation and bound for `createOp f` (`s ≥ 0`). -/
theorem norm_rpow_numberOp_addBounded_one_createOp_le {s : ℝ} (hs : 0 ≤ s) (f : H)
    {Ψ : SymFock H} (hΨ : Ψ ∈ (((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
      ((s + 1) / 2)).domain) :
    ∃ (hΨ_sqrt : Ψ ∈ (numberOpSqrt (H := H)).domain)
      (h_mem : createOp f ⟨Ψ, hΨ_sqrt⟩ ∈ (((numberOp (H := H)).addBounded 1).rpow
        ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
        ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
        (s / 2)).domain),
      ‖((numberOp (H := H)).addBounded 1).rpow
        ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
        ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
        (s / 2) ⟨createOp f ⟨Ψ, hΨ_sqrt⟩, h_mem⟩‖ ≤
      (2 : ℝ) ^ (s / 2) * ‖f‖ * ‖((numberOp (H := H)).addBounded 1).rpow
        ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
        ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
        ((s + 1) / 2) ⟨Ψ, hΨ⟩‖ := by
  have hΨ_half : Ψ ∈ (((numberOp (H := H)).addBounded 1).rpow
      ((numberOp (H := H)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := H)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
      (1 / 2)).domain :=
    LinearPMap.rpow_domain_le_of_le _ _ (by norm_num) (by linarith) hΨ
  have hΨ_sqrt : Ψ ∈ (numberOpSqrt (H := H)).domain := by
    rwa [numberOp_addBounded_one_rpow_half_eq_numberOpShiftSqrt,
      numberOpShiftSqrt_domain_eq_numberOpSqrt_domain] at hΨ_half
  have hs_orig := (mem_rpow_numberOp_addBounded_one_domain_iff ((s + 1) / 2) Ψ).mp hΨ
  have hterm : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (2 * (s / 2)) *
      ‖createOp f ⟨Ψ, hΨ_sqrt⟩ (n + 1)‖ ^ 2 ≤
      (2 : ℝ) ^ s * ‖f‖ ^ 2 * (((n : ℝ) + 1) ^ (2 * ((s + 1) / 2)) * ‖Ψ n‖ ^ 2) := fun n ↦ by
    have h2 := pow_le_pow_left₀ (norm_nonneg (createSector n f (Ψ n)))
      (((createSector n f).le_opNorm (Ψ n)).trans
        (mul_le_mul_of_nonneg_right (norm_createSector_le n f) (norm_nonneg _))) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
    have h2s : ((n : ℝ) + 2) ^ s ≤ (2 : ℝ) ^ s * ((n : ℝ) + 1) ^ s := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hs
    have hrpow : ((n : ℝ) + 1) ^ s * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (s + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [show 2 * (s / 2) = s by ring, show 2 * ((s + 1) / 2) = s + 1 by ring]
    change (((n + 1 : ℕ) : ℝ) + 1) ^ s * ‖createSector n f (Ψ n)‖ ^ 2 ≤ _
    push_cast
    calc
      ((n : ℝ) + 1 + 1) ^ s * ‖createSector n f (Ψ n)‖ ^ 2
        ≤ ((n : ℝ) + 2) ^ s * (((n : ℝ) + 1) * ‖f‖ ^ 2 * ‖Ψ n‖ ^ 2) := by
          rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; gcongr
      _ ≤ ((2 : ℝ) ^ s * ((n : ℝ) + 1) ^ s) * (((n : ℝ) + 1) * ‖f‖ ^ 2 * ‖Ψ n‖ ^ 2) := by
          gcongr
      _ = (2 : ℝ) ^ s * ‖f‖ ^ 2 * (((n : ℝ) + 1) ^ (s + 1) * ‖Ψ n‖ ^ 2) := by
          rw [← hrpow]; ring
  have hsum_succ := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm
    (hs_orig.mul_left ((2 : ℝ) ^ s * ‖f‖ ^ 2))
  have hsum_cr : Summable (fun n : ℕ ↦
      ((n : ℝ) + 1) ^ (2 * (s / 2)) * ‖createOp f ⟨Ψ, hΨ_sqrt⟩ n‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hsum_succ
  have h_mem := (mem_rpow_numberOp_addBounded_one_domain_iff (s / 2) _).mpr hsum_cr
  refine ⟨hΨ_sqrt, h_mem, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [norm_rpow_numberOp_addBounded_one_sq (s / 2), hsum_cr.tsum_eq_zero_add,
    show createOp f ⟨Ψ, hΨ_sqrt⟩ 0 = 0 from rfl, norm_zero, zero_pow two_ne_zero, mul_zero,
    zero_add, mul_pow, mul_pow, norm_rpow_numberOp_addBounded_one_sq ((s + 1) / 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ (s / 2)) 2, ← Real.rpow_mul (by norm_num),
    show s / 2 * ((2 : ℕ) : ℝ) = s by push_cast; ring]
  calc
    ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (2 * (s / 2)) * ‖createOp f ⟨Ψ, hΨ_sqrt⟩ (n + 1)‖ ^ 2
      ≤ ∑' n : ℕ, (2 : ℝ) ^ s * ‖f‖ ^ 2 *
          (((n : ℝ) + 1) ^ (2 * ((s + 1) / 2)) * ‖Ψ n‖ ^ 2) :=
        Summable.tsum_le_tsum hterm hsum_succ (hs_orig.mul_left ((2 : ℝ) ^ s * ‖f‖ ^ 2))
    _ = (2 : ℝ) ^ s * ‖f‖ ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 * ((s + 1) / 2)) * ‖Ψ n‖ ^ 2 :=
        tsum_mul_left

/-- Intertwining `symMap (n + 1) U (createSector n f φ) = createSector n (U f) (symMap n U φ)`. -/
theorem symMap_createSector (n : ℕ) (U : H →L[ℂ] H) (f : H) (φ : SymSector H n) :
    symMap (n + 1) U (createSector n f φ) = createSector n (U f) (symMap n U φ) := by
  refine DFunLike.congr_fun (ext_symSector_clm (S := symMap (n + 1) U ∘L createSector n f)
    (T := createSector n (U f) ∘L symMap n U) fun g ↦ eq_of_inner_symPow_right fun h ↦ ?_) φ
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, symMap_adjoint, symMap_symPow,
    inner_createSector_left, annihilSector_symPow, inner_smul_right, inner_symPow,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    inner_createSector_left, annihilSector_symPow, inner_smul_right, symMap_symPow, inner_symPow]

/-- Pull-through commutator on sectors:
`dGammaSectorOp A hA (n + 1) (createSector n f φ) - createSector n f (dGammaSectorOp A hA n φ) =`
`createSector n (A f) φ` for `f ∈ A.domain` and `φ ∈ (dGammaSectorOp A hA n).domain`. -/
theorem dGammaSectorOp_createSector_sub {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (n : ℕ)
    {f : H} (hf : f ∈ A.domain) (φ : (dGammaSectorOp A hA n).domain) :
    ∃ hdom : createSector n f (φ : SymSector H n) ∈ (dGammaSectorOp A hA (n + 1)).domain,
      dGammaSectorOp A hA (n + 1) ⟨createSector n f (φ : SymSector H n), hdom⟩ -
        createSector n f (dGammaSectorOp A hA n φ) =
        createSector n (A ⟨f, hf⟩) (φ : SymSector H n) := by
  let U : ℝ → H →L[ℂ] H := fun t ↦ (A.spectralPVM hA).integral (expISymbol t)
  let Gn := dGammaSectorGroup A hA n
  have hUn := isUnitary_dGammaSectorGroup A hA n
  have hφG : (φ : SymSector H n) ∈ Gn.domain := by
    have h1 : (φ : SymSector H n) ∈ (Gn.stoneGenerator hUn).domain := φ.property
    rwa [Gn.stoneGenerator_domain hUn, Gn.mem_complexDomain_iff hUn] at h1
  obtain ⟨y, hy⟩ := (Gn.mem_domain_iff_tendsto (φ : SymSector H n)).mp hφG
  have hy_eq : y = Complex.I • dGammaSectorOp A hA n φ := by
    change y = Complex.I • Gn.stoneGenerator hUn ⟨(φ : SymSector H n), φ.property⟩
    rw [Gn.stoneGenerator_apply hUn, Gn.complexGenerator_apply hUn,
      Gn.generator_eq_of_tendsto hφG hy, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have huf : Tendsto (fun t : ℝ ↦ (1 / t) • (U t f - f)) (𝓝[>] 0)
      (𝓝 (Complex.I • A ⟨f, hf⟩)) := tendsto_pvmUnitaryGroup_slope hA ⟨f, hf⟩
  have hGn_cont : Tendsto (fun t : ℝ ↦ Gn t (φ : SymSector H n)) (𝓝[>] 0)
      (𝓝 (φ : SymSector H n)) := by
    have h0 := (Gn.continuousAt_zero' (φ : SymSector H n)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    change Tendsto (fun t : ℝ ↦ Gn t (φ : SymSector H n)) (𝓝[>] 0) (𝓝 (Gn 0 (φ : SymSector H n)))
      at h0
    rw [Gn.map_zero_apply] at h0
    exact h0
  have hterm1 : Tendsto
      (fun t : ℝ ↦ createSector n ((1 / t) • (U t f - f)) (Gn t (φ : SymSector H n)))
      (𝓝[>] 0) (𝓝 (createSector n (Complex.I • A ⟨f, hf⟩) (φ : SymSector H n))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let C : ℝ := Real.sqrt (n + 1 : ℝ)
    have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
    let M : ℝ := ‖(φ : SymSector H n)‖ + 1
    let N : ℝ := ‖Complex.I • A ⟨f, hf⟩‖ + 1
    have hu_close := (Metric.tendsto_nhds.mp huf) (ε / (2 * C * M)) (by positivity)
    have hv_close := (Metric.tendsto_nhds.mp hGn_cont) (min 1 (ε / (2 * C * N))) (by positivity)
    filter_upwards [hu_close, hv_close] with t ht_u ht_v
    rw [dist_eq_norm] at ht_u ht_v ⊢
    have hv_norm : ‖Gn t (φ : SymSector H n)‖ ≤ M := by
      have h1 : ‖Gn t (φ : SymSector H n) - (φ : SymSector H n)‖ < 1 :=
        ht_v.trans_le (min_le_left _ _)
      linarith [norm_sub_norm_le (Gn t (φ : SymSector H n)) (φ : SymSector H n)]
    have hsplit : createSector n ((1 / t) • (U t f - f)) (Gn t (φ : SymSector H n)) -
        createSector n (Complex.I • A ⟨f, hf⟩) (φ : SymSector H n) =
        createSector n ((1 / t) • (U t f - f) - Complex.I • A ⟨f, hf⟩)
          (Gn t (φ : SymSector H n)) +
          createSector n (Complex.I • A ⟨f, hf⟩)
            (Gn t (φ : SymSector H n) - (φ : SymSector H n)) := by
      have h1 : createSector n ((1 / t) • (U t f - f) - Complex.I • A ⟨f, hf⟩)
          (Gn t (φ : SymSector H n)) =
          createSector n ((1 / t) • (U t f - f)) (Gn t (φ : SymSector H n)) -
            createSector n (Complex.I • A ⟨f, hf⟩) (Gn t (φ : SymSector H n)) := by
        rw [sub_eq_add_neg, createSector_add_vec, ← neg_one_smul ℂ, createSector_smul_vec,
          neg_one_smul, FunLike.coe_add, FunLike.coe_neg, Pi.add_apply, Pi.neg_apply,
          ← sub_eq_add_neg]
      rw [h1, map_sub]; abel
    rw [hsplit]
    have hb1 : ‖createSector n ((1 / t) • (U t f - f) - Complex.I • A ⟨f, hf⟩)
        (Gn t (φ : SymSector H n))‖ < ε / 2 := by
      refine ((createSector n _).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (norm_createSector_le n _) (norm_nonneg _))).trans_lt ?_
      calc
        C * ‖(1 / t) • (U t f - f) - Complex.I • A ⟨f, hf⟩‖ * ‖Gn t (φ : SymSector H n)‖
          ≤ C * ‖(1 / t) • (U t f - f) - Complex.I • A ⟨f, hf⟩‖ * M := by gcongr
        _ < C * (ε / (2 * C * M)) * M := by gcongr
        _ = ε / 2 := by field_simp [hC.ne', (by positivity : M ≠ 0)]
    have hb2 : ‖createSector n (Complex.I • A ⟨f, hf⟩)
        (Gn t (φ : SymSector H n) - (φ : SymSector H n))‖ < ε / 2 := by
      refine ((createSector n _).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (norm_createSector_le n _) (norm_nonneg _))).trans_lt ?_
      have hv2 : ‖Gn t (φ : SymSector H n) - (φ : SymSector H n)‖ < ε / (2 * C * N) :=
        ht_v.trans_le (min_le_right _ _)
      calc
        C * ‖Complex.I • A ⟨f, hf⟩‖ * ‖Gn t (φ : SymSector H n) - (φ : SymSector H n)‖
          ≤ C * N * ‖Gn t (φ : SymSector H n) - (φ : SymSector H n)‖ := by
            gcongr; dsimp [N]; linarith
        _ < C * N * (ε / (2 * C * N)) := by gcongr
        _ = ε / 2 := by field_simp [hC.ne', (by positivity : N ≠ 0)]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hterm2 : Tendsto (fun t : ℝ ↦ createSector n f ((1 / t) • (Gn t (φ : SymSector H n) - φ)))
      (𝓝[>] 0) (𝓝 (createSector n f (Complex.I • dGammaSectorOp A hA n φ))) := by
    simpa only [Function.comp_def, ← hy_eq] using ((createSector n f).continuous.tendsto y).comp hy
  have hlim : Tendsto (fun t : ℝ ↦ (1 / t) •
      (dGammaSectorGroup A hA (n + 1) t (createSector n f (φ : SymSector H n)) -
        createSector n f (φ : SymSector H n)))
      (𝓝[>] 0) (𝓝 (Complex.I • (createSector n (A ⟨f, hf⟩) (φ : SymSector H n) +
        createSector n f (dGammaSectorOp A hA n φ)))) := by
    have heq : (fun t : ℝ ↦ (1 / t) •
        (dGammaSectorGroup A hA (n + 1) t (createSector n f (φ : SymSector H n)) -
          createSector n f (φ : SymSector H n))) = fun t : ℝ ↦
        createSector n ((1 / t) • (U t f - f)) (Gn t (φ : SymSector H n)) +
          createSector n f ((1 / t) • (Gn t (φ : SymSector H n) - φ)) := by
      funext t
      have hG1 : dGammaSectorGroup A hA (n + 1) t (createSector n f (φ : SymSector H n)) =
          createSector n (U t f) (Gn t (φ : SymSector H n)) :=
        symMap_createSector n (U t) f (φ : SymSector H n)
      have hvec : createSector n (U t f) (Gn t (φ : SymSector H n)) -
          createSector n f (φ : SymSector H n) =
          createSector n (U t f - f) (Gn t (φ : SymSector H n)) +
            createSector n f (Gn t (φ : SymSector H n) - φ) := by
        rw [sub_eq_add_neg (U t f) f, createSector_add_vec, ← neg_one_smul ℂ,
          createSector_smul_vec, neg_one_smul, FunLike.coe_add, FunLike.coe_neg, Pi.add_apply,
          Pi.neg_apply, map_sub]; abel
      simp_rw [← Complex.coe_smul]
      rw [hG1, hvec, smul_add, ← smul_apply, ← createSector_smul_vec, ← map_smul]
    rw [heq, createSector_smul_vec, map_smul, smul_add] at *
    exact hterm1.add hterm2
  obtain ⟨hdom, heq_dg⟩ := mem_dGammaSectorOp_of_tendsto hA hlim
  exact ⟨hdom, by rw [heq_dg, add_sub_cancel_right]⟩

/-- Energy-weighted annihilation bound: if `u ∈ dom(A^{1/2})` and `f = A^{1/2} u`, then
`‖annihilOp f Ψ‖ ≤ ‖u‖ * ‖(dGamma A hA)^{1/2} Ψ‖`. -/
theorem norm_annihilOp_le_dGamma_rpow_half {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {u : (A.rpow hA hA_nn (1 / 2)).domain} {f : H}
    (hf : f = A.rpow hA hA_nn (1 / 2) u) (Ψ : (numberOpSqrt (H := H)).domain)
    (hΨ_dG : (Ψ : SymFock H) ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain) :
    ‖annihilOp f Ψ‖ ≤ ‖(u : H)‖ * ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2) ⟨(Ψ : SymFock H), hΨ_dG⟩‖ := by
  have hΨ_lp : (Ψ : SymFock H) ∈ (lpDirectSum fun n ↦ (dGammaSectorOp A hA n).rpow
      (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n)
      (1 / 2)).domain := by rw [← rpow_dGamma hA hA_nn (1 / 2)]; exact hΨ_dG
  obtain ⟨hsec, hsum_dG⟩ := mem_lpDirectSum_domain_iff.mp hΨ_lp
  have hsec_bound : ∀ m : ℕ, ‖annihilOp f Ψ m‖ ^ 2 ≤
      ‖(u : H)‖ ^ 2 * ‖(dGammaSectorOp A hA (m + 1)).rpow
        (isSelfAdjoint_dGammaSectorOp A hA (m + 1))
        (isNonnegative_dGammaSectorOp hA hA_nn (m + 1)) (1 / 2)
        ⟨(Ψ : SymFock H) (m + 1), hsec (m + 1)⟩‖ ^ 2 := fun m ↦ by
    have hlim_u : Tendsto (fun K : ℕ ↦ cutRpowOp A hA (1 / 2) K (u : H)) atTop (𝓝 f) := by
      rw [hf]; exact LinearPMap.tendsto_rpow_apply hA hA_nn (1 / 2) u
    have hlim_an : Tendsto (fun K : ℕ ↦
        ‖annihilSector m (cutRpowOp A hA (1 / 2) K (u : H)) ((Ψ : SymFock H) (m + 1))‖ ^ 2)
        atTop (𝓝 (‖annihilOp f Ψ m‖ ^ 2)) := by
      refine (Tendsto.norm ?_).pow 2
      rw [Metric.tendsto_nhds]; intro ε hε
      let C : ℝ := Real.sqrt (m + 1 : ℝ) * (‖(Ψ : SymFock H) (m + 1)‖ + 1)
      have hC : 0 < C := by positivity
      filter_upwards [(Metric.tendsto_nhds.mp hlim_u) (ε / C) (by positivity)] with K hK
      rw [dist_eq_norm] at hK ⊢
      have hsub : annihilSector m (cutRpowOp A hA (1 / 2) K (u : H)) ((Ψ : SymFock H) (m + 1)) -
          annihilOp f Ψ m =
          annihilSector m (cutRpowOp A hA (1 / 2) K (u : H) - f) ((Ψ : SymFock H) (m + 1)) := by
        change annihilSector m (cutRpowOp A hA (1 / 2) K (u : H)) ((Ψ : SymFock H) (m + 1)) -
          annihilSector m f ((Ψ : SymFock H) (m + 1)) = _
        symm
        rw [sub_eq_add_neg, annihilSector_add_vec, ← neg_one_smul ℂ f, annihilSector_smul_vec,
          map_neg, map_one, neg_one_smul, FunLike.coe_add, FunLike.coe_neg, Pi.add_apply,
          Pi.neg_apply, ← sub_eq_add_neg]
      rw [hsub]
      refine ((annihilSector m _).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (norm_annihilSector_le m _) (norm_nonneg _))).trans_lt ?_
      have hleC : Real.sqrt (m + 1 : ℝ) * ‖cutRpowOp A hA (1 / 2) K (u : H) - f‖ *
          ‖(Ψ : SymFock H) (m + 1)‖ ≤ C * ‖cutRpowOp A hA (1 / 2) K (u : H) - f‖ := by
        dsimp [C]
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)) (norm_nonneg _)
      exact hleC.trans_lt ((mul_lt_mul_of_pos_left hK hC).trans_eq (mul_div_cancel₀ _ hC.ne'))
    refine le_of_tendsto hlim_an (Eventually.of_forall fun K ↦ ?_)
    have h1 := norm_sq_annihilSector_adjoint_le m (cutRpowOp A hA (1 / 2) K) (u : H)
      ((Ψ : SymFock H) (m + 1))
    have hcut := cutSqrtOp_adjoint_comp_self hA hA_nn K
    rw [adjoint_cutRpowOp] at hcut
    rw [adjoint_cutRpowOp, hcut] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (re_inner_dGammaSector_cut_le_rpow_half hA hA_nn (m + 1) K ⟨_, hsec (m + 1)⟩) (sq_nonneg _))
  have hs_an : Summable (fun m : ℕ ↦ ‖annihilOp f Ψ m‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (annihilOp f Ψ)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hs_dG1 : Summable (fun m : ℕ ↦
      ‖(u : H)‖ ^ 2 * ‖(dGammaSectorOp A hA (m + 1)).rpow
        (isSelfAdjoint_dGammaSectorOp A hA (m + 1))
        (isNonnegative_dGammaSectorOp hA hA_nn (m + 1)) (1 / 2)
        ⟨(Ψ : SymFock H) (m + 1), hsec (m + 1)⟩‖ ^ 2) :=
    ((summable_nat_add_iff 1).mpr hsum_dG).mul_left (‖(u : H)‖ ^ 2)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  have han := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (annihilOp f Ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at han
  have hdG_norm := norm_sq_lpDirectSum_apply _ ⟨(Ψ : SymFock H), hΨ_lp⟩ hsec
  rw [← linearPMap_congr_apply (rpow_dGamma hA hA_nn (1 / 2)) hΨ_dG hΨ_lp] at hdG_norm
  dsimp only at hdG_norm
  calc
    ‖annihilOp f Ψ‖ ^ 2 = ∑' m : ℕ, ‖annihilOp f Ψ m‖ ^ 2 := han
    _ ≤ ∑' m : ℕ, ‖(u : H)‖ ^ 2 *
        ‖(dGammaSectorOp A hA (m + 1)).rpow (isSelfAdjoint_dGammaSectorOp A hA (m + 1))
          (isNonnegative_dGammaSectorOp hA hA_nn (m + 1)) (1 / 2)
          ⟨(Ψ : SymFock H) (m + 1), hsec (m + 1)⟩‖ ^ 2 :=
        Summable.tsum_le_tsum hsec_bound hs_an hs_dG1
    _ = ‖(u : H)‖ ^ 2 * ∑' m : ℕ,
        ‖(dGammaSectorOp A hA (m + 1)).rpow (isSelfAdjoint_dGammaSectorOp A hA (m + 1))
          (isNonnegative_dGammaSectorOp hA hA_nn (m + 1)) (1 / 2)
          ⟨(Ψ : SymFock H) (m + 1), hsec (m + 1)⟩‖ ^ 2 := tsum_mul_left
    _ ≤ ‖(u : H)‖ ^ 2 * ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
          (isNonnegative_dGamma hA hA_nn) (1 / 2) ⟨(Ψ : SymFock H), hΨ_dG⟩‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [hdG_norm, hsum_dG.tsum_eq_zero_add]
        linarith [sq_nonneg ‖(dGammaSectorOp A hA 0).rpow (isSelfAdjoint_dGammaSectorOp A hA 0)
          (isNonnegative_dGammaSectorOp hA hA_nn 0) (1 / 2) ⟨(Ψ : SymFock H) 0, hsec 0⟩‖]

/-- Energy-weighted creation bound: if `u ∈ dom(A^{1/2})` and `f = A^{1/2} u`, then
`‖createOp f Ψ‖² ≤ (‖u‖² + ‖f‖²) * (‖(dGamma A hA)^{1/2} Ψ‖² + ‖Ψ‖²)`. -/
theorem norm_sq_createOp_le_dGamma_rpow_half {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {u : (A.rpow hA hA_nn (1 / 2)).domain} {f : H}
    (hf : f = A.rpow hA hA_nn (1 / 2) u) (Ψ : (numberOpSqrt (H := H)).domain)
    (hΨ_dG : (Ψ : SymFock H) ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain) :
    ‖createOp f Ψ‖ ^ 2 ≤ (‖(u : H)‖ ^ 2 + ‖f‖ ^ 2) *
      (‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
        (isNonnegative_dGamma hA hA_nn) (1 / 2) ⟨(Ψ : SymFock H), hΨ_dG⟩‖ ^ 2 +
        ‖(Ψ : SymFock H)‖ ^ 2) := by
  have han := pow_le_pow_left₀ (norm_nonneg _)
    (norm_annihilOp_le_dGamma_rpow_half hA hA_nn hf Ψ hΨ_dG) 2
  rw [mul_pow] at han
  rw [norm_sq_createOp]
  nlinarith [sq_nonneg ‖(u : H)‖, sq_nonneg ‖f‖, sq_nonneg ‖(Ψ : SymFock H)‖,
    sq_nonneg ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2) ⟨(Ψ : SymFock H), hΨ_dG⟩‖]

end EnergyBounds

end SymmetricFock

end
