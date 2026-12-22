/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Coherent-Vector Core Density in the $(N + 1)^{1/2}$ Graph Norm

Proves that finite linear combinations of exponential vectors (`SymmetricFock.expCombo`) form a
core for $(N + 1)^{1/2}$ (and hence $N^{1/2}$), approximating any $\Psi \in \mathcal{D}(N^{1/2})$
simultaneously in $\mathcal{F}_s(H)$ norm and $N^{1/2}$ graph norm via discrete Fourier averaging
with roots of unity.

## Main declarations

* `SymmetricFock.mem_shiftSqrt_of_mem_sqrt`, `SymmetricFock.toShiftSqrtDomain`,
  `SymmetricFock.shiftSqrtMap`, `SymmetricFock.norm_sq_toShiftSqrtDomain`,
  `SymmetricFock.norm_le_norm_numberOpShiftSqrt`,
  `SymmetricFock.norm_numberOpSqrt_le_norm_numberOpShiftSqrt`
* `SymmetricFock.expCombo`, `SymmetricFock.expComboDom`, `SymmetricFock.expComboDom_eq_sum`,
  `SymmetricFock.sectorInclDom`, `SymmetricFock.exists_expCombo_approx_shiftSqrt`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem lp_sum_apply {ι : Type*} (s : Finset ι) (u : ι → SymFock H) (n : ℕ) :
    (∑ i ∈ s, u i) n = ∑ i ∈ s, u i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a r har ih =>
    rw [Finset.sum_insert har, Finset.sum_insert har, FunLike.coe_add, Pi.add_apply, ih]

theorem mem_shiftSqrt_of_mem_sqrt {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) : Ψ ∈ (numberOpShiftSqrt (H := H)).domain := by
  rw [mem_numberOpShiftSqrt_domain_iff]
  have hs1 := (mem_numberOpSqrt_domain_iff _).mp hΨ
  have hs2 : Summable (fun n : ℕ ↦ ‖Ψ n‖ ^ 2) := by
    simpa using (lp.memℓp Ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  exact (hs1.add hs2).congr fun _ ↦ by ring

/-- Linear map casting `numberOpSqrt.domain` to `numberOpShiftSqrt.domain`. -/
def toShiftSqrtDomain :
    (numberOpSqrt (H := H)).domain →ₗ[ℂ] (numberOpShiftSqrt (H := H)).domain where
  toFun Ψ := ⟨(Ψ : SymFock H), mem_shiftSqrt_of_mem_sqrt Ψ.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp, grind =] theorem coe_toShiftSqrtDomain (Ψ : (numberOpSqrt (H := H)).domain) :
    ((toShiftSqrtDomain Ψ : (numberOpShiftSqrt (H := H)).domain) : SymFock H) = (Ψ : SymFock H) :=
  rfl

/-- Graph-norm linear map `Ψ ↦ (N + 1)^{1/2} Ψ` on `numberOpSqrt.domain`. -/
def shiftSqrtMap : (numberOpSqrt (H := H)).domain →ₗ[ℂ] SymFock H :=
  (numberOpShiftSqrt (H := H)).toFun.comp toShiftSqrtDomain

@[simp] theorem shiftSqrtMap_apply (Ψ : (numberOpSqrt (H := H)).domain) :
    shiftSqrtMap Ψ = numberOpShiftSqrt (toShiftSqrtDomain Ψ) := rfl

/-- Pythagorean identity
`‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ ^ 2 = ‖N^{1/2} Ψ‖ ^ 2 + ‖Ψ‖ ^ 2`. -/
theorem norm_sq_toShiftSqrtDomain (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ ^ 2 =
      ‖numberOpSqrt Ψ‖ ^ 2 + ‖(Ψ : SymFock H)‖ ^ 2 := by
  have heq : toShiftSqrtDomain Ψ =
      ⟨(Ψ : SymFock H), (numberOpShiftSqrt_domain_eq_numberOpSqrt_domain (H :=
          H)).symm ▸ Ψ.property⟩ :=
    Subtype.ext rfl
  rw [heq, norm_sq_numberOpShiftSqrt_eq_add]

/-- Norm bound `‖Ψ‖ ≤ ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖`. -/
theorem norm_le_norm_numberOpShiftSqrt (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖(Ψ : SymFock H)‖ ≤ ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toShiftSqrtDomain]
  linarith [sq_nonneg ‖numberOpSqrt Ψ‖]

/-- Norm bound `‖numberOpSqrt Ψ‖ ≤ ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖`. -/
theorem norm_numberOpSqrt_le_norm_numberOpShiftSqrt (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖numberOpSqrt Ψ‖ ≤ ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toShiftSqrtDomain]
  linarith [sq_nonneg ‖(Ψ : SymFock H)‖]

/-- Linear combination map `(H →₀ ℂ) →ₗ[ℂ] SymFock H` sending `single g c` to `c • expVec g`. -/
def expCombo : (H →₀ ℂ) →ₗ[ℂ] SymFock H :=
  Finsupp.linearCombination ℂ (expVec (H := H))

theorem expCombo_mem_numberOpSqrt_domain (c : H →₀ ℂ) :
    expCombo c ∈ (numberOpSqrt (H := H)).domain := by
  dsimp [expCombo]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (expVec_mem_numberOpSqrt_domain g)

/-- Domain-valued coherent linear combination `(H →₀ ℂ) →ₗ[ℂ] (numberOpSqrt (H := H)).domain`. -/
def expComboDom : (H →₀ ℂ) →ₗ[ℂ] (numberOpSqrt (H := H)).domain where
  toFun c := ⟨expCombo c, expCombo_mem_numberOpSqrt_domain c⟩
  map_add' c₁ c₂ := Subtype.ext (map_add expCombo c₁ c₂)
  map_smul' a c := Subtype.ext (map_smul expCombo a c)

theorem expComboDom_eq_sum (c : H →₀ ℂ) :
    expComboDom c = ∑ g ∈ c.support, c g • ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ := by
  apply Subtype.ext
  change expCombo c = ↑(∑ g ∈ c.support,
    c g • (⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ : (numberOpSqrt (H := H)).domain))
  rw [expCombo, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]; rfl

/-- Domain-valued sector inclusion `SymSector H n →ₗ[ℂ] (numberOpSqrt (H := H)).domain`. -/
def sectorInclDom (n : ℕ) : SymSector H n →ₗ[ℂ] (numberOpSqrt (H := H)).domain where
  toFun ψ := ⟨sectorIncl n ψ, by
    rw [numberOpSqrt_def, fockWeightOp_domain]; exact sectorIncl_mem_fockWeightDomain _ n ψ⟩
  map_add' ψ φ := Subtype.ext (map_add (sectorIncl n) ψ φ)
  map_smul' c ψ := Subtype.ext (map_smul (sectorIncl n) c ψ)

private lemma root_of_unity_sum {m : ℕ} (hm_pos : 0 < m) (ζ : Fin m → ℂ)
    (hζ : ∀ j : Fin m, ζ j = Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / (m : ℂ)))
    (r : ℕ) : ∑ j : Fin m, ζ j ^ r = if m ∣ r then (m : ℂ) else 0 := by
  by_cases hdiv : m ∣ r
  · obtain ⟨q, rfl⟩ := hdiv
    simp only [dvd_mul_right, ↓reduceIte]
    have h1 : ∀ j : Fin m, ζ j ^ (m * q) = 1 := fun j ↦ by
      rw [pow_mul]
      have hexp : ζ j ^ m = 1 := by
        rw [hζ j, ← Complex.exp_natCast_mul]
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [show (m : ℂ) * (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / (m : ℂ)) =
          (((j : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) by field_simp [hm0],
          Complex.exp_nat_mul_two_pi_mul_I]
      rw [hexp, one_pow]
    simp [h1]
  · simp only [hdiv, ↓reduceIte]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))
    have hω_ne : ω ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have heq : (r : ℂ) = (k : ℂ) * (m : ℂ) := mul_left_cancel₀ hpi <| by
        calc
          2 * Real.pi * Complex.I * (r : ℂ)
            = (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) * (m : ℂ) :=
              (div_mul_cancel₀ _ hm0).symm
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (m : ℂ) := by rw [hk]
          _ = 2 * Real.pi * Complex.I * ((k : ℂ) * (m : ℂ)) := by ring
      have hkz : (r : ℤ) = k * (m : ℤ) := by exact_mod_cast heq
      have hnonneg : 0 ≤ k := by nlinarith [hkz, Int.natCast_nonneg r, Int.natCast_pos.mpr hm_pos]
      lift k to ℕ using hnonneg
      exact hdiv ⟨k, Int.ofNat.inj (by simpa [mul_comm] using hkz)⟩
    have hω_m : ω ^ m = 1 := by
      dsimp [ω]; rw [← Complex.exp_natCast_mul]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [show (m : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) =
        (r : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hm0],
        Complex.exp_nat_mul_two_pi_mul_I]
    have hj : ∀ j : Fin m, ζ j ^ r = ω ^ (j : ℕ) := fun j ↦ by
      rw [hζ j]; dsimp [ω]; rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]; congr 1; ring
    simp_rw [hj, Fin.sum_univ_eq_sum_range (fun i ↦ ω ^ i), geom_sum_eq hω_ne, hω_m,
      sub_self, zero_div]

private theorem approx_symPow_shiftSqrt (n : ℕ) (g : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : H →₀ ℂ, ‖shiftSqrtMap (sectorInclDom n (symPow n g) - expComboDom c)‖ < δ := by
  classical
  let m := n + 1; have hm_pos : 0 < m := Nat.succ_pos n
  let ζ : Fin m → ℂ := fun j ↦
    Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / (m : ℂ))
  have hζ_norm : ∀ j : Fin m, ‖ζ j‖ = 1 := fun j ↦ by
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((j : ℕ) : ℂ) / (m : ℂ) =
        ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [ζ]; rw [h]; exact Complex.norm_exp_ofReal_mul_I _
  have hroot_sum := root_of_unity_sum hm_pos ζ (fun _ ↦ rfl)
  let c_m : ℕ → ℝ := fun k ↦ (Real.sqrt (k.factorial : ℝ))⁻¹
  have hc_pos : 0 < c_m n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos))
  let R : ℝ := ‖g‖ ^ 2 + 1
  let tailTerm : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * R ^ k / (k.factorial : ℝ)
  have htail_sum : Summable tailTerm := by
    have hs1 := (NormedSpace.expSeries_div_hasSum_exp R).summable
    have hs2 : Summable (fun k : ℕ ↦ R * (R ^ k / (k.factorial : ℝ))) := hs1.mul_left R
    rw [← summable_nat_add_iff 1]
    refine (hs2.add ((summable_nat_add_iff 1).mpr hs1)).congr fun k ↦ ?_
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    dsimp [tailTerm]; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; push_cast
    field_simp [hk1.ne']
  let C_tail : ℝ := (c_m n)⁻¹ ^ 2 * ∑' j : ℕ, tailTerm (n + m + j)
  have hC_nonneg : 0 ≤ C_tail :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ by dsimp [tailTerm]; positivity)
  let t : ℝ := min 1 (δ / (2 * (C_tail + 1)))
  have ht0 : 0 < t := lt_min zero_lt_one (by positivity); have ht1 : t ≤ 1 := min_le_left _ _
  let coeff : Fin m → ℂ := fun j ↦ (((c_m n * t ^ n)⁻¹ / (m : ℝ) : ℝ) : ℂ) * conj (ζ j ^ n)
  let c : H →₀ ℂ := ∑ j : Fin m, Finsupp.single ((t : ℂ) • ζ j • g) (coeff j)
  refine ⟨c, ?_⟩
  have hexp_eq : expComboDom c =
      ∑ j : Fin m, coeff j • ⟨expVec ((t : ℂ) • ζ j • g), expVec_mem_numberOpSqrt_domain _⟩ := by
    apply Subtype.ext; rw [Submodule.coe_sum]; change expCombo c = _; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp [expCombo]; rw [Finsupp.linearCombination_single]
  let Diff : (numberOpSqrt (H := H)).domain := sectorInclDom n (symPow n g) - expComboDom c
  have hcoord : ∀ k : ℕ, (Diff : SymFock H) k =
      if m ∣ k - n ∧ n < k then
        -((((c_m n * t ^ n)⁻¹ * c_m k * t ^ k : ℝ) : ℂ) • symPow k g)
      else 0 := fun k ↦ by
    have hDiff_val : (Diff : SymFock H) =
        sectorIncl n (symPow n g) - ∑ j : Fin m, coeff j • expVec ((t : ℂ) • ζ j • g) := by
      change sectorIncl n (symPow n g) - (expComboDom c : SymFock H) = _
      rw [hexp_eq, Submodule.coe_sum]; rfl
    rw [hDiff_val, FunLike.coe_sub, Pi.sub_apply, lp_sum_apply]
    have hsum_k : ∑ j : Fin m, (coeff j • expVec ((t : ℂ) • ζ j • g)) k =
        ((((c_m n * t ^ n)⁻¹ * c_m k * t ^ k / (m : ℝ) : ℝ) : ℂ) *
          ∑ j : Fin m, conj (ζ j ^ n) * ζ j ^ k) • symPow k g := by
      have hterm : ∀ j : Fin m, (coeff j • expVec ((t : ℂ) • ζ j • g)) k =
          ((((c_m n * t ^ n)⁻¹ * c_m k * t ^ k / (m : ℝ) : ℝ) : ℂ) *
            (conj (ζ j ^ n) * ζ j ^ k)) • symPow k g := fun j ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply, expVec_apply, smul_smul, symPow_smul, symPow_smul,
          smul_smul, smul_smul]; congr 1; dsimp [coeff, c_m]; push_cast; ring
      simp_rw [hterm, ← Finset.sum_smul, Finset.mul_sum]
    have h1_unit : ∀ j : Fin m, conj (ζ j) * ζ j = 1 := fun j ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm j, one_pow,
        Complex.ofReal_one]
    have hzeta_ge (hge : n ≤ k) : ∀ j : Fin m, conj (ζ j ^ n) * ζ j ^ k = ζ j ^ (k - n) :=
      fun j ↦ by
      conv_lhs => rw [(Nat.add_sub_of_le hge).symm, pow_add]
      calc
        conj (ζ j ^ n) * (ζ j ^ n * ζ j ^ (k - n))
          = (conj (ζ j) * ζ j) ^ n * ζ j ^ (k - n) := by rw [mul_pow, map_pow]; ring
        _ = ζ j ^ (k - n) := by rw [h1_unit j, one_pow, one_mul]
    have hzeta_eval : ∑ j : Fin m, conj (ζ j ^ n) * ζ j ^ k =
        if k < n then 0 else if m ∣ k - n then (m : ℂ) else 0 := by
      split_ifs with hkn hdiv
      · have hj : ∀ j : Fin m, conj (ζ j ^ n) * ζ j ^ k = conj (ζ j ^ (n - k)) := fun j ↦ by
          conv_lhs => rw [(Nat.add_sub_of_le hkn.le).symm, pow_add, map_mul]
          calc
            conj (ζ j ^ k) * conj (ζ j ^ (n - k)) * ζ j ^ k
              = conj (ζ j ^ (n - k)) * (conj (ζ j) * ζ j) ^ k := by
                rw [mul_pow, map_pow]; ring
            _ = conj (ζ j ^ (n - k)) := by rw [h1_unit j, one_pow, mul_one]
        have hndiv : ¬ m ∣ n - k := fun hd ↦
          Nat.not_le_of_gt (show n - k < m by omega) (Nat.le_of_dvd (Nat.sub_pos_of_lt hkn) hd)
        simp_rw [hj, ← map_sum, hroot_sum (n - k)]
        simp only [hndiv, ↓reduceIte, map_zero]
      · simp_rw [hzeta_ge (not_lt.mp hkn), hroot_sum (k - n)]
        simp only [hdiv, ↓reduceIte]
      · simp_rw [hzeta_ge (not_lt.mp hkn), hroot_sum (k - n)]
        simp only [hdiv, ↓reduceIte]
    rw [hsum_k, hzeta_eval]
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · simp [sectorIncl_apply_of_ne hlt.ne, hlt, not_lt_of_gt hlt]
    · simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, dvd_zero, and_false, sectorIncl_apply_same]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hct : c_m k * t ^ k ≠ 0 := (mul_pos hc_pos (pow_pos ht0 k)).ne'
      have hsc : (((c_m k * t ^ k)⁻¹ * c_m k * t ^ k / (m : ℝ) : ℝ) : ℂ) * (m : ℂ) = 1 := by
        rw [mul_assoc (c_m k * t ^ k)⁻¹, inv_mul_cancel₀ hct, one_div, Complex.ofReal_inv,
          Complex.ofReal_natCast, inv_mul_cancel₀ hm0]
      rw [hsc, one_smul, sub_self]
    · have hnotlt : ¬ k < n := not_lt_of_gt hgt
      rw [sectorIncl_apply_of_ne hgt.ne', zero_sub]
      simp only [hnotlt, ↓reduceIte]
      by_cases hdiv : m ∣ k - n
      · simp only [hdiv, hgt, and_self, ↓reduceIte]
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hsc : (((c_m n * t ^ n)⁻¹ * c_m k * t ^ k / (m : ℝ) : ℝ) : ℂ) * (m : ℂ) =
            (((c_m n * t ^ n)⁻¹ * c_m k * t ^ k : ℝ) : ℂ) := by
          push_cast; exact div_mul_cancel₀ _ hm0
        rw [hsc]
      · simp [hdiv]
  have hnorm_sq : ‖shiftSqrtMap Diff‖ ^ 2 = ∑' k : ℕ, ((k : ℝ) + 1) * ‖(Diff : SymFock H) k‖ ^ 2 :=
    norm_sq_numberOpShiftSqrt (toShiftSqrtDomain Diff)
  have hterm_le : ∀ k : ℕ, ((k : ℝ) + 1) * ‖(Diff : SymFock H) k‖ ^ 2 ≤
      if n + m ≤ k then t ^ 2 * ((c_m n)⁻¹ ^ 2 * tailTerm k) else 0 := fun k ↦ by
    rw [hcoord k]
    by_cases hcond : m ∣ k - n ∧ n < k
    · obtain ⟨⟨q, hq⟩, hgt⟩ := hcond
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (fun hq0 ↦ by simp [hq0] at hq; omega)
      have hge : n + m ≤ k := by
        have : m ≤ k - n := by rw [hq]; exact Nat.le_mul_of_pos_right m hq_pos
        omega
      simp only [hgt, and_self, hge, ↓reduceIte, norm_neg, norm_smul, Complex.norm_real,
        norm_symPow, show m ∣ k - n from ⟨q, hq⟩]
      have hnonneg_sc : 0 ≤ (c_m n * t ^ n)⁻¹ * c_m k * t ^ k := by dsimp [c_m]; positivity
      rw [Real.norm_of_nonneg hnonneg_sc]
      have ht_pow : (t ^ n)⁻¹ * t ^ k ≤ t := by
        have hk_sub : k = n + 1 + (k - (n + 1)) := by omega
        rw [hk_sub, pow_add, pow_succ, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ (pow_pos ht0 n).ne', one_mul]
        exact mul_le_of_le_one_right ht0.le (pow_le_one₀ ht0.le ht1)
      have hsc_le : ((c_m n * t ^ n)⁻¹ * c_m k * t ^ k) ^ 2 ≤
          t ^ 2 * ((c_m n)⁻¹ ^ 2 * (k.factorial : ℝ)⁻¹) := by
        have hpos_f : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
        have h1 : (c_m n * t ^ n)⁻¹ * c_m k * t ^ k ≤ (c_m n)⁻¹ * c_m k * t := by
          rw [mul_inv, show (c_m n)⁻¹ * (t ^ n)⁻¹ * c_m k * t ^ k =
            (c_m n)⁻¹ * c_m k * ((t ^ n)⁻¹ * t ^ k) by ring]
          exact mul_le_mul_of_nonneg_left ht_pow (by dsimp [c_m]; positivity)
        have h2 := pow_le_pow_left₀ hnonneg_sc h1 2
        calc
          ((c_m n * t ^ n)⁻¹ * c_m k * t ^ k) ^ 2 ≤ ((c_m n)⁻¹ * c_m k * t) ^ 2 := h2
          _ = t ^ 2 * ((c_m n)⁻¹ ^ 2 * (c_m k) ^ 2) := by ring
          _ = t ^ 2 * ((c_m n)⁻¹ ^ 2 * (k.factorial : ℝ)⁻¹) := by
            dsimp [c_m]; rw [inv_pow (Real.sqrt (k.factorial : ℝ)), Real.sq_sqrt hpos_f.le]
      have hg_le : (‖g‖ ^ k) ^ 2 ≤ R ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (by dsimp [R]; linarith) k
      calc
        ((k : ℝ) + 1) * (((c_m n * t ^ n)⁻¹ * c_m k * t ^ k * ‖g‖ ^ k) ^ 2)
          = ((k : ℝ) + 1) * (((c_m n * t ^ n)⁻¹ * c_m k * t ^ k) ^ 2 * (‖g‖ ^ k) ^ 2) := by ring
        _ ≤ ((k : ℝ) + 1) * ((t ^ 2 * ((c_m n)⁻¹ ^ 2 * (k.factorial : ℝ)⁻¹)) * R ^ k) := by
          gcongr
        _ = t ^ 2 * ((c_m n)⁻¹ ^ 2 * tailTerm k) := by dsimp [tailTerm, div_eq_mul_inv]; ring
    · simp only [hcond, ↓reduceIte, norm_zero, sq, mul_zero]; split_ifs <;> positivity
  have hmaj_sum : Summable (fun k : ℕ ↦
      if n + m ≤ k then t ^ 2 * ((c_m n)⁻¹ ^ 2 * tailTerm k) else 0) := by
    rw [← summable_nat_add_iff (n + m)]
    refine (((summable_nat_add_iff (n + m)).mpr htail_sum).mul_left
      (t ^ 2 * (c_m n)⁻¹ ^ 2)).congr fun j ↦ ?_
    simp only [Nat.le_add_left, ↓reduceIte]; ring
  have hsum_lhs : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * ‖(Diff : SymFock H) k‖ ^ 2) :=
    (mem_numberOpShiftSqrt_domain_iff _).mp (mem_shiftSqrt_of_mem_sqrt Diff.property)
  have htsum_maj : (∑' k : ℕ,
      if n + m ≤ k then t ^ 2 * ((c_m n)⁻¹ ^ 2 * tailTerm k) else 0) = t ^ 2 * C_tail := by
    have hsplit := hmaj_sum.sum_add_tsum_nat_add (n + m)
    have hfin : ∑ k ∈ Finset.range (n + m),
        (if n + m ≤ k then t ^ 2 * ((c_m n)⁻¹ ^ 2 * tailTerm k) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [not_le_of_gt (Finset.mem_range.mp hk)]
    rw [hfin, zero_add] at hsplit; rw [← hsplit]
    have heq : (fun j : ℕ ↦
        if n + m ≤ j + (n + m) then t ^ 2 * ((c_m n)⁻¹ ^ 2 * tailTerm (j + (n + m))) else 0) =
        fun j : ℕ ↦ t ^ 2 * ((c_m n)⁻¹ ^ 2 * tailTerm (n + m + j)) := by
      ext j; simp [add_comm j (n + m)]
    rw [heq, tsum_mul_left, tsum_mul_left]
  refine (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp ?_
  have ht_bound : t * (C_tail + 1) ≤ δ / 2 := by
    have : t ≤ δ / (2 * (C_tail + 1)) := min_le_right _ _
    have hpos_C : 0 < C_tail + 1 := by linarith
    calc
      t * (C_tail + 1) ≤ (δ / (2 * (C_tail + 1))) * (C_tail + 1) := by gcongr
      _ = δ / 2 := by field_simp [hpos_C.ne']
  calc
    ‖shiftSqrtMap Diff‖ ^ 2 ≤ t ^ 2 * C_tail := by
      rw [hnorm_sq]; exact htsum_maj ▸ Summable.tsum_le_tsum hterm_le hsum_lhs hmaj_sum
    _ ≤ t ^ 2 * (C_tail + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [hC_nonneg]) (sq_nonneg t)
    _ ≤ (δ / 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) ht_bound 2; rwa [mul_pow] at h1
    _ < δ ^ 2 := by nlinarith

private theorem approx_sectorIncl_shiftSqrt (k : ℕ) (ψ : SymSector H k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : H →₀ ℂ, ‖shiftSqrtMap (sectorInclDom k ψ - expComboDom c)‖ < δ := by
  classical
  let η : ℝ := δ / (2 * Real.sqrt ((k : ℝ) + 1))
  obtain ⟨φ, hφ_mem, hdist⟩ := Metric.mem_closure_iff.mp (dense_span_range_symPow (H := H) k ψ) η
    (by positivity)
  rw [dist_eq_norm] at hdist
  have hshift_sector : ∀ v : SymSector H k,
      ‖shiftSqrtMap (sectorInclDom k v)‖ = Real.sqrt ((k : ℝ) + 1) * ‖v‖ := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), shiftSqrtMap_apply, norm_sq_toShiftSqrtDomain,
      mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul,
      show ((sectorInclDom k v : (numberOpSqrt (H := H)).domain) : SymFock H) = sectorIncl k v
        from rfl,
      norm_sectorIncl, norm_sq_numberOpSqrt]
    change ∑' n : ℕ, (n : ℝ) * ‖sectorIncl k v n‖ ^ 2 + ‖v‖ ^ 2 = (k : ℝ) * ‖v‖ ^ 2 + ‖v‖ ^ 2
    have heq : (fun n : ℕ ↦ (n : ℝ) * ‖sectorIncl k v n‖ ^ 2) =
        fun n : ℕ ↦ if n = k then (k : ℝ) * ‖v‖ ^ 2 else 0 := by
      ext n
      rcases eq_or_ne n k with rfl | hne
      · simp
      · simp [sectorIncl_apply_of_ne hne, hne]
    rw [heq, tsum_ite_eq]
  have h1 : ‖shiftSqrtMap (sectorInclDom k (ψ - φ))‖ < δ / 2 := by
    rw [hshift_sector]
    have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    calc
      Real.sqrt ((k : ℝ) + 1) * ‖ψ - φ‖ < Real.sqrt ((k : ℝ) + 1) * η :=
        mul_lt_mul_of_pos_left hdist hpos
      _ = δ / 2 := by dsimp [η]; field_simp [hpos.ne']
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hφ_mem
  have h1' : ‖shiftSqrtMap (sectorInclDom k (ψ - Finsupp.linearCombination ℂ (symPow k) d))‖ <
      δ / 2 := by
    simpa [Finsupp.linearCombination_apply] using h1
  let N := d.support.card; let δ' : ℝ := δ / (2 * ((N : ℝ) + 1)); have hδ' : 0 < δ' := by positivity
  have hexists : ∀ g ∈ d.support, ∃ c : H →₀ ℂ,
      ‖shiftSqrtMap (d g • sectorInclDom k (symPow k g) - expComboDom c)‖ < δ' := fun g _ ↦ by
    by_cases hdg : d g = 0
    · refine ⟨0, ?_⟩; simp [hdg, hδ']
    · have hnorm_pos : 0 < ‖d g‖ := norm_pos_iff.mpr hdg
      obtain ⟨cg, hcg⟩ := approx_symPow_shiftSqrt k g (div_pos hδ' hnorm_pos)
      refine ⟨d g • cg, ?_⟩
      rw [show d g • sectorInclDom k (symPow k g) - expComboDom (d g • cg) =
          d g • (sectorInclDom k (symPow k g) - expComboDom cg) by rw [map_smul, smul_sub],
        map_smul, norm_smul]
      calc
        ‖d g‖ * ‖shiftSqrtMap (sectorInclDom k (symPow k g) - expComboDom cg)‖
          < ‖d g‖ * (δ' / ‖d g‖) := mul_lt_mul_of_pos_left hcg hnorm_pos
        _ = δ' := mul_div_cancel₀ _ hnorm_pos.ne'
  choose cf hcf using hexists
  let c_tot : H →₀ ℂ := ∑ g ∈ d.support.attach, cf g.val g.property
  refine ⟨c_tot, ?_⟩
  have hφ_dom : sectorInclDom k (Finsupp.linearCombination ℂ (symPow k) d) =
      ∑ g ∈ d.support.attach, d g.val • sectorInclDom k (symPow k g.val) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun g _ ↦ map_smul (sectorInclDom k) _ _
  have hc_dom : expComboDom c_tot = ∑ g ∈ d.support.attach, expComboDom (cf g.val g.property) :=
    map_sum expComboDom _ _
  have hsplit : sectorInclDom k ψ - expComboDom c_tot =
      sectorInclDom k (ψ - Finsupp.linearCombination ℂ (symPow k) d) +
        ∑ g ∈ d.support.attach,
          (d g.val • sectorInclDom k (symPow k g.val) - expComboDom (cf g.val g.property)) := by
    rw [map_sub, hφ_dom, hc_dom, Finset.sum_sub_distrib]; abel
  rw [hsplit, map_add, map_sum]
  have hsum_le : ‖∑ g ∈ d.support.attach,
      shiftSqrtMap (d g.val • sectorInclDom k (symPow k g.val) -
          expComboDom (cf g.val g.property))‖ ≤
      (N : ℝ) * δ' :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun g _ ↦ (hcf g.val g.property).le).trans
        (by simp [N])
  have hsum_lt : (N : ℝ) * δ' < δ / 2 := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    calc (N : ℝ) * δ' = (δ / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by
          dsimp [δ']; field_simp [hpos.ne']
      _ < (δ / 2) * 1 :=
        mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (by linarith)) (by positivity)
      _ = δ / 2 := mul_one _
  linarith [norm_add_le
      (shiftSqrtMap (sectorInclDom k (ψ - Finsupp.linearCombination ℂ (symPow k) d)))
    (∑ g ∈ d.support.attach,
      shiftSqrtMap (d g.val • sectorInclDom k (symPow k g.val) -
          expComboDom (cf g.val g.property)))]

/-- Core approximation: every `Ψ ∈ numberOpSqrt.domain` is arbitrarily close in the
`numberOpShiftSqrt` graph norm to a finite linear combination of coherent vectors
`expComboDom c`. -/
theorem exists_expCombo_approx_shiftSqrt (Ψ : (numberOpSqrt (H := H)).domain)
    {ε : ℝ} (hε : 0 < ε) : ∃ c : H →₀ ℂ, ‖shiftSqrtMap (Ψ - expComboDom c)‖ < ε := by
  have hs_shift : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2) :=
    (mem_numberOpShiftSqrt_domain_iff _).mp (mem_shiftSqrt_of_mem_sqrt Ψ.property)
  have htend_tail : Tendsto (fun M : ℕ ↦
      (∑' n : ℕ, ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2) -
        ∑ n ∈ Finset.range M, ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := ∑' n : ℕ, ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2)).sub
      hs_shift.hasSum.tendsto_sum_nat
    rwa [hs_shift.hasSum.tsum_eq.symm, sub_self] at h0
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_tail ((ε / 2) ^ 2) (by positivity)
  have htail_lt := hM M le_rfl; rw [Real.dist_eq, sub_zero] at htail_lt
  let Ψ_M : (numberOpSqrt (H := H)).domain :=
    ∑ k ∈ Finset.range M, sectorInclDom k ((Ψ : SymFock H) k)
  have htail_norm : ‖shiftSqrtMap (Ψ - Ψ_M)‖ < ε / 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
    have hsq : ‖shiftSqrtMap (Ψ - Ψ_M)‖ ^ 2 = ∑' n : ℕ,
        ((n : ℝ) + 1) * ‖((Ψ - Ψ_M : (numberOpSqrt (H := H)).domain) : SymFock H) n‖ ^ 2 := by
      simpa only [shiftSqrtMap_apply, coe_toShiftSqrtDomain] using
        norm_sq_numberOpShiftSqrt (toShiftSqrtDomain (Ψ - Ψ_M))
    have hcoord_M : ∀ n : ℕ, ((Ψ - Ψ_M : (numberOpSqrt (H := H)).domain) : SymFock H) n =
        if n < M then 0 else (Ψ : SymFock H) n := fun n ↦ by
      change (Ψ : SymFock H) n - (Ψ_M : SymFock H) n = _
      have hval : (Ψ_M : SymFock H) = ∑ k ∈ Finset.range M, sectorIncl k ((Ψ : SymFock H) k) := by
        dsimp [Ψ_M]; rw [Submodule.coe_sum]; rfl
      rw [hval, lp_sum_apply]
      by_cases hn : n < M
      · simp only [hn, ↓reduceIte]
        rw [Finset.sum_eq_single n
          (fun k _ hkn ↦ sectorIncl_apply_of_ne (n := k) (m := n) hkn.symm ((Ψ : SymFock H) k))
          (fun hnot ↦ absurd (Finset.mem_range.mpr hn) hnot), sectorIncl_apply_same, sub_self]
      · simp only [hn, ↓reduceIte]
        rw [Finset.sum_eq_zero (fun k hk ↦ sectorIncl_apply_of_ne (n := k) (m := n)
          (by have := Finset.mem_range.mp hk; omega) ((Ψ : SymFock H) k)), sub_zero]
    have htsum_eq : (∑' n : ℕ, ((n : ℝ) + 1) *
        ‖((Ψ - Ψ_M : (numberOpSqrt (H := H)).domain) : SymFock H) n‖ ^ 2) =
        (∑' n : ℕ, ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2) -
          ∑ n ∈ Finset.range M, ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2 := by
      rw [← hs_shift.sum_add_tsum_nat_add M, add_sub_cancel_left]
      have hterm : (fun n : ℕ ↦ ((n : ℝ) + 1) *
          ‖((Ψ - Ψ_M : (numberOpSqrt (H := H)).domain) : SymFock H) n‖ ^ 2) =
          fun n : ℕ ↦ if n < M then 0 else ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2 := by
        ext n; rw [hcoord_M n]; split_ifs <;> simp
      have hs_tail : Summable (fun n : ℕ ↦
          if n < M then (0 : ℝ) else ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> [positivity; exact le_rfl]) hs_shift
      rw [hterm, ← hs_tail.sum_add_tsum_nat_add M]
      have hfin0 : ∑ n ∈ Finset.range M,
          (if n < M then (0 : ℝ) else ((n : ℝ) + 1) * ‖(Ψ : SymFock H) n‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by simp [Finset.mem_range.mp hn]
      rw [hfin0, zero_add]; exact tsum_congr fun j ↦ by simp
    rw [hsq, htsum_eq]; exact (le_abs_self _).trans_lt htail_lt
  let δ_k : ℝ := ε / (2 * ((M : ℝ) + 1)); have hδ_k : 0 < δ_k := by positivity
  choose ck hck using fun k : ℕ ↦ approx_sectorIncl_shiftSqrt k ((Ψ : SymFock H) k) hδ_k
  let c : H →₀ ℂ := ∑ k ∈ Finset.range M, ck k
  refine ⟨c, ?_⟩
  have hsplit : Ψ - expComboDom c = (Ψ - Ψ_M) +
      ∑ k ∈ Finset.range M, (sectorInclDom k ((Ψ : SymFock H) k) - expComboDom (ck k)) := by
    dsimp [Ψ_M, c]; rw [map_sum, Finset.sum_sub_distrib]; abel
  rw [hsplit, map_add, map_sum]
  have hsum_le : ‖∑ k ∈ Finset.range M,
      shiftSqrtMap (sectorInclDom k ((Ψ : SymFock H) k) - expComboDom (ck k))‖ ≤ (M : ℝ) * δ_k :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ (hck k).le).trans (by simp)
  have hsum_lt : (M : ℝ) * δ_k < ε / 2 := by
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    calc (M : ℝ) * δ_k = (ε / 2) * ((M : ℝ) / ((M : ℝ) + 1)) := by
          dsimp [δ_k]; field_simp [hpos.ne']
      _ < (ε / 2) * 1 :=
        mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (by linarith)) (by positivity)
      _ = ε / 2 := mul_one _
  linarith [norm_add_le (shiftSqrtMap (Ψ - Ψ_M))
    (∑ k ∈ Finset.range M, shiftSqrtMap (sectorInclDom k ((Ψ : SymFock H) k) - expComboDom (ck k)))]

end SymmetricFock

end
