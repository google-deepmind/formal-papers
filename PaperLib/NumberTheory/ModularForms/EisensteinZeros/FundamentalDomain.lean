module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.NumberTheory.Modular

import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.NumberTheory.Modular.Orbits

/-!
# Strict Standard Fundamental Domain and Maximal-Height Classification

This module defines the right-closed strict standard fundamental domain `ModularGroup.stdFd`
for $\mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H}$, its unit-circle arc `ModularGroup.stdFdArc`,
and the translated corner `UpperHalfPlane.rhoFD` $= \rho + 1 = e^{\pi i / 3}$, and establishes:

1. **Exact fundamental-domain bijection**: `ModularGroup.stdFd_subset_fd`,
   `ModularGroup.orbit_mk_injOn_stdFd`, `ModularGroup.exists_smul_mem_stdFd`, and
   `ModularGroup.existsUnique_smul_mem_stdFd`, together with `rhoFD_mem_stdFd`, `I_mem_stdFd`, and
   `rho_notMem_stdFd`.
2. **Imaginary-part bound and equality classification**: for every $z \in \mathcal{D}$ and
   $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, we prove $\mathrm{Im}(\gamma \cdot z) \le \mathrm{Im}(z)$
   (`ModularGroup.im_smul_le_of_mem_fd`) and classify equality $\mathrm{Im}(\gamma \cdot z) =
   \mathrm{Im}(z)$ in terms of `Function.Periodic.qParam 1`:
   - at $z = i$: $\gamma \cdot i = i + n$ ($n \in \mathbb{Z}$) and $q(\gamma \cdot i) = q(i)$
     (with $\gamma \cdot i = i$ whenever $\gamma \cdot i \in \mathcal{D}$);
   - at $z = \rho + 1$ or $z = \rho$: $q(\gamma \cdot z) = q(\rho + 1) = -e^{-\pi\sqrt{3}}$;
   - at $z \in \mathrm{stdFdArc} \setminus \{i, \rho + 1\}$: $q(\gamma \cdot z) = q(z)$ or
     $q(\gamma \cdot z) = \overline{q(z)}$;
   - at $z \in \mathrm{stdFd} \setminus \mathrm{stdFdArc}$: $q(\gamma \cdot z) = q(z)$.

## Main declarations

- `UpperHalfPlane.rhoFD`, `UpperHalfPlane.rhoFD_def`, `UpperHalfPlane.coe_rhoFD`,
  `UpperHalfPlane.rhoFD_re`, `UpperHalfPlane.rhoFD_im`, `UpperHalfPlane.rhoFD_eq_exp`,
  `UpperHalfPlane.qParam_rhoFD`, `UpperHalfPlane.qParam_I`, `UpperHalfPlane.qParam_rho`:
  the right corner $\rho + 1 = e^{\pi i / 3}$ and exact $q$-parameters at $i, \rho, \rho + 1$.
- `ModularGroup.stdFd`, `ModularGroup.stdFd_def`, `ModularGroup.mem_stdFd_iff`,
  `ModularGroup.stdFdArc`, `ModularGroup.stdFdArc_def`, `ModularGroup.mem_stdFdArc_iff`:
  strict fundamental domain and its unit-circle bottom arc.
- `ModularGroup.stdFd_subset_fd`, `ModularGroup.stdFdArc_subset_stdFd`,
  `ModularGroup.rhoFD_mem_stdFd`, `ModularGroup.I_mem_stdFd`, `ModularGroup.rho_notMem_stdFd`,
  `ModularGroup.rhoFD_mem_stdFdArc`, `ModularGroup.I_mem_stdFdArc`,
  `ModularGroup.orbit_mk_injOn_stdFd`, `ModularGroup.exists_smul_mem_stdFd`,
  `ModularGroup.existsUnique_smul_mem_stdFd`: uniqueness and existence of representatives in
  `ModularGroup.stdFd`.
- `ModularGroup.im_smul_le_of_mem_fd`, `ModularGroup.qParam_S_smul_of_norm_eq_one`,
  `ModularGroup.exists_vadd_I_of_im_smul_eq`, `ModularGroup.qParam_smul_I_eq_of_im_smul_eq`,
  `ModularGroup.smul_I_eq_I_of_mem_fd`, `ModularGroup.qParam_smul_rhoFD_eq_of_im_smul_eq`,
  `ModularGroup.qParam_smul_rho_eq_of_im_smul_eq`,
  `ModularGroup.qParam_smul_eq_or_star_of_im_smul_eq`,
  `ModularGroup.qParam_smul_eq_of_im_smul_eq_of_mem_stdFd_sdiff_arc`:
  $\mathrm{SL}_2(\mathbb{Z})$ imaginary-part upper bound on $\mathcal{D}$ and equality
  classification.

## References

* Bernhard Heim, Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of reciprocals
  of Eisenstein series*, arXiv:2101.07309 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex UpperHalfPlane
open scoped MatrixGroups Modular Real

/-! ### 1. The Right Corner `UpperHalfPlane.rhoFD` -/

namespace UpperHalfPlane

/-- The translated elliptic corner $\rho + 1 = \frac{1 + i\sqrt{3}}{2} = e^{\pi i / 3} \in
\mathbb{H}$. -/
def rhoFD : ℍ := (1 : ℝ) +ᵥ ρ

/-- Definitional unfolding of `UpperHalfPlane.rhoFD`. -/
theorem rhoFD_def : rhoFD = (1 : ℝ) +ᵥ ρ := by
  rw [rhoFD]

/-- Complex coercion of `UpperHalfPlane.rhoFD`. -/
@[simp]
theorem coe_rhoFD : (rhoFD : ℂ) = (ρ : ℂ) + 1 :=
  coe_vadd_one_ρ

/-- Real part of `UpperHalfPlane.rhoFD`. -/
@[simp]
theorem rhoFD_re : rhoFD.re = 1 / 2 := by
  rw [rhoFD_def, vadd_re, re_ρ]
  norm_num

/-- Imaginary part of `UpperHalfPlane.rhoFD`. -/
@[simp]
theorem rhoFD_im : rhoFD.im = Real.sqrt 3 / 2 := by
  rw [rhoFD_def, vadd_im, ← coe_im]
  norm_num [ρ]

/-- Unit modulus of `UpperHalfPlane.rhoFD`. -/
theorem norm_rhoFD : ‖(rhoFD : ℂ)‖ = 1 := by
  rw [coe_rhoFD]
  exact norm_ρ_add_one

/-- Unit norm-square of `UpperHalfPlane.rhoFD`. -/
theorem normSq_rhoFD : Complex.normSq (rhoFD : ℂ) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_rhoFD, one_pow]

/-- Exponential representation `UpperHalfPlane.rhoFD = cexp (π / 3 * I)`. -/
theorem rhoFD_eq_exp : (rhoFD : ℂ) = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [coe_rhoFD]
  exact ρ_add_one_eq_exp

/-- Distinctness of `UpperHalfPlane.I` and `UpperHalfPlane.rhoFD`. -/
@[simp]
theorem I_ne_rhoFD : (UpperHalfPlane.I : ℍ) ≠ rhoFD :=
  I_ne_vadd_ρ

/-- Distinctness of `UpperHalfPlane.ρ` and `UpperHalfPlane.rhoFD`. -/
@[simp]
theorem rho_ne_rhoFD : (ρ : ℍ) ≠ rhoFD :=
  ρ_ne_vadd_ρ

/-- Periodicity of `Function.Periodic.qParam 1` under integer translations on `ℍ`. -/
theorem qParam_vadd_int (n : ℤ) (z : ℍ) :
    Function.Periodic.qParam 1 (((n : ℝ) +ᵥ z : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (z : ℂ) := by
  rw [Function.Periodic.qParam, Function.Periodic.qParam, coe_vadd, Complex.ofReal_intCast,
    Complex.ofReal_one, div_one, div_one, mul_add, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Exact $q$-parameter at `UpperHalfPlane.I`: $q(i) = e^{-2\pi}$. -/
theorem qParam_I :
    Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ) = Real.exp (-2 * Real.pi) := by
  rw [Function.Periodic.qParam, coe_I, Complex.ofReal_one, div_one, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination 2 * Real.pi * Complex.I_sq

/-- Exact $q$-parameter at `UpperHalfPlane.rhoFD`: $q(\rho + 1) = -e^{-\pi\sqrt{3}}$. -/
theorem qParam_rhoFD :
    Function.Periodic.qParam 1 (rhoFD : ℂ) = -Real.exp (-Real.pi * Real.sqrt 3) := by
  rw [Function.Periodic.qParam, coe_rhoFD, Complex.ofReal_one, div_one]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((ρ : ℂ) + 1) =
        Real.pi * Complex.I + ((-Real.pi * Real.sqrt 3 : ℝ) : ℂ) := by
    have hρ : (ρ : ℂ) + 1 = (1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ) := by
      simp [Complex.ext_iff, ρ]
      norm_num
    rw [hρ]
    push_cast
    linear_combination Real.pi * Real.sqrt 3 * Complex.I_sq
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  push_cast
  ring

/-- Exact $q$-parameter at `UpperHalfPlane.ρ`: $q(\rho) = q(\rho + 1) = -e^{-\pi\sqrt{3}}$. -/
theorem qParam_rho :
    Function.Periodic.qParam 1 (ρ : ℂ) = Function.Periodic.qParam 1 (rhoFD : ℂ) := by
  have h := qParam_vadd_int 1 ρ
  simpa only [Int.cast_one, ← rhoFD_def] using h.symm

end UpperHalfPlane

/-! ### 2. Strict Standard Fundamental Domain `ModularGroup.stdFd` -/

namespace ModularGroup

/-- The strict right-closed standard fundamental domain for $\mathrm{SL}_2(\mathbb{Z}) \backslash
\mathbb{H}$: points $z \in \mathbb{H}$ with either $|z| \ge 1$ and $0 \le \mathrm{Re}(z) \le 1/2$,
or $|z| > 1$ and $-1/2 < \mathrm{Re}(z) < 0$. -/
def stdFd : Set ℍ :=
  {z : ℍ | (1 ≤ Complex.normSq (z : ℂ) ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2) ∨
    (1 < Complex.normSq (z : ℂ) ∧ -(1 / 2) < z.re ∧ z.re < 0)}

/-- Definitional unfolding of `ModularGroup.stdFd`. -/
theorem stdFd_def :
    stdFd = {z : ℍ | (1 ≤ Complex.normSq (z : ℂ) ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2) ∨
      (1 < Complex.normSq (z : ℂ) ∧ -(1 / 2) < z.re ∧ z.re < 0)} := by
  rw [stdFd]

/-- Membership characterization for `ModularGroup.stdFd`. -/
@[simp]
theorem mem_stdFd_iff {z : ℍ} :
    z ∈ stdFd ↔
      (1 ≤ Complex.normSq (z : ℂ) ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2) ∨
        (1 < Complex.normSq (z : ℂ) ∧ -(1 / 2) < z.re ∧ z.re < 0) :=
  Iff.rfl

/-- The unit-circle bottom arc of `ModularGroup.stdFd`: $\{z \in \mathrm{stdFd} : |z| = 1\}$. -/
def stdFdArc : Set ℍ :=
  {z ∈ stdFd | ‖(z : ℂ)‖ = 1}

/-- Definitional unfolding of `ModularGroup.stdFdArc`. -/
theorem stdFdArc_def : stdFdArc = {z ∈ stdFd | ‖(z : ℂ)‖ = 1} := by
  rw [stdFdArc]

/-- Membership characterization for `ModularGroup.stdFdArc`:
$z \in \mathrm{stdFdArc} \iff \|z\| = 1 \land 0 \le \mathrm{Re}(z) \le 1/2$. -/
@[simp]
theorem mem_stdFdArc_iff {z : ℍ} :
    z ∈ stdFdArc ↔ ‖(z : ℂ)‖ = 1 ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2 := by
  constructor
  · rintro ⟨hz, hnorm⟩
    have hns : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rcases mem_stdFd_iff.mp hz with ⟨_, hre0, hre1⟩ | ⟨hgt, _, _⟩
    · exact ⟨hnorm, hre0, hre1⟩
    · linarith
  · rintro ⟨hnorm, hre0, hre1⟩
    have hns : 1 ≤ Complex.normSq (z : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    exact ⟨mem_stdFd_iff.mpr (Or.inl ⟨hns, hre0, hre1⟩), hnorm⟩

/-- `ModularGroup.stdFd` is contained in the closed fundamental domain `𝒟`. -/
theorem stdFd_subset_fd : stdFd ⊆ 𝒟 := by
  intro z hz
  rcases mem_stdFd_iff.mp hz with ⟨hns, h0, h1⟩ | ⟨hns, h0, h1⟩
  · exact ⟨hns, abs_le.mpr ⟨by linarith, h1⟩⟩
  · exact ⟨hns.le, abs_le.mpr ⟨h0.le, by linarith⟩⟩

/-- `ModularGroup.stdFdArc` is contained in `ModularGroup.stdFd`. -/
theorem stdFdArc_subset_stdFd : stdFdArc ⊆ stdFd := fun _ hz ↦ hz.1

/-- The right corner `UpperHalfPlane.rhoFD` belongs to `ModularGroup.stdFd`. -/
theorem rhoFD_mem_stdFd : rhoFD ∈ stdFd := by
  rw [mem_stdFd_iff]
  left
  refine ⟨by rw [normSq_rhoFD], by rw [rhoFD_re]; norm_num, by rw [rhoFD_re]⟩

/-- The elliptic point `UpperHalfPlane.I` belongs to `ModularGroup.stdFd`. -/
theorem I_mem_stdFd : UpperHalfPlane.I ∈ stdFd := by
  rw [mem_stdFd_iff]
  left
  simp [Complex.normSq_I]

/-- The left corner `UpperHalfPlane.ρ` does not belong to `ModularGroup.stdFd`. -/
theorem rho_notMem_stdFd : ρ ∉ stdFd := by
  rw [mem_stdFd_iff, not_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, h0, _⟩
    have hre : ρ.re = -(1 / 2) := by norm_num [ρ]
    linarith
  · rintro ⟨hns, _, _⟩
    have h1 : Complex.normSq (ρ : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_ρ, one_pow]
    linarith

/-- The right corner `UpperHalfPlane.rhoFD` belongs to `ModularGroup.stdFdArc`. -/
theorem rhoFD_mem_stdFdArc : rhoFD ∈ stdFdArc :=
  ⟨rhoFD_mem_stdFd, norm_rhoFD⟩

/-- The elliptic point `UpperHalfPlane.I` belongs to `ModularGroup.stdFdArc`. -/
theorem I_mem_stdFdArc : UpperHalfPlane.I ∈ stdFdArc :=
  ⟨I_mem_stdFd, by simp⟩

/-- Injectivity of the $\mathrm{SL}_2(\mathbb{Z})$-orbit map on `ModularGroup.stdFd`. -/
theorem orbit_mk_injOn_stdFd :
    Set.InjOn (fun p : ℍ ↦ (Quotient.mk'' p : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ)) stdFd := by
  intro p₁ hp₁ p₂ hp₂ hpq
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g • p₂ = p₁ := Quotient.exact' hpq
  have hp₁fd : g • p₂ ∈ 𝒟 := stdFd_subset_fd hp₁
  have hp₂fd : p₂ ∈ 𝒟 := stdFd_subset_fd hp₂
  rcases cases_of_mem_fd_smul_mem_fd hp₂fd hp₁fd with
    hg | ⟨_, hre⟩ | ⟨hg, hre⟩ | ⟨hg, hnorm⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact (smul_eq_smul_of_eq_or_eq_neg hg).trans (one_smul _ _)
  · rcases mem_stdFd_iff.mp hp₂ with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> linarith
  · have hre' : (g • p₂).re = -(1 / 2) := by
      rw [smul_eq_smul_of_eq_or_eq_neg hg, re_T_inv_smul, hre]
      norm_num
    rcases mem_stdFd_iff.mp hp₁ with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> linarith
  · have hns : Complex.normSq (p₂ : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hns' : Complex.normSq ((g • p₂ : ℍ) : ℂ) = 1 := by
      rw [smul_eq_smul_of_eq_or_eq_neg hg, Complex.normSq_eq_norm_sq,
        TauCeti.ModularGroup.norm_coe_S_smul_of_norm_eq_one hnorm, one_pow]
    have hp₂re : 0 ≤ p₂.re := by
      rcases mem_stdFd_iff.mp hp₂ with ⟨_, h0, _⟩ | ⟨hgt, _, _⟩
      · exact h0
      · linarith
    have hp₁re : 0 ≤ (g • p₂).re := by
      rcases mem_stdFd_iff.mp hp₁ with ⟨_, h0, _⟩ | ⟨hgt, _, _⟩
      · exact h0
      · linarith
    have hSre : (g • p₂).re = -p₂.re := by
      rw [smul_eq_smul_of_eq_or_eq_neg hg,
        TauCeti.ModularGroup.re_S_smul_of_norm_eq_one hnorm]
    have hp₂zero : p₂.re = 0 := by linarith
    have hp₂I : p₂ = UpperHalfPlane.I := eq_I_of_re_eq_zero hnorm hp₂zero
    rw [hp₂I, smul_eq_smul_of_eq_or_eq_neg hg, stabilizer_I.mpr (by simp)]
  · rw [smul_eq_smul_of_eq_or_eq_neg hg, mul_smul, ← rhoFD_def]
    have hS : S • rhoFD = ρ := by
      rw [UpperHalfPlane.ext_iff, coe_S_smul, coe_rhoFD, neg_one_div_ρ_add_one]
    rw [hS, modular_T_smul]
    exact rhoFD_def.symm
  · rw [smul_eq_smul_of_eq_or_eq_neg hg, mul_smul, mul_smul,
      ← zpow_neg_one, modular_T_zpow_smul, Int.cast_neg, Int.cast_one] at hp₁
    have hS : S • ρ = rhoFD := by
      rw [UpperHalfPlane.ext_iff, coe_S_smul, coe_rhoFD, neg_one_div_ρ]
    have hTinv : T⁻¹ • rhoFD = ρ := by
      rw [← zpow_neg_one, modular_T_zpow_smul, rhoFD_def]
      simp
    rw [← rhoFD_def, zpow_neg_one, hTinv, hS, rhoFD_def, neg_vadd_vadd] at hp₁
    exact absurd hp₁ rho_notMem_stdFd
  · rw [smul_eq_smul_of_eq_or_eq_neg hg]
    have hS : S • ρ = (1 : ℝ) +ᵥ ρ := by
      rw [UpperHalfPlane.ext_iff, coe_S_smul, coe_vadd_one_ρ, neg_one_div_ρ]
    rw [mul_smul, ← zpow_neg_one, modular_T_zpow_smul, Int.cast_neg, Int.cast_one,
      neg_vadd_vadd, hS]
  · exact absurd hp₂ rho_notMem_stdFd
  · exact absurd hp₂ rho_notMem_stdFd
  · exact absurd hp₂ rho_notMem_stdFd

/-- Every point of $\mathbb{H}$ can be moved into `ModularGroup.stdFd` by an element of
$\mathrm{SL}_2(\mathbb{Z})$. -/
theorem exists_smul_mem_stdFd (z : ℍ) : ∃ g : SL(2, ℤ), g • z ∈ stdFd := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  set w := g • z
  rcases eq_or_lt_of_le (abs_le.mp hg.2).1 with hleft | hleft
  · refine ⟨T * g, ?_⟩
    rw [mul_smul, mem_stdFd_iff]
    left
    have hre : (T • w).re = 1 / 2 := by
      rw [re_T_smul, ← hleft]
      norm_num
    have hns : Complex.normSq ((T • w : ℍ) : ℂ) = Complex.normSq (w : ℂ) := by
      rw [modular_T_smul]
      exact UpperHalfPlane.normSq_coe_vadd_of_re_eq (by linarith)
    exact ⟨hns ▸ hg.1, by linarith, by linarith⟩
  · by_cases hneg : w.re < 0
    · rcases eq_or_lt_of_le hg.1 with hns | hns
      · refine ⟨S * g, ?_⟩
        rw [mul_smul, mem_stdFd_iff]
        left
        have hnorm : ‖(w : ℂ)‖ = 1 := by
          rw [Complex.norm_def, ← hns, Real.sqrt_one]
        have hSre : (S • w).re = -w.re :=
          TauCeti.ModularGroup.re_S_smul_of_norm_eq_one hnorm
        have hSns : Complex.normSq ((S • w : ℍ) : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq,
            TauCeti.ModularGroup.norm_coe_S_smul_of_norm_eq_one hnorm, one_pow]
        exact ⟨hSns.ge, by linarith, by linarith⟩
      · refine ⟨g, mem_stdFd_iff.mpr (Or.inr ⟨hns, hleft, hneg⟩)⟩
    · refine ⟨g, mem_stdFd_iff.mpr (Or.inl ⟨hg.1, not_lt.mp hneg, (abs_le.mp hg.2).2⟩)⟩

/-- Every $\mathrm{SL}_2(\mathbb{Z})$-orbit in $\mathbb{H}$ has a unique representative in
`ModularGroup.stdFd`. -/
theorem existsUnique_smul_mem_stdFd (z : ℍ) :
    ∃! w : ℍ, w ∈ stdFd ∧
      (Quotient.mk'' w : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' z := by
  obtain ⟨g, hg⟩ := exists_smul_mem_stdFd z
  have hq : (Quotient.mk'' (g • z) : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
      Quotient.mk'' z := MulAction.orbitRel.Quotient.quotient_smul_eq
  refine ⟨g • z, ⟨hg, hq⟩, ?_⟩
  rintro w ⟨hw, hwq⟩
  exact orbit_mk_injOn_stdFd hw hg (hwq.trans hq.symm)

/-! ### 3. $\mathrm{SL}_2(\mathbb{Z})$ Imaginary-Part Bound and Equality Classification -/

/-- For a unit-modulus point $z \in \mathbb{H}$, inversion $S \cdot z = -1/z$ conjugates the
width-$1$ $q$-parameter: $q(S \cdot z) = \overline{q(z)}$. -/
theorem qParam_S_smul_of_norm_eq_one {z : ℍ} (hz : ‖(z : ℂ)‖ = 1) :
    Function.Periodic.qParam 1 ((S • z : ℍ) : ℂ) =
      star (Function.Periodic.qParam 1 (z : ℂ)) := by
  have hmul : (z : ℂ) * star (z : ℂ) = 1 := by
    change (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hinv : ((S • z : ℍ) : ℂ) = -star (z : ℂ) := by
    rw [coe_S_smul, neg_div, one_div, inv_eq_of_mul_eq_one_right hmul]
  rw [Function.Periodic.qParam, Function.Periodic.qParam, hinv, Complex.ofReal_one, div_one,
    div_one]
  change Complex.exp (2 * Real.pi * Complex.I * (-star (z : ℂ))) =
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  change 2 * (Real.pi : ℂ) * Complex.I * (-star (z : ℂ)) =
    2 * (Real.pi : ℂ) * (-Complex.I) * star (z : ℂ)
  ring

private lemma int_sq_sub_abs_mul_add_sq_ge_one {c d : ℤ} (hcd : c ≠ 0 ∨ d ≠ 0) :
    1 ≤ c ^ 2 - |c| * |d| + d ^ 2 := by
  have hnonneg : 0 ≤ (|c| - |d|) ^ 2 := sq_nonneg _
  rcases eq_or_ne c 0 with rfl | hc
  · have hd : d ≠ 0 := hcd.resolve_left (by simp)
    have h1 : 1 ≤ d ^ 2 := by
      rcases (show d ≤ -1 ∨ 1 ≤ d by omega) with hd1 | hd1 <;> nlinarith
    simpa using h1
  · rcases eq_or_ne d 0 with rfl | hd
    · have h1 : 1 ≤ c ^ 2 := by
        rcases (show c ≤ -1 ∨ 1 ≤ c by omega) with hc1 | hc1 <;> nlinarith
      simpa using h1
    · have hc1 : 1 ≤ |c| := Int.one_le_abs hc
      have hd1 : 1 ≤ |d| := Int.one_le_abs hd
      nlinarith [sq_abs c, sq_abs d]

private lemma normSq_denom_ge_one_of_mem_fd {z : ℍ} (hz : z ∈ 𝒟) (γ : SL(2, ℤ)) :
    1 ≤ Complex.normSq (denom γ z) := by
  let c : ℤ := γ 1 0
  let d : ℤ := γ 1 1
  have hcop := bottom_row_coprime γ
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! h
    have hc0 : c = 0 := h.1
    have hd0 : d = 0 := h.2
    rcases hcop with ⟨u, v, huv⟩
    change u * c + v * d = 1 at huv
    rw [hc0, hd0, mul_zero, mul_zero, add_zero] at huv
    norm_num at huv
  have hden : Complex.normSq (denom γ z) =
      (c : ℝ) ^ 2 * Complex.normSq (z : ℂ) + 2 * (c : ℝ) * (d : ℝ) * z.re + (d : ℝ) ^ 2 := by
    rw [denom_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, Complex.add_im,
      Complex.mul_im, add_zero, Complex.normSq_apply]
    change ((c : ℝ) * z.re + d) * ((c : ℝ) * z.re + d) +
      ((c : ℝ) * z.im) * ((c : ℝ) * z.im) = _
    ring
  have h1 : (c : ℝ) ^ 2 * (Complex.normSq (z : ℂ) - 1) ≥ 0 :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.1)
  have h2 : 2 * (c : ℝ) * (d : ℝ) * z.re + |(c : ℝ)| * |(d : ℝ)| ≥ 0 := by
    have hre : |2 * z.re| ≤ 1 := by
      rw [abs_mul, abs_two]
      linarith [hz.2]
    have habs : |2 * (c : ℝ) * (d : ℝ) * z.re| ≤ |(c : ℝ)| * |(d : ℝ)| := by
      calc
        |2 * (c : ℝ) * (d : ℝ) * z.re|
          = (|(c : ℝ)| * |(d : ℝ)|) * |2 * z.re| := by
            rw [show 2 * (c : ℝ) * (d : ℝ) * z.re = (c : ℝ) * (d : ℝ) * (2 * z.re) by ring,
              abs_mul, abs_mul]
        _ ≤ (|(c : ℝ)| * |(d : ℝ)|) * 1 :=
            mul_le_mul_of_nonneg_left hre (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |(c : ℝ)| * |(d : ℝ)| := mul_one _
    linarith [neg_le_of_abs_le habs]
  have h3 : (c : ℝ) ^ 2 - |(c : ℝ)| * |(d : ℝ)| + (d : ℝ) ^ 2 - 1 ≥ 0 := by
    have hi : (1 : ℝ) ≤ ((c ^ 2 - |c| * |d| + d ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast int_sq_sub_abs_mul_add_sq_ge_one hcd
    push_cast at hi
    linarith
  rw [hden]
  linarith

/-- For every $z \in \mathcal{D}$ and $\gamma \in \mathrm{SL}_2(\mathbb{Z})$,
$\mathrm{Im}(\gamma \cdot z) \le \mathrm{Im}(z)$. -/
theorem im_smul_le_of_mem_fd {z : ℍ} (hz : z ∈ 𝒟) (γ : SL(2, ℤ)) :
    (γ • z).im ≤ z.im := by
  rw [im_smul_eq_div_normSq]
  exact div_le_self z.im_pos.le (normSq_denom_ge_one_of_mem_fd hz γ)

private lemma im_smul_eq_classification_aux {z : ℍ} (hz : z ∈ 𝒟) {γ : SL(2, ℤ)}
    (hγ0 : 0 ≤ γ 1 0) (him : (γ • z).im = z.im) :
    (γ 1 0 = 0 ∧ ∃ n : ℤ, γ • z = (n : ℝ) +ᵥ z) ∨
      (‖(z : ℂ)‖ = 1 ∧
        ((γ 1 0 = 1 ∧ γ 1 1 = 0 ∧ ∃ n : ℤ, γ • z = (n : ℝ) +ᵥ (S • z)) ∨
          (γ 1 0 = 1 ∧ γ 1 1 = 1 ∧ z = ρ ∧ ∃ n : ℤ, γ • z = (n : ℝ) +ᵥ ρ) ∨
          (γ 1 0 = 1 ∧ γ 1 1 = -1 ∧ z = rhoFD ∧ ∃ n : ℤ, γ • z = (n : ℝ) +ᵥ rhoFD))) := by
  rw [im_smul_eq_div_normSq] at him
  have hden1 : Complex.normSq (denom γ z) = 1 := by
    have hpos : 0 < Complex.normSq (denom γ z) := normSq_denom_pos γ z.im_ne_zero
    have hdiv := (div_eq_iff hpos.ne').mp him
    nlinarith [z.im_pos]
  rcases eq_or_ne (γ 1 0) 0 with hc0 | hcne
  · left
    refine ⟨hc0, ?_⟩
    obtain ⟨n, hn⟩ := exists_eq_T_zpow_of_c_eq_zero hc0
    exact ⟨n, (hn z).trans (modular_T_zpow_smul z n)⟩
  · right
    let c : ℤ := γ 1 0
    let d : ℤ := γ 1 1
    have hden_eq : Complex.normSq (denom γ z) =
        (c : ℝ) ^ 2 * Complex.normSq (z : ℂ) + 2 * (c : ℝ) * (d : ℝ) * z.re + (d : ℝ) ^ 2 := by
      rw [denom_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, Complex.add_im,
        Complex.mul_im, add_zero, Complex.normSq_apply]
      change ((c : ℝ) * z.re + d) * ((c : ℝ) * z.re + d) +
        ((c : ℝ) * z.im) * ((c : ℝ) * z.im) = _
      ring
    have hc1 : 1 ≤ c := by omega
    have h1 : 0 ≤ (c : ℝ) ^ 2 * (Complex.normSq (z : ℂ) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.1)
    have h2 : 0 ≤ 2 * (c : ℝ) * (d : ℝ) * z.re + |(c : ℝ)| * |(d : ℝ)| := by
      have hre : |2 * z.re| ≤ 1 := by
        rw [abs_mul, abs_two]
        linarith [hz.2]
      have habs : |2 * (c : ℝ) * (d : ℝ) * z.re| ≤ |(c : ℝ)| * |(d : ℝ)| := by
        calc
          |2 * (c : ℝ) * (d : ℝ) * z.re|
            = (|(c : ℝ)| * |(d : ℝ)|) * |2 * z.re| := by
              rw [show 2 * (c : ℝ) * (d : ℝ) * z.re = (c : ℝ) * (d : ℝ) * (2 * z.re) by ring,
                abs_mul, abs_mul]
          _ ≤ (|(c : ℝ)| * |(d : ℝ)|) * 1 :=
              mul_le_mul_of_nonneg_left hre (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = |(c : ℝ)| * |(d : ℝ)| := mul_one _
      linarith [neg_le_of_abs_le habs]
    have h3 : 0 ≤ (c : ℝ) ^ 2 - |(c : ℝ)| * |(d : ℝ)| + (d : ℝ) ^ 2 - 1 := by
      have hi : (1 : ℝ) ≤ ((c ^ 2 - |c| * |d| + d ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast int_sq_sub_abs_mul_add_sq_ge_one (Or.inl hcne)
      push_cast at hi
      linarith
    have hsum0 :
        (c : ℝ) ^ 2 * (Complex.normSq (z : ℂ) - 1) +
          (2 * (c : ℝ) * (d : ℝ) * z.re + |(c : ℝ)| * |(d : ℝ)|) +
          ((c : ℝ) ^ 2 - |(c : ℝ)| * |(d : ℝ)| + (d : ℝ) ^ 2 - 1) = 0 := by
      linarith [hden_eq, hden1]
    have h1_0 : (c : ℝ) ^ 2 * (Complex.normSq (z : ℂ) - 1) = 0 := by linarith
    have h2_0 : 2 * (c : ℝ) * (d : ℝ) * z.re + |(c : ℝ)| * |(d : ℝ)| = 0 := by linarith
    have h3_0 : (c : ℝ) ^ 2 - |(c : ℝ)| * |(d : ℝ)| + (d : ℝ) ^ 2 - 1 = 0 := by linarith
    have hnsz : Complex.normSq (z : ℂ) = 1 := by
      have hcR : (c : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hcne)
      nlinarith [(mul_eq_zero.mp h1_0).resolve_left hcR]
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      rw [Complex.norm_def, hnsz, Real.sqrt_one]
    refine ⟨hnorm, ?_⟩
    have h3_int : c ^ 2 - |c| * |d| + d ^ 2 = 1 := by
      have hr : ((c ^ 2 - |c| * |d| + d ^ 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact Int.cast_injective hr
    have hcd_cases : (c = 1 ∧ d = 0) ∨ (c = 1 ∧ d = 1) ∨ (c = 1 ∧ d = -1) := by
      rcases eq_or_ne d 0 with hd0 | hdne
      · have h3_0' : c ^ 2 = 1 := by simpa [hd0] using h3_int
        have hc_eq : c = 1 := by nlinarith
        exact Or.inl ⟨hc_eq, hd0⟩
      · have hd1 : 1 ≤ |d| := Int.one_le_abs hdne
        have hsq : (|c| - |d|) ^ 2 + |c| * |d| = 1 := by
          nlinarith [sq_abs c, sq_abs d, abs_of_nonneg hγ0]
        have hc_eq : c = 1 := by nlinarith
        rw [hc_eq, abs_one] at hsq
        have hd_abs : |d| = 1 := by nlinarith [sq_nonneg (1 - |d|)]
        have hd_cases : d = 1 ∨ d = -1 := by
          rcases le_total d 0 with hdle | hdge
          · rw [abs_of_nonpos hdle] at hd_abs
            omega
          · rw [abs_of_nonneg hdge] at hd_abs
            omega
        rcases hd_cases with hd | hd
        · exact Or.inr (Or.inl ⟨hc_eq, hd⟩)
        · exact Or.inr (Or.inr ⟨hc_eq, hd⟩)
    rcases hcd_cases with ⟨hc_eq, hd_eq⟩ | ⟨hc_eq, hd_eq⟩ | ⟨hc_eq, hd_eq⟩
    · left
      refine ⟨hc_eq, hd_eq, γ 0 0, ?_⟩
      have hg := g_eq_of_c_eq_one hc_eq
      change γ = T ^ γ 0 0 * S * T ^ d at hg
      rw [hd_eq, zpow_zero, mul_one] at hg
      conv_lhs => rw [hg]
      rw [mul_smul, modular_T_zpow_smul]
    · right
      left
      have hzre : z.re = -(1 / 2) := by
        rw [hc_eq, hd_eq] at h2_0
        norm_num at h2_0
        linarith
      have hzρ : z = ρ := eq_ρ_of_re_eq_neg_half hnorm hzre
      refine ⟨hc_eq, hd_eq, hzρ, γ 0 0, ?_⟩
      have hg := g_eq_of_c_eq_one hc_eq
      change γ = T ^ γ 0 0 * S * T ^ d at hg
      rw [hd_eq, zpow_one] at hg
      conv_lhs => rw [hg]
      rw [hzρ, mul_assoc, mul_smul, stabilizer_ρ.mpr (by simp), modular_T_zpow_smul]
    · right
      right
      have hzre : z.re = 1 / 2 := by
        rw [hc_eq, hd_eq] at h2_0
        norm_num at h2_0
        linarith
      have hzρFD : z = rhoFD := by
        rw [rhoFD_def]
        exact eq_vadd_one_ρ_of_re_eq_half hnorm hzre
      refine ⟨hc_eq, hd_eq, hzρFD, γ 0 0, ?_⟩
      have hg := g_eq_of_c_eq_one hc_eq
      change γ = T ^ γ 0 0 * S * T ^ d at hg
      rw [hd_eq, zpow_neg_one] at hg
      conv_lhs => rw [hg]
      have hSrhoFD : (S * T⁻¹) • rhoFD = rhoFD := by
        rw [mul_smul, ← zpow_neg_one, modular_T_zpow_smul, rhoFD_def]
        simp only [Int.cast_neg, Int.cast_one, neg_vadd_vadd]
        rw [UpperHalfPlane.ext_iff, coe_S_smul, coe_vadd_one_ρ, neg_one_div_ρ]
      rw [hzρFD, mul_assoc, mul_smul, hSrhoFD, modular_T_zpow_smul]

private lemma im_smul_eq_classification {z : ℍ} (hz : z ∈ 𝒟) {γ : SL(2, ℤ)}
    (him : (γ • z).im = z.im) :
    (∃ n : ℤ, γ • z = (n : ℝ) +ᵥ z) ∨
      (‖(z : ℂ)‖ = 1 ∧
        ((∃ n : ℤ, γ • z = (n : ℝ) +ᵥ (S • z)) ∨
          (z = ρ ∧ ∃ n : ℤ, γ • z = (n : ℝ) +ᵥ ρ) ∨
          (z = rhoFD ∧ ∃ n : ℤ, γ • z = (n : ℝ) +ᵥ rhoFD))) := by
  by_cases hγ0 : 0 ≤ γ 1 0
  · rcases im_smul_eq_classification_aux hz hγ0 him with
      ⟨_, hn⟩ | ⟨hnorm, ⟨_, _, hn⟩ | ⟨_, _, hzρ, hn⟩ | ⟨_, _, hzρFD, hn⟩⟩
    · exact Or.inl hn
    · exact Or.inr ⟨hnorm, Or.inl hn⟩
    · exact Or.inr ⟨hnorm, Or.inr (Or.inl ⟨hzρ, hn⟩)⟩
    · exact Or.inr ⟨hnorm, Or.inr (Or.inr ⟨hzρFD, hn⟩)⟩
  · have hneg0 : 0 ≤ (-γ) 1 0 := by
      change 0 ≤ -(γ 1 0)
      omega
    have him' : ((-γ) • z).im = z.im := by
      simpa only [SL_neg_smul] using him
    rcases im_smul_eq_classification_aux hz hneg0 him' with
      ⟨_, hn⟩ | ⟨hnorm, ⟨_, _, hn⟩ | ⟨_, _, hzρ, hn⟩ | ⟨_, _, hzρFD, hn⟩⟩
    · exact Or.inl (by simpa only [SL_neg_smul] using hn)
    · exact Or.inr ⟨hnorm, Or.inl (by simpa only [SL_neg_smul] using hn)⟩
    · exact Or.inr ⟨hnorm, Or.inr (Or.inl ⟨hzρ, by simpa only [SL_neg_smul] using hn⟩)⟩
    · exact Or.inr ⟨hnorm, Or.inr (Or.inr ⟨hzρFD, by simpa only [SL_neg_smul] using hn⟩)⟩

/-- Equality classification at $z = i$: if $\mathrm{Im}(\gamma \cdot i) = \mathrm{Im}(i)$, then
$\gamma \cdot i = i + n$ for some $n \in \mathbb{Z}$. -/
theorem exists_vadd_I_of_im_smul_eq {γ : SL(2, ℤ)}
    (h : (γ • UpperHalfPlane.I).im = UpperHalfPlane.I.im) :
    ∃ n : ℤ, γ • UpperHalfPlane.I = (n : ℝ) +ᵥ UpperHalfPlane.I := by
  rcases im_smul_eq_classification I_mem_fd h with
    hn | ⟨_, ⟨n, hn⟩ | ⟨hIρ, _⟩ | ⟨hIρFD, _⟩⟩
  · exact hn
  · have hSI : S • UpperHalfPlane.I = UpperHalfPlane.I := stabilizer_I.mpr (by simp)
    rw [hSI] at hn
    exact ⟨n, hn⟩
  · exact absurd hIρ I_ne_ρ
  · exact absurd hIρFD I_ne_rhoFD

/-- Equality classification at $z = i$ in $q$-coordinates: if
$\mathrm{Im}(\gamma \cdot i) = \mathrm{Im}(i)$, then $q(\gamma \cdot i) = q(i) = e^{-2\pi}$. -/
theorem qParam_smul_I_eq_of_im_smul_eq {γ : SL(2, ℤ)}
    (h : (γ • UpperHalfPlane.I).im = UpperHalfPlane.I.im) :
    Function.Periodic.qParam 1 ((γ • UpperHalfPlane.I : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ) := by
  obtain ⟨n, hn⟩ := exists_vadd_I_of_im_smul_eq h
  rw [hn, qParam_vadd_int]

/-- If $\gamma \cdot i \in \mathcal{D}$ (in particular if $\gamma \cdot i \in \mathrm{stdFd}$),
then $\gamma \cdot i = i$. -/
theorem smul_I_eq_I_of_mem_fd {γ : SL(2, ℤ)} (hfd : γ • UpperHalfPlane.I ∈ 𝒟) :
    γ • UpperHalfPlane.I = UpperHalfPlane.I :=
  (TauCeti.ModularGroup.orbit_mk_eq_I_iff hfd).mp (Quotient.sound' ⟨γ, rfl⟩)

/-- Equality classification at $z = \rho + 1$: if $\mathrm{Im}(\gamma \cdot (\rho + 1)) =
\mathrm{Im}(\rho + 1)$, then $q(\gamma \cdot (\rho + 1)) = q(\rho + 1) = -e^{-\pi\sqrt{3}}$. -/
theorem qParam_smul_rhoFD_eq_of_im_smul_eq {γ : SL(2, ℤ)}
    (h : (γ • rhoFD).im = rhoFD.im) :
    Function.Periodic.qParam 1 ((γ • rhoFD : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (rhoFD : ℂ) := by
  rcases im_smul_eq_classification (stdFd_subset_fd rhoFD_mem_stdFd) h with
    ⟨n, hn⟩ | ⟨_, ⟨n, hn⟩ | ⟨hρ, _⟩ | ⟨_, ⟨n, hn⟩⟩⟩
  · rw [hn, qParam_vadd_int]
  · have hS : S • rhoFD = ρ := by
      rw [UpperHalfPlane.ext_iff, coe_S_smul, coe_rhoFD, neg_one_div_ρ_add_one]
    rw [hn, qParam_vadd_int, hS, qParam_rho]
  · exact absurd hρ.symm rho_ne_rhoFD
  · rw [hn, qParam_vadd_int]

/-- Equality classification at $z = \rho$: if $\mathrm{Im}(\gamma \cdot \rho) = \mathrm{Im}(\rho)$,
then $q(\gamma \cdot \rho) = q(\rho + 1) = -e^{-\pi\sqrt{3}}$. -/
theorem qParam_smul_rho_eq_of_im_smul_eq {γ : SL(2, ℤ)}
    (h : (γ • ρ).im = ρ.im) :
    Function.Periodic.qParam 1 ((γ • ρ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (rhoFD : ℂ) := by
  rcases im_smul_eq_classification ρ_mem_fd h with
    ⟨n, hn⟩ | ⟨_, ⟨n, hn⟩ | ⟨_, ⟨n, hn⟩⟩ | ⟨hρFD, _⟩⟩
  · rw [hn, qParam_vadd_int, qParam_rho]
  · have hS : S • ρ = rhoFD := by
      rw [UpperHalfPlane.ext_iff, coe_S_smul, coe_rhoFD, neg_one_div_ρ]
    rw [hn, qParam_vadd_int, hS]
  · rw [hn, qParam_vadd_int, qParam_rho]
  · exact absurd hρFD rho_ne_rhoFD

/-- Equality classification on `ModularGroup.stdFdArc`: if $z \in \mathrm{stdFdArc}$ and
$\mathrm{Im}(\gamma \cdot z) = \mathrm{Im}(z)$, then $q(\gamma \cdot z) = q(z)$ or
$q(\gamma \cdot z) = \overline{q(z)}$. -/
theorem qParam_smul_eq_or_star_of_im_smul_eq {z : ℍ} (hz : z ∈ stdFdArc) {γ : SL(2, ℤ)}
    (h : (γ • z).im = z.im) :
    Function.Periodic.qParam 1 ((γ • z : ℍ) : ℂ) = Function.Periodic.qParam 1 (z : ℂ) ∨
      Function.Periodic.qParam 1 ((γ • z : ℍ) : ℂ) =
        star (Function.Periodic.qParam 1 (z : ℂ)) := by
  rcases im_smul_eq_classification (stdFd_subset_fd (stdFdArc_subset_stdFd hz)) h with
    ⟨n, hn⟩ | ⟨hnorm, ⟨n, hn⟩ | ⟨hzρ, _⟩ | ⟨rfl, ⟨n, hn⟩⟩⟩
  · left
    rw [hn, qParam_vadd_int]
  · right
    rw [hn, qParam_vadd_int, qParam_S_smul_of_norm_eq_one hnorm]
  · exact absurd (hzρ ▸ stdFdArc_subset_stdFd hz) rho_notMem_stdFd
  · left
    rw [hn, qParam_vadd_int]

/-- Equality classification off `ModularGroup.stdFdArc`: if $z \in \mathrm{stdFd} \setminus
\mathrm{stdFdArc}$ and $\mathrm{Im}(\gamma \cdot z) = \mathrm{Im}(z)$, then
$q(\gamma \cdot z) = q(z)$. -/
theorem qParam_smul_eq_of_im_smul_eq_of_mem_stdFd_sdiff_arc {z : ℍ} (hz : z ∈ stdFd)
    (harc : z ∉ stdFdArc) {γ : SL(2, ℤ)} (h : (γ • z).im = z.im) :
    Function.Periodic.qParam 1 ((γ • z : ℍ) : ℂ) = Function.Periodic.qParam 1 (z : ℂ) := by
  rcases im_smul_eq_classification (stdFd_subset_fd hz) h with
    ⟨n, hn⟩ | ⟨hnorm, _⟩
  · rw [hn, qParam_vadd_int]
  · exact absurd ⟨hz, hnorm⟩ harc

end ModularGroup

end
