/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LiebThirring.AtomicHamiltonian
public import PaperLib.Analysis.Variational.SpinProductIntegrals

/-!
# Smooth Compactly Supported Slater Determinants

This module defines smooth, compactly supported $N$-fermion Slater determinants on
`LiebThirring.ManyBodySpinConfig N q` and establishes their smoothness, compact support,
antisymmetry, and unit $L^2$-normalization.

## Main declarations

* `PaperLib.LiebThirring.slaterDeterminant`, `PaperLib.LiebThirring.slaterDeterminant_def`:
  normalized $N$-fermion Slater determinant built from $N$ single-particle spin-orbitals.
* `PaperLib.LiebThirring.isSmoothCompactAntisym_slaterDeterminant`,
  `PaperLib.LiebThirring.norm_slaterDeterminant_eq_one`: smoothness, compact support,
  antisymmetry, and unit $L^2$-norm for Slater determinants of smooth compactly supported
  orthonormal spin-orbitals.

## References

* J. C. Slater, *The theory of complex spectra*, Phys. Rev. **34** (1929), 1293–1322.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University
  Press (2010), Chapter 3.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace LinearPMap ComplexConjugate
open LiebThirring

namespace PaperLib.LiebThirring

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

section SlaterDeterminant

/-- Normalized $N$-fermion Slater determinant constructed from $N$ single-particle spin-orbitals
`u : Fin N → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ`:
$$\Phi_u(\mathbf{x}, \mathbf{s}) = \frac{1}{\sqrt{N!}} \sum_{\pi \in S_N} \mathrm{sgn}(\pi)
  \prod_{n=0}^{N-1} u_{\pi(n)}(\mathbf{x}_n, \mathbf{s}_n).$$ -/
def slaterDeterminant {N q : ℕ}
    (u : Fin N → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ)
    (p : ManyBodySpinConfig N q) : ℂ :=
  ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
    ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
      ∏ n : Fin N, u (π n) (p.1 n, p.2 n)

/-- Definitional unfolding of `PaperLib.LiebThirring.slaterDeterminant`. -/
theorem slaterDeterminant_def {N q : ℕ}
    (u : Fin N → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ)
    (p : ManyBodySpinConfig N q) :
    slaterDeterminant u p =
      ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
        ∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ n : Fin N, u (π n) (p.1 n, p.2 n) := by
  rw [slaterDeterminant]

private lemma coordProjCLM_contDiff {N : ℕ} (n : Fin N) :
    ContDiff ℝ ∞ (fun x : CoulombEigenfunction.Config N ↦ x n) :=
  (PiLp.proj (p := 2) (fun _ : Fin N ↦ R3) n : CoulombEigenfunction.Config N →L[ℝ] R3).contDiff

/-- Every Slater determinant built from smooth, compactly supported single-particle spin-orbitals
is smooth, compactly supported, and antisymmetric on `ManyBodySpinConfig N q`. -/
theorem isSmoothCompactAntisym_slaterDeterminant {N q : ℕ}
    {u : Fin N → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ u k (x, σ))) :
    IsSmoothCompactAntisym N q (slaterDeterminant u) := by
  rw [isSmoothCompactAntisym_iff]
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun τ x s ↦ ?_⟩
  · simp_rw [slaterDeterminant_def]
    refine contDiff_const.mul (ContDiff.sum fun π _ ↦ contDiff_const.mul ?_)
    exact contDiff_prod fun n _ ↦ (hu_cd (π n) (s n)).comp (coordProjCLM_contDiff n)
  · have hexR (p : Fin N × Fin q) :
        ∃ R : ℝ, 0 ≤ R ∧ tsupport (fun y : R3 ↦ u p.1 (y, p.2)) ⊆ closedBall (0 : R3) R := by
      obtain ⟨R, hR⟩ := (hu_cpt p.1 p.2).isCompact.isBounded.subset_closedBall (0 : R3)
      exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
    choose Rfun hR_nn hR_sub using hexR
    let R : ℝ := ∑ p : Fin N × Fin q, Rfun p
    have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun p _ ↦ hR_nn p
    have hR_le (k : Fin N) (σ : Fin q) : Rfun (k, σ) ≤ R :=
      Finset.single_le_sum (fun p _ ↦ hR_nn p) (Finset.mem_univ (k, σ))
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : CoulombEigenfunction.Config N) (Real.sqrt (N : ℝ) * R)) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    push Not at hgt
    have hex_n : ∃ n : Fin N, R < ‖x n‖ := by
      by_contra hall
      push Not at hall
      have hsq : ‖x‖ ^ 2 ≤ (N : ℝ) * R ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ n : Fin N, ‖x n‖ ^ 2
            ≤ ∑ _n : Fin N, R ^ 2 := Finset.sum_le_sum fun n _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hall n) 2
          _ = (N : ℝ) * R ^ 2 := by simp
      have hle : ‖x‖ ≤ Real.sqrt (N : ℝ) * R := by
        have hsq2 : (Real.sqrt (N : ℝ) * R) ^ 2 = (N : ℝ) * R ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hR_nonneg]
      linarith
    obtain ⟨n₀, hn₀⟩ := hex_n
    have hzero : slaterDeterminant u (x, s) = 0 := by
      rw [slaterDeterminant_def]
      suffices hsum : (∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ n : Fin N, u (π n) (x n, s n)) = 0 by rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      have hu0 : u (π n₀) (x n₀, s n₀) = 0 := by
        by_contra hne
        have hmem := hR_sub (π n₀, s n₀) (subset_tsupport _ (Function.mem_support.mpr hne))
        rw [mem_closedBall_zero_iff] at hmem
        linarith [hR_le (π n₀) (s n₀)]
      rw [Finset.prod_eq_zero (Finset.mem_univ n₀) hu0, mul_zero]
    exact Function.mem_support.mp hx hzero
  · simp only [slaterDeterminant_def]
    have hsum : (∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ∏ n : Fin N, u (π n) (CoulombEigenfunction.permConfig τ x n, (s ∘ τ) n)) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∑ ρ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ n : Fin N, u (ρ n) (x n, s n) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight τ)]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      change ((Equiv.Perm.sign (ρ * τ) : ℤ) : ℂ) *
          (∏ n : Fin N, u ((ρ * τ) n) (CoulombEigenfunction.permConfig τ x n, (s ∘ τ) n)) = _
      have hprod : (∏ n : Fin N,
            u ((ρ * τ) n) (CoulombEigenfunction.permConfig τ x n, (s ∘ τ) n)) =
          ∏ n : Fin N, u (ρ n) (x n, s n) := by
        simp_rw [CoulombEigenfunction.permConfig_apply, Equiv.Perm.mul_apply, Function.comp_apply]
        exact Equiv.prod_comp τ (fun n ↦ u (ρ n) (x n, s n))
      rw [hprod, map_mul, Units.val_mul, Int.cast_mul]; ring
    rw [hsum]; ring

private lemma prod_inner_eq_ite_perm {N q : ℕ}
    {φ : Fin N → Lp ℂ 2 (spinMeasure R3 q)} (hφ_orth : Orthonormal ℂ φ)
    (π ρ : Equiv.Perm (Fin N)) :
    (∏ n : Fin N, ⟪φ (π n), φ (ρ n)⟫_ℂ) = if ρ = π then 1 else 0 := by
  by_cases h : ρ = π
  · subst h
    simp only [↓reduceIte]
    exact Finset.prod_eq_one fun n _ ↦ by
      rw [inner_self_eq_norm_sq_to_K, hφ_orth.1 (ρ n)]; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ n : Fin N, π n ≠ ρ n := by
      by_contra hall
      push Not at hall
      exact h (Equiv.ext fun n ↦ (hall n).symm)
    obtain ⟨n, hn⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ n) (hφ_orth.2 hn)

private lemma inner_eq_integral_u {q : ℕ}
    {u₁ u₂ : SpinSpace R3 q → ℂ} {φ₁ φ₂ : Lp ℂ 2 (spinMeasure R3 q)}
    (h₁ : (φ₁ : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u₁)
    (h₂ : (φ₂ : SpinSpace R3 q → ℂ) =ᵐ[spinMeasure R3 q] u₂) :
    ∫ z : SpinSpace R3 q, starRingEnd ℂ (u₁ z) * u₂ z ∂spinMeasure R3 q = ⟪φ₁, φ₂⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h₁, h₂] with z hz1 hz2
  rw [hz1, hz2, RCLike.inner_apply']

private lemma integrable_conj_mul_u {N q : ℕ} {u : Fin N → SpinSpace R3 q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : R3 ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : R3 ↦ u k (x, σ)))
    (k₁ k₂ : Fin N) (σ : Fin q) :
    Integrable (fun y : R3 ↦ starRingEnd ℂ (u k₁ (y, σ)) * u k₂ (y, σ)) volume :=
  ((Complex.continuous_conj.comp (hu_cd k₁ σ).continuous).mul
    (hu_cd k₂ σ).continuous).integrable_of_hasCompactSupport
      ((hu_cpt k₁ σ).comp_left (map_zero _)).mul_right

private lemma sign_mul_self_eq_one {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private lemma slater_sq_expand {N q : ℕ} (u : Fin N → SpinSpace R3 q → ℂ)
    (p : ManyBodySpinConfig N q) :
    starRingEnd ℂ (slaterDeterminant u p) * slaterDeterminant u p =
      ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
          ∏ n : Fin N, (starRingEnd ℂ (u (π n) (p.1 n, p.2 n)) * u (ρ n) (p.1 n, p.2 n)) := by
  have hfac_pos : 0 < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hsqrt_sq : ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
      ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) = ((Nat.factorial N : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hfac_pos.le, Complex.ofReal_inv]
  rw [slaterDeterminant_def]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_intCast, map_sum, map_prod]
  calc _ = (((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) *
          ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ)) *
        ((∑ π : Equiv.Perm (Fin N), ((Equiv.Perm.sign π : ℤ) : ℂ) *
            ∏ n : Fin N, starRingEnd ℂ (u (π n) (p.1 n, p.2 n))) *
          (∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            ∏ n : Fin N, u (ρ n) (p.1 n, p.2 n))) := by ring
    _ = _ := by
        rw [hsqrt_sq, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Finset.prod_mul_distrib]; ring

/-- Every Slater determinant built from smooth, compactly supported, orthonormal spin-orbitals
has unit $L^2$-norm on `AntisymmetricSpace N q`. -/
theorem norm_slaterDeterminant_eq_one {N q : ℕ}
    {u : Fin N → SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ}
    (hu_cd : ∀ k σ, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ u k (x, σ)))
    (hu_cpt : ∀ k σ, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ u k (x, σ)))
    {φ : Fin N → Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hφ_ae : ∀ k, (φ k : SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℂ) =ᵐ[
      spinMeasure (EuclideanSpace ℝ (Fin 3)) q] u k)
    (hφ_orth : Orthonormal ℂ φ)
    {ψ : AntisymmetricSpace N q}
    (hψ : ((ψ : ManyBodySpace N q) : ManyBodySpinConfig N q → ℂ) =ᵐ[manyBodyMeasure N q]
      slaterDeterminant u) :
    ‖ψ‖ = 1 := by
  suffices hsq : ‖ψ‖ ^ 2 = 1 by nlinarith [norm_nonneg ψ]
  have hinner : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪(ψ : ManyBodySpace N q), (ψ : ManyBodySpace N q)⟫_ℂ := by
    change ((‖(ψ : ManyBodySpace N q)‖ ^ 2 : ℝ) : ℂ) = _
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  suffices hC : ⟪(ψ : ManyBodySpace N q), (ψ : ManyBodySpace N q)⟫_ℂ = 1 by
    have hre := congrArg Complex.re (hinner.trans hC)
    rw [Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  rw [L2.inner_def]
  have hae : (fun p : ManyBodySpinConfig N q ↦
      ⟪(ψ : ManyBodySpace N q) p, (ψ : ManyBodySpace N q) p⟫_ℂ) =ᵐ[manyBodyMeasure N q]
      fun p ↦ ((Nat.factorial N : ℝ)⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
          ∏ n : Fin N, (starRingEnd ℂ (u (π n) (p.1 n, p.2 n)) * u (ρ n) (p.1 n, p.2 n)) := by
    filter_upwards [hψ] with p hp
    rw [hp, RCLike.inner_apply', slater_sq_expand]
  have hint_term (π ρ : Equiv.Perm (Fin N)) : Integrable (fun p : ManyBodySpinConfig N q ↦
      (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
        ∏ n : Fin N, (starRingEnd ℂ (u (π n) (p.1 n, p.2 n)) * u (ρ n) (p.1 n, p.2 n)))
      (manyBodyMeasure N q) :=
    (integrable_manyBodyMeasure_of_forall fun s ↦ integrable_config_prod fun n ↦
      integrable_conj_mul_u hu_cd hu_cpt (π n) (ρ n) (s n)).const_mul _
  rw [integral_congr_ae hae, integral_const_mul,
    integral_finsetSum Finset.univ fun π _ ↦ integrable_finsetSum Finset.univ fun ρ _ ↦
      hint_term π ρ]
  have hsum_val : (∑ π : Equiv.Perm (Fin N), ∫ p, ∑ ρ : Equiv.Perm (Fin N),
      (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
        ∏ n : Fin N, (starRingEnd ℂ (u (π n) (p.1 n, p.2 n)) * u (ρ n) (p.1 n, p.2 n))
      ∂manyBodyMeasure N q) = (Nat.factorial N : ℂ) := by
    calc _ = ∑ π : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N),
            (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign ρ : ℤ) : ℂ)) *
              ∏ n : Fin N, ⟪φ (π n), φ (ρ n)⟫_ℂ := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun ρ _ ↦ hint_term π ρ]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [integral_const_mul, integral_manyBody_prod
            (F := fun n z ↦ starRingEnd ℂ (u (π n) z) * u (ρ n) z)
            fun n σ ↦ integrable_conj_mul_u hu_cd hu_cpt (π n) (ρ n) σ]
          exact congrArg _ (Finset.prod_congr rfl fun n _ ↦
            inner_eq_integral_u (hφ_ae (π n)) (hφ_ae (ρ n)))
      _ = ∑ π : Equiv.Perm (Fin N), (1 : ℂ) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          simp_rw [prod_inner_eq_ite_perm hφ_orth]
          rw [Finset.sum_eq_single π]
          · simp [sign_mul_self_eq_one]
          · intro ρ _ hρ; simp [hρ]
          · intro h; exact absurd (Finset.mem_univ π) h
      _ = (Nat.factorial N : ℂ) := by simp [Fintype.card_perm]
  rw [hsum_val]
  have hne : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  simpa using inv_mul_cancel₀ hne

end SlaterDeterminant

end PaperLib.LiebThirring

end
