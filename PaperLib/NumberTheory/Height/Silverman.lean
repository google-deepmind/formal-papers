module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.NumberTheory.Height.NumberField
public import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic

import PaperLib.NumberTheory.Height.Resultant
import PaperLib.NumberTheory.NumberField.IdealDiscriminant
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Silverman's Discriminant Height Lower Bound

This module formalizes Silverman's fundamental lower bound on the absolute multiplicative Weil
height of a primitive generator of a number field extension $K / F$ in terms of the relative
discriminant $\mathfrak{d}_{K/F}$ (`NumberField.silverman_absMulHeight₁_ge`) and the simplified
universal form covering the trivial case $[K: F] = 1$
(`NumberField.half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁`).

For $\alpha \in K$ with $K = F(\alpha)$ and $d = [K: F] \ge 2$, writing $\alpha = \omega_1 /
\omega_0$ with $\omega_0, \omega_1 \in \mathcal{O}_K$ ($\omega_0 \ne 0$), setting $z_j =
\omega_0^{d - 1 - j} \omega_1^j$ ($0 \le j < d$) and $\mathfrak{A} = \sum_j z_j \mathcal{O}_K$,
combining the product formula for heights (`NumberField.mulHeight_mul_absNorm_span_range`) with
Hadamard's determinant inequality (`Matrix.norm_det_le_prod_col_l2`) over each embedding
$\tau: F \hookrightarrow \mathbb{C}$ and the ideal-discriminant divisibility
$\mathfrak{d}_{K/F} \cdot \mathrm{N}_{K/F}(\mathfrak{A})^2 \mid D_{K/F}(z_0, \dots, z_{d-1})$
(`NumberField.exists_mem_ringOfIntegers_discr_eq_det_embeddingsMatrixReindex_sq`) yields
\[
  H(\alpha) \ge d^{-\frac{1}{2(d - 1)}}
    \mathrm{N}_{F/\mathbb{Q}}(\mathfrak{d}_{K/F})^{\frac{1}{2 [F:\mathbb{Q}] d (d - 1)}}.
\]
From $d \le 4^{d - 1}$ ($d \ge 2$) and triviality at $d = 1$ ($\mathfrak{d}_{K/F} = \mathcal{O}_F$)
follows the simplified bound $H(\alpha) \ge \frac{1}{2}
\mathrm{N}_{F/\mathbb{Q}}(\mathfrak{d}_{K/F})^{1 / (2 [F:\mathbb{Q}] d^2)}$.

## Main declarations

* `NumberField.silverman_absMulHeight₁_ge`,
  `NumberField.silverman_absMulHeight₁_ge_of_notMem_range`,
  `NumberField.silverman_absMulHeight₁_ge_adjoin`: Silverman's discriminant height lower bound for
  primitive generators of number field extensions of degree $d \ge 2$.
* `NumberField.half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁`,
  `NumberField.half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁_adjoin`: simplified Silverman
  inequality valid for all finite extensions $K / F$ (including $d = 1$).
* `NumberField.silverman_cyclotomicField_four_witness`: concrete `[Nontrivial]` witness on
  $\mathbb{Q}(i)$ over $\mathbb{Q}$ verifying sharpness of Silverman's bound.

*:
  * (Silverman, *Duke Math. J.* 51 (1984), Theorem 2; Roy–Thunder):
    `NumberField.silverman_absMulHeight₁_ge`,
    `NumberField.silverman_absMulHeight₁_ge_of_notMem_range`,
    `NumberField.silverman_absMulHeight₁_ge_adjoin`.
  *
    `NumberField.half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁`,
    `NumberField.half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁_adjoin`.
  * `NumberField.silverman_cyclotomicField_four_witness`.

## References

* Martin Widmer, *On the Northcott property for infinite extensions*, arXiv:2310.11337 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Height Ideal IntermediateField Module
open scoped NumberField nonZeroDivisors

namespace NumberField

section SilvermanHelpers

private lemma silverman_archimedean_fiber_le
    {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [Algebra.IsSeparable F K] [Algebra F ℂ] (z : Fin (Module.finrank F K) → K) :
    ‖algebraMap F ℂ (Algebra.discr F z)‖ ≤
      (Module.finrank F K : ℝ) ^ Module.finrank F K *
        ∏ σ : K →ₐ[F] ℂ, (⨆ j, ‖σ (z j)‖) ^ 2 := by
  classical
  let d := Module.finrank F K
  have hcard : Fintype.card (K →ₐ[F] ℂ) = d := AlgHom.card F K ℂ
  let e : Fin d ≃ (K →ₐ[F] ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  let A : Matrix (Fin d) (Fin d) ℂ := Algebra.embeddingsMatrixReindex F ℂ z e
  have hdiscr : algebraMap F ℂ (Algebra.discr F z) = A.det ^ 2 :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two_of_splits F ℂ
      (fun x ↦ IsAlgClosed.splits _) z e
  have hhad : ‖A.det‖ ^ 2 ≤ ∏ j : Fin d, ∑ i : Fin d, ‖A i j‖ ^ 2 := by
    have hcol := Matrix.norm_det_le_prod_col_l2 A
    calc ‖A.det‖ ^ 2
        ≤ (∏ j : Fin d, Real.sqrt (∑ i : Fin d, ‖A i j‖ ^ 2)) ^ 2 := by gcongr
      _ = ∏ j : Fin d, Real.sqrt (∑ i : Fin d, ‖A i j‖ ^ 2) ^ 2 := by rw [← Finset.prod_pow]
      _ = ∏ j : Fin d, ∑ i : Fin d, ‖A i j‖ ^ 2 :=
          Finset.prod_congr rfl fun j _ ↦
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hrow : ∀ j : Fin d,
      ∑ i : Fin d, ‖A i j‖ ^ 2 ≤ (d : ℝ) * (⨆ k, ‖(e j) (z k)‖) ^ 2 := fun j ↦ by
    calc ∑ i : Fin d, ‖A i j‖ ^ 2
        = ∑ i : Fin d, ‖(e j) (z i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [A, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
      _ ≤ ∑ _i : Fin d, (⨆ k, ‖(e j) (z k)‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg ((e j) (z i)))
            (le_ciSup (Finite.bddAbove_range (fun k ↦ ‖(e j) (z k)‖)) i) 2
      _ = (d : ℝ) * (⨆ k, ‖(e j) (z k)‖) ^ 2 := by simp [d]
  have hprod : ∏ j : Fin d, ∑ i : Fin d, ‖A i j‖ ^ 2 ≤
      ∏ j : Fin d, ((d : ℝ) * (⨆ k, ‖(e j) (z k)‖) ^ 2) :=
    Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun j _ ↦ hrow j
  rw [hdiscr, norm_pow]
  refine hhad.trans (hprod.trans_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    Equiv.prod_comp e fun σ : K →ₐ[F] ℂ ↦ (⨆ k, ‖σ (z k)‖) ^ 2]

private lemma prod_ringHom_iSup_sq_eq {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (z : ι → K) :
    ∏ φ : K →+* ℂ, (⨆ j, ‖φ (z j)‖) ^ 2 =
      (∏ v : InfinitePlace K, (⨆ j, v (z j)) ^ v.mult) ^ 2 := by
  classical
  have h1 :
      ∏ φ : K →+* ℂ, ⨆ j, ‖φ (z j)‖ =
        ∏ v : InfinitePlace K, (⨆ j, v (z j)) ^ v.mult := by
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ ↦ ⨆ j, ‖φ (z j)‖)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hfiber : ∀ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = v),
        (⨆ j, ‖φ (z j)‖) = ⨆ j, v (z j) := fun φ hφ ↦ by
      have hv : InfinitePlace.mk φ = v := (Finset.mem_filter.mp hφ).2
      refine iSup_congr fun j ↦ ?_
      rw [← hv, InfinitePlace.apply]
    rw [Finset.prod_congr rfl hfiber, Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  have h2 := congrArg (fun t : ℝ ↦ t ^ 2) h1
  simpa only [Finset.prod_pow] using h2

private lemma prod_ringHom_norm_discr_eq {F : Type*} [Field F] [NumberField F]
    {a : 𝓞 F} {x : F} (hax : algebraMap (𝓞 F) F a = x) :
    ∏ τ : F →+* ℂ, ‖τ x‖ = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  classical
  have hfib : ∏ τ : F →+* ℂ, ‖τ x‖ = ∏ v : InfinitePlace F, v x ^ v.mult := by
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun τ : F →+* ℂ ↦ ‖τ x‖)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hfiber : ∀ τ ∈ Finset.univ.filter (fun τ : F →+* ℂ ↦ InfinitePlace.mk τ = v),
        ‖τ x‖ = v x := fun τ hτ ↦ by
      have hv : InfinitePlace.mk τ = v := (Finset.mem_filter.mp hτ).2
      rw [← hv, InfinitePlace.apply]
    rw [Finset.prod_congr rfl hfiber, Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  rw [hfib, InfinitePlace.prod_eq_abs_norm, ← hax, ← Algebra.coe_norm_int, Rat.cast_abs,
    Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    Ideal.absNorm_span_singleton]

private lemma prod_ringHom_discr_le_prod_iSup_sq
    {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (z : Fin (Module.finrank F K) → K) :
    ∏ τ : F →+* ℂ, ‖τ (Algebra.discr F z)‖ ≤
      (Module.finrank F K : ℝ) ^ (Module.finrank ℚ F * Module.finrank F K) *
        (∏ v : InfinitePlace K, (⨆ j, v (z j)) ^ v.mult) ^ 2 := by
  classical
  let d := Module.finrank F K
  rw [← prod_ringHom_iSup_sq_eq z,
    ← Finset.prod_fiberwise Finset.univ (fun φ : K →+* ℂ ↦ φ.comp (algebraMap F K))
      (fun φ : K →+* ℂ ↦ (⨆ j, ‖φ (z j)‖) ^ 2)]
  have htau : ∀ τ : F →+* ℂ,
      ‖τ (Algebra.discr F z)‖ ≤
        (d : ℝ) ^ d *
          ∏ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ ↦ φ.comp (algebraMap F K) = τ),
            (⨆ j, ‖φ (z j)‖) ^ 2 := fun τ ↦ by
    let _ : Algebra F ℂ := τ.toAlgebra
    let e : (K →ₐ[F] ℂ) ≃ {φ : K →+* ℂ // φ.comp (algebraMap F K) = τ} :=
      { toFun := fun σ ↦ ⟨σ.toRingHom, RingHom.ext fun r ↦ σ.commutes r⟩
        invFun := fun φ ↦ { φ.val with commutes' := fun r ↦ RingHom.congr_fun φ.property r }
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfib_eq :
        ∏ σ : K →ₐ[F] ℂ, (⨆ j, ‖σ (z j)‖) ^ 2 =
          ∏ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ ↦ φ.comp (algebraMap F K) = τ),
            (⨆ j, ‖φ (z j)‖) ^ 2 := by
      change (∏ σ : K →ₐ[F] ℂ, (⨆ j, ‖(e σ).val (z j)‖) ^ 2) = _
      rw [Equiv.prod_comp e (fun φ : {φ : K →+* ℂ // φ.comp (algebraMap F K) = τ} ↦
        (⨆ j, ‖φ.val (z j)‖) ^ 2)]
      exact (Finset.prod_subtype
        (p := fun φ : K →+* ℂ ↦ φ.comp (algebraMap F K) = τ)
        (Finset.univ.filter fun φ : K →+* ℂ ↦ φ.comp (algebraMap F K) = τ)
        (by simp) (fun φ ↦ (⨆ j, ‖φ (z j)‖) ^ 2)).symm
    rw [← hfib_eq]
    simpa [RingHom.algebraMap_toAlgebra] using silverman_archimedean_fiber_le z
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ norm_nonneg _)
    fun τ _ ↦ htau τ).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    NumberField.Embeddings.card F ℂ, ← pow_mul, mul_comm d (Module.finrank ℚ F)]

private lemma absNorm_relDiscr_eq_one_of_finrank_eq_one
    {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (h1 : Module.finrank F K = 1) :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) = 1 := by
  have hbot : (⊥ : IntermediateField F K) = ⊤ :=
    IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr h1
  let e : F ≃+* K :=
    ((IntermediateField.botEquiv F K).symm.trans
      ((IntermediateField.equivOfEq hbot).trans IntermediateField.topEquiv)).toRingEquiv
  have hdiscr_eq : NumberField.discr K = NumberField.discr F :=
    (NumberField.discr_eq_discr_of_ringEquiv F e).symm
  have htower := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F K
  rw [h1, pow_one, hdiscr_eq] at htower
  have hD_pos : 0 < (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  exact (Nat.mul_left_cancel hD_pos ((mul_one _).trans htower)).symm

end SilvermanHelpers

section SilvermanMain

/-- **Silverman's discriminant height lower bound**: if `K / F` is an extension of number fields
of degree `d = [K : F] ≥ 2` generated by `α : K` (`F⟮α⟯ = ⊤`), then
\[
  H(\alpha) \ge d^{-\frac{1}{2(d - 1)}}
    \mathrm{N}_{F/\mathbb{Q}}(\mathfrak{d}_{K/F})^{\frac{1}{2 [F:\mathbb{Q}] d (d - 1)}}.
\] -/
theorem silverman_absMulHeight₁_ge
    {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {α : K} (hα : F⟮α⟯ = ⊤) (hd : 2 ≤ Module.finrank F K) :
    (Module.finrank F K : ℝ) ^ (-(1 : ℝ) / (2 * ((Module.finrank F K - 1 : ℕ) : ℝ))) *
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ^
        ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F K : ℝ) *
          ((Module.finrank F K - 1 : ℕ) : ℝ))) ≤
      absMulHeight₁ α := by
  classical
  let d : ℕ := Module.finrank F K
  let m : ℕ := Module.finrank ℚ F
  have hm_pos : 0 < m := Module.finrank_pos
  have hd_pos : 0 < d := by omega
  have hd1_pos : 0 < d - 1 := by omega
  obtain ⟨ω₁, ω₀, hω₀_mem, hα_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) α
  have hω₀_ne : ω₀ ≠ 0 := nonZeroDivisors.ne_zero hω₀_mem
  have hω₀K_ne : (ω₀ : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hω₀_ne
  let zInt : Fin d → 𝓞 K := fun j ↦ ω₀ ^ (d - 1 - (j : ℕ)) * ω₁ ^ (j : ℕ)
  let z : Fin d → K := fun j ↦ (zInt j : K)
  let 𝔄 : Ideal (𝓞 K) := Ideal.span (Set.range zInt)
  have hz_eq : ∀ j : Fin d, z j = (ω₀ : K) ^ (d - 1) * α ^ (j : ℕ) := fun j ↦ by
    have hj : (d - 1 - (j : ℕ)) + (j : ℕ) = d - 1 := by have := j.isLt; omega
    have hω₁ : (ω₁ : K) = (ω₀ : K) * α := by
      rw [← hα_eq, mul_div_cancel₀ _ hω₀K_ne]
    simp only [z, zInt, map_mul, map_pow, NumberField.RingOfIntegers.coe_eq_algebraMap, hω₁,
      mul_pow, ← mul_assoc, ← pow_add, hj]
  have hz0_ne : zInt ⟨0, hd_pos⟩ ≠ 0 := by
    simp only [zInt, Nat.sub_zero, pow_zero, mul_one]
    exact pow_ne_zero _ hω₀_ne
  have h𝔄_ne : 𝔄 ≠ ⊥ := by
    rw [ne_eq, Ideal.span_eq_bot]; push Not
    exact ⟨zInt ⟨0, hd_pos⟩, Set.mem_range_self _, hz0_ne⟩
  have h𝔄_pos : 0 < Ideal.absNorm 𝔄 := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff]
    exact h𝔄_ne
  -- `z` is an `F`-basis of `K`, so `Algebra.discr F z ≠ 0`.
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  let pb : PowerBasis F K := PowerBasis.ofAdjoinSimpleEqTop hα_int hα
  have hpb_dim : pb.dim = d := by rw [← pb.finrank]
  let b₀ : Basis (Fin d) F K := pb.basis.reindex (finCongr hpb_dim)
  have hb₀_apply : ∀ j : Fin d, b₀ j = α ^ (j : ℕ) := fun j ↦ by
    simp [b₀, pb]
  let c : K := (ω₀ : K) ^ (d - 1)
  have hc_ne : c ≠ 0 := pow_ne_zero _ hω₀K_ne
  have hz_li : LinearIndependent F z := by
    have hpow_li : LinearIndependent F (fun j : Fin d ↦ α ^ (j : ℕ)) := by
      simpa only [← funext hb₀_apply] using b₀.linearIndependent
    rw [Fintype.linearIndependent_iff] at hpow_li ⊢
    intro g hg i
    have hg' : c * ∑ j : Fin d, g j • α ^ (j : ℕ) = 0 := by
      rw [Finset.mul_sum, ← hg]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hz_eq j, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
        mul_comm c (algebraMap F K (g j)), mul_assoc]
    have hg0 : ∑ j : Fin d, g j • α ^ (j : ℕ) = 0 := (mul_eq_zero.mp hg').resolve_left hc_ne
    exact hpow_li g hg0 i
  let bz : Basis (Fin d) F K :=
    basisOfLinearIndependentOfCardEqFinrank' z hz_li (Fintype.card_fin d)
  have hbz_coe : ⇑bz = z :=
    coe_basisOfLinearIndependentOfCardEqFinrank' z hz_li (Fintype.card_fin d)
  have hdiscr_ne : Algebra.discr F z ≠ 0 := by
    rw [← hbz_coe]
    exact Algebra.discr_not_zero_of_basis F bz
  -- Divisibility in `𝓞 F`: `relDiscr (𝓞 F) (𝓞 K) * relNorm (𝓞 F) 𝔄 ^ 2 ∣ span {a}`.
  let E := AlgebraicClosure F
  have hE_splits : ∀ x : K, ((minpoly F x).map (algebraMap F E)).Splits := fun x ↦
    IsAlgClosed.splits _
  have hcard_E : Fintype.card (K →ₐ[F] E) = d := AlgHom.card F K E
  let eE : Fin d ≃ (K →ₐ[F] E) := (Fintype.equivFinOfCardEq hcard_E).symm
  have hz_mem : ∀ j : Fin d, z j ∈ (𝔄 : FractionalIdeal (𝓞 K)⁰ K) := fun j ↦
    (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨zInt j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
  obtain ⟨a, ha_eq, _, ha_dvd⟩ :=
    NumberField.exists_mem_ringOfIntegers_discr_eq_det_embeddingsMatrixReindex_sq
      hE_splits 𝔄 z eE hz_mem
  have ha_ne : a ≠ 0 := fun h ↦ hdiscr_ne (by rw [← ha_eq, h, map_zero])
  have hnorm_le :
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) * (Ideal.absNorm 𝔄 : ℝ) ^ 2 ≤
        (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
    have hdvd_nat := map_dvd Ideal.absNorm ha_dvd
    rw [map_mul, map_pow, Ideal.absNorm_relNorm] at hdvd_nat
    have hspan_pos : 0 < Ideal.absNorm (Ideal.span {a}) := by
      rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact ha_ne
    exact_mod_cast Nat.le_of_dvd hspan_pos hdvd_nat
  -- Height computation for `z`: `mulHeight z = absMulHeight₁ α ^ (m * d * (d - 1))`.
  have hpow_range :
      Height.mulHeight (fun j : Fin d ↦ α ^ (j : ℕ)) = Height.mulHeight₁ α ^ (d - 1) := by
    let eFin : Fin d ≃ Fin ((d - 1) + 1) := finCongr (by omega)
    have hcomp : (fun j : Fin ((d - 1) + 1) ↦ α ^ (j : ℕ)) ∘ eFin =
        fun j : Fin d ↦ α ^ (j : ℕ) := by
      ext j; simp [eFin]
    rw [← hcomp, Height.mulHeight_comp_equiv eFin, Height.mulHeight_pow_range α (d - 1)]
  have hz_height : Height.mulHeight z = absMulHeight₁ α ^ (m * d * (d - 1)) := by
    have hz_smul : z = c • (fun j : Fin d ↦ α ^ (j : ℕ)) := by
      ext j; simpa [Algebra.smul_def, c] using hz_eq j
    have hmul1 : Height.mulHeight₁ α = absMulHeight₁ α ^ (m * d) := by
      rw [NumberField.absMulHeight₁_eq_rpow, ← Module.finrank_mul_finrank ℚ F K,
        Real.rpow_inv_natCast_pow (Height.mulHeight₁_nonneg α)
          (Nat.mul_pos hm_pos hd_pos).ne']
    rw [hz_smul, Height.mulHeight_smul_eq_mulHeight _ hc_ne, hpow_range, hmul1, ← pow_mul]
  have hprod_z :
      (∏ v : InfinitePlace K, (⨆ j, v (z j)) ^ v.mult) ^ 2 =
        absMulHeight₁ α ^ (2 * m * d * (d - 1)) * (Ideal.absNorm 𝔄 : ℝ) ^ 2 := by
    have hmul := NumberField.mulHeight_mul_absNorm_span_range zInt
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hmul
    rw [← hsq, mul_pow, show (fun j : Fin d ↦ (zInt j : K)) = z from rfl, hz_height, ← pow_mul]
    congr 1
    congr 1
    ring
  -- Combine the norm divisibility, Hadamard fiber bound, and height formula.
  have hcombined :
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) * (Ideal.absNorm 𝔄 : ℝ) ^ 2 ≤
        (d : ℝ) ^ (m * d) * (absMulHeight₁ α ^ (2 * m * d * (d - 1)) * (Ideal.absNorm 𝔄 : ℝ) ^ 2) :=
    hnorm_le.trans ((prod_ringHom_norm_discr_eq ha_eq).symm.trans_le
      ((prod_ringHom_discr_le_prod_iSup_sq z).trans_eq (by rw [hprod_z])))
  have h𝔄_sq_pos : (0 : ℝ) < (Ideal.absNorm 𝔄 : ℝ) ^ 2 := by positivity
  have hcore :
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ≤
        (d : ℝ) ^ (m * d) * absMulHeight₁ α ^ (2 * m * d * (d - 1)) := by
    have hmul_le :
        (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) * (Ideal.absNorm 𝔄 : ℝ) ^ 2 ≤
          ((d : ℝ) ^ (m * d) * absMulHeight₁ α ^ (2 * m * d * (d - 1))) *
            (Ideal.absNorm 𝔄 : ℝ) ^ 2 := by
      linarith [hcombined]
    exact le_of_mul_le_mul_right hmul_le h𝔄_sq_pos
  have hd_pow_pos : (0 : ℝ) < (d : ℝ) ^ (m * d) := by positivity
  have hdiv :
      (d : ℝ) ^ (-(m * d : ℝ)) * (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ≤
        absMulHeight₁ α ^ (2 * m * d * (d - 1)) := by
    have h1 : (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) / (d : ℝ) ^ (m * d) ≤
        absMulHeight₁ α ^ (2 * m * d * (d - 1)) :=
      (div_le_iff₀ hd_pow_pos).mpr (by rw [mul_comm]; exact hcore)
    rwa [div_eq_mul_inv, mul_comm, ← Real.rpow_natCast (d : ℝ) (m * d),
      ← Real.rpow_neg (Nat.cast_nonneg d), Nat.cast_mul] at h1
  let N : ℕ := 2 * m * d * (d - 1)
  have hN_pos : 0 < N := by positivity
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
  have hH_nonneg : 0 ≤ absMulHeight₁ α := zero_le_one.trans (one_le_absMulHeight₁ α)
  rw [← Real.rpow_natCast (absMulHeight₁ α) N, ← Real.rpow_mul hH_nonneg,
    mul_inv_cancel₀ hN_real, Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg d)] at hrpow
  refine le_trans ?_ hrpow
  have hexp1 : -(m * d : ℝ) * (N : ℝ)⁻¹ = -(1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hd1R : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1_pos.ne'
    simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hdR, hmR, hd1R]
  have hexp2 : (N : ℝ)⁻¹ =
      (1 : ℝ) / (2 * (m : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
    simp only [N, Nat.cast_mul, Nat.cast_ofNat, one_div]
  rw [hexp1, hexp2]

/-- Variant of `NumberField.silverman_absMulHeight₁_ge` assuming `α ∉ (algebraMap F K).range`
instead of `2 ≤ Module.finrank F K`. -/
theorem silverman_absMulHeight₁_ge_of_notMem_range
    {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {α : K} (hα : F⟮α⟯ = ⊤) (hnot : α ∉ (algebraMap F K).range) :
    (Module.finrank F K : ℝ) ^ (-(1 : ℝ) / (2 * ((Module.finrank F K - 1 : ℕ) : ℝ))) *
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ^
        ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F K : ℝ) *
          ((Module.finrank F K - 1 : ℕ) : ℝ))) ≤
      absMulHeight₁ α := by
  have hd_ne : Module.finrank F K ≠ 1 := by
    intro h1
    have hbot : (⊥ : IntermediateField F K) = ⊤ :=
      IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr h1
    have hmem : α ∈ (⊥ : IntermediateField F K) := hbot ▸ IntermediateField.mem_top
    exact hnot (IntermediateField.mem_bot.mp hmem)
  have hd_pos : 0 < Module.finrank F K := Module.finrank_pos
  exact silverman_absMulHeight₁_ge hα (by omega)

/-- `IntermediateField` form of `NumberField.silverman_absMulHeight₁_ge` for `F : IntermediateField
ℚ Ω` with `[FiniteDimensional ℚ F]`, algebraic `α : Ω`, and `α ∉ F`. -/
theorem silverman_absMulHeight₁_ge_adjoin
    {Ω : Type*} [Field Ω] [CharZero Ω] (F : IntermediateField ℚ Ω) [FiniteDimensional ℚ F]
    {α : Ω} (hα : IsAlgebraic ℚ α) (hnot : α ∉ F) :
    let _ : NumberField F := {}
    let _ : NumberField ↥F⟮α⟯ :=
      let _ : FiniteDimensional F ↥F⟮α⟯ :=
        IntermediateField.adjoin.finiteDimensional (hα.isIntegral.tower_top (A := F))
      NumberField.of_module_finite F ↥F⟮α⟯
    (Module.finrank F ↥F⟮α⟯ : ℝ) ^
        (-(1 : ℝ) / (2 * ((Module.finrank F ↥F⟮α⟯ - 1 : ℕ) : ℝ))) *
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 ↥F⟮α⟯)) : ℝ) ^
        ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F ↥F⟮α⟯ : ℝ) *
          ((Module.finrank F ↥F⟮α⟯ - 1 : ℕ) : ℝ))) ≤
      absMulHeight₁ α := by
  let _ : NumberField F := {}
  let _ : FiniteDimensional F ↥F⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional (hα.isIntegral.tower_top (A := F))
  let _ : NumberField ↥F⟮α⟯ := NumberField.of_module_finite F ↥F⟮α⟯
  let γ : F⟮α⟯ := IntermediateField.AdjoinSimple.gen F α
  have hγ_top : F⟮γ⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_mem : (x : Ω) ∈ (F⟮γ⟯).map F⟮α⟯.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      change (x : Ω) ∈ F⟮(γ : Ω)⟯
      have hγ_coe : (γ : Ω) = α := rfl
      rw [hγ_coe]
      exact x.property
    obtain ⟨y, hy, hyx⟩ := hx_mem
    rwa [Subtype.ext hyx] at hy
  have hγ_not : γ ∉ (algebraMap F ↥F⟮α⟯).range := by
    rintro ⟨c, hc⟩
    have hc' : (c : Ω) = α := by
      simpa [γ] using congrArg Subtype.val hc
    exact hnot (hc' ▸ c.property)
  have hH : absMulHeight₁ γ = absMulHeight₁ α := by
    simpa [γ] using (NumberField.absMulHeight₁_map (F⟮α⟯.val : ↥F⟮α⟯ →+* Ω) γ).symm
  rw [← hH]
  exact silverman_absMulHeight₁_ge_of_notMem_range hγ_top hγ_not

private lemma nat_le_four_pow_sub_one {d : ℕ} (hd : 2 ≤ d) : d ≤ 4 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    calc k + 1 ≤ 4 * k := by omega
      _ ≤ 4 * 4 ^ (k - 1) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ ((k - 1) + 1) := by rw [← pow_succ']
      _ = 4 ^ (k + 1 - 1) := by congr 1; omega

/-- **Simplified Silverman discriminant height lower bound**: for any finite extension `K / F` of
number fields (including `[K : F] = 1`) and primitive generator `α : K` (`F⟮α⟯ = ⊤`),
\[
  H(\alpha) \ge \frac{1}{2}
    \mathrm{N}_{F/\mathbb{Q}}(\mathfrak{d}_{K/F})^{\frac{1}{2 [F:\mathbb{Q}] [K:F]^2}}.
\] -/
theorem half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁
    {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {α : K} (hα : F⟮α⟯ = ⊤) :
    (1 / 2 : ℝ) *
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ^
        ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F K : ℝ) ^ 2)) ≤
      absMulHeight₁ α := by
  let d := Module.finrank F K
  let m := Module.finrank ℚ F
  have hd_pos : 0 < d := Module.finrank_pos
  have hm_pos : 0 < m := Module.finrank_pos
  by_cases hd1 : d = 1
  · have hrel_one : Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) = 1 :=
      absNorm_relDiscr_eq_one_of_finrank_eq_one hd1
    rw [hrel_one, Nat.cast_one, Real.one_rpow, mul_one]
    exact le_trans (by norm_num) (one_le_absMulHeight₁ α)
  · have hd2 : 2 ≤ d := by omega
    have hsil := silverman_absMulHeight₁_ge hα hd2
    have hfour : (d : ℝ) ≤ (4 : ℝ) ^ (d - 1 : ℕ) := by exact_mod_cast nat_le_four_pow_sub_one hd2
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
      have : 0 < d - 1 := by omega
      exact Nat.cast_pos.mpr this
    have hhalf_le :
        (1 / 2 : ℝ) ≤ (d : ℝ) ^ (-(1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) := by
      have hexp_neg : -(1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hfour hexp_neg
      refine le_trans (le_of_eq ?_) hrpow
      rw [← Real.rpow_natCast (4 : ℝ) (d - 1), ← Real.rpow_mul (by norm_num)]
      have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [show ((d - 1 : ℕ) : ℝ) * (-(1 : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) = -(1 / 2 : ℝ) by
        field_simp [hd1_pos.ne']]
      rw [h4_eq, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hD_ge : (1 : ℝ) ≤ (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) := by
      exact_mod_cast NumberField.one_le_absNorm_relDiscr F K
    have hexp_le :
        (1 : ℝ) / (2 * (m : ℝ) * (d : ℝ) ^ 2) ≤
          (1 : ℝ) / (2 * (m : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ)) := by
      have hd1_le_d : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.sub_le d 1
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc 2 * (m : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ)
          ≤ 2 * (m : ℝ) * (d : ℝ) * (d : ℝ) := by gcongr
        _ = 2 * (m : ℝ) * (d : ℝ) ^ 2 := by ring
    have hD_le :
        (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ^
            ((1 : ℝ) / (2 * (m : ℝ) * (d : ℝ) ^ 2)) ≤
          (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ^
            ((1 : ℝ) / (2 * (m : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hD_ge hexp_le
    exact (mul_le_mul hhalf_le hD_le (by positivity) (by positivity)).trans hsil

/-- `IntermediateField` form of `NumberField.half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁` for
`F : IntermediateField ℚ Ω` with `[FiniteDimensional ℚ F]` and algebraic `α : Ω`. -/
theorem half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁_adjoin
    {Ω : Type*} [Field Ω] [CharZero Ω] (F : IntermediateField ℚ Ω) [FiniteDimensional ℚ F]
    {α : Ω} (hα : IsAlgebraic ℚ α) :
    let _ : NumberField F := {}
    let _ : NumberField ↥F⟮α⟯ :=
      let _ : FiniteDimensional F ↥F⟮α⟯ :=
        IntermediateField.adjoin.finiteDimensional (hα.isIntegral.tower_top (A := F))
      NumberField.of_module_finite F ↥F⟮α⟯
    (1 / 2 : ℝ) *
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 ↥F⟮α⟯)) : ℝ) ^
        ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F ↥F⟮α⟯ : ℝ) ^ 2)) ≤
      absMulHeight₁ α := by
  let _ : NumberField F := {}
  let _ : FiniteDimensional F ↥F⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional (hα.isIntegral.tower_top (A := F))
  let _ : NumberField ↥F⟮α⟯ := NumberField.of_module_finite F ↥F⟮α⟯
  let γ : F⟮α⟯ := IntermediateField.AdjoinSimple.gen F α
  have hγ_top : F⟮γ⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_mem : (x : Ω) ∈ (F⟮γ⟯).map F⟮α⟯.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      change (x : Ω) ∈ F⟮(γ : Ω)⟯
      have hγ_coe : (γ : Ω) = α := rfl
      rw [hγ_coe]
      exact x.property
    obtain ⟨y, hy, hyx⟩ := hx_mem
    rwa [Subtype.ext hyx] at hy
  have hH : absMulHeight₁ γ = absMulHeight₁ α := by
    simpa [γ] using (NumberField.absMulHeight₁_map (F⟮α⟯.val : ↥F⟮α⟯ →+* Ω) γ).symm
  rw [← hH]
  exact half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁ hγ_top

end SilvermanMain

section Witnesses

/-- Explicit `[Nontrivial]` witness on $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$
over $\mathbb{Q}$:
1. $[\mathbb{Q}(i) : \mathbb{Q}] = 2$ and
   $\mathrm{N}_{\mathbb{Q}/\mathbb{Q}}(\mathfrak{d}_{\mathbb{Q}(i)/\mathbb{Q}}) = 4 \ne 0$.
2. For a primitive fourth root of unity $i = \zeta_4$, `silverman_absMulHeight₁_ge` holds with
   exact equality $1 = 1 = H(i)$. -/
theorem silverman_cyclotomicField_four_witness :
    let K := CyclotomicField 4 ℚ
    ∃ ζ : K,
      IsPrimitiveRoot ζ 4 ∧
      ℚ⟮ζ⟯ = ⊤ ∧
      Module.finrank ℚ K = 2 ∧
      Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) = 4 ∧
      (Module.finrank ℚ K : ℝ) ^ (-(1 : ℝ) / (2 * ((Module.finrank ℚ K - 1 : ℕ) : ℝ))) *
          (Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) : ℝ) ^
            ((1 : ℝ) / (2 * (Module.finrank ℚ ℚ : ℝ) * (Module.finrank ℚ K : ℝ) *
              ((Module.finrank ℚ K - 1 : ℕ) : ℝ))) = 1 ∧
      absMulHeight₁ ζ = 1 := by
  intro K
  have : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ : K := IsCyclotomicExtension.zeta 4 ℚ K
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hdeg : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.finrank K
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by norm_num))]
    decide
  have hdiscr_nat : Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) = 4 := by
    rw [TauCeti.relDiscr_def, Ideal.absNorm_relNorm,
      TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
      NumberField.absNorm_differentIdeal K (𝓞 K),
      NumberField.WorkedExamples.natAbs_discr_cyclotomicField_four]
  have hζ_top : ℚ⟮ζ⟯ = ⊤ :=
    (IntermediateField.eq_adjoin_of_eq_algebra_adjoin ℚ _ ⊤
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ).symm).symm
  have hH_ζ : absMulHeight₁ ζ = 1 := by
    have hpow : ζ ^ 4 = 1 := hζ.pow_eq_one
    have h4 : (absMulHeight₁ ζ) ^ 4 = 1 := by
      rw [← NumberField.absMulHeight₁_pow, hpow, NumberField.absMulHeight₁_one]
    exact (pow_eq_one_iff_of_nonneg (zero_le_one.trans (one_le_absMulHeight₁ ζ))
      (by norm_num)).mp h4
  have hlhs_eq :
      (Module.finrank ℚ K : ℝ) ^ (-(1 : ℝ) / (2 * ((Module.finrank ℚ K - 1 : ℕ) : ℝ))) *
          (Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) : ℝ) ^
            ((1 : ℝ) / (2 * (Module.finrank ℚ ℚ : ℝ) * (Module.finrank ℚ K : ℝ) *
              ((Module.finrank ℚ K - 1 : ℕ) : ℝ))) = 1 := by
    rw [hdeg, hdiscr_nat, Module.finrank_self]
    norm_num
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  exact ⟨ζ, hζ, hζ_top, hdeg, hdiscr_nat, hlhs_eq, hH_ζ⟩

end Witnesses

end NumberField
