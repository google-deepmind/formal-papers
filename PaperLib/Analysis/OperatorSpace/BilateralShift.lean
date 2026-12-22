/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.Star
public import TauCeti.Analysis.Normed.Lp.Reindex

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.CStarAlgebra.Representation.HilbertSum
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.InnerProductSpace.StarHom
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Infinite-Multiplicity Representations on $\ell^2(\mathbb{N})$ and the Bilateral Shift

Constructions of faithful Calkin-injective representations of separable unital
$C^*$-algebras on $\ell^2(\mathbb{N})$ and the unitary bilateral shift on $\ell^2(\mathbb{Z})$ and
$\ell^2(\mathbb{N})$:

1. **Infinite-multiplicity amplification on $\ell^2(\mathbb{N})$**: `CStarAlgebra.Ell2`,
   `CStarAlgebra.exists_faithful_rep_ell2_disjoint_compact`, and
   `CStarAlgebra.exists_faithful_rep_ell2_calkin_injective`, realizing every separable nontrivial
   unital $C^*$-algebra faithfully on $\ell^2(\mathbb{N})$ with trivial intersection with the
   compact operators.
2. **Bilateral shift on $\ell^2(\mathbb{Z})$ and $\ell^2(\mathbb{N})$**:
   `bilateralShiftEquiv`, `bilateralShift`, `spectrum_bilateralShift`,
   `bilateralShiftStarAlgEquiv`, `eq_zero_of_commute_bilateralShift_of_isCompactOperator`,
   `eq_zero_of_mem_adjoin_bilateralShift_of_isCompactOperator`, `bilateralShiftEll2`,
   `bilateralShiftEll2StarAlgEquiv`, and
   `eq_zero_of_mem_adjoin_bilateralShiftEll2_of_isCompactOperator`.

## Main declarations

- `CStarAlgebra.Ell2`, `CStarAlgebra.exists_faithful_rep_ell2_disjoint_compact`,
  `CStarAlgebra.exists_faithful_rep_ell2_calkin_injective`.
- `ContinuousLinearMap.bilateralShiftEquiv`,
  `ContinuousLinearMap.bilateralShift`, `ContinuousLinearMap.spectrum_bilateralShift`,
  `ContinuousLinearMap.bilateralShiftStarAlgEquiv`,
  `ContinuousLinearMap.eq_zero_of_commute_bilateralShift_of_isCompactOperator`,
  `ContinuousLinearMap.eq_zero_of_mem_adjoin_bilateralShift_of_isCompactOperator`.
- `ContinuousLinearMap.bilateralShiftEll2`,
  `ContinuousLinearMap.bilateralShiftEll2StarAlgEquiv`,
  `ContinuousLinearMap.eq_zero_of_mem_adjoin_bilateralShiftEll2_of_isCompactOperator`.

## Source correspondence

- Infinite-multiplicity Calkin-faithful representations on $\ell^2(\mathbb{N})$ and the bilateral
  shift on $\ell^2(\mathbb{Z})$ and $\ell^2(\mathbb{N})$ supporting operator-space and
  lifting-theoretic applications in `PaperLib.Analysis.OperatorSpace`.

## References

* Douglas Farenick, Chi-Kwong Li, Sushil Singla, *Geometry of essential matrix ranges and the
  Smith–Ward problem for operator systems*, arXiv:2510.08322 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace

universe u

/-! ### Section 1: Infinite-Multiplicity Amplification on $\ell^2(\mathbb{N})$ -/

namespace CStarAlgebra

/-- The canonical separable infinite-dimensional complex Hilbert space $\ell^2(\mathbb{N})$. -/
abbrev Ell2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

section Amplification

private lemma norm_ampliation_not_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    (hK : IsCompactOperator ⇑(lp.ampliation ℕ 2 T)) : T = 0 := by
  by_contra hT
  have hne : ∃ v : H, T v ≠ 0 := by
    by_contra hall; push Not at hall; exact hT (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hne
  have hpos : 0 < ‖T v‖ := norm_pos_iff.mpr hv
  let ξ : ℕ → lp (fun _ : ℕ ↦ H) 2 := fun k ↦ lp.single 2 k v
  have hbdd : ∀ k : ℕ, ‖ξ k‖ ≤ ‖v‖ := fun k ↦ by
    dsimp only [ξ]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  obtain ⟨m, n, hmn, hlt⟩ := hK.exists_dist_lt_of_norm_le hbdd hpos
  change dist (lp.ampliation ℕ 2 T (ξ m)) (lp.ampliation ℕ 2 T (ξ n)) < ‖T v‖ at hlt
  have hdist : ‖T v‖ ≤ dist (lp.ampliation ℕ 2 T (ξ m)) (lp.ampliation ℕ 2 T (ξ n)) := by
    rw [dist_eq_norm, lp.ampliation_single, lp.ampliation_single]
    have hcoord : (lp.single (E := fun _ : ℕ ↦ H) 2 m (T v) -
        lp.single (E := fun _ : ℕ ↦ H) 2 n (T v)) m = T v := by
      rw [FunLike.coe_sub, Pi.sub_apply, lp.single_apply, lp.single_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hmn.ne, sub_zero]
    calc ‖T v‖
        = ‖(lp.single (E := fun _ : ℕ ↦ H) 2 m (T v) -
            lp.single (E := fun _ : ℕ ↦ H) 2 n (T v)) m‖ := by rw [hcoord]
      _ ≤ ‖lp.single (E := fun _ : ℕ ↦ H) 2 m (T v) -
            lp.single (E := fun _ : ℕ ↦ H) 2 n (T v)‖ :=
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (lp.single (E := fun _ : ℕ ↦ H) 2 m (T v) -
              lp.single (E := fun _ : ℕ ↦ H) 2 n (T v)) m
  linarith

private lemma not_finiteDimensional_lp_nat_of_nontrivial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ H) 2) := by
  intro hfin
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let emb : (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
    Finsupp.linearCombination ℂ (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ H) 2 k v)
  have hinj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro f hf; ext k
    have hk := congrArg (fun x : lp (fun _ : ℕ ↦ H) 2 ↦ x k) hf
    have heval : emb f k = f k • v := by
      dsimp only [emb]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, FunLike.coe_sum, Finset.sum_apply]
      by_cases hkf : k ∈ f.support
      · rw [Finset.sum_eq_single k]
        · simp [lp.single_apply]
        · intro j _ hjk; simp [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hjk)]
        · intro h; exact False.elim (h hkf)
      · rw [Finsupp.notMem_support_iff.mp hkf, zero_smul]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : k ≠ j := fun h ↦ hkf (h ▸ hj)
        simp [lp.single_apply, Pi.single_eq_of_ne hjk]
    rw [heval, FunLike.coe_zero, Pi.zero_apply, smul_eq_zero] at hk
    exact hk.resolve_right hv
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := Module.Finite.of_injective emb hinj
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

/-- **Infinite-multiplicity faithful representation on $\ell^2(\mathbb{N})$ disjoint from the
compact operators**: every separable nontrivial unital $C^*$-algebra `A` admits an isometric
(hence injective) unital $*$-representation `π : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2)` such that
`π a` is compact only when `a = 0`. -/
theorem exists_faithful_rep_ell2_disjoint_compact {A : Type u} [CStarAlgebra A]
    [SeparableSpace A] [Nontrivial A] :
    ∃ π : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2),
      Isometry π ∧ Function.Injective π ∧ ∀ a : A, IsCompactOperator ⇑(π a) → a = 0 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let seq : ℕ → A := TopologicalSpace.denseSeq A
  have hseq : DenseRange seq := TopologicalSpace.denseRange_denseSeq A
  have hpick : ∀ n : ℕ, ∃ φ ∈ extremePoints ℝ (TauCeti.stateSpace A),
      φ (star (seq n) * seq n) = (‖seq n‖ ^ 2 : ℂ) := fun n ↦
    TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self (seq n)
  choose φ hφ_ext hφ_val using hpick
  let ω : ℕ → (A →ₚ[ℂ] ℂ) := fun n ↦ TauCeti.stateToPositiveLinearMap (φ n) (hφ_ext n).1
  have hω1 : ∀ n : ℕ, ω n 1 = 1 := fun n ↦ TauCeti.map_one_of_mem_stateSpace (hφ_ext n).1
  let H₀ : Type u := lp (fun n : ℕ ↦ (ω n).GNS) 2
  have _ : ∀ n : ℕ, SeparableSpace (ω n).GNS := fun n ↦
    (ω n).denseRange_toGNS.separableSpace (ω n).toGNS.continuous
  have _ : SeparableSpace H₀ := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have _ : Nontrivial H₀ := by
    refine ⟨⟨lp.single 2 0 (ω 0).gnsVector, 0, fun h0 ↦ ?_⟩⟩
    have hvec : (ω 0).gnsVector = 0 := by
      simpa using congrArg (fun x : lp (fun n : ℕ ↦ (ω n).GNS) 2 ↦ x 0) h0
    have hnorm := (ω 0).norm_gnsVector (hω1 0)
    rw [hvec, norm_zero] at hnorm; exact zero_ne_one hnorm
  let π₀NonUnital : A →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀) :=
    NonUnitalStarAlgHom.hilbertSum fun n ↦ (ω n).gnsStarAlgHom.toNonUnitalStarAlgHom
  let π₀ : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀) :=
    { toFun := π₀NonUnital
      map_zero' := map_zero π₀NonUnital
      map_add' := map_add π₀NonUnital
      map_mul' := map_mul π₀NonUnital
      map_star' := map_star π₀NonUnital
      map_one' := by
        ext ξ n
        have h1 : (ω n).gnsStarAlgHom.toNonUnitalStarAlgHom 1 = 1 := map_one (ω n).gnsStarAlgHom
        exact (NonUnitalStarAlgHom.hilbertSum_apply_apply _ 1 ξ n).trans (by rw [h1]; rfl)
      commutes' := fun c ↦ by
        ext ξ n
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
        change c • (π₀NonUnital 1 ξ) n = c • ξ n
        have h1 : (ω n).gnsStarAlgHom.toNonUnitalStarAlgHom 1 = 1 := map_one (ω n).gnsStarAlgHom
        rw [NonUnitalStarAlgHom.hilbertSum_apply_apply, h1]; rfl }
  have hnorm_seq : ∀ n : ℕ, ‖π₀ (seq n)‖ = ‖seq n‖ := fun n ↦ by
    refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le π₀ (seq n)) ?_
    have hvec_norm : ‖(ω n).gnsVector‖ = 1 := (ω n).norm_gnsVector (hω1 n)
    have hsq : ‖seq n‖ ^ 2 = ‖(ω n).gnsStarAlgHom (seq n) (ω n).gnsVector‖ ^ 2 := by
      rw [StarHomClass.norm_sq_apply_eq_re_inner_star_mul]
      have hinner : ⟪(ω n).gnsVector,
          (ω n).gnsStarAlgHom (star (seq n) * seq n) (ω n).gnsVector⟫_ℂ =
          ω n (star (seq n) * seq n) := by simp [PositiveLinearMap.gnsStarAlgHom]
      rw [hinner]; change ‖seq n‖ ^ 2 = (φ n (star (seq n) * seq n)).re; rw [hφ_val n]; norm_cast
    have hle1 : ‖(ω n).gnsStarAlgHom (seq n) (ω n).gnsVector‖ ≤
        ‖(ω n).gnsStarAlgHom (seq n)‖ := by
      simpa [hvec_norm] using ((ω n).gnsStarAlgHom (seq n)).le_opNorm (ω n).gnsVector
    have hle2 : ‖(ω n).gnsStarAlgHom (seq n)‖ ≤ ‖π₀ (seq n)‖ := by
      change ‖(ω n).gnsStarAlgHom (seq n)‖ ≤ ‖π₀NonUnital (seq n)‖
      rw [NonUnitalStarAlgHom.norm_hilbertSum_apply]
      exact le_ciSup (f := fun k ↦ ‖(ω k).gnsStarAlgHom.toNonUnitalStarAlgHom (seq n)‖)
        ⟨‖seq n‖, Set.forall_mem_range.2 fun k ↦ NonUnitalStarAlgHom.norm_apply_le _ _⟩ n
    have hge : ‖seq n‖ ≤ ‖(ω n).gnsStarAlgHom (seq n) (ω n).gnsVector‖ := by
      nlinarith [norm_nonneg (seq n), norm_nonneg ((ω n).gnsStarAlgHom (seq n) (ω n).gnsVector)]
    exact hge.trans (hle1.trans hle2)
  have hnorm_π₀ : ∀ a : A, ‖π₀ a‖ = ‖a‖ :=
    fun a ↦ congrFun (hseq.equalizer
      (continuous_norm.comp (map_continuous π₀)) continuous_norm (funext hnorm_seq)) a
  let H₁ : Type u := lp (fun _ : ℕ ↦ H₀) 2
  have _ : SeparableSpace H₁ := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hinf_H₁ : ¬ FiniteDimensional ℂ H₁ := not_finiteDimensional_lp_nat_of_nontrivial
  let π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁) := (lp.ampliationStarAlgHom ℕ ℂ H₀).comp π₀
  obtain ⟨U⟩ := (TauCeti.nonempty_linearIsometryEquiv_lp_nat_iff (𝕜 := ℂ) (E := H₁)).2
    ⟨inferInstance, hinf_H₁⟩
  let π : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2) := U.conjStarAlgEquiv.toStarAlgHom.comp π₁
  have hisom : Isometry π := by
    refine AddMonoidHomClass.isometry_of_norm π fun a ↦ ?_
    dsimp only [π, π₁]
    rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
      lp.ampliationStarAlgHom_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
      lp.norm_ampliation, hnorm_π₀]
  refine ⟨π, hisom, hisom.injective, fun a hK ↦ ?_⟩
  have hK₁ : IsCompactOperator ⇑(lp.ampliation ℕ 2 (π₀ a)) := by
    have hcomp := hK.conjStarAlgEquiv U.symm
    have heq : U.symm.conjStarAlgEquiv (π a) = lp.ampliation ℕ 2 (π₀ a) := by
      ext x
      simp only [π, π₁, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
        lp.ampliationStarAlgHom_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      simp
    rwa [heq] at hcomp
  have hπ₀_zero : π₀ a = 0 := norm_ampliation_not_compact hK₁
  exact norm_eq_zero.mp (by rw [← hnorm_π₀ a, hπ₀_zero, norm_zero])

/-- Corollary of `exists_faithful_rep_ell2_disjoint_compact`: every separable nontrivial unital
$C^*$-algebra `A` admits an isometric unital $*$-representation on `Ell2` whose composition with
the Calkin quotient homomorphism `calkinStarAlgHom Ell2` is injective. -/
theorem exists_faithful_rep_ell2_calkin_injective {A : Type u} [CStarAlgebra A]
    [SeparableSpace A] [Nontrivial A] :
    ∃ π : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2),
      Isometry π ∧ Function.Injective ((ContinuousLinearMap.calkinStarAlgHom Ell2).comp π) := by
  obtain ⟨π, hisom, -, hdisj⟩ := exists_faithful_rep_ell2_disjoint_compact (A := A)
  refine ⟨π, hisom, (injective_iff_map_eq_zero _).mpr fun a ha ↦ hdisj a ?_⟩
  rw [StarAlgHom.comp_apply, ContinuousLinearMap.calkinStarAlgHom_apply,
    ContinuousLinearMap.calkinMk_eq_zero_iff] at ha
  exact ha

end Amplification

end CStarAlgebra

/-! ### Section 2: Bilateral Shift on $\ell^2(\mathbb{Z})$ and $\ell^2(\mathbb{N})$ -/

namespace ContinuousLinearMap

section BilateralShift

/-- The unitary bilateral right-shift equivalence $S$ on $\ell^2(\mathbb{Z})$ acting by
$(S\psi)_n = \psi_{n - 1}$. -/
def bilateralShiftEquiv : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (Equiv.addRight (1 : ℤ))

/-- The unitary bilateral right-shift operator $S \in \mathcal{B}(\ell^2(\mathbb{Z}))$ acting by
$(S\psi)_n = \psi_{n - 1}$. -/
def bilateralShift : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  bilateralShiftEquiv.toLinearIsometry.toContinuousLinearMap

/-- Definitional formula for `ContinuousLinearMap.bilateralShift`. -/
theorem bilateralShift_def :
    bilateralShift = bilateralShiftEquiv.toLinearIsometry.toContinuousLinearMap := rfl

/-- Coordinate evaluation of the bilateral shift: `(bilateralShift ψ) n = ψ (n - 1)`. -/
@[simp, grind =] theorem bilateralShift_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    bilateralShift ψ n = ψ (n - 1) := by
  simp [bilateralShift_def, bilateralShiftEquiv, sub_eq_add_neg]

/-- Coordinate evaluation of the adjoint of `bilateralShift`:
`(star bilateralShift ψ) n = ψ (n + 1)`. -/
@[simp, grind =] theorem star_bilateralShift_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (star bilateralShift) ψ n = ψ (n + 1) := by
  have hadj : star bilateralShift =
      bilateralShiftEquiv.symm.toLinearIsometry.toContinuousLinearMap := by
    rw [star_eq_adjoint]
    refine ((eq_adjoint_iff _ _).2 fun ϕ χ ↦ ?_).symm
    simp only [bilateralShift_def, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [← inner_conj_symm, ← bilateralShiftEquiv.inner_map_eq_flip χ ϕ, inner_conj_symm]
  rw [hadj]
  simp [bilateralShiftEquiv]

/-- Left-unitary identity `star bilateralShift * bilateralShift = 1`. -/
@[simp] theorem star_mul_bilateralShift : star bilateralShift * bilateralShift = 1 := by
  ext ψ n; simp [mul_def]

/-- Right-unitary identity `bilateralShift * star bilateralShift = 1`. -/
@[simp] theorem bilateralShift_mul_star : bilateralShift * star bilateralShift = 1 := by
  ext ψ n; simp [mul_def]

/-- `bilateralShift` is unitary in `lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2`. -/
theorem bilateralShift_mem_unitary :
    bilateralShift ∈ unitary (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
  Unitary.mem_iff.mpr ⟨star_mul_bilateralShift, bilateralShift_mul_star⟩

/-- `bilateralShift` is normal. -/
instance isStarNormal_bilateralShift : IsStarNormal bilateralShift :=
  ⟨by rw [commute_iff_eq, star_mul_bilateralShift, bilateralShift_mul_star]⟩

/-- The complex spectrum of `bilateralShift` on $\ell^2(\mathbb{Z})$ is the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem spectrum_bilateralShift :
    spectrum ℂ bilateralShift = Metric.sphere (0 : ℂ) 1 := by
  have _ : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, fun h0 ↦
      one_ne_zero (α := ℂ) (by simpa using congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x 0) h0)⟩⟩
  have _ : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
    ⟨⟨1, 0, fun h10 ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : lp (fun _ : ℤ ↦ ℂ) 2)
      exact hv (by simpa using congrArg (fun op : _ →L[ℂ] _ ↦ op v) h10)⟩⟩
  refine Subset.antisymm (spectrum.subset_circle_of_unitary bilateralShift_mem_unitary) ?_
  intro ζ hζ
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  by_contra hnot
  rw [spectrum.notMem_iff] at hnot
  obtain ⟨U, hU⟩ := hnot
  let T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := algebraMap ℂ _ ζ - bilateralShift
  let R : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := (U⁻¹ : _)
  have hRT : R * T = 1 := by dsimp [R, T]; rw [← hU]; exact Units.inv_mul U
  have hζstar : ζ * star ζ = 1 := by simpa [hζ] using RCLike.mul_conj ζ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖R‖ ^ 2 + 1)
  have hNpos : 1 ≤ N := by
    have : (0 : ℝ) ≤ 2 * ‖R‖ ^ 2 := by positivity
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  have hNne : N ≠ 0 := by omega
  let f : ℤ → ℂ := fun k ↦ if 0 ≤ k ∧ k < (N : ℤ) then (star ζ) ^ k.natAbs else 0
  have hf_mem : Memℓp f 2 := by
    refine memℓp_gen ?_
    refine summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (N : ℤ)) fun k hk ↦ ?_
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    have hfk : f k = 0 := by
      dsimp only [f]; rw [ite_eq_right_iff]; rintro ⟨h0, hlt⟩; rcases hk with h | h <;> omega
    simp [hfk]
  let ψ : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨f, hf_mem⟩
  have hψ_norm_sq : ‖ψ‖ ^ 2 = (N : ℝ) := by
    have hsum : ∑' k : ℤ, ‖ψ k‖ ^ 2 = (N : ℝ) := by
      have htsum : ∑' k : ℤ, ‖ψ k‖ ^ 2 = ∑ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), ‖ψ k‖ ^ 2 := by
        refine tsum_eq_sum fun k hk ↦ ?_
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
        have hfk : ψ k = 0 := by
          change f k = 0; dsimp only [f]; rw [ite_eq_right_iff]
          rintro ⟨h0, hlt⟩; rcases hk with h | h <;> omega
        simp [hfk]
      rw [htsum]
      have h1 : ∀ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), ‖ψ k‖ ^ 2 = 1 := fun k hk ↦ by
        simp only [Finset.mem_Ico] at hk; change ‖f k‖ ^ 2 = 1; simp [f, hk.1, hk.2, norm_pow, hζ]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast,
        nsmul_eq_mul, mul_one]
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
    exact (by simpa [Real.rpow_two] using hlp : ‖ψ‖ ^ 2 = ∑' k : ℤ, ‖ψ k‖ ^ 2).trans hsum
  have hTψ_apply : ∀ k : ℤ, T ψ k =
      if k = 0 then ζ else if k = (N : ℤ) then -((star ζ) ^ (N - 1)) else 0 := fun k ↦ by
    have hTval : T ψ = ζ • ψ - bilateralShift ψ := by
      change (algebraMap ℂ _ ζ - bilateralShift) ψ = _
      rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self]
    rw [hTval, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      bilateralShift_apply]
    change ζ * f k - f (k - 1) = _
    by_cases hk0 : k = 0
    · subst hk0; simp [f, hNne]
    · by_cases hkN : k = (N : ℤ)
      · subst hkN
        have hnat : ((N : ℤ) - 1).natAbs = N - 1 := by omega
        simp [f, hNpos, hNne, hnat]
      · simp only [hk0, hkN, ↓reduceIte]
        by_cases hmid : 0 ≤ k ∧ k < (N : ℤ)
        · have hprev0 : 0 ≤ k - 1 := by omega
          have hprevN : k - 1 < (N : ℤ) := by omega
          have hnat : k.natAbs = (k - 1).natAbs + 1 := by omega
          simp only [f, hmid.1, hmid.2, hprev0, hprevN, and_self, ↓reduceIte, hnat, pow_succ',
            ← mul_assoc, hζstar, one_mul, sub_self]
        · have hprev : ¬ (0 ≤ k - 1 ∧ k - 1 < (N : ℤ)) := by omega
          dsimp only [f]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmid),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hprev), mul_zero, sub_zero]
  have hTψ_norm_sq : ‖T ψ‖ ^ 2 = 2 := by
    have htsum : ∑' k : ℤ, ‖T ψ k‖ ^ 2 = 2 := by
      have hfin : ∑' k : ℤ, ‖T ψ k‖ ^ 2 = ∑ k ∈ ({0, (N : ℤ)} : Finset ℤ), ‖T ψ k‖ ^ 2 := by
        refine tsum_eq_sum fun k hk ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hTψ_apply k, ite_eq_right_iff.mpr (fun h ↦ absurd h hk.1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk.2), norm_zero, zero_pow (by norm_num)]
      rw [hfin, Finset.sum_pair (by omega : (0 : ℤ) ≠ (N : ℤ)), hTψ_apply 0, hTψ_apply (N : ℤ)]
      simp [hζ, hNne]; norm_num
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (T ψ)
    exact (by simpa [Real.rpow_two] using hlp : ‖T ψ‖ ^ 2 = ∑' k : ℤ, ‖T ψ k‖ ^ 2).trans htsum
  have hbound : ‖ψ‖ ≤ ‖R‖ * ‖T ψ‖ := by
    have h1 : R (T ψ) = ψ := congrArg (fun op : _ →L[ℂ] _ ↦ op ψ) hRT
    calc ‖ψ‖ = ‖R (T ψ)‖ := by rw [h1]
      _ ≤ ‖R‖ * ‖T ψ‖ := R.le_opNorm (T ψ)
  have hsq_le : ‖ψ‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖T ψ‖ ^ 2 := by
    have h := mul_self_le_mul_self (norm_nonneg ψ) hbound; nlinarith
  rw [hψ_norm_sq, hTψ_norm_sq] at hsq_le; linarith

/-- Canonical unital $*$-isomorphism
$C(\mathbb{T}, \mathbb{C}) \simeq_{\star} C^*(S) \subseteq \mathcal{B}(\ell^2(\mathbb{Z}))$
sending the coordinate function $z \mapsto z$ on `Metric.sphere (0 : ℂ) 1` to `bilateralShift`. -/
def bilateralShiftStarAlgEquiv :
    C(Metric.sphere (0 : ℂ) 1, ℂ) ≃⋆ₐ[ℂ]
      (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure := by
  let e₁ : C(Metric.sphere (0 : ℂ) 1, ℂ) ≃⋆ₐ[ℂ] C(spectrum ℂ bilateralShift, ℂ) :=
    Homeomorph.compStarAlgEquiv' ℂ ℂ (Homeomorph.setCongr spectrum_bilateralShift)
  let φ : C(spectrum ℂ bilateralShift, ℂ) →⋆ₐ[ℂ]
      (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
    cfcHom (R := ℂ) isStarNormal_bilateralShift
  have hrange : φ.range = (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure :=
    range_cfcHom ℂ isStarNormal_bilateralShift
  let e₂ : C(spectrum ℂ bilateralShift, ℂ) ≃⋆ₐ[ℂ]
      (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure :=
    StarAlgEquiv.ofBijective
      (φ.codRestrict _ fun f ↦ hrange ▸ ⟨f, rfl⟩)
      ⟨(StarAlgHom.injective_codRestrict _ _ _).mpr
          (cfcHom_injective (R := ℂ) isStarNormal_bilateralShift),
       fun ⟨T, hT⟩ ↦ by rw [← hrange] at hT; rcases hT with ⟨f, rfl⟩; exact ⟨f, rfl⟩⟩
  exact e₁.trans e₂

/-- `bilateralShiftStarAlgEquiv` maps the coordinate function `z ↦ z` on the unit circle to
`bilateralShift`. -/
@[simp] theorem bilateralShiftStarAlgEquiv_id :
    (bilateralShiftStarAlgEquiv ⟨Subtype.val, continuous_subtypeVal⟩ :
      lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) = bilateralShift := by
  have hid : (Homeomorph.compStarAlgEquiv' ℂ ℂ
      (Homeomorph.setCongr spectrum_bilateralShift) ⟨Subtype.val, continuous_subtypeVal⟩ :
      C(spectrum ℂ bilateralShift, ℂ)) = ContinuousMap.restrict (spectrum ℂ bilateralShift)
      (ContinuousMap.id ℂ) := by
    ext ⟨z, hz⟩; rfl
  change cfcHom (R := ℂ) isStarNormal_bilateralShift
    (Homeomorph.compStarAlgEquiv' ℂ ℂ (Homeomorph.setCongr spectrum_bilateralShift)
      ⟨Subtype.val, continuous_subtypeVal⟩) = bilateralShift
  rw [hid]; exact cfcHom_id isStarNormal_bilateralShift

/-- Any compact operator on $\ell^2(\mathbb{Z})$ commuting with `bilateralShift` must be zero. -/
theorem eq_zero_of_commute_bilateralShift_of_isCompactOperator
    {T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hcomm : Commute T bilateralShift) (hK : IsCompactOperator ⇑T) : T = 0 := by
  by_contra hT
  have hne : ∃ x : lp (fun _ : ℤ ↦ ℂ) 2, T x ≠ 0 := by
    by_contra hall; push Not at hall; exact hT (ContinuousLinearMap.ext hall)
  obtain ⟨x, hx⟩ := hne
  let y : lp (fun _ : ℤ ↦ ℂ) 2 := T x
  have hy_ne : ∃ n₀ : ℤ, y n₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (lp.ext (funext hall))
  obtain ⟨n₀, hn₀⟩ := hy_ne
  let ε : ℝ := ‖y n₀‖
  have hε : 0 < ε := norm_pos_iff.mpr hn₀
  have hsumm : Summable fun k : ℤ ↦ ‖y k‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hev : ∀ᶠ k : ℤ in cofinite, ‖y k‖ ^ 2 < (ε / 2) ^ 2 :=
    hsumm.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
  have hfin : {k : ℤ | (ε / 2) ^ 2 ≤ ‖y k‖ ^ 2}.Finite := by
    have hcompl : {k : ℤ | ¬ ‖y k‖ ^ 2 < (ε / 2) ^ 2}.Finite := Filter.mem_cofinite.mp hev
    simpa only [not_lt] using hcompl
  let L : ℕ := hfin.toFinset.sup (fun k ↦ (k - n₀).natAbs) + 1
  have hsmall : ∀ k : ℤ, L ≤ (k - n₀).natAbs → ‖y k‖ < ε / 2 := fun k hk ↦ by
    have hnot : k ∉ hfin.toFinset := fun hmem ↦ by
      have hle : (k - n₀).natAbs ≤ hfin.toFinset.sup (fun j ↦ (j - n₀).natAbs) :=
        Finset.le_sup (f := fun j ↦ (j - n₀).natAbs) hmem
      omega
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hnot
    nlinarith [norm_nonneg (y k)]
  let shiftPow : ℕ → (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := fun m ↦
    bilateralShift ^ m
  have hshift_apply : ∀ (m : ℕ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ),
      shiftPow m ψ k = ψ (k - m) := fun m ↦ by
    induction m with
    | zero => intro ψ k; simp [shiftPow]
    | succ m ih =>
      intro ψ k; dsimp only [shiftPow] at ih ⊢
      rw [pow_succ', mul_def, comp_apply, bilateralShift_apply, ih]
      exact congrArg (fun j : ℤ ↦ ψ j) (by push_cast; ring)
  have hshift_norm : ∀ (m : ℕ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2), ‖shiftPow m ψ‖ = ‖ψ‖ := fun m ↦ by
    induction m with
    | zero => intro ψ; simp [shiftPow]
    | succ m ih =>
      intro ψ; dsimp only [shiftPow] at ih ⊢
      rw [pow_succ', mul_def, comp_apply]; exact (bilateralShiftEquiv.norm_map _).trans (ih ψ)
  let v : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 := fun m ↦ shiftPow (m * L) x
  obtain ⟨m₁, m₂, hm, hdist⟩ :=
    hK.exists_dist_lt_of_norm_le (fun m ↦ (hshift_norm (m * L) x).le) (half_pos hε)
  change dist (T (v m₁)) (T (v m₂)) < ε / 2 at hdist
  have hTv : ∀ m : ℕ, T (v m) = shiftPow (m * L) y := fun m ↦
    congrArg (fun op : _ →L[ℂ] _ ↦ op x) (hcomm.pow_right (m * L)).eq
  have hge : ε / 2 < dist (T (v m₁)) (T (v m₂)) := by
    rw [dist_eq_norm, hTv m₁, hTv m₂]
    let idx : ℤ := n₀ + (m₁ * L : ℕ)
    have hcoord : (shiftPow (m₁ * L) y - shiftPow (m₂ * L) y) idx =
        y n₀ - y (idx - (m₂ * L : ℕ)) := by
      rw [FunLike.coe_sub, Pi.sub_apply, hshift_apply, hshift_apply]; simp [idx]
    have hfar : L ≤ ((idx - (m₂ * L : ℕ)) - n₀).natAbs := by
      have hdiff : (idx - (m₂ * L : ℕ)) - n₀ = ((m₁ : ℤ) - (m₂ : ℤ)) * (L : ℤ) := by
        dsimp [idx]; ring
      rw [hdiff, Int.natAbs_mul, Int.natAbs_natCast]
      exact le_mul_of_one_le_left (Nat.zero_le L) (by omega)
    have hlt2 : ‖y (idx - (m₂ * L : ℕ))‖ < ε / 2 := hsmall _ hfar
    have hnorm_ge : ε / 2 < ‖y n₀ - y (idx - (m₂ * L : ℕ))‖ := by
      have htri := norm_sub_norm_le (y n₀) (y (idx - (m₂ * L : ℕ)))
      dsimp only [ε] at hlt2 ⊢; linarith
    calc ε / 2 < ‖y n₀ - y (idx - (m₂ * L : ℕ))‖ := hnorm_ge
      _ = ‖(shiftPow (m₁ * L) y - shiftPow (m₂ * L) y) idx‖ := by rw [hcoord]
      _ ≤ ‖shiftPow (m₁ * L) y - shiftPow (m₂ * L) y‖ :=
          lp.norm_apply_le_norm (by norm_num) _ idx
  linarith

/-- The $C^*$-subalgebra generated by `bilateralShift` has trivial intersection with the compact
operators on $\ell^2(\mathbb{Z})$. -/
theorem eq_zero_of_mem_adjoin_bilateralShift_of_isCompactOperator
    {T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hT : T ∈ (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure)
    (hK : IsCompactOperator ⇑T) : T = 0 := by
  let C : StarSubalgebra ℂ (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
    { carrier := {A | Commute A bilateralShift}
      mul_mem' := fun hA hB ↦ hA.mul_left hB
      one_mem' := Commute.one_left _
      add_mem' := fun hA hB ↦ hA.add_left hB
      zero_mem' := Commute.zero_left _
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact (Commute.one_left _).smul_left c
      star_mem' := fun {A} hA ↦ by
        change Commute (star A) bilateralShift
        have hA' : A * bilateralShift = bilateralShift * A := hA.eq
        rw [commute_iff_eq]
        have hs : star bilateralShift * star A = star A * star bilateralShift := by
          simpa [star_mul] using congrArg star hA'
        calc star A * bilateralShift
            = bilateralShift * (star bilateralShift * star A) * bilateralShift := by
              rw [← mul_assoc, bilateralShift_mul_star, one_mul]
          _ = bilateralShift * (star A * star bilateralShift) * bilateralShift := by rw [hs]
          _ = bilateralShift * star A := by
              rw [mul_assoc, mul_assoc, star_mul_bilateralShift, mul_one] }
  have hC_closed : IsClosed (C : Set (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) :=
    isClosed_eq (continuous_mul_const bilateralShift) (continuous_const_mul bilateralShift)
  have hle : (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure ≤ C :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr (Commute.refl bilateralShift)))
      hC_closed
  exact eq_zero_of_commute_bilateralShift_of_isCompactOperator (hle hT) hK

/-- The unitary bilateral shift conjugated onto $\ell^2(\mathbb{N})$ (`CStarAlgebra.Ell2`) via
`Equiv.intEquivNat`. -/
def bilateralShiftEll2 : CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2 :=
  (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ Equiv.intEquivNat).conjStarAlgEquiv bilateralShift

/-- Definitional formula for `ContinuousLinearMap.bilateralShiftEll2`. -/
theorem bilateralShiftEll2_def :
    bilateralShiftEll2 =
      (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ Equiv.intEquivNat).conjStarAlgEquiv
        bilateralShift := rfl

/-- `bilateralShiftEll2` is unitary on `CStarAlgebra.Ell2`. -/
theorem bilateralShiftEll2_mem_unitary :
    bilateralShiftEll2 ∈ unitary (CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) := by
  rw [Unitary.mem_iff, bilateralShiftEll2_def, ← map_star, ← map_mul, ← map_mul,
    star_mul_bilateralShift, bilateralShift_mul_star, map_one]
  exact ⟨rfl, rfl⟩

/-- The complex spectrum of `bilateralShiftEll2` is the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem spectrum_bilateralShiftEll2 :
    spectrum ℂ bilateralShiftEll2 = Metric.sphere (0 : ℂ) 1 := by
  have heq : bilateralShiftEll2 =
      ((LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ Equiv.intEquivNat).conjStarAlgEquiv.toAlgEquiv)
        bilateralShift := rfl
  rw [heq, AlgEquiv.spectrum_eq, spectrum_bilateralShift]

/-- Canonical unital $*$-isomorphism
$C(\mathbb{T}, \mathbb{C}) \simeq_{\star} C^*(S_{\mathbb{N}})$
sending the coordinate function $z \mapsto z$ on `Metric.sphere (0 : ℂ) 1` to
`bilateralShiftEll2`. -/
def bilateralShiftEll2StarAlgEquiv :
    C(Metric.sphere (0 : ℂ) 1, ℂ) ≃⋆ₐ[ℂ]
      (StarAlgebra.adjoin ℂ {bilateralShiftEll2}).topologicalClosure := by
  let U := LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ Equiv.intEquivNat
  let eConj := U.conjStarAlgEquiv
  have hmap : StarSubalgebra.map eConj.toStarAlgHom
      (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure =
      (StarAlgebra.adjoin ℂ {bilateralShiftEll2}).topologicalClosure := by
    rw [← StarSubalgebra.topologicalClosure_map _ _
      ((StarAlgEquiv.isometry eConj).isClosedEmbedding.isClosedMap)
      (StarAlgEquiv.isometry eConj).continuous, StarAlgHom.map_adjoin, Set.image_singleton]
    rfl
  let eSub : (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure ≃⋆ₐ[ℂ]
      (StarAlgebra.adjoin ℂ {bilateralShiftEll2}).topologicalClosure :=
    StarAlgEquiv.ofBijective
      ((eConj.toStarAlgHom.comp (StarSubalgebra.subtype _)).codRestrict _ fun x ↦
        hmap ▸ ⟨x.val, x.property, rfl⟩)
      ⟨fun x y h ↦ Subtype.ext (eConj.injective (congrArg Subtype.val h)),
       fun ⟨T, hT⟩ ↦ by rw [← hmap] at hT; rcases hT with ⟨S, hS, rfl⟩; exact ⟨⟨S, hS⟩, rfl⟩⟩
  exact bilateralShiftStarAlgEquiv.trans eSub

/-- `bilateralShiftEll2StarAlgEquiv` maps the coordinate function `z ↦ z` on the unit circle to
`bilateralShiftEll2`. -/
@[simp] theorem bilateralShiftEll2StarAlgEquiv_id :
    (bilateralShiftEll2StarAlgEquiv ⟨Subtype.val, continuous_subtypeVal⟩ :
      CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2) = bilateralShiftEll2 := by
  change (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ Equiv.intEquivNat).conjStarAlgEquiv
    (bilateralShiftStarAlgEquiv ⟨Subtype.val, continuous_subtypeVal⟩ :
      lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) = bilateralShiftEll2
  rw [bilateralShiftStarAlgEquiv_id, bilateralShiftEll2_def]

/-- The $C^*$-subalgebra generated by `bilateralShiftEll2` has trivial intersection with the
compact operators on `CStarAlgebra.Ell2`. -/
theorem eq_zero_of_mem_adjoin_bilateralShiftEll2_of_isCompactOperator
    {T : CStarAlgebra.Ell2 →L[ℂ] CStarAlgebra.Ell2}
    (hT : T ∈ (StarAlgebra.adjoin ℂ {bilateralShiftEll2}).topologicalClosure)
    (hK : IsCompactOperator ⇑T) : T = 0 := by
  let U := LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ Equiv.intEquivNat
  let eConj := U.conjStarAlgEquiv
  let S : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := eConj.symm T
  have hS_mem : S ∈ (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure := by
    have hmap : StarSubalgebra.map eConj.symm.toStarAlgHom
        (StarAlgebra.adjoin ℂ {bilateralShiftEll2}).topologicalClosure =
        (StarAlgebra.adjoin ℂ {bilateralShift}).topologicalClosure := by
      rw [← StarSubalgebra.topologicalClosure_map _ _
        ((StarAlgEquiv.isometry eConj.symm).isClosedEmbedding.isClosedMap)
        (StarAlgEquiv.isometry eConj.symm).continuous, StarAlgHom.map_adjoin, Set.image_singleton]
      have hback : eConj.symm.toStarAlgHom bilateralShiftEll2 = bilateralShift :=
        eConj.symm_apply_apply bilateralShift
      rw [hback]
    rw [← hmap]; exact ⟨T, hT, rfl⟩
  have hS0 : S = 0 :=
    eq_zero_of_mem_adjoin_bilateralShift_of_isCompactOperator hS_mem (hK.conjStarAlgEquiv U.symm)
  exact eConj.symm.injective (hS0.trans (map_zero eConj.symm).symm)

end BilateralShift

end ContinuousLinearMap

end
