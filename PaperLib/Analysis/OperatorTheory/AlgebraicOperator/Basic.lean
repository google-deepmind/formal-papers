module

public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.FieldTheory.Minpoly.Basic

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Algebraic Bounded Linear Operators: Direct-Sum Invariance and Primary Decomposition

Foundational algebraic and Banach-space spectral infrastructure for bounded algebraic operators,
covering internal direct-sum restriction calculus, spectral inclusion for closed invariant direct
summands, spectra of nilpotent shifts, open-mapping projection bounds, the minimal-polynomial
primary decomposition theorem, and concrete finite-dimensional benchmark witnesses.

All results are proved under standard Lean axioms.

## Main declarations

- Direct-sum invariance & bijectivity (`PaperLib.LinearMap`):
  `PaperLib.LinearMap.bijective_iff_forall_restrict_of_isInternal`,
  `PaperLib.LinearMap.bijective_sub_smul_iff_of_isInternal`,
  `PaperLib.LinearMap.symm_mapsTo_of_isInternal`,
  `PaperLib.LinearMap.map_symm_eq_of_isInternal`,
  `PaperLib.LinearMap.restrict_symm_eq_of_isInternal`.
- Spectra & bounded projections (`PaperLib` / `PaperLib.ContinuousLinearMap`):
  `PaperLib.ContinuousLinearMap.spectrum_eq_iUnion_spectrum_restrict_of_isInternal`,
  `PaperLib.ContinuousLinearMap.spectrum_restrict_subset_of_isInternal`,
  `PaperLib.spectrum_eq_singleton_of_sub_algebraMap_pow_eq_zero`,
  `PaperLib.ContinuousLinearMap.bounded_projections_of_isInternal_closed`.
- Primary decomposition of algebraic operators:
  `PaperLib.ContinuousLinearMap.IsAlgebraic.minpoly_decomposition`,
  `PaperLib.ContinuousLinearMap.isAlgebraic_iff_exists_directSum`.
- Concrete witnesses on `WithLp 2 (ℂ × ℂ)`:
  `PaperLib.ContinuousLinearMap.isAlgebraic_shift2Op`,
  `PaperLib.ContinuousLinearMap.minpoly_shift2Op`,
  `PaperLib.ContinuousLinearMap.isAlgebraic_reflection2Op`,
  `PaperLib.ContinuousLinearMap.minpoly_reflection2Op`.

## References

- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991.
- J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer-Verlag, New York, 1990.
* Zenon Jan Jablonski, Il Bong Jung, Jan Stochel, *Criteria for algebraic operators to be
  unitary*, arXiv:2404.08386 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped DirectSum Function

namespace PaperLib

/-! ### Section 1: Direct-Sum Invariance and Bijectivity for Linear Maps -/

namespace LinearMap

section DirectSumBijective

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {ℳ : ι → Submodule R M}

private lemma coeLinearMap_comp_lmap_restrict (B : Module.End R M)
    (hB : ∀ i, ∀ x ∈ ℳ i, B x ∈ ℳ i) :
    DirectSum.coeLinearMap ℳ ∘ₗ DirectSum.lmap (fun i ↦ B.restrict (hB i)) =
      B ∘ₗ DirectSum.coeLinearMap ℳ := by
  refine DirectSum.linearMap_ext _ fun i ↦ ?_
  ext x
  simp [DirectSum.coeLinearMap]

/-- An endomorphism preserving every summand of an internal direct sum is bijective if and only
if its restriction to each summand is bijective. -/
theorem bijective_iff_forall_restrict_of_isInternal (hM : DirectSum.IsInternal ℳ)
    (B : Module.End R M) (hB : ∀ i, ∀ x ∈ ℳ i, B x ∈ ℳ i) :
    Function.Bijective B ↔ ∀ i, Function.Bijective (B.restrict (hB i)) := by
  let φ : (⨁ i, ℳ i) →ₗ[R] (⨁ i, ℳ i) := DirectSum.lmap (fun i ↦ B.restrict (hB i))
  have hcomp : ⇑(DirectSum.coeLinearMap ℳ) ∘ ⇑φ = ⇑B ∘ ⇑(DirectSum.coeLinearMap ℳ) := by
    ext u
    exact congrArg (fun f : (⨁ i, ℳ i) →ₗ[R] M ↦ f u) (coeLinearMap_comp_lmap_restrict B hB)
  have hB_iff : Function.Bijective B ↔ Function.Bijective φ := by
    constructor
    · intro hBij
      have h1 : Function.Bijective (⇑B ∘ ⇑(DirectSum.coeLinearMap ℳ)) := hBij.comp hM
      rw [← hcomp] at h1
      exact (Function.Bijective.of_comp_iff' hM φ).mp h1
    · intro hφ
      have h1 : Function.Bijective (⇑(DirectSum.coeLinearMap ℳ) ∘ ⇑φ) := hM.comp hφ
      rw [hcomp] at h1
      exact (Function.Bijective.of_comp_iff B hM).mp h1
  refine hB_iff.trans ?_
  rw [Function.Bijective, DirectSum.lmap_injective, DirectSum.lmap_surjective, ← forall_and]
  rfl

/-- If a linear automorphism `e` preserves every summand of an internal direct sum, then `e.symm`
also preserves every summand. -/
theorem symm_mapsTo_of_isInternal (hM : DirectSum.IsInternal ℳ) (e : M ≃ₗ[R] M)
    (he : ∀ i, ∀ x ∈ ℳ i, e x ∈ ℳ i) : ∀ i, ∀ x ∈ ℳ i, e.symm x ∈ ℳ i := by
  have hbij := (bijective_iff_forall_restrict_of_isInternal hM e.toLinearMap he).mp e.bijective
  intro i x hx
  obtain ⟨y, hy⟩ := (hbij i).2 ⟨x, hx⟩
  have hy' : e (y : M) = x := congrArg Subtype.val hy
  have hsymm : e.symm x = (y : M) := by
    rw [← hy', LinearEquiv.symm_apply_apply]
  rw [hsymm]
  exact y.property

/-- If a linear automorphism `e` preserves every summand of an internal direct sum, then
`Submodule.map e.symm.toLinearMap (ℳ i) = ℳ i` for every summand `i`. -/
theorem map_symm_eq_of_isInternal (hM : DirectSum.IsInternal ℳ) (e : M ≃ₗ[R] M)
    (he : ∀ i, ∀ x ∈ ℳ i, e x ∈ ℳ i) (i : ι) :
    Submodule.map e.symm.toLinearMap (ℳ i) = ℳ i := by
  have hsymm := symm_mapsTo_of_isInternal hM e he
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hsymm i x hx
  · intro x hx
    exact ⟨e x, he i x hx, e.symm_apply_apply x⟩

/-- If a linear automorphism `e` preserves every summand of an internal direct sum, then the
restriction of `e.symm` to `ℳ i` equals the inverse of the restriction of `e` to `ℳ i`. -/
theorem restrict_symm_eq_of_isInternal (hM : DirectSum.IsInternal ℳ) (e : M ≃ₗ[R] M)
    (he : ∀ i, ∀ x ∈ ℳ i, e x ∈ ℳ i) (i : ι) :
    e.symm.toLinearMap.restrict (symm_mapsTo_of_isInternal hM e he i) =
      (LinearEquiv.ofBijective (e.toLinearMap.restrict (he i))
        ((bijective_iff_forall_restrict_of_isInternal hM e.toLinearMap he).mp e.bijective
          i)).symm.toLinearMap := by
  let ei : ℳ i ≃ₗ[R] ℳ i := LinearEquiv.ofBijective (e.toLinearMap.restrict (he i))
    ((bijective_iff_forall_restrict_of_isInternal hM e.toLinearMap he).mp e.bijective i)
  ext x
  change ((e.symm.toLinearMap.restrict (symm_mapsTo_of_isInternal hM e he i) x : ℳ i) : M) =
    ((ei.symm x : ℳ i) : M)
  have heq : ei (e.symm.toLinearMap.restrict (symm_mapsTo_of_isInternal hM e he i) x) = x := by
    ext
    exact e.apply_symm_apply (x : M)
  exact congrArg Subtype.val (ei.injective (heq.trans (ei.apply_symm_apply x).symm))

end DirectSumBijective

section DirectSumSubSmul

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {ℳ : ι → Submodule R M}

private lemma mapsTo_sub_smul_of_mapsTo {A : Module.End R M}
    (hA : ∀ i, ∀ x ∈ ℳ i, A x ∈ ℳ i) (z : R) :
    ∀ i, ∀ x ∈ ℳ i, (A - z • (1 : Module.End R M)) x ∈ ℳ i :=
  fun i x hx ↦ (ℳ i).sub_mem (hA i x hx) ((ℳ i).smul_mem z hx)

/-- Scalar-shift specialization of
`PaperLib.LinearMap.bijective_iff_forall_restrict_of_isInternal`:
`A - z • 1` is bijective iff its restriction to each summand of an internal direct sum is
bijective. -/
theorem bijective_sub_smul_iff_of_isInternal [DecidableEq ι] (hM : DirectSum.IsInternal ℳ)
    (A : Module.End R M) (hA : ∀ i, ∀ x ∈ ℳ i, A x ∈ ℳ i) (z : R) :
    Function.Bijective (A - z • (1 : Module.End R M)) ↔
      ∀ i, Function.Bijective (A.restrict (hA i) - z • (1 : Module.End R (ℳ i))) := by
  have hsub := mapsTo_sub_smul_of_mapsTo hA z
  rw [bijective_iff_forall_restrict_of_isInternal hM (A - z • (1 : Module.End R M)) hsub]
  refine forall_congr' fun i ↦ ?_
  have hrestrict : (A - z • (1 : Module.End R M)).restrict (hsub i) =
      A.restrict (hA i) - z • (1 : Module.End R (ℳ i)) := by
    ext x
    simp [_root_.LinearMap.restrict_apply]
  rw [hrestrict]

end DirectSumSubSmul

end LinearMap

/-! ### Section 2: Spectra of Nilpotent Shifts and Direct-Sum Summands -/

/-- In any nontrivial complex Banach algebra, an element `a` satisfying `(a - z • 1) ^ i = 0`
for `1 ≤ i` has singleton spectrum `{z}`. -/
theorem spectrum_eq_singleton_of_sub_algebraMap_pow_eq_zero {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]
    {a : A} {z : ℂ} {i : ℕ} (hi : 1 ≤ i) (hpow : (a - algebraMap ℂ A z) ^ i = 0) :
    spectrum ℂ a = {z} := by
  have hsub : spectrum ℂ a ⊆ {z} := by
    intro w hw
    have hmem : eval w ((X - C z) ^ i) ∈ spectrum ℂ (aeval a ((X - C z) ^ i)) :=
      spectrum.subset_polynomial_aeval a ((X - C z) ^ i) ⟨w, hw, rfl⟩
    rw [eval_pow, eval_sub, eval_X, eval_C, map_pow, map_sub, aeval_X, aeval_C, hpow,
      spectrum.mem_iff, sub_zero] at hmem
    by_contra hne
    have hi0 : i ≠ 0 := by omega
    have hpow_ne : (w - z) ^ i ≠ 0 := mt (pow_eq_zero_iff hi0).mp (sub_ne_zero.mpr hne)
    exact hmem ((Units.map (algebraMap ℂ A).toMonoidHom (Units.mk0 _ hpow_ne)).isUnit)
  obtain ⟨w, hw⟩ := spectrum.nonempty a
  have hwz : w = z := Set.mem_singleton_iff.mp (hsub hw)
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hwz ▸ hw))

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section DirectSumSpectrum

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [DecidableEq ι]
  {H_sub : ι → Submodule 𝕜 E}

private lemma isUnit_iff_bijective_sub_smul (T : E →L[𝕜] E) (z : 𝕜) :
    IsUnit (algebraMap 𝕜 (E →L[𝕜] E) z - T) ↔
      Function.Bijective ((T : Module.End 𝕜 E) - z • (1 : Module.End 𝕜 E)) := by
  have heq : (algebraMap 𝕜 (E →L[𝕜] E) z - T : E →L[𝕜] E) =
      -((T - z • (1 : E →L[𝕜] E)) : E →L[𝕜] E) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  have hlin : ((T - z • (1 : E →L[𝕜] E) : E →L[𝕜] E) : Module.End 𝕜 E) =
      (T : Module.End 𝕜 E) - z • (1 : Module.End 𝕜 E) := by
    ext x
    simp
  have hinv_iff : ∀ f : E →L[𝕜] E, IsUnit f ↔ f.IsInvertible := fun f ↦
    ⟨fun ⟨u, hu⟩ ↦ ⟨ContinuousLinearEquiv.ofUnit u, by subst hu; rfl⟩,
     fun ⟨e, he⟩ ↦ ⟨e.toUnit, by subst he; rfl⟩⟩
  rw [heq, IsUnit.neg_iff, hinv_iff, isInvertible_iff_bijective, ← hlin]
  rfl

/-- On a Banach space, the spectrum of a bounded operator preserving every closed summand of an
internal direct sum equals the union of the spectra of its restrictions. -/
theorem spectrum_eq_iUnion_spectrum_restrict_of_isInternal
    (hcl : ∀ i, IsClosed (H_sub i : Set E)) (hInt : DirectSum.IsInternal H_sub)
    (T : E →L[𝕜] E) (hT : ∀ i, ∀ x ∈ H_sub i, T x ∈ H_sub i) :
    spectrum 𝕜 T = ⋃ i, spectrum 𝕜 (T.restrict (hT i)) := by
  have (i : ι) : CompleteSpace (H_sub i) := (hcl i).completeSpace_coe
  ext z
  simp only [spectrum.mem_iff, Set.mem_iUnion, isUnit_iff_bijective_sub_smul]
  rw [LinearMap.bijective_sub_smul_iff_of_isInternal hInt (T : Module.End 𝕜 E) hT z]
  push Not
  rfl

/-- On a Banach space, the spectrum of the restriction of `T` to any closed summand of a
`T`-invariant internal direct sum is contained in `spectrum 𝕜 T`. -/
theorem spectrum_restrict_subset_of_isInternal
    (hcl : ∀ i, IsClosed (H_sub i : Set E)) (hInt : DirectSum.IsInternal H_sub)
    (T : E →L[𝕜] E) (hT : ∀ i, ∀ x ∈ H_sub i, T x ∈ H_sub i) :
    ∀ i, spectrum 𝕜 (T.restrict (hT i)) ⊆ spectrum 𝕜 T := by
  intro i z hz
  rw [spectrum_eq_iUnion_spectrum_restrict_of_isInternal hcl hInt T hT]
  exact Set.mem_iUnion.mpr ⟨i, hz⟩

end DirectSumSpectrum

section BoundedProjections

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [Fintype ι] [DecidableEq ι]

/-- In a Banach space decomposing as a finite internal direct sum of closed subspaces `H_sub i`,
the coordinate projections are uniformly bounded by some positive constant `c`. -/
theorem bounded_projections_of_isInternal_closed (H_sub : ι → Submodule 𝕜 E)
    (hcl : ∀ i, IsClosed (H_sub i : Set E)) (hInt : DirectSum.IsInternal H_sub) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ∀ j, H_sub j) (k : ι), ‖(h k : E)‖ ≤ c * ‖∑ j, (h j : E)‖ := by
  have (j : ι) : CompleteSpace (H_sub j) := (hcl j).completeSpace_coe
  let Φ : (∀ j, H_sub j) →L[𝕜] E :=
    ∑ j : ι, (H_sub j).subtypeL.comp (_root_.ContinuousLinearMap.proj j)
  have hΦ_apply : ∀ h : ∀ j, H_sub j, Φ h = ∑ j, (h j : E) := fun h ↦ by
    simp [Φ, sum_apply]
  have hΦ_inj : _root_.LinearMap.ker (Φ : (∀ j, H_sub j) →ₗ[𝕜] E) = ⊥ := by
    rw [_root_.LinearMap.ker_eq_bot]
    intro h₁ h₂ heq
    have hzero : Φ (h₁ - h₂) = 0 := by rw [map_sub, sub_eq_zero]; exact heq
    let u : ⨁ j, H_sub j := ∑ j : ι, DirectSum.of (fun j ↦ ↥(H_sub j)) j ((h₁ - h₂) j)
    have hcoe : DirectSum.coeAddMonoidHom H_sub u = 0 := by
      simp only [u, map_sum, DirectSum.coeAddMonoidHom_of]
      simpa [hΦ_apply] using hzero
    have hu0 : u = 0 := hInt.1 (hcoe.trans (map_zero _).symm)
    ext k
    have hk : u k = 0 := by rw [hu0, DirectSum.zero_apply]
    have huk : u k = (h₁ - h₂) k := by
      simp only [u, DirectSum.sum_apply]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ DirectSum.of_eq_of_ne j k _ hj.symm)
        (fun hk' ↦ absurd (Finset.mem_univ k) hk'), DirectSum.of_eq_same]
    rw [huk] at hk
    exact sub_eq_zero.mp (congrArg Subtype.val hk)
  have hΦ_surj : _root_.LinearMap.range (Φ : (∀ j, H_sub j) →ₗ[𝕜] E) = ⊤ := by
    rw [_root_.LinearMap.range_eq_top]
    intro x
    obtain ⟨u, rfl⟩ := hInt.2 x
    refine ⟨fun j ↦ u j, ?_⟩
    change Φ (fun j ↦ u j) = DirectSum.coeAddMonoidHom H_sub u
    rw [hΦ_apply]
    conv_rhs => rw [← DirectSum.sum_univ_of u, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (DirectSum.coeAddMonoidHom_of H_sub j (u j)).symm
  let e : (∀ j, H_sub j) ≃L[𝕜] E := ContinuousLinearEquiv.ofBijective Φ hΦ_inj hΦ_surj
  let c : ℝ := max ‖(e.symm : E →L[𝕜] (∀ j, H_sub j))‖ 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c, hc_pos, fun h k ↦ ?_⟩
  have heh : e h = ∑ j, (h j : E) := hΦ_apply h
  have h_eq : h = e.symm (∑ j, (h j : E)) := by rw [← heh, e.symm_apply_apply]
  have hnorm_le : ‖(h k : E)‖ ≤ ‖h‖ := by
    simpa [Submodule.norm_coe] using norm_le_pi_norm h k
  calc ‖(h k : E)‖ ≤ ‖e.symm (∑ j, (h j : E))‖ := by rwa [← h_eq]
    _ ≤ ‖(e.symm : E →L[𝕜] (∀ j, H_sub j))‖ * ‖∑ j, (h j : E)‖ :=
        (e.symm : E →L[𝕜] (∀ j, H_sub j)).le_opNorm _
    _ ≤ c * ‖∑ j, (h j : E)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

end BoundedProjections

/-! ### Section 3: Primary Decomposition of Algebraic Bounded Operators -/

section PrimaryDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma aeval_toLinearMap (T : E →L[ℂ] E) (p : ℂ[X]) :
    (Polynomial.aeval T p : E →L[ℂ] E).toLinearMap =
      Polynomial.aeval (T : Module.End ℂ E) p := by
  let f : (E →L[ℂ] E) →ₐ[ℂ] Module.End ℂ E :=
    { toFun := _root_.ContinuousLinearMap.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  exact (Polynomial.aeval_algHom_apply f T p).symm

private lemma isInternal_reindx {R M ι κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] [DecidableEq κ] {ℳ : ι → Submodule R M}
    (hInt : DirectSum.IsInternal ℳ) (e : κ ≃ ι) : DirectSum.IsInternal (ℳ ∘ e) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hInt ⊢
  exact ⟨hInt.1.comp e.injective, e.iSup_comp.trans hInt.2⟩

private lemma isInternal_restrictScalars {R S M ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DecidableEq ι] (ℳ : ι → Submodule S M) (h : DirectSum.IsInternal ℳ) :
    DirectSum.IsInternal (fun i ↦ (ℳ i).restrictScalars R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi := h.1 i
    rw [Submodule.disjoint_def] at hi ⊢
    intro x hx hxi
    refine hi x hx ?_
    have hle : (⨆ j, ⨆ (_ : j ≠ i), (ℳ j).restrictScalars R) ≤
        (⨆ j, ⨆ (_ : j ≠ i), ℳ j).restrictScalars R :=
      iSup_le fun j ↦ iSup_le fun hji ↦ by
        intro y hy
        exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hy)
    exact hle hxi
  · have htop : (⨆ i, ℳ i).restrictScalars R = ⊤ := by rw [h.2]; rfl
    rw [← htop]
    exact le_antisymm
      (iSup_le fun i ↦ fun y hy ↦ Submodule.mem_iSup_of_mem i hy)
      (by rw [Submodule.restrictScalars_iSup])

private lemma isInternal_of_linearEquiv {R M M' ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [DecidableEq ι] {ℳ : ι → Submodule R M}
    {ℳ' : ι → Submodule R M'} (e : M ≃ₗ[R] M') (he : ∀ i, ℳ i = (ℳ' i).comap e.toLinearMap)
    (h : DirectSum.IsInternal ℳ') : DirectSum.IsInternal ℳ := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  have heq : ℳ = fun i ↦ (ℳ' i).map e.symm.toLinearMap := by
    ext i x
    rw [he i, Submodule.mem_comap, Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [heq]
  refine ⟨h.1.map_orderIso (Submodule.orderIsoMapComap e.symm), ?_⟩
  rw [← Submodule.map_iSup, h.2, Submodule.map_top, LinearEquiv.range]

variable [CompleteSpace E]

/-- **Primary decomposition of algebraic operators**: if `T : E →L[ℂ] E` is algebraic over `ℂ`
on a nontrivial complex Banach space, then the distinct roots `S := (minpoly ℂ T).roots.toFinset`
with multiplicities `mult z := (minpoly ℂ T).rootMultiplicity z` yield closed, nonzero,
`T`-invariant generalized eigenspaces `H_sub z := ker ((T - z • 1) ^ mult z)` forming a
bounded internal direct sum decomposition of `E`, on each of which `T|_H_sub z - z • 1` is
nilpotent of order at most `mult z` and `spectrum ℂ (T|_H_sub z) = {z}`. -/
theorem IsAlgebraic.minpoly_decomposition [Nontrivial E] {T : E →L[ℂ] E}
    (hT : IsAlgebraic ℂ T) :
    let S := (minpoly ℂ T).roots.toFinset
    let mult := fun z : ℂ ↦ (minpoly ℂ T).rootMultiplicity z
    let H_sub : S → Submodule ℂ E :=
      fun z ↦ _root_.LinearMap.ker (((T : Module.End ℂ E) - z.val • 1) ^ (mult z.val))
    0 < (minpoly ℂ T).natDegree ∧
      S.Nonempty ∧
      ∑ z ∈ S, mult z = (minpoly ℂ T).natDegree ∧
      (∀ z ∈ S, 1 ≤ mult z) ∧
      (∀ z : S, IsClosed (H_sub z : Set E) ∧ H_sub z ≠ ⊥) ∧
      DirectSum.IsInternal H_sub ∧
      ∃ (hinv : ∀ z : S, ∀ x ∈ H_sub z, T x ∈ H_sub z),
        (∀ z : S, (T.restrict (hinv z) - z.val • 1) ^ (mult z.val) = 0) ∧
        spectrum ℂ T = (S : Set ℂ) ∧
        (∀ z : S, spectrum ℂ (T.restrict (hinv z)) = {z.val}) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ (h : ∀ z : S, H_sub z) (z : S),
          ‖(h z : E)‖ ≤ c * ‖∑ w : S, (h w : E)‖ := by
  classical
  dsimp only
  set p : ℂ[X] := minpoly ℂ T
  set S : Finset ℂ := p.roots.toFinset
  set mult : ℂ → ℕ := fun z ↦ p.rootMultiplicity z
  set H_sub : S → Submodule ℂ E :=
    fun z ↦ _root_.LinearMap.ker (((T : Module.End ℂ E) - z.val • 1) ^ (mult z.val))
  have hint : IsIntegral ℂ T := isAlgebraic_iff_isIntegral.mp hT
  have hp_monic : p.Monic := minpoly.monic hint
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_aeval : Polynomial.aeval T p = 0 := minpoly.aeval ℂ T
  have hNontriv_op : Nontrivial (E →L[ℂ] E) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨1, 0, fun h ↦ hx (by simpa using congrArg (fun f : E →L[ℂ] E ↦ f x) h)⟩⟩
  have hdeg_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hsum : ∑ z ∈ S, mult z = p.natDegree := by
    have hc : ∀ z ∈ S, p.roots.count z = mult z := fun z _ ↦ Polynomial.count_roots p
    rw [← Finset.sum_congr rfl hc, Multiset.toFinset_sum_count_eq,
      hp_splits.natDegree_eq_card_roots]
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    omega
  have hmult_pos : ∀ z ∈ S, 1 ≤ mult z := fun z hz ↦ by
    rw [Multiset.mem_toFinset] at hz
    exact (Polynomial.rootMultiplicity_pos hp_ne).mpr (Polynomial.mem_roots'.mp hz).2
  have hp_prod : p = ∏ z : S, (X - C z.val) ^ (mult z.val) := by
    have heq := hp_splits.eq_prod_roots_of_monic hp_monic
    rw [Finset.prod_multiset_map_count] at heq
    have hcount : ∏ m ∈ S, (X - C m) ^ p.roots.count m =
        ∏ m ∈ S, (X - C m) ^ mult m :=
      Finset.prod_congr rfl fun m _ ↦ by rw [Polynomial.count_roots]
    rw [hcount, ← Finset.prod_coe_sort S] at heq
    exact heq
  let q : S → ℂ[X] := fun z ↦ (X - C z.val) ^ (mult z.val)
  have hcop : (Set.univ : Set S).Pairwise (IsCoprime on q) := fun z₁ _ z₂ _ hne ↦ by
    have hz_ne : z₁.val ≠ z₂.val := fun h ↦ hne (Subtype.ext h)
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hz_ne).isUnit).pow
  let TEnd : Module.End ℂ E := T.toLinearMap
  have htor_all : Module.IsTorsionBy ℂ[X] (Module.AEval' TEnd) (∏ z ∈ Finset.univ, q z) := by
    intro m
    have hprod_q : (∏ z ∈ Finset.univ, q z) = p := hp_prod.symm
    rw [hprod_q]
    change Polynomial.aeval TEnd p ((Module.AEval'.of TEnd).symm m) = 0
    rw [← aeval_toLinearMap, hp_aeval, _root_.ContinuousLinearMap.toLinearMap_zero,
      _root_.LinearMap.zero_apply]
  have htor_int := Submodule.torsionBy_isInternal (M := Module.AEval' TEnd)
    (S := (Finset.univ : Finset S)) (q := q) (by simpa using hcop) htor_all
  let eAlg : E ≃ₗ[ℂ] Module.AEval' TEnd := Module.AEval'.of TEnd
  have hpow_aeval : ∀ z : S,
      Polynomial.aeval TEnd (q z) = (TEnd - z.val • 1) ^ (mult z.val) := fun z ↦ by
    simp [q, Algebra.algebraMap_eq_smul_one]
  have hmem_iff : ∀ z : S, ∀ x : E,
      x ∈ H_sub z ↔ eAlg x ∈ Submodule.torsionBy ℂ[X] (Module.AEval' TEnd) (q z) := by
    intro z x
    change ((TEnd - z.val • 1) ^ (mult z.val)) x = 0 ↔ q z • eAlg x = 0
    rw [← hpow_aeval z, ← Module.AEval.of_aeval_smul]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by
      simpa [eAlg] using congrArg eAlg.symm h⟩
  have hcomap : ∀ z : S, H_sub z =
      ((Submodule.torsionBy ℂ[X] (Module.AEval' TEnd) (q z)).restrictScalars ℂ).comap
        eAlg.toLinearMap := fun z ↦ by
    ext x
    exact hmem_iff z x
  have hInt : DirectSum.IsInternal H_sub := by
    let eUniv : S ≃ (Finset.univ : Finset S) := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    exact isInternal_of_linearEquiv eAlg hcomap
      (isInternal_reindx (isInternal_restrictScalars _ htor_int) eUniv)
  have hcl_ne : ∀ z : S, IsClosed (H_sub z : Set E) ∧ H_sub z ≠ ⊥ := by
    intro z
    constructor
    · have hker : (H_sub z : Set E) =
          (((T - z.val • (1 : E →L[ℂ] E)) ^ (mult z.val)).ker : Set E) := by
        ext x
        change (((T : Module.End ℂ E) - z.val • 1) ^ (mult z.val)) x = 0 ↔ _
        have hlin : (((T - z.val • (1 : E →L[ℂ] E)) ^ (mult z.val) : E →L[ℂ] E) : Module.End ℂ E) =
            ((T : Module.End ℂ E) - z.val • 1) ^ (mult z.val) := by
          ext y
          induction mult z.val generalizing y with
          | zero => simp
          | succ k ih =>
            simp only [pow_succ']
            change (T - z.val • (1 : E →L[ℂ] E))
                ((((T - z.val • (1 : E →L[ℂ] E)) ^ k : E →L[ℂ] E) : Module.End ℂ E) y) =
              ((T : Module.End ℂ E) - z.val • 1) (((((T : Module.End ℂ E) - z.val • 1) ^ k) y))
            rw [ih]
            simp
        rw [← hlin]
        rfl
      rw [hker]
      exact ((T - z.val • (1 : E →L[ℂ] E)) ^ (mult z.val)).isClosed_ker
    · intro hbot
      let p' : ℂ[X] := ∏ w ∈ Finset.univ.erase z, q w
      have hp'_monic : p'.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun w _ ↦ (Polynomial.monic_X_sub_C w.val).pow _
      have hp'_ne : p' ≠ 0 := hp'_monic.ne_zero
      have hmul_p : q z * p' = p := by
        rw [hp_prod]
        exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ z)
      have hp'_aeval : Polynomial.aeval T p' = 0 := by
        ext x
        have h0 : Polynomial.aeval TEnd (q z) (Polynomial.aeval TEnd p' x) = 0 := by
          change (Polynomial.aeval TEnd (q z) * Polynomial.aeval TEnd p') x = 0
          rw [← map_mul, hmul_p, ← aeval_toLinearMap, hp_aeval]
          rfl
        have hmem : Polynomial.aeval TEnd p' x ∈ H_sub z := by
          change ((TEnd - z.val • 1) ^ (mult z.val)) (Polynomial.aeval TEnd p' x) = 0
          rwa [← hpow_aeval z]
        rw [hbot, Submodule.mem_bot] at hmem
        have hmem' : (Polynomial.aeval T p').toLinearMap x = 0 := by
          rw [aeval_toLinearMap]
          exact hmem
        exact hmem'
      have hp'_nat : p'.natDegree < p.natDegree := by
        have heq : p.natDegree = (q z).natDegree + p'.natDegree := by
          rw [← hmul_p, Polynomial.natDegree_mul
            ((Polynomial.monic_X_sub_C z.val).pow _).ne_zero hp'_ne]
        have hqz_deg : (q z).natDegree = mult z.val := by simp [q]
        have hmpos : 0 < mult z.val := hmult_pos z.val z.property
        omega
      have hdeg_lt : p'.degree < p.degree := by
        rw [Polynomial.degree_eq_natDegree hp_ne]
        exact (Polynomial.natDegree_lt_iff_degree_lt hp'_ne).mp hp'_nat
      exact absurd (minpoly.min ℂ T hp'_monic hp'_aeval) (not_le_of_gt hdeg_lt)
  have hinv : ∀ z : S, ∀ x ∈ H_sub z, T x ∈ H_sub z := by
    intro z x hx
    have hcomm : Commute TEnd (((TEnd - z.val • (1 : Module.End ℂ E)) ^ (mult z.val))) :=
      ((Commute.refl TEnd).sub_right (Algebra.commute_algebraMap_right z.val TEnd)).pow_right _
    change ((TEnd - z.val • 1) ^ (mult z.val)) (TEnd x) = 0
    change ((((TEnd - z.val • 1) ^ (mult z.val)) * TEnd) x) = 0
    rw [← hcomm.eq]
    change TEnd (((TEnd - z.val • 1) ^ (mult z.val)) x) = 0
    rw [_root_.LinearMap.mem_ker.mp hx, map_zero]
  have hnilp : ∀ z : S, (T.restrict (hinv z) - z.val • 1) ^ (mult z.val) = 0 := by
    intro z
    ext x
    have hcoe : (((T.restrict (hinv z) - z.val • (1 : H_sub z →L[ℂ] H_sub z)) ^ (mult z.val) :
          H_sub z →L[ℂ] H_sub z) x : E) =
        (((T : Module.End ℂ E) - z.val • 1) ^ (mult z.val)) (x : E) := by
      induction (mult z.val) generalizing x with
      | zero => simp
      | succ k ih =>
        simp only [pow_succ']
        change (((T.restrict (hinv z) - z.val • (1 : H_sub z →L[ℂ] H_sub z))
            (((T.restrict (hinv z) - z.val • (1 : H_sub z →L[ℂ] H_sub z)) ^ k) x) : H_sub z) : E) =
          ((T : Module.End ℂ E) - z.val • 1) ((((T : Module.End ℂ E) - z.val • 1) ^ k) (x : E))
        rw [← ih]
        simp
    change (((T.restrict (hinv z) - z.val • 1) ^ (mult z.val)) x : E) = 0
    rw [hcoe]
    exact _root_.LinearMap.mem_ker.mp x.property
  have hspec_z : ∀ z : S, spectrum ℂ (T.restrict (hinv z)) = {z.val} := by
    intro z
    have : CompleteSpace (H_sub z) := (hcl_ne z).1.completeSpace_coe
    have : Nontrivial (H_sub z) := Submodule.nontrivial_iff_ne_bot.mpr (hcl_ne z).2
    exact spectrum_eq_singleton_of_sub_algebraMap_pow_eq_zero (a := T.restrict (hinv z))
      (z := z.val) (hmult_pos z.val z.property)
          (by rw [Algebra.algebraMap_eq_smul_one]; exact hnilp z)
  have hspec : spectrum ℂ T = (S : Set ℂ) := by
    rw [spectrum_eq_iUnion_spectrum_restrict_of_isInternal (fun z ↦ (hcl_ne z).1) hInt T hinv]
    ext w
    simp [hspec_z]
  exact ⟨hdeg_pos, hS_ne, hsum, hmult_pos, hcl_ne, hInt, hinv, hnilp, hspec, hspec_z,
    bounded_projections_of_isInternal_closed H_sub (fun z ↦ (hcl_ne z).1) hInt⟩

/-- Characterization of algebraic bounded linear operators on a nontrivial complex Banach space via
finite closed internal direct sums of generalized eigenspaces. -/
theorem isAlgebraic_iff_exists_directSum [Nontrivial E] (T : E →L[ℂ] E) :
    IsAlgebraic ℂ T ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (i : Fin m → ℕ) (_ : ∀ k, 1 ≤ i k) (z : Fin m → ℂ)
        (_ : Function.Injective z) (H_sub : Fin m → Submodule ℂ E)
        (_ : ∀ k, IsClosed (H_sub k : Set E)) (_ : ∀ k, H_sub k ≠ ⊥)
        (_ : DirectSum.IsInternal H_sub) (hinv : ∀ k, ∀ x ∈ H_sub k, T x ∈ H_sub k),
        (∀ k, (T.restrict (hinv k) - z k • 1) ^ (i k) = 0) ∧
        spectrum ℂ T = Set.range z ∧
        (∀ k, spectrum ℂ (T.restrict (hinv k)) = {z k}) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ (h : ∀ k, H_sub k) (k : Fin m),
          ‖(h k : E)‖ ≤ c * ‖∑ j, (h j : E)‖ := by
  constructor
  · intro hT
    obtain ⟨_, hSne, _, hmult, hcl_ne, hInt, hinv, hnilp, hspec, hspec_z, c, hcpos, hbd⟩ :=
      IsAlgebraic.minpoly_decomposition hT
    let S := (minpoly ℂ T).roots.toFinset
    let mult := (minpoly ℂ T).rootMultiplicity
    let eFin : Fin S.card ≃ S := S.equivFin.symm
    have hm : 1 ≤ S.card := Finset.card_pos.mpr hSne
    let i : Fin S.card → ℕ := fun k ↦ mult (eFin k).val
    let z : Fin S.card → ℂ := fun k ↦ (eFin k).val
    let H_sub : Fin S.card → Submodule ℂ E :=
      fun k ↦ _root_.LinearMap.ker (((T : Module.End ℂ E) - (z k) • 1) ^ (i k))
    have hi : ∀ k, 1 ≤ i k := fun k ↦ hmult (eFin k).val (eFin k).property
    have hz_inj : Function.Injective z := Subtype.coe_injective.comp eFin.injective
    have hcl : ∀ k, IsClosed (H_sub k : Set E) := fun k ↦ (hcl_ne (eFin k)).1
    have hne : ∀ k, H_sub k ≠ ⊥ := fun k ↦ (hcl_ne (eFin k)).2
    have hInt' : DirectSum.IsInternal H_sub := isInternal_reindx hInt eFin
    have hinv' : ∀ k, ∀ x ∈ H_sub k, T x ∈ H_sub k := fun k ↦ hinv (eFin k)
    refine ⟨S.card, hm, i, hi, z, hz_inj, H_sub, hcl, hne, hInt', hinv', ?_, ?_, ?_, c, hcpos, ?_⟩
    · intro k
      exact hnilp (eFin k)
    · rw [hspec]
      ext w
      simp only [SetLike.mem_coe, Set.mem_range, z]
      exact ⟨fun hw ↦ ⟨eFin.symm ⟨w, hw⟩, by simp⟩, fun ⟨k, hk⟩ ↦ hk ▸ (eFin k).property⟩
    · intro k
      exact hspec_z (eFin k)
    · intro h k
      let h' : ∀ s : S,
          ↥(_root_.LinearMap.ker (((T : Module.End ℂ E) - s.val • 1) ^ (mult s.val))) :=
        fun s ↦ ⟨(h (eFin.symm s) : E), by
          have hs : (h (eFin.symm s) : E) ∈ H_sub (eFin.symm s) := (h (eFin.symm s)).property
          simpa [H_sub, z, i] using hs⟩
      have h_val : ∀ {a b : Fin S.card}, a = b → (h a : E) = (h b : E) := fun hab ↦ by
        subst hab; rfl
      have hsum_eq : ∑ w : S, (h' w : E) = ∑ j : Fin S.card, (h j : E) := by
        rw [← Equiv.sum_comp eFin (fun w : S ↦ (h' w : E))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact h_val (eFin.symm_apply_apply j)
      have hk_eq : (h k : E) = (h' (eFin k) : E) := (h_val (eFin.symm_apply_apply k)).symm
      rw [hk_eq, ← hsum_eq]
      exact hbd h' (eFin k)
  · rintro ⟨m, _, i, _, z, _, H_sub, _, _, hInt, hinv, hnilp, _, _, _⟩
    let p : ℂ[X] := ∏ k : Fin m, (X - C (z k)) ^ (i k)
    have hp_monic : p.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ ↦ (Polynomial.monic_X_sub_C (z k)).pow _
    refine ⟨p, hp_monic.ne_zero, ?_⟩
    have hker : ∀ k : Fin m, ∀ x ∈ H_sub k, Polynomial.aeval T p x = 0 := by
      intro k x hx
      let q_k : ℂ[X] := ∏ j ∈ Finset.univ.erase k, (X - C (z j)) ^ (i j)
      have hp_fac : p = q_k * (X - C (z k)) ^ (i k) := by
        dsimp only [p, q_k]
        rw [mul_comm, Finset.mul_prod_erase Finset.univ
          (fun j ↦ (X - C (z j)) ^ (i j)) (Finset.mem_univ k)]
      rw [hp_fac, map_mul]
      change (Polynomial.aeval T q_k) ((Polynomial.aeval T ((X - C (z k)) ^ (i k))) x) = 0
      rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      have hpow_zero : ((T - z k • (1 : E →L[ℂ] E)) ^ (i k)) x = 0 := by
        have hcoe : (((T - z k • (1 : E →L[ℂ] E)) ^ (i k)) x) =
            ((((T.restrict (hinv k) - z k • 1) ^ (i k)) ⟨x, hx⟩ : H_sub k) : E) := by
          induction (i k) generalizing x hx with
          | zero => simp
          | succ d ih =>
            simp only [pow_succ']
            change (T - z k • (1 : E →L[ℂ] E)) (((T - z k • (1 : E →L[ℂ] E)) ^ d) x) =
              (((T.restrict (hinv k) - z k • (1 : H_sub k →L[ℂ] H_sub k))
                (((T.restrict (hinv k) - z k • (1 : H_sub k →L[ℂ] H_sub k)) ^ d) ⟨x, hx⟩) :
                  H_sub k) : E)
            simp only [sub_apply, smul_apply, Submodule.coe_sub, SetLike.val_smul,
              coe_restrict_apply]
            rw [ih x hx]
            simp
        rw [hcoe, hnilp k]
        simp
      rw [hpow_zero, map_zero]
    ext x
    have hx_mem : x ∈ ⨆ k, H_sub k := hInt.submodule_iSup_eq_top.symm ▸ Submodule.mem_top
    have hle : ⨆ k, H_sub k ≤ _root_.LinearMap.ker (Polynomial.aeval T p).toLinearMap :=
      iSup_le fun k y hy ↦ hker k y hy
    exact hle hx_mem

end PrimaryDecomposition

/-! ### Section 4: Concrete Witnesses on `WithLp 2 (ℂ × ℂ)` -/

section Witnesses

private lemma nontrivial_withLp_complex_prod : Nontrivial (WithLp 2 (ℂ × ℂ)) :=
  ⟨WithLp.toLp 2 (1, 0), 0, fun h ↦ by
    simpa using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) h⟩

private lemma minpoly_natDegree_gt_one_of_not_isScalar {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : IsAlgebraic ℂ T) (hns : ¬ T.IsScalarOperator) :
    1 < (minpoly ℂ T).natDegree := by
  have hint := isAlgebraic_iff_isIntegral.mp hT
  by_contra hle
  push Not at hle
  have h0 : (minpoly ℂ T).natDegree ≠ 0 := by
    intro hd
    have hp1 : minpoly ℂ T = 1 := by
      have hlc := (minpoly.monic hint).leadingCoeff
      rw [Polynomial.leadingCoeff, hd] at hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hlc, C_1]
    have h1 : (1 : X →L[ℂ] X) = 0 := by simpa [hp1] using minpoly.aeval ℂ T
    apply hns
    exact ⟨0, by rw [zero_smul]; exact show T = 0 from by rw [← one_mul T, h1, zero_mul]⟩
  have h1 : (minpoly ℂ T).natDegree = 1 := by omega
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hle
  have hlc : (minpoly ℂ T).coeff 1 = 1 := by
    have := (minpoly.monic hint).leadingCoeff
    rwa [Polynomial.leadingCoeff, h1] at this
  rw [hlc, C_1, one_mul] at hlin
  have haev : T + ((minpoly ℂ T).coeff 0) • (1 : X →L[ℂ] X) = 0 := by
    have := minpoly.aeval ℂ T
    conv_lhs at this => rw [hlin]
    simpa [Algebra.algebraMap_eq_smul_one] using this
  exact hns ⟨-((minpoly ℂ T).coeff 0), by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left haev⟩

/-- The 2D nilpotent shift `shift2Op` on `WithLp 2 (ℂ × ℂ)` is algebraic. -/
theorem isAlgebraic_shift2Op : IsAlgebraic ℂ shift2Op :=
  ⟨X ^ 2, pow_ne_zero 2 X_ne_zero, by simpa using shift2Op_sq⟩

/-- The minimal polynomial of `shift2Op` over `ℂ` is `X ^ 2`. -/
theorem minpoly_shift2Op : minpoly ℂ shift2Op = X ^ 2 := by
  have : Nontrivial (WithLp 2 (ℂ × ℂ)) := nontrivial_withLp_complex_prod
  have hns : ¬ shift2Op.IsScalarOperator := fun ⟨c, hc⟩ ↦ by
    have h1 := congrArg (fun f : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
      (WithLp.ofLp (f (WithLp.toLp 2 (1, 0)))).1) hc
    have h2 := congrArg (fun f : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
      (WithLp.ofLp (f (WithLp.toLp 2 (0, 1)))).1) hc
    simp at h1 h2
  have hdeg : (minpoly ℂ shift2Op).natDegree ≤ 2 := by
    have hle := minpoly.min ℂ shift2Op (Polynomial.monic_X_pow 2) (by simpa using shift2Op_sq)
    rw [Polynomial.degree_X_pow] at hle
    exact_mod_cast Polynomial.natDegree_le_of_degree_le hle
  have hgt : 1 < (minpoly ℂ shift2Op).natDegree :=
    minpoly_natDegree_gt_one_of_not_isScalar isAlgebraic_shift2Op hns
  have hdvd : minpoly ℂ shift2Op ∣ X ^ 2 :=
    minpoly.dvd ℂ shift2Op (by simpa using shift2Op_sq)
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic
    (isAlgebraic_iff_isIntegral.mp isAlgebraic_shift2Op)) (Polynomial.monic_X_pow 2) hdvd
    (by simp; omega)).symm

private lemma reflection2Op_sq : reflection2Op ^ 2 = 1 := by
  have htfae : reflection2Op.IsSymmetryOperator ↔
      reflection2Op ∈ unitary (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∧
        reflection2Op.IsInvolutionOperator :=
    (isSymmetryOperator_tfae reflection2Op).out 1 2
  exact (isInvolutionOperator_iff reflection2Op).mp
    (htfae.mp isSymmetryOperator_reflection2Op).2

/-- The 2D reflection `reflection2Op` on `WithLp 2 (ℂ × ℂ)` is algebraic. -/
theorem isAlgebraic_reflection2Op : IsAlgebraic ℂ reflection2Op := by
  refine ⟨X ^ 2 - 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
  · simp [reflection2Op_sq]

/-- The minimal polynomial of `reflection2Op` over `ℂ` is `X ^ 2 - 1`. -/
theorem minpoly_reflection2Op : minpoly ℂ reflection2Op = X ^ 2 - 1 := by
  have haev : Polynomial.aeval reflection2Op ((X : ℂ[X]) ^ 2 - 1) = 0 := by
    simp [reflection2Op_sq]
  have hmon : ((X : ℂ[X]) ^ 2 - 1).Monic := Polynomial.monic_X_pow_sub_C 1 (by decide)
  have hdvd : minpoly ℂ reflection2Op ∣ (X : ℂ[X]) ^ 2 - 1 := minpoly.dvd ℂ reflection2Op haev
  have hgt : 1 < (minpoly ℂ reflection2Op).natDegree :=
    minpoly_natDegree_gt_one_of_not_isScalar isAlgebraic_reflection2Op
      not_isScalarOperator_reflection2Op
  have hdeg : ((X : ℂ[X]) ^ 2 - 1).natDegree ≤ (minpoly ℂ reflection2Op).natDegree := by
    have hle : ((X : ℂ[X]) ^ 2 - 1).natDegree = 2 := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℂ))
    omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (isAlgebraic_iff_isIntegral.mp isAlgebraic_reflection2Op)) hmon hdvd hdeg).symm

end Witnesses

end ContinuousLinearMap

end PaperLib
