module

public import PaperLib.Analysis.CStarAlgebra.MarkovErgodic.SchwarzSpectrum
public import PaperLib.Analysis.CStarAlgebra.MarkovErgodic.SupportProjection

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-!
# Hereditary Irreducibility and the Evans--Høegh-Krohn Equivalence

This module develops Fagnola--Pellicer hereditary irreducibility for unital Schwarz maps on
finite-dimensional unital complex $C^*$-algebras and proves the six-way Evans--Høegh-Krohn
irreducibility equivalence together with its companion `(id + Φ) ^ (N - 1)` uniform positivity
bound and complex-order / state-space positivity corollaries.

## Main declarations

- `LinearMap.IsHereditarilyIrreducible`, `LinearMap.isHereditarilyIrreducible_def`,
  `LinearMap.isHereditarilyIrreducible_iff`: hereditary irreducibility of a linear map.
- `LinearMap.IsSchwarzMap.isHereditarilyIrreducible_tfae` and pairwise equivalences
  `LinearMap.IsSchwarzMap.isHereditarilyIrreducible_iff_forall_isHarmonicProj`,
  `LinearMap.IsSchwarzMap.isHereditarilyIrreducible_iff_forall_isSubharmonicProj`,
  `LinearMap.IsSchwarzMap.isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap`,
  `LinearMap.IsSchwarzMap.isHereditarilyIrreducible_iff_forall_isUnit_sum_pow`,
  `LinearMap.IsSchwarzMap.isHereditarilyIrreducible_iff_forall_exists_re_pos`.
- `LinearMap.IsSchwarzMap.isUnit_id_add_pow_of_isHereditarilyIrreducible`,
  `LinearMap.IsSchwarzMap.exists_apply_pow_pos_of_isHereditarilyIrreducible`,
  `LinearMap.IsSchwarzMap.exists_apply_pow_pos_of_isStarProjection_of_mem_stateSpace`.
- `LinearMap.IsSchwarzMap.apply_mem_corner`: corner-map invariance helper shared with
  `CyclicPartition`.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder CStarAlgebra

/-! ### Hereditary irreducibility -/

namespace LinearMap

section HereditaryIrreducible

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- A $\mathbb{C}$-linear endomorphism $\Phi : A \to A$ is *hereditarily irreducible* if every
$\Phi$-invariant hereditary $C^*$-subalgebra $B \subseteq A$ equals $\{0\}$ or $A$. -/
def IsHereditarilyIrreducible (Φ : A →ₗ[ℂ] A) : Prop :=
  ∀ B : NonUnitalStarSubalgebra ℂ A, B.IsHereditary → (∀ x ∈ B, Φ x ∈ B) → B = ⊥ ∨ B = ⊤

theorem isHereditarilyIrreducible_def (Φ : A →ₗ[ℂ] A) :
    Φ.IsHereditarilyIrreducible =
      (∀ B : NonUnitalStarSubalgebra ℂ A, B.IsHereditary → (∀ x ∈ B, Φ x ∈ B) → B = ⊥ ∨ B = ⊤) :=
  rfl

@[simp, grind =]
theorem isHereditarilyIrreducible_iff {Φ : A →ₗ[ℂ] A} :
    Φ.IsHereditarilyIrreducible ↔
      ∀ B : NonUnitalStarSubalgebra ℂ A, B.IsHereditary → (∀ x ∈ B, Φ x ∈ B) → B = ⊥ ∨ B = ⊤ :=
  Iff.rfl

end HereditaryIrreducible

end LinearMap

/-! ### Six-way Evans--Høegh-Krohn irreducibility equivalence -/

namespace LinearMap

namespace IsSchwarzMap

section IrreducibilityHelpers

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma finite_spectrum_real_of_finiteDimensional [FiniteDimensional ℂ A] (c : A) :
    (spectrum ℝ c).Finite := by
  have hspec : spectrum ℂ c = spectrum ℂ (Algebra.lmul ℂ A c) := by
    ext z
    rw [spectrum.mem_iff, spectrum.mem_iff, ← (Algebra.lmul ℂ A).commutes z, ← map_sub,
      Algebra.lmul_isUnit_iff]
  have hfinC : (spectrum ℂ c).Finite := by
    rw [hspec]
    exact Module.End.finite_spectrum (Algebra.lmul ℂ A c)
  refine (hfinC.preimage (algebraMap ℝ ℂ).injective.injOn).subset ?_
  intro r hr
  exact (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (a := c)).mpr hr

private lemma apply_mem_corner_of_nonneg {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) (hmap : Φ p = q)
    {y : A} (hy0 : 0 ≤ y) (hy_mem : y ∈ hp.corner) : Φ y ∈ hq.corner := by
  have hy_le : y ≤ algebraMap ℝ A ‖y‖ := hy0.isSelfAdjoint.le_algebraMap_norm_self
  have hy_le_p : y ≤ (‖y‖ : ℝ) • p := by
    have hconj := hp.isSelfAdjoint.conjugate_le_conjugate hy_le
    have hpyp : p * y * p = y := hp.mem_corner_iff.mp hy_mem
    have hrhs : p * algebraMap ℝ A ‖y‖ * p = (‖y‖ : ℝ) • p := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
        hp.isIdempotentElem.eq]
    rwa [hpyp, hrhs] at hconj
  have hΦy0 : 0 ≤ Φ y := hΦ.map_nonneg hy0
  have hΦy_le : Φ y ≤ (‖y‖ : ℝ) • q := by
    have hmono := hΦ.mono hy_le_p
    change Φ y ≤ Φ ((‖y‖ : ℂ) • p) at hmono
    rwa [map_smul, hmap] at hmono
  have hdiv : (0 : ℝ) < ‖y‖ + 1 := by positivity
  have hscaled_nonneg : 0 ≤ ((‖y‖ + 1)⁻¹ : ℝ) • Φ y :=
    smul_nonneg (inv_nonneg.mpr hdiv.le) hΦy0
  have hscaled_le : ((‖y‖ + 1)⁻¹ : ℝ) • Φ y ≤ q := by
    have hle' : Φ y ≤ (‖y‖ + 1 : ℝ) • q := by
      refine hΦy_le.trans ?_
      rw [← sub_nonneg, ← sub_smul]
      exact smul_nonneg (by linarith) hq.nonneg
    have hs := smul_le_smul_of_nonneg_left hle' (inv_nonneg.mpr hdiv.le)
    rwa [smul_smul, inv_mul_cancel₀ hdiv.ne', one_smul] at hs
  have hcorner_scaled : q * (((‖y‖ + 1)⁻¹ : ℝ) • Φ y) * q = ((‖y‖ + 1)⁻¹ : ℝ) • Φ y :=
    hq.conjugate_of_nonneg_of_le hscaled_nonneg hscaled_le
  rw [hq.mem_corner_iff]
  have hsmul : ((‖y‖ + 1)⁻¹ : ℝ) • (q * Φ y * q) = ((‖y‖ + 1)⁻¹ : ℝ) • Φ y := by
    simpa only [mul_smul_comm, smul_mul_assoc] using hcorner_scaled
  exact smul_right_injective A (inv_ne_zero hdiv.ne') hsmul

/-- A unital Schwarz map mapping a $*$-projection $p$ to a $*$-projection $q$ carries the corner
$p A p$ into the corner $q A q$. -/
theorem apply_mem_corner {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) (hmap : Φ p = q)
    {x : A} (hx : x ∈ hp.corner) : Φ x ∈ hq.corner := by
  have hx_sa : ∀ s : A, s ∈ hp.corner → IsSelfAdjoint s →
      (s⁺ : A) ∈ hp.corner ∧ (s⁻ : A) ∈ hp.corner := by
    intro s hs _
    have hclosed : IsClosed (hp.corner : Set A) := hp.isHereditary_corner.isClosed
    exact ⟨cfcₙ_mem _ hs, cfcₙ_mem _ hs⟩
  have hre_mem : (realPart x : A) ∈ hp.corner := by
    rw [realPart_apply_coe, show ((2 : ℝ)⁻¹ • (x + star x) : A) = ((2 : ℂ)⁻¹ • (x + star x)) by
      rw [← Complex.coe_smul]; norm_num]
    exact hp.corner.smul_mem (2 : ℂ)⁻¹ (hp.corner.add_mem hx (hp.corner.star_mem' hx))
  have him_mem : (imaginaryPart x : A) ∈ hp.corner := by
    rw [imaginaryPart_apply_coe,
      show ((2 : ℝ)⁻¹ • (x - star x) : A) = ((2 : ℂ)⁻¹ • (x - star x)) by
        rw [← Complex.coe_smul]; norm_num]
    exact hp.corner.smul_mem (-Complex.I)
      (hp.corner.smul_mem (2 : ℂ)⁻¹ (hp.corner.sub_mem hx (hp.corner.star_mem' hx)))
  obtain ⟨hrp, hrm⟩ := hx_sa (realPart x : A) hre_mem (realPart x).property
  obtain ⟨hip, him⟩ := hx_sa (imaginaryPart x : A) him_mem (imaginaryPart x).property
  rw [← CStarAlgebra.linear_combination_nonneg x, map_add, map_sub, map_sub, map_smul, map_smul]
  refine hq.corner.add_mem (hq.corner.sub_mem ?_ ?_)
    (hq.corner.sub_mem (hq.corner.smul_mem _ ?_) (hq.corner.smul_mem _ ?_))
  · exact hΦ.apply_mem_corner_of_nonneg hp hq hmap (CFC.posPart_nonneg _) hrp
  · exact hΦ.apply_mem_corner_of_nonneg hp hq hmap (CFC.negPart_nonneg _) hrm
  · exact hΦ.apply_mem_corner_of_nonneg hp hq hmap (CFC.posPart_nonneg _) hip
  · exact hΦ.apply_mem_corner_of_nonneg hp hq hmap (CFC.negPart_nonneg _) him

private lemma apply_proj_eq_of_corner_invariant {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    {φ : WeakDual ℂ A} (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    {p : A} (hp : IsStarProjection p) (hB : ∀ x ∈ hp.corner, Φ x ∈ hp.corner) : Φ p = p := by
  have hp_mem : Φ p ∈ hp.corner := hB p hp.self_mem_corner
  have hp_le_one : p ≤ (1 : A) := by rw [← sub_nonneg]; exact hp.one_sub.nonneg
  have hΦp_le_one : Φ p ≤ 1 := by simpa only [hΦ.map_one] using hΦ.mono hp_le_one
  have hΦp_le_p : Φ p ≤ p := by
    have hconj := hp.isSelfAdjoint.conjugate_le_conjugate hΦp_le_one
    rw [hp.mem_corner_iff.mp hp_mem, mul_one, hp.isIdempotentElem.eq] at hconj
    exact hconj
  have hsub_nonneg : 0 ≤ p - Φ p := sub_nonneg.mpr hΦp_le_p
  have hφ_zero : φ (p - Φ p) = 0 := by rw [map_sub, hinv, sub_self]
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hsub_nonneg
  have hb0 : b = 0 := hfaith b (hb.symm ▸ hφ_zero)
  have hdiff0 : p - Φ p = 0 := by rw [hb, hb0, star_zero, mul_zero]
  exact (sub_eq_zero.mp hdiff0).symm

private lemma isHereditarilyIrreducible_iff_forall_isHarmonicProj_aux
    [FiniteDimensional ℂ A] {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    {φ : WeakDual ℂ A} (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    Φ.IsHereditarilyIrreducible ↔ ∀ p : A, Φ.IsHarmonicProj p → p = 0 ∨ p = 1 := by
  refine ⟨fun hIrr p hp ↦ ?_, fun hHarm B hB hBinv ↦ ?_⟩
  · have hcorner_inv : ∀ x ∈ hp.1.corner, Φ x ∈ hp.1.corner := fun x hx ↦
      hΦ.apply_mem_corner hp.1 hp.1 hp.2 hx
    rcases hIrr hp.1.corner hp.1.isHereditary_corner hcorner_inv with hbot | htop
    · left
      have hp_mem : p ∈ (⊥ : NonUnitalStarSubalgebra ℂ A) := by
        rw [← hbot]; exact hp.1.self_mem_corner
      exact NonUnitalStarAlgebra.mem_bot.mp hp_mem
    · right
      have h1_mem : (1 : A) ∈ hp.1.corner := by rw [htop]; trivial
      rw [hp.1.mem_corner_iff, mul_one, hp.1.isIdempotentElem.eq] at h1_mem
      exact h1_mem
  · let p : A := hB.cornerProjection
    have hp : IsStarProjection p := hB.isStarProjection_cornerProjection
    have hcorner_eq : hp.corner = B := hB.corner_cornerProjection
    have hcorner_inv : ∀ x ∈ hp.corner, Φ x ∈ hp.corner := by rw [hcorner_eq]; exact hBinv
    have hfix : Φ p = p := hΦ.apply_proj_eq_of_corner_invariant hfaith hinv hp hcorner_inv
    rcases hHarm p ⟨hp, hfix⟩ with hp0 | hp1
    · left; rw [← hcorner_eq]; ext x
      rw [hp.mem_corner_iff, NonUnitalStarAlgebra.mem_bot, hp0, zero_mul, zero_mul, eq_comm]
    · right; rw [← hcorner_eq]; ext x
      rw [hp.mem_corner_iff, hp1, one_mul, mul_one]; exact iff_of_true rfl trivial

private lemma isHarmonicProj_iff_ker_sub_id [FiniteDimensional ℂ A] {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) {φ : WeakDual ℂ A} (hfaith : φ.IsFaithful)
    (hinv : ∀ x : A, φ (Φ x) = φ x) :
    (∀ p : A, Φ.IsHarmonicProj p → p = 0 ∨ p = 1) ↔
      LinearMap.ker (Φ - LinearMap.id) = LinearMap.range (Algebra.linearMap ℂ A) := by
  let S := hΦ.fixedPointStarSubalgebra hfaith hinv
  have hS_closed : IsClosed (S : Set A) := S.toSubmodule.isClosed_of_finiteDimensional
  have hspan_range : Submodule.span ℂ {(1 : A)} = LinearMap.range (Algebra.linearMap ℂ A) := by
    ext x
    rw [Submodule.mem_span_singleton, LinearMap.mem_range]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, hc]
    · rw [← hc, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  refine ⟨fun hHarm ↦ ?_, fun hker p hp ↦ ?_⟩
  · rw [← hspan_range, ← hΦ.toSubmodule_fixedPointStarSubalgebra hfaith hinv]
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · have hmem_sa : ∀ h : A, h ∈ S → IsSelfAdjoint h → h ∈ Submodule.span ℂ {(1 : A)} := by
        intro h hh h_sa
        have hfin : (spectrum ℝ h).Finite := finite_spectrum_real_of_finiteDimensional h
        have h1_mem : ∀ r : ℝ, cfc (fun t : ℝ ↦ if t ≤ r then (1 : ℝ) else 0) h = 0 ∨
            cfc (fun t : ℝ ↦ if t ≤ r then (1 : ℝ) else 0) h = 1 := fun r ↦ by
          let fr : ℝ → ℝ := fun t ↦ if t ≤ r then 1 else 0
          let pr : A := cfc fr h
          have hpr_proj : IsStarProjection pr := TauCeti.isStarProjection_cfc fun t _ ↦ by
            dsimp [fr]; split_ifs <;> simp
          have hpr_mem : pr ∈ S := cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) fr hh
          exact hHarm pr ⟨hpr_proj, hpr_mem⟩
        rcases subsingleton_or_nontrivial A with _ | _
        · rw [Subsingleton.elim h 0]; exact Submodule.zero_mem _
        · obtain ⟨r₀, hr₀, hr₀_min⟩ :=
            hfin.isCompact.exists_isMinOn (ContinuousFunctionalCalculus.spectrum_nonempty h h_sa)
              continuousOn_id
          have hspec_subset : spectrum ℝ h ⊆ {r₀} := by
            intro t ht
            rw [Set.mem_singleton_iff]
            by_contra hne
            have hlt : r₀ < t := lt_of_le_of_ne (hr₀_min ht) (Ne.symm hne)
            let fr₀ : ℝ → ℝ := fun u ↦ if u ≤ r₀ then 1 else 0
            have hfr₀_cont : ContinuousOn fr₀ (spectrum ℝ h) := hfin.continuousOn fr₀
            rcases h1_mem r₀ with hz | ho
            · have h0_eq : cfc fr₀ h = cfc (fun _ : ℝ ↦ (0 : ℝ)) h := by rwa [cfc_const_zero]
              have heq := eqOn_of_cfc_eq_cfc h0_eq hfr₀_cont continuousOn_const h_sa hr₀
              dsimp [fr₀] at heq; simp at heq
            · have h1_eq : cfc fr₀ h = cfc (fun _ : ℝ ↦ (1 : ℝ)) h := by
                rwa [cfc_const_one ℝ h]
              have heq := eqOn_of_cfc_eq_cfc h1_eq hfr₀_cont continuousOn_const h_sa ht
              dsimp [fr₀] at heq; simp only [hlt.not_ge, ↓reduceIte] at heq; norm_num at heq
          have h_eq : h = algebraMap ℝ A r₀ :=
            CFC.eq_algebraMap_of_spectrum_subset_singleton (R := ℝ) (a := h) r₀ hspec_subset h_sa
          rw [h_eq, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))
      have hre_mem : (realPart x : A) ∈ S := by
        rw [realPart_apply_coe, show ((2 : ℝ)⁻¹ • (x + star x) : A) = ((2 : ℂ)⁻¹ • (x + star x)) by
          rw [← Complex.coe_smul]; norm_num]
        exact S.smul_mem (S.add_mem hx (S.star_mem' hx)) (2 : ℂ)⁻¹
      have him_mem : (imaginaryPart x : A) ∈ S := by
        rw [imaginaryPart_apply_coe,
          show ((2 : ℝ)⁻¹ • (x - star x) : A) = ((2 : ℂ)⁻¹ • (x - star x)) by
            rw [← Complex.coe_smul]; norm_num]
        exact S.smul_mem
          (S.smul_mem (S.sub_mem hx (S.star_mem' hx)) (2 : ℂ)⁻¹) (-Complex.I)
      have hre_span := hmem_sa (realPart x : A) hre_mem (realPart x).property
      have him_span := hmem_sa (imaginaryPart x : A) him_mem (imaginaryPart x).property
      rw [← realPart_add_I_smul_imaginaryPart x]
      exact Submodule.add_mem _ hre_span (Submodule.smul_mem _ Complex.I him_span)
    · rw [Submodule.span_singleton_le_iff_mem]; change (1 : A) ∈ S; exact S.one_mem
  · have hp_ker : p ∈ LinearMap.ker (Φ - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hp.2, sub_self]
    rw [hker, LinearMap.mem_range] at hp_ker
    rcases hp_ker with ⟨c, rfl⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] at *
    rcases subsingleton_or_nontrivial A with _ | _
    · left; exact Subsingleton.elim _ _
    · have hidem : c * c = c := by
        have hid := hp.1.isIdempotentElem.eq
        rw [smul_mul_smul_comm, mul_one] at hid
        exact smul_left_injective ℂ one_ne_zero hid
      have hfac : c * (c - 1) = 0 := by linear_combination hidem
      rcases mul_eq_zero.mp hfac with rfl | hc1
      · left; simp
      · right; rw [sub_eq_zero.mp hc1, one_smul]

private lemma exists_pos_min_spectrum_le [Nontrivial A] [FiniteDimensional ℂ A]
    {s : A} (hs0 : 0 ≤ s) (hsne : s ≠ 0) :
    let q : A := cfc (fun t : ℝ ↦ if 0 < t then 1 else 0) s
    ∃ δ : ℝ, 0 < δ ∧ s ≤ ‖s‖ • q ∧ q ≤ δ⁻¹ • s := by
  have hs_sa : IsSelfAdjoint s := hs0.isSelfAdjoint
  have hfin : (spectrum ℝ s).Finite := finite_spectrum_real_of_finiteDimensional s
  let posSpec : Set ℝ := spectrum ℝ s ∩ Set.Ioi 0
  have hpos_fin : posSpec.Finite := hfin.inter_of_left _
  have hpos_ne : posSpec.Nonempty :=
    ⟨‖s‖, CStarAlgebra.norm_mem_spectrum_of_nonneg s hs0, norm_pos_iff.mpr hsne⟩
  obtain ⟨δ, hδ_mem, hδ_min⟩ := hpos_fin.isCompact.exists_isMinOn hpos_ne continuousOn_id
  have hδ_pos : 0 < δ := hδ_mem.2
  let f : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  have hf_cont : ContinuousOn f (spectrum ℝ s) := hfin.continuousOn f
  let q : A := cfc f s
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · have hle : s ≤ cfc (fun t : ℝ ↦ ‖s‖ * f t) s := by
      conv_lhs => rw [← cfc_id' ℝ s hs_sa]
      refine cfc_mono (fun t ht ↦ ?_) continuousOn_id (continuousOn_const.mul hf_cont)
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hs0 ht
      dsimp [f]
      split_ifs with hpos
      · rw [mul_one]; exact Real.le_norm_self t |>.trans (spectrum.norm_le_norm_of_mem ht)
      · have ht_eq : t = 0 := le_antisymm (not_lt.mp hpos) ht0
        simp [ht_eq]
    rwa [cfc_const_mul ‖s‖ f s hf_cont] at hle
  · have hle : q ≤ cfc (fun t : ℝ ↦ δ⁻¹ * t) s := by
      dsimp only [q]
      refine cfc_mono (fun t ht ↦ ?_) hf_cont (continuousOn_const.mul continuousOn_id)
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hs0 ht
      dsimp [f]
      split_ifs with hpos
      · calc (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ_pos.ne').symm
          _ ≤ δ⁻¹ * t := mul_le_mul_of_nonneg_left (hδ_min ⟨ht, hpos⟩) (inv_nonneg.mpr hδ_pos.le)
      · exact mul_nonneg (inv_nonneg.mpr hδ_pos.le) ht0
    rwa [cfc_const_mul_id δ⁻¹ s hs_sa] at hle

private lemma isUnit_of_exists_pos_smul_le_self {s : A} {δ : ℝ} (hδ : 0 < δ)
    (hs_sa : IsSelfAdjoint s) (hle : (1 : A) ≤ δ⁻¹ • s) : IsUnit s := by
  have h1_le : algebraMap ℝ A δ ≤ s := by
    have hs := smul_le_smul_of_nonneg_left hle hδ.le
    rwa [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, ← Algebra.algebraMap_eq_smul_one] at hs
  rw [← spectrum.zero_notMem_iff ℝ]
  intro h0
  have hspec := (algebraMap_le_iff_le_spectrum hs_sa).mp h1_le 0 h0
  linarith

private lemma isStrictlyPositive_sum_pow_of_forall_isHarmonicProj [Nontrivial A]
    [FiniteDimensional ℂ A] {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    {φ : WeakDual ℂ A} (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hHarm : ∀ p : A, Φ.IsHarmonicProj p → p = 0 ∨ p = 1)
    {a : A} (ha0 : 0 ≤ a) (hane : a ≠ 0) :
    IsUnit (∑ k ∈ Finset.Icc 1 (Module.finrank ℂ A), (Φ ^ k) a) ∧
      IsUnit (((LinearMap.id + Φ : Module.End ℂ A) ^ (Module.finrank ℂ A - 1)) a) := by
  have isUnit_partial_sum : ∀ b : A, 0 ≤ b → b ≠ 0 →
      IsUnit (∑ j ∈ Finset.range (Module.finrank ℂ A), (Φ ^ j) b) := by
    intro b hb0 hbne
    let s : ℕ → A := fun m ↦ ∑ j ∈ Finset.range (m + 1), (Φ ^ j) b
    have hs_nonneg (m : ℕ) : 0 ≤ s m := Finset.sum_nonneg fun j _ ↦ (hΦ.pow j).map_nonneg hb0
    have hs_ne (m : ℕ) : s m ≠ 0 := fun h0 ↦ by
      have hb_le : b ≤ s m := by
        simpa using Finset.single_le_sum (f := fun j ↦ (Φ ^ j) b)
          (fun j _ ↦ (hΦ.pow j).map_nonneg hb0) (Finset.mem_range.mpr (Nat.succ_pos m))
      exact hbne (le_antisymm (hb_le.trans_eq h0) hb0)
    have hs_mono (m : ℕ) : s m ≤ s (m + 1) := by
      dsimp [s]; rw [Finset.sum_range_succ (fun j ↦ (Φ ^ j) b) (m + 1)]
      exact le_add_of_nonneg_right ((hΦ.pow (m + 1)).map_nonneg hb0)
    let f : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
    let q : ℕ → A := fun m ↦ cfc f (s m)
    have hq_proj (m : ℕ) : IsStarProjection (q m) :=
      TauCeti.isStarProjection_cfc fun t _ ↦ by dsimp [f]; split_ifs <;> simp
    have hq_ne (m : ℕ) : q m ≠ 0 := fun hq0 ↦ by
      obtain ⟨δ, _, hs_le, _⟩ := exists_pos_min_spectrum_le (hs_nonneg m) (hs_ne m)
      have hq0' : cfc (fun t : ℝ ↦ if 0 < t then 1 else 0) (s m) = 0 := hq0
      exact hs_ne m (le_antisymm (by simpa [hq0'] using hs_le) (hs_nonneg m))
    have hq_le (m : ℕ) : q m ≤ q (m + 1) := by
      obtain ⟨δm, hδm, _, hqm_le⟩ := exists_pos_min_spectrum_le (hs_nonneg m) (hs_ne m)
      obtain ⟨_, _, hsm1_le, _⟩ := exists_pos_min_spectrum_le (hs_nonneg (m + 1)) (hs_ne (m + 1))
      have hqm_le_qm1 : q m ≤ (δm⁻¹ * ‖s (m + 1)‖) • q (m + 1) := calc
        q m ≤ δm⁻¹ • s m := hqm_le
        _ ≤ δm⁻¹ • s (m + 1) := smul_le_smul_of_nonneg_left (hs_mono m) (inv_nonneg.mpr hδm.le)
        _ ≤ δm⁻¹ • (‖s (m + 1)‖ • q (m + 1)) :=
            smul_le_smul_of_nonneg_left hsm1_le (inv_nonneg.mpr hδm.le)
        _ = (δm⁻¹ * ‖s (m + 1)‖) • q (m + 1) := by rw [smul_smul]
      have hconj := (hq_proj (m + 1)).one_sub.isSelfAdjoint.conjugate_le_conjugate hqm_le_qm1
      have hrhs0 : (1 - q (m + 1)) * ((δm⁻¹ * ‖s (m + 1)‖) • q (m + 1)) * (1 - q (m + 1)) = 0 := by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, (hq_proj (m + 1)).mul_one_sub_self,
          mul_zero, smul_zero]
      rw [hrhs0] at hconj
      have hzero : (1 - q (m + 1)) * q m * (1 - q (m + 1)) = 0 :=
        le_antisymm hconj
          ((hq_proj (m + 1)).one_sub.isSelfAdjoint.conjugate_nonneg (hq_proj m).nonneg)
      have hprod : star (q m * (1 - q (m + 1))) * (q m * (1 - q (m + 1))) = 0 := by
        have hmul : star (q m * (1 - q (m + 1))) * (q m * (1 - q (m + 1))) =
            (1 - q (m + 1)) * q m * (1 - q (m + 1)) := by
          rw [star_mul, (hq_proj m).isSelfAdjoint.star_eq,
            (hq_proj (m + 1)).one_sub.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (q m),
            (hq_proj m).isIdempotentElem.eq, mul_assoc]
        rwa [hmul]
      have hmul0 : q m * (1 - q (m + 1)) = 0 := star_mul_self_eq_zero.mp hprod
      rw [mul_sub, mul_one, sub_eq_zero] at hmul0
      exact ((hq_proj m).le_iff_mul_eq_left (hq_proj (m + 1))).mpr hmul0.symm
    let L : ℕ → Submodule ℂ A := fun m ↦ (hq_proj m).corner.toSubmodule
    have hL_mono (m : ℕ) : L m ≤ L (m + 1) := fun x hx ↦ by
      change x ∈ (hq_proj m).corner at hx; change x ∈ (hq_proj (m + 1)).corner
      rw [(hq_proj m).mem_corner_iff] at hx; rw [(hq_proj (m + 1)).mem_corner_iff]
      have hmul : q (m + 1) * q m = q m :=
        ((hq_proj m).le_iff_mul_eq_right (hq_proj (m + 1))).mp (hq_le m)
      have hmul' : q m * q (m + 1) = q m :=
        ((hq_proj m).le_iff_mul_eq_left (hq_proj (m + 1))).mp (hq_le m)
      calc q (m + 1) * x * q (m + 1)
          = q (m + 1) * (q m * x * q m) * q (m + 1) := by rw [hx]
        _ = (q (m + 1) * q m) * x * (q m * q (m + 1)) := by noncomm_ring
        _ = q m * x * q m := by rw [hmul, hmul']
        _ = x := hx
    have hq_one_of_eq (m : ℕ) (heq : L m = L (m + 1)) : q m = 1 := by
      have hq_eq : q m = q (m + 1) := by
        have hcorner_eq : (hq_proj m).corner = (hq_proj (m + 1)).corner := by
          ext x; exact SetLike.ext_iff.mp heq x
        have h2 : q m * q (m + 1) * q m = q (m + 1) := by
          rw [← (hq_proj m).mem_corner_iff, hcorner_eq]; exact (hq_proj (m + 1)).self_mem_corner
        have hqm_le' : q (m + 1) ≤ q m := by
          rw [(hq_proj (m + 1)).le_iff_mul_eq_left (hq_proj m)]
          calc q (m + 1) * q m = (q m * q (m + 1) * q m) * q m := by rw [h2]
            _ = q m * q (m + 1) * (q m * q m) := by noncomm_ring
            _ = q m * q (m + 1) * q m := by rw [(hq_proj m).isIdempotentElem.eq]
            _ = q (m + 1) := h2
        exact le_antisymm (hq_le m) hqm_le'
      obtain ⟨δm, hδm, _, hqm_le⟩ := exists_pos_min_spectrum_le (hs_nonneg m) (hs_ne m)
      obtain ⟨_, _, hsm1_le, _⟩ := exists_pos_min_spectrum_le (hs_nonneg (m + 1)) (hs_ne (m + 1))
      have hΦs_le : Φ (s m) ≤ s (m + 1) := by
        have hsum_shift : Φ (s m) = ∑ j ∈ Finset.range (m + 1), (Φ ^ (j + 1)) b := by
          dsimp [s]; rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ', mul_apply_eq_comp]
        have hsum1 : s (m + 1) = b + ∑ j ∈ Finset.range (m + 1), (Φ ^ (j + 1)) b := by
          dsimp [s]; rw [Finset.sum_range_succ']; simp [add_comm]
        rw [hsum_shift, hsum1]; exact le_add_of_nonneg_left hb0
      have hΦqm_le : Φ (q m) ≤ (δm⁻¹ * ‖s (m + 1)‖) • q m := calc
        Φ (q m) ≤ Φ (δm⁻¹ • s m) := hΦ.mono hqm_le
        _ = δm⁻¹ • Φ (s m) := by rw [← Complex.coe_smul, ← Complex.coe_smul]; exact map_smul Φ _ _
        _ ≤ δm⁻¹ • s (m + 1) := smul_le_smul_of_nonneg_left hΦs_le (inv_nonneg.mpr hδm.le)
        _ ≤ δm⁻¹ • (‖s (m + 1)‖ • q (m + 1)) :=
            smul_le_smul_of_nonneg_left hsm1_le (inv_nonneg.mpr hδm.le)
        _ = (δm⁻¹ * ‖s (m + 1)‖) • q m := by rw [smul_smul, ← hq_eq]
      have hconj := (hq_proj m).one_sub.isSelfAdjoint.conjugate_le_conjugate hΦqm_le
      have hrhs0 : (1 - q m) * ((δm⁻¹ * ‖s (m + 1)‖) • q m) * (1 - q m) = 0 := by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, (hq_proj m).mul_one_sub_self,
          mul_zero, smul_zero]
      rw [hrhs0] at hconj
      have hzero : (1 - q m) * Φ (q m) * (1 - q m) = 0 :=
        le_antisymm hconj
          ((hq_proj m).one_sub.isSelfAdjoint.conjugate_nonneg (hΦ.map_nonneg (hq_proj m).nonneg))
      have hcorner_mem : Φ (q m) ∈ (hq_proj m).corner := by
        let w : A := CFC.sqrt (Φ (q m)) * (1 - q m)
        have hww : star w * w = 0 := by
          dsimp [w]
          rw [star_mul, (CFC.sqrt_nonneg (Φ (q m))).isSelfAdjoint.star_eq,
            (hq_proj m).one_sub.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (CFC.sqrt _),
            CFC.sqrt_mul_sqrt_self _ (hΦ.map_nonneg (hq_proj m).nonneg), ← mul_assoc]
          exact hzero
        have hw0 : CFC.sqrt (Φ (q m)) * (1 - q m) = 0 := star_mul_self_eq_zero.mp hww
        have hmul_r : Φ (q m) * (1 - q m) = 0 := by
          calc Φ (q m) * (1 - q m)
              = CFC.sqrt (Φ (q m)) * (CFC.sqrt (Φ (q m)) * (1 - q m)) := by
                rw [← mul_assoc, CFC.sqrt_mul_sqrt_self _ (hΦ.map_nonneg (hq_proj m).nonneg)]
            _ = 0 := by rw [hw0, mul_zero]
        have hmul_r' : Φ (q m) * q m = Φ (q m) := by
          rw [mul_sub, mul_one, sub_eq_zero] at hmul_r; exact hmul_r.symm
        have hmul_l' : q m * Φ (q m) = Φ (q m) := by
          have hst := congrArg star hmul_r'
          rwa [star_mul, (hq_proj m).isSelfAdjoint.star_eq,
            (hΦ.map_nonneg (hq_proj m).nonneg).isSelfAdjoint.star_eq] at hst
        rw [(hq_proj m).mem_corner_iff, hmul_l', hmul_r']
      have hΦq_le_one : Φ (q m) ≤ 1 := by
        simpa only [hΦ.map_one] using hΦ.mono (sub_nonneg.mp (hq_proj m).one_sub.nonneg)
      have hΦq_le_q : Φ (q m) ≤ q m := by
        have hc := (hq_proj m).isSelfAdjoint.conjugate_le_conjugate hΦq_le_one
        rwa [(hq_proj m).mem_corner_iff.mp hcorner_mem, mul_one,
          (hq_proj m).isIdempotentElem.eq] at hc
      have hq_fix : Φ (q m) = q m := by
        have hdiff0 : 0 ≤ q m - Φ (q m) := sub_nonneg.mpr hΦq_le_q
        have hφ0 : φ (q m - Φ (q m)) = 0 := by rw [map_sub, hinv, sub_self]
        obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hdiff0
        have hc0 : c = 0 := hfaith c (hc.symm ▸ hφ0)
        exact (sub_eq_zero.mp (by rw [hc, hc0, star_zero, mul_zero])).symm
      exact (hHarm (q m) ⟨hq_proj m, hq_fix⟩).resolve_left (hq_ne m)
    have hfinrank_ge : ∀ m : ℕ, q m = 1 ∨ m + 1 ≤ Module.finrank ℂ (L m) := by
      intro m
      induction m with
      | zero =>
          right
          have hpos : 0 < Module.finrank ℂ (L 0) :=
            Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨q 0, (hq_proj 0).self_mem_corner⟩, by
              simpa [Subtype.ext_iff] using hq_ne 0⟩
          omega
      | succ m ih =>
          rcases ih with hqm1 | hrank
          · left
            exact le_antisymm (sub_nonneg.mp (hq_proj (m + 1)).one_sub.nonneg) (hqm1 ▸ hq_le m)
          · by_cases heq : L m = L (m + 1)
            · left
              exact le_antisymm (sub_nonneg.mp (hq_proj (m + 1)).one_sub.nonneg)
                (hq_one_of_eq m heq ▸ hq_le m)
            · right
              have hrlt : Module.finrank ℂ (L m) < Module.finrank ℂ (L (m + 1)) :=
                Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hL_mono m) heq)
              omega
    have hN_pos : 0 < Module.finrank ℂ A := Module.finrank_pos
    have hqN : q (Module.finrank ℂ A - 1) = 1 := by
      rcases hfinrank_ge (Module.finrank ℂ A - 1) with h1 | hrank
      · exact h1
      · by_cases heq : L (Module.finrank ℂ A - 1) = L (Module.finrank ℂ A - 1 + 1)
        · exact hq_one_of_eq (Module.finrank ℂ A - 1) heq
        · exfalso
          have hrlt : Module.finrank ℂ (L (Module.finrank ℂ A - 1)) <
              Module.finrank ℂ (L (Module.finrank ℂ A - 1 + 1)) :=
            Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hL_mono _) heq)
          have hle : Module.finrank ℂ (L (Module.finrank ℂ A - 1 + 1)) ≤ Module.finrank ℂ A :=
            Submodule.finrank_le _
          omega
    obtain ⟨δ, hδ, _, hqN_le⟩ :=
      exists_pos_min_spectrum_le (hs_nonneg (Module.finrank ℂ A - 1))
        (hs_ne (Module.finrank ℂ A - 1))
    have hqN' : cfc (fun t : ℝ ↦ if 0 < t then 1 else 0) (s (Module.finrank ℂ A - 1)) = 1 := hqN
    rw [hqN'] at hqN_le
    have hs_eq : s (Module.finrank ℂ A - 1) =
        ∑ j ∈ Finset.range (Module.finrank ℂ A), (Φ ^ j) b := by
      dsimp [s]; rw [Nat.sub_add_cancel hN_pos]
    rw [← hs_eq]
    exact isUnit_of_exists_pos_smul_le_self hδ (hs_nonneg _).isSelfAdjoint hqN_le
  have hΦa_nonneg : 0 ≤ Φ a := hΦ.map_nonneg ha0
  have hΦa_ne : Φ a ≠ 0 := fun h0 ↦ by
    have hφ0 : φ a = 0 := by rw [← hinv a, h0, map_zero]
    obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha0
    have hc0 : c = 0 := hfaith c (hc.symm ▸ hφ0)
    exact hane (by rw [hc, hc0, star_zero, mul_zero])
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (Module.finrank ℂ A), (Φ ^ k) a =
      ∑ j ∈ Finset.range (Module.finrank ℂ A), (Φ ^ j) (Φ a) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm 1 j, pow_add, pow_one, mul_apply_eq_comp]
  refine ⟨?_, ?_⟩
  · rw [hsum_eq]; exact isUnit_partial_sum (Φ a) hΦa_nonneg hΦa_ne
  · let N := Module.finrank ℂ A
    have hN_pos : 0 < N := Module.finrank_pos
    have hs_le : ∑ j ∈ Finset.range N, (Φ ^ j) a ≤
        ((LinearMap.id + Φ : Module.End ℂ A) ^ (N - 1)) a := by
      have hcomm : Commute Φ (LinearMap.id : Module.End ℂ A) := Commute.one_right Φ
      have hbin : ((LinearMap.id + Φ : Module.End ℂ A) ^ (N - 1)) a =
          ∑ m ∈ Finset.range N, (N - 1).choose m • (Φ ^ m) a := by
        rw [add_comm (LinearMap.id : Module.End ℂ A) Φ]
        have hpow := hcomm.add_pow (N - 1)
        rw [Nat.sub_add_cancel hN_pos] at hpow
        rw [LinearMap.congr_fun hpow a, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hid_pow : (LinearMap.id : Module.End ℂ A) ^ (N - 1 - m) = LinearMap.id := one_pow _
        change ((Φ ^ m) * (LinearMap.id : Module.End ℂ A) ^ (N - 1 - m) *
          ((N - 1).choose m : Module.End ℂ A)) a = _
        rw [hid_pow, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_id]
        change ((Φ ^ m) (((N - 1).choose m : Module.End ℂ A) a)) = _
        have hnat : ((N - 1).choose m : Module.End ℂ A) a = (N - 1).choose m • a := by simp
        rw [hnat, map_nsmul]
      rw [hbin]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hch_pos : 1 ≤ (N - 1).choose m :=
        Nat.choose_pos (Nat.le_pred_of_lt (Finset.mem_range.mp hm))
      calc (Φ ^ m) a = (1 : ℕ) • (Φ ^ m) a := (one_smul ℕ _).symm
        _ ≤ (N - 1).choose m • (Φ ^ m) a :=
            nsmul_le_nsmul_left ((hΦ.pow m).map_nonneg ha0) hch_pos
    exact CStarAlgebra.isUnit_of_le (∑ j ∈ Finset.range N, (Φ ^ j) a) hs_le
      ⟨Finset.sum_nonneg fun j _ ↦ (hΦ.pow j).map_nonneg ha0, isUnit_partial_sum a ha0 hane⟩

end IrreducibilityHelpers

section EvansHoeghKrohn

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] [Nontrivial A] {φ : WeakDual ℂ A}

/-- **Six-way Evans--Høegh-Krohn irreducibility equivalence**: for a unital Schwarz map $\Phi$ on a
nontrivial finite-dimensional unital complex $C^*$-algebra $A$ preserving a faithful state
$\varphi$, the following six conditions are equivalent:
1. $\Phi$ is hereditarily irreducible;
2. every $\Phi$-subharmonic $*$-projection is $0$ or $1$;
3. every $\Phi$-harmonic $*$-projection is $0$ or $1$;
4. $\ker(\Phi - \mathrm{id}_A) = \mathbb{C} 1_A$;
5. $\sum_{k=1}^{\dim A} \Phi^k(a)$ is a unit for every nonzero $a \in A_+$;
6. for every nonzero $a \in A_+$ and nonzero positive functional $\omega$, there is
   $k \in \{1, \dots, \dim A\}$ with $\mathrm{Re}\,\omega(\Phi^k(a)) > 0$. -/
theorem isHereditarilyIrreducible_tfae {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    [Φ.IsHereditarilyIrreducible,
     ∀ p : A, Φ.IsSubharmonicProj p → p = 0 ∨ p = 1,
     ∀ p : A, Φ.IsHarmonicProj p → p = 0 ∨ p = 1,
     LinearMap.ker (Φ - LinearMap.id) = LinearMap.range (Algebra.linearMap ℂ A),
     ∀ a : A, 0 ≤ a → a ≠ 0 → IsUnit (∑ k ∈ Finset.Icc 1 (Module.finrank ℂ A), (Φ ^ k) a),
     ∀ a : A, 0 ≤ a → a ≠ 0 → ∀ ω : WeakDual ℂ A, ω.IsPositive → ω ≠ 0 →
       ∃ k ∈ Finset.Icc 1 (Module.finrank ℂ A), 0 < (ω ((Φ ^ k) a)).re].TFAE := by
  tfae_have 1 ↔ 3 := hΦ.isHereditarilyIrreducible_iff_forall_isHarmonicProj_aux hfaith hinv
  tfae_have 2 ↔ 3 :=
    ⟨fun h p hp ↦ h p hp.isSubharmonicProj,
      fun h p hp ↦ h p (IsSubharmonicProj.isHarmonicProj hfaith hinv hp)⟩
  tfae_have 3 ↔ 4 := hΦ.isHarmonicProj_iff_ker_sub_id hfaith hinv
  tfae_have 3 → 5 := fun hHarm a ha0 hane ↦
    (hΦ.isStrictlyPositive_sum_pow_of_forall_isHarmonicProj hfaith hinv hHarm ha0 hane).1
  tfae_have 5 → 6 := by
    intro hUnit a ha0 hane ω hω_pos hω_ne
    let s : A := ∑ k ∈ Finset.Icc 1 (Module.finrank ℂ A), (Φ ^ k) a
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ (hΦ.pow k).map_nonneg ha0
    have hs_sp : IsStrictlyPositive s := ⟨hs_nn, hUnit a ha0 hane⟩
    obtain ⟨δ, hδ, hδ_le⟩ :=
      (CFC.exists_pos_algebraMap_le_iff s hs_nn.isSelfAdjoint).mpr fun x hx ↦
        hs_sp.spectrum_pos hx
    have hω1_pos : 0 < (ω 1).re := by
      have hω1_nn : 0 ≤ ω 1 := hω_pos 1 zero_le_one
      have hω1_ne : ω 1 ≠ 0 := fun h0 ↦ by
        apply hω_ne; refine DFunLike.ext _ _ fun x ↦ ?_
        have hnorm : (‖WeakDual.toStrongDual ω‖ : ℂ) = ω 1 :=
          WeakDual.norm_toStrongDual_eq_map_one_of_map_nonneg hω_pos
        rw [h0, Complex.ofReal_eq_zero, norm_eq_zero] at hnorm
        change (WeakDual.toStrongDual ω) x = 0; rw [hnorm]; rfl
      exact lt_of_le_of_ne (Complex.nonneg_iff.mp hω1_nn).1
        fun hre0 ↦ hω1_ne (Complex.ext hre0.symm (Complex.nonneg_iff.mp hω1_nn).2.symm)
    have hωs_pos : 0 < (ω s).re := by
      have hsub := hω_pos (s - algebraMap ℝ A δ) (sub_nonneg.mpr hδ_le)
      have hre := (Complex.nonneg_iff.mp hsub).1
      rw [map_sub, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at hre
      exact lt_of_lt_of_le (mul_pos hδ hω1_pos) hre
    have hsum_re : (ω s).re =
        ∑ k ∈ Finset.Icc 1 (Module.finrank ℂ A), (ω ((Φ ^ k) a)).re := by
      dsimp [s]; rw [map_sum, Complex.re_sum]
    rw [hsum_re] at hωs_pos
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_nonpos fun k hk ↦ hnone k hk]
  tfae_have 6 → 3 := by
    intro hPos p hp
    by_contra hne; push Not at hne
    have hp_ne0 : p ≠ 0 := hne.1
    have h1p_ne0 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hne.2)
    have hp_nonneg : 0 ≤ p := hp.1.nonneg
    have h1p_nonneg : 0 ≤ 1 - p := hp.1.one_sub.nonneg
    obtain ⟨ψ, hψ_ext, hψ_val⟩ :=
      TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm h1p_nonneg
    have hnorm_1p : ‖1 - p‖ = 1 := by
      have hle : ‖1 - p‖ ≤ 1 :=
        (CStarAlgebra.norm_le_one_iff_of_nonneg _ h1p_nonneg).mpr (sub_le_self 1 hp_nonneg)
      have hmem1 : (1 : ℝ) ∈ spectrum ℝ (1 - p) := by
        have hnorm_pos : 0 < ‖1 - p‖ := norm_pos_iff.mpr h1p_ne0
        have hspec_mem := CStarAlgebra.norm_mem_spectrum_of_nonneg (1 - p) h1p_nonneg
        rcases (isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hp.1.one_sub).1
            hspec_mem with h0 | h1
        · exfalso; linarith
        · rwa [h1] at hspec_mem
      exact le_antisymm hle (by simpa using spectrum.norm_le_norm_of_mem hmem1)
    have hψ_1p : ψ (1 - p) = 1 := by rw [hψ_val, hnorm_1p, Complex.ofReal_one]
    let L : A →L[ℂ] A :=
      ((LinearMap.mulLeft ℂ (1 - p)).comp (LinearMap.mulRight ℂ (1 - p))).toContinuousLinearMap
    let ω : WeakDual ℂ A := StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp L)
    have hω_pos : ω.IsPositive := fun a ha ↦ by
      change 0 ≤ ψ ((1 - p) * (a * (1 - p)))
      simpa only [mul_assoc] using TauCeti.map_nonneg_of_mem_stateSpace hψ_ext.1
        (hp.1.one_sub.isSelfAdjoint.conjugate_nonneg ha)
    have hω1 : ω 1 = 1 := by
      change ψ ((1 - p) * (1 * (1 - p))) = 1
      rw [one_mul, hp.1.one_sub.isIdempotentElem.eq, hψ_1p]
    have hω_ne : ω ≠ 0 := fun h0 ↦ by
      have h01 := DFunLike.congr_fun h0 1; rw [hω1] at h01; exact one_ne_zero h01
    obtain ⟨k, _, hk_pos⟩ := hPos p hp_nonneg hp_ne0 ω hω_pos hω_ne
    have hpow_p : ∀ m : ℕ, (Φ ^ m) p = p := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ, mul_apply_eq_comp, hp.2, ih]
    have hωp : ω ((Φ ^ k) p) = 0 := by
      rw [hpow_p k]; change ψ ((1 - p) * (p * (1 - p))) = 0
      rw [hp.1.mul_one_sub_self, mul_zero, map_zero]
    rw [hωp, Complex.zero_re] at hk_pos
    exact lt_irrefl 0 hk_pos
  tfae_finish

/-- Hereditary irreducibility of $\Phi$ is equivalent to having only trivial $\Phi$-harmonic
$*$-projections. -/
theorem isHereditarilyIrreducible_iff_forall_isHarmonicProj {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    Φ.IsHereditarilyIrreducible ↔ ∀ p : A, Φ.IsHarmonicProj p → p = 0 ∨ p = 1 :=
  (hΦ.isHereditarilyIrreducible_tfae hfaith hinv).out 1 3

/-- Hereditary irreducibility of $\Phi$ is equivalent to having only trivial $\Phi$-subharmonic
$*$-projections. -/
theorem isHereditarilyIrreducible_iff_forall_isSubharmonicProj {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    Φ.IsHereditarilyIrreducible ↔ ∀ p : A, Φ.IsSubharmonicProj p → p = 0 ∨ p = 1 :=
  (hΦ.isHereditarilyIrreducible_tfae hfaith hinv).out 1 2

/-- Hereditary irreducibility of $\Phi$ is equivalent to $\ker(\Phi - \mathrm{id}_A) =
\mathbb{C} 1_A$. -/
theorem isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    Φ.IsHereditarilyIrreducible ↔
      LinearMap.ker (Φ - LinearMap.id) = LinearMap.range (Algebra.linearMap ℂ A) :=
  (hΦ.isHereditarilyIrreducible_tfae hfaith hinv).out 1 4

/-- Hereditary irreducibility of $\Phi$ is equivalent to invertibility of
$\sum_{k=1}^{\dim A} \Phi^k(a)$ for every nonzero $a \in A_+$. -/
theorem isHereditarilyIrreducible_iff_forall_isUnit_sum_pow {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    Φ.IsHereditarilyIrreducible ↔
      ∀ a : A, 0 ≤ a → a ≠ 0 → IsUnit (∑ k ∈ Finset.Icc 1 (Module.finrank ℂ A), (Φ ^ k) a) :=
  (hΦ.isHereditarilyIrreducible_tfae hfaith hinv).out 1 5

/-- Hereditary irreducibility of $\Phi$ is equivalent to positivity of
$\mathrm{Re}\,\omega(\Phi^k(a))$ for some $1 \le k \le \dim A$, for every nonzero $a \in A_+$ and
nonzero positive functional $\omega$. -/
theorem isHereditarilyIrreducible_iff_forall_exists_re_pos {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    Φ.IsHereditarilyIrreducible ↔
      ∀ a : A, 0 ≤ a → a ≠ 0 → ∀ ω : WeakDual ℂ A, ω.IsPositive → ω ≠ 0 →
        ∃ k ∈ Finset.Icc 1 (Module.finrank ℂ A), 0 < (ω ((Φ ^ k) a)).re :=
  (hΦ.isHereditarilyIrreducible_tfae hfaith hinv).out 1 6

/-- Companion Evans--Høegh-Krohn uniform positivity bound: if $\Phi$ is hereditarily irreducible,
then $(\mathrm{id}_A + \Phi)^{\dim A - 1}(a)$ is a unit for every nonzero $a \in A_+$. -/
theorem isUnit_id_add_pow_of_isHereditarilyIrreducible {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) (hIrr : Φ.IsHereditarilyIrreducible)
    {a : A} (ha0 : 0 ≤ a) (hane : a ≠ 0) :
    IsUnit (((LinearMap.id + Φ : Module.End ℂ A) ^ (Module.finrank ℂ A - 1)) a) :=
  (hΦ.isStrictlyPositive_sum_pow_of_forall_isHarmonicProj hfaith hinv
    ((hΦ.isHereditarilyIrreducible_iff_forall_isHarmonicProj hfaith hinv).mp hIrr)
    ha0 hane).2

/-- Complex-order form of condition (f): if $\Phi$ is hereditarily irreducible, then for every
nonzero $a \in A_+$ and every nonzero positive functional $\omega$, there exists
$1 \le k \le \dim A$ with $0 < \omega(\Phi^k(a))$ in the complex order. -/
theorem exists_apply_pow_pos_of_isHereditarilyIrreducible {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x) (hIrr : Φ.IsHereditarilyIrreducible)
    {a : A} (ha0 : 0 ≤ a) (hane : a ≠ 0) {ω : WeakDual ℂ A} (hω_pos : ω.IsPositive)
    (hω_ne : ω ≠ 0) :
    ∃ k ∈ Finset.Icc 1 (Module.finrank ℂ A), 0 < ω ((Φ ^ k) a) := by
  obtain ⟨k, hk, hre⟩ :=
    ((hΦ.isHereditarilyIrreducible_iff_forall_exists_re_pos hfaith hinv).mp hIrr)
      a ha0 hane ω hω_pos hω_ne
  refine ⟨k, hk, Complex.lt_def.mpr ⟨hre, ?_⟩⟩
  exact (Complex.nonneg_iff.mp (hω_pos _ ((hΦ.pow k).map_nonneg ha0))).2

/-- State-and-projection form of condition (f): if $\Phi$ is hereditarily irreducible, then for any
nonzero $*$-projection $p$ and any state $\omega \in S(A)$, there exists $1 \le k \le \dim A$ with
$0 < \omega(\Phi^k(p))$. -/
theorem exists_apply_pow_pos_of_isStarProjection_of_mem_stateSpace {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hIrr : Φ.IsHereditarilyIrreducible) {p : A} (hp : IsStarProjection p) (hp_ne : p ≠ 0)
    {ω : WeakDual ℂ A} (hω : ω ∈ TauCeti.stateSpace A) :
    ∃ k ∈ Finset.Icc 1 (Module.finrank ℂ A), 0 < ω ((Φ ^ k) p) := by
  refine hΦ.exists_apply_pow_pos_of_isHereditarilyIrreducible hfaith hinv hIrr hp.nonneg hp_ne
    (WeakDual.isPositive_of_mem_stateSpace hω) ?_
  intro h0
  have h1 := DFunLike.congr_fun h0 1
  rw [TauCeti.map_one_of_mem_stateSpace hω] at h1
  change (1 : ℂ) = 0 at h1
  exact one_ne_zero h1

end EvansHoeghKrohn

end IsSchwarzMap

end LinearMap
