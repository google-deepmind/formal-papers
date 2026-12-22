/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Iwasawa.ElementaryUniqueness
public import PaperLib.RingTheory.Iwasawa.MaximalPseudoNull
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Syzygy Freeness and Length-One Finite Free Resolutions in Dimension at Most Two

Over a regular local ring $A$ of Krull dimension at most two, every finitely generated module has
projective dimension at most two, so the first syzygy of any free presentation has projective
dimension at most one. This module proves directly via regular sequences on two-dimensional regular
local rings that vanishing of pseudo-null submodules (`IsPseudoNullFree A M`) is equivalent to
freeness of every first syzygy, and hence to the existence of a length-one finite free resolution
$0 \to A^s \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$:

1. **Syzygy freeness and length-one free resolutions**: over a regular local ring $A$ with
   $\dim(A) \le 2$, a finitely generated $A$-module $M$ is pseudo-null-free if and only if every
   associated prime of $M$ has height at most one, if and only if $\ker(\pi)$ is free for every
   finitely generated free $A$-module $F$ and $A$-linear map $\pi : F \to M$
   (`free_ker_of_isPseudoNullFree`), and if and only if $M$ admits an exact finite free resolution
   $0 \to A^s \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$ (`syzygy_free_resolution_tfae`,
   `isPseudoNullFree_iff_exists_short_free_resolution`, `isPseudoNullFree_iff_forall_free_ker`), in
   which case $s \le t$ and $t - s = \mathrm{rank}_A(M)$
   (`le_and_sub_eq_torsionFreeRank_of_short_free_resolution`).
2. **Square free presentations of torsion pseudo-null-free modules**: over an integral domain $A$,
   an endomorphism $\Phi$ of a finite free $A$-module is injective if and only if
   $\det(\Phi) \neq 0$ (`endomorphism_injective_iff_det_ne_zero`); over a regular local ring $A$
   with $\dim(A) \le 2$, a finitely generated $A$-module $M$ is torsion and pseudo-null-free if and
   only if it admits an exact square finite free resolution
   $0 \to A^t \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$ with $\Phi$ injective, or
   equivalently $\det(\Phi) \neq 0$
   (`exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree`,
   `isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution`,
   `isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution_det_ne_zero`).
3. **Iwasawa module specializations over $\Lambda = O\llbracket X \rrbracket$**: for a discrete
   valuation ring $O$, $\Lambda = O\llbracket X \rrbracket$ is a two-dimensional regular local
   ring, giving the equivalences between length-one free presentations, `IsPseudoNullFree`, absence
   of nonzero finite submodules when $O / \mathfrak{m}_O$ is finite, and square free presentations
   for torsion modules (`isPseudoNullFree_iff_exists_short_free_resolution_powerSeries`,
   `exists_short_free_resolution_iff_forall_submodule_finite_eq_bot_powerSeries`,
   `isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution_powerSeries`).
4. **Separation witnesses over $\mathbb{Z}_p\llbracket X \rrbracket$**: over
   $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the maximal ideal
   $\mathfrak{m}_\Lambda = (p, X)$ is not free (`not_free_maximalIdeal_padicPowerSeries`) yet sits
   in an explicit exact Koszul resolution
   $0 \to \Lambda \to \Lambda^2 \to \mathfrak{m}_\Lambda \to 0$
   (`exists_koszul_free_resolution_maximalIdeal_padicPowerSeries`), whereas the residue module
   $\Lambda / \mathfrak{m}_\Lambda$ admits no length-one finite free resolution
   (`not_exists_short_free_resolution_quotient_maximalIdeal_padicPowerSeries`).

## Main declarations

* `TauCeti.Iwasawa.free_ker_of_isPseudoNullFree`,
  `TauCeti.Iwasawa.exists_short_free_resolution_of_isPseudoNullFree`,
  `TauCeti.Iwasawa.le_and_sub_eq_torsionFreeRank_of_short_free_resolution`,
  `TauCeti.Iwasawa.isPseudoNullFree_of_short_free_resolution`,
  `TauCeti.Iwasawa.syzygy_free_resolution_tfae`,
  `TauCeti.Iwasawa.isPseudoNullFree_iff_exists_short_free_resolution`,
  `TauCeti.Iwasawa.isPseudoNullFree_iff_forall_free_ker`.
* `TauCeti.Iwasawa.endomorphism_injective_iff_det_ne_zero`,
  `TauCeti.Iwasawa.exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree`,
  `TauCeti.Iwasawa.isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution`,
  `TauCeti.Iwasawa.isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution_det_ne_zero`.
* `TauCeti.Iwasawa.isPseudoNullFree_iff_exists_short_free_resolution_powerSeries`,
  `TauCeti.Iwasawa.exists_short_free_resolution_iff_forall_submodule_finite_eq_bot_powerSeries`,
  `TauCeti.Iwasawa.isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution_powerSeries`.
* `TauCeti.Iwasawa.not_free_maximalIdeal_padicPowerSeries`,
  `TauCeti.Iwasawa.exists_koszul_free_resolution_maximalIdeal_padicPowerSeries`,
  `TauCeti.Iwasawa.not_exists_short_free_resolution_quotient_maximalIdeal_padicPowerSeries`.
-/

public section

open IsLocalRing Ideal RingTheory.Sequence TauCeti.IsLocalRing PowerSeries
open scoped PowerSeries

namespace TauCeti.Iwasawa

universe u v w

/-! ### Syzygy freeness and length-one free resolutions in dimension at most two -/

section SyzygyFreeness

private lemma exists_smul_eq_of_smul_eq_in_free {A : Type u} [CommRing A] [IsDomain A]
    {F : Type w} [AddCommGroup F] [Module A F] [Module.Free A F]
    {x y : A} (hx0 : x ≠ 0) [hprime : (span {x}).IsPrime] (hy : y ∉ span {x})
    {k k' : F} (hrel : y • k = x • k') :
    ∃ w : F, k = x • w ∧ k' = y • w := by
  let b := Module.Free.chooseBasis A F
  have hcoord (i : Module.Free.ChooseBasisIndex A F) : x ∣ b.repr k i := by
    have hi := DFunLike.congr_fun (congrArg b.repr hrel) i
    simp only [map_smul, smul_apply, smul_eq_mul] at hi
    have hyk : y * b.repr k i ∈ span {x} := mem_span_singleton.mpr ⟨b.repr k' i, hi⟩
    exact mem_span_singleton.mp ((hprime.mem_or_mem hyk).resolve_left hy)
  classical
  choose c hc using hcoord
  let f : Module.Free.ChooseBasisIndex A F →₀ A :=
    Finsupp.onFinset (b.repr k).support (fun i ↦ if i ∈ (b.repr k).support then c i else 0)
      fun i hi ↦ by by_contra hni; simp [hni] at hi
  let w : F := b.repr.symm f
  have hkw : k = x • w := by
    apply b.repr.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    ext i
    simp only [f, smul_apply, smul_eq_mul, Finsupp.onFinset_apply]
    by_cases hi : i ∈ (b.repr k).support
    · simp [hi, hc i]
    · have hk0 : b.repr k i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hi, hk0]
  have hk'w : k' = y • w := by
    apply smul_right_injective F hx0
    dsimp only
    rw [← hrel, hkw, smul_comm]
  exact ⟨w, hkw, hk'w⟩

private lemma two_dim_regular_parameters {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim2 : ringKrullDim A = 2) :
    ∃ x y : A, span {x, y} = maximalIdeal A ∧ x ∈ maximalIdeal A ∧ y ∈ maximalIdeal A ∧
      x ≠ 0 ∧ (span {x}).IsPrime ∧ y ∉ span {x} := by
  obtain ⟨x, y, hxy⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal hdim2
  have hxm := mem_maximalIdeal_of_span_pair_eq_maximalIdeal hxy
  have hym : y ∈ maximalIdeal A := hxy ▸ subset_span (by simp)
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim2 ▸ by decide)
  have hx2 := notMem_sq_of_span_pair_eq_maximalIdeal hprin hxy
  have hx0 := ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
  have hprime : (span {x}).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hxm hx2
  have hy := notMem_span_singleton_of_span_pair_eq_maximalIdeal hprin hxy
  exact ⟨x, y, hxy, hxm, hym, hx0, hprime, hy⟩

/-- Over an integral domain $A$, in any short exact sequence
$0 \to A^s \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$, one has $s \le t$ and
$t - s = \mathrm{rank}_A(M)$. -/
theorem le_and_sub_eq_torsionFreeRank_of_short_free_resolution {A : Type u} [CommRing A]
    [IsDomain A] {M : Type v} [AddCommGroup M] [Module A M] {s t : ℕ}
    {Φ : (Fin s → A) →ₗ[A] (Fin t → A)} {π : (Fin t → A) →ₗ[A] M}
    (hΦ : Function.Injective Φ) (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    s ≤ t ∧ t - s = torsionFreeRank A M := by
  have hadd := torsionFreeRank_eq_add_of_exact hΦ hΦπ hπ
  rw [torsionFreeRank_fin_fun, torsionFreeRank_fin_fun] at hadd
  omega

section RegularLocalDimTwo

variable {A : Type u} [CommRing A] [IsRegularLocalRing A] {M : Type v} [AddCommGroup M]
  [Module A M]

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, for any pseudo-null-free $A$-module $M$,
any finitely generated free $A$-module $F$, and any $A$-linear map $\pi : F \to M$, the relation
submodule $\ker(\pi) \subseteq F$ is free over $A$. -/
theorem free_ker_of_isPseudoNullFree (hdim : ringKrullDim A ≤ 2) [IsPseudoNullFree A M]
    {F : Type w} [AddCommGroup F] [Module A F] [Module.Free A F] [Module.Finite A F]
    (π : F →ₗ[A] M) :
    Module.Free A (LinearMap.ker π) := by
  have : Module.Finite A (LinearMap.ker π) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  rcases hdim.lt_or_eq with hlt | hdim2
  · have := TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one
      (Order.le_of_lt_succ hlt)
    infer_instance
  · obtain ⟨x, y, hxy, -, -, hx0, hprime, hy⟩ := two_dim_regular_parameters hdim2
    have hreg : IsWeaklyRegular (LinearMap.ker π) [x, y] := by
      refine (isWeaklyRegular_cons_iff (LinearMap.ker π) x [y]).mpr ⟨?_, ?_⟩
      · exact fun a b hab ↦ Subtype.ext (smul_right_injective F hx0 (congrArg Subtype.val hab))
      · refine (isWeaklyRegular_singleton_iff _ _).mpr
          (TauCeti.isSMulRegular_quotSMulTop_iff.mpr fun k k' hkk' ↦ ?_)
        obtain ⟨w, hkw, hk'w⟩ := exists_smul_eq_of_smul_eq_in_free hx0 hy
          (congrArg Subtype.val hkk').symm
        have hxπ : x • π w = 0 := by rw [← map_smul, ← hkw, k.property]
        have hyπ : y • π w = 0 := by rw [← map_smul, ← hk'w, k'.property]
        have hle_ann : maximalIdeal A ≤ (Submodule.span A {π w}).annihilator := by
          rw [← hxy, span_le]
          rintro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hzy
          · exact (Submodule.mem_annihilator_span_singleton (π w) z).mpr hxπ
          · rw [Set.mem_singleton_iff.mp hzy]
            exact (Submodule.mem_annihilator_span_singleton (π w) y).mpr hyπ
        have hmem_pn : π w ∈ maxPseudoNull A M := by
          refine mem_maxPseudoNull_iff_annihilator.mpr fun 𝔭 h𝔭 ↦ ?_
          have hmax : 𝔭.asIdeal = maximalIdeal A :=
            ((maximalIdeal.isMaximal A).eq_of_le 𝔭.isPrime.ne_top (hle_ann.trans h𝔭)).symm
          exact (Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim2).mpr hmax
        rw [maxPseudoNull_eq_bot, Submodule.mem_bot] at hmem_pn
        have hw_ker : w ∈ LinearMap.ker π := LinearMap.mem_ker.mpr hmem_pn
        rw [Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨⟨w, hw_ker⟩, Submodule.mem_top, Subtype.ext hkw.symm⟩
    exact TauCeti.IsRegularLocalRing.free_of_isWeaklyRegular hxy hreg

private lemma exists_short_free_resolution_of_forall_free_ker [Module.Finite A M]
    (hker : ∀ (t : ℕ) (π : (Fin t → A) →ₗ[A] M), Module.Free A (LinearMap.ker π)) :
    ∃ (s t : ℕ) (Φ : (Fin s → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  obtain ⟨t, π, hπ⟩ := Module.Finite.exists_fin' A M
  have : Module.Free A (LinearMap.ker π) := hker t π
  have : Module.Finite A (LinearMap.ker π) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let s := Module.finrank A (LinearMap.ker π)
  let e : (Fin s → A) ≃ₗ[A] LinearMap.ker π := (Module.finBasis A (LinearMap.ker π)).equivFun.symm
  let Φ : (Fin s → A) →ₗ[A] (Fin t → A) := (LinearMap.ker π).subtype ∘ₗ e.toLinearMap
  have hΦ_inj : Function.Injective Φ := (LinearMap.ker π).subtype_injective.comp e.injective
  have hrange : LinearMap.range Φ = LinearMap.ker π := by
    rw [LinearMap.range_comp_of_range_eq_top _ e.range, Submodule.range_subtype]
  exact ⟨s, t, Φ, π, hΦ_inj, LinearMap.exact_iff.mpr hrange.symm, hπ⟩

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, every finitely generated pseudo-null-free
$A$-module $M$ admits a length-one finite free resolution
$0 \to A^s \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$. -/
theorem exists_short_free_resolution_of_isPseudoNullFree (hdim : ringKrullDim A ≤ 2)
    [Module.Finite A M] [IsPseudoNullFree A M] :
    ∃ (s t : ℕ) (Φ : (Fin s → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π :=
  exists_short_free_resolution_of_forall_free_ker fun _ π ↦ free_ker_of_isPseudoNullFree hdim π

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, any $A$-module $M$ admitting an exact
sequence $0 \to A^s \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$ is pseudo-null-free. -/
theorem isPseudoNullFree_of_short_free_resolution (hdim : ringKrullDim A ≤ 2) {s t : ℕ}
    {Φ : (Fin s → A) →ₗ[A] (Fin t → A)} {π : (Fin t → A) →ₗ[A] M}
    (hΦ : Function.Injective Φ) (hΦπ : Function.Exact Φ π) (hπ : Function.Surjective π) :
    IsPseudoNullFree A M := by
  rcases hdim.lt_or_eq with hlt | hdim2
  · have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (Order.le_of_lt_succ hlt)
    infer_instance
  · obtain ⟨x, y, -, hxm, hym, hx0, hprime, hy⟩ := two_dim_regular_parameters hdim2
    refine isPseudoNullFree_iff_forall_associatedPrimes_height_le_one.mpr fun 𝔭 h𝔭 ↦ ?_
    by_contra! hgt
    have := h𝔭.isPrime
    have hmax : 𝔭 = maximalIdeal A :=
      (Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim2).mp hgt
    obtain ⟨_, m, hm_eq⟩ := isAssociatedPrime_iff.mp h𝔭
    rw [hmax] at hm_eq
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (maximalIdeal.isMaximal A).ne_top (by simp [hm_eq])
    obtain ⟨v, rfl⟩ := hπ m
    have hxv : π (x • v) = 0 := by
      rw [map_smul, ← Submodule.mem_bot (R := A), ← Submodule.mem_colon_singleton, ← hm_eq]
      exact hxm
    have hyv : π (y • v) = 0 := by
      rw [map_smul, ← Submodule.mem_bot (R := A), ← Submodule.mem_colon_singleton, ← hm_eq]
      exact hym
    obtain ⟨u₁, hu₁⟩ := (hΦπ (x • v)).mp hxv
    obtain ⟨u₂, hu₂⟩ := (hΦπ (y • v)).mp hyv
    have hrel : y • u₁ = x • u₂ := hΦ <| by
      rw [map_smul, map_smul, hu₁, hu₂, smul_comm]
    obtain ⟨u₀, hu₁_eq, _⟩ := exists_smul_eq_of_smul_eq_in_free hx0 hy hrel
    have hxv_eq : x • Φ u₀ = x • v := by rw [← map_smul, ← hu₁_eq, hu₁]
    have hv_eq : Φ u₀ = v := smul_right_injective (Fin t → A) hx0 hxv_eq
    exact hm0 ((hΦπ v).mpr ⟨u₀, hv_eq⟩)

/-- **Syzygy freeness and length-one free resolutions in dimension at most two.** Over a regular
local ring $A$ with $\dim(A) \le 2$, for any finitely generated $A$-module $M$, the following four
conditions are equivalent:
1. $M$ is pseudo-null-free over $A$;
2. every associated prime $\mathfrak{p} \in \mathrm{Ass}_A(M)$ has height at most one;
3. for every $t \in \mathbb{N}$ and $A$-linear map $\pi : A^t \to M$, $\ker(\pi)$ is free over $A$;
4. there exist $s, t \in \mathbb{N}$ and an exact sequence
   $0 \to A^s \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$. -/
theorem syzygy_free_resolution_tfae (hdim : ringKrullDim A ≤ 2) [Module.Finite A M] :
    List.TFAE
      [IsPseudoNullFree A M,
       ∀ 𝔭 ∈ associatedPrimes A M, 𝔭.height ≤ 1,
       ∀ (t : ℕ) (π : (Fin t → A) →ₗ[A] M), Module.Free A (LinearMap.ker π),
       ∃ (s t : ℕ) (Φ : (Fin s → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
         Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π] := by
  tfae_have 1 ↔ 2 := isPseudoNullFree_iff_forall_associatedPrimes_height_le_one
  tfae_have 1 → 3 := fun _ _ π ↦ free_ker_of_isPseudoNullFree hdim π
  tfae_have 3 → 4 := exists_short_free_resolution_of_forall_free_ker
  tfae_have 4 → 1 := fun ⟨_, _, _, _, hΦ, hΦπ, hπ⟩ ↦
    isPseudoNullFree_of_short_free_resolution hdim hΦ hΦπ hπ
  tfae_finish

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, a finitely generated $A$-module $M$ is
pseudo-null-free if and only if it admits a length-one finite free resolution
$0 \to A^s \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$. -/
theorem isPseudoNullFree_iff_exists_short_free_resolution (hdim : ringKrullDim A ≤ 2)
    [Module.Finite A M] :
    IsPseudoNullFree A M ↔
      ∃ (s t : ℕ) (Φ : (Fin s → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
        Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π :=
  ⟨fun _ ↦ exists_short_free_resolution_of_isPseudoNullFree hdim,
    fun ⟨_, _, _, _, hΦ, hΦπ, hπ⟩ ↦ isPseudoNullFree_of_short_free_resolution hdim hΦ hΦπ hπ⟩

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, a finitely generated $A$-module $M$ is
pseudo-null-free if and only if $\ker(\pi)$ is free for every $t \in \mathbb{N}$ and $A$-linear map
$\pi : A^t \to M$. -/
theorem isPseudoNullFree_iff_forall_free_ker (hdim : ringKrullDim A ≤ 2) [Module.Finite A M] :
    IsPseudoNullFree A M ↔
      ∀ (t : ℕ) (π : (Fin t → A) →ₗ[A] M), Module.Free A (LinearMap.ker π) :=
  ⟨fun _ _ π ↦ free_ker_of_isPseudoNullFree hdim π, fun hker ↦
    let ⟨_, _, _, _, hΦ, hΦπ, hπ⟩ := exists_short_free_resolution_of_forall_free_ker hker
    isPseudoNullFree_of_short_free_resolution hdim hΦ hΦπ hπ⟩

end RegularLocalDimTwo

end SyzygyFreeness

/-! ### Square free presentations of torsion pseudo-null-free modules -/

section SquareFreePresentation

/-- Over an integral domain $A$, an $A$-linear endomorphism $\Phi$ of a finitely generated free
$A$-module $F$ is injective if and only if $\det(\Phi) \neq 0$. -/
theorem endomorphism_injective_iff_det_ne_zero {A : Type u} [CommRing A] [IsDomain A]
    {F : Type w} [AddCommGroup F] [Module A F] [Module.Free A F] [Module.Finite A F]
    (Φ : F →ₗ[A] F) :
    Function.Injective Φ ↔ Φ.det ≠ 0 := by
  let b := Module.finBasis A F
  let M := LinearMap.toMatrix b b Φ
  have hmul (x : F) : b.equivFun (Φ x) = M.mulVec (b.equivFun x) := by
    change ⇑(b.repr (Φ x)) = M.mulVec ⇑(b.repr x)
    exact (LinearMap.toMatrix_mulVec_repr b b Φ x).symm
  have hinj : Function.Injective Φ ↔ Function.Injective M.mulVec := by
    refine ⟨fun hΦ u v huv ↦ ?_, fun hM x y hxy ↦ b.equivFun.injective (hM ?_)⟩
    · apply b.equivFun.symm.injective
      apply hΦ
      apply b.equivFun.injective
      rw [hmul, hmul, b.equivFun.apply_symm_apply, b.equivFun.apply_symm_apply, huv]
    · rw [← hmul, ← hmul, hxy]
  rw [hinj, Matrix.mulVec_injective_iff, Matrix.linearIndependent_col_iff,
    Matrix.nonsingular_iff_det_ne_zero, LinearMap.det_toMatrix]

section RegularLocalTorsion

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

/-- Over a regular local ring $A$ with $\dim(A) \le 2$, every finitely generated torsion
pseudo-null-free $A$-module $M$ admits a square length-one finite free resolution
$0 \to A^t \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$. -/
theorem exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree
    [IsRegularLocalRing A] (hdim : ringKrullDim A ≤ 2) [Module.Finite A M]
    (hT : Module.IsTorsion A M) [IsPseudoNullFree A M] :
    ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  obtain ⟨s, t, Φ, π, hΦ, hΦπ, hπ⟩ :=
    exists_short_free_resolution_of_isPseudoNullFree (M := M) hdim
  obtain ⟨hle, hsub⟩ := le_and_sub_eq_torsionFreeRank_of_short_free_resolution hΦ hΦπ hπ
  rw [hT.torsionFreeRank_eq_zero] at hsub
  obtain rfl : s = t := by omega
  exact ⟨s, Φ, π, hΦ, hΦπ, hπ⟩

/-- **Square free resolution criterion.** Over a regular local ring $A$ with $\dim(A) \le 2$, a
finitely generated $A$-module $M$ is both torsion and pseudo-null-free if and only if there exist
$t \in \mathbb{N}$ and an exact sequence
$0 \to A^t \xrightarrow{\Phi} A^t \xrightarrow{\pi} M \to 0$. -/
theorem isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution
    [IsRegularLocalRing A] (hdim : ringKrullDim A ≤ 2) [Module.Finite A M] :
    Module.IsTorsion A M ∧ IsPseudoNullFree A M ↔
      ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
        Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  refine ⟨fun ⟨hT, _⟩ ↦ exists_square_free_resolution_of_isTorsion_of_isPseudoNullFree hdim hT,
    fun ⟨t, Φ, π, hΦ, hΦπ, hπ⟩ ↦ ⟨?_, isPseudoNullFree_of_short_free_resolution hdim hΦ hΦπ hπ⟩⟩
  obtain ⟨-, hsub⟩ := le_and_sub_eq_torsionFreeRank_of_short_free_resolution hΦ hΦπ hπ
  rw [Nat.sub_self] at hsub
  exact torsionFreeRank_eq_zero_iff.mp hsub.symm

/-- **Determinant form of the square free resolution criterion.** Over a regular local ring $A$
with $\dim(A) \le 2$, a finitely generated $A$-module $M$ is both torsion and pseudo-null-free if
and only if there exist $t \in \mathbb{N}$, an endomorphism $\Phi : A^t \to A^t$ with
$\det(\Phi) \neq 0$, and a surjection $\pi : A^t \twoheadrightarrow M$ with
$\mathrm{im}(\Phi) = \ker(\pi)$. -/
theorem isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution_det_ne_zero
    [IsRegularLocalRing A] (hdim : ringKrullDim A ≤ 2) [Module.Finite A M] :
    Module.IsTorsion A M ∧ IsPseudoNullFree A M ↔
      ∃ (t : ℕ) (Φ : (Fin t → A) →ₗ[A] (Fin t → A)) (π : (Fin t → A) →ₗ[A] M),
        Φ.det ≠ 0 ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  rw [isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution hdim]
  simp_rw [endomorphism_injective_iff_det_ne_zero]

end RegularLocalTorsion

end SquareFreePresentation

/-! ### Specializations to Iwasawa modules over $O\llbracket X \rrbracket$ -/

section IwasawaPowerSeries

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {M : Type v} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]

/-- Over $\Lambda = O\llbracket X \rrbracket$ for a discrete valuation ring $O$, a finitely
generated $\Lambda$-module $M$ is pseudo-null-free if and only if it admits a length-one finite
free resolution $0 \to \Lambda^s \xrightarrow{\Phi} \Lambda^t \xrightarrow{\pi} M \to 0$. -/
theorem isPseudoNullFree_iff_exists_short_free_resolution_powerSeries :
    IsPseudoNullFree O⟦X⟧ M ↔
      ∃ (s t : ℕ) (Φ : (Fin s → O⟦X⟧) →ₗ[O⟦X⟧] (Fin t → O⟦X⟧)) (π : (Fin t → O⟦X⟧) →ₗ[O⟦X⟧] M),
        Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π :=
  isPseudoNullFree_iff_exists_short_free_resolution
    (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)).le

/-- Over $\Lambda = O\llbracket X \rrbracket$ for a discrete valuation ring $O$ with finite residue
field, a finitely generated $\Lambda$-module $M$ admits a length-one finite free resolution
$0 \to \Lambda^s \xrightarrow{\Phi} \Lambda^t \xrightarrow{\pi} M \to 0$ if and only if $M$
contains no nonzero finite $\Lambda$-submodule. -/
theorem exists_short_free_resolution_iff_forall_submodule_finite_eq_bot_powerSeries
    [Finite (ResidueField O)] :
    (∃ (s t : ℕ) (Φ : (Fin s → O⟦X⟧) →ₗ[O⟦X⟧] (Fin t → O⟦X⟧)) (π : (Fin t → O⟦X⟧) →ₗ[O⟦X⟧] M),
        Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π) ↔
      ∀ N : Submodule O⟦X⟧ M, Finite N → N = ⊥ :=
  isPseudoNullFree_iff_exists_short_free_resolution_powerSeries.symm.trans
    (isPseudoNullFree_iff_forall_submodule_finite_eq_bot
      (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)))

/-- Over $\Lambda = O\llbracket X \rrbracket$ for a discrete valuation ring $O$, a finitely
generated $\Lambda$-module $M$ is torsion and pseudo-null-free if and only if it admits an
injective square finite free resolution
$0 \to \Lambda^t \xrightarrow{\Phi} \Lambda^t \xrightarrow{\pi} M \to 0$. -/
theorem isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution_powerSeries :
    Module.IsTorsion O⟦X⟧ M ∧ IsPseudoNullFree O⟦X⟧ M ↔
      ∃ (t : ℕ) (Φ : (Fin t → O⟦X⟧) →ₗ[O⟦X⟧] (Fin t → O⟦X⟧)) (π : (Fin t → O⟦X⟧) →ₗ[O⟦X⟧] M),
        Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π :=
  isTorsion_and_isPseudoNullFree_iff_exists_square_free_resolution
    (TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)).le

end IwasawaPowerSeries

/-! ### Separation witnesses over $\mathbb{Z}_p\llbracket X \rrbracket$ -/

section PadicPowerSeriesSeparation

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the maximal ideal
$\mathfrak{m}_\Lambda = (p, X)$ is not a free $\Lambda$-module. -/
theorem not_free_maximalIdeal_padicPowerSeries (p : ℕ) [Fact p.Prime] :
    ¬ Module.Free ℤ_[p]⟦X⟧ (maximalIdeal ℤ_[p]⟦X⟧) := by
  intro hfree
  have hdim : ringKrullDim ℤ_[p]⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hprin : ¬ (maximalIdeal ℤ_[p]⟦X⟧).IsPrincipal :=
    not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
  exact hprin <| (Submodule.rank_le_one_iff_isPrincipal (maximalIdeal ℤ_[p]⟦X⟧)).mp <|
    (Submodule.rank_le (maximalIdeal ℤ_[p]⟦X⟧)).trans_eq (Module.rank_self ℤ_[p]⟦X⟧)

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the maximal ideal
$\mathfrak{m}_\Lambda = (p, X)$ sits in an explicit Koszul short free resolution
$0 \to \Lambda \xrightarrow{\Phi} \Lambda^2 \xrightarrow{\pi} \mathfrak{m}_\Lambda \to 0$. -/
theorem exists_koszul_free_resolution_maximalIdeal_padicPowerSeries (p : ℕ) [Fact p.Prime] :
    ∃ (Φ : (Fin 1 → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] (Fin 2 → ℤ_[p]⟦X⟧))
      (π : (Fin 2 → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] maximalIdeal ℤ_[p]⟦X⟧),
      Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  let a : ℤ_[p]⟦X⟧ := C (p : ℤ_[p])
  let b : ℤ_[p]⟦X⟧ := X
  have hmax : maximalIdeal ℤ_[p]⟦X⟧ = span {a, b} :=
    TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p
  have ha_mem : a ∈ maximalIdeal ℤ_[p]⟦X⟧ := hmax ▸ subset_span (by simp)
  have hb_mem : b ∈ maximalIdeal ℤ_[p]⟦X⟧ := hmax ▸ subset_span (by simp)
  have hb_ne : b ≠ 0 := X_ne_zero
  have hb_not_mem : b ∉ span {a} := by
    rw [← PadicInt.ker_map_toZMod, RingHom.mem_ker, map_X]
    exact X_ne_zero
  have hprime_a : (span {a}).IsPrime := PadicInt.isPrime_span_C_p
  let Φ : (Fin 1 → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] (Fin 2 → ℤ_[p]⟦X⟧) :=
    { toFun := fun u ↦ Fin.cons (-b * u 0) (fun _ ↦ a * u 0)
      map_add' := fun u v ↦ funext fun i ↦ by
        fin_cases i
        · change -b * (u 0 + v 0) = -b * u 0 + -b * v 0
          ring
        · change a * (u 0 + v 0) = a * u 0 + a * v 0
          ring
      map_smul' := fun r u ↦ funext fun i ↦ by
        fin_cases i
        · change -b * (r * u 0) = r * (-b * u 0)
          ring
        · change a * (r * u 0) = r * (a * u 0)
          ring }
  let π₀ : (Fin 2 → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ :=
    a • LinearMap.proj (0 : Fin 2) + b • LinearMap.proj (1 : Fin 2)
  have hπ₀_mem (v : Fin 2 → ℤ_[p]⟦X⟧) : π₀ v ∈ maximalIdeal ℤ_[p]⟦X⟧ :=
    add_mem (Ideal.mul_mem_right _ _ ha_mem) (Ideal.mul_mem_right _ _ hb_mem)
  let π : (Fin 2 → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] maximalIdeal ℤ_[p]⟦X⟧ :=
    π₀.codRestrict (maximalIdeal ℤ_[p]⟦X⟧) hπ₀_mem
  refine ⟨Φ, π, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro u hu
    have hu0 : -b * u 0 = 0 := by simpa [Φ] using congrFun hu 0
    refine funext fun i ↦ ?_
    fin_cases i
    exact (mul_eq_zero.mp hu0).resolve_left (neg_ne_zero.mpr hb_ne)
  · intro v
    rw [Set.mem_range, Subtype.ext_iff]
    change a * v 0 + b * v 1 = 0 ↔ ∃ u : Fin 1 → ℤ_[p]⟦X⟧, Φ u = v
    refine ⟨fun hrel ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hbv1 : b * v 1 ∈ span {a} :=
        mem_span_singleton.mpr ⟨-v 0, by linear_combination hrel⟩
      obtain ⟨c, hc⟩ := mem_span_singleton.mp ((hprime_a.mem_or_mem hbv1).resolve_left hb_not_mem)
      have hv0 : v 0 = -b * c := by
        have ha_ne : a ≠ 0 := by
          rw [ne_eq, map_eq_zero_iff _ C_injective]
          exact PadicInt.irreducible_p.ne_zero
        exact mul_left_cancel₀ ha_ne (by linear_combination hrel + b * hc.symm)
      refine ⟨fun _ ↦ c, funext fun i ↦ ?_⟩
      fin_cases i
      · exact hv0.symm
      · exact hc.symm
    · rw [← hu]
      change a * (-b * u 0) + b * (a * u 0) = 0
      ring
  · rintro ⟨z, hz⟩
    rw [hmax, mem_span_pair] at hz
    obtain ⟨u₀, u₁, rfl⟩ := hz
    refine ⟨Fin.cons u₀ (fun _ ↦ u₁), Subtype.ext ?_⟩
    change a * u₀ + b * u₁ = u₀ * a + u₁ * b
    ring

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the residue module
$\Lambda / \mathfrak{m}_\Lambda$ admits no length-one finite free resolution
$0 \to \Lambda^s \to \Lambda^t \to \Lambda / \mathfrak{m}_\Lambda \to 0$. -/
theorem not_exists_short_free_resolution_quotient_maximalIdeal_padicPowerSeries
    (p : ℕ) [Fact p.Prime] :
    ¬ ∃ (s t : ℕ) (Φ : (Fin s → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] (Fin t → ℤ_[p]⟦X⟧))
        (π : (Fin t → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ ⧸ maximalIdeal ℤ_[p]⟦X⟧),
        Function.Injective Φ ∧ Function.Exact Φ π ∧ Function.Surjective π := by
  rw [← isPseudoNullFree_iff_exists_short_free_resolution_powerSeries]
  have hmax : maximalIdeal ℤ_[p]⟦X⟧ = span {C (p : ℤ_[p]), X} :=
    TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p
  exact (Submodule.quotEquivOfEq _ _ hmax).isPseudoNullFree_iff.not.mpr
    (not_isPseudoNullFree_padicPowerSeries_quotient_C_p_X p)

end PadicPowerSeriesSeparation

end TauCeti.Iwasawa

end
