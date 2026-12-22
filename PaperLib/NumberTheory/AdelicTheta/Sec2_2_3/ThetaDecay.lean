/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaOperator
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Rapid Decay of Global Adelic Theta Functions over the Idele Class Group

This module proves the sharp rapid-decay and asymptotic estimates for the global adelic
`θ`-function `Φ_K(f) ∈ C(C_K, ℂ)` on both regions of the idele class group `C_K`:
* as `|g|_K → +∞` (the large-norm region `|g|_K ≥ 1`), `Φ_K(f)(g) = O(|g|_K^{-N})` for every
  `N : ℕ` (and more generally every `N : ℝ`);
* as `|g|_K → 0+` (the small-norm region `|g|_K ≤ 1`), by Tate's Adelic Riemann–Roch Theorem,
  `Φ_K(f)(g) - (|g|_K⁻¹ * (𝓕 f)(0) - f(0)) = O(|g|_K^N)` for every `N : ℕ`;
* for `f ∈ 𝒮₀(𝔸_K)` (i.e. `f 0 = 0` and `(𝓕 f) 0 = 0`), `Φ_K(f)(g)` is rapidly decreasing at both
  ends: for every `N : ℕ`, there exists `C ≥ 0` such that
  `‖Φ_K(f)(g)‖ ≤ C * min (|g|_K ^ (-N)) (|g|_K ^ N)` for all `g ∈ C_K`.

All estimates are also established **uniformly on bounded subsets** of the Schwartz–Bruhat space
`𝒮(𝔸_K)`: given a compactly-bounded family `B_∞ ⊂ 𝓢(mixedSpace K, ℂ)` (uniform bounds on all
Schwartz seminorms) and a finite-dimensional bounded family `B_f ⊂ TauCeti.localSchwartz 𝔸ᶠ[K]`
supported on finitely many cosets of a fixed fractional ideal closure `Î`, the decay constants
`C_N` depend only on `(B_∞, B_f)` and `N`, matching the seminorm-boundedness estimates of
Section 2.2.3.

## Main definitions

* `NumberField.AdelicTheta.radialIdele`: the radial scaling idele `r_t ∈ 𝕀_K` with archimedean
  coordinates all equal to `t ^ (1 / [K:ℚ])` and finite coordinates equal to `1`, having exact
  idele norm `t` (`ideleNorm_radialIdele`).
* `NumberField.AdelicTheta.IsBoundedArchSchwartz`: uniform Schwartz-seminorm boundedness for a
  subset `B_∞ ⊆ 𝓢(mixedSpace K, ℂ)`.
* `NumberField.AdelicTheta.IsBoundedFiniteSchwartz`: boundedness in a finite-dimensional coset
  subspace of `TauCeti.localSchwartz 𝔸ᶠ[K]`.

## Main results

* `NumberField.AdelicTheta.exists_compact_lift_normOne`: there exists a compact subset `W ⊂ 𝕀_K`
  surjecting onto `IdeleClassGroup.normOne K`.
* `NumberField.AdelicTheta.exists_bound_adelicTheta_rpow_of_one_le`: rapid decay as `|c|_K → +∞`,
  `‖Φ_K(f)(c)‖ ≤ C * |c|_K ^ (-N)` for all `c ∈ C_K` with `1 ≤ |c|_K`.
* `NumberField.AdelicTheta.exists_bound_adelicTheta_sub_boundary_of_le_one`: sharp asymptotic
  estimate as `|c|_K → 0+`,
  `‖Φ_K(f)(c) - (|c|_K⁻¹ * (𝓕 f)(0) - f(0))‖ ≤ C * |c|_K ^ N` for `|c|_K ≤ 1`.
* `NumberField.AdelicTheta.exists_bound_adelicTheta_two_sided_of_mem_adelicSchwartzZero`:
  two-sided rapid decay on `𝒮₀(𝔸_K)`:
  `‖Φ_K(f)(c)‖ ≤ C * min (|c|_K ^ (-(N : ℤ))) (|c|_K ^ (N : ℤ))` for all `c ∈ C_K`.
* `NumberField.AdelicTheta.exists_uniform_bound_adelicTheta_largeNorm`: uniform rapid-decay
  estimates over bounded tensor sets `B_∞ ⊗ B_f` (and their convex circled hulls).
* `NumberField.AdelicTheta.continuous_tsum_norm_idealLattice`: continuity of
  `f_∞ ↦ ∑' ξ : I \ {0}, ‖f_∞ (σ(ξ) * g_∞)‖` on `𝓢(mixedSpace K, ℂ)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open scoped BigOperators ENNReal NNReal NumberField NumberField.AdeleRing Pointwise Real
  SchwartzMap nonZeroDivisors

namespace NumberField.AdelicTheta

attribute [local instance] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

/-! ### Part 1: Radial scaling ideles and compact lifts of `C_K¹` -/

/-- The radial scaling idele `r_t ∈ 𝕀_K` associated to `t : ℝ≥0ˣ`: at every infinite place `w`,
its coordinate is the positive real scalar `t ^ (1 / [K:ℚ])`, and at every finite place its
coordinate is `1`. Its idele norm is `t` (`ideleNorm_radialIdele`). -/
def radialIdele (t : ℝ≥0ˣ) : IdeleGroup (𝓞 K) K :=
  let s : ℝ := ((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr t.ne_zero.bot_lt) _
  have hs_ne : s ≠ 0 := hs_pos.ne'
  ideleOfUnits
    (fun w : InfinitePlace K ↦ Units.map (Completion.ofReal w).toMonoidHom (Units.mk0 s hs_ne))
    (fun _ ↦ 1)
    (Filter.Eventually.of_forall fun v ↦ (v.adicCompletionIntegers K).units.one_mem)

/-- The finite part of `radialIdele K t` is `1`. -/
@[simp]
theorem toFiniteIdele_radialIdele (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (radialIdele K t) = 1 := by
  apply Units.ext
  apply FiniteAdeleRing.ext K
  intro v
  rw [IdeleGroup.coe_toFiniteIdele, Units.val_one]
  rw [← HeightOneSpectrum.coe_ideleFiniteCoord]
  simp [radialIdele]

/-- At each infinite place `w`, `radialIdele K t` acts on `mixedSpace K` by scalar multiplication
by `t ^ (1 / [K:ℚ])`. -/
theorem ringEquiv_mixedSpace_radialIdele (t : ℝ≥0ˣ) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((radialIdele K t : 𝔸[K]).1) =
      (((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) • (1 : mixedSpace K) := by
  set s : ℝ := ((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  ext w
  · rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [← InfinitePlace.coe_ideleInfiniteCoord]
    simp [radialIdele, s]
  · rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    simp only [Prod.smul_snd, Pi.smul_apply, Complex.real_smul]
    rw [← InfinitePlace.coe_ideleInfiniteCoord]
    simp [radialIdele, s]

/-- Multiplication by `radialIdele K t` scales the mixed-space norm by `t ^ (1 / [K:ℚ])`. -/
theorem norm_mul_radialIdele (t : ℝ≥0ˣ) (x : mixedSpace K) :
    ‖x * InfiniteAdeleRing.ringEquiv_mixedSpace K ((radialIdele K t : 𝔸[K]).1)‖ =
      ((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) * ‖x‖ := by
  rw [ringEquiv_mixedSpace_radialIdele, mul_smul_comm, mul_one, _root_.norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr t.ne_zero.bot_lt) _)]

/-- The idele norm of `radialIdele K t` is `t`. -/
@[simp]
theorem ideleNorm_radialIdele (t : ℝ≥0ˣ) : ideleNorm (radialIdele K t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_ideleNorm]
  have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(v.ideleFiniteCoord (radialIdele K t) : v.adicCompletion K)‖) = 1 := by
    have h1 : ∀ v : HeightOneSpectrum (𝓞 K),
        ‖(v.ideleFiniteCoord (radialIdele K t) : v.adicCompletion K)‖ = 1 := fun v ↦ by
      simp [radialIdele]
    rw [finprod_congr h1, finprod_one]
  rw [hfin, mul_one]
  set s : ℝ := ((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  have ht_pos : (0 : ℝ) < (t : ℝ≥0) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
  have hinf : ∀ w : InfinitePlace K,
      completionNormalizedAbsValue w (w.ideleInfiniteCoord (radialIdele K t)) = s ^ w.mult := by
    intro w
    simp only [radialIdele, ideleInfiniteCoord_ideleOfUnits, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mk0,
      completionNormalizedAbsValue_ofReal, abs_of_pos hs_pos, s]
  rw [Finset.prod_congr rfl fun w _ ↦ hinf w, Finset.prod_pow_eq_pow_sum]
  have hsum_mult : ∑ w : InfinitePlace K, w.mult = Module.finrank ℚ K := by
    rw [InfinitePlace.sum_mult_eq]
  rw [hsum_mult, ← Real.rpow_natCast s, ← Real.rpow_mul ht_pos.le]
  have hdeg : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [inv_mul_cancel₀ hdeg, Real.rpow_one]

/-- Every compact subset of `IdeleClassGroup (𝓞 K) K` is contained in the image of a compact
subset of `IdeleGroup (𝓞 K) K`. In particular, there is a compact subset `W ⊂ 𝕀_K` surjecting onto
`IdeleClassGroup.normOne K`. -/
theorem exists_compact_lift_normOne :
    ∃ W : Set (IdeleGroup (𝓞 K) K), IsCompact W ∧
      ∀ c : IdeleClassGroup (𝓞 K) K, c ∈ IdeleClassGroup.normOne K →
        ∃ g ∈ W, (g : IdeleClassGroup (𝓞 K) K) = c := by
  have hloc : ∀ c : IdeleClassGroup (𝓞 K) K,
      ∃ (U : Set (IdeleGroup (𝓞 K) K)), IsCompact U ∧
        ((QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ''
          interior U) ∈ 𝓝 c := by
    intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨U, hUc, hU_nhds⟩ := exists_compact_mem_nhds g
    refine ⟨U, hUc, ?_⟩
    have hopen : IsOpen ((QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ''
        interior U) :=
      QuotientGroup.isOpenMap_coe (interior U) isOpen_interior
    exact hopen.mem_nhds ⟨g, mem_interior_iff_mem_nhds.mpr hU_nhds, rfl⟩
  choose U hUc hU_nhds using hloc
  obtain ⟨t, -, ht⟩ := (IdeleClassGroup.isCompact_normOne K).elim_nhds_subcover
    (fun c ↦ (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) '' interior (U c))
    (fun c _ ↦ hU_nhds c)
  refine ⟨⋃ c ∈ t, U c, t.isCompact_biUnion fun c _ ↦ hUc c, fun c hc ↦ ?_⟩
  obtain ⟨c₀, hc₀t, g, hg_int, hgc⟩ := Set.mem_iUnion₂.mp (ht hc)
  exact ⟨g, Set.mem_biUnion hc₀t (interior_subset hg_int), hgc⟩

/-- **Decomposition of arbitrary idele classes**: there exists a compact set `W ⊂ 𝕀_K` such that
every `c ∈ C_K` admits a lift `g = w * radialIdele K (ideleClassNorm c)` with `w ∈ W`. -/
theorem exists_compact_radial_lift :
    ∃ W : Set (IdeleGroup (𝓞 K) K), IsCompact W ∧
      ∀ c : IdeleClassGroup (𝓞 K) K,
        ∃ w ∈ W, ((w * radialIdele K (ideleClassNorm c) : IdeleGroup (𝓞 K) K) :
          IdeleClassGroup (𝓞 K) K) = c := by
  obtain ⟨W, hW, hWcov⟩ := exists_compact_lift_normOne K
  refine ⟨W, hW, fun c ↦ ?_⟩
  set t : ℝ≥0ˣ := ideleClassNorm c
  set c₁ : IdeleClassGroup (𝓞 K) K := c * ((radialIdele K t : IdeleClassGroup (𝓞 K) K))⁻¹
  have hc₁ : c₁ ∈ IdeleClassGroup.normOne K := by
    rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv, ideleClassNorm_mk, ideleNorm_radialIdele,
      mul_inv_cancel]
  obtain ⟨w, hwW, hwc₁⟩ := hWcov c₁ hc₁
  refine ⟨w, hwW, ?_⟩
  rw [QuotientGroup.mk_mul, hwc₁, inv_mul_cancel_right]

/-! ### Part 2: Uniform bounds on compact subsets of `𝕀_K` and large-norm rapid decay -/

/-- A subset `B_∞ ⊆ 𝓢(mixedSpace K, ℂ)` is bounded (in the Fréchet topology of Schwartz space)
if every Schwartz seminorm is uniformly bounded on `B_∞`. -/
def IsBoundedArchSchwartz (B_inf : Set 𝓢(mixedSpace K, ℂ)) : Prop :=
  ∀ k m : ℕ, ∃ M : ℝ, ∀ f ∈ B_inf, SchwartzMap.seminorm ℝ k m f ≤ M

/-- Unfolding lemma for `IsBoundedArchSchwartz`. -/
theorem isBoundedArchSchwartz_iff {B_inf : Set 𝓢(mixedSpace K, ℂ)} :
    IsBoundedArchSchwartz K B_inf ↔
      ∀ k m : ℕ, ∃ M : ℝ, ∀ f ∈ B_inf, SchwartzMap.seminorm ℝ k m f ≤ M :=
  Iff.rfl

/-- A subset `B_f ⊆ TauCeti.localSchwartz 𝔸ᶠ[K]` is bounded if all its elements are supported in
a fixed finite union of cosets `a + Î` (`a ∈ s`, `I` an invertible fractional ideal) with uniformly
bounded coefficients. -/
def IsBoundedFiniteSchwartz (B_fin : Set (𝔸ᶠ[K] → ℂ)) : Prop :=
  ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : Finset K) (M : ℝ), 0 ≤ M ∧
    ∀ f ∈ B_fin, ∃ c : K → ℂ, (∀ x ∈ s, ‖c x‖ ≤ M) ∧
      ∀ a : 𝔸ᶠ[K], f a = ∑ x ∈ s, c x *
        (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ)) a)

/-- Unfolding lemma for `IsBoundedFiniteSchwartz`. -/
theorem isBoundedFiniteSchwartz_iff {B_fin : Set (𝔸ᶠ[K] → ℂ)} :
    IsBoundedFiniteSchwartz K B_fin ↔
      ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : Finset K) (M : ℝ), 0 ≤ M ∧
        ∀ f ∈ B_fin, ∃ c : K → ℂ, (∀ x ∈ s, ‖c x‖ ≤ M) ∧
          ∀ a : 𝔸ᶠ[K], f a = ∑ x ∈ s, c x *
            (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
              (fun _ ↦ (1 : ℂ)) a) :=
  Iff.rfl

/-- Any singleton `{f_∞}` is bounded in `𝓢(mixedSpace K, ℂ)`. -/
theorem isBoundedArchSchwartz_singleton (f_inf : 𝓢(mixedSpace K, ℂ)) :
    IsBoundedArchSchwartz K {f_inf} :=
  fun k m ↦ ⟨SchwartzMap.seminorm ℝ k m f_inf, fun _ h ↦ h ▸ le_rfl⟩

/-- Any singleton `{f_f}` with `f_f ∈ TauCeti.localSchwartz 𝔸ᶠ[K]` is bounded. -/
theorem isBoundedFiniteSchwartz_singleton {f_fin : 𝔸ᶠ[K] → ℂ}
    (hf : f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K]) :
    IsBoundedFiniteSchwartz K {f_fin} := by
  obtain ⟨I, s, c, _, hdecomp⟩ := exists_coset_indicator_decomp_of_mem_localSchwartz hf
  refine ⟨I, s, ∑ x ∈ s, ‖c x‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun g hg ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hg
  subst hg
  exact ⟨c, fun x hx ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hx, hdecomp⟩

/-- Helper: on a compact subset `W ⊂ 𝕀_K`, all elements `g ∈ W` have finite coordinates bounded
in a single fractional ideal, i.e., there exists an invertible fractional ideal `L` such that
`g_f * ξ ∈ a + Î` and `g ∈ W` implies `ξ ∈ L`. -/
private lemma exists_ideal_of_isCompact_coset (W : Set (IdeleGroup (𝓞 K) K)) (hW : IsCompact W)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : K) :
    ∃ L : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ g ∈ W, ∀ ξ : K,
      algebraMap K 𝔸ᶠ[K] ξ * (g : 𝔸[K]).2 ∈
        (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) →
      ξ ∈ (L : FractionalIdeal (𝓞 K)⁰ K) := by
  -- For each `g₀ ∈ W`, pick an open neighborhood `U(g₀)` and an ideal `L(g₀)`.
  have hloc : ∀ g₀ : IdeleGroup (𝓞 K) K, ∃ (U : Set (IdeleGroup (𝓞 K) K))
      (L₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ), IsOpen U ∧ g₀ ∈ U ∧
      ∀ g ∈ U, ∀ ξ : K,
        algebraMap K 𝔸ᶠ[K] ξ * (g : 𝔸[K]).2 ∈
          (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) →
        ξ ∈ (L₀ : FractionalIdeal (𝓞 K)⁰ K) := by
    intro g₀
    let Wf : Set (IdeleGroup (𝓞 K) K) :=
      {g | (g₀⁻¹ * g : IdeleGroup (𝓞 K) K).val.2 ∈ integralAdeles (𝓞 K) K ∧
        ((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K).val.2 ∈ integralAdeles (𝓞 K) K}
    have hWf_open : IsOpen Wf := by
      have h1 : Continuous fun g : IdeleGroup (𝓞 K) K ↦
          ((g₀⁻¹ * g : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 :=
        continuous_snd.comp (Units.continuous_val.comp (continuous_const.mul continuous_id))
      have h2 : Continuous fun g : IdeleGroup (𝓞 K) K ↦
          (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 :=
        continuous_snd.comp (Units.continuous_coe_inv.comp (continuous_const.mul continuous_id))
      exact ((isOpen_integralAdeles (𝓞 K) K).preimage h1).inter
        ((isOpen_integralAdeles (𝓞 K) K).preimage h2)
    have hg₀_Wf : g₀ ∈ Wf := by
      refine ⟨?_, ?_⟩ <;> simp [(integralAdeles (𝓞 K) K).one_mem]
    -- Find `J` containing `a + Î`.
    obtain ⟨J, hJ_sub⟩ : ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
        (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) ⊆
          (finiteIdealHat K J : Set 𝔸ᶠ[K]) := by
      by_cases ha0 : a = 0
      · refine ⟨I, ?_⟩
        rintro y ⟨u, hu, rfl⟩
        simpa [ha0] using hu
      · obtain ⟨d₁, a₁, hd₁, ha₁⟩ :=
          FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 K)⁰ K)
        obtain ⟨⟨d₂, hd₂⟩, ha₂⟩ :=
          IsLocalization.exist_integer_multiples_of_finset (𝓞 K)⁰ ({a} : Finset K)
        have hd₁_ne : algebraMap (𝓞 K) K d₁ ≠ 0 := by
          rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
        have hd₂_ne : algebraMap (𝓞 K) K d₂ ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd₂
        have hd_ne : (algebraMap (𝓞 K) K d₁ * algebraMap (𝓞 K) K d₂)⁻¹ ≠ 0 :=
          inv_ne_zero (mul_ne_zero hd₁_ne hd₂_ne)
        let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
          toPrincipalIdeal (𝓞 K) K (Units.mk0 _ hd_ne)
        have hJ_coe : (J : FractionalIdeal (𝓞 K)⁰ K) =
            FractionalIdeal.spanSingleton (𝓞 K)⁰
              (algebraMap (𝓞 K) K d₁ * algebraMap (𝓞 K) K d₂)⁻¹ :=
          coe_toPrincipalIdeal _
        have ha_mem : a ∈ (J : FractionalIdeal (𝓞 K)⁰ K) := by
          obtain ⟨b, hb⟩ := ha₂ a (Finset.mem_singleton_self a)
          rw [hJ_coe, FractionalIdeal.mem_spanSingleton]
          refine ⟨d₁ * b, ?_⟩
          rw [Algebra.smul_def, map_mul]
          have hb' : algebraMap (𝓞 K) K d₂ * a = algebraMap (𝓞 K) K b := by
            simpa [Algebra.smul_def] using hb.symm
          field_simp [hd₁_ne, hd₂_ne]
          exact hb'.symm
        have hI_le : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J := by
          rw [ha₁, hJ_coe, mul_inv, map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰)]
          have hd₂_le : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₂)⁻¹ := by
            rw [FractionalIdeal.one_le, FractionalIdeal.mem_spanSingleton]
            exact ⟨d₂, by rw [Algebra.smul_def, mul_inv_cancel₀ hd₂_ne]⟩
          calc FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₁)⁻¹ *
                (a₁ : FractionalIdeal (𝓞 K)⁰ K)
              ≤ FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₁)⁻¹ * 1 :=
                mul_le_mul' le_rfl FractionalIdeal.coeIdeal_le_one
            _ ≤ FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₁)⁻¹ *
                  FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d₂)⁻¹ :=
                mul_le_mul' le_rfl hd₂_le
        refine ⟨J, ?_⟩
        rintro y ⟨u, hu, rfl⟩
        exact add_mem ((algebraMap_mem_finiteIdealHat_iff J a).mpr ha_mem)
          (finiteIdealHat_mono hI_le hu)
    refine ⟨Wf, toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K g₀⁻¹) * J, hWf_open, hg₀_Wf,
      fun g hg ξ hξ ↦ ?_⟩
    have hξJ : algebraMap K 𝔸ᶠ[K] ξ * (g : 𝔸[K]).2 ∈ finiteIdealHat K J := hJ_sub hξ
    have hunit : (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 ∈ integralAdeles (𝓞 K) K := hg.2
    have hprod_eq : (g₀ : 𝔸[K]).2 * algebraMap K 𝔸ᶠ[K] ξ =
        (algebraMap K 𝔸ᶠ[K] ξ * (g : 𝔸[K]).2) *
          (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 := by
      have h2 : (g : 𝔸[K]).2 * (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 = (g₀ : 𝔸[K]).2 := by
        change ((g * (g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 = (g₀ : 𝔸[K]).2
        simp [mul_inv_rev]
      calc (g₀ : 𝔸[K]).2 * algebraMap K 𝔸ᶠ[K] ξ
          = algebraMap K 𝔸ᶠ[K] ξ * (g₀ : 𝔸[K]).2 := mul_comm _ _
        _ = algebraMap K 𝔸ᶠ[K] ξ *
              ((g : 𝔸[K]).2 * (((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2) := by rw [h2]
        _ = _ := by ring
    have hg₀ξ : (g₀ : 𝔸[K]).2 * algebraMap K 𝔸ᶠ[K] ξ ∈ finiteIdealHat K J := by
      rw [hprod_eq, mem_finiteIdealHat_iff]
      intro v
      rw [FiniteAdeleRing.mul_apply, map_mul]
      have h1 := (mem_finiteIdealHat_iff.mp hξJ) v
      have h2 : Valued.v ((((g₀⁻¹ * g)⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 v) ≤ 1 := by
        have hmem := mem_integralAdeles.mp hunit v
        rwa [mem_adicCompletionIntegers] at hmem
      exact (mul_le_mul' h1 h2).trans_eq (mul_one _)
    rw [← algebraMap_mem_finiteIdealHat_iff _ ξ]
    have heq2 : algebraMap K 𝔸ᶠ[K] ξ =
        (IdeleGroup.toFiniteIdele (𝓞 K) K g₀⁻¹ : 𝔸ᶠ[K]) *
          ((g₀ : 𝔸[K]).2 * algebraMap K 𝔸ᶠ[K] ξ) := by
      have hinv : (IdeleGroup.toFiniteIdele (𝓞 K) K g₀⁻¹ : 𝔸ᶠ[K]) * (g₀ : 𝔸[K]).2 = 1 := by
        rw [IdeleGroup.coe_toFiniteIdele]
        change ((g₀⁻¹ * g₀ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 = 1
        simp
      rw [← mul_assoc, hinv, one_mul]
    rw [heq2]
    exact (mul_mem_finiteIdealHat_iff _ J _).mpr hg₀ξ
  choose U L₀ hU_open hU_mem hU_L using hloc
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover U hU_open fun g _ ↦ Set.mem_iUnion.mpr ⟨g, hU_mem g⟩
  -- Find a common super-ideal `L` containing every `L₀ g` for `g ∈ t` by clearing denominators.
  have hsuper : ∀ g : IdeleGroup (𝓞 K) K,
      ∃ d : 𝓞 K, d ≠ 0 ∧ (L₀ g : FractionalIdeal (𝓞 K)⁰ K) ≤
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d)⁻¹ := fun g ↦ by
    obtain ⟨d, a₁, hd, ha₁⟩ :=
      FractionalIdeal.exists_eq_spanSingleton_mul (L₀ g : FractionalIdeal (𝓞 K)⁰ K)
    refine ⟨d, hd, ?_⟩
    rw [ha₁]
    exact (mul_le_mul' le_rfl FractionalIdeal.coeIdeal_le_one).trans_eq (mul_one _)
  choose d hd_ne hd_le using hsuper
  let D : 𝓞 K := ∏ g ∈ t, d g
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hd_ne g
  have hD_map : algebraMap (𝓞 K) K D ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
  let L : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    toPrincipalIdeal (𝓞 K) K (Units.mk0 (algebraMap (𝓞 K) K D)⁻¹ (inv_ne_zero hD_map))
  have hL_coe : (L : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K D)⁻¹ :=
    coe_toPrincipalIdeal _
  refine ⟨L, fun g hgW ξ hξ ↦ ?_⟩
  obtain ⟨g₀, hg₀t, hgg₀⟩ := Set.mem_iUnion₂.mp (ht hgW)
  have hξ₀ : ξ ∈ (L₀ g₀ : FractionalIdeal (𝓞 K)⁰ K) := hU_L g₀ g hgg₀ ξ hξ
  have hle : (L₀ g₀ : FractionalIdeal (𝓞 K)⁰ K) ≤ L := by
    refine (hd_le g₀).trans ?_
    rw [hL_coe, FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_spanSingleton]
    refine ⟨∏ g ∈ t.erase g₀, d g, ?_⟩
    rw [Algebra.smul_def]
    have hsplit : D = d g₀ * ∏ g ∈ t.erase g₀, d g := (Finset.mul_prod_erase t d hg₀t).symm
    have hd₀_map : algebraMap (𝓞 K) K (d g₀) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
      exact hd_ne g₀
    rw [hsplit, map_mul, mul_inv]
    have hprod_ne : algebraMap (𝓞 K) K (∏ g ∈ t.erase g₀, d g) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
      exact Finset.prod_ne_zero_iff.mpr fun g _ ↦ hd_ne g
    field_simp [hd₀_map, hprod_ne]
  exact hle hξ₀

/-- Helper: positive lower bound on `‖ℓ‖` for nonzero elements `ℓ` of a discrete lattice in
`mixedSpace K`. -/
private lemma exists_pos_le_norm_of_discrete (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] :
    ∃ δ > 0, ∀ ℓ : L, ℓ ≠ 0 → δ ≤ ‖(ℓ : mixedSpace K)‖ := by
  obtain ⟨δ_sq, hδ_sq_pos, hδ_sq⟩ := exists_pos_le_mixedInner L
  set δ : ℝ := Real.sqrt (δ_sq / (Fintype.card (InfinitePlace K) : ℝ))
  have hcard_pos : (0 : ℝ) < (Fintype.card (InfinitePlace K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨δ, Real.sqrt_pos.mpr (div_pos hδ_sq_pos hcard_pos), fun ℓ hℓ ↦ ?_⟩
  have hinner : δ_sq ≤ mixedInner K (ℓ : mixedSpace K) (ℓ : mixedSpace K) := hδ_sq ℓ hℓ
  have hle_sum : mixedInner K (ℓ : mixedSpace K) (ℓ : mixedSpace K) ≤
      (Fintype.card (InfinitePlace K) : ℝ) * ‖(ℓ : mixedSpace K)‖ ^ 2 := by
    rw [mixedInner_self_eq_sum]
    calc ∑ w : InfinitePlace K, normAtPlace w (ℓ : mixedSpace K) ^ 2
        ≤ ∑ _w : InfinitePlace K, ‖(ℓ : mixedSpace K)‖ ^ 2 := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hw : normAtPlace w (ℓ : mixedSpace K) ≤ ‖(ℓ : mixedSpace K)‖ := by
            rw [norm_eq_sup'_normAtPlace]
            exact Finset.le_sup' (fun v ↦ normAtPlace v (ℓ : mixedSpace K)) (Finset.mem_univ w)
          exact pow_le_pow_left₀ (normAtPlace_nonneg w _) hw 2
      _ = (Fintype.card (InfinitePlace K) : ℝ) * ‖(ℓ : mixedSpace K)‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : δ_sq / (Fintype.card (InfinitePlace K) : ℝ) ≤ ‖(ℓ : mixedSpace K)‖ ^ 2 := by
    rw [div_le_iff₀ hcard_pos]
    linarith
  calc δ = Real.sqrt (δ_sq / (Fintype.card (InfinitePlace K) : ℝ)) := rfl
    _ ≤ Real.sqrt (‖(ℓ : mixedSpace K)‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖(ℓ : mixedSpace K)‖ := Real.sqrt_sq (norm_nonneg _)

/-- **Core large-norm rapid-decay estimate on a pure coset**:
for any invertible fractional ideal `I`, `a : K`, any bounded archimedean family
`B_inf ⊆ 𝓢(mixedSpace K, ℂ)`, and any natural exponent `N : ℕ`, there exists `C ≥ 0` such that
for every `f_inf ∈ B_inf` and every idele `g ∈ 𝕀_K` with `1 ≤ |g|_K`,
`∑' ξ : Kˣ, ‖(f_inf ⊗ 1_{a + Î})(ξ * g)‖ ≤ C * |g|_K ^ (-N)`. -/
theorem exists_bound_tsum_norm_pureTensor_coset_largeNorm
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : K)
    {B_inf : Set 𝓢(mixedSpace K, ℂ)} (hB : IsBoundedArchSchwartz K B_inf) (N : ℕ) :
    ∃ C ≥ 0, ∀ f_inf ∈ B_inf, ∀ g : IdeleGroup (𝓞 K) K,
      1 ≤ ((ideleNorm g : ℝ≥0) : ℝ) →
      (∑' ξ : Kˣ, ‖adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖) ≤
      C * ((ideleNorm g : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨W, hW, hWcov⟩ := exists_compact_radial_lift K
  obtain ⟨L, hL⟩ := exists_ideal_of_isCompact_coset K W hW I a
  let e_inv : IdeleGroup (𝓞 K) K → mixedSpace K :=
    fun w ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K ((w⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).1
  have he_inv_cont : Continuous e_inv :=
    (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
      (continuous_fst.comp Units.continuous_coe_inv)
  obtain ⟨R₀, hR₀⟩ := (hW.image (continuous_norm.comp he_inv_cont)).bddAbove
  set R : ℝ := max 1 R₀
  have hR_ge1 : 1 ≤ R := le_max_left 1 R₀
  have hR_bound : ∀ w ∈ W, ‖e_inv w‖ ≤ R := fun w hw ↦
    (hR₀ ⟨w, hw, rfl⟩).trans (le_max_right 1 R₀)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_le_norm_of_discrete K (idealLattice K L)
  set d : ℕ := Module.finrank ℚ K
  set k : ℕ := finrank ℤ (idealLattice K L) + 1
  set p : ℕ := d * N
  set m : ℕ := p + k
  obtain ⟨M₀, hM₀⟩ := hB m 0
  set M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left 0 M₀
  have hM_bound : ∀ f_inf ∈ B_inf, ∀ y : mixedSpace K, ‖y‖ ^ m * ‖f_inf y‖ ≤ M := fun f hf y ↦ by
    have h1 := f.le_seminorm ℝ m 0 y
    rw [norm_iteratedFDeriv_zero] at h1
    exact h1.trans ((hM₀ f hf).trans (le_max_right 0 M₀))
  have hlat_sum : Summable fun ℓ : idealLattice K L ↦ ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹ :=
    ZLattice.summable_one_add_norm_pow_inv (idealLattice K L) (r := k) (by omega)
  set S₀ : ℝ := ∑' ℓ : idealLattice K L, ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹
  have hS₀_nonneg : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by positivity
  set C : ℝ := M * R ^ m * (δ⁻¹) ^ p * (1 + δ⁻¹) ^ k * S₀
  refine ⟨C, by positivity, fun f_inf hf_inf g hg1 ↦ ?_⟩
  set t : ℝ≥0ˣ := ideleNorm g
  have ht_ge1 : 1 ≤ ((t : ℝ≥0) : ℝ) := hg1
  have ht_pos : (0 : ℝ) < (t : ℝ≥0) := lt_of_lt_of_le zero_lt_one ht_ge1
  obtain ⟨w, hwW, hwc⟩ := hWcov (g : IdeleClassGroup (𝓞 K) K)
  have ht_eq : ideleClassNorm (g : IdeleClassGroup (𝓞 K) K) = t := ideleClassNorm_mk g
  rw [ht_eq] at hwc
  have hrel : (w * radialIdele K t)⁻¹ * g ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
    QuotientGroup.eq.mp hwc
  obtain ⟨u, hu⟩ := hrel
  have hg_eq : g = w * radialIdele K t * IdeleGroup.unitEmbedding (𝓞 K) K u := by
    rw [hu, mul_inv_cancel_left]
  have hreindex : (∑' ξ : Kˣ, ‖adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖) =
      ∑' ξ : Kˣ, ‖adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ)))
        (algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]))‖ := by
    let eU : Kˣ ≃ Kˣ := Equiv.mulRight u⁻¹
    rw [← eU.tsum_eq]
    refine tsum_congr fun ξ ↦ ?_
    congr 2
    have heξ : (eU ξ : Kˣ) = ξ * u⁻¹ := rfl
    rw [heξ, hg_eq, Units.val_mul, Units.val_mul, IdeleGroup.val_unitEmbedding_apply, map_mul]
    have hinv : algebraMap K 𝔸[K] ((u⁻¹ : Kˣ) : K) * algebraMap K 𝔸[K] (u : K) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    calc algebraMap K 𝔸[K] (ξ : K) * algebraMap K 𝔸[K] ((u⁻¹ : Kˣ) : K) *
            (((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]) * algebraMap K 𝔸[K] (u : K))
        = algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]) *
            (algebraMap K 𝔸[K] ((u⁻¹ : Kˣ) : K) * algebraMap K 𝔸[K] (u : K)) := by ring
      _ = algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]) := by
          rw [hinv, mul_one]
  rw [hreindex]
  set s : ℝ := ((t : ℝ≥0) : ℝ) ^ ((d : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
  have hs_pow : s ^ p = ((t : ℝ≥0) : ℝ) ^ N := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
    rw [← Real.rpow_natCast s, ← Real.rpow_mul ht_pos.le]
    have hexp : (d : ℝ)⁻¹ * (p : ℝ) = (N : ℝ) := by
      simp only [p, Nat.cast_mul]
      field_simp [hd_ne]
    rw [hexp, Real.rpow_natCast]
  have hs_ge1 : 1 ≤ s := Real.one_le_rpow ht_ge1 (by positivity)
  have hind_mem : (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
      (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
    TauCeti.localSchwartz_indicator_isCompact_isOpen
      ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
      ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
  have hsum_lhs : Summable fun ξ : Kˣ ↦ ‖adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ)))
      (algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]))‖ := by
    simpa using summable_norm_adelicSchwartz_units_mul_add K
      (adelicPureTensor_mem_adelicSchwartz K f_inf hind_mem) (w * radialIdele K t) 0
  set α : ℝ := M * R ^ m * (δ⁻¹) ^ p * (1 + δ⁻¹) ^ k * ((t : ℝ≥0) : ℝ) ^ (-(N : ℤ))
  have hα_nonneg : 0 ≤ α := by positivity
  let maj : Kˣ → ℝ := fun ξ ↦
    (L : Set K).indicator (fun η ↦ α * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) (ξ : K)
  have hK_sum : Summable fun ξ : K ↦
      (L : Set K).indicator (fun η ↦ α * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) ξ := by
    rw [← summable_subtype_iff_indicator (s := (L : Set K))]
    have hlat_α : Summable fun x : (L : FractionalIdeal (𝓞 K)⁰ K) ↦
        α * ((1 + ‖((idealEquivIdealLattice K L x : idealLattice K L) : mixedSpace K)‖) ^ k)⁻¹ :=
      (idealEquivIdealLattice K L).summable_iff.mpr (hlat_sum.mul_left α)
    refine hlat_α.congr fun x ↦ ?_
    change α * ((1 + ‖((idealEquivIdealLattice K L x : idealLattice K L) : mixedSpace K)‖) ^ k)⁻¹ =
      α * ((1 + ‖mixedEmbedding K x.val‖) ^ k)⁻¹
    rw [coe_idealEquivIdealLattice]
  have hmaj_sum : Summable maj := hK_sum.comp_injective Units.val_injective
  have hpt : ∀ ξ : Kˣ,
      ‖adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ)))
        (algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]))‖ ≤
      maj ξ := by
    intro ξ
    have hsnd :
        (algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K])).2 =
        algebraMap K 𝔸ᶠ[K] (ξ : K) * (w : 𝔸[K]).2 := by
      have hrf : ((radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 = 1 := by
        rw [← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_radialIdele, Units.val_one]
      change algebraMap K 𝔸ᶠ[K] (ξ : K) * ((w : 𝔸[K]).2 * ((radialIdele K t : 𝔸[K]).2)) = _
      rw [hrf, mul_one]
    by_cases hfin : algebraMap K 𝔸ᶠ[K] (ξ : K) * (w : 𝔸[K]).2 ∈
        (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])
    · have hξL : (ξ : K) ∈ (L : FractionalIdeal (𝓞 K)⁰ K) := hL w hwW (ξ : K) hfin
      let ℓ : idealLattice K L :=
        ⟨mixedEmbedding K (ξ : K), (mixedEmbedding.mem_idealLattice K L).mpr ⟨ξ.val, hξL, rfl⟩⟩
      have hℓ_ne : ℓ ≠ 0 := by
        intro h0
        have hval : mixedEmbedding K (ξ : K) = mixedEmbedding K 0 := by
          rw [map_zero]
          exact congrArg Subtype.val h0
        exact ξ.ne_zero (mixedEmbedding_injective K hval)
      have hδ_ξ : δ ≤ ‖mixedEmbedding K (ξ : K)‖ := hδ_le ℓ hℓ_ne
      set w_inf : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K (w : 𝔸[K]).1
      set r_inf : mixedSpace K :=
        InfiniteAdeleRing.ringEquiv_mixedSpace K ((radialIdele K t : 𝔸[K]).1)
      set y : mixedSpace K := (mixedEmbedding K (ξ : K) * w_inf) * r_inf
      have hfst_prod :
          (algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K])).1 =
            (algebraMap K (InfiniteAdeleRing K) (ξ : K) * (w : 𝔸[K]).1) *
              ((radialIdele K t : 𝔸[K]).1) := by
        rw [AdeleRing.fst_mul, Units.val_mul, AdeleRing.fst_mul, AdeleRing.algebraMap_fst_def,
          mul_assoc]
      have harg : InfiniteAdeleRing.ringEquiv_mixedSpace K
          (algebraMap K 𝔸[K] (ξ : K) *
            ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K])).1 = y := by
        rw [hfst_prod, map_mul, map_mul, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K]
      have hval_eq : ‖adelicPureTensor K f_inf
          (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)))
          (algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]))‖ =
          ‖f_inf y‖ := by
        rw [adelicPureTensor_apply, harg, hsnd, Set.indicator_of_mem hfin, mul_one]
      rw [hval_eq]
      change ‖f_inf y‖ ≤
        (L : Set K).indicator (fun η ↦ α * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) (ξ : K)
      rw [Set.indicator_of_mem hξL]
      have hwinv_mul : w_inf * e_inv w = 1 := by
        simp only [w_inf, e_inv, ← map_mul]
        have h1 : (w : 𝔸[K]).1 * ((w⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).1 = 1 := by
          change ((w * w⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).1 = 1
          rw [mul_inv_cancel, Units.val_one]; rfl
        rw [h1, map_one]
      have hξ_le_R : ‖mixedEmbedding K (ξ : K)‖ ≤ R * ‖mixedEmbedding K (ξ : K) * w_inf‖ := by
        have hmul_id : mixedEmbedding K (ξ : K) = (mixedEmbedding K (ξ : K) * w_inf) * e_inv w := by
          rw [mul_assoc, hwinv_mul, mul_one]
        have hsub : ‖(mixedEmbedding K (ξ : K) * w_inf) * e_inv w‖ ≤
            ‖mixedEmbedding K (ξ : K) * w_inf‖ * ‖e_inv w‖ := norm_mul_le _ _
        rw [← hmul_id] at hsub
        calc ‖mixedEmbedding K (ξ : K)‖
            ≤ ‖mixedEmbedding K (ξ : K) * w_inf‖ * ‖e_inv w‖ := hsub
          _ ≤ ‖mixedEmbedding K (ξ : K) * w_inf‖ * R :=
              mul_le_mul_of_nonneg_left (hR_bound w hwW) (norm_nonneg _)
          _ = R * ‖mixedEmbedding K (ξ : K) * w_inf‖ := mul_comm _ _
      have hy_norm : ‖y‖ = s * ‖mixedEmbedding K (ξ : K) * w_inf‖ :=
        norm_mul_radialIdele K t (mixedEmbedding K (ξ : K) * w_inf)
      have hR_y : s * ‖mixedEmbedding K (ξ : K)‖ ≤ R * ‖y‖ := by
        rw [hy_norm]
        calc s * ‖mixedEmbedding K (ξ : K)‖
            ≤ s * (R * ‖mixedEmbedding K (ξ : K) * w_inf‖) :=
              mul_le_mul_of_nonneg_left hξ_le_R hs_pos.le
          _ = R * (s * ‖mixedEmbedding K (ξ : K) * w_inf‖) := by ring
      have h1add : 1 + ‖mixedEmbedding K (ξ : K)‖ ≤ (1 + δ⁻¹) * ‖mixedEmbedding K (ξ : K)‖ := by
        have h1 : 1 ≤ δ⁻¹ * ‖mixedEmbedding K (ξ : K)‖ := by
          rw [inv_mul_eq_div, one_le_div hδ_pos]; exact hδ_ξ
        linarith
      have hpow_lb : (s ^ p * δ ^ p) * ‖mixedEmbedding K (ξ : K)‖ ^ k ≤ R ^ m * ‖y‖ ^ m := by
        have h1 : (s * ‖mixedEmbedding K (ξ : K)‖) ^ m ≤ (R * ‖y‖) ^ m :=
          pow_le_pow_left₀ (by positivity) hR_y m
        have h2 : s ^ p * δ ^ p ≤ (s * ‖mixedEmbedding K (ξ : K)‖) ^ p := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hδ_ξ p) (by positivity)
        have h3 : ‖mixedEmbedding K (ξ : K)‖ ^ k ≤ (s * ‖mixedEmbedding K (ξ : K)‖) ^ k := by
          rw [mul_pow]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs_ge1)
        calc (s ^ p * δ ^ p) * ‖mixedEmbedding K (ξ : K)‖ ^ k
            ≤ (s * ‖mixedEmbedding K (ξ : K)‖) ^ p * (s * ‖mixedEmbedding K (ξ : K)‖) ^ k :=
              mul_le_mul h2 h3 (by positivity) (by positivity)
          _ = (s * ‖mixedEmbedding K (ξ : K)‖) ^ m := (pow_add _ p k).symm
          _ ≤ (R * ‖y‖) ^ m := h1
          _ = R ^ m * ‖y‖ ^ m := mul_pow R ‖y‖ m
      have h1add_pow : (1 + ‖mixedEmbedding K (ξ : K)‖) ^ k ≤
          (1 + δ⁻¹) ^ k * ‖mixedEmbedding K (ξ : K)‖ ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h1add k
      have hfinal_mul : ‖f_inf y‖ * ((s ^ p * δ ^ p) * (1 + ‖mixedEmbedding K (ξ : K)‖) ^ k) ≤
          M * R ^ m * (1 + δ⁻¹) ^ k := by
        calc ‖f_inf y‖ * ((s ^ p * δ ^ p) * (1 + ‖mixedEmbedding K (ξ : K)‖) ^ k)
            ≤ ‖f_inf y‖ * ((s ^ p * δ ^ p) * ((1 + δ⁻¹) ^ k * ‖mixedEmbedding K (ξ : K)‖ ^ k)) := by
              gcongr
          _ = (1 + δ⁻¹) ^ k * (‖f_inf y‖ * ((s ^ p * δ ^ p) * ‖mixedEmbedding K (ξ : K)‖ ^ k)) := by
              ring
          _ ≤ (1 + δ⁻¹) ^ k * (‖f_inf y‖ * (R ^ m * ‖y‖ ^ m)) := by gcongr
          _ = R ^ m * (1 + δ⁻¹) ^ k * (‖y‖ ^ m * ‖f_inf y‖) := by ring
          _ ≤ R ^ m * (1 + δ⁻¹) ^ k * M := by gcongr; exact hM_bound f_inf hf_inf y
          _ = M * R ^ m * (1 + δ⁻¹) ^ k := by ring
      have hdenom_pos : 0 < (s ^ p * δ ^ p) * (1 + ‖mixedEmbedding K (ξ : K)‖) ^ k := by positivity
      have hdiv := (le_div_iff₀ hdenom_pos).mpr hfinal_mul
      refine hdiv.trans_eq ?_
      simp only [α]
      rw [hs_pow, zpow_neg, zpow_natCast, inv_pow]
      field_simp [ht_pos.ne', hδ_pos.ne']
    · rw [adelicPureTensor_apply, hsnd, Set.indicator_of_notMem hfin, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have htsum_le : (∑' ξ : Kˣ, ‖adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ)))
      (algebraMap K 𝔸[K] (ξ : K) * ((w * radialIdele K t : IdeleGroup (𝓞 K) K) : 𝔸[K]))‖) ≤
      ∑' ξ : Kˣ, maj ξ := hsum_lhs.tsum_le_tsum hpt hmaj_sum
  refine htsum_le.trans ?_
  have hmaj_le : ∑' ξ : Kˣ, maj ξ ≤ α * S₀ := by
    have hK_eq : ∑' ξ : K, (L : Set K).indicator
        (fun η ↦ α * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) ξ = α * S₀ := by
      rw [← tsum_subtype_eq_of_support_subset (s := (L : Set K))]
      · have hcongr : (∑' x : (L : FractionalIdeal (𝓞 K)⁰ K),
            (L : Set K).indicator (fun η ↦ α * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) x.val) =
            ∑' x : (L : FractionalIdeal (𝓞 K)⁰ K),
              α * ((1 +
                ‖((idealEquivIdealLattice K L x : idealLattice K L) : mixedSpace K)‖) ^ k)⁻¹ :=
          tsum_congr fun x ↦ by rw [Set.indicator_of_mem x.property, coe_idealEquivIdealLattice]
        change (∑' x : (L : FractionalIdeal (𝓞 K)⁰ K),
            (L : Set K).indicator (fun η ↦ α * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) x.val) = α * S₀
        rw [hcongr]
        exact ((idealEquivIdealLattice K L).tsum_eq
          (fun ℓ : idealLattice K L ↦ α * ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹)).trans tsum_mul_left
      · intro x hx
        by_contra hnot
        exact hx (Set.indicator_of_notMem hnot _)
    have hsplit := tsum_field_eq_zero_add_tsum_units K hK_sum
    have h0_nonneg : 0 ≤ (L : Set K).indicator (fun η ↦ α * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) 0 :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    linarith [hsplit, hK_eq]
  refine hmaj_le.trans_eq ?_
  simp only [α, C]
  ring

/-- **Uniform rapid decay on bounded tensor sets `B_∞ ⊗ B_f` for `|c|_K ≥ 1`**:
for every bounded `B_inf ⊆ 𝓢(mixedSpace K, ℂ)`, every bounded `B_fin ⊆ localSchwartz 𝔸ᶠ[K]`, and
every `N : ℕ`, there exists `C ≥ 0` such that for all `f_inf ∈ B_inf`, `f_fin ∈ B_fin` (with
`hf_fin : f_fin ∈ localSchwartz 𝔸ᶠ[K]`), and every `c ∈ C_K` with `1 ≤ |c|_K`,
`‖Φ_K(f_inf ⊗ f_fin)(c)‖ ≤ C * |c|_K ^ (-N)`. -/
theorem exists_uniform_bound_adelicTheta_largeNorm
    {B_inf : Set 𝓢(mixedSpace K, ℂ)} (hB_inf : IsBoundedArchSchwartz K B_inf)
    {B_fin : Set (𝔸ᶠ[K] → ℂ)} (hB_fin : IsBoundedFiniteSchwartz K B_fin) (N : ℕ) :
    ∃ C ≥ 0, ∀ f_inf ∈ B_inf, ∀ f_fin ∈ B_fin,
      (hf_fin : f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K]) →
      ∀ c : IdeleClassGroup (𝓞 K) K, 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖adelicTheta K ⟨adelicPureTensor K f_inf f_fin,
          adelicPureTensor_mem_adelicSchwartz K f_inf hf_fin⟩ c‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨I, s, M, hM_nonneg, hdecomp⟩ := hB_fin
  have hcoset : ∀ x : K, ∃ Cx ≥ 0, ∀ f_inf ∈ B_inf, ∀ g : IdeleGroup (𝓞 K) K,
      1 ≤ ((ideleNorm g : ℝ≥0) : ℝ) →
      (∑' ξ : Kˣ, ‖adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖) ≤
      Cx * ((ideleNorm g : ℝ≥0) : ℝ) ^ (-(N : ℤ)) :=
    fun x ↦ exists_bound_tsum_norm_pureTensor_coset_largeNorm K I x hB_inf N
  choose Cx hCx_nonneg hCx_bound using hcoset
  refine ⟨M * ∑ x ∈ s, Cx x, mul_nonneg hM_nonneg (Finset.sum_nonneg fun x _ ↦ hCx_nonneg x),
    fun f_inf hf_inf f_fin hf_fin_B hf_fin c hc1 ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [ideleClassNorm_mk] at hc1 ⊢
  rw [adelicTheta_mk]
  obtain ⟨coeff, hcoeff_le, hff_eq⟩ := hdecomp f_fin hf_fin_B
  have hsum_norm : Summable fun ξ : Kˣ ↦
      ‖adelicPureTensor K f_inf f_fin (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ := by
    simpa using summable_norm_adelicSchwartz_units_mul_add K
      (adelicPureTensor_mem_adelicSchwartz K f_inf hf_fin) g 0
  have hstep1 : ‖∑' ξ : Kˣ, adelicPureTensor K f_inf f_fin
      (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ ≤
      ∑' ξ : Kˣ, ‖adelicPureTensor K f_inf f_fin (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ :=
    norm_tsum_le_tsum_norm hsum_norm
  have hterm_le : ∀ ξ : Kˣ,
      ‖adelicPureTensor K f_inf f_fin (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ ≤
      ∑ x ∈ s, M * ‖adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ := by
    intro ξ
    simp only [adelicPureTensor_apply, hff_eq, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
    have hmul : f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K
          (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])).1) *
        (coeff x * (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ)) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])).2)) =
        coeff x * (f_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K
            (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])).1) *
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K])).2)) := by ring
    rw [hmul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hcoeff_le x hx) (norm_nonneg _)
  have hsx : ∀ x ∈ s, Summable fun ξ : Kˣ ↦ M * ‖adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ := fun x _ ↦ by
    have hind_mem : (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
      TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
        ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
    have h1 := summable_norm_adelicSchwartz_units_mul_add K
      (adelicPureTensor_mem_adelicSchwartz K f_inf hind_mem) g 0
    simpa using h1.mul_left M
  calc ‖∑' ξ : Kˣ, adelicPureTensor K f_inf f_fin (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖
      ≤ ∑' ξ : Kˣ, ‖adelicPureTensor K f_inf f_fin (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ :=
        hstep1
    _ ≤ ∑' ξ : Kˣ, ∑ x ∈ s, M * ‖adelicPureTensor K f_inf
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ :=
        hsum_norm.tsum_le_tsum hterm_le (summable_sum hsx)
    _ = ∑ x ∈ s, M * ∑' ξ : Kˣ, ‖adelicPureTensor K f_inf
          (((algebraMap K 𝔸ᶠ[K] x + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] (ξ : K) * (g : 𝔸[K]))‖ := by
        rw [Summable.tsum_finsetSum hsx]
        exact Finset.sum_congr rfl fun x _ ↦ tsum_mul_left
    _ ≤ ∑ x ∈ s, M * (Cx x * ((ideleNorm g : ℝ≥0) : ℝ) ^ (-(N : ℤ))) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (hCx_bound x f_inf hf_inf g hc1) hM_nonneg
    _ = (M * ∑ x ∈ s, Cx x) * ((ideleNorm g : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Rapid decay of `Φ_K(f)` as `|c|_K → +∞`**:
for every `f ∈ adelicSchwartz K` and every `N : ℕ`, there exists `C ≥ 0` such that
`‖Φ_K(f)(c)‖ ≤ C * |c|_K ^ (-N)` for all `c ∈ C_K` with `1 ≤ |c|_K`. -/
theorem exists_bound_adelicTheta_rpow_of_one_le (f : adelicSchwartz K) (N : ℕ) :
    ∃ C ≥ 0, ∀ c : IdeleClassGroup (𝓞 K) K, 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
      ‖adelicTheta K f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨n, fi, ff, hff, hf_eq⟩ := exists_finset_pureTensor_of_mem_adelicSchwartz K f.property
  have hterm : ∀ i : Fin n, ∃ Ci ≥ 0, ∀ c : IdeleClassGroup (𝓞 K) K,
      1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
      ‖adelicTheta K ⟨adelicPureTensor K (fi i) (ff i),
        adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)⟩ c‖ ≤
        Ci * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := fun i ↦ by
    obtain ⟨Ci, hCi, hbound⟩ := exists_uniform_bound_adelicTheta_largeNorm K
      (isBoundedArchSchwartz_singleton K (fi i))
      (isBoundedFiniteSchwartz_singleton K (hff i)) N
    exact ⟨Ci, hCi, fun c hc ↦ hbound (fi i) rfl (ff i) rfl (hff i) c hc⟩
  choose Ci hCi hCi_bound using hterm
  refine ⟨∑ i : Fin n, Ci i, Finset.sum_nonneg fun i _ ↦ hCi i, fun c hc ↦ ?_⟩
  have hf_sum : f = ∑ i : Fin n,
      (⟨adelicPureTensor K (fi i) (ff i),
        adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)⟩ : adelicSchwartz K) := by
    apply Subtype.ext
    simpa [Submodule.coe_sum] using hf_eq
  rw [hf_sum]
  have hlin : adelicTheta K (∑ i : Fin n,
      (⟨adelicPureTensor K (fi i) (ff i),
        adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)⟩ : adelicSchwartz K)) c =
      ∑ i : Fin n, adelicTheta K
        ⟨adelicPureTensor K (fi i) (ff i),
          adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)⟩ c := by
    have hmap := map_sum (adelicThetaLinearMap K) (fun i : Fin n ↦
      (⟨adelicPureTensor K (fi i) (ff i),
        adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)⟩ : adelicSchwartz K)) Finset.univ
    have heval := congrArg (fun φ : C(IdeleClassGroup (𝓞 K) K, ℂ) ↦ φ c) hmap
    rw [← adelicThetaLinearMap_apply, heval, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [adelicThetaLinearMap_apply]
  rw [hlin, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hCi_bound i c hc)

/-! ### Part 3: Small-norm asymptotic estimates and two-sided rapid decay via Riemann–Roch -/

/-- **Sharp small-norm asymptotic estimate as `|c|_K → 0+`**:
for every `f ∈ adelicSchwartz K` and every `N : ℕ`, there exists `C ≥ 0` such that for all
`c ∈ C_K` with `|c|_K ≤ 1`,
`‖Φ_K(f)(c) - (|c|_K⁻¹ * (𝓕 f)(0) - f(0))‖ ≤ C * |c|_K ^ N`. -/
theorem exists_bound_adelicTheta_sub_boundary_of_le_one (f : adelicSchwartz K) (N : ℕ) :
    ∃ C ≥ 0, ∀ c : IdeleClassGroup (𝓞 K) K, ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 →
      ‖adelicTheta K f c -
        ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * (adelicFourier K f).val 0 - f.val 0)‖ ≤
      C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_adelicTheta_rpow_of_one_le K (adelicFourier K f) (N + 1)
  refine ⟨C, hC, fun c hc1 ↦ ?_⟩
  have hpos : (0 : ℝ) < (ideleClassNorm c : ℝ≥0) := coe_ideleClassNorm_pos c
  have hinv_ge1 : 1 ≤ ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]
    exact one_le_inv₀ hpos |>.mpr hc1
  have hrr := adelicRiemannRoch K f c
  have hdiff : adelicTheta K f c -
      ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * (adelicFourier K f).val 0 - f.val 0) =
      (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * adelicTheta K (adelicFourier K f) c⁻¹ := by
    linear_combination hrr
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hb := hbound c⁻¹ hinv_ge1
  have hnorm_inv : ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) = ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  rw [hnorm_inv] at hb
  have hzpow : (((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹) ^ (-((N + 1 : ℕ) : ℤ)) =
      ((ideleClassNorm c : ℝ≥0) : ℝ) ^ ((N + 1 : ℕ) : ℤ) := by
    rw [zpow_neg, inv_zpow, inv_inv]
  rw [hzpow] at hb
  calc ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ * ‖adelicTheta K (adelicFourier K f) c⁻¹‖
      ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ *
          (C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ ((N + 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
    _ = C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, zpow_add_one₀ hpos.ne']
        field_simp [hpos.ne']

/-- **Two-sided rapid decay on `𝒮₀(𝔸_K)`**:
for `f ∈ adelicSchwartzZero K` (i.e. `f 0 = 0` and `(𝓕 f) 0 = 0`) and every `N : ℕ`, there exists
`C ≥ 0` such that for every `c ∈ C_K`,
`‖Φ_K(f)(c)‖ ≤ C * min (|c|_K ^ (-N)) (|c|_K ^ N)`. -/
theorem exists_bound_adelicTheta_two_sided_of_mem_adelicSchwartzZero
    {f : adelicSchwartz K} (hf : f ∈ adelicSchwartzZero K) (N : ℕ) :
    ∃ C ≥ 0, ∀ c : IdeleClassGroup (𝓞 K) K,
      ‖adelicTheta K f c‖ ≤
        C * min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)))
          (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ)) := by
  have hf' := (mem_adelicSchwartzZero_iff (K := K)).mp hf
  obtain ⟨C₁, hC₁, hlarge⟩ := exists_bound_adelicTheta_rpow_of_one_le K f N
  obtain ⟨C₂, hC₂, hsmall⟩ := exists_bound_adelicTheta_sub_boundary_of_le_one K f N
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun c ↦ ?_⟩
  have hpos : (0 : ℝ) < (ideleClassNorm c : ℝ≥0) := coe_ideleClassNorm_pos c
  rcases le_total 1 ((ideleClassNorm c : ℝ≥0) : ℝ) with hc | hc
  · have hmin : min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)))
        (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ)) =
        ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
      apply min_eq_left
      rw [zpow_neg, zpow_natCast]
      have h1 : 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := one_le_pow₀ hc
      exact (inv_le_one_of_one_le₀ h1).trans h1
    rw [hmin]
    exact (hlarge c hc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hmin : min (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)))
        (((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ)) =
        ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (N : ℤ) := by
      apply min_eq_right
      rw [zpow_neg, zpow_natCast]
      have h1 : ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N ≤ 1 := pow_le_one₀ hpos.le hc
      have h1p : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := pow_pos hpos N
      exact h1.trans (one_le_inv₀ h1p |>.mpr h1)
    rw [hmin]
    have hsm := hsmall c hc
    rw [hf'.1, hf'.2, mul_zero, sub_zero, sub_zero] at hsm
    exact hsm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Global boundedness of `Φ_K(f)` on `𝒮₀(𝔸_K)`**:
for `f ∈ adelicSchwartzZero K`, `Φ_K(f)` is bounded on the entire idele class group `C_K`. -/
theorem exists_bound_adelicTheta_of_mem_adelicSchwartzZero
    {f : adelicSchwartz K} (hf : f ∈ adelicSchwartzZero K) :
    ∃ C ≥ 0, ∀ c : IdeleClassGroup (𝓞 K) K, ‖adelicTheta K f c‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_bound_adelicTheta_two_sided_of_mem_adelicSchwartzZero K hf 0
  refine ⟨C, hC, fun c ↦ ?_⟩
  simpa using h c

/-! ### Part 4: Continuity of the lattice `ℓ¹`-norm functional on `𝓢(mixedSpace K, ℂ)` -/

/-- Continuity of the lattice `ℓ¹`-norm functional
`f_∞ ↦ ∑' ℓ : idealLattice K I, ‖f_∞ (ℓ * g_∞)‖` on `𝓢(mixedSpace K, ℂ)`.
This is the sequential-continuity / dominated-convergence step at the end of Section 2.2.3. -/
theorem continuous_tsum_norm_idealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (g_inf : (mixedSpace K)ˣ) :
    Continuous fun f_inf : 𝓢(mixedSpace K, ℂ) ↦
      ∑' ℓ : idealLattice K I, ‖f_inf ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖ := by
  set k : ℕ := finrank ℤ (idealLattice K I) + 1
  have hlat_sum : Summable fun ℓ : idealLattice K I ↦ ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹ :=
    ZLattice.summable_one_add_norm_pow_inv (idealLattice K I) (r := k) (by omega)
  set S₀ : ℝ := ∑' ℓ : idealLattice K I, ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹
  set R : ℝ := max 1 ‖((g_inf⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖
  have hR_ge1 : 1 ≤ R := le_max_left 1 _
  have h1add : ∀ ℓ : idealLattice K I,
      1 + ‖(ℓ : mixedSpace K)‖ ≤
        R * (1 + ‖(ℓ : mixedSpace K) * (g_inf : mixedSpace K)‖) := by
    intro ℓ
    have hmul : (ℓ : mixedSpace K) =
        ((ℓ : mixedSpace K) * (g_inf : mixedSpace K)) *
          ((g_inf⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    have hle : ‖(ℓ : mixedSpace K)‖ ≤
        ‖(ℓ : mixedSpace K) * (g_inf : mixedSpace K)‖ * R := by
      calc ‖(ℓ : mixedSpace K)‖
          = ‖((ℓ : mixedSpace K) * (g_inf : mixedSpace K)) *
              ((g_inf⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖ := by rw [← hmul]
        _ ≤ ‖(ℓ : mixedSpace K) * (g_inf : mixedSpace K)‖ *
              ‖((g_inf⁻¹ : (mixedSpace K)ˣ) : mixedSpace K)‖ := norm_mul_le _ _
        _ ≤ ‖(ℓ : mixedSpace K) * (g_inf : mixedSpace K)‖ * R :=
            mul_le_mul_of_nonneg_left (le_max_right 1 _) (norm_nonneg _)
    nlinarith [norm_nonneg ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))]
  let q_sup : Seminorm ℝ 𝓢(mixedSpace K, ℂ) :=
    (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ)
  let q : Seminorm ℝ 𝓢(mixedSpace K, ℂ) := ((2 : ℝ≥0) ^ k) • q_sup
  have hq_cont : Continuous q := by
    have hws := schwartz_withSeminorms ℝ (mixedSpace K) ℂ
    have hsup : Continuous q_sup := hws.continuous_finsetSup_seminorm (Finset.Iic (k, 0))
    change Continuous fun f : 𝓢(mixedSpace K, ℂ) ↦ (((2 : ℝ≥0) ^ k : ℝ≥0) : ℝ) * q_sup f
    exact continuous_const.mul hsup
  have hbound : ∀ h : 𝓢(mixedSpace K, ℂ),
      (∑' ℓ : idealLattice K I, ‖h ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖) ≤
        R ^ k * S₀ * q h := by
    intro h
    have hpt : ∀ ℓ : idealLattice K I,
        ‖h ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖ ≤
          (R ^ k * q h) * ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹ := by
      intro ℓ
      have hsch := h.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))
      rw [norm_iteratedFDeriv_zero] at hsch
      have hpos : 0 < (1 + ‖(ℓ : mixedSpace K)‖) ^ k := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      have hqh : q h = (2 : ℝ) ^ k * q_sup h := by
        change (((2 : ℝ≥0) ^ k : ℝ≥0) : ℝ) * q_sup h = _
        push_cast; rfl
      calc ‖h ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖ * (1 + ‖(ℓ : mixedSpace K)‖) ^ k
          ≤ ‖h ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖ *
              (R ^ k * (1 + ‖(ℓ : mixedSpace K) * (g_inf : mixedSpace K)‖) ^ k) := by
            rw [← mul_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h1add ℓ) k)
              (norm_nonneg _)
        _ = R ^ k * ((1 + ‖(ℓ : mixedSpace K) * (g_inf : mixedSpace K)‖) ^ k *
              ‖h ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖) := by ring
        _ ≤ R ^ k * q h := by
            rw [hqh]
            exact mul_le_mul_of_nonneg_left hsch (by positivity)
    have hsum_h : Summable fun ℓ : idealLattice K I ↦
        ‖h ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖ :=
      (hlat_sum.mul_left (R ^ k * q h)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
    calc ∑' ℓ : idealLattice K I, ‖h ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖
        ≤ ∑' ℓ : idealLattice K I, (R ^ k * q h) * ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹ :=
          hsum_h.tsum_le_tsum hpt (hlat_sum.mul_left _)
      _ = (R ^ k * q h) * S₀ := tsum_mul_left
      _ = R ^ k * S₀ * q h := by ring
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hS_nonneg : 0 ≤ R ^ k * S₀ := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  set δ : ℝ := ε / (R ^ k * S₀ + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hnhds : {f : 𝓢(mixedSpace K, ℂ) | q (f - f₀) < δ} ∈ 𝓝 f₀ := by
    have hcont_sub : Continuous fun f : 𝓢(mixedSpace K, ℂ) ↦ q (f - f₀) :=
      hq_cont.comp (continuous_id.sub continuous_const)
    exact (isOpen_lt hcont_sub continuous_const).mem_nhds (by simpa [sub_self] using hδ_pos)
  refine Filter.mem_of_superset hnhds fun f hf ↦ ?_
  change dist (∑' ℓ : idealLattice K I, ‖f ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖)
      (∑' ℓ : idealLattice K I, ‖f₀ ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖) < ε
  rw [Real.dist_eq, abs_lt]
  have hsum_fn : ∀ h : 𝓢(mixedSpace K, ℂ), Summable fun ℓ : idealLattice K I ↦
      ‖h ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖ := fun h ↦ by
    have h0 : mixedEmbedding.norm (g_inf : mixedSpace K) ≠ 0 :=
      TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp g_inf.isUnit
    have h1 := ZLattice.summable_norm_poisson_left (idealLattice K I)
      (archDilate K (g_inf : mixedSpace K) h0 h) 0
    simpa [mul_comm] using h1
  have hdiff_le : ∀ h₁ h₂ : 𝓢(mixedSpace K, ℂ),
      (∑' ℓ : idealLattice K I, ‖h₁ ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖) -
      (∑' ℓ : idealLattice K I, ‖h₂ ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖) ≤
      R ^ k * S₀ * q (h₁ - h₂) := fun h₁ h₂ ↦ by
    have hsub : (∑' ℓ : idealLattice K I, ‖h₁ ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖) ≤
        (∑' ℓ : idealLattice K I, ‖h₂ ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖) +
        (∑' ℓ : idealLattice K I, ‖(h₁ - h₂) ((ℓ : mixedSpace K) * (g_inf : mixedSpace K))‖) := by
      rw [← (hsum_fn h₂).tsum_add (hsum_fn (h₁ - h₂))]
      refine (hsum_fn h₁).tsum_le_tsum (fun ℓ ↦ ?_) ((hsum_fn h₂).add (hsum_fn (h₁ - h₂)))
      have := norm_le_norm_add_norm_sub'
        (h₁ ((ℓ : mixedSpace K) * (g_inf : mixedSpace K)))
        (h₂ ((ℓ : mixedSpace K) * (g_inf : mixedSpace K)))
      simpa [add_comm] using this
    linarith [hbound (h₁ - h₂)]
  have h1 := hdiff_le f f₀
  have h2 := hdiff_le f₀ f
  have hq_symm : q (f₀ - f) = q (f - f₀) := by rw [← neg_sub f f₀, map_neg_eq_map]
  rw [hq_symm] at h2
  have hlt : R ^ k * S₀ * q (f - f₀) < ε := by
    have hq_nonneg : 0 ≤ q (f - f₀) := apply_nonneg q _
    calc R ^ k * S₀ * q (f - f₀)
        ≤ (R ^ k * S₀ + 1) * q (f - f₀) := by nlinarith
      _ < (R ^ k * S₀ + 1) * δ := mul_lt_mul_of_pos_left hf (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  constructor <;> linarith

end NumberField.AdelicTheta
