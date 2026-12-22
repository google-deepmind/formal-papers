module

public import PaperLib.RingTheory.MvPolynomial.PurePowerIrred
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import PaperLib.RingTheory.CohenMacaulay.MiracleFlatness.Hironaka
import PaperLib.RingTheory.CohenMacaulay.Permanence.Basic
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Graded Local-to-Global Cohen–Macaulay Equivalence and Height-Unmixedness

This module establishes the graded local-to-global Cohen–Macaulay criterion and unmixedness
properties for homogeneous ideals in multivariate polynomial rings `S = MvPolynomial V K` over a
field `K` with respect to the standard total-degree grading `MvPolynomial.homogeneousSubmodule V K`:

1. **Connectedness of homogeneous quotients**: For any proper homogeneous ideal `I ≠ ⊤` in
   `MvPolynomial V K` (over any index type `V`), `PrimeSpectrum (MvPolynomial V K ⧸ I)` is
   connected.
2. **Grade upper bound by Krull dimension**: When `V` is finite and `I ≠ ⊤` is homogeneous,
   `(idealOfVars V K).depth (ModuleCat.of S (S ⧸ I)) ≤ ringKrullDim (S ⧸ I)`.
3. **Height-unmixedness of Cohen–Macaulay homogeneous quotients**: When `V` is finite and `S ⧸ I`
   is Cohen–Macaulay, `associatedPrimes S (S ⧸ I) = I.minimalPrimes` and every associated prime has
   height `I.height`.
4. **Graded local-to-global Cohen–Macaulay equivalence**: When `V` is finite and `I ≠ ⊤` is
   homogeneous, `S ⧸ I` is a Cohen–Macaulay ring if and only if
   `(idealOfVars V K).depth (ModuleCat.of S (S ⧸ I)) = ringKrullDim (S ⧸ I)` (proved via
   homogeneous regular-sequence lifting and Hironaka's global miracle flatness theorem over a
   polynomial subring), specializing immediately to monomial ideals.
5. **Height-unmixedness obstruction witness over `ℚ`**: In `ℚ[X₀, X₁, X₂]`,
   `I = (X₀ X₁², X₁ X₂²)` has minimal primes `(X₁)` and `(X₀, X₂)` of heights `1 ≠ 2`, so neither
   `ℚ[X₀, X₁, X₂] ⧸ I.radical` nor `ℚ[X₀, X₁, X₂] ⧸ I` is Cohen–Macaulay.

## Main declarations

- `MvPolynomial.IsHomogeneous.connectedSpace_primeSpectrum_quotient`: connectedness of
  `PrimeSpectrum (MvPolynomial V K ⧸ I)` for proper homogeneous `I`.
- `MvPolynomial.IsHomogeneous.depth_idealOfVars_quotient_le_ringKrullDim`: grade upper bound by
  Krull dimension.
- `MvPolynomial.IsHomogeneous.isHeightUnmixed_of_isCohenMacaulay_quotient`: height-unmixedness of
  Cohen–Macaulay homogeneous quotients.
- `MvPolynomial.IsHomogeneous.isCohenMacaulay_quotient_iff_depth_eq_ringKrullDim`,
  `MvPolynomial.IsMonomialIdeal.isCohenMacaulay_quotient_iff_depth_eq_ringKrullDim`: graded
  local-to-global Cohen–Macaulay equivalence for homogeneous and monomial ideals.
- `MvPolynomial.not_isCohenMacaulay_nonUnmixed_witness_fin_three`: concrete `ℚ[X₀, X₁, X₂]`
  height-unmixedness obstruction witness.

## References

* Yuriko Pitones, Enrique Reyes, Jonathan Toledo, *Monomial ideals of weighted oriented graphs*,
  arXiv:1710.03785 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory RingTheory.Sequence
open scoped Pointwise

namespace MvPolynomial

universe u v

/-! ### 1. Connectedness, grade upper bound, and height-unmixedness -/

section GradedCohenMacaulay

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma decompose_finset_sum_val {K V ι : Type*} [CommSemiring K]
    (s : Finset ι) (f : ι → MvPolynomial V K) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule V K) (∑ i ∈ s, f i) n : MvPolynomial V K) =
      ∑ i ∈ s, (DirectSum.decompose (homogeneousSubmodule V K) (f i) n : MvPolynomial V K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ((DirectSum.decompose (homogeneousSubmodule V K) (f a + ∑ x ∈ u, f x) n :
      homogeneousSubmodule V K n) : MvPolynomial V K) = _
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih]

private lemma mem_idealOfVars_of_isHomogeneous_prime {K V : Type*} [Field K]
    {p : Ideal (MvPolynomial V K)} (hp : p.IsPrime)
    (hp_hom : p.IsHomogeneous (homogeneousSubmodule V K)) :
    p ≤ idealOfVars V K := by
  classical
  have hle : p ≤ RingHom.ker (constantCoeff : MvPolynomial V K →+* K) := by
    intro f hf
    rw [RingHom.mem_ker]
    by_contra hcc
    have h0 := hp_hom 0 hf
    let f0 : MvPolynomial V K := DirectSum.decompose (homogeneousSubmodule V K) f 0
    have hcc0 : constantCoeff f0 = constantCoeff f := by
      conv_rhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule V K) f, map_sum]
      rw [Finset.sum_eq_single 0]
      · intro d _ hd0
        have hdeg := (mem_homogeneousSubmodule d _).mp
          (DirectSum.decompose (homogeneousSubmodule V K) f d).property
        rw [constantCoeff_eq]
        exact hdeg.coeff_eq_zero (by simpa using hd0.symm)
      · intro hnot
        have hz : DirectSum.decompose (homogeneousSubmodule V K) f 0 = 0 :=
          DFinsupp.notMem_support_iff.mp hnot
        dsimp [f0]
        rw [hz]
        simp
    have hf0_C : f0 = C (constantCoeff f) := by
      have hf0_deg : f0.totalDegree = 0 :=
        (totalDegree_zero_iff_isHomogeneous (p := f0)).mpr
          ((mem_homogeneousSubmodule 0 f0).mp
            (DirectSum.decompose (homogeneousSubmodule V K) f 0).property)
      calc f0 = C (f0.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hf0_deg
        _ = C (constantCoeff f0) := by rw [constantCoeff_eq]
        _ = C (constantCoeff f) := by rw [hcc0]
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p (hf0_C ▸ h0)
      (IsUnit.map C (isUnit_iff_ne_zero.mpr hcc)))
  rwa [← ker_constantCoeff]

private lemma isHomogeneous_le_idealOfVars {K V : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (homogeneousSubmodule V K))
    (hI_ne : I ≠ ⊤) :
    I ≤ idealOfVars V K := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hI_ne
  have : p.IsPrime := hp.isPrime
  exact hp.le.trans (mem_idealOfVars_of_isHomogeneous_prime this
    (hI.isHomogeneous_of_mem_minimalPrimes hp))

/-- **Connectedness of homogeneous quotients.** Over a field `K` and any variable type `V`, if
`I ≠ ⊤` is a homogeneous ideal of `MvPolynomial V K`, then `PrimeSpectrum (MvPolynomial V K ⧸ I)`
is a connected topological space. -/
theorem IsHomogeneous.connectedSpace_primeSpectrum_quotient {K V : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (homogeneousSubmodule V K))
    (hI_ne : I ≠ ⊤) :
    ConnectedSpace (PrimeSpectrum (MvPolynomial V K ⧸ I)) := by
  let S := MvPolynomial V K
  let 𝔪 : Ideal S := idealOfVars V K
  have hI_le : I ≤ 𝔪 := isHomogeneous_le_idealOfVars hI hI_ne
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  refine TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he ↦ ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective e
  subst hf
  have h1e : IsIdempotentElem (Ideal.Quotient.mk I (1 - f)) := by
    change IsIdempotentElem (1 - Ideal.Quotient.mk I f)
    exact he.one_sub
  have hconst_dich : constantCoeff f = 0 ∨ constantCoeff f = 1 := by
    have hmem : f * f - f ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      exact sub_eq_zero.mpr he.eq
    have hev : (constantCoeff : S →+* K) (f * f - f) = 0 :=
      RingHom.mem_ker.mp ((ker_constantCoeff (σ := V) (R := K)).symm ▸ hI_le hmem)
    rw [map_sub, map_mul] at hev
    have hfac : constantCoeff f * (constantCoeff f - 1) = 0 := by linear_combination hev
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hker_idem : ∀ g : S, IsIdempotentElem (Ideal.Quotient.mk I g) →
      constantCoeff g = 0 → g ∈ I := by
    intro g hg_idem hg0
    classical
    let π := Ideal.Quotient.mk I
    have hgrad_mem : ∀ d : ℕ, (DirectSum.decompose (homogeneousSubmodule V K) g d : S) ∈ I := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · have hcc_eq :
              (DirectSum.decompose (homogeneousSubmodule V K) g 0 : S) = C (constantCoeff g) := by
            let g0 : S := DirectSum.decompose (homogeneousSubmodule V K) g 0
            have hg0_deg : g0.totalDegree = 0 :=
              (totalDegree_zero_iff_isHomogeneous (p := g0)).mpr
                ((mem_homogeneousSubmodule 0 g0).mp
                  (DirectSum.decompose (homogeneousSubmodule V K) g 0).property)
            have hcc0 : constantCoeff g0 = constantCoeff g := by
              conv_rhs =>
                rw [← DirectSum.sum_support_decompose (homogeneousSubmodule V K) g, map_sum]
              rw [Finset.sum_eq_single 0]
              · intro k _ hk0
                have hdeg := (mem_homogeneousSubmodule k _).mp
                  (DirectSum.decompose (homogeneousSubmodule V K) g k).property
                rw [constantCoeff_eq]
                exact hdeg.coeff_eq_zero (by simpa using hk0.symm)
              · intro hnot
                have hz : DirectSum.decompose (homogeneousSubmodule V K) g 0 = 0 :=
                  DFinsupp.notMem_support_iff.mp hnot
                dsimp [g0]
                rw [hz]
                simp
            calc g0 = C (g0.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hg0_deg
              _ = C (constantCoeff g0) := by rw [constantCoeff_eq]
              _ = C (constantCoeff g) := by rw [hcc0]
          rw [hcc_eq, hg0, map_zero]
          exact I.zero_mem
        · let g_lt : S := ∑ k ∈ Finset.range d,
            (DirectSum.decompose (homogeneousSubmodule V K) g k : S)
          let g_ge : S := g - g_lt
          have hg_lt_I : g_lt ∈ I :=
            I.sum_mem fun k hk ↦ ih k (Finset.mem_range.mp hk)
          have hg_ge_deg : ∀ k < d,
              (DirectSum.decompose (homogeneousSubmodule V K) g_ge k : S) = 0 := by
            intro k hk
            change ((DirectSum.decompose (homogeneousSubmodule V K) (g - g_lt) k :
              homogeneousSubmodule V K k) : S) = 0
            rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, sub_eq_zero]
            have hg_lt_decomp :
                (DirectSum.decompose (homogeneousSubmodule V K) g_lt k : S) =
                  (DirectSum.decompose (homogeneousSubmodule V K) g k : S) := by
              dsimp [g_lt]
              rw [decompose_finset_sum_val, Finset.sum_eq_single k]
              · rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
              · intro j _ hjk
                change ((DirectSum.decompose (homogeneousSubmodule V K)
                  ((DirectSum.decompose (homogeneousSubmodule V K) g j :
                    homogeneousSubmodule V K j) : S) k :
                  homogeneousSubmodule V K k) : S) = 0
                rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ hjk.symm]
                rfl
              · intro hk_not
                exact False.elim (hk_not (Finset.mem_range.mpr hk))
            exact hg_lt_decomp.symm
          have hpow_g_ge : ∀ m : ℕ, g_ge ^ (m + 1) - g_ge ∈ I := fun m ↦ by
            have hcongr : π g_ge = π g := by
              rw [Ideal.Quotient.eq]
              have : g_ge - g = -g_lt := by simp [g_ge]
              rw [this]
              exact I.neg_mem hg_lt_I
            have hid : IsIdempotentElem (π g_ge) := hcongr ▸ hg_idem
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
            clear ih hg_lt_I hg_ge_deg
            induction m with
            | zero => simp
            | succ m ih_m =>
              rw [pow_succ, ← sub_add_sub_cancel (π g_ge ^ (m + 1) * π g_ge) (π g_ge * π g_ge),
                ← sub_mul, ih_m, sub_eq_zero.mpr hid.eq, zero_mul, zero_add]
          have hpow_proj0 : ∀ (n : ℕ) (x : S),
              (∀ k < 1, (DirectSum.decompose (homogeneousSubmodule V K) x k : S) = 0) →
              ∀ k < n, (DirectSum.decompose (homogeneousSubmodule V K) (x ^ n) k : S) = 0 := by
            intro n x hx
            induction n with
            | zero => intro k hk; omega
            | succ n ih_n =>
              intro k hk
              have hprod : x ^ (n + 1) =
                  (∑ a ∈ (DirectSum.decompose (homogeneousSubmodule V K) (x ^ n)).support,
                    (DirectSum.decompose (homogeneousSubmodule V K) (x ^ n) a : S)) *
                  (∑ b ∈ (DirectSum.decompose (homogeneousSubmodule V K) x).support,
                    (DirectSum.decompose (homogeneousSubmodule V K) x b : S)) := by
                rw [DirectSum.sum_support_decompose, DirectSum.sum_support_decompose, pow_succ]
              rw [hprod, Finset.sum_mul, decompose_finset_sum_val]
              refine Finset.sum_eq_zero fun a ha ↦ ?_
              rw [Finset.mul_sum, decompose_finset_sum_val]
              refine Finset.sum_eq_zero fun b hb ↦ ?_
              have ha_ge : n ≤ a := by
                by_contra! hlt
                exact DFinsupp.mem_support_iff.mp ha (Subtype.ext (ih_n a hlt))
              have hb_pos : 1 ≤ b := by
                by_contra! hlt
                exact DFinsupp.mem_support_iff.mp hb (Subtype.ext (hx b hlt))
              have hmul_mem :
                  (DirectSum.decompose (homogeneousSubmodule V K) (x ^ n) a : S) *
                    (DirectSum.decompose (homogeneousSubmodule V K) x b : S) ∈
                  homogeneousSubmodule V K (a + b) :=
                SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
              change (DirectSum.decompose (homogeneousSubmodule V K)
                ((DirectSum.decompose (homogeneousSubmodule V K) (x ^ n) a : S) *
                  (DirectSum.decompose (homogeneousSubmodule V K) x b : S)) k : S) = 0
              rw [DirectSum.decompose_of_mem_ne _ hmul_mem (by omega)]
          have hge_pow_d :
              (DirectSum.decompose (homogeneousSubmodule V K) (g_ge ^ (d + 1)) d : S) = 0 :=
            hpow_proj0 (d + 1) g_ge (fun k hk ↦ hg_ge_deg k (by omega)) d (Nat.lt_succ_self d)
          have hsub_mem :
              (DirectSum.decompose (homogeneousSubmodule V K) (g_ge ^ (d + 1) - g_ge) d : S) ∈
                I := hI d (hpow_g_ge d)
          change ((DirectSum.decompose (homogeneousSubmodule V K) (g_ge ^ (d + 1) - g_ge) d :
            homogeneousSubmodule V K d) : S) ∈ I at hsub_mem
          rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
            hge_pow_d, zero_sub, neg_mem_iff] at hsub_mem
          have hge_d :
              (DirectSum.decompose (homogeneousSubmodule V K) g_ge d : S) =
                (DirectSum.decompose (homogeneousSubmodule V K) g d : S) := by
            change ((DirectSum.decompose (homogeneousSubmodule V K) (g - g_lt) d :
              homogeneousSubmodule V K d) : S) = _
            rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub]
            have hg_lt_d : (DirectSum.decompose (homogeneousSubmodule V K) g_lt d : S) = 0 := by
              dsimp [g_lt]
              rw [decompose_finset_sum_val, Finset.sum_eq_zero]
              intro j hj
              have hjd : j ≠ d := (Finset.mem_range.mp hj).ne
              change ((DirectSum.decompose (homogeneousSubmodule V K)
                ((DirectSum.decompose (homogeneousSubmodule V K) g j :
                  homogeneousSubmodule V K j) : S) d :
                homogeneousSubmodule V K d) : S) = 0
              rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ hjd.symm]
              rfl
            rw [hg_lt_d, sub_zero]
          rwa [← hge_d]
    rw [← DirectSum.sum_support_decompose (homogeneousSubmodule V K) g]
    exact I.sum_mem fun d _ ↦ hgrad_mem d
  rcases hconst_dich with h0 | h1
  · left
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_idem f he h0)
  · right
    have h0' : constantCoeff (1 - f) = 0 := by simp [h1]
    have hmem : 1 - f ∈ I := hker_idem (1 - f) h1e h0'
    rw [eq_comm, ← sub_eq_zero]
    change Ideal.Quotient.mk I 1 - Ideal.Quotient.mk I f = 0
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem

/-- **Grade upper bound by Krull dimension.** Over a field `K` and finite variable type `V`, for
any proper homogeneous ideal `I ≠ ⊤` of `S = MvPolynomial V K`,
`(idealOfVars V K).depth (ModuleCat.of S (S ⧸ I)) ≤ ringKrullDim (S ⧸ I)`. -/
theorem IsHomogeneous.depth_idealOfVars_quotient_le_ringKrullDim {K : Type u} {V : Type v}
    [Field K] [Finite V] {I : Ideal (MvPolynomial V K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule V K)) (hI_ne : I ≠ ⊤) :
    ((idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) :
        WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial V K ⧸ I) := by
  let S := MvPolynomial V K
  let R := S ⧸ I
  let 𝔪 : Ideal S := idealOfVars V K
  have hI_le : I ≤ 𝔪 := isHomogeneous_le_idealOfVars hI hI_ne
  let 𝔪bar : Ideal R := 𝔪.map (Ideal.Quotient.mk I)
  have h𝔪bar_max : 𝔪bar.IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      ((Ideal.mk_ker (I := I)).trans_le hI_le)
  have : 𝔪bar.IsPrime := h𝔪bar_max.isPrime
  have : IsNoetherianRing S := MvPolynomial.isNoetherianRing
  have : IsNoetherianRing R := isNoetherianRing_of_surjective S R (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have hsc : 𝔪.depth (ModuleCat.of S R) = 𝔪bar.depth (ModuleCat.of R R) := by
    rw [Ideal.depth_restrictScalars_eq_map (A := S) (S := R) (N := R) 𝔪]
    rfl
  have hle_loc : 𝔪bar.depth (ModuleCat.of R R) ≤
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime 𝔪bar) (Localization.AtPrime 𝔪bar)) := by
    have h1 := (Ideal.le_depth_iff_forall_prime 𝔪bar (ModuleCat.of R R)).mp le_rfl 𝔪bar le_rfl
    exact h1.trans_eq (IsLocalRing.depth_eq_of_linearEquiv
      (LocalizedModule.equivLocalization 𝔪bar.primeCompl))
  have hloc_le_dim : (IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime 𝔪bar) (Localization.AtPrime 𝔪bar)) : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime 𝔪bar) := by
    rw [← Module.supportDim_self_eq_ringKrullDim]
    exact IsLocalRing.depth_le_supportDim
  have hdim_loc_eq : ringKrullDim (Localization.AtPrime 𝔪bar) = (𝔪bar.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪bar _
  have hht_le : (𝔪bar.height : WithBot ℕ∞) ≤ ringKrullDim R :=
    Ideal.height_le_ringKrullDim_of_isPrime
  rw [hsc]
  exact (WithBot.coe_le_coe.mpr hle_loc).trans (hloc_le_dim.trans (hdim_loc_eq ▸ hht_le))

/-- **Height-unmixedness of Cohen–Macaulay homogeneous quotients.** Over a field `K` and finite
variable type `V`, if `I` is a homogeneous ideal of `S = MvPolynomial V K` such that `S ⧸ I` is a
Cohen–Macaulay ring, then `I` is height-unmixed of height `I.height`:
`associatedPrimes S (S ⧸ I) = I.minimalPrimes` and every `p ∈ associatedPrimes S (S ⧸ I)` has
`p.height = I.height`. -/
theorem IsHomogeneous.isHeightUnmixed_of_isCohenMacaulay_quotient {K V : Type*} [Field K]
    [Finite V] {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (homogeneousSubmodule V K))
    [hCM : TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ I)] :
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I) = I.minimalPrimes ∧
      ∀ p ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I), p.height = I.height := by
  let S := MvPolynomial V K
  let R := S ⧸ I
  by_cases hI_ne : I = ⊤
  · subst hI_ne
    have : Subsingleton (S ⧸ (⊤ : Ideal S)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [associatedPrimes.eq_empty_of_subsingleton, Ideal.minimalPrimes_top]
    exact ⟨rfl, fun p hp ↦ (Set.notMem_empty p hp).elim⟩
  · have : IsNoetherianRing S := MvPolynomial.isNoetherianRing
    have : Module.IsGloballyCohenMacaulay R R := Module.isGloballyCohenMacaulay_self_iff.mpr hCM
    have : Module.IsGloballyCohenMacaulay S R :=
      (Module.isGloballyCohenMacaulay_restrictScalars_iff_of_surjective
        (R := S) (T := R) (N := R) Ideal.Quotient.mk_surjective).mpr this
    have hass_eq : associatedPrimes S R = I.minimalPrimes := by
      have h1 := this.associatedPrimes_eq_minimalPrimes
      rwa [Ideal.annihilator_quotient] at h1
    have : ConnectedSpace (PrimeSpectrum R) :=
      IsHomogeneous.connectedSpace_primeSpectrum_quotient hI hI_ne
    have : Algebra.FiniteType K R :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
    obtain ⟨d, -, hmin_dim, -, -⟩ := Ring.exists_dim_of_isCohenMacaulay_of_connectedSpace K R
    have hconst_ht : ∀ p ∈ I.minimalPrimes, p.height = I.height := by
      let f := Ideal.Quotient.mk I
      have hcard_S : ringKrullDim S = (Nat.card V : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add]
      have h_all : ∀ p ∈ I.minimalPrimes,
          (p.height : WithBot ℕ∞) + (d : WithBot ℕ∞) = (Nat.card V : WithBot ℕ∞) := by
        intro p hp
        have : p.IsPrime := hp.isPrime
        let P : Ideal R := p.map f
        have hp_ker : RingHom.ker f ≤ p := (Ideal.mk_ker (I := I)).trans_le hp.le
        have : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hp_ker
        have hP_min : P ∈ minimalPrimes R := by
          refine ⟨⟨this, bot_le⟩, fun Q ⟨hQ, _⟩ hQP ↦ ?_⟩
          have hQp_prime : (Q.comap f).IsPrime := Ideal.comap_isPrime Q f
          have hIQ : I ≤ Q.comap f := (Ideal.mk_ker (I := I)).symm.trans_le (Ideal.ker_le_comap f)
          have hQ_le_p : Q.comap f ≤ p := by
            calc Q.comap f ≤ P.comap f := Ideal.comap_mono hQP
              _ = p := by
                rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,
                  ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hp.le]
          have hpQ : p ≤ Q.comap f := hp.2 ⟨hQp_prime, hIQ⟩ hQ_le_p
          exact (Ideal.map_mono hpQ).trans_eq
            (Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective Q)
        have hdimP : ringKrullDim (R ⧸ P) = d := hmin_dim P hP_min
        have eQuot : S ⧸ p ≃+* R ⧸ P :=
          (DoubleQuot.quotQuotEquivQuotOfLE hp.le).symm
        have hdim_p : ringKrullDim (S ⧸ p) = d := by
          rw [ringKrullDim_eq_of_ringEquiv eQuot, hdimP]
        have : IsDomain (S ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr inferInstance
        have hcat := Ideal.height_add_ringKrullDim_quotient_of_finiteType K p
        rwa [hdim_p, hcard_S] at hcat
      intro p hp
      obtain ⟨p₀, hp₀⟩ := Ideal.nonempty_minimalPrimes hI_ne
      have h_eq_min : ∀ q ∈ I.minimalPrimes, q.height = p₀.height := fun q hq ↦ by
        have hq_ne : q.height ≠ ⊤ := Ideal.height_ne_top hq.isPrime.ne_top
        have hp₀_ne : p₀.height ≠ ⊤ := Ideal.height_ne_top hp₀.isPrime.ne_top
        lift q.height to ℕ using hq_ne with dq hdq
        lift p₀.height to ℕ using hp₀_ne with dp₀ hdp₀
        have hq' := h_all q hq
        have hp₀' := h_all p₀ hp₀
        rw [← hdq] at hq'
        rw [← hdp₀] at hp₀'
        have h1 : dq + d = Nat.card V := by exact_mod_cast hq'
        have h2 : dp₀ + d = Nat.card V := by exact_mod_cast hp₀'
        exact congrArg Nat.cast (by omega)
      have hI_ht : I.height = p₀.height := by
        rw [I.height_eq_inf_minimalPrimes]
        exact le_antisymm (iInf₂_le p₀ hp₀) (le_iInf₂ fun q hq ↦ (h_eq_min q hq).ge)
      exact (h_eq_min p hp).trans hI_ht.symm
    exact ⟨hass_eq, fun p hp ↦ hconst_ht p (hass_eq ▸ hp)⟩

/-! ### 2. Graded local-to-global Cohen–Macaulay equivalence -/

private noncomputable def evalHomogList {K : Type u} {V : Type v} [CommRing K]
    (fs : List (MvPolynomial V K)) :
    MvPolynomial (Fin fs.length) K →ₐ[K] MvPolynomial V K :=
  aeval fun i : Fin fs.length ↦ fs[i]

private lemma span_bounded_compl_quotient {K : Type u} {V : Type v} [Field K] [Finite V]
    {H : Ideal (MvPolynomial V K)} {N : ℕ} (hpow : idealOfVars V K ^ N ≤ H) :
    ∃ mons : Finset (V →₀ ℕ),
      Submodule.span K ((fun e ↦ Ideal.Quotient.mk H (monomial e (1 : K))) '' (mons : Set _)) =
        ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let mons : Finset (V →₀ ℕ) :=
    (Finset.univ : Finset (V → Fin N)).image fun e ↦
      Finsupp.equivFunOnFinite.symm fun v ↦ (e v).val
  refine ⟨mons, ?_⟩
  rw [_root_.eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hsm : Ideal.Quotient.mk H (monomial m (f.coeff m)) =
      f.coeff m • Ideal.Quotient.mk H (monomial m (1 : K)) := by
    conv_lhs => rw [← mul_one (f.coeff m), ← C_mul_monomial, C_eq_algebraMap, ← Algebra.smul_def]
    change Ideal.Quotient.mkₐ K H (f.coeff m • monomial m (1 : K)) = _
    rw [map_smul]
    rfl
  rw [hsm]
  refine Submodule.smul_mem _ _ ?_
  by_cases hm : ∀ v : V, m v < N
  · refine Submodule.subset_span ⟨m, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun v ↦ ⟨m v, hm v⟩, Finset.mem_univ _, ?_⟩
    ext v
    simp
  · push Not at hm
    obtain ⟨v, hv⟩ := hm
    have hmem_pow : monomial m (1 : K) ∈ idealOfVars V K ^ N := by
      have hle : Finsupp.single v N ≤ m := Finsupp.single_le_iff.mpr hv
      have hXv : (X v : MvPolynomial V K) ^ N ∈ idealOfVars V K ^ N :=
        Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self v)) N
      rw [X_pow_eq_monomial] at hXv
      exact monomial_one_mem_of_le hle hXv
    have hzero : Ideal.Quotient.mk H (monomial m (1 : K)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hpow hmem_pow)
    rw [hzero]
    exact Submodule.zero_mem _

private lemma smul_evalHomogList_quot {K : Type u} {V : Type v} [Field K]
    (I : Ideal (MvPolynomial V K)) (fs : List (MvPolynomial V K))
    (p : MvPolynomial (Fin fs.length) K) (x : MvPolynomial V K ⧸ I) :
    let φ : MvPolynomial (Fin fs.length) K →ₐ[K] (MvPolynomial V K ⧸ I) :=
      (Ideal.Quotient.mkₐ K I).comp (evalHomogList fs)
    let _ : Algebra (MvPolynomial (Fin fs.length) K) (MvPolynomial V K ⧸ I) :=
      φ.toRingHom.toAlgebra
    p • x = (evalHomogList fs p) • x := rfl

private theorem span_over_poly_of_homog_quotient {K : Type u} {V : Type v} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (homogeneousSubmodule V K))
    (fs : List (MvPolynomial V K))
    (hfs_pos : ∀ f ∈ fs, ∃ d : ℕ, 0 < d ∧ f ∈ homogeneousSubmodule V K d)
    (us : List (MvPolynomial V K))
    (hus_hom : ∀ u ∈ us, ∃ d : ℕ, u ∈ homogeneousSubmodule V K d)
    (hus_span : Submodule.span K (Set.range fun j : Fin us.length ↦
      Ideal.Quotient.mk (I ⊔ Ideal.ofList fs) us[j]) = ⊤) :
    let P := MvPolynomial (Fin fs.length) K
    let φ : P →ₐ[K] (MvPolynomial V K ⧸ I) :=
      (Ideal.Quotient.mkₐ K I).comp (evalHomogList fs)
    let _ : Algebra P (MvPolynomial V K ⧸ I) := φ.toRingHom.toAlgebra
    Submodule.span P (Set.range fun j : Fin us.length ↦ Ideal.Quotient.mk I us[j]) = ⊤ := by
  classical
  intro P φ _
  let S := MvPolynomial V K
  let R := S ⧸ I
  let M : Submodule P R :=
    Submodule.span P (Set.range fun j : Fin us.length ↦ Ideal.Quotient.mk I us[j])
  have hF_hom : (Ideal.ofList fs).IsHomogeneous (homogeneousSubmodule V K) :=
    Ideal.homogeneous_span _ _ fun f hf ↦ let ⟨d, _, hd⟩ := hfs_pos f hf; ⟨d, hd⟩
  have hIF_hom : (I ⊔ Ideal.ofList fs).IsHomogeneous (homogeneousSubmodule V K) := hI.sup hF_hom
  have hhom_mem :
      ∀ (n : ℕ) (g : S), g ∈ homogeneousSubmodule V K n → Ideal.Quotient.mk I g ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hg_deg
      let πH := Ideal.Quotient.mk (I ⊔ Ideal.ofList fs)
      have hmem_span : πH g ∈ Submodule.span K (Set.range fun j : Fin us.length ↦ πH us[j]) :=
        hus_span ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem_span
      have hc_sum : ∑ j : Fin us.length, c j • πH us[j] = πH g := by
        simpa [Finsupp.sum_fintype] using hc
      have hdiff_mem : g - ∑ j : Fin us.length, c j • us[j] ∈ I ⊔ Ideal.ofList fs := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
        have hsum_eq : ∑ j : Fin us.length, πH (c j • us[j]) = πH g := by
          rw [← hc_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.smul_def, map_mul]
          change Ideal.Quotient.mkₐ K (I ⊔ Ideal.ofList fs) (algebraMap K S (c j)) * πH us[j] =
            c j • πH us[j]
          rw [AlgHom.commutes, Algebra.smul_def]
        rw [hsum_eq, sub_self]
      let degU (j : Fin us.length) : ℕ := (hus_hom us[j] (List.getElem_mem _)).choose
      have hdegU (j : Fin us.length) : us[j] ∈ homogeneousSubmodule V K (degU j) :=
        (hus_hom us[j] (List.getElem_mem _)).choose_spec
      let g' : S := (DirectSum.decompose (homogeneousSubmodule V K)
        (g - ∑ j : Fin us.length, c j • us[j]) n : S)
      have hg'_eq : g' = g - ∑ j : Fin us.length,
          if degU j = n then c j • us[j] else 0 := by
        change ((DirectSum.decompose (homogeneousSubmodule V K)
          (g - ∑ j : Fin us.length, c j • us[j]) n :
          homogeneousSubmodule V K n) : S) = _
        rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
          DirectSum.decompose_of_mem_same _ hg_deg, decompose_finset_sum_val]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcj_deg : c j • us[j] ∈ homogeneousSubmodule V K (degU j) :=
          Submodule.smul_mem _ (c j) (hdegU j)
        change ((DirectSum.decompose (homogeneousSubmodule V K) (c j • us[j]) n :
          homogeneousSubmodule V K n) : S) = _
        split_ifs with hdn
        · rw [hdn] at hcj_deg
          exact DirectSum.decompose_of_mem_same (homogeneousSubmodule V K) hcj_deg
        · exact DirectSum.decompose_of_mem_ne (homogeneousSubmodule V K) hcj_deg hdn
      have hg'_mem : g' ∈ I ⊔ Ideal.ofList fs := hIF_hom n hdiff_mem
      obtain ⟨a, haI, b, hbF, hab⟩ := Submodule.mem_sup.mp hg'_mem
      let a_n : S := (DirectSum.decompose (homogeneousSubmodule V K) a n : S)
      let b_n : S := (DirectSum.decompose (homogeneousSubmodule V K) b n : S)
      have ha_n : a_n ∈ I := hI n haI
      have hb_n : b_n ∈ Ideal.ofList fs := hF_hom n hbF
      have hg'_split : g' = a_n + b_n := by
        have hdec := congrArg (fun x : S ↦ (DirectSum.decompose (homogeneousSubmodule V K) x n : S))
          hab.symm
        have hg'_deg : g' ∈ homogeneousSubmodule V K n := SetLike.coe_mem _
        rw [DirectSum.decompose_of_mem_same _ hg'_deg] at hdec
        change g' = ((DirectSum.decompose (homogeneousSubmodule V K) (a + b) n :
          homogeneousSubmodule V K n) : S) at hdec
        rwa [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] at hdec
      obtain ⟨t, coeff, elem, hsum_b⟩ := Submodule.mem_span_set'.mp hb_n
      have hb_n_eq : b_n = ∑ k : Fin t,
          if (hfs_pos (elem k).val (elem k).property).choose ≤ n then
            ((DirectSum.decompose (homogeneousSubmodule V K) (coeff k)
                (n - (hfs_pos (elem k).val (elem k).property).choose) : S) * (elem k).val)
          else 0 := by
        have h1 : b_n = (DirectSum.decompose (homogeneousSubmodule V K) b_n n : S) := by
          dsimp [b_n]
          rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
        rw [h1, ← hsum_b, decompose_finset_sum_val]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hspec := (hfs_pos (elem k).val (elem k).property).choose_spec
        change ((DirectSum.decompose (homogeneousSubmodule V K)
          (coeff k * (elem k).val) n : homogeneousSubmodule V K n) : S) = _
        rw [DirectSum.coe_decompose_mul_of_right_mem _ n hspec.2]
      have hb_n_mem : Ideal.Quotient.mk I b_n ∈ M := by
        rw [hb_n_eq, map_sum]
        refine M.sum_mem fun k _ ↦ ?_
        split_ifs with hle
        · have hspec := (hfs_pos (elem k).val (elem k).property).choose_spec
          have hlt : n - (hfs_pos (elem k).val (elem k).property).choose < n := by
            have hd_pos : 0 < (hfs_pos (elem k).val (elem k).property).choose := hspec.1
            omega
          have hcoeff_M : Ideal.Quotient.mk I (DirectSum.decompose (homogeneousSubmodule V K)
              (coeff k) (n - (hfs_pos (elem k).val (elem k).property).choose) : S) ∈ M :=
            ih _ hlt _ (SetLike.coe_mem _)
          obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp (elem k).property
          have hmul_eq : Ideal.Quotient.mk I
              ((DirectSum.decompose (homogeneousSubmodule V K) (coeff k)
                  (n - (hfs_pos (elem k).val (elem k).property).choose) : S) * (elem k).val) =
              (X (⟨i, hi_len⟩ : Fin fs.length) : P) •
                Ideal.Quotient.mk I (DirectSum.decompose (homogeneousSubmodule V K) (coeff k)
                  (n - (hfs_pos (elem k).val (elem k).property).choose) : S) := by
            rw [smul_evalHomogList_quot]
            change _ = (evalHomogList fs (X ⟨i, hi_len⟩)) • _
            rw [evalHomogList, aeval_X]
            change Ideal.Quotient.mk I _ = fs[i] • Ideal.Quotient.mk I _
            rw [hi_eq, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_comm]
          rw [hmul_eq]
          exact M.smul_mem _ hcoeff_M
        · rw [map_zero]
          exact M.zero_mem
      have ha_n_zero : Ideal.Quotient.mk I a_n = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha_n
      have hg'_mem_M : Ideal.Quotient.mk I g' ∈ M := by
        rw [hg'_split, map_add, ha_n_zero, zero_add]
        exact hb_n_mem
      have hsum_mem_M : Ideal.Quotient.mk I (∑ j : Fin us.length,
          if degU j = n then c j • us[j] else 0) ∈ M := by
        rw [map_sum]
        refine M.sum_mem fun j _ ↦ ?_
        split_ifs
        · have hsmul : Ideal.Quotient.mk I (c j • us[j]) =
              (C (c j) : P) • Ideal.Quotient.mk I us[j] := by
            change Ideal.Quotient.mkₐ K I (c j • us[j]) = _
            rw [map_smul, smul_evalHomogList_quot, evalHomogList, aeval_C, Algebra.smul_def,
              Algebra.smul_def]
            rfl
          rw [hsmul]
          exact M.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        · rw [map_zero]
          exact M.zero_mem
      have hadd := M.add_mem hg'_mem_M hsum_mem_M
      rw [← map_add, hg'_eq, sub_add_cancel] at hadd
      exact hadd
  rw [_root_.eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule V K) f, map_sum]
  exact M.sum_mem fun d _ ↦ hhom_mem d _ (SetLike.coe_mem _)

private lemma smul_quot_eq_zero_iff_mem_sup {R : Type*} [CommRing R] (I J : Ideal R) (x : R) :
    Ideal.Quotient.mk I x ∈ J • (⊤ : Submodule R (R ⧸ I)) ↔ x ∈ I ⊔ J := by
  rw [Submodule.mem_sup]
  constructor
  · intro hx
    have hex : ∀ z ∈ J • (⊤ : Submodule R (R ⧸ I)), ∃ y ∈ J, Ideal.Quotient.mk I y = z := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr w _
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective w
        exact ⟨r * u, J.mul_mem_right u hr, by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]⟩
      · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, map_add _ _ _⟩
    obtain ⟨y, hyJ, hyx⟩ := hex _ hx
    refine ⟨x - y, ?_, y, hyJ, by ring⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hyx, sub_self]
  · rintro ⟨a, haI, b, hbJ, rfl⟩
    have hmap : Ideal.Quotient.mk I (a + b) = b • Ideal.Quotient.mk I 1 := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr haI, zero_add, map_one, mul_one]
    rw [hmap]
    exact Submodule.smul_mem_smul hbJ trivial

private lemma isWeaklyRegular_cons_tail_quotient {R : Type*} [CommRing R] (I : Ideal R)
    (f : R) (fs' : List R) (hreg : IsWeaklyRegular (R ⧸ I) (f :: fs')) :
    IsWeaklyRegular (R ⧸ (I ⊔ Ideal.span {f})) fs' := by
  let eQuot : QuotSMulTop f (R ⧸ I) ≃ₗ[R] (R ⧸ (I ⊔ Ideal.span {f})) := by
    let π : R ⧸ I →ₗ[R] R ⧸ (I ⊔ Ideal.span {f}) := Submodule.factor le_sup_left
    have hker : LinearMap.ker π = f • (⊤ : Submodule R (R ⧸ I)) := by
      ext z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) x = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Submodule.ideal_span_singleton_smul,
        smul_quot_eq_zero_iff_mem_sup]
    exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (π.quotKerEquivOfSurjective (Submodule.factor_surjective _))
  exact (eQuot.isWeaklyRegular_congr fs').mp ((isWeaklyRegular_cons_iff _ _ _).mp hreg).2

private lemma linearIndependent_over_poly_of_isWeaklyRegular {K : Type u} {V : Type v}
    [Field K] {I : Ideal (MvPolynomial V K)} (fs : List (MvPolynomial V K))
    (hreg : IsWeaklyRegular (MvPolynomial V K ⧸ I) fs)
    (us : List (MvPolynomial V K))
    (hus_indep : LinearIndependent K fun j : Fin us.length ↦
      Ideal.Quotient.mk (I ⊔ Ideal.ofList fs) us[j]) :
    let P := MvPolynomial (Fin fs.length) K
    let φ : P →ₐ[K] (MvPolynomial V K ⧸ I) :=
      (Ideal.Quotient.mkₐ K I).comp (evalHomogList fs)
    let _ : Algebra P (MvPolynomial V K ⧸ I) := φ.toRingHom.toAlgebra
    LinearIndependent P fun j : Fin us.length ↦ Ideal.Quotient.mk I us[j] := by
  classical
  induction fs generalizing I with
  | nil =>
    intro P φ _
    rw [Fintype.linearIndependent_iff]
    intro c hsum j
    have : IsEmpty (Fin ([] : List (MvPolynomial V K)).length) := Fin.isEmpty
    have hc_const (i : Fin us.length) : c i = C (constantCoeff (c i)) := by
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      rw [coeff_zero_C, constantCoeff_eq]
    have hzero : (∑ i : Fin us.length, constantCoeff (c i) •
        Ideal.Quotient.mk (I ⊔ Ideal.ofList []) us[i]) = 0 := by
      let πH : (MvPolynomial V K ⧸ I) →ₗ[K]
          (MvPolynomial V K ⧸ (I ⊔ Ideal.ofList [])) :=
        (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.ofList [])).restrictScalars K
      have hz := congrArg πH hsum
      rw [map_sum, map_zero] at hz
      rw [← hz]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [hc_const i]
      have hact : (C (constantCoeff (c i)) : P) • Ideal.Quotient.mk I us[i] =
          constantCoeff (c i) • Ideal.Quotient.mk I us[i] := by
        rw [smul_evalHomogList_quot, evalHomogList, aeval_C, Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [hact, map_smul]
      rfl
    have hc0 := (Fintype.linearIndependent_iff.mp hus_indep) (fun i ↦ constantCoeff (c i)) hzero j
    rw [hc_const j, hc0, map_zero]
  | cons f fs' ih =>
    intro P φ _
    let S := MvPolynomial V K
    let I' := I ⊔ Ideal.span {f}
    have hreg0 : IsSMulRegular (S ⧸ I) f := (isWeaklyRegular_cons_iff _ _ _).mp hreg |>.1
    have hreg_I' : IsWeaklyRegular (S ⧸ I') fs' :=
      isWeaklyRegular_cons_tail_quotient I f fs' hreg
    have hus_indep' : LinearIndependent K fun j : Fin us.length ↦
        Ideal.Quotient.mk (I' ⊔ Ideal.ofList fs') us[j] := by
      have heq : I' ⊔ Ideal.ofList fs' = I ⊔ Ideal.ofList (f :: fs') := by
        dsimp [I']
        rw [sup_assoc, Ideal.ofList_cons]
      let eI : (S ⧸ (I ⊔ Ideal.ofList (f :: fs'))) ≃ₗ[K] (S ⧸ (I' ⊔ Ideal.ofList fs')) :=
        (Submodule.quotEquivOfEq _ _ heq).symm.restrictScalars K
      exact hus_indep.map' eI.toLinearMap (LinearEquiv.ker eI)
    let P' := MvPolynomial (Fin fs'.length) K
    let φ' : P' →ₐ[K] (S ⧸ I') := (Ideal.Quotient.mkₐ K I').comp (evalHomogList fs')
    let _ : Algebra P' (S ⧸ I') := φ'.toRingHom.toAlgebra
    have hIH := ih hreg_I' hus_indep'
    let φ0 : P' →ₐ[K] (S ⧸ I) := (Ideal.Quotient.mkₐ K I).comp (evalHomogList fs')
    let _ : Algebra P' (S ⧸ I) := φ0.toRingHom.toAlgebra
    let eSplit : P ≃ₐ[K] Polynomial P' := MvPolynomial.finSuccEquiv K fs'.length
    have hφ_split (p : P) : φ p = (Polynomial.aeval (Ideal.Quotient.mk I f)) (eSplit p) := by
      let ψ : P →ₐ[K] (S ⧸ I) :=
        { toRingHom := (Polynomial.eval₂RingHom φ0.toRingHom (Ideal.Quotient.mk I f)).comp
            eSplit.toRingHom
          commutes' c := by
            change Polynomial.eval₂ φ0.toRingHom (Ideal.Quotient.mk I f)
              (eSplit (algebraMap K P c)) = algebraMap K (S ⧸ I) c
            rw [AlgEquiv.commutes, IsScalarTower.algebraMap_eq K P' (Polynomial P'),
              RingHom.comp_apply, Polynomial.algebraMap_eq, Polynomial.eval₂_C]
            exact φ0.commutes c }
      have heq : φ = ψ := MvPolynomial.algHom_ext fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · change φ (X (0 : Fin (f :: fs').length)) =
            Polynomial.eval₂ φ0.toRingHom (Ideal.Quotient.mk I f) (eSplit (X 0))
          rw [finSuccEquiv_X_zero, Polynomial.eval₂_X]
          dsimp only [φ, AlgHom.comp_apply, evalHomogList]
          rw [aeval_X]
          rfl
        · change φ (X (j.succ : Fin (f :: fs').length)) =
            Polynomial.eval₂ φ0.toRingHom (Ideal.Quotient.mk I f) (eSplit (X j.succ))
          rw [finSuccEquiv_X_succ, Polynomial.eval₂_C]
          dsimp only [φ, φ0, AlgHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            evalHomogList]
          rw [aeval_X, aeval_X]
          rfl
      exact AlgHom.congr_fun heq p
    have hcoeff_split : ∀ (m : ℕ) (c : Fin us.length → P),
        (∀ j, (eSplit (c j)).natDegree < m) →
        (∑ j : Fin us.length, c j • Ideal.Quotient.mk I us[j]) = 0 →
        ∀ j : Fin us.length, c j = 0 := by
      intro m
      induction m with
      | zero =>
        intro c hdeg _ j
        exact absurd (hdeg j) (Nat.not_lt_zero _)
      | succ m ih_m =>
        intro c hdeg hsum
        have hnat_zero : ∀ j : Fin us.length, (eSplit (c j)).coeff 0 = 0 := by
          let πI' : (S ⧸ I) →+* (S ⧸ I') :=
            Ideal.quotientMap I' (RingHom.id S) (le_sup_left : I ≤ I')
          have hπ_sum := congrArg πI' hsum
          rw [map_sum, map_zero] at hπ_sum
          have hterm (j : Fin us.length) :
              πI' (c j • Ideal.Quotient.mk I us[j]) =
                ((eSplit (c j)).coeff 0) • Ideal.Quotient.mk I' us[j] := by
            have hleft : πI' (φ (c j)) = φ' ((eSplit (c j)).coeff 0) := by
              rw [hφ_split (c j)]
              induction (eSplit (c j)) using Polynomial.induction_on' with
              | add p q hp hq =>
                simp only [map_add, Polynomial.coeff_add] at hp hq ⊢; rw [hp, hq]
              | monomial n a =>
                rcases Nat.eq_zero_or_pos n with rfl | hn_pos
                · simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C,
                    Polynomial.coeff_C_zero]
                  change πI' (φ0 a) = φ' a
                  induction a using MvPolynomial.induction_on with
                  | C k =>
                    have h1 : φ0 (C k) = Ideal.Quotient.mk I (C k) := by
                      dsimp only [φ0, AlgHom.comp_apply, evalHomogList]
                      rw [aeval_C, C_eq_algebraMap, Ideal.Quotient.mkₐ_eq_mk]
                    have h2 : φ' (C k) = Ideal.Quotient.mk I' (C k) := by
                      dsimp only [φ', AlgHom.comp_apply, evalHomogList]
                      rw [aeval_C, C_eq_algebraMap, Ideal.Quotient.mkₐ_eq_mk]
                    rw [h1, h2]
                    rfl
                  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
                  | mul_X a idx ha =>
                    rw [map_mul, map_mul, map_mul, ha]
                    have h1 : φ0 (X idx) = Ideal.Quotient.mk I fs'[idx] := by
                      dsimp only [φ0, AlgHom.comp_apply, evalHomogList]
                      rw [aeval_X, Ideal.Quotient.mkₐ_eq_mk]
                    have h2 : φ' (X idx) = Ideal.Quotient.mk I' fs'[idx] := by
                      dsimp only [φ', AlgHom.comp_apply, evalHomogList]
                      rw [aeval_X, Ideal.Quotient.mkₐ_eq_mk]
                    rw [h1, h2]
                    rfl
                · have hcf : (Polynomial.monomial n a).coeff 0 = 0 :=
                    Polynomial.coeff_monomial_of_ne a hn_pos.ne
                  rw [hcf, map_zero, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                    Polynomial.aeval_X, map_mul, map_pow]
                  have hf_zero : πI' (Ideal.Quotient.mk I f) = 0 := by
                    change Ideal.Quotient.mk I' f = 0
                    rw [Ideal.Quotient.eq_zero_iff_mem]
                    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
                  rw [hf_zero, zero_pow hn_pos.ne', mul_zero]
            change πI' (φ (c j) * Ideal.Quotient.mk I us[j]) =
              φ' ((eSplit (c j)).coeff 0) * Ideal.Quotient.mk I' us[j]
            rw [map_mul, hleft]
            rfl
          have hcomb : (∑ j : Fin us.length,
              ((eSplit (c j)).coeff 0) • Ideal.Quotient.mk I' us[j]) = 0 := by
            rw [← hπ_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
          exact (Fintype.linearIndependent_iff.mp hIH) (fun j ↦ (eSplit (c j)).coeff 0) hcomb
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · intro j
          have hdeg0 : (eSplit (c j)).natDegree = 0 := Nat.lt_one_iff.mp (hdeg j)
          have hcj0 : eSplit (c j) = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hnat_zero j, map_zero]
          exact eSplit.injective (hcj0.trans (map_zero eSplit).symm)
        · have hdiv : ∀ j : Fin us.length, ∃ r : Polynomial P',
              eSplit (c j) = Polynomial.X * r ∧ r.natDegree < m := fun j ↦ by
            have h0 := hnat_zero j
            refine ⟨(eSplit (c j)).divX, ?_, ?_⟩
            · have heq := Polynomial.X_mul_divX_add (eSplit (c j))
              rw [h0, map_zero, add_zero] at heq
              exact heq.symm
            · rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
              have hlt := hdeg j
              omega
          choose r hr_eq hr_deg using hdiv
          let c' : Fin us.length → P := fun j ↦ eSplit.symm (r j)
          have hc_eq (j : Fin us.length) : c j = (X 0 : P) * c' j := by
            apply eSplit.injective
            rw [map_mul, AlgEquiv.apply_symm_apply, hr_eq j, finSuccEquiv_X_zero]
          have hmul_sum : (Ideal.Quotient.mk I f) *
              (∑ j : Fin us.length, c' j • Ideal.Quotient.mk I us[j]) = 0 := by
            rw [Finset.mul_sum, ← hsum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hc_eq j, mul_smul]
            have hfx : (X 0 : P) • (c' j • Ideal.Quotient.mk I us[j]) =
                Ideal.Quotient.mk I f * (c' j • Ideal.Quotient.mk I us[j]) := by
              rw [Algebra.smul_def]
              change φ (X (0 : Fin (f :: fs').length)) * _ = _
              have hx0 : φ (X (0 : Fin (f :: fs').length)) = Ideal.Quotient.mk I f := by
                dsimp only [φ, AlgHom.comp_apply, evalHomogList]
                rw [aeval_X]
                rfl
              rw [hx0]
            exact hfx.symm
          have hsum' : (∑ j : Fin us.length, c' j • Ideal.Quotient.mk I us[j]) = 0 :=
            hreg0.right_eq_zero_of_smul (by
              change Ideal.Quotient.mk I f * _ = 0
              exact hmul_sum)
          have hc'_deg : ∀ j : Fin us.length, (eSplit (c' j)).natDegree < m := fun j ↦ by
            simpa [c'] using hr_deg j
          have hc'0 := ih_m c' hc'_deg hsum'
          intro j
          rw [hc_eq j, hc'0 j, mul_zero]
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    let N : ℕ := Finset.univ.sup (fun j : Fin us.length ↦ (eSplit (c j)).natDegree) + 1
    exact hcoeff_split N c
      (fun j ↦ Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ (eSplit (c j)).natDegree)
        (Finset.mem_univ j)))
      hsum

private lemma exists_homog_regular_list_quotient {K : Type u} {V : Type v} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (homogeneousSubmodule V K))
    (hI_ne : I ≠ ⊤) (d : ℕ)
    (hd : (d : ℕ∞) ≤ (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I))) :
    ∀ k ≤ d, ∃ fs : List (MvPolynomial V K), fs.length = k ∧
      (∀ f ∈ fs, ∃ deg : ℕ, 0 < deg ∧ f ∈ homogeneousSubmodule V K deg) ∧
      IsWeaklyRegular (MvPolynomial V K ⧸ I) fs := by
  classical
  let S := MvPolynomial V K
  let 𝔪 := idealOfVars V K
  have hI_le : I ≤ 𝔪 := isHomogeneous_le_idealOfVars hI hI_ne
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, IsWeaklyRegular.nil _ _⟩
  | succ k ih =>
    intro hk_le
    obtain ⟨fs, hlen, hhom, hreg⟩ := ih (Nat.le_of_succ_le hk_le)
    let J := I ⊔ Ideal.ofList fs
    have hF_hom : (Ideal.ofList fs).IsHomogeneous (homogeneousSubmodule V K) :=
      Ideal.homogeneous_span _ _ fun f hf ↦ let ⟨deg, _, hdeg⟩ := hhom f hf; ⟨deg, hdeg⟩
    have hJ_hom : J.IsHomogeneous (homogeneousSubmodule V K) := hI.sup hF_hom
    have hJ_le : J ≤ 𝔪 := sup_le hI_le <| Ideal.span_le.mpr fun f hf ↦ by
      obtain ⟨deg, hpos, hdeg⟩ := hhom f hf
      have hf_irr : f ∈ (HomogeneousIdeal.irrelevant (homogeneousSubmodule V K)).toIdeal :=
        HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule V K) hpos hdeg
      rwa [irrelevant_homogeneousSubmodule_eq_idealOfVars] at hf_irr
    have hJ_ne : J ≠ ⊤ := ne_top_of_le_ne_top (isMaximal_idealOfVars V K).ne_top hJ_le
    have : IsNoetherianRing S := MvPolynomial.isNoetherianRing
    have hdepth_quot : 𝔪.depth (ModuleCat.of S (S ⧸ J)) + k = 𝔪.depth (ModuleCat.of S (S ⧸ I)) := by
      have haux : ∀ (gs : List S) (A : Ideal S),
          (∀ g ∈ gs, ∃ deg : ℕ, 0 < deg ∧ g ∈ homogeneousSubmodule V K deg) →
          IsWeaklyRegular (S ⧸ A) gs →
          𝔪.depth (ModuleCat.of S (S ⧸ (A ⊔ Ideal.ofList gs))) + gs.length =
            𝔪.depth (ModuleCat.of S (S ⧸ A)) := by
        intro gs
        induction gs with
        | nil => intro A _ _; rw [Ideal.ofList_nil, sup_bot_eq]; simp
        | cons g gs ih_fs =>
          intro A hhom_g hreg_g
          have hreg0 : IsSMulRegular (S ⧸ A) g := (isWeaklyRegular_cons_iff _ _ _).mp hreg_g |>.1
          have hg_m : g ∈ 𝔪 := by
            obtain ⟨deg, hpos, hdeg⟩ := hhom_g g List.mem_cons_self
            have hg_irr : g ∈ (HomogeneousIdeal.irrelevant (homogeneousSubmodule V K)).toIdeal :=
              HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule V K) hpos hdeg
            rwa [irrelevant_homogeneousSubmodule_eq_idealOfVars] at hg_irr
          have hred := 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S (S ⧸ A)) hg_m hreg0
          let A' := A ⊔ Ideal.span {g}
          have hreg_gs : IsWeaklyRegular (S ⧸ A') gs :=
            isWeaklyRegular_cons_tail_quotient A g gs hreg_g
          have hIH := ih_fs A' (fun f hf ↦ hhom_g f (List.mem_cons_of_mem g hf)) hreg_gs
          have hsup : A' ⊔ Ideal.ofList gs = A ⊔ Ideal.ofList (g :: gs) := by
            dsimp [A']
            rw [sup_assoc, Ideal.ofList_cons]
          have heq_quot : QuotSMulTop g (S ⧸ A) ≃ₗ[S] (S ⧸ A') := by
            let π : S ⧸ A →ₗ[S] S ⧸ A' := Submodule.factor le_sup_left
            have hker : LinearMap.ker π = g • (⊤ : Submodule S (S ⧸ A)) := by
              ext z
              obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
              rw [LinearMap.mem_ker]
              change Ideal.Quotient.mk A' x = 0 ↔ _
              rw [Ideal.Quotient.eq_zero_iff_mem, ← Submodule.ideal_span_singleton_smul,
                smul_quot_eq_zero_iff_mem_sup]
            exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
              (π.quotKerEquivOfSurjective (Submodule.factor_surjective _))
          rw [Ideal.depth_eq_of_linearEquiv 𝔪 heq_quot] at hred
          rw [List.length_cons, ← hsup]
          calc 𝔪.depth (ModuleCat.of S (S ⧸ (A' ⊔ Ideal.ofList gs))) + ((gs.length + 1 : ℕ) : ℕ∞)
              = (𝔪.depth (ModuleCat.of S (S ⧸ (A' ⊔ Ideal.ofList gs))) + (gs.length : ℕ∞)) + 1 := by
                  push_cast; ac_rfl
            _ = 𝔪.depth (ModuleCat.of S (S ⧸ A')) + 1 := by rw [hIH]
            _ = 𝔪.depth (ModuleCat.of S (S ⧸ A)) := hred
      simpa [J, hlen] using haux fs I hhom hreg
    have hdepth_pos : 0 < 𝔪.depth (ModuleCat.of S (S ⧸ J)) := by
      have hk_lt : (k : ℕ∞) < (d : ℕ∞) := Nat.cast_lt.mpr hk_le
      have hle_sum : 𝔪.depth (ModuleCat.of S (S ⧸ J)) + (k : ℕ∞) ≥ (d : ℕ∞) :=
        hdepth_quot ▸ hd
      by_contra h0
      have hz : 𝔪.depth (ModuleCat.of S (S ⧸ J)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      rw [hz, zero_add] at hle_sum
      exact not_lt_of_ge hle_sum hk_lt
    have hfin : (associatedPrimes S (S ⧸ J)).Finite := associatedPrimes.finite S (S ⧸ J)
    let s : Finset (Ideal S) := hfin.toFinset
    have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
    have hs_ne : s.Nonempty := let ⟨p, hp⟩ := associatedPrimes.nonempty S (S ⧸ J)
      ⟨p, hfin.mem_toFinset.mpr hp⟩
    have hs_prime : ∀ p ∈ s, p.IsPrime ∧ p.IsHomogeneous (homogeneousSubmodule V K) := fun p hp ↦
      let hp' := hfin.mem_toFinset.mp hp
      ⟨hp'.isPrime, hJ_hom.isHomogeneous_of_mem_associatedPrimes_quotient hp'⟩
    have hs_not : ∀ p ∈ s, ¬ 𝔪 ≤ p := fun p hp hle ↦ by
      have h0 : 𝔪.depth (ModuleCat.of S (S ⧸ J)) = 0 :=
        (𝔪.depth_eq_zero_iff_exists_associatedPrimes _).mpr ⟨p, hfin.mem_toFinset.mp hp, hle⟩
      rw [h0] at hdepth_pos
      exact lt_irrefl 0 hdepth_pos
    have hm_irr : 𝔪 ≤ (HomogeneousIdeal.irrelevant (homogeneousSubmodule V K)).toIdeal := by
      rw [irrelevant_homogeneousSubmodule_eq_idealOfVars]
    obtain ⟨deg, hdeg_pos, f, hf_deg, hf_mem, hf_not⟩ :=
      Ideal.exists_homogeneous_notMem_of_isHomogeneous_le_irrelevant
        (isSquarefreeMonomialIdeal_coordVarIdeal K Set.univ).isHomogeneous
        (by rw [coordVarIdeal_univ]; exact hm_irr) hs_ne hs_prime
        (by simpa [coordVarIdeal_univ] using hs_not)
    have hf_reg_J : IsSMulRegular (S ⧸ J) f := by
      by_contra hnot
      have hf_u : f ∈ ⋃ p ∈ associatedPrimes S (S ⧸ J), (p : Set S) := by
        rw [biUnion_associatedPrimes_eq_compl_regular S (S ⧸ J)]
        exact hnot
      rw [Set.mem_iUnion₂] at hf_u
      obtain ⟨p, hp_ass, hfp⟩ := hf_u
      exact hf_not p (hfin.mem_toFinset.mpr hp_ass) hfp
    have hreg_snoc : IsWeaklyRegular (S ⧸ I) (fs ++ [f]) := by
      rw [isWeaklyRegular_iff]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
      · have hstep := (isWeaklyRegular_iff _ _).mp hreg i (hlen ▸ hi_lt)
        rwa [List.take_append_of_le_length hi_lt.le, List.getElem_append_left hi_lt]
      · rw [List.take_left, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        have heq_sub :
            ((S ⧸ I) ⧸ (Ideal.ofList fs • (⊤ : Submodule S (S ⧸ I)))) ≃ₗ[S] (S ⧸ J) := by
          let π : S ⧸ I →ₗ[S] S ⧸ J := Submodule.factor le_sup_left
          have hker : LinearMap.ker π = Ideal.ofList fs • (⊤ : Submodule S (S ⧸ I)) := by
            ext z
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
            rw [LinearMap.mem_ker]
            change Ideal.Quotient.mk J x = 0 ↔ _
            rw [Ideal.Quotient.eq_zero_iff_mem, smul_quot_eq_zero_iff_mem_sup]
          exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
            (π.quotKerEquivOfSurjective (Submodule.factor_surjective _))
        exact (heq_sub.isSMulRegular_congr f).mpr hf_reg_J
    refine ⟨fs ++ [f], by simp [hlen], fun g hg ↦ ?_, hreg_snoc⟩
    rcases List.mem_append.mp hg with hg_fs | hg_f
    · exact hhom g hg_fs
    · rw [List.mem_singleton] at hg_f
      subst hg_f
      exact ⟨deg, hdeg_pos, hf_deg⟩

/-- **Graded local-to-global Cohen–Macaulay equivalence.** Over a field `K` and finite variable
type `V`, a proper homogeneous ideal `I ≠ ⊤` of `S = MvPolynomial V K` has Cohen–Macaulay quotient
`S ⧸ I` if and only if `(idealOfVars V K).depth (ModuleCat.of S (S ⧸ I)) = ringKrullDim (S ⧸ I)`.
-/
theorem IsHomogeneous.isCohenMacaulay_quotient_iff_depth_eq_ringKrullDim {K : Type u}
    {V : Type v} [Field K] [Finite V] {I : Ideal (MvPolynomial V K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule V K)) (hI_ne : I ≠ ⊤) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ I) ↔
      ((idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) :
          WithBot ℕ∞) =
        ringKrullDim (MvPolynomial V K ⧸ I) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S := MvPolynomial V K
  let R := S ⧸ I
  let 𝔪 := idealOfVars V K
  have hI_le : I ≤ 𝔪 := isHomogeneous_le_idealOfVars hI hI_ne
  let 𝔪bar : Ideal R := 𝔪.map (Ideal.Quotient.mk I)
  have h𝔪bar_max : 𝔪bar.IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      ((Ideal.mk_ker (I := I)).trans_le hI_le)
  have : 𝔪bar.IsPrime := h𝔪bar_max.isPrime
  have : IsNoetherianRing S := MvPolynomial.isNoetherianRing
  have : IsNoetherianRing R := isNoetherianRing_of_surjective S R (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K R :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  constructor
  · intro hCM
    have : ConnectedSpace (PrimeSpectrum R) :=
      IsHomogeneous.connectedSpace_primeSpectrum_quotient hI hI_ne
    obtain ⟨d, hdimR, -, hmax_ht, -⟩ :=
      Ring.exists_dim_of_isCohenMacaulay_of_connectedSpace K R
    have hcm_loc : Module.IsCohenMacaulay (Localization.AtPrime 𝔪bar) (Localization.AtPrime 𝔪bar) :=
      TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization 𝔪bar
    have hdepth_loc : (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime 𝔪bar)
        (Localization.AtPrime 𝔪bar)) : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
      rw [hcm_loc.depth_eq, Module.supportDim_self_eq_ringKrullDim,
        IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪bar _, hmax_ht 𝔪bar]
    have hsc : 𝔪.depth (ModuleCat.of S R) = 𝔪bar.depth (ModuleCat.of R R) := by
      rw [Ideal.depth_restrictScalars_eq_map (A := S) (S := R) (N := R) 𝔪]
      rfl
    have hloc_eq : 𝔪bar.depth (ModuleCat.of R R) =
        IsLocalRing.depth (ModuleCat.of (Localization.AtPrime 𝔪bar)
          (Localization.AtPrime 𝔪bar)) := by
      refine le_antisymm ?_ ?_
      · exact ((Ideal.le_depth_iff_forall_prime 𝔪bar (ModuleCat.of R R)).mp le_rfl 𝔪bar
          le_rfl).trans_eq (IsLocalRing.depth_eq_of_linearEquiv
            (LocalizedModule.equivLocalization 𝔪bar.primeCompl))
      · rw [Ideal.le_depth_iff_forall_prime]
        intro P hP hleP
        have hPm : P = 𝔪bar := (h𝔪bar_max.eq_of_le hP.ne_top hleP).symm
        subst hPm
        exact (IsLocalRing.depth_eq_of_linearEquiv
          (LocalizedModule.equivLocalization 𝔪bar.primeCompl)).symm.le
    rw [hsc, hloc_eq, hdepth_loc, hdimR]
  · intro hdepth_eq
    have hdim_lt : ringKrullDim R ≤ (Fintype.card V : WithBot ℕ∞) := by
      have hle := ringKrullDim_quotient_le I
      have hdimS : ringKrullDim S = (Fintype.card V : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_eq_fintype_card]
      exact hle.trans_eq hdimS
    have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    have hdim_nonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim R := ringKrullDim_nonneg_of_nontrivial
    obtain ⟨d, hd_dim⟩ : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
      cases hR : ringKrullDim R with
      | bot => rw [hR] at hdim_nonneg; exact absurd hdim_nonneg (by decide)
      | coe x =>
        cases x with
        | top =>
          rw [hR] at hdim_lt
          exact absurd (WithBot.coe_le_coe.mp hdim_lt) (by simp)
        | coe d => exact ⟨d, rfl⟩
    have hd_depth : 𝔪.depth (ModuleCat.of S R) = d := by
      rw [hd_dim] at hdepth_eq
      exact WithBot.coe_eq_coe.mp hdepth_eq
    obtain ⟨fs, hlen, hhom, hreg⟩ :=
      exists_homog_regular_list_quotient hI hI_ne d hd_depth.ge d le_rfl
    let H := I ⊔ Ideal.ofList fs
    have hF_hom : (Ideal.ofList fs).IsHomogeneous (homogeneousSubmodule V K) :=
      Ideal.homogeneous_span _ _ fun f hf ↦ let ⟨deg, _, hdeg⟩ := hhom f hf; ⟨deg, hdeg⟩
    have hH_hom : H.IsHomogeneous (homogeneousSubmodule V K) := hI.sup hF_hom
    have hmin_eq_m : ∀ P ∈ H.minimalPrimes, P = 𝔪 := fun P hP ↦ by
      have : P.IsPrime := hP.isPrime
      have hP_hom : P.IsHomogeneous (homogeneousSubmodule V K) :=
        hH_hom.isHomogeneous_of_mem_minimalPrimes hP
      have hP_le : P ≤ 𝔪 := mem_idealOfVars_of_isHomogeneous_prime this hP_hom
      by_contra hne
      let Pbar : Ideal R := P.map (Ideal.Quotient.mk I)
      have hIP : I ≤ P := le_sup_left.trans hP.le
      have hPbar_prime : Pbar.IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ((Ideal.mk_ker).trans_le hIP)
      have hPbar_lt : Pbar < 𝔪bar := by
        refine lt_of_le_of_ne (Ideal.map_mono hP_le) fun heq ↦ hne ?_
        dsimp only [Pbar, 𝔪bar] at heq
        have h1 := Ideal.comap_map_of_surjective
          (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective P
        have h2 := Ideal.comap_map_of_surjective
          (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective 𝔪
        rw [heq] at h1
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIP] at h1
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI_le] at h2
        exact h1.symm.trans h2
      have hfs_Pbar : ∀ f ∈ fs, Ideal.Quotient.mk I f ∈ Pbar := fun f hf ↦
        Ideal.mem_map_of_mem _ (hP.le (Ideal.mem_sup_right (Ideal.subset_span hf)))
      let R_P := Localization.AtPrime Pbar
      have : IsNoetherianRing R_P := IsLocalization.isNoetherianRing Pbar.primeCompl R_P ‹_›
      have hreg_P : IsRegular R_P
          (fs.map (fun f ↦ algebraMap R R_P (Ideal.Quotient.mk I f))) := by
        have hreg' : IsWeaklyRegular R (fs.map (Ideal.Quotient.mk I)) :=
          (isWeaklyRegular_map_algebraMap_iff R _ fs).mpr hreg
        have hmap_eq : fs.map (fun f ↦ algebraMap R R_P (Ideal.Quotient.mk I f)) =
            (fs.map (Ideal.Quotient.mk I)).map (algebraMap R R_P) := by simp
        rw [hmap_eq]
        exact hreg'.isRegular_of_isLocalizedModule_of_mem R_P Pbar (Algebra.linearMap R R_P)
          fun x hx ↦ by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
            exact hfs_Pbar f hf
      have hdepth_le : (d : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R_P R_P) := by
        rw [← hlen, IsLocalRing.depth_eq_sSup_length_isRegular]
        refine le_sSup ⟨fs.map (fun f ↦ algebraMap R R_P (Ideal.Quotient.mk I f)), hreg_P, ?_, by
          simp⟩
        intro y hy
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R_P Pbar _).mpr (hfs_Pbar f hf)
      have hdim_P_le : (IsLocalRing.depth (ModuleCat.of R_P R_P) : WithBot ℕ∞) ≤
          (Pbar.height : WithBot ℕ∞) := by
        rw [← IsLocalization.AtPrime.ringKrullDim_eq_height Pbar R_P,
          ← Module.supportDim_self_eq_ringKrullDim]
        exact IsLocalRing.depth_le_supportDim
      have hm_gt : (Pbar.height : WithBot ℕ∞) + 1 ≤ (𝔪bar.height : WithBot ℕ∞) := by
        exact_mod_cast Ideal.height_add_one_le_of_lt_of_isPrime hPbar_lt
      have hm_le : (𝔪bar.height : WithBot ℕ∞) ≤ ringKrullDim R :=
        Ideal.height_le_ringKrullDim_of_isPrime
      rw [hd_dim] at hm_le
      have hd_lt : (d : WithBot ℕ∞) + 1 ≤ (d : WithBot ℕ∞) :=
        (add_le_add ((WithBot.coe_le_coe.mpr hdepth_le).trans hdim_P_le) le_rfl).trans
          (hm_gt.trans hm_le)
      have hd_nat : d + 1 ≤ d := by exact_mod_cast hd_lt
      omega
    have hH_rad : H.radical = 𝔪 := by
      have hH_le : H ≤ 𝔪 := sup_le hI_le <| Ideal.span_le.mpr fun f hf ↦ by
        obtain ⟨deg, hpos, hdeg⟩ := hhom f hf
        have hf_irr : f ∈ (HomogeneousIdeal.irrelevant (homogeneousSubmodule V K)).toIdeal :=
          HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule V K) hpos hdeg
        rwa [irrelevant_homogeneousSubmodule_eq_idealOfVars] at hf_irr
      rw [Ideal.radical_eq_sInf]
      refine le_antisymm (sInf_le ⟨hH_le, (isMaximal_idealOfVars V K).isPrime⟩) ?_
      refine le_sInf fun Q ⟨hHQ, hQ_prime⟩ ↦ ?_
      obtain ⟨P, hP_min, hPQ⟩ := Ideal.exists_minimalPrimes_le hHQ
      exact (hmin_eq_m P hP_min) ▸ hPQ
    obtain ⟨N, hpow⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hH_rad.symm.le
      (IsNoetherian.noetherian 𝔪)
    obtain ⟨mons, hspan_K⟩ := span_bounded_compl_quotient hpow
    obtain ⟨b_idx, hb_sub, hb_span, hb_indep⟩ := exists_linearIndependent K
      ((fun e ↦ Ideal.Quotient.mk H (monomial e (1 : K))) '' (mons : Set (V →₀ ℕ)))
    have hlift : ∀ x : b_idx, ∃ e ∈ mons, Ideal.Quotient.mk H (monomial e (1 : K)) = x.val := by
      rintro ⟨x, hx⟩
      obtain ⟨e, he, rfl⟩ := hb_sub hx
      exact ⟨e, he, rfl⟩
    choose liftE _ hliftE_eq using hlift
    have hb_fin : b_idx.Finite := (mons.finite_toSet.image _).subset hb_sub
    let bFin : Finset (S ⧸ H) := hb_fin.toFinset
    let us : List S := bFin.toList.map fun x ↦
      if hx : x ∈ b_idx then monomial (liftE ⟨x, hx⟩) (1 : K) else 0
    have hus_hom : ∀ u ∈ us, ∃ deg : ℕ, u ∈ homogeneousSubmodule V K deg := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      have hxb : x ∈ b_idx := hb_fin.mem_toFinset.mp (Finset.mem_toList.mp hx)
      rw [dite_eq_left hxb]
      exact ⟨(liftE ⟨x, hxb⟩).degree,
        (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial 1 rfl)⟩
    have hus_mk (j : Fin us.length) :
        Ideal.Quotient.mk H us[j] = bFin.toList[j.val]'(by simpa [us] using j.isLt) := by
      have hget : us[j] =
          (if hx : bFin.toList[j.val]'(by simpa [us] using j.isLt) ∈ b_idx then
            monomial (liftE ⟨_, hx⟩) (1 : K) else 0) := by
        simp [us]
      have hxb : bFin.toList[j.val]'(by simpa [us] using j.isLt) ∈ b_idx :=
        hb_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem _))
      rw [hget, dite_eq_left hxb]
      exact hliftE_eq ⟨_, hxb⟩
    have hus_span : Submodule.span K (Set.range fun j : Fin us.length ↦
        Ideal.Quotient.mk H us[j]) = ⊤ := by
      have hspan_top : Submodule.span K b_idx = ⊤ := hb_span.trans hspan_K
      rw [← hspan_top]
      congr 1
      ext z
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        rw [hus_mk j]
        exact hb_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem _))
      · intro hz
        obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp
          (Finset.mem_toList.mpr (hb_fin.mem_toFinset.mpr hz))
        exact ⟨⟨j, by simpa [us] using hj_len⟩, (hus_mk _).trans hj_eq⟩
    have hus_indep : LinearIndependent K fun j : Fin us.length ↦
        Ideal.Quotient.mk H us[j] := by
      let f_idx : Fin us.length → b_idx := fun j ↦
        ⟨bFin.toList[j.val]'(by simpa [us] using j.isLt),
          hb_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem _))⟩
      have hf_inj : Function.Injective f_idx := fun j₁ j₂ heq ↦ by
        have h1 : bFin.toList[j₁.val]'(by simpa [us] using j₁.isLt) =
            bFin.toList[j₂.val]'(by simpa [us] using j₂.isLt) := congrArg Subtype.val heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList bFin)).mp h1)
      have hcomp : (fun j : Fin us.length ↦ Ideal.Quotient.mk H us[j]) =
          (Subtype.val : b_idx → S ⧸ H) ∘ f_idx := by
        ext j
        exact hus_mk j
      rw [hcomp]
      exact hb_indep.comp f_idx hf_inj
    let P := MvPolynomial (Fin fs.length) K
    let φ : P →ₐ[K] R := (Ideal.Quotient.mkₐ K I).comp (evalHomogList fs)
    let _ : Algebra P R := φ.toRingHom.toAlgebra
    have hspan_P := span_over_poly_of_homog_quotient hI fs hhom us hus_hom hus_span
    have hindep_P := linearIndependent_over_poly_of_isWeaklyRegular fs hreg us hus_indep
    let B : Module.Basis (Fin us.length) P R := Module.Basis.mk hindep_P hspan_P.ge
    have : Module.Free P R := Module.Free.of_basis B
    have : Module.Finite P R := Module.Finite.of_basis B
    have : IsRegularRing P := MvPolynomial.isRegularRing_of_isRegularRing K
    have : Module.Flat P R := inferInstance
    exact (IsRegularRing.isCohenMacaulay_iff_flat_of_isTorsionFree (A := P) (B := R)).mpr
      inferInstance

/-- Monomial-ideal specialization of
`IsHomogeneous.isCohenMacaulay_quotient_iff_depth_eq_ringKrullDim`. -/
theorem IsMonomialIdeal.isCohenMacaulay_quotient_iff_depth_eq_ringKrullDim {K : Type u}
    {V : Type v} [Field K] [Finite V] {I : Ideal (MvPolynomial V K)}
    (hI : IsMonomialIdeal I) (hI_ne : I ≠ ⊤) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ I) ↔
      ((idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) :
          WithBot ℕ∞) =
        ringKrullDim (MvPolynomial V K ⧸ I) :=
  IsHomogeneous.isCohenMacaulay_quotient_iff_depth_eq_ringKrullDim hI.isHomogeneous hI_ne

end GradedCohenMacaulay

/-! ### 3. Concrete height-unmixedness obstruction witness over `ℚ` -/

section Witness

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Height-unmixedness obstruction witness.** In `ℚ[X₀, X₁, X₂]`, `I = (X₀ * X₁², X₁ * X₂²)`
has radical `(X₀ * X₁, X₁ * X₂) = (X₁) ⊓ (X₀, X₂)` with minimal primes of unequal heights `1` and
`2`, so neither `ℚ[X₀, X₁, X₂] ⧸ I.radical` nor `ℚ[X₀, X₁, X₂] ⧸ I` is Cohen–Macaulay. -/
theorem not_isCohenMacaulay_nonUnmixed_witness_fin_three :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {X 0 * X 1 ^ 2, X 1 * X 2 ^ 2}
    IsMonomialIdeal I ∧
      ¬ TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin 3) ℚ ⧸ I.radical) ∧
      ¬ TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin 3) ℚ ⧸ I) := by
  intro I
  let S := MvPolynomial (Fin 3) ℚ
  have hsp : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {Finsupp.single 0 1 + Finsupp.single 1 2, Finsupp.single 1 1 + Finsupp.single 2 2}) := by
    dsimp only [I]; congr 1; ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    have hm1 : (X (0 : Fin 3) : S) * X 1 ^ 2 =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
      rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    have hm2 : (X (1 : Fin 3) : S) * X 2 ^ 2 =
        monomial (Finsupp.single 1 1 + Finsupp.single 2 2) 1 := by
      rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [hm1, hm2]
    exact ⟨fun h ↦ h.elim (fun hp ↦ ⟨_, Or.inl rfl, hp.symm⟩) (fun hp ↦ ⟨_, Or.inr rfl, hp.symm⟩),
      by rintro ⟨_, rfl | rfl, rfl⟩ <;> [left; right] <;> rfl⟩
  have hmon : IsMonomialIdeal I := hsp ▸ isMonomialIdeal_span_monomial_image _
  let P₁ : Ideal S := coordVarIdeal ℚ ({1} : Set (Fin 3))
  let P₂ : Ideal S := coordVarIdeal ℚ ({0, 2} : Set (Fin 3))
  have hP₁_prime : P₁.IsPrime := isPrime_coordVarIdeal ℚ {1}
  have hP₂_prime : P₂.IsPrime := isPrime_coordVarIdeal ℚ {0, 2}
  have hrad_eq : I.radical = P₁ ⊓ P₂ := by
    refine le_antisymm ?_ ?_
    · rw [(hP₁_prime.isRadical.inf hP₂_prime.isRadical).radical_le_iff]
      refine Ideal.span_le.mpr ?_
      rintro p (rfl | rfl)
      · refine ⟨Ideal.mul_mem_left _ _ (P₁.pow_mem_of_mem
          (by dsimp only [P₁]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨1, rfl, rfl⟩)
          2 (by decide)),
          Ideal.mul_mem_right _ _ (by
            dsimp only [P₂]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨0, Or.inl rfl, rfl⟩)⟩
      · refine ⟨Ideal.mul_mem_right _ _ (by
          dsimp only [P₁]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨1, rfl, rfl⟩),
          Ideal.mul_mem_left _ _ (P₂.pow_mem_of_mem (by
            dsimp only [P₂]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨2, Or.inr rfl, rfl⟩)
            2 (by decide))⟩
    · intro f ⟨hf1, hf2⟩
      rw [hmon.radical_eq_span_exponentRadical, f.as_sum]
      refine Ideal.sum_mem _ fun m hm ↦ ?_
      rw [← mul_one (f.coeff m), ← C_mul_monomial]
      refine Ideal.mul_mem_left _ _ ?_
      have hm1 : 1 ≤ m 1 := by
        have hp1 : IsMonomialIdeal P₁ := isMonomialIdeal_coordVarIdeal ℚ {1}
        have hmm := hp1.mem_iff.mp hf1 m hm
        rw [mem_coordVarIdeal_iff] at hmm
        obtain ⟨i, hi, him⟩ := hmm m (by simp)
        rw [Set.mem_singleton_iff] at hi
        subst hi
        exact Nat.pos_of_ne_zero him
      have hm02 : 1 ≤ m 0 ∨ 1 ≤ m 2 := by
        have hp2 : IsMonomialIdeal P₂ := isMonomialIdeal_coordVarIdeal ℚ {0, 2}
        have hmm := hp2.mem_iff.mp hf2 m hm
        rw [mem_coordVarIdeal_iff] at hmm
        obtain ⟨i, hi, him⟩ := hmm m (by simp)
        rcases hi with rfl | rfl
        · left; exact Nat.pos_of_ne_zero him
        · right; exact Nat.pos_of_ne_zero him
      rcases hm02 with hm0 | hm2
      · have hle : exponentRadical (Finsupp.single 0 1 + Finsupp.single 1 2) ≤ m := fun v ↦ by
          fin_cases v <;> simp [exponentRadical_apply] <;> omega
        exact monomial_one_mem_of_le hle (Ideal.subset_span ⟨_,
          mem_monomialUpperSet_iff.mpr (hsp ▸ Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩), rfl⟩)
      · have hle : exponentRadical (Finsupp.single 1 1 + Finsupp.single 2 2) ≤ m := fun v ↦ by
          fin_cases v <;> simp [exponentRadical_apply] <;> omega
        exact monomial_one_mem_of_le hle (Ideal.subset_span ⟨_,
          mem_monomialUpperSet_iff.mpr
            (hsp ▸ Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ rfl, rfl⟩), rfl⟩)
  have hP₁_min_rad : P₁ ∈ I.radical.minimalPrimes := by
    rw [hrad_eq]
    refine ⟨⟨hP₁_prime, inf_le_left⟩, fun Q ⟨hQ, hle⟩ hQP ↦ ?_⟩
    rcases hQ.inf_le.mp hle with hQ1 | hQ2
    · exact hQ1
    · exfalso
      have h2 : (X (2 : Fin 3) : S) ∈ P₁ := hQP (hQ2 (by
        dsimp only [P₂]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨2, Or.inr rfl, rfl⟩))
      rw [mem_coordVarIdeal_iff] at h2
      obtain ⟨i, hi, him⟩ := h2 (Finsupp.single 2 1) (by simp)
      rw [Set.mem_singleton_iff] at hi
      subst hi
      simp at him
  have hP₂_min_rad : P₂ ∈ I.radical.minimalPrimes := by
    rw [hrad_eq]
    refine ⟨⟨hP₂_prime, inf_le_right⟩, fun Q ⟨hQ, hle⟩ hQP ↦ ?_⟩
    rcases hQ.inf_le.mp hle with hQ1 | hQ2
    · exfalso
      have h1 : (X (1 : Fin 3) : S) ∈ P₂ := hQP (hQ1 (by
        dsimp only [P₁]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨1, rfl, rfl⟩))
      rw [mem_coordVarIdeal_iff] at h1
      obtain ⟨i, hi, him⟩ := h1 (Finsupp.single 1 1) (by simp)
      rcases hi with rfl | rfl <;> simp at him
    · exact hQ2
  have hmin_eq : I.minimalPrimes = I.radical.minimalPrimes := by
    ext P
    simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hP, hIP⟩, hmin⟩ ↦ ⟨⟨hP, hP.isRadical.radical_le_iff.mpr hIP⟩,
        fun Q ⟨hQ, hIQ⟩ hQP ↦ hmin ⟨hQ, Ideal.le_radical.trans hIQ⟩ hQP⟩,
      fun ⟨⟨hP, hIP⟩, hmin⟩ ↦ ⟨⟨hP, Ideal.le_radical.trans hIP⟩,
        fun Q ⟨hQ, hIQ⟩ hQP ↦ hmin ⟨hQ, hQ.isRadical.radical_le_iff.mpr hIQ⟩ hQP⟩⟩
  have hht1 : P₁.height = 1 := by
    rw [height_coordVarIdeal_field]
    simp
  have hht2 : P₂.height = 2 := by
    rw [height_coordVarIdeal_field]
    have hcard : ({0, 2} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
    exact_mod_cast hcard
  have hnot_cm_of : ∀ {J : Ideal S}, J.IsHomogeneous (homogeneousSubmodule (Fin 3) ℚ) →
      P₁ ∈ J.minimalPrimes → P₂ ∈ J.minimalPrimes →
      ¬ TauCeti.Ring.IsCohenMacaulay (S ⧸ J) := by
    intro J hJ h1 h2 hCM
    obtain ⟨hass, hconst⟩ := IsHomogeneous.isHeightUnmixed_of_isCohenMacaulay_quotient hJ
    have hht1' : P₁.height = J.height := hconst P₁ (hass ▸ h1)
    have hht2' : P₂.height = J.height := hconst P₂ (hass ▸ h2)
    have heq12 : (1 : ℕ∞) = 2 := hht1.symm.trans (hht1'.trans hht2'.symm) |>.trans hht2
    exact absurd heq12 (by decide)
  exact ⟨hmon,
    hnot_cm_of hmon.isSquarefreeMonomialIdeal_radical.isHomogeneous hP₁_min_rad hP₂_min_rad,
    hnot_cm_of hmon.isHomogeneous (hmin_eq ▸ hP₁_min_rad) (hmin_eq ▸ hP₂_min_rad)⟩

end Witness

end MvPolynomial
