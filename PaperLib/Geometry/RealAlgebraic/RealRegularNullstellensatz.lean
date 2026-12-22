/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.Nonsingular

import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nakayama
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Prime and Regular-Stalk Real Nullstellensatz

This module proves the prime and regular-stalk real Nullstellensatz over `ℝ` (Bochnak–Coste–Roy,
*Real Algebraic Geometry*, Theorem 4.5.1) and its Zariski-irreducibility and nonsingularity
corollaries under standard Lean axioms:

1. **Local complete-intersection defining equations at a regular quotient stalk**
   (`MvPolynomial.exists_local_defining_eqs_of_isRegularLocalRing`): over any perfect field `K`
   with `[Fintype σ]`, if `x₀ ∈ zeroLocus K J` and the quotient localization
   `Localization.AtPrime (pointVanishingIdeal x₀) ⧸ J.map α` is a regular local ring of Krull
   dimension `d`, then `d ≤ Fintype.card σ` and `zeroLocus K J` is cut out near `x₀` (both
   set-theoretically on `{z | eval z g ≠ 0}` and scheme-theoretically in the local ring at `x₀`)
   by `Fintype.card σ - d` elements of `J` whose Jacobian matrix at `x₀` is surjective.
2. **Prime + regular-stalk real Nullstellensatz**
   (`MvPolynomial.vanishingIdeal_zeroLocus_eq_of_isPrime_of_isRegularLocalRing`): over `ℝ` with
   `[Finite σ]`, if `J : Ideal (MvPolynomial σ ℝ)` is prime and `zeroLocus ℝ J` contains a point
   `x₀` whose quotient localization stalk is a regular local ring, then
   `vanishingIdeal ℝ (zeroLocus ℝ J) = J`.
3. **Zariski irreducibility and algebraic-geometric nonsingularity**
   (`MvPolynomial.isZariskiIrreducible_zeroLocus_of_isPrime_of_isRegularLocalRing`,
   `MvPolynomial.isNonsingularAt_zeroLocus_iff_of_isPrime_of_isRegularLocalRing`,
   `MvPolynomial.isNonsingular_zeroLocus_of_isPrime_of_forall_isRegularLocalRing`): under the same
   hypotheses, `zeroLocus ℝ J` is Zariski-irreducible, nonsingularity of `zeroLocus ℝ J` at any
   point `x` is equivalent to regularity of the quotient stalk of `J` at `x`, and regularity of the
   quotient stalk at every point of `zeroLocus ℝ J` implies `IsNonsingular ℝ (zeroLocus ℝ J)`.

## Main declarations

- `MvPolynomial.exists_local_defining_eqs_of_isRegularLocalRing`
- `MvPolynomial.vanishingIdeal_zeroLocus_eq_of_isPrime_of_isRegularLocalRing`
- `MvPolynomial.isZariskiIrreducible_zeroLocus_of_isPrime_of_isRegularLocalRing`
- `MvPolynomial.isNonsingularAt_zeroLocus_iff_of_isPrime_of_isRegularLocalRing`
- `MvPolynomial.isNonsingular_zeroLocus_of_isPrime_of_forall_isRegularLocalRing`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace MvPolynomial

/-! ### Internal Jacobian, residue-field, and height helpers -/

section LocalDefiningHelpers

private lemma pointResidueField_eval_eq {K σ : Type*} [Field K] (x : σ → K) :
    ∃ e : (pointVanishingIdeal x).ResidueField ≃+* K,
      ∀ p : MvPolynomial σ K,
        e (algebraMap (MvPolynomial σ K) (pointVanishingIdeal x).ResidueField p) = eval x p := by
  let p := pointVanishingIdeal x
  let e₁ : (MvPolynomial σ K ⧸ p) ≃+* K :=
    RingHom.quotientKerEquivOfSurjective (f := (eval x : MvPolynomial σ K →+* K))
      fun c ↦ ⟨C c, eval_C c⟩
  have hbij : Function.Bijective (algebraMap (MvPolynomial σ K ⧸ p) p.ResidueField) := by
    refine ⟨Ideal.injective_algebraMap_quotient_residueField p, fun z ↦ ?_⟩
    obtain ⟨⟨a, s⟩, hz⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ K ⧸ p)) z
    dsimp only at hz; subst hz
    have hsne : e₁ s.val ≠ 0 := fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp s.property (e₁.injective (h0.trans (map_zero e₁).symm))
    refine ⟨a * e₁.symm (e₁ s.val)⁻¹, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc]
    have hinv : e₁.symm (e₁ s.val)⁻¹ * s.val = 1 :=
      e₁.injective (by rw [map_mul, e₁.apply_symm_apply, inv_mul_cancel₀ hsne, map_one])
    rw [hinv, mul_one]
  let e₀ := RingEquiv.ofBijective (algebraMap (MvPolynomial σ K ⧸ p) p.ResidueField) hbij
  refine ⟨e₀.symm.trans e₁, fun g ↦ ?_⟩
  have h1 : algebraMap (MvPolynomial σ K) p.ResidueField g =
      e₀ (Ideal.Quotient.mk p g) :=
    IsScalarTower.algebraMap_apply (MvPolynomial σ K) (MvPolynomial σ K ⧸ p) p.ResidueField g
  rw [h1, RingEquiv.trans_apply, e₀.symm_apply_apply]
  rfl

private lemma rank_jacobianMatrixOver_pointResidueField {K σ ι : Type*} [Field K]
    [Finite σ] [Finite ι] (x : σ → K) (f : ι → MvPolynomial σ K) :
    (jacobianMatrixOver (pointVanishingIdeal x).ResidueField f).rank =
      (TauCeti.jacobiMatrixAt f x).rank := by
  obtain ⟨e, he⟩ := pointResidueField_eval_eq x
  have hmap : (jacobianMatrixOver (pointVanishingIdeal x).ResidueField f).map e.toRingHom =
      TauCeti.jacobiMatrixAt f x := by
    ext i j
    simp [jacobianMatrixOver_apply, TauCeti.jacobiMatrixAt_apply, he]
  rw [← hmap, Matrix.rank_map]

private lemma ideal_le_pointVanishingIdeal_of_mem_zeroLocus {K σ : Type*} [Field K]
    {J : Ideal (MvPolynomial σ K)} {x₀ : σ → K} (hx₀ : x₀ ∈ zeroLocus K J) :
    J ≤ pointVanishingIdeal x₀ := fun p hp ↦ by
  rw [mem_pointVanishingIdeal_iff, ← aeval_eq_eval]
  exact mem_zeroLocus_iff.mp hx₀ p hp

private lemma ringKrullDim_quotient_localization_data {K σ : Type*} [Field K] [Fintype σ]
    {J : Ideal (MvPolynomial σ K)} {x₀ : σ → K} (hx₀ : x₀ ∈ zeroLocus K J) :
    let M := pointVanishingIdeal x₀
    let A := Localization.AtPrime M
    let JA := J.map (algebraMap (MvPolynomial σ K) A)
    let d := ((ringKrullDim (A ⧸ JA)).unbotD 0).toNat
    ringKrullDim (A ⧸ JA) = (d : WithBot ℕ∞) ∧ d ≤ Fintype.card σ ∧
      JA.height = ((Fintype.card σ - d : ℕ) : ℕ∞) := by
  intro M A JA d
  have hJM : J ≤ M := ideal_le_pointVanishingIdeal_of_mem_zeroLocus hx₀
  have hJA_le : JA ≤ IsLocalRing.maximalIdeal A :=
    (Ideal.map_mono hJM).trans Localization.AtPrime.map_eq_maximalIdeal.le
  have hJA_ne_top : JA ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hJA_le
  have : Nontrivial (A ⧸ JA) := Ideal.Quotient.nontrivial_iff.mpr hJA_ne_top
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization M
  have hdimA : ringKrullDim A = (Fintype.card σ : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M A,
      MvPolynomial.height_eq_natCard_of_isMaximal (k := K) M, Nat.card_eq_fintype_card]; rfl
  have hdimQ_le : ringKrullDim (A ⧸ JA) ≤ (Fintype.card σ : WithBot ℕ∞) :=
    (ringKrullDim_le_of_surjective (Ideal.Quotient.mk JA) Ideal.Quotient.mk_surjective).trans
      hdimA.le
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot (by simp) (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ JA)))
  have halt : a < ⊤ := lt_of_le_of_lt
    (WithBot.coe_le_coe.mp (ha ▸ hdimQ_le)) (ENat.natCast_lt_top _)
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp halt.ne
  have hd_eq : d = n := by dsimp only [d]; rw [← ha]; simp
  have hdimQ : ringKrullDim (A ⧸ JA) = (d : WithBot ℕ∞) := by rw [hd_eq, ← ha]; rfl
  have hd_le : d ≤ Fintype.card σ := by
    have hle' := hdimQ_le
    rw [hdimQ] at hle'
    exact_mod_cast hle'
  have hsum : (JA.height : WithBot ℕ∞) + ringKrullDim (A ⧸ JA) = ringKrullDim A := by
    refine le_antisymm (Ideal.height_add_ringKrullDim_quotient_le JA) ?_
    have hcm : Module.IsCohenMacaulay A A := TauCeti.IsRegularLocalRing.isCohenMacaulay
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hJA_ne_top
    obtain ⟨Q, hQ, hQmin⟩ := Set.Finite.exists_minimalFor Ideal.height JA.minimalPrimes
      JA.finite_minimalPrimes_of_isNoetherianRing ⟨P, hP⟩
    have : Q.IsPrime := hQ.1.1
    have hhtQ : JA.height = Q.height := by
      rw [Ideal.height_eq_inf_minimalPrimes]
      exact le_antisymm (iInf₂_le Q hQ)
        (le_iInf₂ fun R hR ↦ not_lt.mp fun hlt ↦ hlt.not_ge (hQmin hR hlt.le))
    have hdimQ' : ringKrullDim (A ⧸ Q) ≤ ringKrullDim (A ⧸ JA) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ.1.2)
        (Ideal.Quotient.factor_surjective hQ.1.2)
    rw [← hcm.height_add_ringKrullDim_quotient Q, hhtQ]; gcongr
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_lt_top hJA_ne_top).ne
  rw [← hh, hdimQ, hdimA] at hsum
  have hnat : h + d = Fintype.card σ := by exact_mod_cast hsum
  refine ⟨hdimQ, hd_le, ?_⟩
  rw [← hh]
  exact_mod_cast (show h = Fintype.card σ - d by omega)

end LocalDefiningHelpers

/-! ### 1. Local complete-intersection defining equations at a regular quotient stalk -/

section LocalDefiningEquations

/-- **Local complete-intersection defining equations at a regular quotient stalk**: over a perfect
field `K` with `[Fintype σ]`, if `x₀ ∈ zeroLocus K J` and the quotient of
`Localization.AtPrime (pointVanishingIdeal x₀)` by the extended ideal of `J` is a regular local ring
of Krull dimension `d`, then `d ≤ Fintype.card σ` and there exist `Fintype.card σ - d` polynomials
`f i ∈ J` and a polynomial `g` with `eval x₀ g ≠ 0` such that the Jacobian matrix of `f` at `x₀`
is surjective, `f` cuts out `zeroLocus K J` on `{z | eval z g ≠ 0}`, and `f` generates the
extended ideal of `J` in `Localization.AtPrime (pointVanishingIdeal x₀)`. -/
theorem exists_local_defining_eqs_of_isRegularLocalRing
    {K σ : Type*} [Field K] [PerfectField K] [Fintype σ]
    {J : Ideal (MvPolynomial σ K)} {x₀ : σ → K} (hx₀ : x₀ ∈ zeroLocus K J)
    (hreg : IsRegularLocalRing (Localization.AtPrime (pointVanishingIdeal x₀) ⧸
      J.map (algebraMap (MvPolynomial σ K)
        (Localization.AtPrime (pointVanishingIdeal x₀))))) :
    let d := ((ringKrullDim (Localization.AtPrime (pointVanishingIdeal x₀) ⧸
      J.map (algebraMap (MvPolynomial σ K)
        (Localization.AtPrime (pointVanishingIdeal x₀))))).unbotD 0).toNat
    d ≤ Fintype.card σ ∧
      ∃ (f : Fin (Fintype.card σ - d) → MvPolynomial σ K) (g : MvPolynomial σ K),
        (∀ i, f i ∈ J) ∧ eval x₀ g ≠ 0 ∧
        (TauCeti.jacobiMatrixAt f x₀).mulVec.Surjective ∧
        (∀ z : σ → K, eval z g ≠ 0 → (z ∈ zeroLocus K J ↔ ∀ i, eval z (f i) = 0)) ∧
        J.map (algebraMap (MvPolynomial σ K)
          (Localization.AtPrime (pointVanishingIdeal x₀))) =
          (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K)
            (Localization.AtPrime (pointVanishingIdeal x₀))) := by
  classical
  intro d
  let R := MvPolynomial σ K; let M := pointVanishingIdeal x₀; let A := Localization.AtPrime M
  let α : R →+* A := algebraMap R A; let JA : Ideal A := J.map α
  have hJM : J ≤ M := ideal_le_pointVanishingIdeal_of_mem_zeroLocus hx₀
  have hJA_le : JA ≤ IsLocalRing.maximalIdeal A :=
    (Ideal.map_mono hJM).trans Localization.AtPrime.map_eq_maximalIdeal.le
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization M
  have : IsLocalRing (A ⧸ JA) := IsLocalRing.isLocalRing_quotient_of_le_maximalIdeal hJA_le
  have hregQ : IsRegularLocalRing (A ⧸ JA) := hreg
  obtain ⟨hdimQ, hd_le, hheight_JA⟩ := ringKrullDim_quotient_localization_data hx₀
  obtain ⟨size, count, gen, hcount_le, hspan_m, hrank_m, hJA_eq⟩ :=
    Ideal.exists_regularSystem_of_quotient JA
  have hsize : size = Fintype.card σ := by
    have h1 : ((IsLocalRing.maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A :=
      IsRegularLocalRing.spanFinrank_maximalIdeal
    rw [hrank_m, IsLocalization.AtPrime.ringKrullDim_eq_height M A,
      MvPolynomial.height_eq_natCard_of_isMaximal (k := K) M, Nat.card_eq_fintype_card] at h1
    exact_mod_cast h1
  have hlift (i : Fin count) : ∃ p ∈ J, ∃ s : M.primeCompl,
      α p = α s.val * gen ⟨i.val, lt_of_lt_of_le i.isLt hcount_le⟩ := by
    have hmem : gen ⟨i.val, lt_of_lt_of_le i.isLt hcount_le⟩ ∈ JA := by
      rw [hJA_eq]
      exact Ideal.subset_span ⟨⟨i.val, lt_of_lt_of_le i.isLt hcount_le⟩, i.isLt, rfl⟩
    obtain ⟨⟨⟨p, hpJ⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl A).mp hmem
    exact ⟨p, hpJ, s, by rw [mul_comm]; exact hs.symm⟩
  choose f₀ hf₀J sf₀ hsf₀ using hlift
  have hgen₀ : JA = (Ideal.span (Set.range f₀)).map α := by
    refine le_antisymm ?_ (Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf₀J)))
    rw [hJA_eq, Ideal.map_span, Ideal.span_le]; rintro _ ⟨idx, hidx, rfl⟩
    let i : Fin count := ⟨idx.val, hidx⟩
    obtain ⟨u, hu⟩ := (IsLocalization.map_units A (sf₀ i)).exists_left_inv
    rw [show gen idx = u * α (f₀ i) by rw [hsf₀ i, ← mul_assoc, hu, one_mul]]
    exact Ideal.mul_mem_left _ u (Ideal.subset_span ⟨f₀ i, ⟨i, rfl⟩, rfl⟩)
  have hf₀p : Ideal.span (Set.range f₀) ≤ M :=
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf₀J)).trans hJM
  have hrk_eq₀ : (TauCeti.jacobiMatrixAt f₀ x₀).rank = Fintype.card σ - d := by
    have hk := (isRegularLocalRing_quotient_localization_iff_rank_eq M f₀ hf₀p hJM hgen₀).mp hreg
    rw [rank_jacobianMatrixOver_pointResidueField, hheight_JA] at hk
    exact_mod_cast hk
  have hcount : count = Fintype.card σ - d := by
    have hrk : (TauCeti.jacobiMatrixAt f₀ x₀).rank ≤ count := by
      simpa using (TauCeti.jacobiMatrixAt f₀ x₀).rank_le_card_height
    let q := Ideal.Quotient.mk JA
    let rem : Fin (size - count) → A ⧸ JA := fun j ↦ q (gen ⟨count + j.val, by omega⟩)
    have hmax_eq : IsLocalRing.maximalIdeal (A ⧸ JA) = Ideal.span (Set.range rem) := by
      have hq_max := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk JA)
        Ideal.Quotient.mk_surjective
      rw [← hq_max, ← hspan_m, Ideal.map_span]
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
        by_cases hlt : (idx : ℕ) < count
        · have hmem : gen idx ∈ JA := by rw [hJA_eq]; exact Ideal.subset_span ⟨idx, hlt, rfl⟩
          change Ideal.Quotient.mk JA (gen idx) ∈ Ideal.span (Set.range rem)
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
          exact Ideal.zero_mem _
        · exact Ideal.subset_span ⟨⟨idx.val - count, by omega⟩, by
            simp only [rem, q]; congr 2; exact Fin.ext (by dsimp; omega)⟩
      · rintro _ ⟨j, rfl⟩
        exact Ideal.subset_span ⟨gen ⟨count + j.val, by omega⟩, ⟨_, rfl⟩, rfl⟩
    have hsp : (IsLocalRing.maximalIdeal (A ⧸ JA)).spanFinrank ≤ size - count := by
      rw [hmax_eq]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range rem)).trans
        (by simpa using Set.ncard_image_le (f := rem) (s := Set.univ))
    have hdimQ' : ((IsLocalRing.maximalIdeal (A ⧸ JA)).spanFinrank : WithBot ℕ∞) =
        (d : WithBot ℕ∞) := by
      rw [IsRegularLocalRing.spanFinrank_maximalIdeal]
      exact hdimQ
    have hdimQ_nat : (IsLocalRing.maximalIdeal (A ⧸ JA)).spanFinrank = d := by
      exact_mod_cast hdimQ'
    omega
  let f : Fin (Fintype.card σ - d) → R := fun i ↦ f₀ (Fin.cast hcount.symm i)
  have hrange_f : Set.range f = Set.range f₀ := by
    ext p; exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcount.symm i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcount i, by simpa [f] using hi⟩⟩
  have hfJ : ∀ i, f i ∈ J := fun i ↦ hf₀J _
  have hgen_eq : JA = (Ideal.span (Set.range f)).map α := hrange_f.symm ▸ hgen₀
  have hfp : Ideal.span (Set.range f) ≤ M := hrange_f.symm ▸ hf₀p
  have hJ_surj : (TauCeti.jacobiMatrixAt f x₀).mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr <| by
      have hk := (isRegularLocalRing_quotient_localization_iff_rank_eq M f hfp hJM hgen_eq).mp hreg
      rw [rank_jacobianMatrixOver_pointResidueField, hheight_JA] at hk
      have hnat : (TauCeti.jacobiMatrixAt f x₀).rank = Fintype.card σ - d := by exact_mod_cast hk
      rw [hnat, Fintype.card_fin]
  obtain ⟨B, hB⟩ := IsNoetherian.noetherian J
  have hclear (b : B) : ∃ s : M.primeCompl, s.val * b.val ∈ Ideal.span (Set.range f) := by
    have hbJA : α b.val ∈ (Ideal.span (Set.range f)).map α := by
      rw [← hgen_eq]
      exact Ideal.mem_map_of_mem _ (by rw [← hB]; exact Submodule.subset_span b.property)
    obtain ⟨⟨⟨q, hq⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl A).mp hbJA
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl A (b.val * s.val - q)).mp
      (by rw [map_sub, map_mul, hs, sub_self])
    refine ⟨t * s, ?_⟩
    have heq : (t * s).val * b.val = t.val * q := by
      have h1 : t.val * (b.val * s.val - q) = 0 := ht
      calc (t * s).val * b.val
          = t.val * (b.val * s.val - q) + t.val * q := by simp [Submonoid.coe_mul]; ring
        _ = t.val * q := by rw [h1, zero_add]
    rw [heq]; exact Ideal.mul_mem_left _ t.val hq
  choose sB hsB using hclear
  let g : R := ∏ b : B, (sB b).val
  have hg_ne : eval x₀ g ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]; exact fun b _ ↦ (sB b).property
  refine ⟨hd_le, f, g, hfJ, hg_ne, hJ_surj, fun z hz ↦ ⟨fun hzJ i ↦ ?_, fun hzf ↦ ?_⟩, hgen_eq⟩
  · simpa [aeval_eq_eval] using mem_zeroLocus_iff.mp hzJ (f i) (hfJ i)
  · rw [mem_zeroLocus_iff]; intro p hpJ
    have hspan_zero : ∀ q ∈ Ideal.span (Set.range f), eval z q = 0 :=
      (Ideal.span_le (I := pointVanishingIdeal z)).mpr (by rintro _ ⟨i, rfl⟩; exact hzf i)
    have hB_zero : ∀ b ∈ (B : Set R), eval z b = 0 := fun b hb ↦ by
      have hsb := hspan_zero _ (hsB ⟨b, hb⟩); rw [map_mul, mul_eq_zero] at hsb
      rw [map_prod, Finset.prod_ne_zero_iff] at hz
      exact hsb.resolve_left (hz ⟨b, hb⟩ (Finset.mem_univ _))
    rw [aeval_eq_eval]
    exact (Ideal.span_le (I := pointVanishingIdeal z)).mpr hB_zero
      (show p ∈ Submodule.span R (B : Set R) by rwa [hB])

end LocalDefiningEquations

/-! ### Internal polynomial calculus, Taylor estimates, and chart helpers -/

section RealChartAndTaylorHelpers

open scoped Pointwise

private lemma mem_pointVanishingIdeal_sq_taylor {σ : Type*} [Fintype σ]
    (x : σ → ℝ) (P : MvPolynomial σ ℝ) :
    P - C (eval x P) - ∑ s : σ, C (eval x (pderiv s P)) * (X s - C (x s)) ∈
      pointVanishingIdeal x ^ 2 := by
  classical
  let M := pointVanishingIdeal x
  have hlin_mem (Q : MvPolynomial σ ℝ) :
      ∑ s : σ, C (eval x (pderiv s Q)) * (X s - C (x s)) ∈ M :=
    Ideal.sum_mem M fun s _ ↦
      Ideal.mul_mem_left M _ (by change eval x (X s - C (x s)) = 0; simp)
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    convert Ideal.add_mem (M ^ 2) hp hq using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    let Lp : MvPolynomial σ ℝ := ∑ s : σ, C (eval x (pderiv s p)) * (X s - C (x s))
    let Rp : MvPolynomial σ ℝ := p - C (eval x p) - Lp
    have hXi_mem : X i - C (x i) ∈ M := by change eval x (X i - C (x i)) = 0; simp
    have hLpXi : Lp * (X i - C (x i)) ∈ M ^ 2 := by
      rw [sq]; exact Ideal.mul_mem_mul (hlin_mem p) hXi_mem
    have hRpX : Rp * X i ∈ M ^ 2 := Ideal.mul_mem_right (X i) (M ^ 2) hp
    have hleib : ∑ s : σ, C (eval x (pderiv s (p * X i))) * (X s - C (x s)) =
        C (eval x p) * (X i - C (x i)) + C (x i) * Lp := by
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, map_add, map_mul,
        eval_X]
      have hsplit : ∑ s : σ,
          (C (eval x p) * C (eval x (if i = s then (1 : MvPolynomial σ ℝ) else 0)) +
            C (x i) * C (eval x (pderiv s p))) * (X s - C (x s)) =
          (∑ s : σ, C (eval x p) *
            C (eval x (if i = s then (1 : MvPolynomial σ ℝ) else 0)) * (X s - C (x s))) +
            C (x i) * Lp := by
        simp only [Lp, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsplit]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hleib]
    have hgoal : p * X i - C (eval x (p * X i)) -
        (C (eval x p) * (X i - C (x i)) + C (x i) * Lp) =
        Lp * (X i - C (x i)) + Rp * X i := by
      simp only [Rp, map_mul, eval_X]; ring
    rw [hgoal]
    exact Ideal.add_mem (M ^ 2) hLpXi hRpX

private lemma eval_le_norm_pow_of_mem_range_pow {σ : Type*} [Fintype σ] (x z : σ → ℝ) :
    ∀ (m : ℕ) {g : MvPolynomial σ ℝ},
      g ∈ (Set.range fun s : σ ↦ X s - C (x s)) ^ m → |eval z g| ≤ ‖z - x‖ ^ m
  | 0, _, hg => by
    rcases Set.mem_one.mp (by simpa using hg) with rfl
    simp
  | m + 1, _, hg => by
    rw [pow_succ'] at hg
    rcases Set.mem_mul.mp hg with ⟨a, ⟨s, rfl⟩, b, hb, rfl⟩
    have hcoord : |z s - x s| ≤ ‖z - x‖ := norm_le_pi_norm (z - x) s
    calc |eval z ((X s - C (x s)) * b)|
        = |z s - x s| * |eval z b| := by simp [abs_mul]
      _ ≤ ‖z - x‖ * ‖z - x‖ ^ m :=
        mul_le_mul hcoord (eval_le_norm_pow_of_mem_range_pow x z m hb)
          (abs_nonneg _) (norm_nonneg _)
      _ = ‖z - x‖ ^ (m + 1) := by rw [pow_succ']

private lemma exists_bound_eval_of_mem_pow_pointVanishingIdeal {σ : Type*} [Fintype σ]
    (x : σ → ℝ) (m : ℕ) {r : MvPolynomial σ ℝ} (hr : r ∈ pointVanishingIdeal x ^ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : σ → ℝ, ‖z - x‖ ≤ 1 → |eval z r| ≤ C * ‖z - x‖ ^ m := by
  rw [pointVanishingIdeal_eq_span_X_sub_C x] at hr
  have hr' : r ∈ Submodule.span (MvPolynomial σ ℝ)
      ((Set.range fun s : σ ↦ X s - C (x s)) ^ m) := by
    rwa [← Submodule.span_pow]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr'
  · intro g hg
    exact ⟨1, zero_le_one, fun z _ ↦ by simpa using eval_le_norm_pow_of_mem_range_pow x z m hg⟩
  · exact ⟨0, le_rfl, fun z _ ↦ by simp⟩
  · rintro p q _ _ ⟨Cp, hCp0, hCp⟩ ⟨Cq, hCq0, hCq⟩
    refine ⟨Cp + Cq, add_nonneg hCp0 hCq0, fun z hz ↦ ?_⟩
    calc |eval z (p + q)|
        ≤ |eval z p| + |eval z q| := by simpa using abs_add_le (eval z p) (eval z q)
      _ ≤ Cp * ‖z - x‖ ^ m + Cq * ‖z - x‖ ^ m := add_le_add (hCp z hz) (hCq z hz)
      _ = (Cp + Cq) * ‖z - x‖ ^ m := by ring
  · rintro a p _ ⟨Cp, hCp0, hCp⟩
    obtain ⟨Ca, hCa⟩ :=
      (isCompact_closedBall x 1).exists_bound_of_continuousOn (continuous_eval a).continuousOn
    let B := max Ca 0
    refine ⟨B * Cp, mul_nonneg (le_max_right _ _) hCp0, fun z hz ↦ ?_⟩
    have hzB : z ∈ Metric.closedBall x 1 := by rwa [Metric.mem_closedBall, dist_eq_norm]
    have ha : |eval z a| ≤ B := (hCa z hzB).trans (le_max_left Ca 0)
    calc |eval z (a • p)|
        = |eval z a| * |eval z p| := by simp [smul_eq_mul, abs_mul]
      _ ≤ B * (Cp * ‖z - x‖ ^ m) :=
        mul_le_mul ha (hCp z hz) (abs_nonneg _) (le_max_right _ _)
      _ = (B * Cp) * ‖z - x‖ ^ m := by ring

private lemma exists_complement_linearEquiv {σ : Type*} [Fintype σ] {d k : ℕ}
    (hdk : d + k = Fintype.card σ) {Lf : (σ → ℝ) →ₗ[ℝ] (Fin k → ℝ)}
    (hsurj : Function.Surjective Lf) :
    ∃ (L₁ : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (Λ : (σ → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) × (Fin k → ℝ)),
      ∀ v : σ → ℝ, Λ v = (L₁ v, Lf v) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker Lf
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_fin] at hrk
  have hker_dim : Module.finrank ℝ (LinearMap.ker Lf) = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_pi, Fintype.card_fin]; omega
  let eKer : ↥(LinearMap.ker Lf) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ hker_dim
  obtain ⟨projKer, hproj⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker Lf).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let L₁ : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ) := eKer.toLinearMap.comp projKer
  let Λ₀ : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ) × (Fin k → ℝ) := L₁.prod Lf
  have hinj : Function.Injective Λ₀ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv0 : L₁ v = 0 ∧ Lf v = 0 := Prod.ext_iff.mp hv
    have hvker : v ∈ LinearMap.ker Lf := hv0.2
    have hpv : projKer v = ⟨v, hvker⟩ :=
      LinearMap.congr_fun hproj ⟨v, hvker⟩
    have he0 : eKer ⟨v, hvker⟩ = 0 := by simpa [L₁, hpv] using hv0.1
    exact congrArg Subtype.val (eKer.injective (he0.trans eKer.map_zero.symm))
  have hfin_eq : Module.finrank ℝ (σ → ℝ) = Module.finrank ℝ ((Fin d → ℝ) × (Fin k → ℝ)) := by
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, hdk]
  have hbij : Function.Bijective Λ₀ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  exact ⟨L₁, LinearEquiv.ofBijective Λ₀ hbij, fun _ ↦ rfl⟩

private lemma polynomial_eq_zero_of_bound_pow :
    ∀ (m : ℕ) {p : Polynomial ℝ},
      (∀ k : ℕ, m ≤ k → p.coeff k = 0) →
      (∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ t : ℝ, |t| < δ → |p.eval t| ≤ B * |t| ^ m) →
      p = 0
  | 0, p, hdeg, _ =>
    AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by simpa using hdeg k (Nat.zero_le k)
  | m + 1, p, hdeg, ⟨δ, B, hδ, hB, hbnd⟩ => by
    have hp0_le : |p.eval 0| ≤ 0 := by
      simpa [zero_pow (Nat.succ_ne_zero m)] using hbnd 0 (by simpa using hδ)
    have hp0 : p.IsRoot 0 := abs_nonpos_iff.mp hp0_le
    have hdvd : Polynomial.X ∣ p := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hp0
    obtain ⟨q, rfl⟩ := hdvd
    have hq_deg : ∀ k : ℕ, m ≤ k → q.coeff k = 0 := fun k hk ↦ by
      rw [← Polynomial.coeff_X_mul q k]
      exact hdeg (k + 1) (Nat.add_le_add_right hk 1)
    have hq_away : ∀ t : ℝ, t ≠ 0 → |t| < δ → |q.eval t| ≤ B * |t| ^ m := fun t ht0 htδ ↦ by
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      have hmul : |t| * |q.eval t| ≤ |t| * (B * |t| ^ m) := by
        calc |t| * |q.eval t|
            = |(Polynomial.X * q).eval t| := by simp [abs_mul]
          _ ≤ B * |t| ^ (m + 1) := hbnd t htδ
          _ = |t| * (B * |t| ^ m) := by rw [pow_succ']; ring
      exact le_of_mul_le_mul_left hmul ht_pos
    have hq0 : |q.eval 0| ≤ B * |(0 : ℝ)| ^ m := by
      have hclosed : IsClosed {t : ℝ | |q.eval t| ≤ B * |t| ^ m} :=
        isClosed_le q.continuous.abs (continuous_const.mul (continuous_abs.pow m))
      have hopen_ball : Metric.ball (0 : ℝ) δ ∩ ({(0 : ℝ)}ᶜ) ⊆
          {t : ℝ | |q.eval t| ≤ B * |t| ^ m} := fun t ⟨htB, ht0⟩ ↦
        hq_away t ht0 (by simpa [Metric.mem_ball, Real.dist_eq] using htB)
      have h0_cl : (0 : ℝ) ∈ closure (Metric.ball (0 : ℝ) δ ∩ ({(0 : ℝ)}ᶜ)) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let t₁ := min (δ / 2) (ε / 2)
        have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ) (half_pos hε)
        refine ⟨t₁, ⟨?_, ne_of_gt ht₁_pos⟩, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht₁_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
      exact hclosed.closure_subset_iff.mpr hopen_ball h0_cl
    have hq_all : ∀ t : ℝ, |t| < δ → |q.eval t| ≤ B * |t| ^ m := fun t htδ ↦ by
      by_cases ht0 : t = 0
      · subst ht0; exact hq0
      · exact hq_away t ht0 htδ
    rw [polynomial_eq_zero_of_bound_pow m hq_deg ⟨δ, B, hδ, hB, hq_all⟩, mul_zero]

private lemma mvPolynomial_eq_zero_of_bound_pow {d m : ℕ} {T : MvPolynomial (Fin d) ℝ}
    (hdeg : ∀ β ∈ T.support, (∑ j : Fin d, β j) < m)
    (hbnd : ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ w : Fin d → ℝ, ‖w‖ < δ → |eval w T| ≤ B * ‖w‖ ^ m) :
    T = 0 := by
  obtain ⟨δ, B, hδ, hB, hT⟩ := hbnd
  refine MvPolynomial.funext fun v ↦ ?_
  let g : Fin d → Polynomial ℝ := fun j ↦ Polynomial.C (v j) * Polynomial.X
  let p : Polynomial ℝ := aeval g T
  have hp_eval_gen : ∀ (t : ℝ) (Q_poly : MvPolynomial (Fin d) ℝ),
      (aeval g Q_poly).eval t = eval (t • v) Q_poly := fun t Q_poly ↦ by
    induction Q_poly using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
    | mul_X q j hq =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hq]
      simp only [g, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
      ring
  have hp_deg : ∀ k : ℕ, m ≤ k → p.coeff k = 0 := fun k hk ↦ by
    have hT_sum : p = ∑ β ∈ T.support, aeval g (monomial β (T.coeff β)) := by
      conv_lhs => rw [show p = aeval g T from rfl, T.as_sum, map_sum]
    rw [hT_sum, ← Polynomial.lcoeff_apply k, map_sum]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [Polynomial.lcoeff_apply]
    have hmono : aeval g (monomial β (T.coeff β)) =
        Polynomial.C (T.coeff β * ∏ j : Fin d, v j ^ β j) *
          Polynomial.X ^ (∑ j : Fin d, β j) := by
      rw [aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hprod : ∏ j : Fin d, (Polynomial.C (v j) * Polynomial.X) ^ β j =
          Polynomial.C (∏ j : Fin d, v j ^ β j) * Polynomial.X ^ (∑ j : Fin d, β j) := by
        simp_rw [mul_pow, ← Polynomial.C.map_pow]
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rw [hprod, ← mul_assoc, ← Polynomial.C_mul]
    rw [hmono, Polynomial.coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt (lt_of_lt_of_le (hdeg β hβ) hk))
  let δ' : ℝ := δ / (‖v‖ + 1)
  have hδ'_pos : 0 < δ' := div_pos hδ (by positivity)
  have hp_bnd : ∀ t : ℝ, |t| < δ' → |p.eval t| ≤ (B * ‖v‖ ^ m) * |t| ^ m := fun t ht ↦ by
    have htv_lt : ‖t • v‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := by gcongr; linarith
        _ < δ' * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
        _ = δ := div_mul_cancel₀ δ (by positivity)
    rw [show p.eval t = eval (t • v) T from hp_eval_gen t T]
    calc |eval (t • v) T| ≤ B * ‖t • v‖ ^ m := hT (t • v) htv_lt
      _ = (B * ‖v‖ ^ m) * |t| ^ m := by rw [norm_smul, Real.norm_eq_abs, mul_pow]; ring
  have hp0 : p = 0 :=
    polynomial_eq_zero_of_bound_pow m hp_deg ⟨δ', B * ‖v‖ ^ m, hδ'_pos, by positivity, hp_bnd⟩
  have h1 : p.eval 1 = eval ((1 : ℝ) • v) T := hp_eval_gen 1 T
  rw [one_smul, hp0, Polynomial.eval_zero] at h1
  simpa using h1.symm

private lemma range_pow_exists_monomial {R : Type*} [CommSemiring R] {d : ℕ}
    {σ : Type*} (φ : MvPolynomial σ ℝ →+* R) (u : Fin d → MvPolynomial σ ℝ) :
    ∀ (m : ℕ) {g : R}, g ∈ (Set.range fun j : Fin d ↦ φ (u j)) ^ m →
      ∃ β : Fin d →₀ ℕ, (∑ j : Fin d, β j) = m ∧ g = φ (aeval u (monomial β (1 : ℝ)))
  | 0, _, hg => by
    rcases Set.mem_one.mp (by simpa using hg) with rfl
    exact ⟨0, by simp, by simp⟩
  | m + 1, _, hg => by
    rw [pow_succ'] at hg
    rcases Set.mem_mul.mp hg with ⟨_, ⟨j₀, rfl⟩, b, hb, rfl⟩
    obtain ⟨β', hβ'_sum, rfl⟩ := range_pow_exists_monomial φ u m hb
    refine ⟨Finsupp.single j₀ 1 + β', ?_, ?_⟩
    · simp [add_apply, Finset.sum_add_distrib, hβ'_sum, Nat.add_comm]
    · dsimp only
      calc φ (u j₀) * φ (aeval u (monomial β' (1 : ℝ)))
          = φ (aeval u (X j₀ : MvPolynomial (Fin d) ℝ) * aeval u (monomial β' (1 : ℝ))) := by
            rw [aeval_X, map_mul]
        _ = φ (aeval u ((X j₀ : MvPolynomial (Fin d) ℝ) * monomial β' (1 : ℝ))) := by
            rw [← map_mul]
        _ = φ (aeval u (monomial (Finsupp.single j₀ 1 + β') (1 : ℝ))) := by
          rw [X, monomial_mul_monomial, one_mul]

end RealChartAndTaylorHelpers

/-! ### 2. Prime + regular-stalk real Nullstellensatz and corollaries -/

section RealRegularNullstellensatz

open scoped Pointwise

/-- **Prime and regular-stalk real Nullstellensatz** (Bochnak–Coste–Roy, *Real Algebraic Geometry*,
Theorem 4.5.1): if `J : Ideal (MvPolynomial σ ℝ)` (`[Finite σ]`) is prime and there exists
`x₀ ∈ zeroLocus ℝ J` such that the quotient of `Localization.AtPrime (pointVanishingIdeal x₀)` by
the extended ideal of `J` is a regular local ring, then `vanishingIdeal ℝ (zeroLocus ℝ J) = J`. -/
theorem vanishingIdeal_zeroLocus_eq_of_isPrime_of_isRegularLocalRing
    {σ : Type*} [Finite σ] {J : Ideal (MvPolynomial σ ℝ)} [J.IsPrime]
    {x₀ : σ → ℝ} (hx₀ : x₀ ∈ zeroLocus ℝ J)
    (hreg : IsRegularLocalRing (Localization.AtPrime (pointVanishingIdeal x₀) ⧸
      J.map (algebraMap (MvPolynomial σ ℝ)
        (Localization.AtPrime (pointVanishingIdeal x₀))))) :
    vanishingIdeal ℝ (zeroLocus ℝ J) = J := by
  classical
  cases nonempty_fintype σ
  refine le_antisymm ?_ (fun p hpJ ↦ by
    rw [mem_vanishingIdeal_iff]; intro z hz; exact mem_zeroLocus_iff.mp hz p hpJ)
  intro P hP
  have hP_zero : ∀ z ∈ zeroLocus ℝ J, eval z P = 0 := fun z hz ↦ by
    simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hP z hz
  let M : Ideal (MvPolynomial σ ℝ) := pointVanishingIdeal x₀
  let A := Localization.AtPrime M
  let α : MvPolynomial σ ℝ →+* A := algebraMap (MvPolynomial σ ℝ) A
  let JA : Ideal A := J.map α
  let d := ((ringKrullDim (A ⧸ JA)).unbotD 0).toNat
  let k := Fintype.card σ - d
  obtain ⟨hd_le, f, g, hfJ, hg_ne, hJ_surj, hcut, hgen_eq⟩ :=
    exists_local_defining_eqs_of_isRegularLocalRing hx₀ hreg
  have hd_le' : d ≤ Fintype.card σ := hd_le
  have hdk : d + k = Fintype.card σ := by omega
  let Lf : (σ → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin (TauCeti.jacobiMatrixAt f x₀)
  have hLf_surj : Function.Surjective Lf := hJ_surj
  obtain ⟨L₁, Λ, hΛ_apply⟩ := exists_complement_linearEquiv hdk hLf_surj
  let L₁_clm : (σ → ℝ) →L[ℝ] (Fin d → ℝ) := L₁.toContinuousLinearMap
  let Λ_cle : (σ → ℝ) ≃L[ℝ] (Fin d → ℝ) × (Fin k → ℝ) := Λ.toContinuousLinearEquiv
  let Φ : (σ → ℝ) → (Fin d → ℝ) × (Fin k → ℝ) :=
    fun z ↦ (L₁ (z - x₀), fun i ↦ eval z (f i))
  have hΦ_x : Φ x₀ = (0, 0) := by
    refine Prod.ext (by simp [Φ]) ?_
    ext i
    simpa [Φ, aeval_eq_eval] using mem_zeroLocus_iff.mp hx₀ (f i) (hfJ i)
  have hΦ_cd : ContDiff ℝ ⊤ Φ :=
    (L₁_clm.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk
      (contDiff_pi.mpr fun i ↦
        contDiff_omega_iff_analyticOnNhd.mpr (AnalyticOnNhd.eval_mvPolynomial (f i)))
  have hΦ_cdAt : ContDiffAt ℝ ⊤ Φ x₀ := hΦ_cd.contDiffAt
  have hΦ_deriv : HasFDerivAt Φ (Λ_cle : (σ → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin k → ℝ)) x₀ := by
    have h1 : HasFDerivAt (fun z : σ → ℝ ↦ L₁_clm (z - x₀)) L₁_clm x₀ := by
      simp_rw [map_sub]
      simpa using (L₁_clm.hasFDerivAt (x := x₀)).sub_const (L₁_clm x₀)
    have h2 := TauCeti.hasFDerivAt_eval_family f x₀
    refine (h1.prodMk h2).congr_fderiv ?_
    ext v j
    · change L₁ v j = (Λ v).1 j
      rw [hΛ_apply]
    · simp [Λ_cle, hΛ_apply, Lf, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
        smul_eq_mul]
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hΦ_cdAt.toOpenPartialHomeomorph Φ hΦ_deriv htop
  let Ψ : (Fin d → ℝ) × (Fin k → ℝ) → (σ → ℝ) := φ.symm
  have hΨ_zero : Ψ (0, 0) = x₀ := by
    have h := hΦ_cdAt.localInverse_apply_image hΦ_deriv htop
    rwa [hΦ_x] at h
  have hΨ_an0 : AnalyticAt ℝ Ψ (0, 0) := by
    have hcd := hΦ_cdAt.to_localInverse hΦ_deriv htop
    rw [hΦ_x] at hcd
    exact hcd.analyticAt
  have h0_tgt : ((0, 0) : (Fin d → ℝ) × (Fin k → ℝ)) ∈ φ.target := by
    rw [← hΦ_x]
    exact hΦ_cdAt.image_mem_toOpenPartialHomeomorph_target hΦ_deriv htop
  have hnhds : φ.target ∩ φ.symm ⁻¹' {z : σ → ℝ | eval z g ≠ 0} ∈
      𝓝 ((0, 0) : (Fin d → ℝ) × (Fin k → ℝ)) := by
    refine IsOpen.mem_nhds ?_ ⟨h0_tgt, ?_⟩
    · exact φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target
        (isOpen_ne.preimage (continuous_eval g))
    · rw [Set.mem_preimage, show φ.symm (0, 0) = x₀ from hΨ_zero]
      exact hg_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let B₁ : Set (Fin d → ℝ) := Metric.ball 0 r
  let B₂ : Set (Fin k → ℝ) := Metric.ball 0 r
  have hB_sub : B₁ ×ˢ B₂ ⊆ φ.target ∩ φ.symm ⁻¹' {z : σ → ℝ | eval z g ≠ 0} :=
    (ball_prod_same (0 : Fin d → ℝ) (0 : Fin k → ℝ) r).symm ▸ hr_sub
  have hright_B : ∀ p ∈ B₁ ×ˢ B₂, Φ (Ψ p) = p := fun p hp ↦ φ.right_inv (hB_sub hp).1
  let Q := A ⧸ JA
  let π : A →+* Q := Ideal.Quotient.mk JA
  have : IsRegularLocalRing Q := hreg
  let u : Fin d → MvPolynomial σ ℝ :=
    fun j ↦ ∑ t : σ, C (L₁ (Pi.single t 1) j) * (X t - C (x₀ t))
  have hu_eval : ∀ (z : σ → ℝ) (j : Fin d), eval z (u j) = L₁ (z - x₀) j := fun z j ↦ by
    have hz_decomp : z - x₀ = ∑ t : σ, (z t - x₀ t) • Pi.single t (1 : ℝ) := by
      ext t₀; simp [Finset.sum_apply, Pi.single_apply]
    calc eval z (u j) = ∑ t : σ, L₁ (Pi.single t 1) j * (z t - x₀ t) := by simp [u]
      _ = (∑ t : σ, (z t - x₀ t) • L₁ (Pi.single t 1)) j := by simp [Finset.sum_apply, mul_comm]
      _ = L₁ (z - x₀) j := by rw [hz_decomp, map_sum]; simp_rw [map_smul]
  have hu_mem : ∀ j : Fin d, u j ∈ M := fun j ↦ by
    change eval x₀ (u j) = 0; rw [hu_eval]; simp
  have hM_sub : M ≤ Ideal.span (Set.range u) ⊔ Ideal.span (Set.range f) ⊔ M ^ 2 := by
    have hsub : Ideal.span (Set.range fun s : σ ↦ X s - C (x₀ s)) ≤
        Ideal.span (Set.range u) ⊔ Ideal.span (Set.range f) ⊔ M ^ 2 := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      let c : Fin d → ℝ := fun j ↦ Λ.symm (Pi.single j 1, 0) s
      let b : Fin k → ℝ := fun i ↦ Λ.symm (0, Pi.single i 1) s
      let Lf_poly : Fin k → MvPolynomial σ ℝ :=
        fun i ↦ ∑ t : σ, C (eval x₀ (pderiv t (f i))) * (X t - C (x₀ t))
      have hf_taylor : ∀ i : Fin k, f i - Lf_poly i ∈ M ^ 2 := fun i ↦ by
        have hfx0 : eval x₀ (f i) = 0 := by
          simpa [aeval_eq_eval] using mem_zeroLocus_iff.mp hx₀ (f i) (hfJ i)
        simpa [Lf_poly, hfx0] using mem_pointVanishingIdeal_sq_taylor x₀ (f i)
      have hcoeff : ∀ t : σ,
          (∑ j : Fin d, c j * L₁ (Pi.single t 1) j) +
            (∑ i : Fin k, b i * eval x₀ (pderiv t (f i))) =
          (Pi.single t (1 : ℝ) : σ → ℝ) s := fun t ↦ by
        let v : σ → ℝ := Pi.single t 1
        let w := Λ v
        have hw1 : w.1 = L₁ v := congrArg Prod.fst (hΛ_apply v)
        have hw2 : ∀ i : Fin k, w.2 i = eval x₀ (pderiv t (f i)) := fun i ↦ by
          have h := congrFun (congrArg Prod.snd (hΛ_apply v)) i
          simpa [Lf, v, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.single_apply]
            using h
        have hw_decomp : w =
            (∑ j : Fin d, w.1 j • (Pi.single j (1 : ℝ), (0 : Fin k → ℝ))) +
              (∑ i : Fin k, w.2 i • ((0 : Fin d → ℝ), Pi.single i (1 : ℝ))) := by
          ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
        have hsymm := congrFun (congrArg Λ.symm hw_decomp) s
        rw [Λ.symm_apply_apply v] at hsymm
        simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hsymm
        change _ = v s
        rw [hsymm]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [hw1]; ring
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [hw2 i]; ring
      have hlin_id : X s - C (x₀ s) =
          (∑ j : Fin d, C (c j) * u j) + (∑ i : Fin k, C (b i) * Lf_poly i) := by
        have h1 : ∑ j : Fin d, C (c j) * u j =
            ∑ t : σ, (∑ j : Fin d, C (c j * L₁ (Pi.single t 1) j)) * (X t - C (x₀ t)) := by
          simp only [u, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]; exact Finset.sum_comm
        have h2 : ∑ i : Fin k, C (b i) * Lf_poly i =
            ∑ t : σ, (∑ i : Fin k, C (b i * eval x₀ (pderiv t (f i)))) * (X t - C (x₀ t)) := by
          simp only [Lf_poly, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
          exact Finset.sum_comm
        rw [h1, h2, ← Finset.sum_add_distrib]
        simp_rw [← add_mul]
        have h3 : ∑ t : σ,
            ((∑ j : Fin d, C (c j * L₁ (Pi.single t 1) j)) +
              (∑ i : Fin k, C (b i * eval x₀ (pderiv t (f i))))) * (X t - C (x₀ t)) =
            ∑ t : σ, C ((Pi.single t (1 : ℝ) : σ → ℝ) s) * (X t - C (x₀ t)) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [← map_sum, ← map_sum, ← map_add, hcoeff t]
        rw [h3, Finset.sum_eq_single s]
        · simp
        · intro t _ hts; simp [Pi.single_eq_of_ne (Ne.symm hts)]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      have hdecomp : X s - C (x₀ s) =
          (∑ j : Fin d, C (c j) * u j) + (∑ i : Fin k, C (b i) * f i) -
            ∑ i : Fin k, C (b i) * (f i - Lf_poly i) := by
        rw [hlin_id]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      dsimp only
      rw [hdecomp]
      have hu_part : (∑ j : Fin d, C (c j) * u j) ∈ Ideal.span (Set.range u) :=
        Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
      have hf_part : (∑ i : Fin k, C (b i) * f i) ∈ Ideal.span (Set.range f) :=
        Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hr_part : (∑ i : Fin k, C (b i) * (f i - Lf_poly i)) ∈ M ^ 2 :=
        Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hf_taylor i)
      exact Submodule.sub_mem _
        (Submodule.mem_sup_left (Submodule.add_mem_sup hu_part hf_part))
        (Submodule.mem_sup_right hr_part)
    calc M = pointVanishingIdeal x₀ := rfl
      _ = Ideal.span (Set.range fun s : σ ↦ X s - C (x₀ s)) :=
        pointVanishingIdeal_eq_span_X_sub_C x₀
      _ ≤ Ideal.span (Set.range u) ⊔ Ideal.span (Set.range f) ⊔ M ^ 2 := hsub
  let mA : Ideal A := IsLocalRing.maximalIdeal A
  have hmA_eq : M.map α = mA := Localization.AtPrime.map_eq_maximalIdeal
  let UA : Ideal A := (Ideal.span (Set.range u)).map α
  have hmA_jac : mA ≤ Ring.jacobson A := fun a ha ↦
    Ring.mem_jacobson_iff.mpr fun y ↦ by
      by_contra hnu
      have hmem : a * y + 1 ∈ mA := (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
      have h1 : (1 : A) ∈ mA := by
        simpa using Ideal.sub_mem mA hmem (Ideal.mul_mem_right y mA ha)
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem mA h1 isUnit_one)
  have hmA_le_nak : mA ≤ UA ⊔ JA := by
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian mA) hmA_jac ?_
    have hmap := Ideal.map_mono (f := α) hM_sub
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_pow, hmA_eq, ← hgen_eq, sq, ← smul_eq_mul] at hmap
    exact hmap
  have hJM : J ≤ M := ideal_le_pointVanishingIdeal_of_mem_zeroLocus hx₀
  have hJA_le_mA : JA ≤ mA := (Ideal.map_mono hJM).trans hmA_eq.le
  have hUA_le_mA : UA ≤ mA := by
    rw [← hmA_eq]
    exact Ideal.map_mono (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu_mem j))
  have hmA_eq_sup : mA = UA ⊔ JA := le_antisymm hmA_le_nak (sup_le hUA_le_mA hJA_le_mA)
  let mQ : Ideal Q := mA.map π
  have hmQ_span : mQ = Ideal.span (Set.range fun j : Fin d ↦ π (α (u j))) := by
    have h1 : mQ = (UA ⊔ JA).map π := by rw [← hmA_eq_sup]
    rw [h1, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_map, Ideal.map_span]
    congr 1; ext q; simp [Set.mem_image, Set.mem_range]
  have hmQ_ne_top : mQ ≠ ⊤ := by
    intro htop
    have h1 : (1 : Q) ∈ mQ := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at h1
    obtain ⟨a, ha_mA, ha1⟩ := h1
    have h1_mA : (1 : A) ∈ mA := by
      simpa using Ideal.add_mem mA (hJA_le_mA (Ideal.Quotient.eq.mp ha1.symm)) ha_mA
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem mA h1_mA isUnit_one)
  have hres_field : ∀ c : Q, ∃ r₀ : ℝ, c - π (α (C r₀)) ∈ mQ := fun c ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨⟨R_num, s⟩, hz⟩ := IsLocalization.surj M.primeCompl z
    have hs_ne : eval x₀ s.val ≠ 0 := s.property
    let r₀ : ℝ := eval x₀ R_num / eval x₀ s.val
    refine ⟨r₀, ?_⟩
    have hdiff_M : R_num - C r₀ * s.val ∈ M := by
      change eval x₀ (R_num - C r₀ * s.val) = 0; simp [r₀, div_mul_cancel₀ _ hs_ne]
    let us : Aˣ := (IsLocalization.map_units A s).unit
    have hz_eq : z - α (C r₀) = α (R_num - C r₀ * s.val) * ↑us⁻¹ := by
      refine (IsLocalization.map_units A s).mul_right_inj.mp ?_
      have hunit : (↑us⁻¹ : A) * α s.val = 1 := us.inv_mul
      calc α s.val * (z - α (C r₀))
          = z * α s.val - α (C r₀ * s.val) := by rw [map_mul]; ring
        _ = α (R_num - C r₀ * s.val) := by rw [hz, map_sub]
        _ = α (R_num - C r₀ * s.val) * ((↑us⁻¹ : A) * α s.val) := by rw [hunit, mul_one]
        _ = α s.val * (α (R_num - C r₀ * s.val) * ↑us⁻¹) := by ring
    have hz_mA : z - α (C r₀) ∈ mA := by
      rw [← hmA_eq, hz_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem α hdiff_M)
    rw [← map_sub]; exact Ideal.mem_map_of_mem π hz_mA
  have hhomog_step : ∀ (m : ℕ) {r_q : Q}, r_q ∈ mQ ^ m →
      ∃ H : MvPolynomial (Fin d) ℝ,
        (∀ β ∈ H.support, (∑ j : Fin d, β j) = m) ∧
        r_q - π (α (aeval u H)) ∈ mQ ^ (m + 1) := fun m r_q hr_q ↦ by
    rw [hmQ_span] at hr_q
    have hr_span : r_q ∈ Submodule.span Q ((Set.range fun j : Fin d ↦ π (α (u j))) ^ m) := by
      rwa [← Submodule.span_pow]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr_span
    · intro q_gen hg
      obtain ⟨β, hβ_sum, rfl⟩ := range_pow_exists_monomial (π.comp α) u m hg
      refine ⟨monomial β (1 : ℝ), fun β' hβ' ↦ ?_, ?_⟩
      · rwa [Finset.mem_singleton.mp (support_monomial_subset hβ')]
      · simp [RingHom.comp_apply, sub_self]
    · exact ⟨0, by simp, by simp⟩
    · rintro q₁ q₂ _ _ ⟨H₁, hH₁_deg, hH₁⟩ ⟨H₂, hH₂_deg, hH₂⟩
      refine ⟨H₁ + H₂, fun β hβ ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp (support_add hβ) with h1 | h2
        · exact hH₁_deg β h1
        · exact hH₂_deg β h2
      · convert Ideal.add_mem (mQ ^ (m + 1)) hH₁ hH₂ using 1; simp only [map_add]; ring
    · rintro c q₁ hq₁_span ⟨H₁, hH₁_deg, hH₁⟩
      obtain ⟨c₀, hc₀⟩ := hres_field c
      refine ⟨C c₀ * H₁, fun β hβ ↦ ?_, ?_⟩
      · rw [mem_support_iff, coeff_C_mul] at hβ
        exact hH₁_deg β (mem_support_iff.mpr (right_ne_zero_of_mul hβ))
      · have hq₁_m : q₁ ∈ mQ ^ m := by rwa [hmQ_span, Submodule.span_pow]
        have hH₁_m : π (α (aeval u H₁)) ∈ mQ ^ m := by
          simpa using Ideal.sub_mem (mQ ^ m) hq₁_m (Ideal.pow_le_pow_right (Nat.le_succ m) hH₁)
        have h1 : c * (q₁ - π (α (aeval u H₁))) ∈ mQ ^ (m + 1) := Ideal.mul_mem_left _ c hH₁
        have h2 : (c - π (α (C c₀))) * π (α (aeval u H₁)) ∈ mQ ^ (m + 1) := by
          rw [pow_succ']; exact Ideal.mul_mem_mul hc₀ hH₁_m
        convert Ideal.add_mem (mQ ^ (m + 1)) h1 h2 using 1
        simp only [smul_eq_mul, map_mul, aeval_C, algebraMap_eq]; ring
  have hjet_zero : ∀ m : ℕ, π (α P) ∈ mQ ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      obtain ⟨T, hT_deg_eq, hT_rem⟩ := hhomog_step m ihm
      have hT_deg : ∀ β ∈ T.support, (∑ j : Fin d, β j) < m + 1 := fun β hβ ↦ by
        linarith [hT_deg_eq β hβ]
      have hdiff_mQ : π (α (P - aeval u T)) ∈ mQ ^ (m + 1) := by simpa [map_sub] using hT_rem
      have hmap_eq : mQ ^ (m + 1) = ((M ^ (m + 1)).map α).map π := by
        rw [show mQ = mA.map π from rfl, ← Ideal.map_pow, ← hmA_eq, ← Ideal.map_pow]
      rw [hmap_eq, Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at hdiff_mQ
      obtain ⟨a_m, ha_m, ha_eq⟩ := hdiff_mQ
      have hsub_JA : α (P - aeval u T) - a_m ∈ JA := Ideal.Quotient.eq.mp ha_eq.symm
      have hmem_supA : α (P - aeval u T) ∈ (J ⊔ M ^ (m + 1)).map α := by
        rw [Ideal.map_sup]; simpa using Submodule.add_mem_sup hsub_JA ha_m
      obtain ⟨⟨p', s₁⟩, hs₁_eq⟩ :=
        (IsLocalization.mem_map_algebraMap_iff M.primeCompl A).mp hmem_supA
      rw [← map_mul] at hs₁_eq
      obtain ⟨s₂, hs₂_eq⟩ := (IsLocalization.eq_iff_exists M.primeCompl A).mp hs₁_eq
      let s₀ : MvPolynomial σ ℝ := s₂.val * s₁.val
      have hs₀_ne : eval x₀ s₀ ≠ 0 := M.primeCompl.mul_mem s₂.property s₁.property
      have hs₀_mem : s₀ * (P - aeval u T) ∈ J ⊔ M ^ (m + 1) := by
        have hmul : s₀ * (P - aeval u T) = s₂.val * p'.val := by
          calc s₂.val * s₁.val * (P - aeval u T) = s₂.val * ((P - aeval u T) * s₁.val) := by ring
            _ = s₂.val * p'.val := hs₂_eq
        rw [hmul]; exact Ideal.mul_mem_left _ s₂.val p'.property
      rcases Submodule.mem_sup.mp hs₀_mem with ⟨pJ, hpJ, rm, hrm, hp_split⟩
      obtain ⟨C_rm, hC_rm0, hrm_bnd⟩ :=
        exists_bound_eval_of_mem_pow_pointVanishingIdeal x₀ (m + 1) hrm
      let ψ : (Fin d → ℝ) → (σ → ℝ) := fun w ↦ Ψ (w, 0)
      have hψ_an0 : AnalyticAt ℝ ψ 0 := by
        have hinl_cd : ContDiff ℝ ⊤ (fun w : Fin d → ℝ ↦ (w, (0 : Fin k → ℝ))) :=
          contDiff_id.prodMk contDiff_const
        exact (ContDiffAt.comp (f := fun w : Fin d → ℝ ↦ (w, (0 : Fin k → ℝ))) 0
          hΨ_an0.contDiffAt hinl_cd.contDiffAt).analyticAt
      obtain ⟨K₀, hK₀_ev⟩ := Asymptotics.isBigO_iff.mp hψ_an0.differentiableAt.isBigO_sub
      let K : ℝ := max K₀ 1
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
      have hs₀_pos : 0 < |eval x₀ s₀| / 2 := half_pos (abs_pos.mpr hs₀_ne)
      have hs₀_ev : ∀ᶠ w : Fin d → ℝ in 𝓝 0, |eval x₀ s₀| / 2 < |eval (ψ w) s₀| := by
        have hcont : ContinuousAt (fun w : Fin d → ℝ ↦ |eval (ψ w) s₀|) 0 :=
          (((continuous_eval s₀).continuousAt (x := ψ 0)).comp hψ_an0.continuousAt).abs
        have hopen_gt : {y : ℝ | |eval x₀ s₀| / 2 < y} ∈ 𝓝 (|eval (ψ 0) s₀|) := by
          rw [show ψ 0 = x₀ from hΨ_zero]
          exact (isOpen_lt continuous_const continuous_id).mem_nhds
            (half_lt_self (abs_pos.mpr hs₀_ne))
        exact hcont hopen_gt
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp (hK₀_ev.and hs₀_ev)
      let δ : ℝ := min r (min δ₁ (1 / K))
      have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hδ₁_pos (div_pos zero_lt_one hK_pos))
      have hu_aeval : ∀ w : Fin d → ℝ, ‖w‖ < r → eval (ψ w) (aeval u T) = eval w T :=
        fun w hw ↦ by
          have hpB : (w, (0 : Fin k → ℝ)) ∈ B₁ ×ˢ B₂ :=
            ⟨by simpa [B₁, Metric.mem_ball, dist_zero_right] using hw, Metric.mem_ball_self hr_pos⟩
          have hL1_ψ : ∀ j : Fin d, eval (ψ w) (u j) = w j := fun j ↦ by
            rw [hu_eval]; have h1 := congrArg Prod.fst (hright_B (w, 0) hpB)
            exact congrFun h1 j
          have hind : ∀ Q_poly : MvPolynomial (Fin d) ℝ,
              eval (ψ w) (aeval u Q_poly) =
                eval (fun j ↦ eval (ψ w) (u j)) Q_poly := fun Q_poly ↦ by
            induction Q_poly using MvPolynomial.induction_on with
            | C c => simp
            | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
            | mul_X q j hq => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hq]
          have hfun : (fun j ↦ eval (ψ w) (u j)) = w := by ext j; exact hL1_ψ j
          rw [hind T, hfun]
      let B : ℝ := C_rm * K ^ (m + 1) / (|eval x₀ s₀| / 2)
      have hT_bnd : ∀ w : Fin d → ℝ, ‖w‖ < δ → |eval w T| ≤ B * ‖w‖ ^ (m + 1) := fun w hw ↦ by
        have hw_r : ‖w‖ < r := lt_of_lt_of_le hw (min_le_left _ _)
        have hw_δ₁ : w ∈ Metric.ball (0 : Fin d → ℝ) δ₁ := by
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
        have hw_K : ‖w‖ < 1 / K :=
          lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _))
        obtain ⟨hlip₀, hs₀_lb⟩ := hδ₁ w hw_δ₁
        have hlip : ‖ψ w - x₀‖ ≤ K * ‖w‖ := by
          have h0 : ‖ψ w - x₀‖ ≤ K₀ * ‖w‖ := by simpa [ψ, hΨ_zero] using hlip₀
          exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (norm_nonneg w))
        have hnorm_le1 : ‖ψ w - x₀‖ ≤ 1 :=
          hlip.trans ((mul_lt_mul_of_pos_left hw_K hK_pos).le.trans
            (by rw [mul_one_div_cancel hK_pos.ne']))
        have hpB : (w, (0 : Fin k → ℝ)) ∈ B₁ ×ˢ B₂ :=
          ⟨by simpa [B₁, Metric.mem_ball, dist_zero_right] using hw_r, Metric.mem_ball_self hr_pos⟩
        have hg_ψ : eval (ψ w) g ≠ 0 := (hB_sub hpB).2
        have hψ_Z : ψ w ∈ zeroLocus ℝ J := (hcut (ψ w) hg_ψ).mpr fun i ↦
          congrFun (congrArg Prod.snd (hright_B (w, 0) hpB)) i
        have hP_ψ : eval (ψ w) P = 0 := hP_zero (ψ w) hψ_Z
        have hpJ_ψ : eval (ψ w) pJ = 0 := by
          simpa [aeval_eq_eval] using mem_zeroLocus_iff.mp hψ_Z pJ hpJ
        have heval_split := congrArg (eval (ψ w)) hp_split
        simp only [map_add, map_mul, map_sub, hpJ_ψ, hP_ψ, hu_aeval w hw_r, zero_add,
          zero_sub, mul_neg] at heval_split
        have habs_eq : |eval (ψ w) s₀| * |eval w T| = |eval (ψ w) rm| := by
          rw [← abs_mul, ← abs_neg, ← heval_split]
        have hmul_le : (|eval x₀ s₀| / 2) * |eval w T| ≤
            (C_rm * K ^ (m + 1)) * ‖w‖ ^ (m + 1) := by
          calc (|eval x₀ s₀| / 2) * |eval w T|
              ≤ |eval (ψ w) s₀| * |eval w T| :=
                mul_le_mul_of_nonneg_right hs₀_lb.le (abs_nonneg _)
            _ = |eval (ψ w) rm| := habs_eq
            _ ≤ C_rm * ‖ψ w - x₀‖ ^ (m + 1) := hrm_bnd (ψ w) hnorm_le1
            _ ≤ C_rm * (K * ‖w‖) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip _) hC_rm0
            _ = (C_rm * K ^ (m + 1)) * ‖w‖ ^ (m + 1) := by rw [mul_pow]; ring
        rw [show B * ‖w‖ ^ (m + 1) = (C_rm * K ^ (m + 1) * ‖w‖ ^ (m + 1)) /
            (|eval x₀ s₀| / 2) by simp [B, div_mul_eq_mul_div]]
        exact (le_div_iff₀' hs₀_pos).mpr hmul_le
      have hT_zero : T = 0 :=
        mvPolynomial_eq_zero_of_bound_pow hT_deg ⟨δ, B, hδ_pos, by positivity, hT_bnd⟩
      simpa [hT_zero] using hT_rem
  have hkrull : ⨅ m : ℕ, mQ ^ m = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing mQ hmQ_ne_top
  have hπP_zero : π (α P) = 0 := by
    have hmem : π (α P) ∈ (⊥ : Ideal Q) := hkrull ▸ Ideal.mem_iInf.mpr hjet_zero
    exact (Submodule.mem_bot Q).mp hmem
  have hαP_JA : α P ∈ JA := Ideal.Quotient.eq_zero_iff_mem.mp hπP_zero
  obtain ⟨⟨qJ, s₁⟩, hs₁_eq⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl A).mp hαP_JA
  rw [← map_mul] at hs₁_eq
  obtain ⟨s₂, hs₂_eq⟩ := (IsLocalization.eq_iff_exists M.primeCompl A).mp hs₁_eq
  let t₀ : MvPolynomial σ ℝ := s₂.val * s₁.val
  have ht₀_ne : eval x₀ t₀ ≠ 0 := M.primeCompl.mul_mem s₂.property s₁.property
  have ht₀P_mem : t₀ * P ∈ J := by
    have hmul : t₀ * P = s₂.val * qJ.val := by
      calc s₂.val * s₁.val * P = s₂.val * (P * s₁.val) := by ring
        _ = s₂.val * qJ.val := hs₂_eq
    rw [hmul]; exact Ideal.mul_mem_left _ s₂.val qJ.property
  rcases Ideal.IsPrime.mem_or_mem ‹J.IsPrime› ht₀P_mem with ht₀_mem | hP_mem
  · exact absurd (by simpa [aeval_eq_eval] using mem_zeroLocus_iff.mp hx₀ t₀ ht₀_mem) ht₀_ne
  · exact hP_mem

/-- Under the hypotheses of
`MvPolynomial.vanishingIdeal_zeroLocus_eq_of_isPrime_of_isRegularLocalRing`,
`zeroLocus ℝ J` is Zariski-irreducible. -/
theorem isZariskiIrreducible_zeroLocus_of_isPrime_of_isRegularLocalRing
    {σ : Type*} [Finite σ] {J : Ideal (MvPolynomial σ ℝ)} [J.IsPrime]
    {x₀ : σ → ℝ} (hx₀ : x₀ ∈ zeroLocus ℝ J)
    (hreg : IsRegularLocalRing (Localization.AtPrime (pointVanishingIdeal x₀) ⧸
      J.map (algebraMap (MvPolynomial σ ℝ)
        (Localization.AtPrime (pointVanishingIdeal x₀))))) :
    IsZariskiIrreducible (zeroLocus ℝ J) := by
  rw [isZariskiIrreducible_iff_vanishingIdeal_isPrime,
    vanishingIdeal_zeroLocus_eq_of_isPrime_of_isRegularLocalRing hx₀ hreg]
  infer_instance

/-- Under the hypotheses of
`MvPolynomial.vanishingIdeal_zeroLocus_eq_of_isPrime_of_isRegularLocalRing`,
nonsingularity of `zeroLocus ℝ J` at any point `x` is equivalent to regularity of the quotient
localization stalk of `J` at `x`. -/
theorem isNonsingularAt_zeroLocus_iff_of_isPrime_of_isRegularLocalRing
    {σ : Type*} [Finite σ] {J : Ideal (MvPolynomial σ ℝ)} [J.IsPrime]
    {x₀ : σ → ℝ} (hx₀ : x₀ ∈ zeroLocus ℝ J)
    (hreg : IsRegularLocalRing (Localization.AtPrime (pointVanishingIdeal x₀) ⧸
      J.map (algebraMap (MvPolynomial σ ℝ)
        (Localization.AtPrime (pointVanishingIdeal x₀)))))
    (x : zeroLocus ℝ J) :
    IsNonsingularAt ℝ (zeroLocus ℝ J) x ↔
      IsRegularLocalRing (Localization.AtPrime (pointVanishingIdeal x.val) ⧸
        J.map (algebraMap (MvPolynomial σ ℝ)
          (Localization.AtPrime (pointVanishingIdeal x.val)))) := by
  rw [isNonsingularAt_iff_isRegularLocalRing_quotient_localization,
    vanishingIdeal_zeroLocus_eq_of_isPrime_of_isRegularLocalRing hx₀ hreg]

/-- If `J : Ideal (MvPolynomial σ ℝ)` (`[Finite σ]`) is prime and its quotient localization stalk
is a regular local ring at every point `x ∈ zeroLocus ℝ J`, then `zeroLocus ℝ J` is nonsingular
(handling `zeroLocus ℝ J = ∅` vacuously). -/
theorem isNonsingular_zeroLocus_of_isPrime_of_forall_isRegularLocalRing
    {σ : Type*} [Finite σ] {J : Ideal (MvPolynomial σ ℝ)} [J.IsPrime]
    (hreg : ∀ x ∈ zeroLocus ℝ J,
      IsRegularLocalRing (Localization.AtPrime (pointVanishingIdeal x) ⧸
        J.map (algebraMap (MvPolynomial σ ℝ)
          (Localization.AtPrime (pointVanishingIdeal x))))) :
    IsNonsingular ℝ (zeroLocus ℝ J) := fun x ↦
  (isNonsingularAt_zeroLocus_iff_of_isPrime_of_isRegularLocalRing
    x.property (hreg x.val x.property) x).mpr (hreg x.val x.property)

end RealRegularNullstellensatz

end MvPolynomial
