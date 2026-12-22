/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import PaperLib.Analysis.Variational.InfimalConvolution

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Extended-Real Support Functions, Real Polar Sets, Exposed Atoms, and Atomic Gauges

Extended-real support functions (and their real-valued `sSup`/Lipschitz properties), one-sided real
polar sets, exposed and approximately exposed atoms, extended-real Minkowski gauges, atomic gauges,
atomic cardinality, atomic supports, and conjugate-gauge duality on real inner product spaces.

## Main declarations

* `Convex.erealSupportFun`: extended-real support function
  `TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator A)`, with hull/closure invariance,
  scaling, convexity, lower semicontinuity, real-valued `sSup` bridges
  (`Convex.coe_sSup_inner_eq_erealSupportFun`, `Convex.toReal_erealSupportFun_eq_sSup_inner`), and
  Lipschitz regularity (`Convex.toReal_erealSupportFun_sub_le`,
  `Convex.lipschitzWith_toReal_erealSupportFun`).
* `Convex.realPolar`: one-sided real polar `{z | ∀ x ∈ C, ⟪x, z⟫_ℝ ≤ 1}`, convexity, closedness,
  scaling, and the bipolar theorem `Convex.realPolar_realPolar_eq_of_isClosed_convex_zero_mem`.
* `Convex.exposedAtoms`, `Convex.approxExposedAtoms`: exposed and `ε`-exposed atoms with
  monotonicity, `ε = 0` coincidence, and compact nonemptiness.
* `Convex.minkowskiGaugeEReal`, `Convex.atomicGauge`, `Convex.atomicCard`, `Convex.IsAtomicSupport`:
  extended-real Minkowski and atomic gauges, atomic cardinality, exact atomic supports, sublevel
  compactness and Carathéodory attainment, conjugate-gauge duality, and support exposure
  (`Convex.IsAtomicSupport.subset_exposedAtoms_of_erealSupportFun_eq`,
  `Convex.IsAtomicSupport.subset_exposedAtoms_of_inner_eq`).
* `Convex.exists_atomicGauge_polar_fin_two_witness`: `EuclideanSpace ℝ (Fin 2)` witness.

## References

* Zhenan Fan, Huang Fang, Michael P. Friedlander, *Cardinality-constrained structured
  data-fitting problems*, arXiv:2107.11373 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Convex

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Private Helpers -/

section PrivateHelpers

private def mulPosOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x
  invFun x := ((c⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    dsimp only; induction x with
    | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
    | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  right_inv x := by
    dsimp only; induction x with
    | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
    | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  map_rel_iff' := by
    intro a b; change (c : EReal) * a ≤ (c : EReal) * b ↔ a ≤ b
    exact EReal.coe_mul_le_coe_mul_iff hc a b

private lemma mulPosOrderIso_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    mulPosOrderIso c hc x = (c : EReal) * x := rfl

private lemma coe_mul_iSup_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    (c : EReal) * (⨆ i, f i) = ⨆ i, (c : EReal) * f i := by
  simpa only [mulPosOrderIso_apply] using (mulPosOrderIso c hc).map_iSup f

private lemma coe_mul_sInf_of_pos {c : ℝ} (hc : 0 < c) (S : Set EReal) :
    (c : EReal) * sInf S = ⨅ x ∈ S, (c : EReal) * x := by
  simpa only [mulPosOrderIso_apply, sInf_image] using (mulPosOrderIso c hc).map_sInf S

private lemma coe_inv_mul_coe_mul {t : ℝ} (ht : 0 < t) (x : EReal) :
    ((t⁻¹ : ℝ) : EReal) * ((t : EReal) * x) = x := (mulPosOrderIso t ht).left_inv x

private lemma coe_mul_coe_inv_mul {t : ℝ} (ht : 0 < t) (x : EReal) :
    (t : EReal) * (((t⁻¹ : ℝ) : EReal) * x) = x := (mulPosOrderIso t ht).right_inv x

private abbrev atomicEval {E : Type*} [AddCommMonoid E] [Module ℝ E] (A : Set E) :
    (A →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ Subtype.val

private abbrev atomicWeight {E : Type*} (A : Set E) : (A →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun _ : A ↦ (1 : ℝ))

private lemma atomicEval_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] (A : Set E)
    (c : A →₀ ℝ) : atomicEval A c = c.sum (fun a r ↦ r • (a : E)) := by
  simp [atomicEval, Finsupp.linearCombination_apply]

private lemma atomicWeight_apply {E : Type*} (A : Set E) (c : A →₀ ℝ) :
    atomicWeight A c = c.sum (fun _ r ↦ r) := by
  simp [atomicWeight, Finsupp.linearCombination_apply]

private lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (FunLike.evalAddMonoidHom (α →₀ β) a) f s

private lemma sInf_ereal_add_le {E : Type*} [Add E] {f : E → EReal} (hf_bot : ∀ w, f w ≠ ⊥)
    (hf_approx : ∀ u (ε : ℝ), 0 < ε → f u ≠ ⊤ →
      ∀ v, f v ≠ ⊤ → f (u + v) ≤ (((f u).toReal + (f v).toReal + 2 * ε : ℝ) : EReal))
    (x y : E) : f (x + y) ≤ f x + f y := by
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [hxt, EReal.top_add_of_ne_bot (hf_bot y)]; exact le_top
  rcases eq_or_ne (f y) ⊤ with hyt | hyt
  · rw [hyt, EReal.add_top_of_ne_bot (hf_bot x)]; exact le_top
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rw [← EReal.coe_toReal hxt (hf_bot x), ← EReal.coe_toReal hyt (hf_bot y), ← EReal.coe_add,
    EReal.coe_lt_coe_iff] at hz
  set ε := (z - ((f x).toReal + (f y).toReal)) / 2
  exact (hf_approx x ε (by dsimp only [ε]; linarith) hxt y hyt).trans
    (EReal.coe_le_coe_iff.2 (by dsimp only [ε]; linarith))

end PrivateHelpers

/-! ### 1. Support Functions -/

section SupportFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extended-real support function `σ_A(z) = sup_{a ∈ A} ⟪a, z⟫_ℝ`, defined as the
Legendre–Fenchel conjugate of `TauCeti.erealIndicator A`. -/
def erealSupportFun (A : Set E) (z : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator A) z

/-- Definitional expansion of `Convex.erealSupportFun`. -/
theorem erealSupportFun_def (A : Set E) (z : E) :
    erealSupportFun A z = TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator A) z := rfl

/-- Indexed supremum characterization `erealSupportFun A z = ⨆ a ∈ A, (⟪a, z⟫_ℝ : EReal)`. -/
theorem erealSupportFun_eq_iSup (A : Set E) (z : E) :
    erealSupportFun A z = ⨆ a ∈ A, (⟪a, z⟫_ℝ : EReal) := by
  rw [erealSupportFun_def, TauCeti.fenchelConjugate_apply]; refine iSup_congr fun a ↦ ?_
  by_cases ha : a ∈ A
  · simp [ha]
  · rw [TauCeti.erealIndicator_of_notMem ha, EReal.sub_top]; simp [ha]

/-- The support function of `∅` is identically `⊥`. -/
@[simp, grind =] theorem erealSupportFun_empty (z : E) : erealSupportFun (∅ : Set E) z = ⊥ := by
  simp [erealSupportFun_eq_iSup]

/-- The support function of `{a}` is `z ↦ (⟪a, z⟫_ℝ : EReal)`. -/
@[simp, grind =] theorem erealSupportFun_singleton (a z : E) :
    erealSupportFun ({a} : Set E) z = (⟪a, z⟫_ℝ : EReal) := by simp [erealSupportFun_eq_iSup]

/-- The support function is monotone in the set argument. -/
@[gcongr] theorem erealSupportFun_mono {A B : Set E} (hAB : A ⊆ B) (z : E) :
    erealSupportFun A z ≤ erealSupportFun B z :=
  TauCeti.fenchelConjugate_antitone (innerₗ E) (TauCeti.erealIndicator_anti hAB) z

/-- Every `a ∈ A` bounds `erealSupportFun A z` from below by `(⟪a, z⟫_ℝ : EReal)`. -/
theorem le_erealSupportFun {A : Set E} {a : E} (ha : a ∈ A) (z : E) :
    (⟪a, z⟫_ℝ : EReal) ≤ erealSupportFun A z := by
  rw [erealSupportFun_eq_iSup]; exact le_biSup (fun x ↦ (⟪x, z⟫_ℝ : EReal)) ha

/-- Characterization of upper bounds `erealSupportFun A z ≤ t`. -/
theorem erealSupportFun_le_iff {A : Set E} {z : E} {t : EReal} :
    erealSupportFun A z ≤ t ↔ ∀ a ∈ A, (⟪a, z⟫_ℝ : EReal) ≤ t := by
  rw [erealSupportFun_eq_iSup, iSup₂_le_iff]

/-- Positive scaling in the direction `z` pulls out of `erealSupportFun` for `0 < t`. -/
theorem erealSupportFun_smul_right_of_pos (A : Set E) {t : ℝ} (ht : 0 < t) (z : E) :
    erealSupportFun A (t • z) = (t : EReal) * erealSupportFun A z := by
  rw [erealSupportFun_eq_iSup, erealSupportFun_eq_iSup, coe_mul_iSup_of_pos ht]
  refine iSup_congr fun a ↦ ?_
  rw [coe_mul_iSup_of_pos ht]
  exact iSup_congr fun _ ↦ by rw [real_inner_smul_right, EReal.coe_mul]

/-- Nonnegative scaling in the direction `z` pulls out of `erealSupportFun` when `A` is
nonempty. -/
theorem erealSupportFun_smul_right_of_nonneg {A : Set E} (hA : A.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (z : E) : erealSupportFun A (t • z) = (t : EReal) * erealSupportFun A z := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · obtain ⟨a, ha⟩ := hA; rw [zero_smul, EReal.coe_zero, zero_mul]
    exact le_antisymm (erealSupportFun_le_iff.2 fun _ _ ↦ by simp)
      (by simpa using le_erealSupportFun ha 0)
  · exact erealSupportFun_smul_right_of_pos A ht_pos z

/-- Positive scaling of `A` pulls out of `erealSupportFun` for `0 < t`. -/
theorem erealSupportFun_smul_left_of_pos (A : Set E) {t : ℝ} (ht : 0 < t) (z : E) :
    erealSupportFun (t • A) z = (t : EReal) * erealSupportFun A z := by
  rw [← erealSupportFun_smul_right_of_pos A ht z, erealSupportFun_eq_iSup,
    erealSupportFun_eq_iSup]
  refine le_antisymm (iSup₂_le fun _ ⟨a, ha, hab⟩ ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · rw [← hab, real_inner_smul_left, ← real_inner_smul_right]
    exact le_biSup (fun x ↦ (⟪x, t • z⟫_ℝ : EReal)) ha
  · rw [real_inner_smul_right, ← real_inner_smul_left]
    exact le_biSup (fun x ↦ (⟪x, z⟫_ℝ : EReal)) (Set.smul_mem_smul_set ha)

/-- Nonnegative scaling of a nonempty set `A` pulls out of `erealSupportFun`. -/
theorem erealSupportFun_smul_left_of_nonneg {A : Set E} (hA : A.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (z : E) : erealSupportFun (t • A) z = (t : EReal) * erealSupportFun A z := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [Set.zero_smul_set hA, ← Set.singleton_zero, erealSupportFun_singleton, inner_zero_left,
      EReal.coe_zero, zero_mul]
  · exact erealSupportFun_smul_left_of_pos A ht_pos z

private lemma erealSupportFun_le_of_le_imp {A B : Set E} {z : E} (hsub : A ⊆ B)
    (hemp : A = ∅ → B = ∅)
    (hle : ∀ r : ℝ, (∀ a ∈ A, ⟪a, z⟫_ℝ ≤ r) → ∀ b ∈ B, ⟪b, z⟫_ℝ ≤ r) :
    erealSupportFun B z = erealSupportFun A z := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩; · simp [hemp rfl]
  refine le_antisymm ?_ (erealSupportFun_mono hsub z)
  rcases eq_or_ne (erealSupportFun A z) ⊤ with htop | htop; · simp [htop]
  have hbot : erealSupportFun A z ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_erealSupportFun ha z)
  set r : ℝ := (erealSupportFun A z).toReal
  have hr : erealSupportFun A z = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hr, erealSupportFun_le_iff]
  exact fun b hb ↦ EReal.coe_le_coe_iff.2
    (hle r (fun a' ha' ↦ by simpa [hr] using le_erealSupportFun ha' z) b hb)

/-- Invariance of `erealSupportFun` under `convexHull ℝ`. -/
@[simp, grind =] theorem erealSupportFun_convexHull (A : Set E) (z : E) :
    erealSupportFun (convexHull ℝ A) z = erealSupportFun A z :=
  erealSupportFun_le_of_le_imp (subset_convexHull ℝ A) (fun h ↦ by simp [h]) fun r hAr ↦
    convexHull_min (fun a ha ↦ hAr a ha) (convex_halfSpace_le ((innerₗ E).flip z).isLinear r)

/-- Invariance of `erealSupportFun` under topological closure. -/
@[simp, grind =] theorem erealSupportFun_closure (A : Set E) (z : E) :
    erealSupportFun (closure A) z = erealSupportFun A z :=
  erealSupportFun_le_of_le_imp subset_closure (fun h ↦ by simp [h]) fun _ hAr ↦
    closure_minimal (fun a ha ↦ hAr a ha)
      (isClosed_le ((continuous_inner : Continuous fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ).comp
        (continuous_id.prodMk continuous_const)) continuous_const)

/-- On a bounded set `A`, `erealSupportFun A z` is never `⊤`. -/
theorem erealSupportFun_ne_top_of_isBounded {A : Set E} (hA : IsBounded A) (z : E) :
    erealSupportFun A z ≠ ⊤ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hA
  exact ne_top_of_le_ne_top (EReal.coe_ne_top (max R 0 * ‖z‖)) <|
    erealSupportFun_le_iff.2 fun a ha ↦ EReal.coe_le_coe_iff.2 <| (real_inner_le_norm a z).trans <|
      mul_le_mul_of_nonneg_right ((hR a ha).trans (le_max_left R 0)) (norm_nonneg z)

/-- On a nonempty set `A`, `erealSupportFun A z` is never `⊥`. -/
theorem erealSupportFun_ne_bot_of_nonempty {A : Set E} (hA : A.Nonempty) (z : E) :
    erealSupportFun A z ≠ ⊥ :=
  let ⟨_, ha⟩ := hA; ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_erealSupportFun ha z)

/-- If `0 ∈ convexHull ℝ A`, then `0 ≤ erealSupportFun A z` for every `z`. -/
theorem erealSupportFun_nonneg_of_zero_mem_convexHull {A : Set E} (h0 : (0 : E) ∈ convexHull ℝ A)
    (z : E) : 0 ≤ erealSupportFun A z := by
  rw [← erealSupportFun_convexHull A z]; simpa using le_erealSupportFun h0 z

/-- The real epigraph of `erealSupportFun A` is convex. -/
theorem convex_epigraph_erealSupportFun (A : Set E) :
    Convex ℝ {p : E × ℝ | erealSupportFun A p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) (TauCeti.erealIndicator A)

/-- `erealSupportFun A` is lower semicontinuous. -/
theorem lowerSemicontinuous_erealSupportFun (A : Set E) : LowerSemicontinuous (erealSupportFun A) :=
  TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (TauCeti.erealIndicator A)

/-- For nonempty bounded `A`,
`((sSup ((fun a : E ↦ ⟪a, z⟫_ℝ) '' A) : ℝ) : EReal) = erealSupportFun A z`. -/
theorem coe_sSup_inner_eq_erealSupportFun {A : Set E} (hAne : A.Nonempty) (hAbd : IsBounded A)
    (z : E) : ((sSup ((fun a : E ↦ ⟪a, z⟫_ℝ) '' A) : ℝ) : EReal) = erealSupportFun A z := by
  have htop := erealSupportFun_ne_top_of_isBounded hAbd z
  have hbot := erealSupportFun_ne_bot_of_nonempty hAne z
  have hbdd : BddAbove ((fun a : E ↦ ⟪a, z⟫_ℝ) '' A) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hAbd
    refine ⟨max R 0 * ‖z‖, fun _ ⟨a, ha, h⟩ ↦ h ▸ (real_inner_le_norm a z).trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((hR a ha).trans (le_max_left R 0)) (norm_nonneg z)
  refine le_antisymm ?_ (erealSupportFun_le_iff.2 fun a ha ↦
    EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨a, ha, rfl⟩))
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  refine csSup_le (hAne.image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ ?_
  have hle := le_erealSupportFun ha z
  rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle

/-- For nonempty bounded `A`,
`(erealSupportFun A z).toReal = sSup ((fun a : E ↦ ⟪a, z⟫_ℝ) '' A)`. -/
theorem toReal_erealSupportFun_eq_sSup_inner {A : Set E} (hAne : A.Nonempty)
    (hAbd : IsBounded A) (z : E) :
    (erealSupportFun A z).toReal = sSup ((fun a : E ↦ ⟪a, z⟫_ℝ) '' A) := by
  rw [← coe_sSup_inner_eq_erealSupportFun hAne hAbd z, EReal.toReal_coe]

/-- Lipschitz difference bound for `(erealSupportFun A ·).toReal` when `0 ≤ R` and
`∀ a ∈ A, ‖a‖ ≤ R`. -/
theorem toReal_erealSupportFun_sub_le {A : Set E} {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ a ∈ A, ‖a‖ ≤ R)
    (z₁ z₂ : E) :
    |(erealSupportFun A z₁).toReal - (erealSupportFun A z₂).toReal| ≤ R * ‖z₁ - z₂‖ := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [mul_nonneg hR0 (norm_nonneg _)]
  have hAbd : IsBounded A := isBounded_iff_forall_norm_le.2 ⟨R, hR⟩
  have hside (u v : E) :
      (erealSupportFun A u).toReal - (erealSupportFun A v).toReal ≤ R * ‖u - v‖ := by
    have htu := erealSupportFun_ne_top_of_isBounded hAbd u
    have hbu := erealSupportFun_ne_bot_of_nonempty hAne u
    have htv := erealSupportFun_ne_top_of_isBounded hAbd v
    have hbv := erealSupportFun_ne_bot_of_nonempty hAne v
    rw [sub_le_iff_le_add, ← EReal.coe_le_coe_iff, EReal.coe_toReal htu hbu,
      erealSupportFun_le_iff]
    intro a ha
    rw [EReal.coe_le_coe_iff]
    have hinner : ⟪a, u⟫_ℝ = ⟪a, v⟫_ℝ + ⟪a, u - v⟫_ℝ := by rw [inner_sub_right]; ring
    have hbd : ⟪a, u - v⟫_ℝ ≤ R * ‖u - v‖ :=
      (real_inner_le_norm a (u - v)).trans (mul_le_mul_of_nonneg_right (hR a ha) (norm_nonneg _))
    have hav : ⟪a, v⟫_ℝ ≤ (erealSupportFun A v).toReal := by
      have hle := le_erealSupportFun ha v
      rwa [← EReal.coe_toReal htv hbv, EReal.coe_le_coe_iff] at hle
    linarith
  have h2 := hside z₂ z₁; rw [norm_sub_rev] at h2; exact abs_le.2 ⟨by linarith, hside z₁ z₂⟩

/-- If every `a ∈ A` has norm at most `R : ℝ≥0`, then `(erealSupportFun A ·).toReal` is
`R`-Lipschitz. -/
theorem lipschitzWith_toReal_erealSupportFun {A : Set E} {R : ℝ≥0}
    (hR : ∀ a ∈ A, ‖a‖ ≤ (R : ℝ)) : LipschitzWith R (fun z ↦ (erealSupportFun A z).toReal) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact toReal_erealSupportFun_sub_le R.val_nonneg hR z₁ z₂

/-- On any bounded nonempty set `A`, `(erealSupportFun A ·).toReal` is globally Lipschitz
continuous. -/
theorem exists_lipschitzWith_toReal_erealSupportFun {A : Set E} (hAne : A.Nonempty)
    (hAbd : IsBounded A) : ∃ K : ℝ≥0, LipschitzWith K (fun z ↦ (erealSupportFun A z).toReal) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hAbd; obtain ⟨a, ha⟩ := hAne
  exact ⟨⟨R, (norm_nonneg a).trans (hR a ha)⟩, lipschitzWith_toReal_erealSupportFun hR⟩

end SupportFunction

/-! ### 2. One-Sided Real Polar Sets -/

section RealPolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The one-sided real polar set `C^∘ = {z : E | ∀ x ∈ C, ⟪x, z⟫_ℝ ≤ 1}`. -/
def realPolar (C : Set E) : Set E := {z : E | ∀ x ∈ C, ⟪x, z⟫_ℝ ≤ 1}

/-- Definitional expansion of `Convex.realPolar`. -/
theorem realPolar_def (C : Set E) : realPolar C = {z : E | ∀ x ∈ C, ⟪x, z⟫_ℝ ≤ 1} := rfl

/-- Membership characterization for `Convex.realPolar`. -/
@[simp, grind =] theorem mem_realPolar_iff {C : Set E} {z : E} :
    z ∈ realPolar C ↔ ∀ x ∈ C, ⟪x, z⟫_ℝ ≤ 1 := Iff.rfl

/-- Characterization of `z ∈ realPolar C` via `erealSupportFun C z ≤ 1`. -/
theorem mem_realPolar_iff_erealSupportFun_le_one {C : Set E} {z : E} :
    z ∈ realPolar C ↔ erealSupportFun C z ≤ 1 := by
  rw [mem_realPolar_iff, erealSupportFun_le_iff]; simp only [← EReal.coe_one, EReal.coe_le_coe_iff]

/-- The origin `0` belongs to `realPolar C` for every set `C`. -/
theorem zero_mem_realPolar (C : Set E) : (0 : E) ∈ realPolar C := fun _ _ ↦ by simp

/-- The real polar `realPolar C` is always convex. -/
theorem convex_realPolar (C : Set E) : Convex ℝ (realPolar C) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab x hx
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [hz₁ x hx, hz₂ x hx]

/-- The real polar `realPolar C` is always closed. -/
theorem isClosed_realPolar (C : Set E) : IsClosed (realPolar C) := by
  have heq : realPolar C = ⋂ x ∈ C, {z : E | ⟪x, z⟫_ℝ ≤ 1} := by ext z; simp
  rw [heq]; exact isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- The real polar reverses set inclusion. -/
@[gcongr] theorem realPolar_antitone : Antitone (realPolar : Set E → Set E) :=
  fun _ _ hCD _ hz x hx ↦ hz x (hCD hx)

/-- Taking `convexHull ℝ` preserves `realPolar`. -/
@[simp, grind =] theorem realPolar_convexHull (C : Set E) :
    realPolar (convexHull ℝ C) = realPolar C := by
  ext z; simp only [mem_realPolar_iff_erealSupportFun_le_one, erealSupportFun_convexHull]

/-- Taking topological closure preserves `realPolar`. -/
@[simp, grind =] theorem realPolar_closure (C : Set E) :
    realPolar (closure C) = realPolar C := by
  ext z; simp only [mem_realPolar_iff_erealSupportFun_le_one, erealSupportFun_closure]

/-- Positive scaling law `realPolar (r • C) = r⁻¹ • realPolar C` for `0 < r`. -/
theorem realPolar_smul_of_pos {C : Set E} {r : ℝ} (hr : 0 < r) :
    realPolar (r • C) = r⁻¹ • realPolar C := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv, mem_realPolar_iff,
    mem_realPolar_iff]
  refine ⟨fun hz x hx ↦ ?_, fun hz _ ⟨x, hx, heq⟩ ↦ ?_⟩
  · rw [real_inner_smul_right, ← real_inner_smul_left]; exact hz (r • x) (Set.smul_mem_smul_set hx)
  · rw [← heq, real_inner_smul_left, ← real_inner_smul_right]; exact hz x hx

/-- Scaled polar membership characterization `r⁻¹ • z ∈ realPolar C ↔ ∀ x ∈ C, ⟪x, z⟫_ℝ ≤ r`. -/
theorem mem_realPolar_inv_smul_iff {C : Set E} {r : ℝ} (hr : 0 < r) {z : E} :
    r⁻¹ • z ∈ realPolar C ↔ ∀ x ∈ C, ⟪x, z⟫_ℝ ≤ r := by
  simp only [mem_realPolar_iff, real_inner_smul_right]
  exact forall₂_congr fun _ _ ↦ by rw [← div_eq_inv_mul, div_le_one hr]

/-- Every set is contained in its real bipolar `realPolar (realPolar C)`. -/
theorem subset_realBipolar (C : Set E) : C ⊆ realPolar (realPolar C) :=
  fun _ hx _ hz ↦ by rw [real_inner_comm]; exact hz _ hx

/-- **Bipolar theorem** for one-sided real polars on a real Hilbert space: if `C` is closed,
convex, and contains `0`, then `realPolar (realPolar C) = C`. -/
theorem realPolar_realPolar_eq_of_isClosed_convex_zero_mem [CompleteSpace E] {C : Set E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (h0 : (0 : E) ∈ C) :
    realPolar (realPolar C) = C := by
  refine Subset.antisymm (fun x₀ hx₀ ↦ ?_) (subset_realBipolar C)
  by_contra hx₀_not
  obtain ⟨f, u, hfx₀, hfC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hx₀_not
  set g : StrongDual ℝ E := -f; set v : ℝ := -u
  have hgv : v < g x₀ := neg_lt_neg hfx₀
  have hgC : ∀ b ∈ C, g b < v := fun b hb ↦ neg_lt_neg (hfC b hb)
  have hv_pos : 0 < v := by simpa using hgC 0 h0
  set w : E := (InnerProductSpace.toDual ℝ E).symm g
  have hw (y : E) : ⟪y, w⟫_ℝ = g y := by rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hz_polar : v⁻¹ • w ∈ realPolar C :=
    (mem_realPolar_inv_smul_iff hv_pos).2 fun b hb ↦ (hw b).symm ▸ (hgC b hb).le
  have hle : ⟪v⁻¹ • w, x₀⟫_ℝ ≤ 1 := hx₀ (v⁻¹ • w) hz_polar
  rw [real_inner_smul_left, real_inner_comm, hw x₀, ← div_eq_inv_mul, div_le_one hv_pos] at hle
  linarith

end RealPolar

/-! ### 3. Exposed and `ε`-Exposed Atoms -/

section ExposedAtoms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exposed atoms of `A` in direction `z`: `{a ∈ A | (⟪a, z⟫_ℝ : EReal) = erealSupportFun A z}`. -/
def exposedAtoms (A : Set E) (z : E) : Set E := {a ∈ A | (⟪a, z⟫_ℝ : EReal) = erealSupportFun A z}

/-- Definitional expansion of `Convex.exposedAtoms`. -/
theorem exposedAtoms_def (A : Set E) (z : E) :
    exposedAtoms A z = {a ∈ A | (⟪a, z⟫_ℝ : EReal) = erealSupportFun A z} := rfl

/-- Membership characterization for `Convex.exposedAtoms`. -/
@[simp, grind =] theorem mem_exposedAtoms_iff {A : Set E} {z a : E} :
    a ∈ exposedAtoms A z ↔ a ∈ A ∧ (⟪a, z⟫_ℝ : EReal) = erealSupportFun A z := Iff.rfl

/-- `ε`-exposed atoms of `A` in direction `z`:
`{a ∈ A | erealSupportFun A z ≤ (⟪a, z⟫_ℝ : EReal) + (ε : EReal)}`. -/
def approxExposedAtoms (A : Set E) (z : E) (ε : ℝ) : Set E :=
  {a ∈ A | erealSupportFun A z ≤ (⟪a, z⟫_ℝ : EReal) + (ε : EReal)}

/-- Definitional expansion of `Convex.approxExposedAtoms`. -/
theorem approxExposedAtoms_def (A : Set E) (z : E) (ε : ℝ) :
    approxExposedAtoms A z ε =
      {a ∈ A | erealSupportFun A z ≤ (⟪a, z⟫_ℝ : EReal) + (ε : EReal)} := rfl

/-- Membership characterization for `Convex.approxExposedAtoms`. -/
@[simp, grind =] theorem mem_approxExposedAtoms_iff {A : Set E} {z : E} {ε : ℝ} {a : E} :
    a ∈ approxExposedAtoms A z ε ↔
      a ∈ A ∧ erealSupportFun A z ≤ (⟪a, z⟫_ℝ : EReal) + (ε : EReal) := Iff.rfl

/-- At `ε = 0`, `approxExposedAtoms A z 0` coincides with `exposedAtoms A z`. -/
@[simp, grind =] theorem approxExposedAtoms_zero_eq_exposedAtoms (A : Set E) (z : E) :
    approxExposedAtoms A z 0 = exposedAtoms A z := by
  ext a; rw [mem_approxExposedAtoms_iff, mem_exposedAtoms_iff, EReal.coe_zero, add_zero]
  exact and_congr_right fun ha ↦ ⟨fun h ↦ le_antisymm (le_erealSupportFun ha z) h, fun h ↦ h.ge⟩

/-- For `0 ≤ ε`, every exposed atom is `ε`-exposed. -/
theorem exposedAtoms_subset_approxExposedAtoms {A : Set E} {z : E} {ε : ℝ} (hε : 0 ≤ ε) :
    exposedAtoms A z ⊆ approxExposedAtoms A z ε := fun a ha ↦
  ⟨ha.1, by simpa [ha.2] using add_le_add (le_refl (⟪a, z⟫_ℝ : EReal)) (EReal.coe_le_coe_iff.2 hε)⟩

/-- Monotonicity of `approxExposedAtoms` in `ε`. -/
@[gcongr] theorem approxExposedAtoms_mono {A : Set E} {z : E} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    approxExposedAtoms A z ε₁ ⊆ approxExposedAtoms A z ε₂ := fun a ha ↦
  ⟨ha.1, ha.2.trans (add_le_add (le_refl (⟪a, z⟫_ℝ : EReal)) (EReal.coe_le_coe_iff.2 hε))⟩

/-- Every nonempty compact set `A` has an exposed atom in any direction `z`. -/
theorem exposedAtoms_nonempty_of_isCompact {A : Set E} (hAc : IsCompact A) (hAne : A.Nonempty)
    (z : E) : (exposedAtoms A z).Nonempty := by
  have hcont : ContinuousOn (fun a : E ↦ ⟪a, z⟫_ℝ) A :=
    (continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨a, haA, hamax⟩ := hAc.exists_isMaxOn hAne hcont
  exact ⟨a, haA, le_antisymm (le_erealSupportFun haA z)
    (erealSupportFun_le_iff.2 fun b hb ↦ EReal.coe_le_coe_iff.2 (hamax hb))⟩

end ExposedAtoms

/-! ### 4. Minkowski Gauge, Atomic Gauge, Atomic Support, and Conjugate-Gauge Duality -/

section MinkowskiAndAtomicBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extended-real Minkowski gauge of `C : Set E`. -/
def minkowskiGaugeEReal (C : Set E) (x : E) : EReal :=
  sInf {t : EReal | ∃ r : ℝ, 0 ≤ r ∧ x ∈ r • C ∧ t = (r : EReal)}

/-- Definitional expansion of `Convex.minkowskiGaugeEReal`. -/
theorem minkowskiGaugeEReal_def (C : Set E) (x : E) :
    minkowskiGaugeEReal C x =
      sInf {t : EReal | ∃ r : ℝ, 0 ≤ r ∧ x ∈ r • C ∧ t = (r : EReal)} := rfl

/-- `minkowskiGaugeEReal C x` is everywhere nonnegative. -/
theorem minkowskiGaugeEReal_nonneg (C : Set E) (x : E) : 0 ≤ minkowskiGaugeEReal C x :=
  le_sInf fun _ ⟨_, hr, _, ht⟩ ↦ ht ▸ EReal.coe_nonneg.2 hr

/-- `minkowskiGaugeEReal C x` is never `⊥`. -/
@[simp] theorem minkowskiGaugeEReal_ne_bot (C : Set E) (x : E) : minkowskiGaugeEReal C x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (minkowskiGaugeEReal_nonneg C x)

/-- Upper bound on `minkowskiGaugeEReal C x` from `x ∈ r • C` (`0 ≤ r`). -/
theorem minkowskiGaugeEReal_le_of_mem_smul {C : Set E} {r : ℝ} (hr : 0 ≤ r) {x : E}
    (hx : x ∈ r • C) : minkowskiGaugeEReal C x ≤ (r : EReal) := sInf_le ⟨r, hr, hx, rfl⟩

/-- Every element of `C` has Minkowski gauge at most `1`. -/
theorem minkowskiGaugeEReal_le_one_of_mem {C : Set E} {x : E} (hx : x ∈ C) :
    minkowskiGaugeEReal C x ≤ 1 :=
  minkowskiGaugeEReal_le_of_mem_smul zero_le_one (by simpa using hx)

/-- If `C` is nonempty, `minkowskiGaugeEReal C 0 = 0`. -/
@[simp] theorem minkowskiGaugeEReal_zero {C : Set E} (hC : C.Nonempty) :
    minkowskiGaugeEReal C 0 = 0 :=
  le_antisymm
    (minkowskiGaugeEReal_le_of_mem_smul le_rfl (let ⟨c, hc⟩ := hC; ⟨c, hc, zero_smul ℝ c⟩))
    (minkowskiGaugeEReal_nonneg C 0)

private lemma minkowskiGaugeEReal_smul_le (C : Set E) {t : ℝ} (ht : 0 < t) (x : E) :
    minkowskiGaugeEReal C (t • x) ≤ (t : EReal) * minkowskiGaugeEReal C x := by
  conv_rhs => rw [minkowskiGaugeEReal_def]
  rw [coe_mul_sInf_of_pos ht]
  refine le_iInf₂ fun _ ⟨r, hr, hxr, hu⟩ ↦ hu ▸ (EReal.coe_mul t r).symm ▸
    minkowskiGaugeEReal_le_of_mem_smul (mul_nonneg ht.le hr)
      (by rw [mul_smul]; exact Set.smul_mem_smul_set hxr)

/-- Positive homogeneity of `minkowskiGaugeEReal C` for `0 < t`. -/
theorem minkowskiGaugeEReal_smul_of_pos (C : Set E) {t : ℝ} (ht : 0 < t) (x : E) :
    minkowskiGaugeEReal C (t • x) = (t : EReal) * minkowskiGaugeEReal C x := by
  refine le_antisymm (minkowskiGaugeEReal_smul_le C ht x) ?_
  rw [← EReal.coe_mul_le_coe_mul_iff (inv_pos.2 ht), coe_inv_mul_coe_mul ht]
  simpa only [inv_smul_smul₀ ht.ne'] using minkowskiGaugeEReal_smul_le C (inv_pos.2 ht) (t • x)

/-- Nonnegative homogeneity of `minkowskiGaugeEReal C` when `C` is nonempty. -/
theorem minkowskiGaugeEReal_smul_of_nonneg {C : Set E} (hC : C.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (x : E) : minkowskiGaugeEReal C (t • x) = (t : EReal) * minkowskiGaugeEReal C x := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp [minkowskiGaugeEReal_zero hC]
  · exact minkowskiGaugeEReal_smul_of_pos C ht_pos x

/-- Subadditivity of `minkowskiGaugeEReal C` when `C` is convex. -/
theorem minkowskiGaugeEReal_add_le {C : Set E} (hC : Convex ℝ C) (x y : E) :
    minkowskiGaugeEReal C (x + y) ≤ minkowskiGaugeEReal C x + minkowskiGaugeEReal C y := by
  refine sInf_ereal_add_le (minkowskiGaugeEReal_ne_bot C) (fun u ε hε hut v hvt ↦ ?_) x y
  have hlt1 : minkowskiGaugeEReal C u < (((minkowskiGaugeEReal C u).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hut (minkowskiGaugeEReal_ne_bot C u)]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)
  have hlt2 : minkowskiGaugeEReal C v < (((minkowskiGaugeEReal C v).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hvt (minkowskiGaugeEReal_ne_bot C v)]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)
  rw [minkowskiGaugeEReal_def] at hlt1 hlt2
  obtain ⟨_, ⟨r₁, hr₁0, hx₁, rfl⟩, hu⟩ := sInf_lt_iff.1 hlt1; obtain ⟨c₁, hc₁, hcx₁⟩ := hx₁
  obtain ⟨_, ⟨r₂, hr₂0, hy₂, rfl⟩, hv⟩ := sInf_lt_iff.1 hlt2; obtain ⟨c₂, hc₂, hcy₂⟩ := hy₂
  rw [EReal.coe_lt_coe_iff, ← minkowskiGaugeEReal_def] at hu hv
  have hmem : u + v ∈ (r₁ + r₂) • C := by
    rw [← hcx₁, ← hcy₂]
    rcases (add_nonneg hr₁0 hr₂0).eq_or_lt with h0 | hpos
    · have hr₁z : r₁ = 0 := by linarith
      have hr₂z : r₂ = 0 := by linarith
      subst hr₁z; subst hr₂z; exact ⟨c₁, hc₁, by simp⟩
    · refine ⟨(r₁ / (r₁ + r₂)) • c₁ + (r₂ / (r₁ + r₂)) • c₂, hC hc₁ hc₂ (by positivity)
        (by positivity) (by rw [← add_div, div_self hpos.ne']), ?_⟩
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
  exact (minkowskiGaugeEReal_le_of_mem_smul (add_nonneg hr₁0 hr₂0) hmem).trans
    (EReal.coe_le_coe_iff.2 (by linarith))

/-- Convexity of the real epigraph of `minkowskiGaugeEReal C` when `C` is convex. -/
theorem convex_epigraph_minkowskiGaugeEReal {C : Set E} (hC : Convex ℝ C) :
    Convex ℝ {p : E × ℝ | minkowskiGaugeEReal C p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  rcases ha.eq_or_lt with rfl | ha_pos; · simpa [show b = 1 by linarith] using hp₂
  rcases hb.eq_or_lt with rfl | hb_pos; · simpa [show a = 1 by linarith] using hp₁
  have h1 := mul_le_mul_of_nonneg_left hp₁ (EReal.coe_nonneg.2 ha_pos.le)
  have h2 := mul_le_mul_of_nonneg_left hp₂ (EReal.coe_nonneg.2 hb_pos.le)
  rw [← minkowskiGaugeEReal_smul_of_pos C ha_pos p₁.1, ← EReal.coe_mul] at h1
  rw [← minkowskiGaugeEReal_smul_of_pos C hb_pos p₂.1, ← EReal.coe_mul] at h2
  exact (minkowskiGaugeEReal_add_le hC _ _).trans
    ((add_le_add h1 h2).trans_eq (EReal.coe_add _ _).symm)

/-- The extended-real atomic gauge generated by `A : Set E`. -/
def atomicGauge (A : Set E) (x : E) : EReal :=
  sInf {t : EReal | ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧
    c.sum (fun a r ↦ r • (a : E)) = x ∧ t = ((c.sum (fun _ r ↦ r) : ℝ) : EReal)}

/-- Definitional expansion of `Convex.atomicGauge`. -/
theorem atomicGauge_def (A : Set E) (x : E) :
    atomicGauge A x = sInf {t : EReal | ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧
      c.sum (fun a r ↦ r • (a : E)) = x ∧ t = ((c.sum (fun _ r ↦ r) : ℝ) : EReal)} := rfl

/-- `atomicGauge A x` is everywhere nonnegative. -/
theorem atomicGauge_nonneg (A : Set E) (x : E) : 0 ≤ atomicGauge A x :=
  le_sInf fun _ ⟨c, hc, _, ht⟩ ↦
    ht ▸ EReal.coe_nonneg.2 (Finsupp.sum_nonneg (f := c) fun a _ ↦ hc a)

/-- `atomicGauge A x` is never `⊥`. -/
@[simp] theorem atomicGauge_ne_bot (A : Set E) (x : E) : atomicGauge A x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (atomicGauge_nonneg A x)

/-- Upper bound on `atomicGauge A x` from any nonnegative finitely supported decomposition. -/
theorem atomicGauge_le_of_finsupp {A : Set E} {x : E} {c : A →₀ ℝ} (hc : ∀ a, 0 ≤ c a)
    (hsum : c.sum (fun a r ↦ r • (a : E)) = x) :
    atomicGauge A x ≤ ((c.sum (fun _ r ↦ r) : ℝ) : EReal) := sInf_le ⟨c, hc, hsum, rfl⟩

/-- The atomic gauge at `0` is `0`. -/
@[simp] theorem atomicGauge_zero (A : Set E) : atomicGauge A 0 = 0 := by
  refine le_antisymm ?_ (atomicGauge_nonneg A 0)
  simpa using atomicGauge_le_of_finsupp (A := A) (x := 0) (c := 0) (fun _ ↦ le_rfl) (by simp)

/-- Every atom `a ∈ A` satisfies `atomicGauge A a ≤ 1`. -/
theorem atomicGauge_le_of_mem {A : Set E} {a : E} (ha : a ∈ A) : atomicGauge A a ≤ 1 := by
  classical
  simpa using atomicGauge_le_of_finsupp (A := A) (x := a) (c := Finsupp.single ⟨a, ha⟩ 1)
    (fun b ↦ by rw [Finsupp.single_apply]; split_ifs <;> linarith) (by simp)

private lemma atomicGauge_smul_le (A : Set E) {t : ℝ} (ht : 0 < t) (x : E) :
    atomicGauge A (t • x) ≤ (t : EReal) * atomicGauge A x := by
  conv_rhs => rw [atomicGauge_def]
  rw [coe_mul_sInf_of_pos ht]
  refine le_iInf₂ fun _ ⟨c, hc, hsum, hu⟩ ↦ hu ▸ (EReal.coe_mul t _).symm ▸ ?_
  have hev : (t • c).sum (fun a r ↦ r • (a : E)) = t • x := by
    rw [← atomicEval_apply, map_smul, atomicEval_apply, hsum]
  have hwt : (t • c).sum (fun _ r ↦ r) = t * c.sum (fun _ r ↦ r) := by
    rw [← atomicWeight_apply, map_smul, smul_eq_mul, atomicWeight_apply]
  exact hwt ▸ atomicGauge_le_of_finsupp (fun a ↦ mul_nonneg ht.le (hc a)) hev

/-- Nonnegative homogeneity of `atomicGauge A`. -/
theorem atomicGauge_smul_of_nonneg (A : Set E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    atomicGauge A (t • x) = (t : EReal) * atomicGauge A x := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp
  refine le_antisymm (atomicGauge_smul_le A ht_pos x) ?_
  rw [← EReal.coe_mul_le_coe_mul_iff (inv_pos.2 ht_pos), coe_inv_mul_coe_mul ht_pos]
  simpa only [inv_smul_smul₀ ht_pos.ne'] using atomicGauge_smul_le A (inv_pos.2 ht_pos) (t • x)

/-- Subadditivity of `atomicGauge A`. -/
theorem atomicGauge_add_le (A : Set E) (x y : E) :
    atomicGauge A (x + y) ≤ atomicGauge A x + atomicGauge A y := by
  refine sInf_ereal_add_le (atomicGauge_ne_bot A) (fun u ε hε hut v hvt ↦ ?_) x y
  have hlt1 : atomicGauge A u < (((atomicGauge A u).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hut (atomicGauge_ne_bot A u)]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)
  have hlt2 : atomicGauge A v < (((atomicGauge A v).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hvt (atomicGauge_ne_bot A v)]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)
  rw [atomicGauge_def] at hlt1 hlt2
  obtain ⟨_, ⟨c₁, hc₁, hsum₁, rfl⟩, hu⟩ := sInf_lt_iff.1 hlt1
  obtain ⟨_, ⟨c₂, hc₂, hsum₂, rfl⟩, hv⟩ := sInf_lt_iff.1 hlt2
  rw [EReal.coe_lt_coe_iff, ← atomicGauge_def] at hu hv
  have hsum_xy : (c₁ + c₂).sum (fun a r ↦ r • (a : E)) = u + v := by
    rw [← atomicEval_apply, map_add, atomicEval_apply, atomicEval_apply, hsum₁, hsum₂]
  have hsum_wt : (c₁ + c₂).sum (fun _ r ↦ r) = c₁.sum (fun _ r ↦ r) + c₂.sum (fun _ r ↦ r) := by
    rw [← atomicWeight_apply, map_add, atomicWeight_apply, atomicWeight_apply]
  exact (hsum_wt ▸ atomicGauge_le_of_finsupp (fun a ↦ add_nonneg (hc₁ a) (hc₂ a)) hsum_xy).trans
    (EReal.coe_le_coe_iff.2 (by linarith))

/-- Convexity of the real epigraph of `atomicGauge A`. -/
theorem convex_epigraph_atomicGauge (A : Set E) :
    Convex ℝ {p : E × ℝ | atomicGauge A p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have h1 := mul_le_mul_of_nonneg_left hp₁ (EReal.coe_nonneg.2 ha)
  have h2 := mul_le_mul_of_nonneg_left hp₂ (EReal.coe_nonneg.2 hb)
  rw [← atomicGauge_smul_of_nonneg A ha p₁.1, ← EReal.coe_mul] at h1
  rw [← atomicGauge_smul_of_nonneg A hb p₂.1, ← EReal.coe_mul] at h2
  exact (atomicGauge_add_le A _ _).trans ((add_le_add h1 h2).trans_eq (EReal.coe_add _ _).symm)

private lemma exists_finsupp_of_convex_comb {A : Set E} {ι : Type*} [Fintype ι] {r : ℝ}
    (hr : 0 ≤ r) {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {z : ι → E}
    (hz : ∀ i, z i ∈ A) :
    ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧ c.sum (fun a t ↦ t • (a : E)) = r • (∑ i, w i • z i) ∧
      c.sum (fun _ t ↦ t) = r := by
  classical
  refine ⟨∑ i : ι, Finsupp.single ⟨z i, hz i⟩ (r * w i), fun a ↦ ?_, ?_, ?_⟩
  · rw [finsupp_finset_sum_apply]; exact Finset.sum_nonneg fun i _ ↦ by
      rw [Finsupp.single_apply]; split_ifs <;> [exact mul_nonneg hr (hw₀ i); exact le_rfl]
  · rw [← atomicEval_apply, map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [atomicEval, Finsupp.linearCombination_single, smul_smul]
  · rw [← atomicWeight_apply, map_sum]; simp only [atomicWeight, Finsupp.linearCombination_single,
      smul_eq_mul, mul_one, ← Finset.mul_sum, hw₁, mul_one]

/-- When `A` is nonempty, `atomicGauge A x = minkowskiGaugeEReal (convexHull ℝ A) x`. -/
theorem atomicGauge_eq_minkowskiGaugeEReal_convexHull {A : Set E} (hA : A.Nonempty) (x : E) :
    atomicGauge A x = minkowskiGaugeEReal (convexHull ℝ A) x := by
  refine le_antisymm ?_ ?_
  · refine le_sInf fun _ ⟨r, hr, ⟨y, hy, hyx⟩, hu⟩ ↦ hu ▸ ?_
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hy_eq⟩ := mem_convexHull_iff_exists_fintype.1 hy
    obtain ⟨c, hc, hsum, hwt⟩ := exists_finsupp_of_convex_comb hr hw₀ hw₁ hz
    have hxy : r • y = x := hyx; rw [hy_eq, hxy] at hsum
    exact (atomicGauge_le_of_finsupp hc hsum).trans_eq (by rw [hwt])
  · refine le_sInf fun _ ⟨c, hc, hsum, hu⟩ ↦ hu ▸ ?_
    set R := c.sum (fun _ r ↦ r); have hR0 : 0 ≤ R := Finsupp.sum_nonneg fun a _ ↦ hc a
    rcases hR0.eq_or_lt with hR | hR_pos
    · have hcz : ∀ a ∈ c.support, c a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hc a).1 hR.symm
      have hx0 : x = 0 := by
        rw [← hsum]
        exact Finset.sum_eq_zero fun a ha ↦ by dsimp only; rw [hcz a ha, zero_smul]
      rw [hx0, minkowskiGaugeEReal_zero hA.convexHull, ← hR, EReal.coe_zero]
    · have hmem : R⁻¹ • x ∈ convexHull ℝ A := by
        have hdiv : ∑ a ∈ c.support, c a / R = 1 := by
          rw [← Finset.sum_div]; exact div_self hR_pos.ne'
        have hx' : R⁻¹ • x = c.support.centerMass (fun a ↦ c a / R) Subtype.val := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hdiv, ← hsum]
          simp only [Finsupp.sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul, div_eq_inv_mul]
        rw [hx']
        exact c.support.centerMass_mem_convexHull (fun a _ ↦ div_nonneg (hc a) hR_pos.le)
          (hdiv.symm ▸ zero_lt_one) (fun a _ ↦ a.property)
      exact minkowskiGaugeEReal_le_of_mem_smul hR0 ⟨R⁻¹ • x, hmem, smul_inv_smul₀ hR_pos.ne' x⟩

/-- The atomic cardinality `atomicCard A x : ℕ∞`, the minimum support size over nonnegative
finitely supported decompositions of `x` in `A`. -/
def atomicCard (A : Set E) (x : E) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧
    c.sum (fun a r ↦ r • (a : E)) = x ∧ n = (c.support.card : ℕ∞)}

/-- Definitional expansion of `Convex.atomicCard`. -/
theorem atomicCard_def (A : Set E) (x : E) :
    atomicCard A x = sInf {n : ℕ∞ | ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧
      c.sum (fun a r ↦ r • (a : E)) = x ∧ n = (c.support.card : ℕ∞)} := rfl

/-- The atomic cardinality of `0` is `0`. -/
@[simp] theorem atomicCard_zero (A : Set E) : atomicCard A 0 = 0 :=
  le_antisymm (sInf_le ⟨0, fun _ ↦ le_rfl, by simp, by simp⟩) bot_le

private lemma mem_cone_of_finsupp {A : Set E} (hA : A.Nonempty) {c : A →₀ ℝ} (hc : ∀ a, 0 ≤ c a) :
    c.sum (fun a r ↦ r • (a : E)) ∈ cone A := by
  set R := c.sum (fun _ r ↦ r); have hR0 : 0 ≤ R := Finsupp.sum_nonneg fun a _ ↦ hc a
  rcases hR0.eq_or_lt with hR | hR_pos
  · have hcz : ∀ a ∈ c.support, c a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hc a).1 hR.symm
    have h0 : c.sum (fun a r ↦ r • (a : E)) = 0 := Finset.sum_eq_zero fun a ha ↦
      show c a • (a : E) = 0 by rw [hcz a ha, zero_smul]
    rw [h0, cone_def]; exact subset_convexHull ℝ (ray A) (zero_mem_ray_of_nonempty hA)
  · have hsum1 : ∑ a ∈ c.support, c a / R = 1 := by
      rw [← Finset.sum_div]; exact div_self hR_pos.ne'
    have hcomb : c.sum (fun a r ↦ r • (a : E)) =
        c.support.centerMass (fun a ↦ c a / R) (fun a ↦ R • (a : E)) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
      exact Finset.sum_congr rfl fun a _ ↦ show c a • (a : E) = (c a / R) • (R • (a : E)) by
        rw [smul_smul, div_mul_cancel₀ _ hR_pos.ne']
    rw [cone_def, hcomb]; exact c.support.centerMass_mem_convexHull
      (fun a _ ↦ div_nonneg (hc a) hR_pos.le) (hsum1.symm ▸ zero_lt_one)
      (fun a _ ↦ ⟨R, hR0, a.val, a.property, rfl⟩)

private lemma exists_finsupp_of_mem_cone {A : Set E} {x : E} (hx : x ∈ cone A) :
    ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧ c.sum (fun a r ↦ r • (a : E)) = x := by
  rw [cone_def] at hx
  obtain ⟨ι, _, w, y, hw₀, _, hy, hy_eq⟩ := mem_convexHull_iff_exists_fintype.1 hx
  choose t ht a ha hya using hy; classical
  refine ⟨∑ i : ι, Finsupp.single ⟨a i, ha i⟩ (w i * t i), fun b ↦ ?_, ?_⟩
  · rw [finsupp_finset_sum_apply]; exact Finset.sum_nonneg fun i _ ↦ by
      rw [Finsupp.single_apply]; split_ifs <;> [exact mul_nonneg (hw₀ i) (ht i); exact le_rfl]
  · rw [← atomicEval_apply, map_sum, ← hy_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [atomicEval, Finsupp.linearCombination_single, hya i, smul_smul]

/-- For nonempty `A`, `atomicGauge A x ≠ ⊤` if and only if `x ∈ cone A`. -/
theorem atomicGauge_ne_top_iff_mem_cone {A : Set E} (hA : A.Nonempty) (x : E) :
    atomicGauge A x ≠ ⊤ ↔ x ∈ cone A := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨_, ⟨c, hc, hsum, rfl⟩, -⟩ := sInf_lt_iff.1 (lt_top_iff_ne_top.2 hx)
    exact hsum ▸ mem_cone_of_finsupp hA hc
  · obtain ⟨c, hc, hsum⟩ := exists_finsupp_of_mem_cone hx
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (atomicGauge_le_of_finsupp hc hsum)

/-- For nonempty `A`, `atomicCard A x ≠ ⊤` if and only if `x ∈ cone A`. -/
theorem atomicCard_ne_top_iff_mem_cone {A : Set E} (hA : A.Nonempty) (x : E) :
    atomicCard A x ≠ ⊤ ↔ x ∈ cone A := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨_, ⟨c, hc, hsum, rfl⟩, -⟩ := sInf_lt_iff.1 (lt_top_iff_ne_top.2 hx)
    exact hsum ▸ mem_cone_of_finsupp hA hc
  · obtain ⟨c, hc, hsum⟩ := exists_finsupp_of_mem_cone hx
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top c.support.card) (sInf_le ⟨c, hc, hsum, rfl⟩)

/-- A finite subset `S ⊆ A` is an *atomic support* for `x` with respect to `A` if there exists a
nonnegative decomposition `c : A →₀ ℝ` with support `S` attaining `atomicGauge A x`. -/
def IsAtomicSupport (A : Set E) (x : E) (S : Set E) : Prop :=
  S ⊆ A ∧ S.Finite ∧ ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧ (∀ a : A, (a : E) ∈ S ↔ 0 < c a) ∧
    c.sum (fun a r ↦ r • (a : E)) = x ∧ ((c.sum (fun _ r ↦ r) : ℝ) : EReal) = atomicGauge A x

/-- Definitional expansion of `Convex.IsAtomicSupport`. -/
theorem isAtomicSupport_def (A : Set E) (x : E) (S : Set E) :
    IsAtomicSupport A x S ↔
      S ⊆ A ∧ S.Finite ∧ ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧ (∀ a : A, (a : E) ∈ S ↔ 0 < c a) ∧
        c.sum (fun a r ↦ r • (a : E)) = x ∧ ((c.sum (fun _ r ↦ r) : ℝ) : EReal) = atomicGauge A x :=
  Iff.rfl

/-- Simp characterization of `Convex.IsAtomicSupport`. -/
@[simp, grind =] theorem isAtomicSupport_iff {A : Set E} {x : E} {S : Set E} :
    IsAtomicSupport A x S ↔
      S ⊆ A ∧ S.Finite ∧ ∃ c : A →₀ ℝ, (∀ a, 0 ≤ c a) ∧ (∀ a : A, (a : E) ∈ S ↔ 0 < c a) ∧
        c.sum (fun a r ↦ r • (a : E)) = x ∧ ((c.sum (fun _ r ↦ r) : ℝ) : EReal) = atomicGauge A x :=
  Iff.rfl

/-- Every atomic support `S` of `x` satisfies `atomicCard A x ≤ S.encard`. -/
theorem IsAtomicSupport.encard_ge_atomicCard {A : Set E} {x : E} {S : Set E}
    (hS : IsAtomicSupport A x S) : atomicCard A x ≤ S.encard := by
  classical
  obtain ⟨hSA, _, c, hc, hsupp, hsum, _⟩ := hS
  have himg : (c.support.image Subtype.val : Set E) = S := by
    ext y; simp only [Finset.mem_coe, Finset.mem_image, Finsupp.mem_support_iff]
    refine ⟨?_, fun hy ↦ ⟨⟨y, hSA hy⟩, ((hsupp ⟨y, hSA hy⟩).1 hy).ne', rfl⟩⟩
    rintro ⟨a, ha, rfl⟩; exact (hsupp a).2 ((hc a).lt_of_ne' ha)
  rw [← himg, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injective c.support Subtype.val_injective]
  exact sInf_le ⟨c, hc, hsum, rfl⟩

end MinkowskiAndAtomicBasic

section NormedAtomicAndCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `∀ a ∈ A, ‖a‖ ≤ R` and `atomicGauge A x ≠ ⊤`, `‖x‖ ≤ R * (atomicGauge A x).toReal`. -/
theorem norm_le_mul_toReal_atomicGauge {A : Set E} {R : ℝ} (hR : ∀ a ∈ A, ‖a‖ ≤ R)
    {x : E} (hx : atomicGauge A x ≠ ⊤) : ‖x‖ ≤ R * (atomicGauge A x).toReal := by
  have hbot := atomicGauge_ne_bot A x
  rw [← EReal.coe_le_coe_iff, EReal.coe_mul, EReal.coe_toReal hx hbot]
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have hx0 : x = 0 := by
      by_contra hne; refine hx (top_le_iff.1 (le_sInf fun _ ⟨_, _, hsum, _⟩ ↦ ?_))
      exfalso; apply hne; rw [← hsum]; exact Finset.sum_eq_zero fun a _ ↦ False.elim a.property
    simp [hx0]
  have hR0 : 0 ≤ R := (norm_nonneg a₀).trans (hR a₀ ha₀)
  rcases hR0.eq_or_lt with rfl | hR_pos
  · have hA0 : ∀ a ∈ A, a = 0 := fun a ha ↦ norm_le_zero_iff.1 (hR a ha)
    have hx0 : x = 0 := by
      obtain ⟨_, ⟨c, _, hsum, rfl⟩, -⟩ := sInf_lt_iff.1 (lt_top_iff_ne_top.2 hx)
      rw [← hsum]; exact Finset.sum_eq_zero fun a _ ↦
        show c a • (a : E) = 0 by rw [hA0 a.val a.property, smul_zero]
    simp [hx0]
  rw [atomicGauge_def, coe_mul_sInf_of_pos hR_pos]
  refine le_iInf₂ fun _ ⟨c, hc, hsum, hu⟩ ↦ hu ▸ (EReal.coe_mul R _).symm ▸ ?_
  rw [EReal.coe_le_coe_iff, ← hsum]
  calc ‖c.sum fun a r ↦ r • (a : E)‖
      ≤ ∑ a ∈ c.support, ‖c a • (a : E)‖ := norm_sum_le c.support _
    _ = ∑ a ∈ c.support, c a * ‖(a : E)‖ := Finset.sum_congr rfl fun a _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hc a)]
    _ ≤ ∑ a ∈ c.support, c a * R := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (hR a.val a.property) (hc a)
    _ = R * c.sum fun _ r ↦ r := by rw [← Finset.sum_mul, mul_comm]; rfl

/-- When `0 < R` and `∀ a ∈ A, ‖a‖ ≤ R`, `(‖x‖ : EReal) ≤ (R : EReal) * atomicGauge A x`. -/
theorem norm_le_bound_mul_atomicGauge {A : Set E} {R : ℝ} (hR_pos : 0 < R)
    (hR : ∀ a ∈ A, ‖a‖ ≤ R) (x : E) : (‖x‖ : EReal) ≤ (R : EReal) * atomicGauge A x := by
  rcases eq_or_ne (atomicGauge A x) ⊤ with hxt | hxt
  · rw [hxt, EReal.coe_mul_top_of_pos hR_pos]; exact le_top
  · rw [← EReal.coe_toReal hxt (atomicGauge_ne_bot A x), ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact norm_le_mul_toReal_atomicGauge hR hxt

/-- For closed convex `C` containing `0` and `0 < r`,
`minkowskiGaugeEReal C x ≤ (r : EReal) ↔ x ∈ r • C`. -/
theorem minkowskiGaugeEReal_le_coe_iff_mem_smul_of_isClosed {C : Set E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (h0 : (0 : E) ∈ C) {r : ℝ} (hr : 0 < r) (x : E) :
    minkowskiGaugeEReal C x ≤ (r : EReal) ↔ x ∈ r • C := by
  refine ⟨fun hle ↦ ?_, minkowskiGaugeEReal_le_of_mem_smul hr.le⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have hmem (n : ℕ) : (r + 1 / (n + 1 : ℝ))⁻¹ • x ∈ C := by
    set s : ℝ := r + 1 / (n + 1 : ℝ); have hs : 0 < s := by positivity
    have hlt : minkowskiGaugeEReal C x < (s : EReal) := hle.trans_lt (EReal.coe_lt_coe_iff.2
      (by dsimp only [s]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]))
    obtain ⟨_, ⟨rₙ, hrₙ0, ⟨c, hcC, hcx⟩, rfl⟩, hu⟩ := sInf_lt_iff.1 hlt
    rw [EReal.coe_lt_coe_iff] at hu
    have hcomb := hC_conv hcC h0 (div_nonneg hrₙ0 hs.le)
      (sub_nonneg.2 ((div_le_one hs).2 hu.le)) (by ring)
    simpa [← hcx, smul_smul, div_eq_inv_mul, mul_comm s⁻¹ rₙ] using hcomb
  have htend : Tendsto (fun n : ℕ ↦ (r + 1 / (n + 1 : ℝ))⁻¹ • x) atTop (𝓝 (r⁻¹ • x)) := by
    have hadd : Tendsto (fun n : ℕ ↦ r + 1 / (n + 1 : ℝ)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hadd; exact (hadd.inv₀ hr.ne').smul tendsto_const_nhds
  exact hC_closed.mem_of_tendsto htend (Eventually.of_forall hmem)

/-- Lower semicontinuity of `minkowskiGaugeEReal C` for closed convex `C` containing `0`. -/
theorem lowerSemicontinuous_minkowskiGaugeEReal {C : Set E} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (h0 : (0 : E) ∈ C) : LowerSemicontinuous (minkowskiGaugeEReal C) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro t
  rcases eq_or_ne t ⊤ with rfl | ht_top; · simp [isClosed_univ]
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · have hemp : minkowskiGaugeEReal C ⁻¹' Iic ⊥ = ∅ := by ext x; simp
    rw [hemp]; exact isClosed_empty
  lift t to ℝ using ⟨ht_top, ht_bot⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hemp : minkowskiGaugeEReal C ⁻¹' Iic (t : EReal) = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact (EReal.coe_lt_coe_iff.2 ht).trans_le (minkowskiGaugeEReal_nonneg C x)
    rw [hemp]; exact isClosed_empty
  · have heq : minkowskiGaugeEReal C ⁻¹' Iic ((0 : ℝ) : EReal) =
        ⋂ n : ℕ, (1 / (n + 1 : ℝ)) • C := by
      ext x; simp only [mem_preimage, mem_Iic, EReal.coe_zero, mem_iInter]
      refine ⟨fun hx n ↦ ?_, fun hx ↦ EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_⟩
      · have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        exact (minkowskiGaugeEReal_le_coe_iff_mem_smul_of_isClosed hC_closed hC_conv h0 hpos x).1
          (hx.trans (EReal.coe_nonneg.2 hpos.le))
      · rw [EReal.coe_pos] at hz; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz
        exact (minkowskiGaugeEReal_le_of_mem_smul (by positivity) (hx n)).trans
          (EReal.coe_le_coe_iff.2 hn.le)
    rw [heq]; refine isClosed_iInter fun n ↦ ?_
    have hinv : ((1 / (n + 1 : ℝ)) • C) = (fun x : E ↦ (n + 1 : ℝ) • x) ⁻¹' C := by
      ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by positivity)]; simp [one_div]
    rw [hinv]; exact hC_closed.preimage (continuous_const_smul _)
  · have heq : minkowskiGaugeEReal C ⁻¹' Iic (t : EReal) = (fun x : E ↦ t⁻¹ • x) ⁻¹' C := by
      ext x; rw [mem_preimage, mem_Iic, minkowskiGaugeEReal_le_coe_iff_mem_smul_of_isClosed
        hC_closed hC_conv h0 ht x, Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_preimage]
    rw [heq]; exact hC_closed.preimage (continuous_const_smul _)

section FiniteDimCompactness

variable [FiniteDimensional ℝ E]

/-- For compact `A` with `0 ∈ convexHull ℝ A` in finite dimension and `0 ≤ τ`, the sublevel set
`{x | atomicGauge A x ≤ (τ : EReal)}` equals `τ • convexHull ℝ A`. -/
theorem sublevel_atomicGauge_eq_smul_convexHull {A : Set E} (hAc : IsCompact A)
    (h0 : (0 : E) ∈ convexHull ℝ A) {τ : ℝ} (hτ : 0 ≤ τ) :
    {x : E | atomicGauge A x ≤ (τ : EReal)} = τ • convexHull ℝ A := by
  have hAne : A.Nonempty := convexHull_nonempty_iff.1 ⟨0, h0⟩
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · rw [Set.zero_smul_set hAne.convexHull, ← Set.singleton_zero]
    ext x; simp only [mem_ofPred_eq, EReal.coe_zero, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hAc.isBounded
    have hx_top : atomicGauge A x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hx
    have h0_eq : atomicGauge A x = 0 := le_antisymm hx (atomicGauge_nonneg A x)
    exact norm_le_zero_iff.1 (by simpa [h0_eq] using norm_le_mul_toReal_atomicGauge hR hx_top)
  · ext x; rw [mem_ofPred_eq, atomicGauge_eq_minkowskiGaugeEReal_convexHull hAne x]
    exact minkowskiGaugeEReal_le_coe_iff_mem_smul_of_isClosed hAc.convexHull.isClosed
      (convex_convexHull ℝ A) h0 hτ_pos x

/-- In finite dimension, for compact `A` with `0 ∈ convexHull ℝ A`, every sublevel set
`{x | atomicGauge A x ≤ (τ : EReal)}` is compact. -/
theorem isCompact_sublevel_atomicGauge {A : Set E} (hAc : IsCompact A)
    (h0 : (0 : E) ∈ convexHull ℝ A) (τ : ℝ) :
    IsCompact {x : E | atomicGauge A x ≤ (τ : EReal)} := by
  rcases lt_or_ge τ 0 with hτ | hτ
  · have hemp : {x : E | atomicGauge A x ≤ (τ : EReal)} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact (EReal.coe_lt_coe_iff.2 hτ).trans_le (atomicGauge_nonneg A x)
    rw [hemp]; exact isCompact_empty
  · rw [sublevel_atomicGauge_eq_smul_convexHull hAc h0 hτ]; exact hAc.convexHull.smul τ

/-- Carathéodory + compactness attainment: in finite dimension, for compact `A` and `x ∈ cone A`,
there exists a finite atomic support `S ⊆ A` with `S.encard ≤ Module.finrank ℝ E + 1`. -/
theorem exists_isAtomicSupport_card_le_of_mem_cone {A : Set E} (hAc : IsCompact A) {x : E}
    (hx : x ∈ cone A) :
    ∃ S : Set E, IsAtomicSupport A x S ∧ S.encard ≤ (Module.finrank ℝ E + 1 : ℕ∞) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨∅, ⟨empty_subset A, finite_empty, 0, fun _ ↦ le_rfl,
      fun _ ↦ by simp, by simp, by simp⟩, by simp⟩
  have hAne : A.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; subst hemp
    have hray : ray (∅ : Set E) = ∅ := by ext; simp
    rw [cone_def, hray, convexHull_empty] at hx; exact hx
  have hx_top : atomicGauge A x ≠ ⊤ := (atomicGauge_ne_top_iff_mem_cone hAne x).2 hx
  set r₀ : ℝ := (atomicGauge A x).toReal
  have hr₀_eq : atomicGauge A x = (r₀ : EReal) :=
    (EReal.coe_toReal hx_top (atomicGauge_ne_bot A x)).symm
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hAc.isBounded
  have hr₀_pos : 0 < r₀ := by
    have hnorm := norm_le_mul_toReal_atomicGauge hR hx_top
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hR_pos : 0 < R := by
      by_contra hle; push Not at hle
      have hmul : R * r₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (EReal.toReal_nonneg (atomicGauge_nonneg A x))
      linarith
    nlinarith
  have hx_mem_hull : x ∈ r₀ • convexHull ℝ A := by
    have hseq : ∀ n : ℕ, ∃ y : E, y ∈ convexHull ℝ A ∧ ∃ r : ℝ,
        r₀ ≤ r ∧ r < r₀ + 1 / (n + 1 : ℝ) ∧ x = r • y := fun n ↦ by
      have hlt : minkowskiGaugeEReal (convexHull ℝ A) x <
          ((r₀ + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
        rw [← atomicGauge_eq_minkowskiGaugeEReal_convexHull hAne x, hr₀_eq, EReal.coe_lt_coe_iff]
        linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
      rw [minkowskiGaugeEReal_def] at hlt
      obtain ⟨_, ⟨r, hr0, ⟨y, hy, hyx⟩, rfl⟩, hu⟩ := sInf_lt_iff.1 hlt
      rw [EReal.coe_lt_coe_iff] at hu
      have hle : r₀ ≤ r := by
        rw [← EReal.coe_le_coe_iff, ← hr₀_eq, atomicGauge_eq_minkowskiGaugeEReal_convexHull hAne x]
        exact minkowskiGaugeEReal_le_of_mem_smul hr0 ⟨y, hy, hyx⟩
      exact ⟨y, hy, r, hle, hu, hyx.symm⟩
    choose y hy r hr_ge hr_lt hyx using hseq
    obtain ⟨y₀, hy₀, φ, hφ_mono, hφ_tend⟩ := hAc.convexHull.isSeqCompact (fun n ↦ hy n)
    have hadd : Tendsto (fun k : ℕ ↦ r₀ + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 r₀) := by
      simpa [add_zero] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    have hr_tend : Tendsto (fun k ↦ r (φ k)) atTop (𝓝 r₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun k ↦ hr_ge (φ k)) (fun k ↦ (hr_lt (φ k)).le)
    exact ⟨y₀, hy₀, (tendsto_nhds_unique (tendsto_const_nhds.congr (fun k ↦ hyx (φ k)))
      (hr_tend.smul hφ_tend)).symm⟩
  obtain ⟨y, hy, hyx⟩ := hx_mem_hull
  obtain ⟨ι, _, z, w, hzs, hz_ind, hw₀, hw₁, hy_eq⟩ := eq_pos_convex_span_of_mem_convexHull hy
  classical
  let c : A →₀ ℝ := ∑ i : ι, Finsupp.single ⟨z i, hzs (mem_range_self i)⟩ (r₀ * w i)
  have hc_nonneg : ∀ a, 0 ≤ c a := fun a ↦ by
    rw [finsupp_finset_sum_apply]; exact Finset.sum_nonneg fun i _ ↦ by
      rw [Finsupp.single_apply]
      split_ifs <;> [exact mul_nonneg hr₀_pos.le (hw₀ i).le; exact le_rfl]
  have hcz : ∀ i : ι, c ⟨z i, hzs (mem_range_self i)⟩ = r₀ * w i := fun i ↦ by
    rw [finsupp_finset_sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [Finsupp.single_apply, ite_eq_right]
      exact fun heq ↦ absurd (hz_ind.injective (congrArg Subtype.val heq)) hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsupp : ∀ a : A, (a : E) ∈ Set.range z ↔ 0 < c a := fun a ↦ by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hpos ↦ ?_⟩
    · rw [show a = ⟨z i, hzs (mem_range_self i)⟩ from Subtype.ext hi.symm, hcz i]
      exact mul_pos hr₀_pos (hw₀ i)
    · by_contra hnot
      have hc0 : c a = 0 := by
        rw [finsupp_finset_sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Finsupp.single_apply, ite_eq_right]
          exact fun heq ↦ absurd ⟨i, (congrArg Subtype.val heq).symm⟩ hnot
      exact hpos.ne' hc0
  have hsum_x : c.sum (fun a t ↦ t • (a : E)) = x := by
    rw [← atomicEval_apply]
    simp only [c, map_sum, atomicEval, Finsupp.linearCombination_single]
    dsimp only at hyx
    rw [← hyx, ← hy_eq, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  have hgauge : ((c.sum (fun _ t ↦ t) : ℝ) : EReal) = atomicGauge A x := by
    rw [← atomicWeight_apply]
    simp only [c, map_sum, atomicWeight, Finsupp.linearCombination_single,
      smul_eq_mul, mul_one, ← Finset.mul_sum, hw₁, mul_one, hr₀_eq]
  have hcard : (Set.range z).encard ≤ (Module.finrank ℝ E + 1 : ℕ∞) := by
    rw [hz_ind.injective.encard_range, ENat.card_eq_coe_fintype_card]
    exact_mod_cast
      hz_ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact ⟨Set.range z, ⟨hzs, Set.finite_range z, c, hc_nonneg, hsupp, hsum_x, hgauge⟩, hcard⟩

/-- Attainment of an atomic support for every `x ∈ cone A` when `A` is compact in finite
dimension. -/
theorem exists_isAtomicSupport_of_mem_cone {A : Set E} (hAc : IsCompact A) {x : E}
    (hx : x ∈ cone A) : ∃ S : Set E, IsAtomicSupport A x S :=
  let ⟨S, hS, _⟩ := exists_isAtomicSupport_card_le_of_mem_cone hAc hx; ⟨S, hS⟩

end FiniteDimCompactness

end NormedAtomicAndCompactness

/-! ### Conjugate-Gauge Duality -/

section ConjugateGaugeDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma fenchelConjugate_minkowskiGaugeEReal_of_nonempty {C : Set E} (hC : C.Nonempty) :
    TauCeti.fenchelConjugate (innerₗ E) (minkowskiGaugeEReal C) =
      TauCeti.erealIndicator (realPolar C) := by
  ext z; rw [TauCeti.fenchelConjugate_apply]
  by_cases hz : z ∈ realPolar C
  · rw [TauCeti.erealIndicator_of_mem hz]
    refine le_antisymm (iSup_le fun x ↦ ?_)
      (le_iSup_of_le 0 (by simp [minkowskiGaugeEReal_zero hC]))
    have hle : (⟪x, z⟫_ℝ : EReal) ≤ minkowskiGaugeEReal C x :=
      le_sInf fun _ ⟨r, hr, ⟨c, hc, hcx⟩, hu⟩ ↦ hu ▸ hcx ▸ by
        rw [real_inner_smul_left, EReal.coe_le_coe_iff]; exact mul_le_of_le_one_right hr (hz c hc)
    rw [innerₗ_apply_apply]; exact EReal.sub_nonpos.2 hle
  · rw [TauCeti.erealIndicator_of_notMem hz, EReal.eq_top_iff_forall_lt]; intro M
    rw [mem_realPolar_iff] at hz; push Not at hz; obtain ⟨c, hcC, hcz⟩ := hz
    have hden : 0 < ⟪c, z⟫_ℝ - 1 := sub_pos.2 hcz
    set t : ℝ := (max M 0 + 1) / (⟪c, z⟫_ℝ - 1)
    have hgauge : minkowskiGaugeEReal C (t • c) ≤ (t : EReal) :=
      minkowskiGaugeEReal_le_of_mem_smul (div_pos (by positivity) hden).le ⟨c, hcC, rfl⟩
    have hmul : t * (⟪c, z⟫_ℝ - 1) = max M 0 + 1 := div_mul_cancel₀ _ hden.ne'
    have hlt : ((M : ℝ) : EReal) <
        (innerₗ E (t • c) z : EReal) - minkowskiGaugeEReal C (t • c) := by
      refine lt_of_lt_of_le ?_ (EReal.sub_le_sub (le_refl (innerₗ E (t • c) z : EReal)) hgauge)
      rw [innerₗ_apply_apply, real_inner_smul_left, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      linarith [le_max_left M 0]
    exact lt_of_lt_of_le hlt
      (le_iSup (fun x ↦ (innerₗ E x z : EReal) - minkowskiGaugeEReal C x) (t • c))

/-- **Conjugate of the Minkowski gauge**: for any set `C` containing `0`, the Legendre–Fenchel
conjugate of `minkowskiGaugeEReal C` is `TauCeti.erealIndicator (realPolar C)`. -/
theorem fenchelConjugate_minkowskiGaugeEReal_eq_erealIndicator_realPolar {C : Set E}
    (h0 : (0 : E) ∈ C) :
    TauCeti.fenchelConjugate (innerₗ E) (minkowskiGaugeEReal C) =
      TauCeti.erealIndicator (realPolar C) :=
  fenchelConjugate_minkowskiGaugeEReal_of_nonempty ⟨0, h0⟩

/-- The Legendre–Fenchel conjugate of `erealSupportFun C` equals `TauCeti.erealIndicator C` for
every closed convex set `C` in a real Hilbert space. -/
theorem fenchelConjugate_erealSupportFun_eq_erealIndicator_of_isClosed_convex [CompleteSpace E]
    {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    TauCeti.fenchelConjugate (innerₗ E) (erealSupportFun C) = TauCeti.erealIndicator C := by
  rw [show erealSupportFun C =
      TauCeti.fenchelConjugate (innerₗ E) (TauCeti.erealIndicator C) from rfl]
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (TauCeti.convex_epigraph_erealIndicator_iff.2 hC_conv)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hC_closed) (TauCeti.erealIndicator_ne_bot C)

/-- **Conjugate-gauge duality**: on a real Hilbert space, for any closed
convex set `C` containing `0`, `minkowskiGaugeEReal C = erealSupportFun (realPolar C)`. -/
theorem minkowskiGaugeEReal_eq_erealSupportFun_realPolar [CompleteSpace E] {C : Set E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (h0 : (0 : E) ∈ C) :
    minkowskiGaugeEReal C = erealSupportFun (realPolar C) := by
  have hbi := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_minkowskiGaugeEReal hC_conv)
    (lowerSemicontinuous_minkowskiGaugeEReal hC_closed hC_conv h0) (minkowskiGaugeEReal_ne_bot C)
  rw [fenchelConjugate_minkowskiGaugeEReal_eq_erealIndicator_realPolar h0] at hbi; exact hbi.symm

/-- The Legendre–Fenchel conjugate of `atomicGauge A` equals
`TauCeti.erealIndicator (realPolar A)`. -/
theorem fenchelConjugate_atomicGauge_eq_erealIndicator (A : Set E) :
    TauCeti.fenchelConjugate (innerₗ E) (atomicGauge A) = TauCeti.erealIndicator (realPolar A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · ext z; rw [TauCeti.fenchelConjugate_apply, TauCeti.erealIndicator_of_mem (by simp)]
    refine le_antisymm (iSup_le fun x ↦ ?_) (le_iSup_of_le 0 (by simp))
    rcases eq_or_ne x 0 with rfl | hx; · simp
    have htop : atomicGauge (∅ : Set E) x = ⊤ :=
      top_le_iff.1 <| le_sInf fun _ ⟨_, _, hsum, _⟩ ↦ by
        exfalso; apply hx; rw [← hsum]; exact Finset.sum_eq_zero fun a _ ↦ False.elim a.property
    rw [htop, EReal.sub_top]; exact bot_le
  · rw [funext (atomicGauge_eq_minkowskiGaugeEReal_convexHull hA),
      fenchelConjugate_minkowskiGaugeEReal_of_nonempty hA.convexHull, realPolar_convexHull]

/-- For `0 < r`, `r • realPolar A = {z : E | erealSupportFun A z ≤ (r : EReal)}`. -/
theorem smul_realPolar_eq_setOf_erealSupportFun_le (A : Set E) {r : ℝ} (hr : 0 < r) :
    r • realPolar A = {z : E | erealSupportFun A z ≤ (r : EReal)} := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_realPolar_iff_erealSupportFun_le_one,
    mem_ofPred_eq, erealSupportFun_smul_right_of_pos A (inv_pos.2 hr) z, ← EReal.coe_one,
    ← EReal.coe_mul_le_coe_mul_iff hr, coe_mul_coe_inv_mul hr, ← EReal.coe_mul, mul_one]

/-- The Legendre–Fenchel conjugate of `x ↦ (lam : EReal) * atomicGauge A x` for `0 < lam` is
`TauCeti.erealIndicator (lam • realPolar A)`. -/
theorem fenchelConjugate_smul_atomicGauge (A : Set E) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (lam : EReal) * atomicGauge A x) =
      TauCeti.erealIndicator (lam • realPolar A) := by
  ext z
  have hterm (x : E) : (innerₗ E x z : EReal) - (lam : EReal) * atomicGauge A x =
      (lam : EReal) * ((innerₗ E x (lam⁻¹ • z) : EReal) - atomicGauge A x) := by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right]
    induction h : atomicGauge A x with
    | bot => exact absurd h (atomicGauge_ne_bot A x)
    | top => simp [EReal.coe_mul_top_of_pos hlam, EReal.coe_mul_bot_of_pos hlam]
    | coe s => rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul]; congr 1
               field_simp [hlam.ne']
  rw [TauCeti.fenchelConjugate_apply]; simp_rw [hterm]
  rw [← coe_mul_iSup_of_pos hlam, ← TauCeti.fenchelConjugate_apply,
    fenchelConjugate_atomicGauge_eq_erealIndicator A]
  by_cases hz : lam⁻¹ • z ∈ realPolar A
  · have hz' : z ∈ lam • realPolar A :=
      (Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne' (realPolar A) z).2 hz
    rw [TauCeti.erealIndicator_of_mem hz, TauCeti.erealIndicator_of_mem hz', mul_zero]
  · have hz' : z ∉ lam • realPolar A := fun h ↦
      hz ((Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne' (realPolar A) z).1 h)
    rw [TauCeti.erealIndicator_of_notMem hz, TauCeti.erealIndicator_of_notMem hz',
      EReal.coe_mul_top_of_pos hlam]

/-- For bounded `A` with `0 ∈ convexHull ℝ A` and `0 ≤ τ`, the conjugate of the indicator of
`{x | atomicGauge A x ≤ (τ : EReal)}` is `z ↦ (τ : EReal) * erealSupportFun A z`. -/
theorem fenchelConjugate_erealIndicator_sublevel_atomicGauge {A : Set E} (hAbd : IsBounded A)
    (h0 : (0 : E) ∈ convexHull ℝ A) {τ : ℝ} (hτ : 0 ≤ τ) :
    TauCeti.fenchelConjugate (innerₗ E)
        (TauCeti.erealIndicator {x : E | atomicGauge A x ≤ (τ : EReal)}) =
      fun z ↦ (τ : EReal) * erealSupportFun A z := by
  ext z
  change erealSupportFun {x : E | atomicGauge A x ≤ (τ : EReal)} z =
    (τ : EReal) * erealSupportFun A z
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hAbd
    have hsub0 : {x : E | atomicGauge A x ≤ ((0 : ℝ) : EReal)} = {0} := by
      ext x; simp only [mem_ofPred_eq, EReal.coe_zero, mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
      have hx_top : atomicGauge A x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hx
      have h0_eq : atomicGauge A x = 0 := le_antisymm hx (atomicGauge_nonneg A x)
      exact norm_le_zero_iff.1 (by simpa [h0_eq] using norm_le_mul_toReal_atomicGauge hR hx_top)
    rw [hsub0, erealSupportFun_singleton, inner_zero_left, EReal.coe_zero, zero_mul]
  · refine le_antisymm ?_ ?_
    · rw [erealSupportFun_le_iff]; intro x hx; rw [mem_ofPred_eq] at hx
      rcases eq_or_ne (erealSupportFun A z) ⊤ with htop | htop
      · rw [htop, EReal.coe_mul_top_of_pos hτ_pos]; exact le_top
      have hnonneg : 0 ≤ erealSupportFun A z := erealSupportFun_nonneg_of_zero_mem_convexHull h0 z
      set s : ℝ := (erealSupportFun A z).toReal
      have hs_eq : erealSupportFun A z = (s : EReal) :=
        (EReal.coe_toReal htop (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hnonneg)).symm
      have hs0 : 0 ≤ s := by simpa [hs_eq] using hnonneg
      rw [hs_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ : ℝ := ε / (s + 1)
      have hlt : atomicGauge A x < ((τ + δ : ℝ) : EReal) :=
        hx.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right τ (div_pos hε (by linarith))))
      obtain ⟨_, ⟨c, hc, hsum, rfl⟩, hu⟩ := sInf_lt_iff.1 hlt; rw [EReal.coe_lt_coe_iff] at hu
      have hinner : ⟪x, z⟫_ℝ ≤ (c.sum fun _ r ↦ r) * s := by
        rw [← hsum, Finsupp.sum_inner]
        calc ∑ a ∈ c.support, ⟪c a • (a : E), z⟫_ℝ
            = ∑ a ∈ c.support, c a * ⟪(a : E), z⟫_ℝ :=
                Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_left _ _ _
          _ ≤ ∑ a ∈ c.support, c a * s := Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left
                    (by simpa [hs_eq] using le_erealSupportFun a.property z) (hc a)
          _ = (c.sum fun _ r ↦ r) * s := (Finset.sum_mul _ _ _).symm
      have hδs : δ * s ≤ ε := by
        dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [hε.le]
      nlinarith [mul_le_mul_of_nonneg_right hu.le hs0]
    · rw [← erealSupportFun_smul_left_of_pos A hτ_pos z]
      refine erealSupportFun_mono ?_ z; rintro _ ⟨a, ha, rfl⟩
      rw [mem_ofPred_eq, atomicGauge_smul_of_nonneg A hτ_pos.le a]
      exact (mul_le_mul_of_nonneg_left (atomicGauge_le_of_mem ha)
        (EReal.coe_nonneg.2 hτ_pos.le)).trans_eq (mul_one _)

/-- **Unnormalized support-exposure rule**: if `S` is an atomic support for `x` with respect to
`A`, `erealSupportFun A z = (r : EReal)`, and `⟪x, z⟫_ℝ = (atomicGauge A x).toReal * r`, then
`S ⊆ exposedAtoms A z`. -/
theorem IsAtomicSupport.subset_exposedAtoms_of_erealSupportFun_eq {A : Set E} {x : E} {S : Set E}
    (hS : IsAtomicSupport A x S) {z : E} {r : ℝ} (hsup : erealSupportFun A z = (r : EReal))
    (heq : ⟪x, z⟫_ℝ = (atomicGauge A x).toReal * r) : S ⊆ exposedAtoms A z := by
  obtain ⟨hSA, _, c, hc, hsupp, hsum, hgauge⟩ := hS
  intro a haS; have haA : a ∈ A := hSA haS
  have hca_pos : 0 < c ⟨a, haA⟩ := (hsupp ⟨a, haA⟩).1 haS
  have hg_real : (atomicGauge A x).toReal = c.sum fun _ w ↦ w := by
    rw [← hgauge, EReal.toReal_coe]
  have hreal_eq : c.sum (fun b w ↦ w * ⟪(b : E), z⟫_ℝ) = (c.sum fun _ w ↦ w) * r := by
    have h1 : ⟪x, z⟫_ℝ = (c.sum fun _ w ↦ w) * r := by rwa [hg_real] at heq
    rw [← hsum, Finsupp.sum_inner] at h1
    simpa [real_inner_smul_left] using h1
  have hdiff0 : ∑ b ∈ c.support, c b * (r - ⟪(b : E), z⟫_ℝ) = 0 := by
    have hsub : ∑ b ∈ c.support, (c b * r - c b * ⟪(b : E), z⟫_ℝ) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      exact sub_eq_zero.2 hreal_eq.symm
    simpa [mul_sub] using hsub
  have hb_le (b : A) : ⟪(b : E), z⟫_ℝ ≤ r := by
    have hle := le_erealSupportFun b.property z
    rwa [hsup, EReal.coe_le_coe_iff] at hle
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_nonneg (hc b) (sub_nonneg.2 (hb_le b))).1 hdiff0
    ⟨a, haA⟩ (Finsupp.mem_support_iff.2 hca_pos.ne')
  have haz : ⟪a, z⟫_ℝ = r := by
    rcases mul_eq_zero.1 hterm0 with h0 | h0; · exact absurd h0 hca_pos.ne'
    · linarith
  exact ⟨haA, by rw [haz, hsup]⟩

/-- **Exact polar atom-identification rule**: if `S` is an atomic support for `x` with respect to
`A`, `z ∈ realPolar A`, and `(⟪x, z⟫_ℝ : EReal) = atomicGauge A x`, then
`S ⊆ exposedAtoms A z`. -/
theorem IsAtomicSupport.subset_exposedAtoms_of_inner_eq {A : Set E} {x : E} {S : Set E}
    (hS : IsAtomicSupport A x S) {z : E} (hz : z ∈ realPolar A)
    (heq : (⟪x, z⟫_ℝ : EReal) = atomicGauge A x) : S ⊆ exposedAtoms A z := by
  obtain ⟨hSA, _, c, hc, hsupp, hsum, hgauge⟩ := hS
  intro a haS; have haA : a ∈ A := hSA haS
  have hca_pos : 0 < c ⟨a, haA⟩ := (hsupp ⟨a, haA⟩).1 haS
  have hreal_eq : c.sum (fun b r ↦ r * ⟪(b : E), z⟫_ℝ) = c.sum (fun _ r ↦ r) := by
    have h1 : (⟪x, z⟫_ℝ : EReal) = ((c.sum fun _ r ↦ r : ℝ) : EReal) := heq.trans hgauge.symm
    rw [EReal.coe_eq_coe_iff, ← hsum, Finsupp.sum_inner] at h1
    simpa [real_inner_smul_left] using h1
  have hdiff0 : ∑ b ∈ c.support, c b * (1 - ⟪(b : E), z⟫_ℝ) = 0 := by
    have hsub : ∑ b ∈ c.support, (c b - c b * ⟪(b : E), z⟫_ℝ) = 0 := by
      rw [Finset.sum_sub_distrib]; exact sub_eq_zero.2 hreal_eq.symm
    simpa [mul_sub, mul_one] using hsub
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_nonneg (hc b) (sub_nonneg.2 (hz b.val b.property))).1 hdiff0
    ⟨a, haA⟩ (Finsupp.mem_support_iff.2 hca_pos.ne')
  have haz : ⟪a, z⟫_ℝ = 1 := by
    rcases mul_eq_zero.1 hterm0 with h0 | h0; · exact absurd h0 hca_pos.ne'
    · linarith
  refine ⟨haA, le_antisymm (le_erealSupportFun haA z) ?_⟩
  rw [haz, EReal.coe_one]; exact mem_realPolar_iff_erealSupportFun_le_one.1 hz

end ConjugateGaugeDuality

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Witness -/

section Witnesses

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for `A = {e₀, -e₀, e₁, -e₁}` (`ℓ¹` vs `ℓ^∞`):
verifies `erealSupportFun`, `realPolar`, bipolar equality, `atomicGauge`, `atomicCard`,
`IsAtomicSupport`, `exposedAtoms`, and strict inclusion into `approxExposedAtoms`. -/
theorem exists_atomicGauge_polar_fin_two_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, -e₀, e₁, -e₁}
    let x : EuclideanSpace ℝ (Fin 2) := e₀ + (2 : ℝ) • e₁
    let z : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
    IsCompact A ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ A ∧
      (∀ w, erealSupportFun A w = ((max |w 0| |w 1| : ℝ) : EReal)) ∧
      realPolar (realPolar (convexHull ℝ A)) = convexHull ℝ A ∧
      (∀ v, atomicGauge A v = ((|v 0| + |v 1| : ℝ) : EReal)) ∧
      atomicGauge A x = 3 ∧ atomicCard A x = 2 ∧
      IsAtomicSupport A x {e₀, e₁} ∧ z ∈ realPolar A ∧
      (⟪x, z⟫_ℝ : EReal) = atomicGauge A x ∧
      exposedAtoms A z = {e₀, e₁} ∧ approxExposedAtoms A z 2 = A ∧
      exposedAtoms A z ⊂ approxExposedAtoms A z 2 := by
  classical
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, -e₀, e₁, -e₁}
  set x : EuclideanSpace ℝ (Fin 2) := e₀ + (2 : ℝ) • e₁
  set z : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  have hAc : IsCompact A :=
    (((finite_singleton (-e₁)).insert e₁).insert (-e₀) |>.insert e₀).isCompact
  have hAne : A.Nonempty := ⟨e₀, by simp [A]⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ A := by
    simpa [smul_neg] using convex_convexHull ℝ A (subset_convexHull ℝ A (by simp [A] : e₀ ∈ A))
      (subset_convexHull ℝ A (by simp [A] : -e₀ ∈ A)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hin (w : EuclideanSpace ℝ (Fin 2)) :
      ⟪e₀, w⟫_ℝ = w 0 ∧ ⟪-e₀, w⟫_ℝ = -w 0 ∧ ⟪e₁, w⟫_ℝ = w 1 ∧ ⟪-e₁, w⟫_ℝ = -w 1 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he0_c : e₀ 0 = 1 ∧ e₀ 1 = 0 := by simp [e₀]
  have he1_c : e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₁]
  have hsup (w : EuclideanSpace ℝ (Fin 2)) :
      erealSupportFun A w = ((max |w 0| |w 1| : ℝ) : EReal) := by
    refine le_antisymm (erealSupportFun_le_iff.2 ?_) ?_
    · rintro a ha
      rw [EReal.coe_le_coe_iff]
      rcases ha with rfl | rfl | rfl | rfl
      · rw [(hin w).1]; exact (le_abs_self _).trans (le_max_left _ _)
      · rw [(hin w).2.1]; exact (neg_le_abs _).trans (le_max_left _ _)
      · rw [(hin w).2.2.1]; exact (le_abs_self _).trans (le_max_right _ _)
      · rw [(hin w).2.2.2]; exact (neg_le_abs _).trans (le_max_right _ _)
    · have htop := erealSupportFun_ne_top_of_isBounded hAc.isBounded w
      have hbot := erealSupportFun_ne_bot_of_nonempty hAne w
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      have hle_of_mem {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ A) :
          ⟪a, w⟫_ℝ ≤ (erealSupportFun A w).toReal := by
        have h := le_erealSupportFun ha w
        rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h
      have hl0 : w 0 ≤ (erealSupportFun A w).toReal := (hin w).1 ▸ hle_of_mem (by simp [A])
      have hl0' : -w 0 ≤ (erealSupportFun A w).toReal := (hin w).2.1 ▸ hle_of_mem (by simp [A])
      have hl1 : w 1 ≤ (erealSupportFun A w).toReal := (hin w).2.2.1 ▸ hle_of_mem (by simp [A])
      have hl1' : -w 1 ≤ (erealSupportFun A w).toReal := (hin w).2.2.2 ▸ hle_of_mem (by simp [A])
      exact max_le (abs_le.2 ⟨by linarith, hl0⟩) (abs_le.2 ⟨by linarith, hl1⟩)
  have hbi : realPolar (realPolar (convexHull ℝ A)) = convexHull ℝ A :=
    realPolar_realPolar_eq_of_isClosed_convex_zero_mem hAc.convexHull.isClosed
      (convex_convexHull ℝ A) h0
  have hgauge (v : EuclideanSpace ℝ (Fin 2)) : atomicGauge A v = ((|v 0| + |v 1| : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · set s₀ : EuclideanSpace ℝ (Fin 2) := if 0 ≤ v 0 then e₀ else -e₀
      set s₁ : EuclideanSpace ℝ (Fin 2) := if 0 ≤ v 1 then e₁ else -e₁
      have hs₀ : s₀ ∈ A := by by_cases h : 0 ≤ v 0 <;> simp [s₀, h, A]
      have hs₁ : s₁ ∈ A := by by_cases h : 0 ≤ v 1 <;> simp [s₁, h, A]
      have hv : v = |v 0| • s₀ + |v 1| • s₁ := by
        have hs0_c : (|v 0| • s₀) 0 = v 0 ∧ (|v 0| • s₀) 1 = 0 := by
          by_cases h : 0 ≤ v 0
          · simp [s₀, h, PiLp.smul_apply, he0_c, abs_of_nonneg h]
          · simp [s₀, h, PiLp.smul_apply, he0_c, abs_of_neg (not_le.1 h)]
        have hs1_c : (|v 1| • s₁) 0 = 0 ∧ (|v 1| • s₁) 1 = v 1 := by
          by_cases h : 0 ≤ v 1
          · simp [s₁, h, PiLp.smul_apply, he1_c, abs_of_nonneg h]
          · simp [s₁, h, PiLp.smul_apply, he1_c, abs_of_neg (not_le.1 h)]
        apply PiLp.ext; intro i; fin_cases i
        · simp [PiLp.add_apply, hs0_c.1, hs1_c.1]
        · simp [PiLp.add_apply, hs0_c.2, hs1_c.2]
      calc atomicGauge A v = atomicGauge A (|v 0| • s₀ + |v 1| • s₁) := by rw [← hv]
        _ ≤ atomicGauge A (|v 0| • s₀) + atomicGauge A (|v 1| • s₁) := atomicGauge_add_le _ _ _
        _ ≤ ((|v 0| : ℝ) : EReal) * 1 + ((|v 1| : ℝ) : EReal) * 1 := by
            rw [atomicGauge_smul_of_nonneg _ (abs_nonneg _),
              atomicGauge_smul_of_nonneg _ (abs_nonneg _)]
            exact add_le_add (mul_le_mul_of_nonneg_left (atomicGauge_le_of_mem hs₀)
                (EReal.coe_nonneg.2 (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left (atomicGauge_le_of_mem hs₁)
                (EReal.coe_nonneg.2 (abs_nonneg _)))
        _ = ((|v 0| + |v 1| : ℝ) : EReal) := by simp
    · set w : EuclideanSpace ℝ (Fin 2) :=
        (if 0 ≤ v 0 then (1 : ℝ) else -1) • e₀ + (if 0 ≤ v 1 then (1 : ℝ) else -1) • e₁
      have hw_c : w 0 = (if 0 ≤ v 0 then 1 else -1) ∧ w 1 = (if 0 ≤ v 1 then 1 else -1) := by
        constructor <;> (by_cases h0' : 0 ≤ v 0 <;> by_cases h1' : 0 ≤ v 1 <;>
          simp [w, PiLp.add_apply, he0_c, he1_c, h0', h1'])
      have hw_polar : w ∈ realPolar A := by
        rw [mem_realPolar_iff_erealSupportFun_le_one, hsup, ← EReal.coe_one, EReal.coe_le_coe_iff]
        have ha0 : |w 0| = 1 := by rw [hw_c.1]; split_ifs <;> norm_num
        have ha1 : |w 1| = 1 := by rw [hw_c.2]; split_ifs <;> norm_num
        rw [ha0, ha1, max_self]
      have hvw : ⟪v, w⟫_ℝ = |v 0| + |v 1| := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
        by_cases h0' : 0 ≤ v 0 <;> by_cases h1' : 0 ≤ v 1
        · simp [h0', h1', abs_of_nonneg]
        · simp [h0', h1', abs_of_nonneg h0', abs_of_neg (not_le.1 h1')]
        · simp [h0', h1', abs_of_neg (not_le.1 h0'), abs_of_nonneg h1']
        · simp [h0', h1', abs_of_neg (not_le.1 h0'), abs_of_neg (not_le.1 h1')]
      have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (atomicGauge A) v w
      rw [fenchelConjugate_atomicGauge_eq_erealIndicator A, TauCeti.erealIndicator_of_mem hw_polar,
        innerₗ_apply_apply, hvw] at hfy
      exact EReal.sub_nonpos.1 hfy
  have he01 : e₀ ≠ e₁ := fun h ↦ by
    have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; linarith [he0_c.1, he1_c.1]
  have hx_coord : x 0 = 1 ∧ x 1 = 2 := by
    simp [x, PiLp.add_apply, PiLp.smul_apply, he0_c, he1_c]
  have hgx : atomicGauge A x = 3 := by
    rw [hgauge x, hx_coord.1, hx_coord.2]; norm_num; rfl
  have hS : IsAtomicSupport A x {e₀, e₁} := by
    have he₀A : e₀ ∈ A := by simp [A]
    have he₁A : e₁ ∈ A := by simp [A]
    let c : A →₀ ℝ := Finsupp.single ⟨e₀, he₀A⟩ 1 + Finsupp.single ⟨e₁, he₁A⟩ 2
    refine ⟨fun u hu ↦ by rcases hu with rfl | rfl <;> simp [A],
      (finite_singleton e₁).insert e₀, c, fun a ↦ ?_, fun a ↦ ?_, ?_, ?_⟩
    · simp only [c, add_apply, Finsupp.single_apply]; split_ifs <;> linarith
    · simp only [c, add_apply, Finsupp.single_apply, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun hpos ↦ ?_⟩
      · rcases h with h | h
        · rw [ite_eq_left (Subtype.ext h : a = (⟨e₀, he₀A⟩ : A))]; split_ifs <;> linarith
        · rw [ite_eq_left (Subtype.ext h : a = (⟨e₁, he₁A⟩ : A))]; split_ifs <;> linarith
      · by_contra hnot
        have h0' : a ≠ (⟨e₀, he₀A⟩ : A) := fun h ↦ hnot (Or.inl (congrArg Subtype.val h))
        have h1' : a ≠ (⟨e₁, he₁A⟩ : A) := fun h ↦ hnot (Or.inr (congrArg Subtype.val h))
        simp [h0', h1'] at hpos
    · rw [← atomicEval_apply]; simp [c, map_add, atomicEval, Finsupp.linearCombination_single, x]
    · have hsum_w : atomicWeight A c = 3 := by
        simp [c, map_add, atomicWeight, Finsupp.linearCombination_single]; norm_num
      rw [← atomicWeight_apply, hsum_w, hgx]; rfl
  have hcard : atomicCard A x = 2 := by
    refine le_antisymm ?_ (le_sInf fun n ⟨c, _, hsum, hn⟩ ↦ hn ▸ ?_)
    · exact hS.encard_ge_atomicCard.trans (by
        rw [← Finset.coe_pair (a := e₀) (b := e₁), Set.encard_coe_eq_coe_finsetCard,
          Finset.card_pair he01]; exact le_rfl)
    · norm_cast; by_contra hlt; have hle1 : c.support.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0' | h1'
      · have hemp : c.support = ∅ := Finset.card_eq_zero.1 h0'
        have hx0 : x = 0 := by rw [← hsum]; simp [Finsupp.sum, hemp]
        have hx0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hx0
        simp [hx_coord.1] at hx0'
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1'
        have hxa : c a • (a : EuclideanSpace ℝ (Fin 2)) = x := by
          rw [← hsum, Finsupp.sum, ha, Finset.sum_singleton]
        have ha_mem : (a : EuclideanSpace ℝ (Fin 2)) = e₀ ∨ (a : EuclideanSpace ℝ (Fin 2)) = -e₀ ∨
            (a : EuclideanSpace ℝ (Fin 2)) = e₁ ∨ (a : EuclideanSpace ℝ (Fin 2)) = -e₁ := by
          have := a.property; simp only [A, mem_insert_iff, mem_singleton_iff] at this; exact this
        rcases ha_mem with ha' | ha' | ha' | ha'
        · have hx1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hxa
          simp [PiLp.smul_apply, ha', he0_c.2, hx_coord.2] at hx1
        · have hx1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hxa
          simp [PiLp.smul_apply, ha', he0_c.2, hx_coord.2] at hx1
        · have hx0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hxa
          simp [PiLp.smul_apply, ha', he1_c.1, hx_coord.1] at hx0
        · have hx0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hxa
          simp [PiLp.smul_apply, ha', he1_c.1, hx_coord.1] at hx0
  have hz_coord : z 0 = 1 ∧ z 1 = 1 := by simp [z, PiLp.add_apply, he0_c, he1_c]
  have hz_polar : z ∈ realPolar A := by
    rw [mem_realPolar_iff_erealSupportFun_le_one, hsup, hz_coord.1, hz_coord.2]
    norm_num
  have hxz : (⟪x, z⟫_ℝ : EReal) = atomicGauge A x := by
    have hr : ⟪x, z⟫_ℝ = 3 := by
      rw [show x = e₀ + (2 : ℝ) • e₁ from rfl, inner_add_left, real_inner_smul_left,
        (hin z).1, (hin z).2.2.1, hz_coord.1, hz_coord.2]; norm_num
    rw [hr, hgx]; rfl
  have hsup_z : erealSupportFun A z = 1 := by
    rw [hsup, hz_coord.1, hz_coord.2]
    norm_num
  have hexp : exposedAtoms A z = {e₀, e₁} := by
    ext a; simp only [mem_exposedAtoms_iff, hsup_z, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨haA, ha_eq⟩ ↦ ?_, ?_⟩
    · rw [← EReal.coe_one, EReal.coe_eq_coe_iff] at ha_eq
      rcases haA with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; rw [(hin z).2.1, hz_coord.1] at ha_eq; norm_num at ha_eq
      · exact Or.inr rfl
      · exfalso; rw [(hin z).2.2.2, hz_coord.2] at ha_eq; norm_num at ha_eq
    · rintro (rfl | rfl)
      · exact ⟨by simp [A], by rw [(hin z).1, hz_coord.1]; norm_num⟩
      · exact ⟨by simp [A], by rw [(hin z).2.2.1, hz_coord.2]; norm_num⟩
  have happ : approxExposedAtoms A z 2 = A := by
    ext a; simp only [mem_approxExposedAtoms_iff, hsup_z, and_iff_left_iff_imp]; intro haA
    rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rcases haA with rfl | rfl | rfl | rfl
    · rw [(hin z).1, hz_coord.1]; norm_num
    · rw [(hin z).2.1, hz_coord.1]; norm_num
    · rw [(hin z).2.2.1, hz_coord.2]; norm_num
    · rw [(hin z).2.2.2, hz_coord.2]; norm_num
  have hssub : exposedAtoms A z ⊂ approxExposedAtoms A z 2 := by
    rw [hexp, happ, ssubset_iff_subset_ne]
    refine ⟨fun a ha ↦ by rcases ha with rfl | rfl <;> simp [A], fun heq ↦ ?_⟩
    have hmem : -e₀ ∈ ({e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2))) := heq ▸ (by simp [A] : -e₀ ∈ A)
    rcases hmem with h | h
    · have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      simp [PiLp.neg_apply, he0_c.1] at h0'; norm_num at h0'
    · have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      simp [PiLp.neg_apply, he0_c.1, he1_c.1] at h0'
  exact ⟨hAc, h0, hsup, hbi, hgauge, hgx, hcard, hS, hz_polar, hxz, hexp, happ, hssub⟩

end Witnesses

end Convex
end
