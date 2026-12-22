/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Topology.Sets.Opens
import PaperLib.Geometry.IndexTheory.BoxCover
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Order.SupClosed

/-!
# Open-Cover Bootstrap for de Rham Cohomology

This module supplies the reusable Mayer–Vietoris and smooth-exhaustion open-cover bootstrap for
properties of smooth manifolds (including manifolds with boundary or corners).

## Main declarations

* `Manifold.DeRham.opens_finset_sup_inf_mem`, `Manifold.DeRham.opens_finset_sup_induction`,
  `Manifold.DeRham.opens_finset_sup_inf_induction`: finite intersection-closed open-cover
  induction on `Opens M`.
* `Manifold.DeRham.exists_even_odd_nat_cover_finite_sup`, `Manifold.DeRham.opens_top_of_basis`,
  `Manifold.DeRham.opens_induction_of_basis`: Bredon–Lee two-color smooth exhaustion bootstrap
  from an intersection-closed basis on Hausdorff σ-compact finite-dimensional `C^∞` manifolds.
* `Manifold.DeRham.sigmaCompactSpace_opens`: every open subset of a σ-compact finite-dimensional
  manifold is σ-compact.
* `Manifold.DeRham.RelativelyConvex`, `Manifold.DeRham.RelativelyConvex.isBasis_opens`,
  `Manifold.DeRham.opens_model_bootstrap`, `Manifold.DeRham.opens_bootstrap_of_convex_model`,
  `Manifold.DeRham.opens_bootstrap_of_euclideanSpace`,
  `Manifold.DeRham.manifold_bootstrap_of_euclideanSpace`,
  `Manifold.DeRham.manifold_bootstrap_of_normedSpace`:
  bootstrap from relatively convex model open subsets and Euclidean space.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold DirectSum
universe u

namespace Diffeomorph
section Opens
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
/-- Image of an open subset under a diffeomorphism, bundled as an open subset of the codomain. -/
def opensImage (Φ : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) : Opens N :=
  ⟨Φ '' (U : Set M), Φ.toHomeomorph.isOpenMap _ U.isOpen⟩

@[simp] theorem mem_opensImage (Φ : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) (y : N) :
    y ∈ Φ.opensImage U ↔ Φ.symm y ∈ U := by
  change y ∈ Φ '' (U : Set M) ↔ Φ.symm y ∈ U
  rw [Φ.image_eq_preimage_symm, mem_preimage, SetLike.mem_coe]

/-- Restriction of `Φ : M ≃ₘ^n⟮I, J⟯ N` to `U : Opens M`, mapping onto `Φ.opensImage U`. -/
def restrictToOpensImage (Φ : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) : U ≃ₘ^n⟮I, J⟯ Φ.opensImage U where
  toFun x := ⟨Φ x.val, (Φ.mem_opensImage U (Φ x.val)).mpr (by simp)⟩
  invFun y := ⟨Φ.symm y.val, (Φ.mem_opensImage U y.val).mp y.property⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.val)
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp (Φ.contMDiff.comp contMDiff_subtypeVal)
  contMDiff_invFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp (Φ.symm.contMDiff.comp contMDiff_subtypeVal)

@[simp] theorem restrictToOpensImage_apply_coe (Φ : M ≃ₘ^n⟮I, J⟯ N) (U : Opens M) (x : U) :
    (Φ.restrictToOpensImage U x : N) = Φ x.val := by rw [restrictToOpensImage]; rfl
end Opens
end Diffeomorph

namespace Manifold.DeRham

open TauCeti

/-! ### Open-submanifold topological and diffeomorphism helpers -/

section OpenHelpers
/-- Every open subset of a locally compact second-countable space is σ-compact. -/
theorem sigmaCompactSpace_opens_of_locallyCompact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] (W : Opens X) : SigmaCompactSpace W :=
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  sigmaCompactSpace_of_locallyCompact_secondCountable

/-- Every open subset of a σ-compact finite-dimensional manifold is σ-compact. -/
theorem sigmaCompactSpace_opens {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [SigmaCompactSpace M] (W : Opens M) :
    SigmaCompactSpace W := by
  have := I.locallyCompactSpace; have := I.secondCountableTopology
  have := ChartedSpace.locallyCompactSpace H M
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact sigmaCompactSpace_opens_of_locallyCompact W

/-- Pullback of an open subset `U : Opens M` to an open subset `V : Opens M`. -/
def opensComapSubtype {M : Type*} [TopologicalSpace M] (V U : Opens M) : Opens V :=
  ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtypeVal⟩

@[simp] theorem mem_opensComapSubtype {M : Type*} [TopologicalSpace M] (V U : Opens M) (x : V) :
    x ∈ opensComapSubtype V U ↔ (x : M) ∈ U := Iff.rfl

/-- Image of an open subset `U : Opens V` inside `Opens M`, along the open inclusion `V → M`. -/
def opensMapSubtype {M : Type*} [TopologicalSpace M] (V : Opens M) (U : Opens V) : Opens M :=
  ⟨Subtype.val '' (U : Set V), V.isOpen.isOpenMap_subtypeVal _ U.isOpen⟩

@[simp] theorem mem_opensMapSubtype {M : Type*} [TopologicalSpace M] {V : Opens M} {U : Opens V}
    {x : M} : x ∈ opensMapSubtype V U ↔ ∃ hx : x ∈ V, (⟨x, hx⟩ : V) ∈ U := by
  change x ∈ Subtype.val '' (U : Set V) ↔ _
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.property, hyx ▸ hy⟩, fun ⟨hx, hU⟩ ↦ ⟨⟨x, hx⟩, hU, rfl⟩⟩
section SubtypeDiffeos
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- When `U ≤ V` in `Opens M`, `U` is canonically diffeomorphic to `opensComapSubtype V U`. -/
def opensSubtypeEquiv {U V : Opens M} (hUV : U ≤ V) : U ≃ₘ^n⟮I, I⟯ opensComapSubtype V U where
  toFun x := ⟨⟨x.val, hUV x.property⟩, x.property⟩; invFun y :=
      ⟨y.val.val, y.property⟩; left_inv _ := rfl; right_inv _ := rfl
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) (opensComapSubtype V U) _).mp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) V _).mp contMDiff_subtypeVal)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) U _).mp
    ((contMDiff_subtypeVal : ContMDiff I I n (Subtype.val : V → M)).comp contMDiff_subtypeVal)

@[simp] theorem opensSubtypeEquiv_symm_apply_coe {U V : Opens M} (hUV : U ≤ V)
    (y : opensComapSubtype V U) :
    (((opensSubtypeEquiv (I := I) (n := n) hUV).symm y : U) : M) = y.val.val := by
  rw [opensSubtypeEquiv]; rfl

/-- Canonical diffeomorphism between `U : Opens V` and `opensMapSubtype V U`. -/
def opensMapSubtypeDiffeomorph (V : Opens M) (U : Opens V) : U ≃ₘ^n⟮I, I⟯ opensMapSubtype V U where
  toFun x := ⟨x.val.val, mem_opensMapSubtype.mpr ⟨x.val.property, x.property⟩⟩
  invFun y := ⟨⟨y.val, (mem_opensMapSubtype.mp y.property).1⟩,
      (mem_opensMapSubtype.mp y.property).2⟩
  left_inv _ := rfl; right_inv _ := rfl
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) (opensMapSubtype V U) _).mp
    ((contMDiff_subtypeVal : ContMDiff I I n (Subtype.val : V → M)).comp contMDiff_subtypeVal)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) U _).mp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff (I := I) V _).mp contMDiff_subtypeVal)
end SubtypeDiffeos
private theorem opensMapSubtype_le {M : Type*} [TopologicalSpace M] (V : Opens M) (U : Opens V) :
    opensMapSubtype V U ≤ V := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property

private theorem opensMapSubtype_top {M : Type*} [TopologicalSpace M] (V : Opens M) :
    opensMapSubtype V ⊤ = V := by
  ext x; exact mem_opensMapSubtype.trans ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, trivial⟩⟩

private theorem opensMapSubtype_bot {M : Type*} [TopologicalSpace M] (V : Opens M) :
    opensMapSubtype V ⊥ = ⊥ := by ext x; simp [opensMapSubtype]

private theorem opensMapSubtype_sup {M : Type*} [TopologicalSpace M] (V : Opens M)
    (U₁ U₂ : Opens V) :
    opensMapSubtype V (U₁ ⊔ U₂) = opensMapSubtype V U₁ ⊔ opensMapSubtype V U₂ := by
  ext x; change x ∈ Subtype.val '' ((U₁ : Set V) ∪ U₂) ↔
    x ∈ Subtype.val '' (U₁ : Set V) ∪ Subtype.val '' (U₂ : Set V); rw [Set.image_union]

private theorem opensMapSubtype_inf {M : Type*} [TopologicalSpace M] (V : Opens M)
    (U₁ U₂ : Opens V) :
    opensMapSubtype V (U₁ ⊓ U₂) = opensMapSubtype V U₁ ⊓ opensMapSubtype V U₂ := by
  ext x; change x ∈ Subtype.val '' ((U₁ : Set V) ∩ U₂) ↔
    x ∈ Subtype.val '' (U₁ : Set V) ∩ Subtype.val '' (U₂ : Set V)
  rw [Set.image_inter Subtype.val_injective]

private theorem opensMapSubtype_iSup {M : Type*} [TopologicalSpace M] (V : Opens M)
    (U : ℕ → Opens V) : opensMapSubtype V (⨆ m, U m) = ⨆ m, opensMapSubtype V (U m) := by
  ext x; simp [opensMapSubtype, Set.image_iUnion]

private theorem pairwise_disjoint_opensMapSubtype {M : Type*} [TopologicalSpace M] (V : Opens M)
    {U : ℕ → Opens V} (hU : Pairwise (Disjoint on U)) :
    Pairwise (Disjoint on fun m ↦ opensMapSubtype V (U m)) := fun i j hij ↦ by
  rw [Function.onFun, disjoint_iff, ← opensMapSubtype_inf, (hU hij).eq_bot, opensMapSubtype_bot]

private theorem pairwise_disjoint_opensComapSubtype {M : Type*} [TopologicalSpace M]
    (W : Opens M) {U : ℕ → Opens M} (hU : Pairwise (Disjoint on U)) :
    Pairwise (Disjoint on fun m ↦ opensComapSubtype W (U m)) := fun i j hij ↦ by
  rw [Function.onFun, disjoint_iff]; ext x
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_opensComapSubtype,
    Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2; have hbot : (x : M) ∈ (U i ⊓ U j : Opens M) := ⟨h1, h2⟩
  rw [(hU hij).eq_bot] at hbot; exact hbot
end OpenHelpers

/-! ### Finite intersection-closed cover induction and smooth-exhaustion bootstrap -/

section Bootstrap
/-- The intersection of two finite unions of members of an intersection-closed family of open
subsets is again a finite union of members of that family. -/
theorem opens_finset_sup_inf_mem {M : Type*} [TopologicalSpace M] {B : Set (Opens M)}
    (hB_inf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B) {s t : Finset (Opens M)}
    (hs : (↑s : Set (Opens M)) ⊆ B) (ht : (↑t : Set (Opens M)) ⊆ B) :
    ∃ r : Finset (Opens M), (↑r : Set (Opens M)) ⊆ B ∧ r.sup id = s.sup id ⊓ t.sup id := by
  obtain ⟨r, hrB, hr⟩ := InfClosed.exists_finset_sup_inf hB_inf (fun _ h ↦ hs h) (fun _ h ↦ ht h)
  exact ⟨r, fun _ h ↦ hrB _ h, hr⟩

/-- **Finite intersection-closed open-cover induction.** A property `P` of open subsets that holds
on `⊥`, holds on an intersection-closed family `B`, and satisfies binary Mayer–Vietoris gluing
holds on every finite union of members of `B`. -/
theorem opens_finset_sup_induction {M : Type*} [TopologicalSpace M] (P : Opens M → Prop)
    (hbot : P ⊥) (hsup : ∀ U V : Opens M, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    {B : Set (Opens M)} (hB : ∀ U ∈ B, P U) (hB_inf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B)
    (s : Finset (Opens M)) (hs : (↑s : Set (Opens M)) ⊆ B) : P (s.sup id) :=
  finset_sup_of_inf_closed P hB_inf hbot hB hsup s hs

/-- Under the hypotheses of `opens_finset_sup_induction`, `P` also holds on the intersection of
any two finite unions of members of `B`. -/
theorem opens_finset_sup_inf_induction {M : Type*} [TopologicalSpace M] (P : Opens M → Prop)
    (hbot : P ⊥) (hsup : ∀ U V : Opens M, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    {B : Set (Opens M)} (hB : ∀ U ∈ B, P U) (hB_inf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B)
    {s t : Finset (Opens M)} (hs : (↑s : Set (Opens M)) ⊆ B) (ht : (↑t : Set (Opens M)) ⊆ B) :
    P (s.sup id ⊓ t.sup id) := by
  obtain ⟨r, hrB, hr⟩ := opens_finset_sup_inf_mem hB_inf hs ht
  rw [← hr]; exact opens_finset_sup_induction P hbot hsup hB hB_inf r hrB

/-- **Bredon–Lee two-color smooth exhaustion decomposition.** Given a topological basis `B` on a
Hausdorff σ-compact finite-dimensional `C^∞` manifold `M`, a nonnegative smooth proper exhaustion
function decomposes `M` into two open sets `⋃ k, B_{2k}` and `⋃ k, B_{2k+1}`, each a countable
pairwise-disjoint union of finite unions of basis members, whose intersection is a countable
pairwise-disjoint union of overlaps `B_m ⊓ B_{m+1}`. -/
theorem exists_even_odd_nat_cover_finite_sup {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    {B : Set (Opens M)} (hB : Opens.IsBasis B) :
    ∃ s : ℕ → Finset (Opens M), (∀ m, (↑(s m) : Set (Opens M)) ⊆ B) ∧
      ((⨆ k : ℕ, (s (2 * k)).sup id) ⊔ (⨆ k : ℕ, (s (2 * k + 1)).sup id) = ⊤) ∧
      Pairwise (Disjoint on fun k : ℕ ↦ (s (2 * k)).sup id) ∧
      Pairwise (Disjoint on fun k : ℕ ↦ (s (2 * k + 1)).sup id) ∧
      Pairwise (Disjoint on fun m : ℕ ↦ (s m).sup id ⊓ (s (m + 1)).sup id) ∧
      ((⨆ k : ℕ, (s (2 * k)).sup id) ⊓ (⨆ k : ℕ, (s (2 * k + 1)).sup id) =
        ⨆ m : ℕ, (s m).sup id ⊓ (s (m + 1)).sup id) := by
  classical
  obtain ⟨f, hp, hf0⟩ := exists_contMDiffMap_isProperMap_nonneg I (M := M)
  choose s hsB hsK hsW using fun m : ℕ ↦ hB.exists_finset_sup_le_of_isCompact
    (K := f ⁻¹' Set.Icc (m : ℝ) ((m : ℝ) + 1)) (U := ⟨f ⁻¹' Set.Ioo ((m : ℝ) - 1 / 2)
      ((m : ℝ) + 3 / 2), isOpen_Ioo.preimage f.contMDiff.continuous⟩)
    (hp.isCompact_preimage isCompact_Icc) fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let Bm (m : ℕ) : Opens M := (s m).sup id
  have hBmW {m : ℕ} {x : M} (hx : x ∈ Bm m) : (m : ℝ) - 1 / 2 < f x ∧ f x < (m : ℝ) + 3 / 2 :=
    hsW m hx
  have hdisj {m n : ℕ} (hmn : m ≠ n) (hpar : m % 2 = n % 2) : Disjoint (Bm m) (Bm n) := by
    rw [disjoint_iff]; ext x; simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]; intro hxm hxn
    have hm := hBmW hxm; have hn := hBmW hxn
    have : (m : ℤ) < (n : ℤ) + 2 := by exact_mod_cast (by linarith [hm.1, hn.2] : (m : ℝ) < n + 2)
    have : (n : ℤ) < (m : ℤ) + 2 := by exact_mod_cast (by linarith [hm.2, hn.1] : (n : ℝ) < m + 2)
    omega
  refine ⟨s, fun m U hU ↦ hsB m U hU, ?_, fun i j hij ↦ hdisj (by omega) (by omega),
    fun i j hij ↦ hdisj (by omega) (by omega), ?_, ?_⟩
  · apply eq_top_iff.mpr; intro x _; let m : ℕ := Nat.floor (f x)
    have hxBm : x ∈ Bm m := hsK m ⟨Nat.floor_le (hf0 x), (Nat.lt_floor_add_one (f x)).le⟩
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩ <;> rw [hk] at hxBm
    · exact Opens.mem_sup.mpr (Or.inl (Opens.mem_iSup.mpr ⟨k, hxBm⟩))
    · exact Opens.mem_sup.mpr (Or.inr (Opens.mem_iSup.mpr ⟨k, hxBm⟩))
  · intro m n hmn; rw [Function.onFun, disjoint_iff]; ext x
    simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Opens.coe_bot,
      Set.mem_empty_iff_false, iff_false, not_and]; intro ⟨hxm, hxm1⟩ hxn hxn1
    have hm := hBmW hxm; have hm1 := hBmW hxm1; have hn := hBmW hxn; have hn1 := hBmW hxn1
    push_cast at hm1 hn1; rcases lt_or_gt_of_ne hmn with h | h
    · exact absurd (by exact_mod_cast h : (m : ℝ) + 1 ≤ n) (by linarith [hm.2, hn1.1])
    · exact absurd (by exact_mod_cast h : (n : ℝ) + 1 ≤ m) (by linarith [hn.2, hm1.1])
  · ext x; simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Opens.mem_iSup]
    constructor
    · rintro ⟨⟨k, hxk⟩, ⟨l, hxl⟩⟩; have hk := hBmW hxk; have hl := hBmW hxl; push_cast at hk hl
      have : (2 * k : ℤ) < 2 * l + 3 := by
        exact_mod_cast (by linarith [hk.1, hl.2] : (2 * (k : ℝ)) < 2 * l + 1 + 2)
      have : (2 * l + 1 : ℤ) < 2 * k + 2 := by
        exact_mod_cast (by linarith [hk.2, hl.1] : (2 * (l : ℝ) + 1) < 2 * k + 2)
      rcases (by omega : 2 * k = 2 * l + 1 + 1 ∨ 2 * l + 1 = 2 * k + 1) with h | h
      · exact ⟨2 * l + 1, hxl, h ▸ hxk⟩
      · exact ⟨2 * k, hxk, h ▸ hxl⟩
    · rintro ⟨m, hxm, hxm1⟩; rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩ <;> subst hk
      · exact ⟨⟨k, hxm⟩, ⟨k, hxm1⟩⟩
      · refine ⟨⟨k + 1, ?_⟩, ⟨k, hxm⟩⟩; convert hxm1 using 2

/-- **Bredon–Lee open-cover bootstrap for the ambient manifold.** On a Hausdorff σ-compact
finite-dimensional `C^∞` manifold `M`, a property `P : Opens M → Prop` holds on `⊤` if it holds
on `⊥`, on an intersection-closed basis `B`, and is closed under binary Mayer–Vietoris gluing and
countable pairwise-disjoint unions. -/
theorem opens_top_of_basis {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (P : Opens M → Prop) (B : Set (Opens M)) (hB : Opens.IsBasis B)
    (hB_inf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B) (hbot : P ⊥) (hbase : ∀ U ∈ B, P U)
    (hsup : ∀ U V : Opens M, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hiSup_disjoint : ∀ U : ℕ → Opens M, Pairwise (Disjoint on U) → (∀ m, P (U m)) →
      P (⨆ m, U m)) : P ⊤ := by
  obtain ⟨s, hsB, htop, heven, hodd, hinter, hinter_eq⟩ :=
    exists_even_odd_nat_cover_finite_sup I (M := M) hB
  let Ue := ⨆ k : ℕ, (s (2 * k)).sup id; let Uo := ⨆ k : ℕ, (s (2 * k + 1)).sup id
  rw [← htop]; refine hsup Ue Uo
    (hiSup_disjoint _ heven fun k ↦ opens_finset_sup_induction P hbot hsup hbase hB_inf _ (hsB _))
    (hiSup_disjoint _ hodd fun k ↦ opens_finset_sup_induction P hbot hsup hbase hB_inf _ (hsB _)) ?_
  rw [show Ue ⊓ Uo = ⨆ m : ℕ, (s m).sup id ⊓ (s (m + 1)).sup id from hinter_eq]
  exact hiSup_disjoint _ hinter fun m ↦
    opens_finset_sup_inf_induction P hbot hsup hbase hB_inf (hsB m) (hsB (m + 1))

/-- **Open-cover bootstrap on every open subset.** Under the hypotheses of `opens_top_of_basis`,
`P W` holds for every `W : Opens M`. -/
theorem opens_induction_of_basis {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (P : Opens M → Prop) (B : Set (Opens M)) (hB : Opens.IsBasis B)
    (hB_inf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B) (hbot : P ⊥) (hbase : ∀ U ∈ B, P U)
    (hsup : ∀ U V : Opens M, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hiSup_disjoint : ∀ U : ℕ → Opens M, Pairwise (Disjoint on U) → (∀ m, P (U m)) →
      P (⨆ m, U m)) : ∀ W : Opens M, P W := fun W ↦ by
  have : SigmaCompactSpace W := sigmaCompactSpace_opens I W
  let P' : Opens W → Prop := fun U ↦ P (opensMapSubtype W U)
  let B' : Set (Opens W) := {U : Opens W | opensMapSubtype W U ∈ B}
  have hB' : Opens.IsBasis B' := by
    rw [Opens.isBasis_iff_nbhd]; intro U x hx
    obtain ⟨V, hVB, hxV, hVU⟩ :=
        Opens.isBasis_iff_nbhd.mp hB (mem_opensMapSubtype.mpr ⟨x.property, hx⟩)
    refine ⟨opensComapSubtype W V, ?_, hxV, fun y hy ↦ (mem_opensMapSubtype.mp (hVU hy)).2⟩
    have heq : opensMapSubtype W (opensComapSubtype W V) = V := by
      ext z; exact mem_opensMapSubtype.trans
        ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨(hVU.trans (opensMapSubtype_le W U)) hz, hz⟩⟩
    rwa [Set.mem_ofPred_eq, heq]
  simpa only [P', opensMapSubtype_top] using opens_top_of_basis I (M := W) P' B' hB'
    (fun U hU V hV ↦ by
      change opensMapSubtype W (U ⊓ V) ∈ B; rw [opensMapSubtype_inf]; exact hB_inf _ hU _ hV)
    (by change P (opensMapSubtype W ⊥); rwa [opensMapSubtype_bot]) (fun U hU ↦ hbase _ hU)
    (fun U V hU hV hUV ↦ by
      change P (opensMapSubtype W (U ⊔ V)); rw [opensMapSubtype_sup]
      exact hsup _ _ hU hV (by simpa only [P', opensMapSubtype_inf] using hUV))
    (fun U hUdisj hU ↦ by
      change P (opensMapSubtype W (⨆ m, U m)); rw [opensMapSubtype_iSup]
      exact hiSup_disjoint _ (pairwise_disjoint_opensMapSubtype W hUdisj) hU)

/-- Neighborhood formulation of `opens_induction_of_basis`. -/
theorem opens_induction_of_forall_mem {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (P : Opens M → Prop) (B : Set (Opens M))
    (hnbhd : ∀ {W : Opens M} {x : M}, x ∈ W → ∃ U ∈ B, x ∈ U ∧ U ≤ W)
    (hB_inf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B) (hbot : P ⊥) (hbase : ∀ U ∈ B, P U)
    (hsup : ∀ U V : Opens M, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hiSup_disjoint : ∀ U : ℕ → Opens M, Pairwise (Disjoint on U) → (∀ m, P (U m)) →
      P (⨆ m, U m)) : ∀ W : Opens M, P W :=
  opens_induction_of_basis I P B (Opens.isBasis_iff_nbhd.mpr hnbhd) hB_inf hbot hbase
    hsup hiSup_disjoint
end Bootstrap

/-! ### Relatively convex model open subsets and Euclidean specializations -/

section ModelAndEuclidean
section RelativelyConvex
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- An open subset `V` of a model space `H` for `I : ModelWithCorners ℝ E H` is relatively convex
when it is open in `H` and its image `I '' V` in `E` is convex. -/
def RelativelyConvex (V : Set H) : Prop := IsOpen V ∧ Convex ℝ (I '' V)

theorem relativelyConvex_def (V : Set H) :
    RelativelyConvex I V ↔ IsOpen V ∧ Convex ℝ (I '' V) := Iff.rfl

@[simp] theorem relativelyConvex_modelWithCornersSelf_iff (V : Set E) :
    RelativelyConvex 𝓘(ℝ, E) V ↔ IsOpen V ∧ Convex ℝ V := by simp [RelativelyConvex]

variable {I}
theorem RelativelyConvex.isOpen {V : Set H} (hV : RelativelyConvex I V) : IsOpen V := hV.1

theorem RelativelyConvex.convex_image {V : Set H} (hV : RelativelyConvex I V) :
    Convex ℝ (I '' V) := hV.2

theorem RelativelyConvex.of_preimage (I : ModelWithCorners ℝ E H) {W : Set E} (hWo : IsOpen W)
    (hWc : Convex ℝ W) : RelativelyConvex I (I ⁻¹' W) := ⟨hWo.preimage I.continuous,
  by rw [Set.image_preimage_eq_inter_range]; exact hWc.inter I.convex_range⟩

theorem RelativelyConvex.ball_preimage (I : ModelWithCorners ℝ E H) (z : E) (r : ℝ) :
    RelativelyConvex I (I ⁻¹' Metric.ball z r) :=
  RelativelyConvex.of_preimage I Metric.isOpen_ball (convex_ball z r)

theorem RelativelyConvex.inter {V₁ V₂ : Set H} (h₁ : RelativelyConvex I V₁)
    (h₂ : RelativelyConvex I V₂) : RelativelyConvex I (V₁ ∩ V₂) :=
  ⟨h₁.1.inter h₂.1, by rw [Set.image_inter I.injective]; exact h₁.2.inter h₂.2⟩

/-- Relatively convex open subsets form a topological basis of `Opens H`. -/
theorem RelativelyConvex.isBasis_opens (I : ModelWithCorners ℝ E H) :
    Opens.IsBasis {V : Opens H | RelativelyConvex I (V : Set H)} := by
  rw [Opens.isBasis_iff_nbhd]; intro W y hyW
  have hyI : I y ∈ I.symm ⁻¹' (W : Set H) := by
    simpa only [mem_preimage, I.left_inv] using (SetLike.mem_coe.mpr hyW)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (W.isOpen.preimage I.continuous_symm) (I y) hyI
  refine ⟨⟨I ⁻¹' Metric.ball (I y) r, Metric.isOpen_ball.preimage I.continuous⟩,
    RelativelyConvex.ball_preimage I (I y) r,
    show I y ∈ Metric.ball (I y) r from Metric.mem_ball_self hr, fun z hz ↦ ?_⟩
  change z ∈ (W : Set H); simpa only [mem_preimage, I.left_inv] using hball hz
end RelativelyConvex

/-- **Model-space bootstrap.** On a finite-dimensional model `H` for `I : ModelWithCorners ℝ E H`,
a property `P : Opens H → Prop` holds on every open subset `W : Opens H` as soon as it holds on
`⊥`, on every relatively convex open subset `V : Opens H`, and passes binary Mayer–Vietoris and
countable disjoint unions. -/
theorem opens_model_bootstrap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (P : Opens H → Prop)
    (hbot : P ⊥) (hconvex : ∀ V : Opens H, Convex ℝ (I '' (V : Set H)) → P V)
    (hsup : ∀ U V : Opens H, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hiSup_disjoint : ∀ U : ℕ → Opens H, Pairwise (Disjoint on U) → (∀ m, P (U m)) →
      P (⨆ m, U m)) : ∀ W : Opens H, P W := by
  have := I.isClosedEmbedding.toIsEmbedding.t2Space
  have := I.locallyCompactSpace; have := I.secondCountableTopology
  exact opens_induction_of_basis I P {V : Opens H | RelativelyConvex I (V : Set H)}
    (RelativelyConvex.isBasis_opens I) (fun U hU V hV ↦ hU.inter hV) hbot
    (fun V hV ↦ hconvex V hV.2) hsup hiSup_disjoint

private def chartOpensDiffeomorph {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (x : M) (W : Opens M) :
    (⟨(chartAt H x).source ∩ (W : Set M),
      (chartAt H x).open_source.inter W.isOpen⟩ : Opens M) ≃ₘ⟮I, I⟯
    (⟨(chartAt H x).target ∩ (chartAt H x).symm ⁻¹' (W : Set M),
      (chartAt H x).isOpen_inter_preimage_symm W.isOpen⟩ : Opens H) where
  toFun u := ⟨chartAt H x u.val, ⟨(chartAt H x).map_source u.property.1,
    by simpa [(chartAt H x).left_inv u.property.1] using u.property.2⟩⟩
  invFun v := ⟨(chartAt H x).symm v.val, ⟨(chartAt H x).map_target v.property.1, v.property.2⟩⟩
  left_inv u := Subtype.ext ((chartAt H x).left_inv u.property.1)
  right_inv v := Subtype.ext ((chartAt H x).right_inv v.property.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (contMDiffOn_chart (I := I) (x := x)).comp_contMDiff contMDiff_subtypeVal fun u ↦ u.property.1
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (contMDiffOn_chart_symm (I := I) (x :=
        x)).comp_contMDiff contMDiff_subtypeVal fun v ↦ v.property.1

/-- **Universe-independent convex-model bootstrap on open subsets.** To establish `P_M W` for every
open subset `W` of a Hausdorff σ-compact finite-dimensional `C^∞` manifold `M` modelled on `I`, it
suffices to verify Mayer–Vietoris gluing and countable disjoint unions on `Opens H` and `Opens M`,
diffeomorphism invariance between `Opens M` and `Opens H`, and `P_H V` on relatively convex open
subsets `V : Opens H`. -/
theorem opens_bootstrap_of_convex_model {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (P_H : Opens H → Prop) (P_M : Opens M → Prop)
    (hbot_H : P_H ⊥) (hconvex_H : ∀ V : Opens H, Convex ℝ (I '' (V : Set H)) → P_H V)
    (hsup_H : ∀ U V : Opens H, P_H U → P_H V → P_H (U ⊓ V) → P_H (U ⊔ V))
    (hiSup_H : ∀ U : ℕ → Opens H, Pairwise (Disjoint on U) → (∀ m, P_H (U m)) → P_H (⨆ m, U m))
    (hbot_M : P_M ⊥)
    (hdiffeo : ∀ (U : Opens M) (V : Opens H), Nonempty (U ≃ₘ⟮I, I⟯ V) → P_H V → P_M U)
    (hsup_M : ∀ U V : Opens M, P_M U → P_M V → P_M (U ⊓ V) → P_M (U ⊔ V))
    (hiSup_M : ∀ U : ℕ → Opens M, Pairwise (Disjoint on U) → (∀ m, P_M (U m)) → P_M (⨆ m, U m)) :
    ∀ W : Opens M, P_M W := by
  have hP_H := opens_model_bootstrap I P_H hbot_H hconvex_H hsup_H hiSup_H
  let B : Set (Opens M) := {U : Opens M | ∃ V : Opens H, Nonempty (U ≃ₘ⟮I, I⟯ V)}
  have hnbhd : ∀ {W : Opens M} {x : M}, x ∈ W → ∃ U ∈ B, x ∈ U ∧ U ≤ W := fun {W x} hxW ↦
    ⟨⟨(chartAt H x).source ∩ (W : Set M), (chartAt H x).open_source.inter W.isOpen⟩,
      ⟨_, ⟨chartOpensDiffeomorph x W⟩⟩, ⟨mem_chart_source H x, hxW⟩, fun _ hy ↦ hy.2⟩
  have hB_inf : ∀ U₁ ∈ B, ∀ U₂ ∈ B, U₁ ⊓ U₂ ∈ B := by
    rintro U₁ ⟨V₁, ⟨Φ⟩⟩ U₂ -; let U₁₂ := Φ.opensImage (opensComapSubtype U₁ (U₁ ⊓ U₂))
    exact ⟨opensMapSubtype V₁ U₁₂, ⟨((opensSubtypeEquiv (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).trans
      (Φ.restrictToOpensImage (opensComapSubtype U₁ (U₁ ⊓ U₂)))).trans
      (opensMapSubtypeDiffeomorph V₁ U₁₂)⟩⟩
  exact opens_induction_of_forall_mem I P_M B hnbhd hB_inf hbot_M
    (fun U ⟨V, ⟨Φ⟩⟩ ↦ hdiffeo U V ⟨Φ⟩ (hP_H V)) hsup_M hiSup_M

/-- **Boundaryless open-cover bootstrap from `EuclideanSpace`.** On a Hausdorff σ-compact
finite-dimensional boundaryless `C^∞` manifold `M`, any property `P : Opens M → Prop` linked by
diffeomorphism invariance to a property `P₀` on `Opens (EuclideanSpace ℝ (Fin d))` holds on all
open subsets of `M` provided `P₀` holds on `⊤` (and on `⊥`), and both `P₀` and `P` satisfy
binary Mayer–Vietoris gluing and countable disjoint unions. -/
theorem opens_bootstrap_of_euclideanSpace {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M]
    (P₀ : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → Prop) (P : Opens M → Prop)
    (hbot₀ : P₀ ⊥) (htop₀ : P₀ ⊤)
    (hdiffeo₀ : ∀ U V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      Nonempty (U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯ V) → P₀ V → P₀ U)
    (hsup₀ : ∀ U V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      P₀ U → P₀ V → P₀ (U ⊓ V) → P₀ (U ⊔ V))
    (hiSup₀ : ∀ U : ℕ → Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      Pairwise (Disjoint on U) → (∀ m, P₀ (U m)) → P₀ (⨆ m, U m)) (hbot : P ⊥)
    (hdiffeo : ∀ (U : Opens M) (W : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
      Nonempty (U ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯ W) → P₀ W → P U)
    (hsup : ∀ U V : Opens M, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hiSup : ∀ U : ℕ → Opens M, Pairwise (Disjoint on U) → (∀ m, P (U m)) → P (⨆ m, U m)) :
    ∀ Ω : Opens M, P Ω := by
  let d := Module.finrank ℝ E; let E₀ := EuclideanSpace ℝ (Fin d); let I₀ := 𝓘(ℝ, E₀)
  let B₀ : Set (Opens E₀) := {U : Opens E₀ | U = ⊥ ∨ ∃ B : OpenBox d, U = B.toOpens}
  have hB₀_nbhd : Opens.IsBasis B₀ := by
    rw [Opens.isBasis_iff_nbhd]; intro W x hxW
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp W.isOpen x hxW
    let δ : ℝ := r / ((d : ℝ) + 1); have hδ : 0 < δ := div_pos hr (by positivity)
    let B : OpenBox d := ⟨fun i ↦ x i - δ, fun i ↦ x i + δ, fun i ↦ by linarith⟩
    refine ⟨B.toOpens, Or.inr ⟨B, rfl⟩,
      (B.mem_toOpens x).mpr fun i ↦ ⟨by linarith, by linarith⟩, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]; refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (i : Fin d) : ‖(y - x) i‖ ^ 2 ≤ δ ^ 2 := by
      have hyi := (B.mem_toOpens y).mp hy i
      have habs : |y i - x i| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      simpa only [sq_abs] using (sq_lt_sq' (by linarith [abs_nonneg (y i - x i)]) habs).le
    calc ∑ i : Fin d, ‖(y - x) i‖ ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (d : ℝ) * δ ^ 2 := by simp
      _ < ((d : ℝ) + 1) ^ 2 * δ ^ 2 :=
        mul_lt_mul_of_pos_right (by nlinarith : (d : ℝ) < ((d : ℝ) + 1) ^ 2) (sq_pos_of_pos hδ)
      _ = r ^ 2 := by
        have hne : (d : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [δ]; field_simp [hne]
  have hB₀_inf : ∀ U ∈ B₀, ∀ V ∈ B₀, U ⊓ V ∈ B₀ := by
    rintro U (rfl | ⟨B₁, rfl⟩) V (rfl | ⟨B₂, rfl⟩)
    exacts [Or.inl (bot_inf_eq _), Or.inl (bot_inf_eq _), Or.inl (inf_bot_eq _),
      B₁.inf_eq_bot_or_exists B₂ |>.elim Or.inl fun ⟨B₃, h⟩ ↦ Or.inr ⟨B₃, h⟩]
  have hB₀_base : ∀ U ∈ B₀, P₀ U := by
    rintro U (rfl | ⟨B, rfl⟩)
    · exact hbot₀
    · exact hdiffeo₀ B.toOpens ⊤
        ⟨B.diffeomorphEuclidean.symm.trans (Diffeomorph.ofTop (⊤ : Opens E₀) rfl).symm⟩ htop₀
  have hP₀ := opens_induction_of_basis I₀ P₀ B₀ hB₀_nbhd hB₀_inf hbot₀ hB₀_base hsup₀ hiSup₀
  let B_M : Set (Opens M) := {U : Opens M | ∃ W : Opens E₀, Nonempty (U ≃ₘ⟮I, I₀⟯ W)}
  have hnbhd_M : ∀ {W : Opens M} {x : M}, x ∈ W → ∃ U ∈ B_M, x ∈ U ∧ U ≤ W := fun {W x} hxW ↦ by
    obtain ⟨U₀, hxU₀, ⟨Φ⟩⟩ := exists_opens_diffeomorph_euclideanSpace (I := I) (n := ⊤)
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    let U := U₀ ⊓ W; let U' : Opens U₀ := opensComapSubtype U₀ U
    exact ⟨U, ⟨Φ.opensImage U', ⟨(opensSubtypeEquiv (inf_le_left : U ≤ U₀)).trans
      (Φ.restrictToOpensImage U')⟩⟩, ⟨hxU₀, hxW⟩, inf_le_right⟩
  have hB_M_inf : ∀ U₁ ∈ B_M, ∀ U₂ ∈ B_M, U₁ ⊓ U₂ ∈ B_M := by
    rintro U₁ ⟨W₁, ⟨Φ⟩⟩ U₂ -; let W₁₂ : Opens W₁ := Φ.opensImage (opensComapSubtype U₁ (U₁ ⊓ U₂))
    exact ⟨opensMapSubtype W₁ W₁₂, ⟨((opensSubtypeEquiv (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).trans
      (Φ.restrictToOpensImage (opensComapSubtype U₁ (U₁ ⊓ U₂)))).trans
      (opensMapSubtypeDiffeomorph W₁ W₁₂)⟩⟩
  exact opens_induction_of_forall_mem I P B_M hnbhd_M hB_M_inf hbot
    (fun U ⟨W, ⟨Φ⟩⟩ ↦ hdiffeo U W ⟨Φ⟩ (hP₀ W)) hsup hiSup

/-- **Boundaryless manifold bootstrap from `EuclideanSpace`.** A diffeomorphism-invariant property
`Q` of boundaryless Hausdorff σ-compact finite-dimensional `C^∞` manifolds holds for `M` if it
holds on `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`, on empty manifolds, and is closed under
two-set Mayer–Vietoris covers and countable pairwise-disjoint open decompositions. -/
theorem manifold_bootstrap_of_euclideanSpace {E H M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M]
    (Q : ∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
      [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') (N : Type) [TopologicalSpace N]
      [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] [SigmaCompactSpace N]
      [BoundarylessManifold I' N], Prop)
    (hdiffeo : ∀ {E₁ H₁ E₂ H₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [FiniteDimensional ℝ E₁] [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
      (I₂ : ModelWithCorners ℝ E₂ H₂) (N₁ N₂ : Type) [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
      [IsManifold I₁ ∞ N₁] [T2Space N₁] [SigmaCompactSpace N₁] [BoundarylessManifold I₁ N₁]
      [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂] [T2Space N₂]
      [SigmaCompactSpace N₂] [BoundarylessManifold I₂ N₂],
      Nonempty (N₁ ≃ₘ⟮I₁, I₂⟯ N₂) → Q I₂ N₂ → Q I₁ N₁)
    (hempty : ∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [FiniteDimensional ℝ E'] [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
      (N : Type) [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N], IsEmpty N → Q I' N)
    (hE : Q 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hmv : ∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
      [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') (N : Type) [TopologicalSpace N]
      [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] [SigmaCompactSpace N]
      [BoundarylessManifold I' N] (U V : Opens N), U ⊔ V = ⊤ →
      (let _ := sigmaCompactSpace_opens I' U; Q I' ↥U) →
      (let _ := sigmaCompactSpace_opens I' V; Q I' ↥V) →
      (let _ := sigmaCompactSpace_opens I' (U ⊓ V); Q I' ↥(U ⊓ V)) → Q I' N)
    (hdisjoint : ∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [FiniteDimensional ℝ E'] [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
      (N : Type) [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N] (U : ℕ → Opens N),
      Pairwise (Disjoint on U) → (⨆ m, U m = ⊤) →
      (∀ m, let _ := sigmaCompactSpace_opens I' (U m); Q I' ↥(U m)) → Q I' N) : Q I M := by
  let E₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)); let I₀ := 𝓘(ℝ, E₀)
  have hcl_sup : ∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [FiniteDimensional ℝ E'] [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') (N : Type)
      [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N] (U V : Opens N),
      (let _ := sigmaCompactSpace_opens I' U; Q I' ↥U) →
      (let _ := sigmaCompactSpace_opens I' V; Q I' ↥V) →
      (let _ := sigmaCompactSpace_opens I' (U ⊓ V); Q I' ↥(U ⊓ V)) →
      (let _ := sigmaCompactSpace_opens I' (U ⊔ V); Q I' ↥(U ⊔ V)) := by
    intro E' H' _ _ _ _ I' N _ _ _ _ _ _ U V hU hV hUV
    let W := U ⊔ V; let U' := opensComapSubtype W U; let V' := opensComapSubtype W V
    let _ := sigmaCompactSpace_opens I' W; let _ := sigmaCompactSpace_opens I' U
    let _ := sigmaCompactSpace_opens I' V; let _ := sigmaCompactSpace_opens I' (U ⊓ V)
    let _ := sigmaCompactSpace_opens I' U'; let _ := sigmaCompactSpace_opens I' V'
    let _ := sigmaCompactSpace_opens I' (U' ⊓ V')
    have htop : U' ⊔ V' = ⊤ := by
      ext x; change ((x : N) ∈ U ∨ (x : N) ∈ V) ↔ True; simpa using Opens.mem_sup.mp x.property
    exact hmv I' ↥W U' V' htop
      (hdiffeo I' I' ↥U' ↥U ⟨(opensSubtypeEquiv (le_sup_left : U ≤ W)).symm⟩ hU)
      (hdiffeo I' I' ↥V' ↥V ⟨(opensSubtypeEquiv (le_sup_right : V ≤ W)).symm⟩ hV)
      (hdiffeo I' I' ↥(U' ⊓ V') ↥(U ⊓ V)
        ⟨(opensSubtypeEquiv (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).symm⟩ hUV)
  have hcl_iSup : ∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [FiniteDimensional ℝ E'] [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') (N : Type)
      [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N] (U : ℕ → Opens N),
      Pairwise (Disjoint on U) → (∀ m, let _ := sigmaCompactSpace_opens I' (U m); Q I' ↥(U m)) →
      (let _ := sigmaCompactSpace_opens I' (⨆ m, U m); Q I' ↥(⨆ m, U m)) := by
    intro E' H' _ _ _ _ I' N _ _ _ _ _ _ U hUd hU
    let W := ⨆ m, U m; let U' (m : ℕ) := opensComapSubtype W (U m)
    let _ := sigmaCompactSpace_opens I' W
    have htop : ⨆ m, U' m = ⊤ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦
        let ⟨m, hm⟩ := Opens.mem_iSup.mp x.property; Opens.mem_iSup.mpr ⟨m, hm⟩⟩
    exact hdisjoint I' ↥W U' (pairwise_disjoint_opensComapSubtype W hUd) htop fun m ↦
      let _ := sigmaCompactSpace_opens I' (U m); let _ := sigmaCompactSpace_opens I' (U' m)
      hdiffeo I' I' ↥(U' m) ↥(U m) ⟨(opensSubtypeEquiv (le_iSup U m)).symm⟩ (hU m)
  have htop₀ : let _ := sigmaCompactSpace_opens I₀ (⊤ : Opens E₀); Q I₀ ↥(⊤ : Opens E₀) :=
    let _ := sigmaCompactSpace_opens I₀ (⊤ : Opens E₀)
    hdiffeo I₀ I₀ ↥(⊤ : Opens E₀) E₀ ⟨Diffeomorph.ofTop (⊤ : Opens E₀) rfl⟩ hE
  have htop := opens_bootstrap_of_euclideanSpace I
    (fun W ↦ let _ := sigmaCompactSpace_opens I₀ W; Q I₀ ↥W)
    (fun W ↦ let _ := sigmaCompactSpace_opens I W; Q I ↥W)
    (let _ := sigmaCompactSpace_opens I₀ (⊥ : Opens E₀); hempty I₀ _ ⟨fun x ↦ x.property⟩) htop₀
    (fun U V hUV hV ↦ let _ := sigmaCompactSpace_opens I₀ U; let _ := sigmaCompactSpace_opens I₀ V
      hdiffeo I₀ I₀ ↥U ↥V hUV hV) (hcl_sup I₀ E₀) (hcl_iSup I₀ E₀)
    (let _ := sigmaCompactSpace_opens I (⊥ : Opens M); hempty I _ ⟨fun x ↦ x.property⟩)
    (fun U W hUW hW ↦ let _ := sigmaCompactSpace_opens I U; let _ := sigmaCompactSpace_opens I₀ W
      hdiffeo I I₀ ↥U ↥W hUW hW) (hcl_sup I M) (hcl_iSup I M) ⊤
  let _ := sigmaCompactSpace_opens I (⊤ : Opens M)
  exact hdiffeo I I M ↥(⊤ : Opens M) ⟨(Diffeomorph.ofTop (⊤ : Opens M) rfl).symm⟩ htop

/-- **Universe-polymorphic boundaryless manifold bootstrap from the model normed space `E`.**
For any universe `u` and boundaryless Hausdorff σ-compact finite-dimensional `C^∞` manifold `M`
modelled on `I : ModelWithCorners ℝ E H`, a diffeomorphism-invariant property `Q` reduces to `E`
(over `𝓘(ℝ, E)`), empty manifolds, binary Mayer–Vietoris, and countable disjoint unions. -/
theorem manifold_bootstrap_of_normedSpace {E H M : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M]
    (Q : ∀ {H' : Type u} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') (N : Type u)
      [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N], Prop)
    (hdiffeo : ∀ {H₁ H₂ : Type u} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E H₁)
      [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E H₂) (N₁ N₂ : Type u) [TopologicalSpace N₁]
      [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [T2Space N₁] [SigmaCompactSpace N₁]
      [BoundarylessManifold I₁ N₁] [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]
      [T2Space N₂] [SigmaCompactSpace N₂] [BoundarylessManifold I₂ N₂],
      Nonempty (N₁ ≃ₘ⟮I₁, I₂⟯ N₂) → Q I₂ N₂ → Q I₁ N₁)
    (hempty : ∀ {H' : Type u} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') (N : Type u)
      [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N], IsEmpty N → Q I' N) (hE : Q 𝓘(ℝ, E) E)
    (hmv : ∀ {H' : Type u} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') (N : Type u)
      [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N] (U V : Opens N), U ⊔ V = ⊤ →
      (let _ := sigmaCompactSpace_opens I' U; Q I' ↥U) →
      (let _ := sigmaCompactSpace_opens I' V; Q I' ↥V) →
      (let _ := sigmaCompactSpace_opens I' (U ⊓ V); Q I' ↥(U ⊓ V)) → Q I' N)
    (hdisjoint : ∀ {H' : Type u} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H') (N : Type u)
      [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N] (U : ℕ → Opens N),
      Pairwise (Disjoint on U) → (⨆ m, U m = ⊤) →
      (∀ m, let _ := sigmaCompactSpace_opens I' (U m); Q I' ↥(U m)) → Q I' N) : Q I M := by
  let E₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)); let I₀ := 𝓘(ℝ, E₀)
  let ΦE : E₀ ≃ₘ⟮I₀, 𝓘(ℝ, E)⟯ E := (toEuclidean (E := E)).symm.toDiffeomorph
  let P₀ : Opens E₀ → Prop := fun W ↦
    let _ := sigmaCompactSpace_opens 𝓘(ℝ, E) (ΦE.opensImage W); Q 𝓘(ℝ, E) ↥(ΦE.opensImage W)
  have hdiffeo₀ (U V : Opens E₀) (hUV : Nonempty (U ≃ₘ⟮I₀, I₀⟯ V)) (hV : P₀ V) : P₀ U :=
    let ⟨Ψ⟩ := hUV; let _ := sigmaCompactSpace_opens 𝓘(ℝ, E) (ΦE.opensImage U)
    let _ := sigmaCompactSpace_opens 𝓘(ℝ, E) (ΦE.opensImage V)
    hdiffeo 𝓘(ℝ, E) 𝓘(ℝ, E) ↥(ΦE.opensImage U) ↥(ΦE.opensImage V)
      ⟨((ΦE.restrictToOpensImage U).symm.trans Ψ).trans (ΦE.restrictToOpensImage V)⟩ hV
  have hcl_sup : ∀ {H' : Type u} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H')
      (N : Type u) [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N] (U V : Opens N),
      (let _ := sigmaCompactSpace_opens I' U; Q I' ↥U) →
      (let _ := sigmaCompactSpace_opens I' V; Q I' ↥V) →
      (let _ := sigmaCompactSpace_opens I' (U ⊓ V); Q I' ↥(U ⊓ V)) →
      (let _ := sigmaCompactSpace_opens I' (U ⊔ V); Q I' ↥(U ⊔ V)) := by
    intro H' _ I' N _ _ _ _ _ _ U V hU hV hUV
    let W := U ⊔ V; let U' := opensComapSubtype W U; let V' := opensComapSubtype W V
    let _ := sigmaCompactSpace_opens I' W; let _ := sigmaCompactSpace_opens I' U
    let _ := sigmaCompactSpace_opens I' V; let _ := sigmaCompactSpace_opens I' (U ⊓ V)
    let _ := sigmaCompactSpace_opens I' U'; let _ := sigmaCompactSpace_opens I' V'
    let _ := sigmaCompactSpace_opens I' (U' ⊓ V')
    have htop : U' ⊔ V' = ⊤ := by
      ext x; change ((x : N) ∈ U ∨ (x : N) ∈ V) ↔ True; simpa using Opens.mem_sup.mp x.property
    exact hmv I' ↥W U' V' htop
      (hdiffeo I' I' ↥U' ↥U ⟨(opensSubtypeEquiv (le_sup_left : U ≤ W)).symm⟩ hU)
      (hdiffeo I' I' ↥V' ↥V ⟨(opensSubtypeEquiv (le_sup_right : V ≤ W)).symm⟩ hV)
      (hdiffeo I' I' ↥(U' ⊓ V') ↥(U ⊓ V)
        ⟨(opensSubtypeEquiv (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).symm⟩ hUV)
  have hcl_iSup : ∀ {H' : Type u} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E H')
      (N : Type u) [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
      [SigmaCompactSpace N] [BoundarylessManifold I' N] (U : ℕ → Opens N),
      Pairwise (Disjoint on U) → (∀ m, let _ := sigmaCompactSpace_opens I' (U m); Q I' ↥(U m)) →
      (let _ := sigmaCompactSpace_opens I' (⨆ m, U m); Q I' ↥(⨆ m, U m)) := by
    intro H' _ I' N _ _ _ _ _ _ U hUd hU
    let W := ⨆ m, U m; let U' (m : ℕ) := opensComapSubtype W (U m)
    let _ := sigmaCompactSpace_opens I' W
    have htop : ⨆ m, U' m = ⊤ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦
        let ⟨m, hm⟩ := Opens.mem_iSup.mp x.property; Opens.mem_iSup.mpr ⟨m, hm⟩⟩
    exact hdisjoint I' ↥W U' (pairwise_disjoint_opensComapSubtype W hUd) htop fun m ↦
      let _ := sigmaCompactSpace_opens I' (U m); let _ := sigmaCompactSpace_opens I' (U' m)
      hdiffeo I' I' ↥(U' m) ↥(U m) ⟨(opensSubtypeEquiv (le_iSup U m)).symm⟩ (hU m)
  have himg_sup (U V : Opens E₀) : ΦE.opensImage (U ⊔ V) = ΦE.opensImage U ⊔ ΦE.opensImage V :=
    SetLike.ext fun _ ↦ by simp only [Diffeomorph.mem_opensImage, Opens.mem_sup]
  have himg_inf (U V : Opens E₀) : ΦE.opensImage (U ⊓ V) = ΦE.opensImage U ⊓ ΦE.opensImage V :=
    SetLike.ext fun _ ↦ by simp only [Diffeomorph.mem_opensImage, Opens.mem_inf]
  have htop₀ : P₀ ⊤ := let _ := sigmaCompactSpace_opens 𝓘(ℝ, E) (ΦE.opensImage ⊤)
    hdiffeo 𝓘(ℝ, E) 𝓘(ℝ, E) ↥(ΦE.opensImage ⊤) E
      ⟨((ΦE.restrictToOpensImage ⊤).symm.trans (Diffeomorph.ofTop (⊤ : Opens E₀) rfl)).trans ΦE⟩ hE
  have htop := opens_bootstrap_of_euclideanSpace I P₀
    (fun W ↦ let _ := sigmaCompactSpace_opens I W; Q I ↥W)
    (by let _ := sigmaCompactSpace_opens 𝓘(ℝ, E) (ΦE.opensImage ⊥)
        exact hempty 𝓘(ℝ, E) _ ⟨fun x ↦ ((ΦE.mem_opensImage ⊥ x).mp x.property)⟩) htop₀ hdiffeo₀
    (fun U V hU hV hUV ↦ by
      change P₀ (U ⊔ V); dsimp only [P₀] at hU hV hUV ⊢; rw [himg_sup]
      refine hcl_sup 𝓘(ℝ, E) E _ _ hU hV ?_; rwa [← himg_inf])
    (fun U hUd hU ↦ by
      have hUd' : Pairwise (Disjoint on fun m ↦ ΦE.opensImage (U m)) := fun i j hij ↦ by
        rw [Function.onFun, disjoint_iff, ← himg_inf, (hUd hij).eq_bot]
        exact SetLike.ext fun _ ↦ by simp
      change P₀ (⨆ m, U m); dsimp only [P₀] at hU ⊢
      rw [show ΦE.opensImage (⨆ m, U m) = ⨆ m, ΦE.opensImage (U m) from
        SetLike.ext fun _ ↦ by simp only [Diffeomorph.mem_opensImage, Opens.mem_iSup]]
      exact hcl_iSup 𝓘(ℝ, E) E _ hUd' hU)
    (let _ := sigmaCompactSpace_opens I (⊥ : Opens M); hempty I _ ⟨fun x ↦ x.property⟩)
    (fun U W ⟨Ψ⟩ hW ↦ let _ := sigmaCompactSpace_opens I U
      let _ := sigmaCompactSpace_opens 𝓘(ℝ, E) (ΦE.opensImage W)
      hdiffeo I 𝓘(ℝ, E) ↥U ↥(ΦE.opensImage W)
        ⟨Ψ.trans (ΦE.restrictToOpensImage W)⟩ hW) (hcl_sup I M) (hcl_iSup I M) ⊤
  let _ := sigmaCompactSpace_opens I (⊤ : Opens M)
  exact hdiffeo I I M ↥(⊤ : Opens M) ⟨(Diffeomorph.ofTop (⊤ : Opens M) rfl).symm⟩ htop
end ModelAndEuclidean
end Manifold.DeRham
