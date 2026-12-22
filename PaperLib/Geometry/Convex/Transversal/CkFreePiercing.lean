module

public import PaperLib.Geometry.Convex.Transversal.Basic
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Card

/-!
# Line Piercing of $C_k$-Free Convex Families

Definitions and foundational properties for Helly-type line transversal properties, families of
tight triples, cyclic convex $C_k$-configurations, $C_k$-free families, and the planar $C_k$-free
line piercing conjecture over real vector spaces and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.HasLineTransversalProperty`: every `r`-tuple of sets in a family admits a line
  transversal, bridged to `Convex.HasLineTransversal`.
- `Convex.IsFamilyOfTightTriples`: families in which every triple has pairwise union convex
  hulls with nonempty common intersection.
- `Convex.ckCyclicSucc`, `Convex.IsCkConfig`, `Convex.IsCkFree`: cyclic $C_k$-configurations for
  `k = 3` (non-tight pairwise disjoint triples) and `k ≥ 4` (pairwise disjointness of convex hulls
  of non-adjacent cyclic pairs), and $C_k$-free families.
- `Convex.ckFreePiercingNumber`, `Convex.CkFreePiercingConjecture`: the planar $C_k$-free line
  piercing number for convex bodies and the conjecture that it equals `⌈k / 2⌉` for all `k ≥ 4`.

## References

* Daniel McGinnis, *Piercing families of convex sets in the plane that avoid a certain subfamily
  with lines*, arXiv:2204.10490 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Function

namespace Convex

private lemma affineEquiv_image_convexHull {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (e : E ≃ᵃ[ℝ] E') (s : Set E) :
    e '' convexHull ℝ s = convexHull ℝ (e '' s) := by
  simpa only [AffineEquiv.coe_toAffineMap] using e.toAffineMap.image_convexHull s

private lemma tightTriple_image_affineEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {F₁ F₂ F₃ : Set E} (e : E ≃ᵃ[ℝ] E')
    (h : (convexHull ℝ (F₁ ∪ F₂) ∩ convexHull ℝ (F₂ ∪ F₃) ∩
      convexHull ℝ (F₃ ∪ F₁)).Nonempty) :
    (convexHull ℝ (e '' F₁ ∪ e '' F₂) ∩ convexHull ℝ (e '' F₂ ∪ e '' F₃) ∩
      convexHull ℝ (e '' F₃ ∪ e '' F₁)).Nonempty := by
  obtain ⟨x, ⟨hx₁₂, hx₂₃⟩, hx₃₁⟩ := h
  refine ⟨e x, ⟨?_, ?_⟩, ?_⟩
  · rw [← Set.image_union, ← affineEquiv_image_convexHull]
    exact Set.mem_image_of_mem e hx₁₂
  · rw [← Set.image_union, ← affineEquiv_image_convexHull]
    exact Set.mem_image_of_mem e hx₂₃
  · rw [← Set.image_union, ← affineEquiv_image_convexHull]
    exact Set.mem_image_of_mem e hx₃₁

private lemma tightTriple_image_affineEquiv_iff {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (e : E ≃ᵃ[ℝ] E') (F₁ F₂ F₃ : Set E) :
    (convexHull ℝ (e '' F₁ ∪ e '' F₂) ∩ convexHull ℝ (e '' F₂ ∪ e '' F₃) ∩
      convexHull ℝ (e '' F₃ ∪ e '' F₁)).Nonempty ↔
    (convexHull ℝ (F₁ ∪ F₂) ∩ convexHull ℝ (F₂ ∪ F₃) ∩
      convexHull ℝ (F₃ ∪ F₁)).Nonempty := by
  refine ⟨fun h ↦ ?_, fun h ↦ tightTriple_image_affineEquiv e h⟩
  have hb := tightTriple_image_affineEquiv e.symm h
  simpa [Set.image_image] using hb

/-! ### 1. Helly-type line transversal properties and families of tight triples -/

section TransversalProperties

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A family `ℱ` has the `r`-line transversal property if every `r`-tuple of members of `ℱ` can be
pierced by a single line. -/
def HasLineTransversalProperty (r : ℕ) (ℱ : Set (Set E)) : Prop :=
  ∀ G : Fin r → Set E, (∀ i, G i ∈ ℱ) →
    ∃ L : Fin 1 → AffineSubspace ℝ E,
      (∀ i, Module.finrank ℝ (L i).direction = 1) ∧
      ∀ F ∈ Set.range G, ∃ i, (F ∩ (L i : Set E)).Nonempty

theorem hasLineTransversalProperty_def (r : ℕ) (ℱ : Set (Set E)) :
    HasLineTransversalProperty r ℱ =
      (∀ G : Fin r → Set E, (∀ i, G i ∈ ℱ) →
        ∃ L : Fin 1 → AffineSubspace ℝ E,
          (∀ i, Module.finrank ℝ (L i).direction = 1) ∧
          ∀ F ∈ Set.range G, ∃ i, (F ∩ (L i : Set E)).Nonempty) := (rfl)

theorem hasLineTransversalProperty_iff {r : ℕ} {ℱ : Set (Set E)} :
    HasLineTransversalProperty r ℱ ↔
      ∀ G : Fin r → Set E, (∀ i, G i ∈ ℱ) →
        ∃ L : Fin 1 → AffineSubspace ℝ E,
          (∀ i, Module.finrank ℝ (L i).direction = 1) ∧
          ∀ F ∈ Set.range G, ∃ i, (F ∩ (L i : Set E)).Nonempty := Iff.rfl

/-- Characterization of `HasLineTransversalProperty` in terms of `Convex.HasLineTransversal`. -/
theorem hasLineTransversalProperty_iff_hasLineTransversal {r : ℕ} {ℱ : Set (Set E)} :
    HasLineTransversalProperty r ℱ ↔
      ∀ G : Fin r → Set E, (∀ i, G i ∈ ℱ) → HasLineTransversal G := by
  rw [hasLineTransversalProperty_iff]
  refine forall₂_congr fun G _ ↦ ?_
  rw [hasLineTransversal_iff]
  constructor
  · rintro ⟨L, hdim, hhit⟩
    refine ⟨L 0, hdim 0, fun j ↦ ?_⟩
    obtain ⟨i, hi⟩ := hhit (G j) ⟨j, rfl⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    exact hi
  · rintro ⟨L, hdim, hhit⟩
    refine ⟨fun _ ↦ L, fun _ ↦ hdim, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact ⟨0, hhit j⟩

/-- Passing to a subfamily preserves the `r`-line transversal property. -/
theorem HasLineTransversalProperty.mono {r : ℕ} {ℱ ℱ' : Set (Set E)}
    (h : HasLineTransversalProperty r ℱ) (hℱ : ℱ' ⊆ ℱ) :
    HasLineTransversalProperty r ℱ' :=
  fun G hG ↦ h G fun i ↦ hℱ (hG i)

/-- A family `ℱ` is a family of tight triples if every three members of `ℱ` have pairwise union
convex hulls with nonempty common intersection. -/
def IsFamilyOfTightTriples (ℱ : Set (Set E)) : Prop :=
  ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∀ F₃ ∈ ℱ,
    (convexHull ℝ (F₁ ∪ F₂) ∩ convexHull ℝ (F₂ ∪ F₃) ∩ convexHull ℝ (F₃ ∪ F₁)).Nonempty

theorem isFamilyOfTightTriples_def (ℱ : Set (Set E)) :
    IsFamilyOfTightTriples ℱ =
      (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∀ F₃ ∈ ℱ,
        (convexHull ℝ (F₁ ∪ F₂) ∩ convexHull ℝ (F₂ ∪ F₃) ∩
          convexHull ℝ (F₃ ∪ F₁)).Nonempty) := (rfl)

theorem isFamilyOfTightTriples_iff {ℱ : Set (Set E)} :
    IsFamilyOfTightTriples ℱ ↔
      ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∀ F₃ ∈ ℱ,
        (convexHull ℝ (F₁ ∪ F₂) ∩ convexHull ℝ (F₂ ∪ F₃) ∩
          convexHull ℝ (F₃ ∪ F₁)).Nonempty := Iff.rfl

/-- Passing to a subfamily preserves being a family of tight triples. -/
theorem IsFamilyOfTightTriples.mono {ℱ ℱ' : Set (Set E)}
    (h : IsFamilyOfTightTriples ℱ) (hℱ : ℱ' ⊆ ℱ) : IsFamilyOfTightTriples ℱ' :=
  fun F₁ h₁ F₂ h₂ F₃ h₃ ↦ h F₁ (hℱ h₁) F₂ (hℱ h₂) F₃ (hℱ h₃)

end TransversalProperties

/-! ### 2. Cyclic configurations and $C_k$-free families -/

section CkFree

/-- Cyclic successor on `Fin k` for `C_k`-configurations. -/
@[expose] def ckCyclicSucc {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem ckCyclicSucc_def {k : ℕ} (i : Fin k) :
    ckCyclicSucc i = ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := (rfl)

@[simp, grind =]
theorem ckCyclicSucc_val {k : ℕ} (i : Fin k) :
    (ckCyclicSucc i).val = (i.val + 1) % k := (rfl)

@[simp]
theorem ckCyclicSucc_eq_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) :
    ckCyclicSucc i = i + 1 := by
  ext
  simp [ckCyclicSucc_val, Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < k)]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A `k`-tuple `F` of sets in `E` forms a `C_k`-configuration if:
- for `k = 3`, `F` is injective, pairwise disjoint, and not a tight triple;
- for `k ≥ 4`, `F` is injective and any two vertex-disjoint cyclic edges `{i, ckCyclicSucc i}`
  and `{j, ckCyclicSucc j}` have disjoint pair convex hulls `conv(F i ∪ F (ckCyclicSucc i))` and
  `conv(F j ∪ F (ckCyclicSucc j))`;
- for `k < 3`, `False`. -/
def IsCkConfig (k : ℕ) (F : Fin k → Set E) : Prop :=
  if hk3 : k = 3 then
    Function.Injective F ∧ Pairwise (Disjoint on F) ∧
      ¬ (convexHull ℝ (F ⟨0, by omega⟩ ∪ F ⟨1, by omega⟩) ∩
          convexHull ℝ (F ⟨1, by omega⟩ ∪ F ⟨2, by omega⟩) ∩
          convexHull ℝ (F ⟨2, by omega⟩ ∪ F ⟨0, by omega⟩)).Nonempty
  else if 4 ≤ k then
    Function.Injective F ∧
      ∀ i j : Fin k,
        Disjoint ({i, ckCyclicSucc i} : Finset (Fin k)) {j, ckCyclicSucc j} →
        Disjoint (convexHull ℝ (F i ∪ F (ckCyclicSucc i)))
          (convexHull ℝ (F j ∪ F (ckCyclicSucc j)))
  else False

theorem isCkConfig_def (k : ℕ) (F : Fin k → Set E) :
    IsCkConfig k F =
      (if hk3 : k = 3 then
        Function.Injective F ∧ Pairwise (Disjoint on F) ∧
          ¬ (convexHull ℝ (F ⟨0, by omega⟩ ∪ F ⟨1, by omega⟩) ∩
              convexHull ℝ (F ⟨1, by omega⟩ ∪ F ⟨2, by omega⟩) ∩
              convexHull ℝ (F ⟨2, by omega⟩ ∪ F ⟨0, by omega⟩)).Nonempty
      else if 4 ≤ k then
        Function.Injective F ∧
          ∀ i j : Fin k,
            Disjoint ({i, ckCyclicSucc i} : Finset (Fin k)) {j, ckCyclicSucc j} →
            Disjoint (convexHull ℝ (F i ∪ F (ckCyclicSucc i)))
              (convexHull ℝ (F j ∪ F (ckCyclicSucc j)))
      else False) := (rfl)

@[simp]
theorem isCkConfig_three_iff {F : Fin 3 → Set E} :
    IsCkConfig 3 F ↔
      Function.Injective F ∧ Pairwise (Disjoint on F) ∧
        ¬ (convexHull ℝ (F 0 ∪ F 1) ∩ convexHull ℝ (F 1 ∪ F 2) ∩
          convexHull ℝ (F 2 ∪ F 0)).Nonempty := by
  simp [IsCkConfig]

theorem isCkConfig_of_four_le_iff {k : ℕ} (hk : 4 ≤ k) {F : Fin k → Set E} :
    IsCkConfig k F ↔
      Function.Injective F ∧
        ∀ i j : Fin k,
          Disjoint ({i, ckCyclicSucc i} : Finset (Fin k)) {j, ckCyclicSucc j} →
          Disjoint (convexHull ℝ (F i ∪ F (ckCyclicSucc i)))
            (convexHull ℝ (F j ∪ F (ckCyclicSucc j))) := by
  have hne3 : k ≠ 3 := by omega
  simp [IsCkConfig, hne3, hk]

theorem isCkConfig_of_four_le_iff_add {k : ℕ} [NeZero k] (hk : 4 ≤ k) {F : Fin k → Set E} :
    IsCkConfig k F ↔
      Function.Injective F ∧
        ∀ i j : Fin k,
          Disjoint ({i, i + 1} : Finset (Fin k)) {j, j + 1} →
          Disjoint (convexHull ℝ (F i ∪ F (i + 1)))
            (convexHull ℝ (F j ∪ F (j + 1))) := by
  rw [isCkConfig_of_four_le_iff hk]
  simp [ckCyclicSucc_eq_add_one (by omega : 2 ≤ k)]

/-- Every `C_k`-configuration satisfies `3 ≤ k`. -/
theorem IsCkConfig.three_le {k : ℕ} {F : Fin k → Set E} (h : IsCkConfig k F) : 3 ≤ k := by
  by_contra hk
  have hne3 : k ≠ 3 := by omega
  have hnot4 : ¬ 4 ≤ k := by omega
  simp [IsCkConfig, hne3, hnot4] at h

/-- Every `C_k`-configuration is an injective family of sets. -/
theorem IsCkConfig.injective {k : ℕ} {F : Fin k → Set E} (h : IsCkConfig k F) :
    Function.Injective F := by
  have hk3 : 3 ≤ k := h.three_le
  rcases eq_or_lt_of_le hk3 with rfl | hgt
  · exact (isCkConfig_three_iff.mp h).1
  · exact (isCkConfig_of_four_le_iff hgt).mp h |>.1

/-- Affine equivalences preserve `C_k`-configurations. -/
theorem IsCkConfig.image_affineEquiv {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {k : ℕ} {F : Fin k → Set E} (e : E ≃ᵃ[ℝ] E') (h : IsCkConfig k F) :
    IsCkConfig k (fun i ↦ e '' F i) := by
  have hinj_img : Function.Injective (fun i ↦ e '' F i) :=
    fun i j hij ↦ h.injective (Set.image_injective.mpr e.injective hij)
  rcases eq_or_lt_of_le h.three_le with rfl | hgt
  · obtain ⟨_, hdisj, hnot⟩ := isCkConfig_three_iff.mp h
    rw [isCkConfig_three_iff]
    refine ⟨hinj_img, fun i j hij ↦ Set.disjoint_image_of_injective e.injective (hdisj hij), ?_⟩
    rwa [tightTriple_image_affineEquiv_iff]
  · obtain ⟨_, hdisj⟩ := (isCkConfig_of_four_le_iff hgt).mp h
    rw [isCkConfig_of_four_le_iff hgt]
    refine ⟨hinj_img, fun i j hij ↦ ?_⟩
    rw [← Set.image_union, ← affineEquiv_image_convexHull,
      ← Set.image_union, ← affineEquiv_image_convexHull]
    exact Set.disjoint_image_of_injective e.injective (hdisj i j hij)

/-- A family `ℱ` of sets is `C_k`-free if no `k`-tuple of sets in `ℱ` forms a
`C_k`-configuration. -/
def IsCkFree (k : ℕ) (ℱ : Set (Set E)) : Prop :=
  ¬ ∃ F : Fin k → Set E, (∀ i, F i ∈ ℱ) ∧ IsCkConfig k F

theorem isCkFree_def (k : ℕ) (ℱ : Set (Set E)) :
    IsCkFree k ℱ = ¬ ∃ F : Fin k → Set E, (∀ i, F i ∈ ℱ) ∧ IsCkConfig k F := (rfl)

theorem isCkFree_iff {k : ℕ} {ℱ : Set (Set E)} :
    IsCkFree k ℱ ↔ ¬ ∃ F : Fin k → Set E, (∀ i, F i ∈ ℱ) ∧ IsCkConfig k F := Iff.rfl

/-- Passing to a subfamily preserves `C_k`-freeness. -/
theorem IsCkFree.mono {k : ℕ} {ℱ ℱ' : Set (Set E)}
    (h : IsCkFree k ℱ) (hℱ : ℱ' ⊆ ℱ) : IsCkFree k ℱ' :=
  fun ⟨F, hF, hcfg⟩ ↦ h ⟨F, fun i ↦ hℱ (hF i), hcfg⟩

/-- Every family is `C_k`-free for `k < 3`. -/
theorem isCkFree_of_lt_three {k : ℕ} (hk : k < 3) (ℱ : Set (Set E)) : IsCkFree k ℱ :=
  fun ⟨_, _, hcfg⟩ ↦ absurd hcfg.three_le (by omega)

/-- The empty family is `C_k`-free for every `k`. -/
theorem isCkFree_empty (k : ℕ) : IsCkFree k (∅ : Set (Set E)) :=
  fun ⟨F, hF, hcfg⟩ ↦ hF ⟨0, by have := hcfg.three_le; omega⟩

/-- Every singleton family is `C_k`-free for every `k`. -/
theorem isCkFree_singleton (K : Set E) (k : ℕ) : IsCkFree k ({K} : Set (Set E)) := by
  rintro ⟨F, hF, hcfg⟩
  have hk3 : 3 ≤ k := hcfg.three_le
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h ↦ by simp at h
  have hF0 : F ⟨0, by omega⟩ = K := hF ⟨0, by omega⟩
  have hF1 : F ⟨1, by omega⟩ = K := hF ⟨1, by omega⟩
  exact h01 (hcfg.injective (hF0.trans hF1.symm))

/-- Affine equivalences preserve and reflect `C_k`-freeness. -/
theorem isCkFree_image_affineEquiv_iff {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {k : ℕ} (e : E ≃ᵃ[ℝ] E') (ℱ : Set (Set E)) :
    IsCkFree k ((fun F ↦ e '' F) '' ℱ) ↔ IsCkFree k ℱ := by
  rw [isCkFree_iff, isCkFree_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨G, hG, hcfg⟩
    choose F hF hFG using hG
    have hF_eq : F = fun i ↦ e.symm '' G i := by
      ext i x
      simp [← hFG i]
    refine ⟨F, hF, ?_⟩
    rw [hF_eq]
    exact hcfg.image_affineEquiv e.symm
  · rintro ⟨F, hF, hcfg⟩
    exact ⟨fun i ↦ e '' F i, fun i ↦ ⟨F i, hF i, rfl⟩, hcfg.image_affineEquiv e⟩

end CkFree

/-! ### 3. Planar piercing number, open conjecture, and existence examples -/

section PlanarPiercing

/-- The `C_k`-free line piercing number in the plane: the minimum `n` such that every `C_k`-free
family of convex bodies in `ℝ²` can be pierced by `n` lines. -/
noncomputable def ckFreePiercingNumber (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
    IsCkFree k ((SetLike.coe '' ℱ : Set (Set (EuclideanSpace ℝ (Fin 2))))) →
    ∃ L : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, Module.finrank ℝ (L i).direction = 1) ∧
      ∀ F ∈ (SetLike.coe '' ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))),
        ∃ i, (F ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty}

theorem ckFreePiercingNumber_def (k : ℕ) :
    ckFreePiercingNumber k =
      sInf {n : ℕ | ∀ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
        IsCkFree k ((SetLike.coe '' ℱ : Set (Set (EuclideanSpace ℝ (Fin 2))))) →
        ∃ L : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
          (∀ i, Module.finrank ℝ (L i).direction = 1) ∧
          ∀ F ∈ (SetLike.coe '' ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))),
            ∃ i, (F ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty} :=
  (rfl)

/-- Any uniform line-piercing bound for planar `C_k`-free convex body families bounds
`ckFreePiercingNumber k` from above. -/
theorem ckFreePiercingNumber_le {k n : ℕ}
    (h : ∀ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      IsCkFree k ((SetLike.coe '' ℱ : Set (Set (EuclideanSpace ℝ (Fin 2))))) →
      ∃ L : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ i, Module.finrank ℝ (L i).direction = 1) ∧
        ∀ F ∈ (SetLike.coe '' ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))),
          ∃ i, (F ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ckFreePiercingNumber k ≤ n :=
  Nat.sInf_le h

/-- **Planar `C_k`-Free Line Piercing Conjecture**: for every `k ≥ 4`, every `C_k`-free family of
convex bodies in `ℝ²` can be pierced by `⌈k / 2⌉` lines, and this bound is sharp. -/
def CkFreePiercingConjecture : Prop :=
  ∀ k : ℕ, 4 ≤ k → ckFreePiercingNumber k = Nat.ceil ((k : ℝ) / 2)

theorem ckFreePiercingConjecture_def :
    CkFreePiercingConjecture =
      (∀ k : ℕ, 4 ≤ k → ckFreePiercingNumber k = Nat.ceil ((k : ℝ) / 2)) := (rfl)

theorem ckFreePiercingConjecture_iff :
    CkFreePiercingConjecture ↔
      ∀ k : ℕ, 4 ≤ k → ckFreePiercingNumber k = Nat.ceil ((k : ℝ) / 2) := Iff.rfl

private lemma convex_coord_eq (i : Fin 2) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x i = c} := by
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]
  linear_combination c * hab

private lemma convex_coord_sum_eq (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = c} := by
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  linear_combination a * hx + b * hy + c * hab

/-- There exists a `C_3`-configuration in `ℝ²`. -/
theorem exists_isCkConfig_three_plane :
    ∃ F : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)), IsCkConfig 3 F := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | ⟨0, _⟩ => !₂[0, 0]
    | ⟨1, _⟩ => !₂[1, 0]
    | ⟨2, _⟩ => !₂[0, 1]
  have hp_inj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [p])
    · exact absurd (congr_arg (fun x ↦ x 1) hij) (by simp [p])
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [p])
    · rfl
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [p])
    · exact absurd (congr_arg (fun x ↦ x 1) hij) (by simp [p])
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [p])
    · rfl
  refine ⟨fun i ↦ {p i}, isCkConfig_three_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    exact hp_inj (Set.singleton_injective hij)
  · intro i j hij
    exact Set.disjoint_singleton.mpr (fun h ↦ hij (hp_inj h))
  · rintro ⟨x, ⟨hx₀₁, hx₁₂⟩, hx₂₀⟩
    have hx1 : x 1 = 0 := by
      refine convexHull_min ?_ (convex_coord_eq 1 0) hx₀₁
      rintro y (rfl | rfl) <;> simp [p]
    have hx0 : x 0 = 0 := by
      refine convexHull_min ?_ (convex_coord_eq 0 0) hx₂₀
      rintro y (rfl | rfl) <;> simp [p]
    have hx01 : x 0 + x 1 = 1 := by
      refine convexHull_min ?_ (convex_coord_sum_eq 1) hx₁₂
      rintro y (rfl | rfl) <;> simp [p]
    linarith

private def unitSquarePt : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1, 1]
  | 3 => !₂[0, 1]

private lemma fin4_edge_cases (P : Fin 4 → Fin 4 → Prop)
    (h02 : P 0 2) (h13 : P 1 3) (h20 : P 2 0) (h31 : P 3 1) :
    ∀ i j : Fin 4, Disjoint ({i, i + 1} : Finset (Fin 4)) {j, j + 1} → P i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h02
  · exact h13
  · exact h20
  · exact h31

private lemma disjoint_pair_hull_of_coord
    {i₁ i₂ j₁ j₂ : Fin 4} (c : Fin 2) {v₁ v₂ : ℝ} (hne : v₁ ≠ v₂)
    (hi₁ : unitSquarePt i₁ c = v₁) (hi₂ : unitSquarePt i₂ c = v₁)
    (hj₁ : unitSquarePt j₁ c = v₂) (hj₂ : unitSquarePt j₂ c = v₂) :
    Disjoint (convexHull ℝ ({unitSquarePt i₁} ∪ {unitSquarePt i₂}))
      (convexHull ℝ ({unitSquarePt j₁} ∪ {unitSquarePt j₂})) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : x c = v₁ := convexHull_min
    (by rintro y (rfl | rfl) <;> [exact hi₁; exact hi₂]) (convex_coord_eq c v₁) hx₁
  have h2 : x c = v₂ := convexHull_min
    (by rintro y (rfl | rfl) <;> [exact hj₁; exact hj₂]) (convex_coord_eq c v₂) hx₂
  exact hne (h1.symm.trans h2)

/-- There exists a `C_4`-configuration in `ℝ²`. -/
theorem exists_isCkConfig_four_plane :
    ∃ F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)), IsCkConfig 4 F := by
  have hq00 : unitSquarePt 0 0 = 0 := by simp [unitSquarePt]
  have hq01 : unitSquarePt 0 1 = 0 := by simp [unitSquarePt]
  have hq10 : unitSquarePt 1 0 = 1 := by simp [unitSquarePt]
  have hq11 : unitSquarePt 1 1 = 0 := by simp [unitSquarePt]
  have hq20 : unitSquarePt 2 0 = 1 := by simp [unitSquarePt]
  have hq21 : unitSquarePt 2 1 = 1 := by simp [unitSquarePt]
  have hq30 : unitSquarePt 3 0 = 0 := by simp [unitSquarePt]
  have hq31 : unitSquarePt 3 1 = 1 := by simp [unitSquarePt]
  have hq_inj : Function.Injective unitSquarePt := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 1) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [unitSquarePt])
    · rfl
    · exact absurd (congr_arg (fun x ↦ x 1) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 1) hij) (by simp [unitSquarePt])
    · rfl
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 1) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [unitSquarePt])
    · exact absurd (congr_arg (fun x ↦ x 0) hij) (by simp [unitSquarePt])
    · rfl
  refine ⟨fun i ↦ {unitSquarePt i}, (isCkConfig_of_four_le_iff_add le_rfl).mpr ⟨?_, ?_⟩⟩
  · intro i j hij
    exact hq_inj (Set.singleton_injective hij)
  · refine fin4_edge_cases
      (fun i j ↦ Disjoint (convexHull ℝ ({unitSquarePt i} ∪ {unitSquarePt (i + 1)}))
        (convexHull ℝ ({unitSquarePt j} ∪ {unitSquarePt (j + 1)}))) ?_ ?_ ?_ ?_
    · exact disjoint_pair_hull_of_coord 1 zero_ne_one hq01 hq11 hq21 hq31
    · exact disjoint_pair_hull_of_coord 0 one_ne_zero hq10 hq20 hq30 hq00
    · exact disjoint_pair_hull_of_coord 1 one_ne_zero hq21 hq31 hq01 hq11
    · exact disjoint_pair_hull_of_coord 0 zero_ne_one hq30 hq00 hq10 hq20

/-- For every `k`, there exists a nonempty `C_k`-free family of convex bodies in `ℝ²`. -/
theorem exists_isCkFree_plane (k : ℕ) :
    ∃ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
      ℱ.Nonempty ∧ IsCkFree k ((SetLike.coe '' ℱ : Set (Set (EuclideanSpace ℝ (Fin 2))))) := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.closedBall 0 1, convex_closedBall 0 1, isCompact_closedBall 0 1,
      Metric.nonempty_closedBall.mpr zero_le_one⟩
  refine ⟨{K}, ⟨K, rfl⟩, ?_⟩
  rw [Set.image_singleton]
  exact isCkFree_singleton (K : Set (EuclideanSpace ℝ (Fin 2))) k

end PlanarPiercing

end Convex

end
