module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import PaperLib.GroupTheory.GroupExtension.GaneaSequence
public import PaperLib.GroupTheory.GroupExtension.StemExtension

import Mathlib.Data.Finset.Sort

/-!
# Miller's Presentation Isomorphism for the Non-Abelian Exterior Square

This module establishes Clair Miller's (1952) presentation isomorphism identifying the
non-abelian exterior square $G \wedge G$ of an arbitrary group $G$ with the central cover
$[F, F] / [F, R]$ of any free presentation $1 \to R \to F \xrightarrow{\pi} G \to 1$,
together with its main homological and capability consequences:

1. **Five-term / Peiffer commutator identities**
   (`NonabelianExteriorSquare.wedge_commutatorElement_right`,
   `NonabelianExteriorSquare.wedge_commutatorElement_left`,
   `NonabelianExteriorSquare.wedge_commutatorHom_right`,
   `NonabelianExteriorSquare.wedge_commutatorHom_left`): in $G \wedge G$,
   $a \wedge \kappa_G(t) = (a \cdot t)\, t^{-1}$ and $\kappa_G(t) \wedge a = t\, (a \cdot t)^{-1}$.
2. **Free-group commutator isomorphism**
   (`NonabelianExteriorSquare.injective_commutatorHom_freeGroup`,
   `NonabelianExteriorSquare.freeGroupCommutatorEquiv`):
   for any free group $F = \mathrm{FreeGroup}\,\alpha$, the commutator homomorphism
   $\kappa_F : F \wedge F \to [F, F]$ is a group isomorphism. Choosing a well-order on $\alpha$
   yields a section of the abelianization $(F \wedge F) \times (\alpha \to_0 \mathbb{Z})$ on
   which the free generators act by explicit permutations whose commutators realize $a \wedge b$.
3. **Miller's central-cover isomorphism** (`NonabelianExteriorSquare.centralCoverMulEquiv`):
   for every surjective homomorphism $\pi : \mathrm{FreeGroup}\,\alpha \twoheadrightarrow G$ with
   kernel $R = \ker(\pi)$, descending along $F \wedge F \twoheadrightarrow G \wedge G$ identifies
   $G \wedge G \simeq_* \pi.\mathrm{CentralCover} = [F, F] / [F, R]$ compatibly with
   $\kappa_G : G \wedge G \to G$ and the canonical projection $\pi.\mathrm{CentralCover} \to G$.
4. **Schur multiplier kernel, Miller's cardinality formula, universal central extension, and
   exterior center** (`NonabelianExteriorSquare.kerCommutatorHomMulEquivSchurMultiplier`,
   `NonabelianExteriorSquare.instFinite`, `NonabelianExteriorSquare.natCard_eq_mul`,
   `NonabelianExteriorSquare.isUniversalCentralExtension_commutatorHom`,
   `NonabelianExteriorSquare.exteriorCenter`,
   `NonabelianExteriorSquare.exteriorCenter_eq_epicenter`,
   `NonabelianExteriorSquare.isCapable_iff_exteriorCenter_eq_bot`,
   `NonabelianExteriorSquare.exteriorCenter_eq_top_of_isCyclic`):
   for every group $G$, $\ker(\kappa_G) \simeq_* \mathrm{Multiplicative}(M(G))$, if $G$ is finite
   then $G \wedge G$ is finite of cardinality $|G \wedge G| = |M(G)| \cdot |[G, G]|$, if $G$ is
   perfect then $\kappa_G$ is a universal central extension of $G$, and the exterior center
   $Z^\wedge(G) = \{g \in G \mid \forall y \in G,\; g \wedge y = 1\}$ coincides with the
   Beyl–Tappe epicenter $Z^*(G)$ (hence $G$ is capable iff $Z^\wedge(G) = 1$).

## Main declarations

- `NonabelianExteriorSquare.wedge_commutatorElement_right`,
  `NonabelianExteriorSquare.wedge_commutatorElement_left`,
  `NonabelianExteriorSquare.wedge_commutatorHom_right`,
  `NonabelianExteriorSquare.wedge_commutatorHom_left`: five-term Peiffer commutator identities.
- `NonabelianExteriorSquare.injective_commutatorHom_freeGroup`,
  `NonabelianExteriorSquare.freeGroupCommutatorEquiv`: isomorphism
  $(\mathrm{FreeGroup}\,\alpha) \wedge (\mathrm{FreeGroup}\,\alpha) \simeq_*
  \mathrm{commutator}\,(\mathrm{FreeGroup}\,\alpha)$.
- `NonabelianExteriorSquare.centralCoverMulEquiv`: isomorphism
  $G \wedge G \simeq_* \pi.\mathrm{CentralCover}$ for any surjective free presentation
  $\pi : \mathrm{FreeGroup}\,\alpha \twoheadrightarrow G$.
- `NonabelianExteriorSquare.kerCommutatorHomMulEquivSchurMultiplier`: canonical isomorphism
  $\ker(\kappa_G) \simeq_* \mathrm{Multiplicative}(\mathrm{SchurMultiplier}\, G)$.
- `NonabelianExteriorSquare.instFinite`, `NonabelianExteriorSquare.natCard_eq_mul`: finiteness of
  $G \wedge G$ for finite $G$ and Miller's order formula
  $|G \wedge G| = |M(G)| \cdot |[G, G]|$.
- `NonabelianExteriorSquare.isUniversalCentralExtension_commutatorHom`: for perfect $G$,
  $\kappa_G : G \wedge G \to_* G$ is a universal central extension.
- `NonabelianExteriorSquare.exteriorCenter`,
  `NonabelianExteriorSquare.mem_exteriorCenter_iff`,
  `NonabelianExteriorSquare.exteriorCenter_le_center`,
  `NonabelianExteriorSquare.mem_exteriorCenter_map_iff`,
  `NonabelianExteriorSquare.exteriorCenter_congr`,
  `NonabelianExteriorSquare.exteriorCenter_eq_epicenter`,
  `NonabelianExteriorSquare.isCapable_iff_exteriorCenter_eq_bot`,
  `NonabelianExteriorSquare.exteriorCenter_le_of_isCapable_quotient`,
  `NonabelianExteriorSquare.exteriorCenter_eq_top_of_isCyclic`: the exterior center $Z^\wedge(G)$,
  its coincidence with `Group.epicenter G`, and its capability characterization.

## References

* Peyman Niroomand, Francesco G. Russo, *On the tensor degree of finite groups*, arXiv:1303.1364
  (2013) (source licensed under CC BY 3.0).
-/

public section

open Subgroup
open scoped commutatorElement

universe u v w

namespace NonabelianExteriorSquare

open PaperLib PaperLib.NonabelianExteriorSquare

/-! ### 0. Five-Term / Peiffer Commutator Identities -/

section PeifferCommutator

variable {G : Type u} [Group G]

private lemma mkHom_surjective : Function.Surjective (mkHom (G := G)) := by
  rw [mkHom_def]
  exact QuotientGroup.mk'_surjective _

/-- In $G \wedge G$, the exterior product with a commutator satisfies
$a \wedge [b, c] = (a \cdot (b \wedge c))\, (b \wedge c)^{-1}$. -/
theorem wedge_commutatorElement_right (a b c : G) :
    wedge a ⁅b, c⁆ = (a • wedge b c) * (wedge b c)⁻¹ := by
  have h1 : wedge (a * b) c = (a • wedge b c) * wedge a c := by
    rw [wedge_mul_left, smul_wedge]
  have h2 : wedge (a * b) c = wedge a (b * c * b⁻¹) * wedge b c := by
    have hab : a * b = b * (b⁻¹ * a * b) := by group
    have hconj : b * (b⁻¹ * a * b) * b⁻¹ = a := by group
    calc
      wedge (a * b) c = wedge (b * (b⁻¹ * a * b)) c := by rw [hab]
      _ = wedge (b * (b⁻¹ * a * b) * b⁻¹) (b * c * b⁻¹) * wedge b c := wedge_mul_left _ _ _
      _ = wedge a (b * c * b⁻¹) * wedge b c := by rw [hconj]
  have h3 : wedge a (b * c * b⁻¹) =
      wedge a ⁅b, c⁆ * ((wedge b c) * (wedge a c) * (wedge b c)⁻¹) := by
    have hbc : b * c * b⁻¹ = ⁅b, c⁆ * c := by
      rw [commutatorElement_def]
      group
    rw [hbc, wedge_mul_right, ← smul_wedge, ← commutatorHom_wedge b c,
      IsCrossedModule.peiffer (bdy := commutatorHom)]
  have h4 : (a • wedge b c) * wedge a c = (wedge a ⁅b, c⁆ * wedge b c) * wedge a c := by
    calc
      (a • wedge b c) * wedge a c = wedge (a * b) c := h1.symm
      _ = wedge a (b * c * b⁻¹) * wedge b c := h2
      _ = (wedge a ⁅b, c⁆ * ((wedge b c) * (wedge a c) * (wedge b c)⁻¹)) * wedge b c := by rw [h3]
      _ = (wedge a ⁅b, c⁆ * wedge b c) * wedge a c := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
  exact eq_mul_inv_of_mul_eq (mul_right_cancel h4).symm

/-- Symmetric Peiffer commutator identity on the left:
$[b, c] \wedge a = (b \wedge c)\, (a \cdot (b \wedge c))^{-1}$. -/
theorem wedge_commutatorElement_left (a b c : G) :
    wedge ⁅b, c⁆ a = wedge b c * (a • wedge b c)⁻¹ := by
  rw [← inv_wedge, wedge_commutatorElement_right, mul_inv_rev, inv_inv]

/-- Five-term Peiffer identity for an arbitrary element $t \in G \wedge G$:
$a \wedge \kappa_G(t) = (a \cdot t)\, t^{-1}$. -/
theorem wedge_commutatorHom_right (a : G) (t : NonabelianExteriorSquare G) :
    wedge a (commutatorHom t) = (a • t) * t⁻¹ := by
  obtain ⟨w, rfl⟩ := mkHom_surjective t
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · rw [map_one, map_one, wedge_one_right, smul_one, inv_one, mul_one]
  · rintro ⟨b, c⟩
    rw [mkHom_of, commutatorHom_wedge, wedge_commutatorElement_right]
  · rintro ⟨b, c⟩ _
    rw [map_inv, mkHom_of, map_inv, commutatorHom_wedge, commutatorElement_inv b c,
      wedge_commutatorElement_right, ← inv_wedge b c, inv_inv]
  · intro w₁ w₂ ih₁ ih₂
    rw [map_mul, map_mul, smul_mul', mul_inv_rev]
    set u₁ := mkHom w₁
    set u₂ := mkHom w₂
    have hpeiff : commutatorHom u₁ • ((a • u₂) * u₂⁻¹) = u₁ * ((a • u₂) * u₂⁻¹) * u₁⁻¹ :=
      IsCrossedModule.peiffer (bdy := commutatorHom) u₁ ((a • u₂) * u₂⁻¹)
    rw [wedge_mul_right, ← smul_wedge, ih₁, ih₂, hpeiff]
    group

/-- Symmetric five-term Peiffer identity on the left:
$\kappa_G(t) \wedge a = t\, (a \cdot t)^{-1}$. -/
theorem wedge_commutatorHom_left (t : NonabelianExteriorSquare G) (a : G) :
    wedge (commutatorHom t) a = t * (a • t)⁻¹ := by
  rw [← inv_wedge, wedge_commutatorHom_right, mul_inv_rev, inv_inv]

end PeifferCommutator

/-! ### 1. Free-Group Commutator Isomorphism -/

section FreeGroupCommutator

private noncomputable def orderedSection {α : Type v} (lo : LinearOrder α) (u : α →₀ ℤ) :
    FreeGroup α :=
  let _ := lo
  ((u.support.sort (· ≤ ·)).map fun x ↦ FreeGroup.of x ^ u x).prod

private lemma orderedSection_single {α : Type v} (lo : LinearOrder α) (a : α) (k : ℤ) :
    orderedSection lo (Finsupp.single a k) = FreeGroup.of a ^ k := by
  classical
  let _ := lo
  by_cases hk : k = 0
  · subst hk; simp [orderedSection]
  · simp [orderedSection, Finsupp.support_single a hk]

private lemma sort_add_eq_append {α : Type v} (lo : LinearOrder α) {u v : α →₀ ℤ}
    (huv : ∀ x ∈ u.support, ∀ y ∈ v.support, x < y) :
    let _ := lo
    (u + v).support.sort (· ≤ ·) = u.support.sort (· ≤ ·) ++ v.support.sort (· ≤ ·) := by
  classical
  let _ := lo
  have hdisj : Disjoint u.support v.support :=
    Finset.disjoint_left.mpr fun x hxu hxv ↦ (huv x hxu x hxv).false
  have hsupp : (u + v).support = u.support ∪ v.support := by
    ext x
    simp only [Finsupp.mem_support_iff, add_apply, Finset.mem_union]
    constructor
    · intro h
      by_contra hnot
      simp only [not_or, not_not] at hnot
      exact h (by rw [hnot.1, hnot.2, add_zero])
    · rintro (hx | hx)
      · have h0 : v x = 0 := Finsupp.notMem_support_iff.mp
          (Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hx))
        simpa [h0] using hx
      · have h0 : u x = 0 := Finsupp.notMem_support_iff.mp
          (Finset.disjoint_right.mp hdisj (Finsupp.mem_support_iff.mpr hx))
        simpa [h0] using hx
  have : Std.Antisymm (α := α) (· ≤ ·) := ⟨fun _ _ ↦ le_antisymm⟩
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ ?_ ?_
  · exact Finset.pairwise_sort _ _
  · refine List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
      fun x hx y hy ↦ ?_⟩
    rw [Finset.mem_sort] at hx hy
    exact (huv x hx y hy).le
  · rw [List.perm_iff_count]
    intro x
    have hnd1 : ((u + v).support.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hnd2 : (u.support.sort (· ≤ ·) ++ v.support.sort (· ≤ ·)).Nodup := by
      refine List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [Finset.mem_sort] at ha hb
      exact Finset.disjoint_left.mp hdisj ha hb
    by_cases hx : x ∈ (u + v).support
    · have hcnt1 : ((u + v).support.sort (· ≤ ·)).count x = 1 :=
        List.count_eq_one_of_mem hnd1 ((Finset.mem_sort _).mpr hx)
      have hx2 : x ∈ u.support.sort (· ≤ ·) ++ v.support.sort (· ≤ ·) := by
        rw [List.mem_append, Finset.mem_sort, Finset.mem_sort, ← Finset.mem_union, ← hsupp]
        exact hx
      have hcnt2 : (u.support.sort (· ≤ ·) ++ v.support.sort (· ≤ ·)).count x = 1 :=
        List.count_eq_one_of_mem hnd2 hx2
      omega
    · have hcnt1 : ((u + v).support.sort (· ≤ ·)).count x = 0 :=
        List.count_eq_zero.mpr (by simpa [Finset.mem_sort] using hx)
      have hx2 : x ∉ u.support.sort (· ≤ ·) ++ v.support.sort (· ≤ ·) := by
        rw [List.mem_append, Finset.mem_sort, Finset.mem_sort, ← Finset.mem_union, ← hsupp]
        exact hx
      have hcnt2 : (u.support.sort (· ≤ ·) ++ v.support.sort (· ≤ ·)).count x = 0 :=
        List.count_eq_zero.mpr hx2
      omega

private lemma orderedSection_add_of_lt {α : Type v} (lo : LinearOrder α) {u v : α →₀ ℤ}
    (huv : ∀ x ∈ u.support, ∀ y ∈ v.support, x < y) :
    orderedSection lo (u + v) = orderedSection lo u * orderedSection lo v := by
  classical
  let _ := lo
  have hdisj : Disjoint u.support v.support :=
    Finset.disjoint_left.mpr fun x hxu hxv ↦ (huv x hxu x hxv).false
  have hmap1 :
      List.map (fun x ↦ FreeGroup.of x ^ (u + v) x) (u.support.sort (· ≤ ·)) =
        List.map (fun x ↦ FreeGroup.of x ^ u x) (u.support.sort (· ≤ ·)) := by
    refine List.map_congr_left fun x hx ↦ ?_
    rw [Finset.mem_sort] at hx
    have hvx : v x = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hx)
    simp [hvx]
  have hmap2 :
      List.map (fun x ↦ FreeGroup.of x ^ (u + v) x) (v.support.sort (· ≤ ·)) =
        List.map (fun x ↦ FreeGroup.of x ^ v x) (v.support.sort (· ≤ ·)) := by
    refine List.map_congr_left fun x hx ↦ ?_
    rw [Finset.mem_sort] at hx
    have hux : u x = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hx)
    simp [hux]
  dsimp only [orderedSection]
  rw [sort_add_eq_append lo huv, List.map_append, List.prod_append, hmap1, hmap2]

private noncomputable def filterLt {α : Type v} (lo : LinearOrder α) (a : α) (u : α →₀ ℤ) :
    α →₀ ℤ :=
  let _ := lo
  u.filter (· < a)

private lemma filterLt_add_single_self {α : Type v} (lo : LinearOrder α) (a : α) (u : α →₀ ℤ) :
    filterLt lo a (u + Finsupp.single a 1) = filterLt lo a u := by
  let _ := lo
  ext x
  simp only [filterLt, Finsupp.filter_apply, add_apply]
  split_ifs with h
  · simp [Finsupp.single_eq_of_ne (ne_of_lt h)]
  · rfl

private lemma filterLt_sub_single_self {α : Type v} (lo : LinearOrder α) (a : α) (u : α →₀ ℤ) :
    filterLt lo a (u - Finsupp.single a 1) = filterLt lo a u := by
  let _ := lo
  ext x
  simp only [filterLt, Finsupp.filter_apply, sub_apply]
  split_ifs with h
  · simp [Finsupp.single_eq_of_ne (ne_of_lt h)]
  · rfl

private lemma filterLt_add_single_of_gt {α : Type v} (lo : LinearOrder α) {a b : α} (hab : a < b)
    (u : α →₀ ℤ) :
    filterLt lo a (u + Finsupp.single b 1) = filterLt lo a u := by
  let _ := lo
  ext x
  simp only [filterLt, Finsupp.filter_apply, add_apply]
  split_ifs with h
  · simp [Finsupp.single_eq_of_ne (ne_of_lt (lt_trans h hab))]
  · rfl

private lemma filterLt_add_single_of_lt {α : Type v} (lo : LinearOrder α) {a b : α} (hab : a < b)
    (u : α →₀ ℤ) :
    filterLt lo b (u + Finsupp.single a 1) = filterLt lo b u + Finsupp.single a 1 := by
  let _ := lo
  ext x
  simp only [filterLt, Finsupp.filter_apply, add_apply]
  split_ifs with h
  · rfl
  · rw [zero_add, eq_comm, Finsupp.single_eq_of_ne]
    rintro rfl
    exact h hab

private lemma orderedSection_filterLt_add_single {α : Type v} (lo : LinearOrder α) {a b : α}
    (hab : a < b) (u : α →₀ ℤ) :
    orderedSection lo (filterLt lo b (u + Finsupp.single a 1)) =
      (orderedSection lo (filterLt lo a u) * FreeGroup.of a *
        (orderedSection lo (filterLt lo a u))⁻¹) *
        orderedSection lo (filterLt lo b u) := by
  let _ := lo
  let mid := u.filter (fun x ↦ a < x ∧ x < b)
  have hdec : filterLt lo b u = filterLt lo a u + (Finsupp.single a (u a) + mid) := by
    ext x
    simp only [filterLt, mid, add_apply, Finsupp.filter_apply]
    rcases lt_trichotomy x a with hxa | rfl | hax
    · have hxb : x < b := lt_trans hxa hab
      simp [hxa, hxb, not_lt.mpr hxa.le, Finsupp.single_eq_of_ne hxa.ne]
    · simp [hab]
    · by_cases hxb : x < b
      · simp [hxb, hax, not_lt.mpr hax.le, Finsupp.single_eq_of_ne hax.ne']
      · simp [hxb, not_lt.mpr hax.le, Finsupp.single_eq_of_ne hax.ne']
  have hdec1 : filterLt lo b (u + Finsupp.single a 1) =
      filterLt lo a u + (Finsupp.single a (u a + 1) + mid) := by
    rw [filterLt_add_single_of_lt lo hab, hdec]
    ext x
    simp only [add_apply]
    by_cases hxa : x = a
    · subst hxa; simp only [Finsupp.single_eq_same]; ring
    · simp [Finsupp.single_eq_of_ne hxa]
  have hlt1 : ∀ (k : ℤ), ∀ x ∈ (filterLt lo a u).support,
      ∀ y ∈ (Finsupp.single a k + mid).support, x < y := by
    intro k x hx y hy
    rw [filterLt, Finsupp.mem_support_iff, Finsupp.filter_apply] at hx
    have hxa : x < a := by by_contra h; simp [h] at hx
    have hay : a ≤ y := by
      by_contra hya
      have hya' : y < a := not_le.mp hya
      have hmid : mid y = 0 := by simp [mid, not_lt.mpr hya'.le]
      rw [Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_of_ne hya'.ne, hmid] at hy
      exact hy (add_zero 0)
    exact lt_of_lt_of_le hxa hay
  have hlt2 : ∀ (k : ℤ), ∀ x ∈ (Finsupp.single a k).support, ∀ y ∈ mid.support, x < y := by
    intro k x hx y hy
    have hxa : x = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hy
    have hay : a < y := by by_contra h; simp [h] at hy
    exact hxa ▸ hay
  have hs0 : orderedSection lo (filterLt lo b u) =
      orderedSection lo (filterLt lo a u) * FreeGroup.of a ^ u a * orderedSection lo mid := by
    rw [hdec, orderedSection_add_of_lt lo (hlt1 (u a)), orderedSection_add_of_lt lo (hlt2 (u a)),
      orderedSection_single, mul_assoc]
  have hs1 : orderedSection lo (filterLt lo b (u + Finsupp.single a 1)) =
      orderedSection lo (filterLt lo a u) * FreeGroup.of a ^ (u a + 1) *
        orderedSection lo mid := by
    rw [hdec1, orderedSection_add_of_lt lo (hlt1 (u a + 1)),
      orderedSection_add_of_lt lo (hlt2 (u a + 1)), orderedSection_single, mul_assoc]
  rw [hs0, hs1, add_comm (u a) 1, zpow_add, zpow_one]
  group

private noncomputable def ιMul {α : Type v} :
    NonabelianExteriorSquare (FreeGroup α) →*
      Equiv.Perm (NonabelianExteriorSquare (FreeGroup α) × (α →₀ ℤ)) where
  toFun s :=
    { toFun p := (s * p.1, p.2)
      invFun p := (s⁻¹ * p.1, p.2)
      left_inv p := by simp [← mul_assoc]
      right_inv p := by simp [← mul_assoc] }
  map_one' := Equiv.ext fun p ↦ by simp
  map_mul' s₁ s₂ := Equiv.ext fun p ↦ by simp [mul_assoc]

private lemma ιMul_apply {α : Type v} (s t : NonabelianExteriorSquare (FreeGroup α)) (u : α →₀ ℤ) :
    ιMul s (t, u) = (s * t, u) := rfl

private lemma ιMul_injective {α : Type v} : Function.Injective (ιMul (α := α)) := by
  intro s₁ s₂ h
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  simpa [ιMul_apply] using h1

private noncomputable def genPerm {α : Type v} (lo : LinearOrder α) (a : α) :
    Equiv.Perm (NonabelianExteriorSquare (FreeGroup α) × (α →₀ ℤ)) where
  toFun p :=
    (FreeGroup.of a • p.1 * wedge (FreeGroup.of a) (orderedSection lo (filterLt lo a p.2)),
      p.2 + Finsupp.single a 1)
  invFun p :=
    ((FreeGroup.of a)⁻¹ •
      (p.1 * (wedge (FreeGroup.of a) (orderedSection lo (filterLt lo a p.2)))⁻¹),
      p.2 - Finsupp.single a 1)
  left_inv p := by
    ext1
    · dsimp only
      rw [filterLt_add_single_self, mul_inv_cancel_right, inv_smul_smul]
    · simp
  right_inv p := by
    ext1
    · dsimp only
      rw [filterLt_sub_single_self, smul_inv_smul, inv_mul_cancel_right]
    · simp

private lemma genPerm_apply {α : Type v} (lo : LinearOrder α) (a : α)
    (t : NonabelianExteriorSquare (FreeGroup α)) (u : α →₀ ℤ) :
    genPerm lo a (t, u) =
      (FreeGroup.of a • t * wedge (FreeGroup.of a) (orderedSection lo (filterLt lo a u)),
        u + Finsupp.single a 1) := rfl

private lemma genPerm_symm_apply {α : Type v} (lo : LinearOrder α) (a : α)
    (t : NonabelianExteriorSquare (FreeGroup α)) (u : α →₀ ℤ) :
    (genPerm lo a).symm (t, u) =
      ((FreeGroup.of a)⁻¹ •
        (t * (wedge (FreeGroup.of a) (orderedSection lo (filterLt lo a u)))⁻¹),
        u - Finsupp.single a 1) := rfl

private lemma genPerm_conj_ιMul {α : Type v} (lo : LinearOrder α) (a : α)
    (s : NonabelianExteriorSquare (FreeGroup α)) :
    genPerm lo a * ιMul s * (genPerm lo a)⁻¹ = ιMul (FreeGroup.of a • s) := by
  refine Equiv.ext fun ⟨t, u⟩ ↦ ?_
  change genPerm lo a (ιMul s ((genPerm lo a).symm (t, u))) = ιMul (FreeGroup.of a • s) (t, u)
  rw [genPerm_symm_apply, ιMul_apply, genPerm_apply, ιMul_apply, filterLt_sub_single_self,
    smul_mul', smul_inv_smul, mul_assoc, inv_mul_cancel_right]
  ext1 <;> simp

private lemma wedge_mul_right_conj_aux {G : Type u} [Group G] (a b X Z : G) :
    (a • wedge b Z) * wedge a X =
      wedge a b * (b • wedge a X) * wedge b (X * a * X⁻¹) * ((X * a * X⁻¹) • wedge b Z) := by
  have h1 : wedge a b * (b • wedge a X) = wedge a (b * X) := (wedge_mul_right a b X).symm
  have h2 : wedge a (b * X) = wedge a X * wedge (X * a * X⁻¹) b := by
    have hbx : b * X = X * (X⁻¹ * b * X) := by group
    rw [hbx, wedge_mul_right]
    congr 2
    group
  have h3 : wedge (X * a * X⁻¹) b * wedge b (X * a * X⁻¹) = 1 := by
    rw [wedge_swap (X * a * X⁻¹) b, mul_inv_cancel]
  have h4 : wedge a X * ((X * a * X⁻¹) • wedge b Z) = (a • wedge b Z) * wedge a X := by
    have hp := IsCrossedModule.peiffer (bdy := commutatorHom)
      (wedge a X) ((X * a * X⁻¹) • wedge b Z)
    have hcomm : commutatorHom (wedge a X) * (X * a * X⁻¹) = a := by
      rw [commutatorHom_wedge, commutatorElement_def]; group
    rw [commutatorHom_wedge] at hp
    calc wedge a X * ((X * a * X⁻¹) • wedge b Z)
        = (⁅a, X⁆ • ((X * a * X⁻¹) • wedge b Z)) * wedge a X := by
          rw [hp]; group
      _ = (a • wedge b Z) * wedge a X := by
          rw [smul_smul, ← commutatorHom_wedge (G := G) a X, hcomm]
  calc (a • wedge b Z) * wedge a X
      = wedge a X * ((X * a * X⁻¹) • wedge b Z) := h4.symm
    _ = (wedge a X * 1) * ((X * a * X⁻¹) • wedge b Z) := by rw [mul_one]
    _ = wedge a X * (wedge (X * a * X⁻¹) b * wedge b (X * a * X⁻¹)) *
          ((X * a * X⁻¹) • wedge b Z) := by rw [h3, mul_assoc]
    _ = (wedge a X * wedge (X * a * X⁻¹) b) * wedge b (X * a * X⁻¹) *
          ((X * a * X⁻¹) • wedge b Z) := by simp only [mul_assoc]
    _ = wedge a (b * X) * wedge b (X * a * X⁻¹) * ((X * a * X⁻¹) • wedge b Z) := by rw [← h2]
    _ = wedge a b * (b • wedge a X) * wedge b (X * a * X⁻¹) *
          ((X * a * X⁻¹) • wedge b Z) := by rw [h1]

private lemma genPerm_mul_of_lt {α : Type v} (lo : LinearOrder α) {a b : α} (hab : a < b) :
    genPerm lo a * genPerm lo b =
      ιMul (wedge (FreeGroup.of a) (FreeGroup.of b)) * (genPerm lo b * genPerm lo a) := by
  refine Equiv.ext fun ⟨t, u⟩ ↦ ?_
  change genPerm lo a (genPerm lo b (t, u)) =
    ιMul (wedge (FreeGroup.of a) (FreeGroup.of b)) (genPerm lo b (genPerm lo a (t, u)))
  simp only [genPerm_apply, ιMul_apply, filterLt_add_single_of_gt lo hab]
  ext1
  · dsimp only
    rw [orderedSection_filterLt_add_single lo hab, wedge_mul_right, smul_mul', smul_mul',
      smul_smul, smul_smul]
    set X := orderedSection lo (filterLt lo a u)
    set Z := orderedSection lo (filterLt lo b u)
    have hp := IsCrossedModule.peiffer (bdy := commutatorHom)
      (wedge (FreeGroup.of a) (FreeGroup.of b)) ((FreeGroup.of b * FreeGroup.of a) • t)
    have hpeiff :
        wedge (FreeGroup.of a) (FreeGroup.of b) * ((FreeGroup.of b * FreeGroup.of a) • t) =
          ((FreeGroup.of a * FreeGroup.of b) • t) * wedge (FreeGroup.of a) (FreeGroup.of b) := by
      have hcomm : commutatorHom (wedge (FreeGroup.of a) (FreeGroup.of b)) *
          (FreeGroup.of b * FreeGroup.of a) = FreeGroup.of a * FreeGroup.of b := by
        rw [commutatorHom_wedge, commutatorElement_def]; group
      calc wedge (FreeGroup.of a) (FreeGroup.of b) * ((FreeGroup.of b * FreeGroup.of a) • t)
          = (commutatorHom (wedge (FreeGroup.of a) (FreeGroup.of b)) •
              ((FreeGroup.of b * FreeGroup.of a) • t)) *
              wedge (FreeGroup.of a) (FreeGroup.of b) := by
            rw [hp]; group
        _ = ((FreeGroup.of a * FreeGroup.of b) • t) *
              wedge (FreeGroup.of a) (FreeGroup.of b) := by rw [smul_smul, hcomm]
    simp only [← mul_assoc]
    rw [hpeiff]
    simp only [mul_assoc]
    congr 1
    have haux := wedge_mul_right_conj_aux (FreeGroup.of a) (FreeGroup.of b) X Z
    rw [smul_wedge (X * FreeGroup.of a * X⁻¹) (FreeGroup.of b) Z] at haux
    simpa only [mul_assoc] using haux
  · simp [add_comm, add_left_comm]

private lemma commutatorElement_genPerm {α : Type v} (lo : LinearOrder α) (a b : α) :
    ⁅genPerm lo a, genPerm lo b⁆ = ιMul (wedge (FreeGroup.of a) (FreeGroup.of b)) := by
  let _ := lo
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [commutatorElement_def, genPerm_mul_of_lt lo hab]
    group
  · rw [commutatorElement_self, wedge_self, map_one]
  · have hswap := genPerm_mul_of_lt lo hba
    have hc : ⁅genPerm lo b, genPerm lo a⁆ = ιMul (wedge (FreeGroup.of b) (FreeGroup.of a)) := by
      rw [commutatorElement_def, hswap]; group
    rw [← commutatorElement_inv, hc, ← map_inv, inv_wedge]

/-- **Miller–Brown–Loday Free Group Theorem**: for any type $\alpha$, the commutator homomorphism
$\kappa_{F_\alpha} : F_\alpha \wedge F_\alpha \to_* F_\alpha$ on the free group
$F_\alpha = \mathrm{FreeGroup}(\alpha)$ is injective. -/
theorem injective_commutatorHom_freeGroup (α : Type v) :
    Function.Injective (commutatorHom (G := FreeGroup α)) := by
  classical
  let lo : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let φ : FreeGroup α →* Equiv.Perm (NonabelianExteriorSquare (FreeGroup α) × (α →₀ ℤ)) :=
    FreeGroup.lift (genPerm lo)
  have hφ_of (a : α) : φ (FreeGroup.of a) = genPerm lo a := FreeGroup.lift_apply_of
  have hconj : ∀ (g : FreeGroup α) (s : NonabelianExteriorSquare (FreeGroup α)),
      φ g * ιMul s * (φ g)⁻¹ = ιMul (g • s) := by
    intro g
    refine FreeGroup.induction_on g (by intro s; simp) ?_ ?_ ?_
    · intro a s
      rw [hφ_of]
      exact genPerm_conj_ιMul lo a s
    · intro a _ s
      rw [map_inv, inv_inv]
      have h2 := congrArg (fun x ↦ (φ (FreeGroup.of a))⁻¹ * x * φ (FreeGroup.of a))
        (genPerm_conj_ιMul lo a ((FreeGroup.of a)⁻¹ • s))
      rw [smul_inv_smul, ← hφ_of] at h2
      calc (φ (FreeGroup.of a))⁻¹ * ιMul s * ((φ (FreeGroup.of a))⁻¹)⁻¹
          = (φ (FreeGroup.of a))⁻¹ * ιMul s * φ (FreeGroup.of a) := by rw [inv_inv]
        _ = (φ (FreeGroup.of a))⁻¹ *
              (φ (FreeGroup.of a) * ιMul ((FreeGroup.of a)⁻¹ • s) * (φ (FreeGroup.of a))⁻¹) *
              φ (FreeGroup.of a) := h2.symm
        _ = ιMul ((FreeGroup.of a)⁻¹ • s) := by group
    · intro x y ihx ihy s
      rw [map_mul, mul_smul, ← ihx (y • s), ← ihy s]
      group
  have hcomm_gen : ∀ (a : α) (h : FreeGroup α),
      ιMul (wedge (FreeGroup.of a) h) = ⁅φ (FreeGroup.of a), φ h⁆ := by
    intro a
    let H : Subgroup (FreeGroup α) :=
      { carrier := {h | ιMul (wedge (FreeGroup.of a) h) = ⁅φ (FreeGroup.of a), φ h⁆}
        one_mem' := by simp
        mul_mem' := fun {h₁ h₂} hh₁ hh₂ ↦ by
          change ιMul (wedge (FreeGroup.of a) (h₁ * h₂)) = ⁅φ (FreeGroup.of a), φ (h₁ * h₂)⁆
          rw [wedge_mul_right, map_mul, hh₁, ← smul_wedge,
            show (h₁ • wedge (FreeGroup.of a) h₂) = h₁ • wedge (FreeGroup.of a) h₂ from rfl,
            map_mul, ← hconj h₁, hh₂]
          simp only [commutatorElement_def]
          group
        inv_mem' := fun {h} hh ↦ by
          change ιMul (wedge (FreeGroup.of a) h⁻¹) = ⁅φ (FreeGroup.of a), φ h⁻¹⁆
          have hmul : wedge (FreeGroup.of a) h * (h • wedge (FreeGroup.of a) h⁻¹) = 1 := by
            rw [smul_wedge, ← wedge_mul_right, mul_inv_cancel, wedge_one_right]
          have hconj_eq : ιMul (h • wedge (FreeGroup.of a) h⁻¹) =
              (ιMul (wedge (FreeGroup.of a) h))⁻¹ := by
            rw [← map_inv]; congr 1; exact eq_inv_of_mul_eq_one_right hmul
          rw [← hconj h, hh] at hconj_eq
          rw [map_inv]
          calc ιMul (wedge (FreeGroup.of a) h⁻¹)
              = (φ h)⁻¹ * (φ h * ιMul (wedge (FreeGroup.of a) h⁻¹) * (φ h)⁻¹) * φ h := by group
            _ = (φ h)⁻¹ * (⁅φ (FreeGroup.of a), φ h⁆)⁻¹ * φ h := by rw [hconj_eq]
            _ = ⁅φ (FreeGroup.of a), (φ h)⁻¹⁆ := by simp [commutatorElement_def]; group }
    have htop : H = ⊤ := eq_top_iff.mpr fun h _ ↦ by
      refine FreeGroup.induction_on h H.one_mem (fun b ↦ ?_) (fun b _ ↦ H.inv_mem ?_)
        (fun x y ihx ihy ↦ H.mul_mem ihx ihy)
      · change ιMul (wedge (FreeGroup.of a) (FreeGroup.of b)) =
          ⁅φ (FreeGroup.of a), φ (FreeGroup.of b)⁆
        rw [hφ_of, hφ_of, commutatorElement_genPerm]
      · change ιMul (wedge (FreeGroup.of a) (FreeGroup.of b)) =
          ⁅φ (FreeGroup.of a), φ (FreeGroup.of b)⁆
        rw [hφ_of, hφ_of, commutatorElement_genPerm]
    exact fun h ↦ by simpa [H] using htop.ge (mem_top h)
  have hcomm_all : ∀ g h : FreeGroup α, ιMul (wedge g h) = ⁅φ g, φ h⁆ := by
    let S : Subgroup (FreeGroup α) :=
      { carrier := {g | ∀ h : FreeGroup α, ιMul (wedge g h) = ⁅φ g, φ h⁆}
        one_mem' := fun h ↦ by simp
        mul_mem' := fun {g₁ g₂} hg₁ hg₂ h ↦ by
          change ιMul (wedge (g₁ * g₂) h) = ⁅φ (g₁ * g₂), φ h⁆
          rw [wedge_mul_left, map_mul, ← smul_wedge, ← hconj g₁, hg₂, hg₁, map_mul]
          simp only [commutatorElement_def]
          group
        inv_mem' := fun {g} hg h ↦ by
          change ιMul (wedge g⁻¹ h) = ⁅φ g⁻¹, φ h⁆
          have hmul : (g • wedge g⁻¹ h) * wedge g h = 1 := by
            rw [smul_wedge, ← wedge_mul_left, mul_inv_cancel, wedge_one_left]
          have hconj_eq : ιMul (g • wedge g⁻¹ h) = (ιMul (wedge g h))⁻¹ := by
            rw [← map_inv]; congr 1; exact eq_inv_of_mul_eq_one_left hmul
          rw [← hconj g, hg] at hconj_eq
          rw [map_inv]
          calc ιMul (wedge g⁻¹ h)
              = (φ g)⁻¹ * (φ g * ιMul (wedge g⁻¹ h) * (φ g)⁻¹) * φ g := by group
            _ = (φ g)⁻¹ * (⁅φ g, φ h⁆)⁻¹ * φ g := by rw [hconj_eq]
            _ = ⁅(φ g)⁻¹, φ h⁆ := by simp [commutatorElement_def]; group }
    have htop : S = ⊤ := eq_top_iff.mpr fun g _ ↦ FreeGroup.induction_on g (S.one_mem)
      (fun a ↦ hcomm_gen a) (fun a _ ↦ S.inv_mem (hcomm_gen a))
      (fun x y ihx ihy ↦ S.mul_mem ihx ihy)
    exact fun g h ↦ by simpa [S] using htop.ge (mem_top g) h
  have hmain : ιMul = φ.comp (commutatorHom (G := FreeGroup α)) := by
    refine hom_ext fun g h ↦ ?_
    rw [MonoidHom.comp_apply, commutatorHom_wedge, map_commutatorElement, hcomm_all]
  intro t₁ t₂ ht
  apply ιMul_injective
  rw [hmain, MonoidHom.comp_apply, MonoidHom.comp_apply, ht]

/-- **Miller's free-group exterior commutator theorem**: for any free group
$F = \mathrm{FreeGroup}\,\alpha$, the commutator homomorphism $\kappa_F : F \wedge F \to [F, F]$
is a group isomorphism. -/
noncomputable def freeGroupCommutatorEquiv (α : Type v) :
    NonabelianExteriorSquare (FreeGroup α) ≃* commutator (FreeGroup α) :=
  (MulEquiv.ofBijective
    ((commutatorHom (G := FreeGroup α)).codRestrict _ fun t ↦ by
      rw [← range_commutatorHom]
      exact ⟨t, rfl⟩)
    ⟨fun t₁ t₂ h ↦ injective_commutatorHom_freeGroup α (congrArg Subtype.val h),
      fun ⟨x, hx⟩ ↦ by
        rw [← range_commutatorHom] at hx
        obtain ⟨t, rfl⟩ := hx
        exact ⟨t, rfl⟩⟩)

@[simp, grind =]
theorem freeGroupCommutatorEquiv_wedge (α : Type v) (g h : FreeGroup α) :
    ((freeGroupCommutatorEquiv α (wedge g h) : commutator (FreeGroup α)) : FreeGroup α) =
      ⁅g, h⁆ :=
  commutatorHom_wedge g h

/-- Underlying element in $\mathrm{FreeGroup}(\alpha)$ of `freeGroupCommutatorEquiv α t`. -/
theorem coe_freeGroupCommutatorEquiv (α : Type v)
    (t : NonabelianExteriorSquare (FreeGroup α)) :
    ((freeGroupCommutatorEquiv α t : commutator (FreeGroup α)) : FreeGroup α) =
      commutatorHom t := by
  rfl

@[simp, grind =]
theorem freeGroupCommutatorEquiv_symm_commutator (α : Type v) (g h : FreeGroup α) :
    (freeGroupCommutatorEquiv α).symm
        ⟨⁅g, h⁆, commutator_mem_commutator (mem_top g) (mem_top h)⟩ =
      wedge g h := by
  apply (freeGroupCommutatorEquiv α).injective
  ext1
  rw [MulEquiv.apply_symm_apply, freeGroupCommutatorEquiv_wedge]

end FreeGroupCommutator

/-! ### 2. Miller's Central-Cover Presentation Isomorphism -/

section CentralCoverIso

private noncomputable def presentationRelSubgroup {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) : Subgroup (NonabelianExteriorSquare (FreeGroup α)) :=
  Subgroup.closure {t | ∃ (f : FreeGroup α) (r : FreeGroup α), r ∈ π.ker ∧ t = wedge f r}

private lemma smul_mem_presentationRelSubgroup {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (x : FreeGroup α)
    {t : NonabelianExteriorSquare (FreeGroup α)} (ht : t ∈ presentationRelSubgroup π) :
    x • t ∈ presentationRelSubgroup π := by
  induction ht using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨f, r, hr, rfl⟩
    rw [smul_wedge]
    exact Subgroup.subset_closure ⟨x * f * x⁻¹, x * r * x⁻¹,
      (inferInstance : π.ker.Normal).conj_mem r hr x, rfl⟩
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [smul_mul']
    exact (presentationRelSubgroup π).mul_mem iha ihb
  | inv a _ iha =>
    rw [smul_inv']
    exact (presentationRelSubgroup π).inv_mem iha

private lemma presentationRelSubgroup_normal {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) : (presentationRelSubgroup π).Normal where
  conj_mem t ht s := by
    have hp := IsCrossedModule.peiffer (bdy := commutatorHom) s t
    have hconj : s * t * s⁻¹ = commutatorHom s • t := by
      calc s * t * s⁻¹ = (commutatorHom s • t) * s * s⁻¹ := by rw [hp]; group
        _ = commutatorHom s • t := by group
    rw [hconj]
    exact smul_mem_presentationRelSubgroup π (commutatorHom s) ht

private lemma ker_map_eq_presentationRelSubgroup {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    (NonabelianExteriorSquare.map π).ker = presentationRelSubgroup π := by
  have : (presentationRelSubgroup π).Normal := presentationRelSubgroup_normal π
  have hle : presentationRelSubgroup π ≤ (NonabelianExteriorSquare.map π).ker := by
    rw [presentationRelSubgroup, Subgroup.closure_le]
    rintro _ ⟨f, r, hr, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_wedge, MonoidHom.mem_ker.mp hr, wedge_one_right]
  refine le_antisymm ?_ hle
  let q := QuotientGroup.mk' (presentationRelSubgroup π)
  have hq_eq : ∀ {f₁ f₂ h₁ h₂ : FreeGroup α}, π f₁ = π f₂ → π h₁ = π h₂ →
      q (wedge f₁ h₁) = q (wedge f₂ h₂) := by
    intro f₁ f₂ h₁ h₂ hf hh
    have hrf : f₁⁻¹ * f₂ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hf, inv_mul_cancel]
    have hrh : h₁⁻¹ * h₂ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hh, inv_mul_cancel]
    have h1 : q (wedge f₂ h₁) = q (wedge f₁ h₁) := by
      have hf2 : f₂ = f₁ * (f₁⁻¹ * f₂) := by group
      rw [hf2, wedge_mul_left, map_mul, show q (wedge (f₁ * (f₁⁻¹ * f₂) * f₁⁻¹) _) = 1 from
        (QuotientGroup.eq_one_iff _).mpr ?_]
      · rw [one_mul]
      · rw [← smul_wedge, smul_wedge, wedge_swap, inv_mem_iff]
        exact Subgroup.subset_closure ⟨f₁ * h₁ * f₁⁻¹, f₁ * (f₁⁻¹ * f₂) * f₁⁻¹,
          (inferInstance : π.ker.Normal).conj_mem _ hrf f₁, rfl⟩
    have h2 : q (wedge f₂ h₂) = q (wedge f₂ h₁) := by
      have hh2 : h₂ = h₁ * (h₁⁻¹ * h₂) := by group
      rw [hh2, wedge_mul_right, map_mul, show q (wedge (h₁ * f₂ * h₁⁻¹) _) = 1 from
        (QuotientGroup.eq_one_iff _).mpr ?_]
      · rw [mul_one]
      · exact Subgroup.subset_closure ⟨h₁ * f₂ * h₁⁻¹, h₁ * (h₁⁻¹ * h₂) * h₁⁻¹,
          (inferInstance : π.ker.Normal).conj_mem _ hrh h₁, rfl⟩
    exact (h2.trans h1).symm
  let sec : G → FreeGroup α := Function.surjInv hπ
  have hsec : ∀ g : G, π (sec g) = g := Function.surjInv_eq hπ
  let f : G → G → NonabelianExteriorSquare (FreeGroup α) ⧸ presentationRelSubgroup π :=
    fun g₁ g₂ ↦ q (wedge (sec g₁) (sec g₂))
  have hf_ca : IsCrossedAlternating f := by
    refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_, fun g ↦ ?_⟩
    · dsimp only [f]
      rw [hq_eq (show π (sec (g₁ * g₂)) = π (sec g₁ * sec g₂) by simp [hsec]) rfl,
        wedge_mul_left, map_mul]
      congr 1
      exact hq_eq (by simp [hsec]) (by simp [hsec])
    · dsimp only [f]
      rw [hq_eq rfl (show π (sec (h₁ * h₂)) = π (sec h₁ * sec h₂) by simp [hsec]),
        wedge_mul_right, map_mul]
      congr 1
      exact hq_eq (by simp [hsec]) (by simp [hsec])
    · dsimp only [f]; rw [wedge_self, map_one]
  let ψ : NonabelianExteriorSquare G →*
      NonabelianExteriorSquare (FreeGroup α) ⧸ presentationRelSubgroup π :=
    NonabelianExteriorSquare.lift f hf_ca
  have hψ_comp : ψ.comp (NonabelianExteriorSquare.map π) = q := by
    refine hom_ext fun x y ↦ ?_
    change ψ (wedge (π x) (π y)) = q (wedge x y)
    rw [lift_wedge]
    exact hq_eq (hsec (π x)) (hsec (π y))
  intro t ht
  rw [← QuotientGroup.eq_one_iff]
  change q t = 1
  rw [← hψ_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp ht, map_one]

/-- **Miller's central-cover presentation isomorphism**: for every group $G$ and every surjective
free presentation $\pi : \mathrm{FreeGroup}\,\alpha \twoheadrightarrow G$ with kernel $R$,
$G \wedge G$ is canonically isomorphic to $\pi.\mathrm{CentralCover} = [F, F] / [F, R]$. -/
noncomputable def centralCoverMulEquiv {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    NonabelianExteriorSquare G ≃* π.CentralCover := by
  have : (presentationRelSubgroup π).Normal := presentationRelSubgroup_normal π
  let eF := freeGroupCommutatorEquiv α
  let qCover : NonabelianExteriorSquare (FreeGroup α) →* π.CentralCover :=
    (MonoidHom.CentralCover.mk π).comp eF.toMonoidHom
  have hqCover_surj : Function.Surjective qCover :=
    (MonoidHom.CentralCover.mk_surjective π).comp eF.surjective
  have hker_qCover : qCover.ker = presentationRelSubgroup π := by
    have hcomm_gen : ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆ =
        Subgroup.closure {x : FreeGroup α | ∃ f : FreeGroup α, ∃ r ∈ π.ker, x = ⁅f, r⁆} := by
      rw [Subgroup.commutator_def]
      congr 1
      ext x
      simp [eq_comm]
    ext t
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MonoidHom.CentralCover.mk_eq_one_iff]
    constructor
    · intro ht
      have hsub : ∀ x : FreeGroup α,
          x ∈ Subgroup.closure {x : FreeGroup α | ∃ f : FreeGroup α, ∃ r ∈ π.ker, x = ⁅f, r⁆} →
          x ∈ (presentationRelSubgroup π).map (commutatorHom (G := FreeGroup α)) := by
        intro x hx
        induction hx using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with ⟨f, r, hr, rfl⟩
          exact ⟨wedge f r, Subgroup.subset_closure ⟨f, r, hr, rfl⟩, commutatorHom_wedge f r⟩
        | one => exact Subgroup.one_mem _
        | mul a b _ _ iha ihb => exact Subgroup.mul_mem _ iha ihb
        | inv a _ iha => exact Subgroup.inv_mem _ iha
      rcases hsub (eF t : FreeGroup α) (hcomm_gen ▸ ht) with ⟨s, hs, hse⟩
      have hts : s = t := injective_commutatorHom_freeGroup α (hse.trans rfl)
      exact hts ▸ hs
    · intro ht
      rw [hcomm_gen]
      induction ht using Subgroup.closure_induction with
      | mem s hs =>
        rcases hs with ⟨f, r, hr, rfl⟩
        change ((freeGroupCommutatorEquiv α (wedge f r) : commutator (FreeGroup α)) :
          FreeGroup α) ∈ _
        rw [freeGroupCommutatorEquiv_wedge]
        exact Subgroup.subset_closure ⟨f, r, hr, rfl⟩
      | one => simp
      | mul a b _ _ iha ihb =>
        have : ((eF (a * b) : commutator (FreeGroup α)) : FreeGroup α) =
            (eF a : FreeGroup α) * (eF b : FreeGroup α) := by simp
        rw [this]
        exact Subgroup.mul_mem _ iha ihb
      | inv a _ iha =>
        have : ((eF a⁻¹ : commutator (FreeGroup α)) : FreeGroup α) = (eF a : FreeGroup α)⁻¹ := by
          simp
        rw [this]
        exact Subgroup.inv_mem _ iha
  let e1 : NonabelianExteriorSquare (FreeGroup α) ⧸ (NonabelianExteriorSquare.map π).ker ≃*
      NonabelianExteriorSquare G :=
    QuotientGroup.quotientKerEquivOfSurjective _ (map_surjective hπ)
  let e2 : NonabelianExteriorSquare (FreeGroup α) ⧸ (NonabelianExteriorSquare.map π).ker ≃*
      NonabelianExteriorSquare (FreeGroup α) ⧸ qCover.ker :=
    QuotientGroup.quotientMulEquivOfEq
      ((ker_map_eq_presentationRelSubgroup π hπ).trans hker_qCover.symm)
  let e3 : NonabelianExteriorSquare (FreeGroup α) ⧸ qCover.ker ≃* π.CentralCover :=
    QuotientGroup.quotientKerEquivOfSurjective qCover hqCover_surj
  exact (e1.symm.trans e2).trans e3

@[simp, grind =]
theorem centralCoverMulEquiv_wedge {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (f h : FreeGroup α) :
    centralCoverMulEquiv π hπ (wedge (π f) (π h)) =
      MonoidHom.CentralCover.mk π
        ⟨⁅f, h⁆, commutator_mem_commutator (mem_top f) (mem_top h)⟩ := by
  have hpre : (QuotientGroup.quotientKerEquivOfSurjective (NonabelianExteriorSquare.map π)
      (map_surjective hπ)).symm (wedge (π f) (π h)) =
      QuotientGroup.mk (wedge f h) := by
    apply (QuotientGroup.quotientKerEquivOfSurjective (NonabelianExteriorSquare.map π)
      (map_surjective hπ)).injective
    rw [MulEquiv.apply_symm_apply, QuotientGroup.quotientKerEquivOfSurjective,
      QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk, map_wedge]
  dsimp only [centralCoverMulEquiv, MulEquiv.trans_apply]
  rw [hpre, QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  congr 1
  exact Subtype.ext (freeGroupCommutatorEquiv_wedge α f h)

@[simp, grind =]
theorem projection_comp_centralCoverMulEquiv {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    (MonoidHom.CentralCover.projection π).comp ↑(centralCoverMulEquiv π hπ) =
      commutatorHom (G := G) := by
  refine hom_ext fun g₁ g₂ ↦ ?_
  obtain ⟨f₁, rfl⟩ := hπ g₁
  obtain ⟨f₂, rfl⟩ := hπ g₂
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, centralCoverMulEquiv_wedge,
    MonoidHom.CentralCover.projection_mk, map_commutatorElement, commutatorHom_wedge]

@[simp, grind =]
theorem projection_centralCoverMulEquiv_apply {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (t : NonabelianExteriorSquare G) :
    MonoidHom.CentralCover.projection π (centralCoverMulEquiv π hπ t) = commutatorHom t :=
  DFunLike.congr_fun (projection_comp_centralCoverMulEquiv π hπ) t

end CentralCoverIso

/-! ### 3. Schur Multiplier Kernel, Cardinality, Universal Cover, and Exterior Center -/

section Consequences

/-- **Miller's Schur-multiplier kernel theorem**: for every group $G : \mathrm{Type}\ u$, the
kernel $\ker(\kappa_G)$ of the commutator homomorphism $\kappa_G : G \wedge G \to G$ is
canonically isomorphic to $\mathrm{Multiplicative}(\mathrm{SchurMultiplier}\, G)$. -/
noncomputable def kerCommutatorHomMulEquivSchurMultiplier (G : Type u) [Group G] :
    (commutatorHom (G := G)).ker ≃* Multiplicative (Group.SchurMultiplier G) := by
  let eCov := centralCoverMulEquiv (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective
  have hker : (commutatorHom (G := G)).ker =
      (MonoidHom.CentralCover.projection (FreeGroup.prod : FreeGroup G →* G)).ker.comap
        eCov.toMonoidHom := by
    ext t
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker, MulEquiv.coe_toMonoidHom,
      projection_centralCoverMulEquiv_apply]
  let e1 : (commutatorHom (G := G)).ker ≃*
      (MonoidHom.CentralCover.projection (FreeGroup.prod : FreeGroup G →* G)).ker :=
    { toFun x := ⟨eCov x.val, by simpa [hker] using x.property⟩
      invFun y := ⟨eCov.symm y.val, by
        rw [MonoidHom.mem_ker, ← projection_centralCoverMulEquiv_apply FreeGroup.prod
          FreeGroup.prod_surjective, MulEquiv.apply_symm_apply]
        exact MonoidHom.mem_ker.mp y.property⟩
      left_inv x := Subtype.ext (eCov.symm_apply_apply x.val)
      right_inv y := Subtype.ext (eCov.apply_symm_apply y.val)
      map_mul' x₁ x₂ := Subtype.ext (eCov.map_mul x₁.val x₂.val) }
  let e2 := (MonoidHom.CentralCover.quotientEquivKerProjection
    (FreeGroup.prod : FreeGroup G →* G)).symm
  let hhopf := (Group.SchurMultiplier.hopfFreeAddEquiv
    (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective).symm
  let e3 : ↥(FreeGroup.prod.ker ⊓ commutator (FreeGroup G)) ⧸
        (⁅(⊤ : Subgroup (FreeGroup G)), FreeGroup.prod.ker⁆).subgroupOf
          (FreeGroup.prod.ker ⊓ commutator (FreeGroup G)) ≃*
      Multiplicative (Group.SchurMultiplier G) :=
    { toFun x := Multiplicative.ofAdd (hhopf (Additive.ofMul x))
      invFun y := Additive.toMul (hhopf.symm (Multiplicative.toAdd y))
      left_inv x := by simp
      right_inv y := by simp
      map_mul' x y := by simp }
  exact (e1.trans e2).trans e3

/-- Characterization of `kerCommutatorHomMulEquivSchurMultiplier G` via
`Group.SchurMultiplier.hopfFreeAddEquiv` and `centralCoverMulEquiv`: a kernel element
$t \in \ker(\kappa_G)$ corresponds to the Hopf class of
$c \in \ker(\mathrm{FreeGroup.prod}) \cap [F, F]$ if and only if `centralCoverMulEquiv`
sends $t$ to `MonoidHom.CentralCover.mk FreeGroup.prod ⟨c.1, c.2.2⟩`. -/
theorem hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquivSchurMultiplier_iff
    (G : Type u) [Group G] (t : (commutatorHom (G := G)).ker)
    (c : ↥((FreeGroup.prod : FreeGroup G →* G).ker ⊓ commutator (FreeGroup G))) :
    Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
        FreeGroup.prod_surjective
        (Multiplicative.toAdd (kerCommutatorHomMulEquivSchurMultiplier G t)) =
      Additive.ofMul (QuotientGroup.mk c) ↔
      centralCoverMulEquiv (FreeGroup.prod : FreeGroup G →* G)
          FreeGroup.prod_surjective t.val =
        MonoidHom.CentralCover.mk (FreeGroup.prod : FreeGroup G →* G)
          ⟨c.val, c.property.2⟩ := by
  let π : FreeGroup G →* G := FreeGroup.prod
  let hπ : Function.Surjective π := FreeGroup.prod_surjective
  let eCov := centralCoverMulEquiv π hπ
  have heq :
      Group.SchurMultiplier.hopfFreeAddEquiv π hπ
          (Multiplicative.toAdd (kerCommutatorHomMulEquivSchurMultiplier G t)) =
        Additive.ofMul ((MonoidHom.CentralCover.quotientEquivKerProjection π).symm
          ⟨eCov t.val, by
            rw [MonoidHom.mem_ker, projection_centralCoverMulEquiv_apply]
            exact t.property⟩) := by
    change Group.SchurMultiplier.hopfFreeAddEquiv π hπ
      ((Group.SchurMultiplier.hopfFreeAddEquiv π hπ).symm _) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [heq, Additive.ofMul.injective.eq_iff,
    ← (MonoidHom.CentralCover.quotientEquivKerProjection π).apply_eq_iff_eq,
    MulEquiv.apply_symm_apply, Subtype.ext_iff,
    MonoidHom.CentralCover.coe_quotientEquivKerProjection_mk]
  rfl

/-- Inverse evaluation of `kerCommutatorHomMulEquivSchurMultiplier G` on the Hopf image of a cycle
$c \in \ker(\mathrm{FreeGroup.prod}) \cap [F, F]$. -/
theorem kerCommutatorHomMulEquivSchurMultiplier_symm_hopfFreeAddEquiv_symm
    (G : Type u) [Group G]
    (c : ↥((FreeGroup.prod : FreeGroup G →* G).ker ⊓ commutator (FreeGroup G))) :
    ((kerCommutatorHomMulEquivSchurMultiplier G).symm
        (Multiplicative.ofAdd
          ((Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
              FreeGroup.prod_surjective).symm (Additive.ofMul (QuotientGroup.mk c)))) :
        NonabelianExteriorSquare G) =
      (centralCoverMulEquiv (FreeGroup.prod : FreeGroup G →* G)
          FreeGroup.prod_surjective).symm
        (MonoidHom.CentralCover.mk (FreeGroup.prod : FreeGroup G →* G)
          ⟨c.val, c.property.2⟩) := by
  let π : FreeGroup G →* G := FreeGroup.prod
  let hπ : Function.Surjective π := FreeGroup.prod_surjective
  let x := Multiplicative.ofAdd
    ((Group.SchurMultiplier.hopfFreeAddEquiv π hπ).symm
      (Additive.ofMul (QuotientGroup.mk c)))
  have hx := (hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquivSchurMultiplier_iff G
    ((kerCommutatorHomMulEquivSchurMultiplier G).symm x) c).mp (by
      rw [MulEquiv.apply_symm_apply]
      change Group.SchurMultiplier.hopfFreeAddEquiv π hπ
        ((Group.SchurMultiplier.hopfFreeAddEquiv π hπ).symm _) = _
      rw [AddEquiv.apply_symm_apply])
  apply (centralCoverMulEquiv π hπ).injective
  rw [MulEquiv.apply_symm_apply]
  exact hx

/-- If $G$ is finite, then its non-abelian exterior square $G \wedge G$ is finite. -/
instance instFinite (G : Type u) [Group G] [Finite G] :
    Finite (NonabelianExteriorSquare G) := by
  have hker : Finite (commutatorHom (G := G)).ker :=
    Finite.of_equiv _ (kerCommutatorHomMulEquivSchurMultiplier G).symm.toEquiv
  have hrange : Finite (commutatorHom (G := G)).range := Subtype.finite
  exact (MonoidHom.finite_iff_finite_ker_range (commutatorHom (G := G))).mpr ⟨hker, hrange⟩

/-- **Miller's cardinality formula**: for every group $G$,
$|G \wedge G| = |M(G)| \cdot |[G, G]|$ (in the sense of `Nat.card`). -/
theorem natCard_eq_mul (G : Type u) [Group G] :
    Nat.card (NonabelianExteriorSquare G) =
      Nat.card (Group.SchurMultiplier G) * Nat.card (commutator G) := by
  have hcard := Nat.card_congr
    (QuotientGroup.quotientKerEquivRange (commutatorHom (G := G))).toEquiv
  have hindex : (commutatorHom (G := G)).ker.index *
      Nat.card (commutatorHom (G := G)).ker = Nat.card (NonabelianExteriorSquare G) :=
    (commutatorHom (G := G)).ker.index_mul_card
  rw [← hindex, Subgroup.index_eq_card, hcard, range_commutatorHom]
  have hker : Nat.card (commutatorHom (G := G)).ker = Nat.card (Group.SchurMultiplier G) := by
    calc Nat.card (commutatorHom (G := G)).ker
        = Nat.card (Multiplicative (Group.SchurMultiplier G)) :=
          Nat.card_congr (kerCommutatorHomMulEquivSchurMultiplier G).toEquiv
      _ = Nat.card (Group.SchurMultiplier G) := Nat.card_congr Multiplicative.toAdd
  rw [hker, mul_comm]

/-- For every perfect group $G$, $\kappa_G : G \wedge G \to_* G$ is a universal central
extension of $G$. -/
theorem isUniversalCentralExtension_commutatorHom {G : Type u} [Group G] [Group.IsPerfect G] :
    (commutatorHom (G := G)).IsUniversalCentralExtension.{w} := by
  let eCov := centralCoverMulEquiv (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective
  have hU := MonoidHom.CentralCover.isUniversalCentralExtension_projection.{w}
    (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective
  refine ⟨⟨commutatorHom_surjective_of_isPerfect, ker_commutatorHom_le_center⟩, fun E' _ q hq ↦ ?_⟩
  obtain ⟨f₀, hf₀, huniq⟩ := hU.existsUnique_comp_eq hq
  refine ⟨f₀.comp eCov.toMonoidHom, ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [← MonoidHom.comp_assoc, hf₀, MulEquiv.toMonoidHom_eq_coe,
      projection_comp_centralCoverMulEquiv]
  · have hg' : q.comp (g.comp eCov.symm.toMonoidHom) =
        MonoidHom.CentralCover.projection FreeGroup.prod := by
      rw [← MonoidHom.comp_assoc, hg]
      refine MonoidHom.ext fun x ↦ ?_
      change commutatorHom (eCov.symm x) = MonoidHom.CentralCover.projection FreeGroup.prod x
      rw [← projection_centralCoverMulEquiv_apply FreeGroup.prod FreeGroup.prod_surjective,
        MulEquiv.apply_symm_apply]
    have hcomp := huniq (g.comp eCov.symm.toMonoidHom) hg'
    refine MonoidHom.ext fun t ↦ ?_
    have ht := DFunLike.congr_fun hcomp (eCov t)
    simpa using ht

private lemma commute_of_forall_wedge_eq_one {G : Type u} [Group G] {g : G}
    (hg : ∀ y : G, wedge g y = 1) (y : G) : g * y = y * g := by
  have hcomm : ⁅y, g⁆ = 1 := by
    rw [← commutatorHom_wedge y g, wedge_swap, hg y, inv_one, map_one]
  exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm

/-- The **exterior center** $Z^\wedge(G) = \{g \in G \mid \forall y \in G,\; g \wedge y = 1\}$
of a group $G$. -/
def exteriorCenter (G : Type u) [Group G] : Subgroup G where
  carrier := {g : G | ∀ y : G, wedge g y = 1}
  one_mem' y := wedge_one_left y
  mul_mem' {g₁ g₂} hg₁ hg₂ y := by
    have hc : g₁ * g₂ * g₁⁻¹ = g₂ := by
      rw [commute_of_forall_wedge_eq_one hg₁ g₂, mul_inv_cancel_right]
    rw [wedge_mul_left, hc, hg₂ (g₁ * y * g₁⁻¹), hg₁ y, mul_one]
  inv_mem' {g} hg y := by
    rw [wedge_inv_left, hg (g⁻¹ * y * g), inv_one]

/-- Definitional unfolding of `NonabelianExteriorSquare.exteriorCenter`. -/
theorem exteriorCenter_def (G : Type u) [Group G] :
    (exteriorCenter G : Set G) = {g : G | ∀ y : G, wedge g y = 1} := by
  rfl

/-- Membership characterization for `NonabelianExteriorSquare.exteriorCenter`:
$g \in Z^\wedge(G)$ if and only if $g \wedge y = 1$ for all $y \in G$. -/
@[simp, grind =]
theorem mem_exteriorCenter_iff {G : Type u} [Group G] {g : G} :
    g ∈ exteriorCenter G ↔ ∀ y : G, wedge g y = 1 := by
  simp [← SetLike.mem_coe, exteriorCenter_def]

/-- The exterior center $Z^\wedge(G)$ is contained in the center $Z(G)$. -/
theorem exteriorCenter_le_center (G : Type u) [Group G] :
    exteriorCenter G ≤ Subgroup.center G := by
  intro g hg
  refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
  exact (commute_of_forall_wedge_eq_one (mem_exteriorCenter_iff.mp hg) y).symm

/-- The exterior center $Z^\wedge(G)$ is a normal subgroup of $G$. -/
instance instNormalExteriorCenter (G : Type u) [Group G] : (exteriorCenter G).Normal :=
  Subgroup.normal_of_le_center (exteriorCenter_le_center G)

/-- **Beyl–Tappe–Ellis exterior-center theorem**: for every group $G$, the exterior center
$Z^\wedge(G)$ equals the epicenter `Group.epicenter G`. -/
theorem exteriorCenter_eq_epicenter (G : Type u) [Group G] :
    exteriorCenter G = Group.epicenter G := by
  let π : FreeGroup G →* G := FreeGroup.prod
  have hπ : Function.Surjective π := FreeGroup.prod_surjective
  let N : Subgroup (FreeGroup G) := ⁅(⊤ : Subgroup (FreeGroup G)), π.ker⁆
  let q₀ : FreeGroup G →* FreeGroup G ⧸ N := QuotientGroup.mk' N
  rw [Group.epicenter_eq_map_center_free_quotient (G := G) π hπ]
  let eF := freeGroupCommutatorEquiv G
  have hequiv : ∀ f : FreeGroup G, (∀ h : FreeGroup G, wedge (π f) (π h) = 1) ↔
      q₀ f ∈ Subgroup.center (FreeGroup G ⧸ N) := by
    intro f
    constructor
    · intro hf
      refine Subgroup.mem_center_iff.mpr fun u ↦ ?_
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N u
      refine (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
      rw [← map_commutatorElement]
      rw [show q₀ ⁅f, h⁆ = QuotientGroup.mk (s := N) ⁅f, h⁆ from rfl, QuotientGroup.eq_one_iff]
      have hker : wedge f h ∈ (NonabelianExteriorSquare.map π).ker := by
        rw [MonoidHom.mem_ker, map_wedge]
        exact hf h
      rw [ker_map_eq_presentationRelSubgroup π hπ] at hker
      have hcomm_gen : N =
          Subgroup.closure {x : FreeGroup G | ∃ a : FreeGroup G, ∃ r ∈ π.ker, x = ⁅a, r⁆} := by
        rw [show N = ⁅(⊤ : Subgroup (FreeGroup G)), π.ker⁆ from rfl, Subgroup.commutator_def]
        congr 1
        ext x
        simp [eq_comm]
      rw [hcomm_gen]
      have him : ∀ t : NonabelianExteriorSquare (FreeGroup G),
          t ∈ presentationRelSubgroup π →
          (eF t : FreeGroup G) ∈ Subgroup.closure
            {x : FreeGroup G | ∃ a : FreeGroup G, ∃ r ∈ π.ker, x = ⁅a, r⁆} := by
        intro t ht
        induction ht using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with ⟨a, r, hr, rfl⟩
          change ((freeGroupCommutatorEquiv G (wedge a r) : commutator (FreeGroup G)) :
            FreeGroup G) ∈ _
          rw [freeGroupCommutatorEquiv_wedge]
          exact Subgroup.subset_closure ⟨a, r, hr, rfl⟩
        | one => simp
        | mul x y _ _ ihx ihy =>
          have : ((eF (x * y) : commutator (FreeGroup G)) : FreeGroup G) =
              (eF x : FreeGroup G) * (eF y : FreeGroup G) := by simp
          rw [this]
          exact Subgroup.mul_mem _ ihx ihy
        | inv x _ ihx =>
          have : ((eF x⁻¹ : commutator (FreeGroup G)) : FreeGroup G) = (eF x : FreeGroup G)⁻¹ := by
            simp
          rw [this]
          exact Subgroup.inv_mem _ ihx
      have hres := him (wedge f h) hker
      rwa [show (eF (wedge f h) : FreeGroup G) = ⁅f, h⁆ from
        freeGroupCommutatorEquiv_wedge G f h] at hres
    · intro hcen h
      have hcomm : ⁅q₀ f, q₀ h⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hcen (q₀ h)).symm
      rw [← map_commutatorElement] at hcomm
      have hN : ⁅f, h⁆ ∈ N := (QuotientGroup.eq_one_iff _).mp hcomm
      have hcc : centralCoverMulEquiv π hπ (wedge (π f) (π h)) = 1 := by
        rw [centralCoverMulEquiv_wedge, MonoidHom.CentralCover.mk_eq_one_iff]
        exact hN
      exact (centralCoverMulEquiv π hπ).injective (hcc.trans (map_one _).symm)
  ext g
  simp only [mem_exteriorCenter_iff, Subgroup.mem_map]
  constructor
  · intro hg
    obtain ⟨f, rfl⟩ := hπ g
    refine ⟨q₀ f, (hequiv f).mp fun h ↦ hg (π h), rfl⟩
  · rintro ⟨z, hz, rfl⟩ y
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨h, rfl⟩ := hπ y
    exact ((hequiv f).mpr hz) h

/-- A group isomorphism preserves and reflects membership in
`NonabelianExteriorSquare.exteriorCenter`. -/
theorem mem_exteriorCenter_map_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) {g : G} : e g ∈ exteriorCenter H ↔ g ∈ exteriorCenter G := by
  simp only [mem_exteriorCenter_iff]
  refine ⟨fun hg h ↦ ?_, fun hg h' ↦ ?_⟩
  · apply (mapEquiv e).injective
    rw [map_one, mapEquiv_apply, map_wedge]
    exact hg (e h)
  · obtain ⟨h, rfl⟩ := e.surjective h'
    rw [← MulEquiv.coe_toMonoidHom e, ← map_wedge, hg h, map_one]

/-- The exterior center is invariant under group isomorphisms:
$e(Z^\wedge(G)) = Z^\wedge(H)$. -/
theorem exteriorCenter_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    (exteriorCenter G).map e.toMonoidHom = exteriorCenter H := by
  ext h
  refine ⟨?_, fun hh ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact (mem_exteriorCenter_map_iff e).mpr hg
  · obtain ⟨g, rfl⟩ := e.surjective h
    exact ⟨g, (mem_exteriorCenter_map_iff e).mp hh, rfl⟩

/-- **Exterior Center Capability Criterion**: a group $G$ is capable if and only if its exterior
center $Z^\wedge(G)$ is trivial. -/
theorem isCapable_iff_exteriorCenter_eq_bot {G : Type u} [Group G] :
    Group.IsCapable G ↔ exteriorCenter G = ⊥ := by
  rw [Group.isCapable_iff_epicenter_eq_bot, exteriorCenter_eq_epicenter]

/-- If $G / N$ is capable for a normal subgroup $N \trianglelefteq G$, then
$Z^\wedge(G) \le N$. -/
theorem exteriorCenter_le_of_isCapable_quotient {G : Type u} [Group G]
    {N : Subgroup G} [N.Normal] (hcap : Group.IsCapable (G ⧸ N)) :
    exteriorCenter G ≤ N := by
  rw [exteriorCenter_eq_epicenter]
  exact Group.epicenter_le_of_isCapable_quotient hcap

/-- For any cyclic group $G$, the exterior center equals the whole group:
$Z^\wedge(G) = \top$. -/
theorem exteriorCenter_eq_top_of_isCyclic (G : Type u) [Group G] [IsCyclic G] :
    exteriorCenter G = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  have hpow_right : ∀ n : ℕ, wedge a (a ^ n) = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, wedge_one_right]
    | succ n ih =>
      rw [pow_succ, wedge_mul_right, ih, one_mul]
      have hcomm : a ^ n * a * (a ^ n)⁻¹ = a := by
        rw [← pow_succ, pow_succ', mul_inv_cancel_right]
      rw [hcomm, wedge_self]
  have hzpow_right : ∀ m : ℤ, wedge a (a ^ m) = 1 := by
    intro m
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hpow_right n
    | negSucc n =>
      rw [zpow_negSucc, wedge_inv_right]
      have hcomm : (a ^ (n + 1))⁻¹ * a * a ^ (n + 1) = a := by
        rw [mul_assoc, (Commute.pow_right (Commute.refl a) (n + 1)).eq, inv_mul_cancel_left]
      rw [hcomm, hpow_right, inv_one]
  have hleft_nat : ∀ (n : ℕ) (m : ℤ), wedge (a ^ n) (a ^ m) = 1 := by
    intro n m
    induction n with
    | zero => rw [pow_zero, wedge_one_left]
    | succ n ih =>
      rw [pow_succ', wedge_mul_left]
      have ha1 : a * a ^ n * a⁻¹ = a ^ n := by
        rw [← pow_succ', pow_succ, mul_inv_cancel_right]
      have ha2 : a * a ^ m * a⁻¹ = a ^ m := by
        rw [Commute.eq (Commute.zpow_right (Commute.refl a) m), mul_inv_cancel_right]
      rw [ha1, ha2, ih, hzpow_right, one_mul]
  have hleft_zpow : ∀ k m : ℤ, wedge (a ^ k) (a ^ m) = 1 := by
    intro k m
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hleft_nat n m
    | negSucc n =>
      rw [zpow_negSucc, wedge_inv_left]
      have ha2 : (a ^ (n + 1))⁻¹ * a ^ m * a ^ (n + 1) = a ^ m := by
        rw [mul_assoc, (((Commute.refl a).pow_left (n + 1)).zpow_right m).symm.eq,
          inv_mul_cancel_left]
      rw [ha2, hleft_nat, inv_one]
  rw [mem_exteriorCenter_iff]
  intro h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha g)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha h)
  exact hleft_zpow k m

end Consequences

end NonabelianExteriorSquare
