module

public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.GroupTheory.DivisibleHull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Freiman Dimension, Two-Dimensional Progressions, and Joint Choosability

This module establishes three structural results in additive combinatorics (Tao–Vu, Chapters 5
and 6; Nathanson):

1. **Affine rank and Freiman `k`-dimension**: for a finite subset `A'` of a `ℚ`-vector space `V`,
   its affine rank `Finset.ratAffineRank A'` is `Module.finrank ℚ (vectorSpan ℚ (A' : Set V))`.
   For a finite subset `A` of an abelian group `Z`, its Freiman `k`-dimension
   `Finset.freimanDim k A` is the supremum of `ratAffineRank A'` over all `ℚ`-vector spaces `V`
   (in the same universe as `Z`) and all Freiman `k`-isomorphic copies `A' ⊆ V` of `A`. Every
   copy satisfies `ratAffineRank A' ≤ #A - 1` (for `A.Nonempty`), and whenever `Z` is
   torsion-free (`IsAddTorsionFree Z`), `DivisibleHull Z` realizes `A` inside a `ℚ`-vector space,
   ensuring that `freimanDim k A` is attained by a Freiman `k`-isomorphic copy and bounds every
   other copy across arbitrary universes.
2. **Freiman `2`-isomorphism of two-dimensional arithmetic progressions**: for positive integers
   `l₁, l₂ : ℤ`, the map `(i, j) ↦ i + 2 * l₁ * j` is a Freiman `2`-isomorphism between the
   integer rectangle `Set.intBox l₁ l₂` and the two-dimensional arithmetic progression
   `Set.twoDimAP l₁ l₂ ⊆ ℤ`.
3. **Van der Waerden's theorem and uniform joint `k`-choosability**: building on
   `PaperLib.Combinatorics.Ramsey.VanDerWaerden`, we package Van der Waerden's theorem in
   `Nat.exists_van_der_waerden` and deduce that for every `k ≥ 1` and `m : ℕ`, there is a uniform
   length `N = N(k, m) ≥ 1` such that the conjunction of any `m` individually `k`-choosable
   properties (`Set.IsAPChoosable`) on any subset `A` of any abelian group `G` is `N`-choosable on
   `A`.

## Main declarations

* `Finset.ratAffineRank`, `Finset.ratAffineRank_def`, `Finset.ratAffineRank_le_card_sub_one`,
  `Finset.ratAffineRank_le_card`: rational affine rank of a finite subset of a `ℚ`-vector space.
* `Finset.freimanDim`, `Finset.freimanDim_def`,
  `Finset.exists_isAddFreimanIso_divisibleHull`,
  `Finset.exists_isAddFreimanIso_ratAffineRank_eq_freimanDim`,
  `Finset.ratAffineRank_le_freimanDim`, `Finset.freimanDim_le_card_sub_one`: realizability and
  maximality of Freiman `k`-dimension for torsion-free abelian groups.
* `Set.intBox`, `Set.twoDimAP`, `Set.isAddFreimanIso_twoDimAP`: explicit Freiman `2`-isomorphism
  between a 2D integer box and a 2D arithmetic progression in `ℤ`.
* `Nat.exists_van_der_waerden`: Van der Waerden's theorem for monochromatic arithmetic
  progressions.
* `Set.IsAPChoosable`, `Set.isAPChoosable_def`, `Set.isAPChoosable_iff`,
  `Set.exists_joint_isAPChoosable`: uniform joint `k`-choosability along arithmetic progressions.

## Source correspondence

* `def:add_freiman_dim`: `Finset.ratAffineRank`, `Finset.ratAffineRank_def`, `Finset.freimanDim`,
  `Finset.freimanDim_def`
* `thm:add_freiman_dim_realizable`: `Finset.ratAffineRank_le_card_sub_one`,
  `Finset.ratAffineRank_le_card`, `Finset.exists_isAddFreimanIso_divisibleHull`,
  `Finset.exists_isAddFreimanIso_ratAffineRank_eq_freimanDim`,
  `Finset.ratAffineRank_le_freimanDim`, `Finset.freimanDim_le_card_sub_one`,
  `Finset.freimanDim_pair_int`
* `thm:add_two_dim_ap_freiman`: `Set.intBox`, `Set.intBox_def`, `Set.mem_intBox_iff`,
  `Set.twoDimAP`, `Set.twoDimAP_def`, `Set.mem_twoDimAP_iff`, `Set.isAddFreimanIso_twoDimAP`
* `thm:add_vdw_joint_choosable`: `Nat.exists_van_der_waerden`, `Set.IsAPChoosable`,
  `Set.isAPChoosable_def`, `Set.isAPChoosable_iff`, `Set.exists_joint_isAPChoosable`,
  `Set.exists_isAPChoosable_and_not_int`
-/

@[expose] public section

universe u v

open Finset
open scoped Pointwise

namespace Finset

section FreimanDimension

/-- The rational affine rank of a finite subset `A'` of a `ℚ`-vector space `V`, defined as the
`ℚ`-dimension of the direction submodule `vectorSpan ℚ (A' : Set V)`. -/
noncomputable def ratAffineRank {V : Type*} [AddCommGroup V] [Module ℚ V] (A' : Finset V) : ℕ :=
  Module.finrank ℚ (vectorSpan ℚ (A' : Set V))

/-- Definitional unfolding of `Finset.ratAffineRank`. -/
theorem ratAffineRank_def {V : Type*} [AddCommGroup V] [Module ℚ V] (A' : Finset V) :
    ratAffineRank A' = Module.finrank ℚ (vectorSpan ℚ (A' : Set V)) :=
  rfl

@[simp, grind =]
theorem ratAffineRank_empty {V : Type*} [AddCommGroup V] [Module ℚ V] :
    ratAffineRank (∅ : Finset V) = 0 := by
  rw [ratAffineRank_def, Finset.coe_empty, vectorSpan_empty, finrank_bot]

@[simp, grind =]
theorem ratAffineRank_singleton {V : Type*} [AddCommGroup V] [Module ℚ V] (a : V) :
    ratAffineRank ({a} : Finset V) = 0 := by
  rw [ratAffineRank_def, Finset.coe_singleton, vectorSpan_singleton, finrank_bot]

/-- For a nonempty finite subset `A'` of a `ℚ`-vector space `V`, `ratAffineRank A' ≤ #A' - 1`. -/
theorem ratAffineRank_le_card_sub_one {V : Type*} [AddCommGroup V] [Module ℚ V]
    {A' : Finset V} (hA' : A'.Nonempty) :
    ratAffineRank A' ≤ #A' - 1 := by
  classical
  obtain ⟨p, hp⟩ := hA'
  rw [ratAffineRank_def, vectorSpan_eq_span_vsub_finset_right_ne ℚ hp]
  have hle :
      Module.finrank ℚ (Submodule.span ℚ (((A'.erase p).image (· -ᵥ p) : Finset V) : Set V)) ≤
        #((A'.erase p).image (· -ᵥ p)) :=
    finrank_span_finset_le_card ((A'.erase p).image (· -ᵥ p))
  have hcard : #((A'.erase p).image (· -ᵥ p)) ≤ #A' - 1 := by
    calc
      #((A'.erase p).image (· -ᵥ p)) ≤ #(A'.erase p) := Finset.card_image_le
      _ = #A' - 1 := Finset.card_erase_of_mem hp
  exact le_trans hle hcard

/-- For any finite subset `A'` of a `ℚ`-vector space `V`, `ratAffineRank A' ≤ #A'`. -/
theorem ratAffineRank_le_card {V : Type*} [AddCommGroup V] [Module ℚ V] (A' : Finset V) :
    ratAffineRank A' ≤ #A' := by
  rcases A'.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact le_trans (ratAffineRank_le_card_sub_one hne) (Nat.sub_le _ _)

/-- The Freiman `k`-dimension of a finite subset `A` of an abelian group `Z`, defined as the
supremum of `ratAffineRank A'` over all `ℚ`-vector spaces `V : Type u` (same universe as `Z`) and
all Freiman `k`-isomorphic copies `A' ⊆ V` of `A`. -/
noncomputable def freimanDim {Z : Type u} [AddCommGroup Z] (k : ℕ) (A : Finset Z) : ℕ :=
  sSup {d : ℕ |
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℚ V) (A' : Finset V) (φ : Z → V),
      IsAddFreimanIso k (A : Set Z) (A' : Set V) φ ∧ ratAffineRank A' = d}

/-- Definitional unfolding of `Finset.freimanDim`. -/
theorem freimanDim_def {Z : Type u} [AddCommGroup Z] (k : ℕ) (A : Finset Z) :
    freimanDim k A =
      sSup {d : ℕ |
        ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℚ V) (A' : Finset V) (φ : Z → V),
          IsAddFreimanIso k (A : Set Z) (A' : Set V) φ ∧ ratAffineRank A' = d} :=
  rfl

/-- Every Freiman `k`-isomorphic copy `A'` of `A` in any `ℚ`-vector space `V` has cardinality
equal to `#A`. -/
theorem card_eq_of_isAddFreimanIso {Z V : Type*} [AddCommMonoid Z] [AddCommMonoid V]
    {k : ℕ} {A : Finset Z} {A' : Finset V} {φ : Z → V}
    (hφ : IsAddFreimanIso k (A : Set Z) (A' : Set V) φ) :
    #A' = #A := by
  exact (Finset.card_bij (fun a _ ↦ φ a) (fun a ha ↦ hφ.bijOn.mapsTo ha)
    (fun _ ha₁ _ ha₂ h ↦ hφ.bijOn.injOn ha₁ ha₂ h)
    (fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := hφ.bijOn.surjOn hb
      exact ⟨a, ha, rfl⟩)).symm

/-- Every Freiman `k`-isomorphic copy `A'` of `A` in a `ℚ`-vector space has affine rank at most
`#A`. -/
theorem ratAffineRank_le_card_of_isAddFreimanIso {Z V : Type*} [AddCommGroup Z]
    [AddCommGroup V] [Module ℚ V] {k : ℕ} {A : Finset Z} {A' : Finset V} {φ : Z → V}
    (hφ : IsAddFreimanIso k (A : Set Z) (A' : Set V) φ) :
    ratAffineRank A' ≤ #A := by
  rw [← card_eq_of_isAddFreimanIso hφ]
  exact ratAffineRank_le_card A'

/-- Every Freiman `k`-isomorphic copy `A'` of a nonempty `A` in a `ℚ`-vector space has affine rank
at most `#A - 1`. -/
theorem ratAffineRank_le_card_sub_one_of_isAddFreimanIso {Z V : Type*} [AddCommGroup Z]
    [AddCommGroup V] [Module ℚ V] {k : ℕ} {A : Finset Z} (hA : A.Nonempty)
    {A' : Finset V} {φ : Z → V} (hφ : IsAddFreimanIso k (A : Set Z) (A' : Set V) φ) :
    ratAffineRank A' ≤ #A - 1 := by
  have hA' : A'.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨φ a, hφ.bijOn.mapsTo ha⟩
  rw [← card_eq_of_isAddFreimanIso hφ]
  exact ratAffineRank_le_card_sub_one hA'

/-- In a torsion-free abelian group `Z`, the canonical map into the `ℚ`-vector space
`DivisibleHull Z` realizes every finite `A ⊆ Z` as a Freiman `k`-isomorphic copy for every `k`. -/
theorem exists_isAddFreimanIso_divisibleHull {Z : Type u} [AddCommGroup Z] [IsAddTorsionFree Z]
    (k : ℕ) (A : Finset Z) :
    ∃ A' : Finset (DivisibleHull Z),
      IsAddFreimanIso k (A : Set Z) (A' : Set (DivisibleHull Z))
        (DivisibleHull.coeAddMonoidHom Z) := by
  let f : Z →+ DivisibleHull Z := DivisibleHull.coeAddMonoidHom Z
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hmk : DivisibleHull.mk a 1 = DivisibleHull.mk b 1 := hab
    obtain ⟨u, hu⟩ := DivisibleHull.mk_eq_mk.mp hmk
    simp only [PNat.val_ofNat, one_smul] at hu
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute u.ne_zero (AddCommute.all a b) hu
  let A' : Finset (DivisibleHull Z) := (A.finite_toSet.image f).toFinset
  refine ⟨A', ?_⟩
  have hcoe : (A' : Set (DivisibleHull Z)) = f '' (A : Set Z) :=
    Set.Finite.coe_toFinset _
  refine ⟨?_, ?_⟩
  · rw [hcoe]
    exact ⟨Set.mapsTo_image f _, hf_inj.injOn, Set.surjOn_image f _⟩
  · intro s t _ _ _ _
    rw [← map_multiset_sum f s, ← map_multiset_sum f t]
    exact hf_inj.eq_iff

/-- **Realizability of Freiman `k`-dimension**: for any finite subset `A` of a torsion-free abelian
group `Z : Type u`, there exist a `ℚ`-vector space `V : Type u` and a Freiman `k`-isomorphic copy
`A' ⊆ V` of `A` attaining `ratAffineRank A' = freimanDim k A`. -/
theorem exists_isAddFreimanIso_ratAffineRank_eq_freimanDim {Z : Type u} [AddCommGroup Z]
    [IsAddTorsionFree Z] (k : ℕ) (A : Finset Z) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℚ V) (A' : Finset V) (φ : Z → V),
      IsAddFreimanIso k (A : Set Z) (A' : Set V) φ ∧ ratAffineRank A' = freimanDim k A := by
  let S : Set ℕ :=
    {d : ℕ |
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℚ V) (A' : Finset V) (φ : Z → V),
        IsAddFreimanIso k (A : Set Z) (A' : Set V) φ ∧ ratAffineRank A' = d}
  have hne : S.Nonempty := by
    obtain ⟨A', hA'⟩ := exists_isAddFreimanIso_divisibleHull k A
    exact ⟨ratAffineRank A', DivisibleHull Z, inferInstance, inferInstance, A',
      DivisibleHull.coeAddMonoidHom Z, hA', rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨#A, ?_⟩
    rintro d ⟨V, _, _, A', φ, hφ, rfl⟩
    exact ratAffineRank_le_card_of_isAddFreimanIso hφ
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  simpa [freimanDim_def, S] using hmem

/-- **Maximality of Freiman `k`-dimension**: every Freiman `k`-isomorphic copy `A'` of `A` in any
`ℚ`-vector space `V : Type v` (in any universe `v`) satisfies
`ratAffineRank A' ≤ freimanDim k A`. -/
theorem ratAffineRank_le_freimanDim {Z : Type u} {V : Type v} [AddCommGroup Z]
    [AddCommGroup V] [Module ℚ V] {k : ℕ} {A : Finset Z} {A' : Finset V} {φ : Z → V}
    (hφ : IsAddFreimanIso k (A : Set Z) (A' : Set V) φ) :
    ratAffineRank A' ≤ freimanDim k A := by
  classical
  rcases A'.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · let W : Submodule ℚ V := vectorSpan ℚ (A' : Set V)
    have hW_fin : Module.Finite ℚ W := by
      rw [show W = Submodule.span ℚ (((A'.erase p).image (· -ᵥ p) : Finset V) : Set V) from
        vectorSpan_eq_span_vsub_finset_right_ne ℚ hp]
      exact Module.Finite.span_of_finite ℚ (Finset.finite_toSet _)
    let d : ℕ := ratAffineRank A'
    let b : Module.Basis (Fin d) ℚ W :=
      @Module.finBasis ℚ W _ _ _ inferInstance inferInstance hW_fin
    let U : Type u := ULift.{u} (Fin d → ℚ)
    let e : W ≃ₗ[ℚ] U := b.equivFun.trans (ULift.moduleEquiv (R := ℚ) (M := Fin d → ℚ)).symm
    let g : V → U := fun v ↦ if hv : v - p ∈ W then e ⟨v - p, hv⟩ else 0
    have hmem_W : ∀ v ∈ A', v - p ∈ W := fun v hv ↦ vsub_mem_vectorSpan ℚ hv hp
    have hg_eq : ∀ v (hv : v ∈ A'), g v = e ⟨v - p, hmem_W v hv⟩ := fun v hv ↦ by
      simp [g, hmem_W v hv]
    have hg_inj : Set.InjOn g (A' : Set V) := by
      intro v₁ hv₁ v₂ hv₂ h
      rw [hg_eq v₁ hv₁, hg_eq v₂ hv₂] at h
      have hsub : v₁ - p = v₂ - p := congrArg Subtype.val (e.injective h)
      exact sub_left_inj.mp hsub
    have hg_sum : ∀ s : Multiset V, (∀ v ∈ s, v ∈ A') →
        ∃ hs : s.sum - s.card • p ∈ W, (s.map g).sum = e ⟨s.sum - s.card • p, hs⟩ := by
      intro s
      refine Multiset.induction_on s ?_ ?_
      · intro _
        refine ⟨by simp, ?_⟩
        simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero, zero_smul, sub_zero]
        exact (map_zero e).symm
      · intro x s ih hxs
        have hx : x ∈ A' := hxs x (Multiset.mem_cons_self x s)
        obtain ⟨hs, heq⟩ := ih fun v hv ↦ hxs v (Multiset.mem_cons_of_mem hv)
        have hstep : (x ::ₘ s).sum - (x ::ₘ s).card • p = (x - p) + (s.sum - s.card • p) := by
          simp only [Multiset.sum_cons, Multiset.card_cons, add_nsmul, one_nsmul]
          abel
        refine ⟨hstep.symm ▸ W.add_mem (hmem_W x hx) hs, ?_⟩
        simp only [Multiset.map_cons, Multiset.sum_cons, hg_eq x hx, heq, ← map_add]
        congr 1
        ext
        dsimp only [Submodule.coe_add]
        simpa only [Multiset.sum_cons] using hstep.symm
    let B : Finset U := A'.image g
    let ψ : Z → U := g ∘ φ
    have hψ : IsAddFreimanIso k (A : Set Z) (B : Set U) ψ := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro a ha
        exact mem_coe.mpr (mem_image_of_mem g (mem_coe.mp (hφ.bijOn.mapsTo ha)))
      · intro a₁ ha₁ a₂ ha₂ h
        exact hφ.bijOn.injOn ha₁ ha₂ (hg_inj (hφ.bijOn.mapsTo ha₁) (hφ.bijOn.mapsTo ha₂) h)
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hu)
        obtain ⟨a, ha, rfl⟩ := hφ.bijOn.surjOn (mem_coe.mpr hv)
        exact ⟨a, ha, rfl⟩
      · intro s t hs ht hsc htc
        have hs' : ∀ v ∈ s.map φ, v ∈ A' := fun v hv ↦ by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hv
          exact mem_coe.mp (hφ.bijOn.mapsTo (hs ha))
        have ht' : ∀ v ∈ t.map φ, v ∈ A' := fun v hv ↦ by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hv
          exact mem_coe.mp (hφ.bijOn.mapsTo (ht ha))
        obtain ⟨hWs, heqs⟩ := hg_sum (s.map φ) hs'
        obtain ⟨hWt, heqt⟩ := hg_sum (t.map φ) ht'
        have hcards : (s.map φ).card = k := by simp [hsc]
        have hcardt : (t.map φ).card = k := by simp [htc]
        have hms : s.map ψ = (s.map φ).map g := (Multiset.map_map g φ s).symm
        have hmt : t.map ψ = (t.map φ).map g := (Multiset.map_map g φ t).symm
        rw [hms, hmt, heqs, heqt, e.injective.eq_iff, Subtype.mk.injEq, hcards, hcardt,
          sub_left_inj]
        exact hφ.map_sum_eq_map_sum hs ht hsc htc
    have hrankB : ratAffineRank B = d := by
      have hW_def : ∀ y, y ∈ W ↔ y ∈ Submodule.span ℚ ((A' : Set V) -ᵥ (A' : Set V)) := fun y ↦ by
        rw [show W = vectorSpan ℚ (A' : Set V) from rfl, vectorSpan_def]
      have hspan_top : vectorSpan ℚ (B : Set U) = ⊤ := by
        rw [eq_top_iff]
        intro u _
        obtain ⟨w, rfl⟩ := e.surjective u
        have hgen : ∀ x (hx : x ∈ W), e ⟨x, hx⟩ ∈ vectorSpan ℚ (B : Set U) := by
          intro x hx
          refine Submodule.span_induction (p := fun y hy ↦
            e ⟨y, (hW_def y).mpr hy⟩ ∈ vectorSpan ℚ (B : Set U)) ?_ ?_ ?_ ?_ ((hW_def x).mp hx)
          · rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
            have hdiff : (⟨v₁ -ᵥ v₂, vsub_mem_vectorSpan ℚ hv₁ hv₂⟩ : W) =
                ⟨v₁ - p, hmem_W v₁ hv₁⟩ - ⟨v₂ - p, hmem_W v₂ hv₂⟩ := by
              ext
              simp [vsub_eq_sub]
            rw [hdiff, map_sub, ← hg_eq v₁ hv₁, ← hg_eq v₂ hv₂]
            exact vsub_mem_vectorSpan ℚ (mem_coe.mpr (mem_image_of_mem g hv₁))
              (mem_coe.mpr (mem_image_of_mem g hv₂))
          · change e 0 ∈ vectorSpan ℚ (B : Set U)
            rw [map_zero]
            exact (vectorSpan ℚ (B : Set U)).zero_mem
          · intro x y hx hy ihx ihy
            have hsum : (⟨x + y, (hW_def _).mpr (Submodule.add_mem _ hx hy)⟩ : W) =
                ⟨x, (hW_def _).mpr hx⟩ + ⟨y, (hW_def _).mpr hy⟩ := rfl
            rw [hsum, map_add]
            exact Submodule.add_mem _ ihx ihy
          · intro c x hx ihx
            have hsmul : (⟨c • x, (hW_def _).mpr (Submodule.smul_mem _ c hx)⟩ : W) =
                c • ⟨x, (hW_def _).mpr hx⟩ := rfl
            rw [hsmul, map_smul]
            exact Submodule.smul_mem _ c ihx
        exact hgen w.val w.property
      rw [ratAffineRank_def, hspan_top, finrank_top]
      rw [(ULift.moduleEquiv (R := ℚ) (M := Fin d → ℚ)).finrank_eq, Module.finrank_fin_fun]
    let S : Set ℕ :=
      {m : ℕ |
        ∃ (V₀ : Type u) (_ : AddCommGroup V₀) (_ : Module ℚ V₀) (B₀ : Finset V₀) (ψ₀ : Z → V₀),
          IsAddFreimanIso k (A : Set Z) (B₀ : Set V₀) ψ₀ ∧ ratAffineRank B₀ = m}
    have hbdd : BddAbove S := by
      refine ⟨#A, ?_⟩
      rintro m ⟨V₀, _, _, B₀, ψ₀, hψ₀, rfl⟩
      exact ratAffineRank_le_card_of_isAddFreimanIso hψ₀
    exact le_csSup hbdd ⟨U, inferInstance, inferInstance, B, ψ, hψ, hrankB⟩

/-- For any nonempty finite subset `A` of a torsion-free abelian group `Z`,
`freimanDim k A ≤ #A - 1`. -/
theorem freimanDim_le_card_sub_one {Z : Type u} [AddCommGroup Z] [IsAddTorsionFree Z]
    (k : ℕ) {A : Finset Z} (hA : A.Nonempty) :
    freimanDim k A ≤ #A - 1 := by
  obtain ⟨V, _, _, A', φ, hφ, hrank⟩ :=
    exists_isAddFreimanIso_ratAffineRank_eq_freimanDim k A
  rw [← hrank]
  exact ratAffineRank_le_card_sub_one_of_isAddFreimanIso hA hφ

/-- Concrete witness in `ℤ`: `freimanDim 2 ({0, 1} : Finset ℤ) = 1`. -/
theorem freimanDim_pair_int : freimanDim 2 ({0, 1} : Finset ℤ) = 1 := by
  have hle : freimanDim 2 ({0, 1} : Finset ℤ) ≤ 1 := by
    have h := freimanDim_le_card_sub_one 2 (A := ({0, 1} : Finset ℤ)) ⟨0, by simp⟩
    simpa using h
  have hge : 1 ≤ freimanDim 2 ({0, 1} : Finset ℤ) := by
    let φ : ℤ → ℚ := Int.cast
    have hφ : IsAddFreimanIso 2 (({0, 1} : Finset ℤ) : Set ℤ) (({0, 1} : Finset ℚ) : Set ℚ) φ := by
      refine ⟨⟨?_, Int.cast_injective.injOn, ?_⟩, ?_⟩
      · intro z hz
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl <;> simp [φ]
      · intro q hq
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact ⟨0, by simp, by simp [φ]⟩
        · exact ⟨1, by simp, by simp [φ]⟩
      · intro s t _ _ _ _
        change (s.map (Int.castAddHom ℚ)).sum = (t.map (Int.castAddHom ℚ)).sum ↔ s.sum = t.sum
        rw [← map_multiset_sum (Int.castAddHom ℚ) s, ← map_multiset_sum (Int.castAddHom ℚ) t]
        exact Int.cast_injective.eq_iff
    have hrank : ratAffineRank ({0, 1} : Finset ℚ) = 1 := by
      rw [ratAffineRank_def]
      have hspan : vectorSpan ℚ (({0, 1} : Finset ℚ) : Set ℚ) = ⊤ := by
        rw [eq_top_iff]
        intro q _
        have h1 : (1 : ℚ) ∈ vectorSpan ℚ (({0, 1} : Finset ℚ) : Set ℚ) := by
          rw [vectorSpan_def]
          refine Submodule.subset_span ?_
          exact ⟨1, by simp, 0, by simp, by simp⟩
        simpa using Submodule.smul_mem _ q h1
      rw [hspan, finrank_top, Module.finrank_self]
    rw [← hrank]
    exact ratAffineRank_le_freimanDim hφ
  omega

end FreimanDimension

end Finset

namespace Set

section TwoDimensionalAP

/-- The integer box `{(i, j) ∈ ℤ × ℤ | 0 ≤ i < l₁ ∧ 0 ≤ j < l₂}`. -/
def intBox (l₁ l₂ : ℤ) : Set (ℤ × ℤ) :=
  {p | 0 ≤ p.1 ∧ p.1 < l₁ ∧ 0 ≤ p.2 ∧ p.2 < l₂}

/-- Definitional unfolding of `Set.intBox`. -/
theorem intBox_def (l₁ l₂ : ℤ) :
    intBox l₁ l₂ = {p | 0 ≤ p.1 ∧ p.1 < l₁ ∧ 0 ≤ p.2 ∧ p.2 < l₂} :=
  rfl

/-- Membership characterization for `Set.intBox`. -/
@[simp, grind =]
theorem mem_intBox_iff {l₁ l₂ : ℤ} {p : ℤ × ℤ} :
    p ∈ intBox l₁ l₂ ↔ 0 ≤ p.1 ∧ p.1 < l₁ ∧ 0 ≤ p.2 ∧ p.2 < l₂ :=
  Iff.rfl

/-- The two-dimensional arithmetic progression
`{i + 2 * l₁ * j | 0 ≤ i < l₁, 0 ≤ j < l₂} ⊆ ℤ`. -/
def twoDimAP (l₁ l₂ : ℤ) : Set ℤ :=
  {z | ∃ i j : ℤ, 0 ≤ i ∧ i < l₁ ∧ 0 ≤ j ∧ j < l₂ ∧ z = i + 2 * l₁ * j}

/-- Definitional unfolding of `Set.twoDimAP`. -/
theorem twoDimAP_def (l₁ l₂ : ℤ) :
    twoDimAP l₁ l₂ = {z | ∃ i j : ℤ, 0 ≤ i ∧ i < l₁ ∧ 0 ≤ j ∧ j < l₂ ∧ z = i + 2 * l₁ * j} :=
  rfl

/-- Membership characterization for `Set.twoDimAP`. -/
@[simp, grind =]
theorem mem_twoDimAP_iff {l₁ l₂ z : ℤ} :
    z ∈ twoDimAP l₁ l₂ ↔ ∃ i j : ℤ, 0 ≤ i ∧ i < l₁ ∧ 0 ≤ j ∧ j < l₂ ∧ z = i + 2 * l₁ * j :=
  Iff.rfl

/-- Helper: if `|u| < 2 * l₁` and `u + 2 * l₁ * v = 0`, then `u = 0 ∧ v = 0`. -/
private theorem eq_zero_of_add_two_mul_eq_zero {l₁ u v : ℤ} (hl₁ : 0 < l₁)
    (hu : -(2 * l₁) < u) (hu' : u < 2 * l₁) (h : u + 2 * l₁ * v = 0) :
    u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : v ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ v := by omega
      nlinarith
  subst hv
  omega

/-- **Freiman `2`-isomorphism of two-dimensional arithmetic progressions**: for any positive integer
`l₁` and integer `l₂`, the linear map `(i, j) ↦ i + 2 * l₁ * j` is a Freiman `2`-isomorphism from
`Set.intBox l₁ l₂` onto `Set.twoDimAP l₁ l₂`. -/
theorem isAddFreimanIso_twoDimAP {l₁ l₂ : ℤ} (hl₁ : 0 < l₁) :
    IsAddFreimanIso 2 (intBox l₁ l₂) (twoDimAP l₁ l₂) (fun p : ℤ × ℤ ↦ p.1 + 2 * l₁ * p.2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    exact ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, rfl⟩
  · intro p hp q hq h
    dsimp only at h
    rcases hp with ⟨hp1, hp2, hp3, hp4⟩
    rcases hq with ⟨hq1, hq2, hq3, hq4⟩
    have heq := eq_zero_of_add_two_mul_eq_zero hl₁
      (u := p.1 - q.1) (v := p.2 - q.2) (by omega) (by omega) (by linarith)
    ext <;> omega
  · intro z hz
    obtain ⟨i, j, hi0, hi1, hj0, hj1, rfl⟩ := hz
    exact ⟨(i, j), ⟨hi0, hi1, hj0, hj1⟩, rfl⟩
  · intro s t hs ht hsc htc
    obtain ⟨p₁, p₂, rfl⟩ := Multiset.card_eq_two.mp hsc
    obtain ⟨q₁, q₂, rfl⟩ := Multiset.card_eq_two.mp htc
    have hp₁ := hs (by simp : p₁ ∈ ({p₁, p₂} : Multiset (ℤ × ℤ)))
    have hp₂ := hs (by simp : p₂ ∈ ({p₁, p₂} : Multiset (ℤ × ℤ)))
    have hq₁ := ht (by simp : q₁ ∈ ({q₁, q₂} : Multiset (ℤ × ℤ)))
    have hq₂ := ht (by simp : q₂ ∈ ({q₁, q₂} : Multiset (ℤ × ℤ)))
    rcases hp₁ with ⟨hp10, hp11, _, _⟩
    rcases hp₂ with ⟨hp20, hp21, _, _⟩
    rcases hq₁ with ⟨hq10, hq11, _, _⟩
    rcases hq₂ with ⟨hq20, hq21, _, _⟩
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    constructor
    · intro hsum
      have heq := eq_zero_of_add_two_mul_eq_zero hl₁
        (u := (p₁.1 + p₂.1) - (q₁.1 + q₂.1)) (v := (p₁.2 + p₂.2) - (q₁.2 + q₂.2))
        (by omega) (by omega) (by linarith)
      ext
      · simp only [Prod.fst_add]; omega
      · simp only [Prod.snd_add]; omega
    · intro hsum
      have h1 : p₁.1 + p₂.1 = q₁.1 + q₂.1 := congrArg Prod.fst hsum
      have h2 : p₁.2 + p₂.2 = q₁.2 + q₂.2 := congrArg Prod.snd hsum
      calc
        p₁.1 + 2 * l₁ * p₁.2 + (p₂.1 + 2 * l₁ * p₂.2)
          = (p₁.1 + p₂.1) + 2 * l₁ * (p₁.2 + p₂.2) := by ring
        _ = (q₁.1 + q₂.1) + 2 * l₁ * (q₁.2 + q₂.2) := by rw [h1, h2]
        _ = q₁.1 + 2 * l₁ * q₁.2 + (q₂.1 + 2 * l₁ * q₂.2) := by ring

end TwoDimensionalAP

end Set

namespace Nat

section VanDerWaerden

/-- **Van der Waerden's theorem**: for every progression length `k ≥ 1` and number of colors `r`,
there exists `W ≥ 1` such that every `r`-coloring `c : ℕ → Fin r` admits a monochromatic `k`-term
arithmetic progression `{a + j * d | j < k}` with `d ≥ 1` inside `{0, ..., W - 1}`. Derived from
`Nat.isArithProgRamsey_vanDerWaerden`. -/
theorem exists_van_der_waerden (k r : ℕ) (hk : 1 ≤ k) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ c : ℕ → Fin r,
      ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < W ∧ ∀ j < k, c (a + j * d) = c a := by
  let W : ℕ := max 1 (vanDerWaerden r k)
  refine ⟨W, le_max_left 1 _, fun c ↦ ?_⟩
  have hram : IsArithProgRamsey W (fun _ : Fin r ↦ k) :=
    (isArithProgRamsey_vanDerWaerden r k).mono_left (le_max_right 1 _)
  obtain ⟨col, a, d, hd, hprog⟩ := hram (fun n : Fin W ↦ c n.val)
  dsimp only at hprog
  obtain ⟨hlast, _⟩ := hprog (k - 1) (by omega)
  obtain ⟨_, hcol0⟩ := hprog 0 (by omega)
  refine ⟨a, d, hd, hlast, fun j hj ↦ ?_⟩
  obtain ⟨_, hcolj⟩ := hprog j hj
  simp only [Nat.zero_mul, Nat.add_zero] at hcol0
  exact hcolj.trans hcol0.symm

end VanDerWaerden

end Nat

namespace Set

section JointAPChoosability

/-- A property `P` on an abelian group `G` is *`k`-choosable on `A`* if every proper `k`-term
arithmetic progression `{x + j • d | j < k} ⊆ A` (with pairwise distinct terms) contains at least
one element satisfying `P`. -/
def IsAPChoosable {G : Type*} [AddCommGroup G] (k : ℕ) (A : Set G) (P : G → Prop) : Prop :=
  ∀ x d : G,
    (∀ j : Fin k, x + j.val • d ∈ A) →
    Function.Injective (fun j : Fin k ↦ x + j.val • d) →
    ∃ j : Fin k, P (x + j.val • d)

/-- Definitional unfolding of `Set.IsAPChoosable`. -/
theorem isAPChoosable_def {G : Type*} [AddCommGroup G] (k : ℕ) (A : Set G) (P : G → Prop) :
    IsAPChoosable k A P =
      ∀ x d : G,
        (∀ j : Fin k, x + j.val • d ∈ A) →
        Function.Injective (fun j : Fin k ↦ x + j.val • d) →
        ∃ j : Fin k, P (x + j.val • d) :=
  rfl

/-- Characterization of `Set.IsAPChoosable`. -/
@[simp, grind =]
theorem isAPChoosable_iff {G : Type*} [AddCommGroup G] {k : ℕ} {A : Set G} {P : G → Prop} :
    IsAPChoosable k A P ↔
      ∀ x d : G,
        (∀ j : Fin k, x + j.val • d ∈ A) →
        Function.Injective (fun j : Fin k ↦ x + j.val • d) →
        ∃ j : Fin k, P (x + j.val • d) :=
  Iff.rfl

/-- **Uniform joint `k`-choosability along arithmetic progressions**: for every `k ≥ 1` and
`m : ℕ`, there exists `N ≥ 1` depending only on `k` and `m` such that for every abelian group `G`,
every subset `A ⊆ G`, and every family of `m` properties `P : Fin m → G → Prop` that are
individually `k`-choosable on `A`, their conjunction `fun x ↦ ∀ i, P i x` is `N`-choosable on
`A`. -/
theorem exists_joint_isAPChoosable (k m : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {G : Type*} [AddCommGroup G] (A : Set G) (P : Fin m → G → Prop),
      (∀ i : Fin m, IsAPChoosable k A (P i)) →
      IsAPChoosable N A (fun x ↦ ∀ i : Fin m, P i x) := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨1, le_rfl, fun A P _ x d _ _ ↦ ⟨⟨0, Nat.zero_lt_one⟩, fun i ↦ i.elim0⟩⟩
  · obtain ⟨W, hW, hVdW⟩ := Nat.exists_van_der_waerden k m hk
    refine ⟨W, hW, fun {G} _ A P hP x d hmem hinj ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    have hex_fail : ∀ j : Fin W, ∃ i : Fin m, ¬ P i (x + j.val • d) := hnone
    choose f hf using hex_fail
    let i₀ : Fin m := ⟨0, by omega⟩
    let c : ℕ → Fin m := fun n ↦ if h : n < W then f ⟨n, h⟩ else i₀
    obtain ⟨a, q, hq_pos, haq_lt, hmono⟩ := hVdW c
    have ha_lt : a < W := by omega
    have hterm_lt : ∀ t : Fin k, a + t.val * q < W := fun t ↦ by
      have ht : t.val ≤ k - 1 := by omega
      have hmul : t.val * q ≤ (k - 1) * q := Nat.mul_le_mul_right q ht
      omega
    have hstep_eq : ∀ t : Fin k, (x + a • d) + t.val • (q • d) = x + (a + t.val * q) • d :=
      fun t ↦ by
        rw [add_assoc, smul_smul, ← add_nsmul]
    have hsub_mem : ∀ t : Fin k, (x + a • d) + t.val • (q • d) ∈ A := fun t ↦ by
      rw [hstep_eq t]
      exact hmem ⟨a + t.val * q, hterm_lt t⟩
    have hsub_inj : Function.Injective fun t : Fin k ↦ (x + a • d) + t.val • (q • d) := by
      intro t₁ t₂ heq
      dsimp only at heq
      rw [hstep_eq t₁, hstep_eq t₂] at heq
      have hidx := hinj (a₁ := ⟨a + t₁.val * q, hterm_lt t₁⟩)
        (a₂ := ⟨a + t₂.val * q, hterm_lt t₂⟩) heq
      have hval : a + t₁.val * q = a + t₂.val * q := congrArg Fin.val hidx
      have hmul : t₁.val * q = t₂.val * q := Nat.add_left_cancel hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos hmul)
    obtain ⟨t, ht⟩ := hP (c a) (x + a • d) (q • d) hsub_mem hsub_inj
    have hc_eq : c (a + t.val * q) = c a := hmono t.val t.isLt
    have hfail := hf ⟨a + t.val * q, hterm_lt t⟩
    have hc_val : c (a + t.val * q) = f ⟨a + t.val * q, hterm_lt t⟩ := by
      simp [c, hterm_lt t]
    rw [hstep_eq t, ← hc_eq, hc_val] at ht
    exact hfail ht

/-- Positive and negative witnesses on `ℤ` for `Set.IsAPChoosable`: `fun z ↦ z ≠ 0` is
`2`-choosable on `Set.univ : Set ℤ` but not `1`-choosable. -/
theorem exists_isAPChoosable_and_not_int :
    IsAPChoosable 2 (Set.univ : Set ℤ) (fun z : ℤ ↦ z ≠ 0) ∧
      ¬ IsAPChoosable 1 (Set.univ : Set ℤ) (fun z : ℤ ↦ z ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro x d _ hinj
    by_cases hx : x = 0
    · refine ⟨⟨1, by decide⟩, ?_⟩
      intro h1
      have h01 : x + (0 : Fin 2).val • d = x + (1 : Fin 2).val • d := by
        simpa [hx] using h1.symm
      have : (0 : Fin 2) = 1 := hinj h01
      exact absurd this (by decide)
    · exact ⟨⟨0, by decide⟩, by simpa using hx⟩
  · intro h1
    obtain ⟨j, hj⟩ := h1 0 1 (fun _ ↦ Set.mem_univ _) (fun a b _ ↦ Subsingleton.elim a b)
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    simp at hj

end JointAPChoosability

end Set
