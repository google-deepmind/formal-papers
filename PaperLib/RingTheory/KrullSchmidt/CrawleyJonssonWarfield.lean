module

public import PaperLib.RingTheory.KrullSchmidt.InfiniteDirectSum
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import TauCeti.LinearAlgebra.Projection
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Countably Generated Modules, Kaplansky's Lemma, and the Crawley–Jónsson–Warfield Theorem

This module builds on `PaperLib.RingTheory.KrullSchmidt.InfiniteDirectSum` to establish
Kaplansky's decomposition lemma and the Crawley–Jónsson–Warfield theorem for direct summands of
direct sums of countably generated modules:

1. **Countably generated modules**: defines `Module.IsCountablyGenerated` (`_def` and `_iff`
   lemmas), closure under finite generation (`Module.IsCountablyGenerated.of_finite`), countable
   direct sums (`Module.IsCountablyGenerated.directSum`), surjections, summands, and linear
   equivalences (`_of_surjective`, `_of_isCompl`, `Module.isCountablyGenerated_congr`), plus
   countable-support containment in arbitrary direct sums.
2. **Countable Crawley–Jónsson–Warfield (`Module.HasTwoExchange`)**: proves that any countably
   generated direct summand `C` of `⨁ i, G i` where each `G i` satisfies `Module.HasTwoExchange`
   decomposes as an internal direct sum over `ℕ` of summands of finite direct sums of the `G i`
   (`Module.exists_linearEquiv_directSum_of_isCountablyGenerated_of_isCompl`,
   `Module.exists_linearEquiv_directSum_of_countable_of_isCompl`), and classifies finite-sum
   summands for local endomorphism rings (`Module.exists_sub_linearEquiv_of_isCompl_finite`).
3. **Kaplansky's decomposition lemma (Anderson–Fuller 26.1)**: via transfinite ordinal recursion,
   every direct summand `P` of an arbitrary direct sum `⨁ i, G i` of countably generated modules
   decomposes as an internal direct sum of countably generated submodules
   (`Module.kaplansky_directSum_decomposition`).
4. **Crawley–Jónsson–Warfield Theorem (Anderson–Fuller 26.5)**: combining Kaplansky's lemma, the
   countable `HasTwoExchange` decomposition, the finite-sum summand lemma, and Azumaya's theorem
   (`Module.exists_equiv_linearEquiv_of_infinite_directSumEquiv`), any complementary splitting
   `IsCompl P Q` of `M ≃ₗ[A] ⨁ i : ι, G i` (with each `G i` countably generated and
   `IsLocalRing (Module.End A (G i))`) admits `S : Set ι` with `P ≃ₗ[A] ⨁ i : S, G i.1` and
   `Q ≃ₗ[A] ⨁ i : (Sᶜ : Set ι), G i.1` (`Module.crawleyJonssonWarfield`,
   `Module.crawleyJonssonWarfield_of_finite`).
5. **Concrete examples**: infinite direct-sum splittings, countable generation, and
   Crawley–Jónsson–Warfield / Azumaya decompositions for `⨁ _ : ℕ, ZMod 4` over `ℤ` and
   `⨁ _ : ℕ, ℚ` over `ℚ`.

## Main declarations

* `Module.IsCountablyGenerated`, `Module.isCountablyGenerated_def`,
  `Module.isCountablyGenerated_iff`, `Module.IsCountablyGenerated.of_finite`,
  `Module.IsCountablyGenerated.directSum`, `Module.IsCountablyGenerated.of_surjective`,
  `Module.IsCountablyGenerated.of_isCompl`, `Module.isCountablyGenerated_congr`: countably
  generated modules and closure properties.
* `Module.exists_linearEquiv_directSum_of_isCountablyGenerated_of_isCompl`,
  `Module.exists_linearEquiv_directSum_of_countable_of_isCompl`,
  `Module.exists_sub_linearEquiv_of_isCompl_finite`: countable CJW via `Module.HasTwoExchange` and
  finite-sum direct summands for local endomorphism rings.
* `Module.kaplansky_directSum_decomposition`: Kaplansky's decomposition lemma (AF 26.1).
* `Module.crawleyJonssonWarfield`, `Module.crawleyJonssonWarfield_of_finite`:
  Crawley–Jónsson–Warfield theorem (AF 26.5).
* `Module.isCountablyGenerated_directSum_nat_zmod_four`,
  `Module.isCountablyGenerated_directSum_nat_rat`,
  `Module.exists_isCompl_directSum_nat_zmod_four`,
  `Module.exists_isCompl_directSum_nat_rat`: concrete infinite direct-sum examples.

## References

* Jesús Efrén Pérez Terrazas, Luis Fernando Tzec Poot, *A second note on homological systems*,
  arXiv:2401.10069 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Module

open DirectSum Cardinal

universe u v v' w x y

/-! ### Countably generated modules -/

section CountablyGenerated

/-- A left `A`-module `M` is **countably generated** (`Module.IsCountablyGenerated A M`) if there
exists a countable subset `s : Set M` spanning `M` over `A`. -/
def IsCountablyGenerated (A : Type u) (M : Type v) [Semiring A] [AddCommMonoid M] [Module A M] :
    Prop :=
  ∃ s : Set M, s.Countable ∧ Submodule.span A s = ⊤

section Semiring

variable {A : Type u} [Semiring A]

/-- Definition unfolding for `Module.IsCountablyGenerated`. -/
lemma isCountablyGenerated_def {M₀ : Type v} [AddCommMonoid M₀] [Module A M₀] :
    IsCountablyGenerated A M₀ ↔ ∃ s : Set M₀, s.Countable ∧ Submodule.span A s = ⊤ :=
  Iff.rfl

/-- Sequence characterization of `Module.IsCountablyGenerated`: a module `M` is countably generated
if and only if it is spanned by the range of some sequence `f : ℕ → M`. -/
lemma isCountablyGenerated_iff {M₀ : Type v} [AddCommMonoid M₀] [Module A M₀] :
    IsCountablyGenerated A M₀ ↔ ∃ f : ℕ → M₀, Submodule.span A (Set.range f) = ⊤ := by
  constructor
  · rintro ⟨s, hs, hspan⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ ↦ 0, ?_⟩; simpa using hspan
    · obtain ⟨f, hf⟩ := hs.exists_eq_range hne; exact ⟨f, hf ▸ hspan⟩
  · rintro ⟨f, hspan⟩; exact ⟨Set.range f, Set.countable_range f, hspan⟩

/-- Every finitely generated module is countably generated. -/
theorem IsCountablyGenerated.of_finite {M₀ : Type v} [AddCommMonoid M₀] [Module A M₀]
    [Module.Finite A M₀] : IsCountablyGenerated A M₀ := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := M₀)
  exact ⟨(S : Set M₀), S.countable_toSet, hS⟩

/-- Every surjective `A`-linear image of a countably generated module is countably generated. -/
theorem IsCountablyGenerated.of_surjective {M₀ : Type v} {N₀ : Type v'}
    [AddCommMonoid M₀] [Module A M₀] [AddCommMonoid N₀] [Module A N₀]
    (f : M₀ →ₗ[A] N₀) (hf : Function.Surjective f) (hM : IsCountablyGenerated A M₀) :
    IsCountablyGenerated A N₀ := by
  obtain ⟨s, hs, hspan⟩ := hM
  refine ⟨f '' s, hs.image f, ?_⟩
  rw [← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top.mpr hf]

/-- Countable generation is preserved under `A`-linear equivalences. -/
theorem isCountablyGenerated_congr {M₀ : Type v} {N₀ : Type v'}
    [AddCommMonoid M₀] [Module A M₀] [AddCommMonoid N₀] [Module A N₀] (e : M₀ ≃ₗ[A] N₀) :
    IsCountablyGenerated A M₀ ↔ IsCountablyGenerated A N₀ :=
  ⟨fun h ↦ h.of_surjective e.toLinearMap e.surjective,
    fun h ↦ h.of_surjective e.symm.toLinearMap e.symm.surjective⟩

/-- A countable direct sum of countably generated `A`-modules is countably generated. -/
theorem IsCountablyGenerated.directSum {ι : Type w} [Countable ι] {G : ι → Type y}
    [∀ i, AddCommMonoid (G i)] [∀ i, Module A (G i)]
    (hG : ∀ i, IsCountablyGenerated A (G i)) : IsCountablyGenerated A (⨁ i, G i) := by
  classical
  choose s hs hspan using hG
  refine ⟨⋃ i : ι, DirectSum.lof A ι G i '' s i, Set.countable_iUnion fun i ↦ (hs i).image _, ?_⟩
  refine eq_top_iff.mpr ?_
  rw [← (DFinsupp.iSup_range_lsingle : (⨆ i, LinearMap.range (DirectSum.lof A ι G i)) = ⊤)]
  refine iSup_le fun i _ ⟨x, hx⟩ ↦ hx ▸ ?_
  have hle : Submodule.span A (s i) ≤
      (Submodule.span A (⋃ j : ι, DirectSum.lof A ι G j '' s j)).comap
        (DirectSum.lof A ι G i) :=
    Submodule.span_le.mpr fun y hy ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩)
  exact hle ((hspan i).symm ▸ Submodule.mem_top)

end Semiring

/-- Every direct summand of a countably generated module over a ring is countably generated. -/
theorem IsCountablyGenerated.of_isCompl {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    [Module A M] {P Q : Submodule A M} (hPQ : IsCompl P Q)
    (hM : IsCountablyGenerated A M) : IsCountablyGenerated A P :=
  hM.of_surjective (P.projectionOnto Q hPQ) (P.projectionOnto_surjective hPQ)

section Support

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

private noncomputable def linearEquivOfIndexEq {ι : Type w} (G : ι → Type y)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] {i j : ι} (h : i = j) : G i ≃ₗ[A] G j := by
  subst h; exact LinearEquiv.refl A _

private lemma isCompl_comap_sup {P Q : Submodule A M} (hdisj : Disjoint P Q) :
    IsCompl (P.comap (P ⊔ Q).subtype) (Q.comap (P ⊔ Q).subtype) := by
  refine ⟨Submodule.disjoint_def.mpr fun z h1 h2 ↦ Subtype.ext
      (Submodule.disjoint_def.mp hdisj (z : M) h1 h2),
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun z ↦ ?_)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.property
  exact Submodule.mem_sup.mpr ⟨⟨a, Submodule.mem_sup_left ha⟩, ha,
    ⟨b, Submodule.mem_sup_right hb⟩, hb, Subtype.ext hab⟩

private lemma iSupIndep_directSum_range {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (eM : M ≃ₗ[A] ⨁ i, G i) :
    iSupIndep fun i ↦ (LinearMap.range (DirectSum.lof A ι G i)).map eM.symm.toLinearMap := by
  refine LinearMap.iSupIndep_map _ eM.symm.injective fun i ↦ Submodule.disjoint_def.mpr ?_
  rintro x ⟨b, rfl⟩ hx
  have hle : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.range (DirectSum.lof A ι G j)) ≤
      LinearMap.ker (DirectSum.component A ι G i) :=
    iSup_le fun j ↦ iSup_le fun hj ↦
      LinearMap.range_le_ker_iff.mpr (by simp [DirectSum.component_comp_lof, hj])
  rw [show b = 0 by simpa using hle hx, map_zero]

section
variable {ι : Type w} [DecidableEq ι] {G : ι → Type y}
  [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (eM : M ≃ₗ[A] ⨁ i, G i)

private noncomputable def directSumSubmodule (J : Set ι) : Submodule A M :=
  ⨆ i ∈ J, (LinearMap.range (DirectSum.lof A ι G i)).map eM.symm.toLinearMap

private lemma directSumSubmodule_mono {J₁ J₂ : Set ι} (hJ : J₁ ⊆ J₂) :
    directSumSubmodule eM J₁ ≤ directSumSubmodule eM J₂ :=
  iSup₂_le fun i hi ↦ le_iSup₂_of_le i (hJ hi) le_rfl

private lemma directSumSubmodule_empty : directSumSubmodule eM ∅ = ⊥ := by simp [directSumSubmodule]

private lemma directSumSubmodule_union (J₁ J₂ : Set ι) :
    directSumSubmodule eM (J₁ ∪ J₂) = directSumSubmodule eM J₁ ⊔ directSumSubmodule eM J₂ := by
  simp only [directSumSubmodule, Set.mem_union, iSup_or, iSup_sup_eq]

private lemma directSumSubmodule_iUnion {κ : Sort*} (J : κ → Set ι) :
    directSumSubmodule eM (⋃ k, J k) = ⨆ k, directSumSubmodule eM (J k) :=
  le_antisymm (iSup₂_le fun i hi ↦ let ⟨k, hk⟩ := Set.mem_iUnion.mp hi
    le_iSup_of_le k (le_iSup₂_of_le i hk le_rfl))
    (iSup_le fun k ↦ directSumSubmodule_mono eM (Set.subset_iUnion J k))

private lemma directSumSubmodule_isCompl (J : Set ι) :
    IsCompl (directSumSubmodule eM J) (directSumSubmodule eM Jᶜ) := by
  refine ⟨(iSupIndep_directSum_range eM).disjoint_biSup_biSup disjoint_compl_right,
    codisjoint_iff.mpr ?_⟩
  have htop : (⨆ i : ι, LinearMap.range (DirectSum.lof A ι G i)) = ⊤ := DFinsupp.iSup_range_lsingle
  have huniv : directSumSubmodule eM Set.univ = ⊤ := by
    simp [directSumSubmodule, ← Submodule.map_iSup, htop, Submodule.map_top]
  rw [eq_top_iff, ← huniv, ← Set.union_compl_self J, directSumSubmodule_union]

private lemma directSumSubmodule_disjoint {J₁ J₂ : Set ι} (hJ : Disjoint J₁ J₂) :
    Disjoint (directSumSubmodule eM J₁) (directSumSubmodule eM J₂) :=
  (iSupIndep_directSum_range eM).disjoint_biSup_biSup hJ

end

private lemma mem_directSumSubmodule_support {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ (i : ι) (x : G i), Decidable (x ≠ 0)] (eM : M ≃ₗ[A] ⨁ i, G i) (m : M) :
    m ∈ directSumSubmodule eM ((eM m).support : Set ι) := by
  have hsum : ∑ i ∈ (eM m).support,
      eM.symm (DirectSum.lof A ι G i (DirectSum.component A ι G i (eM m))) = m := by
    have h : ∑ i ∈ (eM m).support,
        DirectSum.lof A ι G i (DirectSum.component A ι G i (eM m)) = eM m :=
      DirectSum.sum_support_of (eM m)
    rw [← map_sum, h, eM.symm_apply_apply]
  have hmem : (∑ i ∈ (eM m).support,
      eM.symm (DirectSum.lof A ι G i (DirectSum.component A ι G i (eM m)))) ∈
      directSumSubmodule eM ((eM m).support : Set ι) :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem i <|
      Submodule.mem_iSup_of_mem (Finset.mem_coe.mpr hi) ⟨DirectSum.lof A ι G i _, ⟨_, rfl⟩, rfl⟩
  rwa [hsum] at hmem

private lemma support_subset_of_mem_directSumSubmodule {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ (i : ι) (x : G i), Decidable (x ≠ 0)]
    (eM : M ≃ₗ[A] ⨁ i, G i) {J : Set ι} {m : M}
    (hm : m ∈ directSumSubmodule eM J) : ((eM m).support : Set ι) ⊆ J := fun i hi ↦ by
  by_contra hiJ
  have hle : directSumSubmodule eM J ≤
      LinearMap.ker (DirectSum.component A ι G i ∘ₗ eM.toLinearMap) := by
    refine iSup₂_le fun j hj _ ⟨_, ⟨b, rfl⟩, hxy⟩ ↦ ?_
    have hne : j ≠ i := fun h ↦ hiJ (h ▸ hj)
    rw [← hxy, LinearMap.mem_ker, LinearMap.comp_apply]
    change DirectSum.component A ι G i (eM (eM.symm (DirectSum.lof A ι G j b))) = 0
    rw [eM.apply_symm_apply, ← LinearMap.comp_apply, DirectSum.component_comp_lof]
    simp [hne]
  exact (DFinsupp.mem_support_iff.mp (Finset.mem_coe.mp hi)) (hle hm)

private lemma directSumSubmodule_linearEquiv {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (eM : M ≃ₗ[A] ⨁ i, G i) (J : Set ι) :
    Nonempty (directSumSubmodule eM J ≃ₗ[A] ⨁ j : J, G j.val) := by
  let Q : J → Submodule A ↥(directSumSubmodule eM J) := fun j ↦
    ((LinearMap.range (DirectSum.lof A ι G j.val)).map eM.symm.toLinearMap).comap
      (directSumSubmodule eM J).subtype
  have hInt : DirectSum.IsInternal Q :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep J
      ((iSupIndep_directSum_range eM).comp Subtype.val_injective)
  let e₁ : ↥(directSumSubmodule eM J) ≃ₗ[A] ⨁ j : J, ↥(Q j) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Q) hInt).symm
  let e₂ : (⨁ j : J, ↥(Q j)) ≃ₗ[A] ⨁ j : J, G j.val :=
    DirectSum.congrLinearEquiv fun j ↦
      let f1 : G j.val ≃ₗ[A] LinearMap.range (DirectSum.lof A ι G j.val) :=
        LinearEquiv.ofInjective (DirectSum.lof A ι G j.val)
          (fun _ _ h ↦ DFinsupp.single_injective h)
      let f2 : LinearMap.range (DirectSum.lof A ι G j.val) ≃ₗ[A]
          (LinearMap.range (DirectSum.lof A ι G j.val)).map eM.symm.toLinearMap :=
        Submodule.equivMapOfInjective (eM.symm : (⨁ i, G i) →ₗ[A] M) eM.symm.injective _
      let f3 : Q j ≃ₗ[A] (LinearMap.range (DirectSum.lof A ι G j.val)).map eM.symm.toLinearMap :=
        Submodule.comapSubtypeEquivOfLe (le_iSup₂_of_le j.val j.property le_rfl)
      f3.trans (f1.trans f2).symm
  exact ⟨e₁.trans e₂⟩

private lemma directSumSubmodule_isCountablyGenerated {ι : Type w} [DecidableEq ι]
    {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hG : ∀ i, IsCountablyGenerated A (G i)) (eM : M ≃ₗ[A] ⨁ i, G i)
    {J : Set ι} (hJ : J.Countable) :
    IsCountablyGenerated A (directSumSubmodule eM J) := by
  have : Countable J := hJ.to_subtype
  obtain ⟨eJ⟩ := directSumSubmodule_linearEquiv eM J
  exact (isCountablyGenerated_congr eJ).mpr (IsCountablyGenerated.directSum fun j ↦ hG j.val)

private lemma exists_countable_directSumSubmodule_le {ι : Type w} [DecidableEq ι]
    {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (eM : M ≃ₗ[A] ⨁ i, G i) {C : Submodule A M} (hC : IsCountablyGenerated A C) :
    ∃ J : Set ι, J.Countable ∧ C ≤ directSumSubmodule eM J := by
  classical
  obtain ⟨s, hs, hspan⟩ := hC
  let J : Set ι := ⋃ c ∈ s, ((eM (c : M)).support : Set ι)
  refine ⟨J, hs.biUnion fun c _ ↦ (eM (c : M)).support.countable_toSet, fun x hx ↦ ?_⟩
  have hsub : Submodule.span A (C.subtype '' s) ≤ directSumSubmodule eM J :=
    Submodule.span_le.mpr fun _ ⟨c, hc, hce⟩ ↦ hce ▸ directSumSubmodule_mono eM
      (Set.subset_biUnion_of_mem hc) (mem_directSumSubmodule_support eM (c : M))
  have hxmap : x ∈ (Submodule.span A s).map C.subtype :=
    ⟨⟨x, hx⟩, hspan.symm ▸ Submodule.mem_top, rfl⟩
  rw [Submodule.map_span] at hxmap
  exact hsub hxmap

end Support

end CountablyGenerated

/-! ### Countable Crawley–Jónsson–Warfield and finite-sum direct summands -/

section CountableCJW

variable {A : Type u} [Ring A]

private lemma directSum_finset_equiv_fin {ι : Type w} {G : ι → Type v}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (F : Finset ι) :
    ∃ f : Fin F.card → ι, Nonempty ((⨁ i : F, G i.val) ≃ₗ[A] ⨁ k : Fin F.card, G (f k)) :=
  let e : ↥F ≃ Fin F.card := F.equivFin
  ⟨fun k ↦ (e.symm k).val, ⟨DirectSum.lequivCongrLeft A e⟩⟩

private lemma refine_half_split {Y : Type v} [AddCommGroup Y] [Module A Y]
    {B₁ R S R' S' : Submodule A Y} (hRS : Disjoint R S) (hR' : R' ≤ R) (hS' : S' ≤ S)
    (hB₁RS : IsCompl B₁ (R' ⊔ S')) :
    (R ⊓ (B₁ ⊔ S')) ⊓ R' = ⊥ ∧ (R ⊓ (B₁ ⊔ S')) ⊔ R' = R := by
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    rintro y ⟨⟨hyR, hyBS⟩, hyR'⟩
    obtain ⟨b, _, s', hs', hys⟩ := Submodule.mem_sup.mp hyBS
    have hb0 : b = 0 := Submodule.disjoint_def.mp hB₁RS.disjoint b ‹_›
      (by rw [show b = y - s' by rw [← hys]; abel]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hyR') (Submodule.mem_sup_right hs'))
    have hys' : y = s' := by simpa [hb0] using hys.symm
    exact Submodule.disjoint_def.mp hRS y hyR (hys' ▸ hS' hs')
  · refine le_antisymm (sup_le inf_le_left hR') fun y hyR ↦ ?_
    obtain ⟨b, hb, z, hz, hybz⟩ :=
      Submodule.mem_sup.mp (hB₁RS.sup_eq_top.symm ▸ (Submodule.mem_top : y ∈ ⊤))
    obtain ⟨r', hr', s', hs', hzrs⟩ := Submodule.mem_sup.mp hz
    have hbr' : y - r' ∈ R ⊓ (B₁ ⊔ S') := ⟨R.sub_mem hyR (hR' hr'), by
      rw [show y - r' = b + s' by rw [← hybz, ← hzrs]; abel]; exact Submodule.add_mem_sup hb hs'⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hbr' hr'

private lemma twoExchange_refine_isCompl {Y : Type v} [AddCommGroup Y] [Module A Y]
    {B₁ B₂ R S : Submodule A Y} (h2ex : HasTwoExchange A B₁)
    (hB : IsCompl B₁ B₂) (hRS : IsCompl R S) :
    ∃ R' ≤ R, ∃ S' ≤ S, ∃ R₀ ≤ R, ∃ S₀ ≤ S,
      IsCompl B₁ (R' ⊔ S') ∧
      R₀ ⊓ R' = ⊥ ∧ R₀ ⊔ R' = R ∧ S₀ ⊓ S' = ⊥ ∧ S₀ ⊔ S' = S ∧
      R ⊓ B₁ ≤ R₀ ∧ IsCompl (R₀ ⊔ S₀) (R' ⊔ S') ∧
      Nonempty (↥(R₀ ⊔ S₀) ≃ₗ[A] ↥B₁) ∧ Nonempty (↥(R' ⊔ S') ≃ₗ[A] ↥B₂) := by
  obtain ⟨R', hR', S', hS', hB₁RS⟩ :=
    h2ex.exists_le_isCompl hB hRS (Nonempty.intro (LinearEquiv.refl A B₁))
  let R₀ : Submodule A Y := R ⊓ (B₁ ⊔ S')
  let S₀ : Submodule A Y := S ⊓ (B₁ ⊔ R')
  have hRR' := refine_half_split hRS.disjoint hR' hS' hB₁RS
  have hSS' := refine_half_split hRS.disjoint.symm hS' hR'
    (by simpa only [sup_comm] using hB₁RS)
  have hRS₀_compl : IsCompl (R₀ ⊔ S₀) (R' ⊔ S') := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rintro y hy0 hy'
      obtain ⟨r₀, hr₀, s₀, hs₀, hrs0⟩ := Submodule.mem_sup.mp hy0
      obtain ⟨r', hr', s', hs', hrs'⟩ := Submodule.mem_sup.mp hy'
      have hdiff : r₀ - r' = s' - s₀ := by
        rw [sub_eq_sub_iff_add_eq_add, hrs0, add_comm s' r', hrs']
      have hzero : r₀ - r' = 0 := Submodule.disjoint_def.mp hRS.disjoint _
        (R.sub_mem hr₀.1 (hR' hr')) (hdiff ▸ S.sub_mem (hS' hs') hs₀.1)
      have hr0 : r₀ = 0 :=
        Submodule.disjoint_def.mp (disjoint_iff.mpr hRR'.1) r₀ hr₀ (sub_eq_zero.mp hzero ▸ hr')
      have hs0 : s₀ = 0 := Submodule.disjoint_def.mp (disjoint_iff.mpr hSS'.1) s₀ hs₀
        ((sub_eq_zero.mp (hdiff.symm.trans hzero)).symm ▸ hs')
      rw [← hrs0, hr0, hs0, add_zero]
    · rw [eq_top_iff, ← hRS.sup_eq_top, ← hRR'.2, ← hSS'.2]
      refine sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_left))
        (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_right le_sup_right))
  exact ⟨R', hR', S', hS', R₀, inf_le_left, S₀, inf_le_left, hB₁RS, hRR'.1, hRR'.2, hSS'.1,
    hSS'.2, inf_le_inf_left R le_sup_left, hRS₀_compl,
    ⟨((R' ⊔ S').quotientEquivOfIsCompl (R₀ ⊔ S₀) hRS₀_compl.symm).symm.trans
      ((R' ⊔ S').quotientEquivOfIsCompl B₁ hB₁RS.symm)⟩,
    ⟨(B₁.quotientEquivOfIsCompl (R' ⊔ S') hB₁RS).symm.trans (B₁.quotientEquivOfIsCompl B₂ hB)⟩⟩

end CountableCJW

private structure CJWStepData (A : Type u) [Ring A] (M : Type v) (ι : Type w) (G : ι → Type v)
    [AddCommGroup M] [Module A M] [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (C D : Submodule A M) where
  F : Finset ι
  (K R L S : Submodule A M)
  (K_le : K ≤ C) (R_le : R ≤ C) (disj_KR : Disjoint K R) (sup_KR : K ⊔ R = C)
  (L_le : L ≤ D) (S_le : S ≤ D) (disj_LS : Disjoint L S) (sup_LS : L ⊔ S = D)
  remEquiv : Nonempty (↥(R ⊔ S) ≃ₗ[A] ⨁ i : {i : ι // i ∉ F}, G i.val)

section CountableCJW

variable {A : Type u} [Ring A]

private lemma cjw_step_rem {ι : Type w} [DecidableEq ι] {M : Type v} [AddCommGroup M] [Module A M]
    {G : ι → Type v} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {F₀ : Finset ι} {Y : Submodule A M} (eY : Y ≃ₗ[A] ⨁ i : {i : ι // i ∉ F₀}, G i.val)
    (F_sub : Finset {i : ι // i ∉ F₀}) (F' : Finset ι) (hF' : F' = F_sub.image Subtype.val)
    {R₁ S₁ : Submodule A Y}
    (hRS_eq : Nonempty (↥(R₁ ⊔ S₁) ≃ₗ[A] ↥(directSumSubmodule eY (F_sub : Set _)ᶜ))) :
    Nonempty (↥(R₁.map Y.subtype ⊔ S₁.map Y.subtype) ≃ₗ[A]
      ⨁ i : {i : ι // i ∉ F₀ ∪ F'}, G i.val) := by
  classical
  obtain ⟨eRS'_B₂⟩ := hRS_eq
  have hRS_map : (R₁ ⊔ S₁).map Y.subtype = R₁.map Y.subtype ⊔ S₁.map Y.subtype :=
    Submodule.map_sup R₁ S₁ Y.subtype
  let eRS_B₂ := ((LinearEquiv.ofEq _ _ hRS_map.symm).trans
    (Submodule.equivMapOfInjective _ Y.injective_subtype _).symm).trans eRS'_B₂
  let eqIdx : ↥(F_sub : Set {i : ι // i ∉ F₀})ᶜ ≃ {i : ι // i ∉ F₀ ∪ F'} :=
    { toFun := fun ⟨⟨i, hi1⟩, hi2⟩ ↦ ⟨i, by
        rw [hF']; simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨hi1, fun j hjF hij ↦ hi2 (by cases j; cases hij; exact hjF)⟩⟩
      invFun := fun ⟨i, hi⟩ ↦ by
        rw [hF'] at hi
        simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hi
        exact ⟨⟨i, hi.1⟩, fun hmem ↦ hi.2 ⟨i, hi.1⟩ hmem rfl⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  obtain ⟨eB₂_sub⟩ := directSumSubmodule_linearEquiv eY (F_sub : Set _)ᶜ
  have hval : ∀ k : {i : ι // i ∉ F₀ ∪ F'}, (eqIdx.symm k).val.val = k.val := fun ⟨_, _⟩ ↦ rfl
  exact ⟨eRS_B₂.trans (eB₂_sub.trans ((DirectSum.lequivCongrLeft A eqIdx).trans
    (DirectSum.congrLinearEquiv fun k ↦ linearEquivOfIndexEq G (hval k))))⟩

private lemma cjw_step_B₁_equiv {ι : Type w} [DecidableEq ι] {M : Type v} [AddCommGroup M]
    [Module A M] {G : ι → Type v} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {F₀ : Finset ι} {Y : Submodule A M} (eY : Y ≃ₗ[A] ⨁ i : {i : ι // i ∉ F₀}, G i.val)
    (F_sub : Finset {i : ι // i ∉ F₀}) :
    Nonempty (↥(directSumSubmodule eY (F_sub : Set _)) ≃ₗ[A]
      ⨁ i : F_sub.image Subtype.val, G i.val) := by
  classical
  let eF' : ↥(F_sub : Set {i : ι // i ∉ F₀}) ≃ ↥(F_sub.image Subtype.val) :=
    { toFun := fun i ↦ ⟨i.val.val, Finset.mem_image_of_mem _ i.property⟩
      invFun := fun i ↦ ⟨(Finset.mem_image.mp i.property).choose,
        (Finset.mem_image.mp i.property).choose_spec.1⟩
      left_inv := fun ⟨⟨_, _⟩, ha⟩ ↦ Subtype.ext (Subtype.ext
        (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val ha)).choose_spec.2)
      right_inv := fun ⟨_, ha⟩ ↦ Subtype.ext (Finset.mem_image.mp ha).choose_spec.2 }
  obtain ⟨eB₁_sub⟩ := directSumSubmodule_linearEquiv eY (F_sub : Set _)
  have hval : ∀ k : ↥(F_sub.image Subtype.val), (eF'.symm k).val.val = k.val := fun k ↦
    (Finset.mem_image.mp k.property).choose_spec.2
  exact ⟨eB₁_sub.trans ((DirectSum.lequivCongrLeft A eF').trans
    (DirectSum.congrLinearEquiv fun k ↦ linearEquivOfIndexEq G (hval k)))⟩

private lemma cjw_step_L {ι : Type w} {M : Type v} [AddCommGroup M] [Module A M]
    {G : ι → Type v} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {Y : Submodule A M} {F' : Finset ι} {B₁ C'_piece D'_piece : Submodule A Y}
    (hdisj : Disjoint C'_piece D'_piece)
    (eCD'_B₁ : ↥(C'_piece ⊔ D'_piece) ≃ₗ[A] ↥B₁)
    (eB₁F' : ↥B₁ ≃ₗ[A] ⨁ i : F', G i.val) :
    ∃ (L₁ L₂ : Submodule A (⨁ i : F', G i.val)), IsCompl L₁ L₂ ∧
      Nonempty (↥(C'_piece.map Y.subtype) ≃ₗ[A] L₁) := by
  let eAll := eCD'_B₁.trans eB₁F'
  let L₁ := (C'_piece.comap (C'_piece ⊔ D'_piece).subtype).map eAll.toLinearMap
  let L₂ := (D'_piece.comap (C'_piece ⊔ D'_piece).subtype).map eAll.toLinearMap
  refine ⟨L₁, L₂, (Submodule.orderIsoMapComap eAll).isCompl (isCompl_comap_sup hdisj), ?_⟩
  exact ⟨(Submodule.equivMapOfInjective _ Y.injective_subtype _).symm.trans
    ((Submodule.comapSubtypeEquivOfLe le_sup_left).symm.trans
      (Submodule.equivMapOfInjective _ eAll.injective _))⟩

private lemma cjw_step_half {M : Type v} [AddCommGroup M] [Module A M]
    {U K U₀ : Submodule A M} (hK : K ≤ U) (hU₀ : U₀ ≤ U) (hKU : Disjoint K U₀)
    {Y : Submodule A M} (hU₀Y : U₀ ≤ Y) {P₀ P₁ : Submodule A Y}
    (hP₀ : P₀ ≤ U₀.comap Y.subtype) (hP₁ : P₁ ≤ U₀.comap Y.subtype)
    (hinf : P₀ ⊓ P₁ = ⊥) (hsup : P₀ ⊔ P₁ = U₀.comap Y.subtype) :
    P₁.map Y.subtype ≤ U₀ ∧ P₀.map Y.subtype ≤ U₀ ∧
    P₀.map Y.subtype ⊓ P₁.map Y.subtype = ⊥ ∧ P₀.map Y.subtype ⊔ P₁.map Y.subtype = U₀ ∧
    Disjoint (K ⊔ P₀.map Y.subtype) (P₁.map Y.subtype) ∧
    K ⊔ P₀.map Y.subtype ≤ U ∧ P₁.map Y.subtype ≤ U := by
  have hP₁_le : P₁.map Y.subtype ≤ U₀ := fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hP₁ hy
  have hP₀_le : P₀.map Y.subtype ≤ U₀ := fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hP₀ hy
  have hsplit : P₀.map Y.subtype ⊓ P₁.map Y.subtype = ⊥ ∧
      P₀.map Y.subtype ⊔ P₁.map Y.subtype = U₀ :=
    ⟨by rw [← Submodule.map_inf _ Y.injective_subtype, hinf, Submodule.map_bot],
     by rw [← Submodule.map_sup, hsup, Submodule.map_comap_subtype, inf_of_le_right hU₀Y]⟩
  have hdisj : Disjoint (K ⊔ P₀.map Y.subtype) (P₁.map Y.subtype) := by
    rw [Submodule.disjoint_def]
    rintro z hzKS hzP₁
    obtain ⟨k, hk, s, hs, hks⟩ := Submodule.mem_sup.mp hzKS
    have hkU₀ : k ∈ U₀ := by
      rw [show k = z - s by rw [← hks]; abel]; exact U₀.sub_mem (hP₁_le hzP₁) (hP₀_le hs)
    have hzk : z = s := by
      rw [Submodule.disjoint_def.mp hKU k hk hkU₀, zero_add] at hks; exact hks.symm
    exact (Submodule.mem_bot A).mp (hsplit.1 ▸ ⟨hzk ▸ hs, hzP₁⟩)
  exact ⟨hP₁_le, hP₀_le, hsplit.1, hsplit.2, hdisj, sup_le hK (hP₀_le.trans hU₀),
    hP₁_le.trans hU₀⟩

private lemma hasTwoExchange_finset_directSum {ι : Type w} {G : ι → Type v}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (hG : ∀ i, HasTwoExchange A (G i))
    (F : Finset ι) {B : Type v} [AddCommGroup B] [Module A B] (e : B ≃ₗ[A] ⨁ i : F, G i.val) :
    HasTwoExchange A B := by
  obtain ⟨f, ⟨ef⟩⟩ := directSum_finset_equiv_fin (A := A) (G := G) F
  exact (HasTwoExchange.fin_directSum (A := A) (M := fun k ↦ G (f k))
    fun k ↦ hG (f k)).of_linearEquiv (e.trans ef).symm

private lemma cjw_step_from_split {ι : Type w} [DecidableEq ι] {M : Type v} [AddCommGroup M]
    [Module A M] {G : ι → Type v} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hG : ∀ i, HasTwoExchange A (G i)) {C D : Submodule A M} (hCD : IsCompl C D)
    (st : CJWStepData A M ι G C D) (eY : ↥(st.R ⊔ st.S) ≃ₗ[A] ⨁ i : {i : ι // i ∉ st.F}, G i.val)
    (F_sub : Finset {i : ι // i ∉ st.F}) (r : M) (hrR : r ∈ st.R)
    (hrY_B₁ : (⟨r, Submodule.mem_sup_left hrR⟩ : ↥(st.R ⊔ st.S)) ∈
      directSumSubmodule eY (F_sub : Set _)) :
    ∃ (F' : Finset ι) (C_piece : Submodule A M) (st' : CJWStepData A M ι G C D),
      st'.R ≤ st.R ∧ C_piece ≤ st.R ∧ C_piece ⊓ st'.R = ⊥ ∧ C_piece ⊔ st'.R = st.R ∧
      r ∈ C_piece ∧ st'.K = st.K ⊔ C_piece ∧
      ∃ (L₁ L₂ : Submodule A (⨁ i : F', G i.val)), IsCompl L₁ L₂ ∧ Nonempty (C_piece ≃ₗ[A] L₁) := by
  let Y : Submodule A M := st.R ⊔ st.S
  let F' : Finset ι := F_sub.image Subtype.val
  have hB := directSumSubmodule_isCompl eY (F_sub : Set _)
  obtain ⟨eB₁F'⟩ := cjw_step_B₁_equiv eY F_sub
  have h2ex : HasTwoExchange A ↥(directSumSubmodule eY (F_sub : Set _)) :=
    hasTwoExchange_finset_directSum (A := A) hG F' eB₁F'
  have hRS_sub : IsCompl (st.R.comap Y.subtype) (st.S.comap Y.subtype) :=
    isCompl_comap_sup (hCD.disjoint.mono st.R_le st.S_le)
  have href := twoExchange_refine_isCompl h2ex hB hRS_sub
  obtain ⟨R₁, hR₁, S₁, hS₁, C'_piece, hC'_sub, D'_piece, hD'_sub, _,
      hCR₁_inf, hCR₁_sup, hDS₁_inf, hDS₁_sup, hRB₁, _, ⟨eCD'_B₁⟩, ⟨eRS'_B₂⟩⟩ := href
  obtain ⟨L₁, L₂, hL₁₂, heC_L₁⟩ :=
    cjw_step_L (hRS_sub.disjoint.mono hC'_sub hD'_sub) eCD'_B₁ eB₁F'
  have hC_half :=
    cjw_step_half st.K_le st.R_le st.disj_KR le_sup_left hC'_sub hR₁ hCR₁_inf hCR₁_sup
  have hD_half :=
    cjw_step_half st.L_le st.S_le st.disj_LS le_sup_right hD'_sub hS₁ hDS₁_inf hDS₁_sup
  have hrem : Nonempty (↥(R₁.map Y.subtype ⊔ S₁.map Y.subtype) ≃ₗ[A]
      ⨁ i : {i : ι // i ∉ st.F ∪ F'}, G i.val) :=
    cjw_step_rem eY F_sub F' rfl ⟨eRS'_B₂⟩
  have hr_mem : r ∈ C'_piece.map Y.subtype :=
    ⟨⟨r, Submodule.mem_sup_left hrR⟩, hRB₁ ⟨hrR, hrY_B₁⟩, rfl⟩
  exact ⟨F', C'_piece.map Y.subtype,
    { F := st.F ∪ F', K := st.K ⊔ C'_piece.map Y.subtype, R := R₁.map Y.subtype,
      L := st.L ⊔ D'_piece.map Y.subtype, S := S₁.map Y.subtype,
      K_le := hC_half.2.2.2.2.2.1, R_le := hC_half.2.2.2.2.2.2, disj_KR := hC_half.2.2.2.2.1,
      sup_KR := by rw [sup_assoc, hC_half.2.2.2.1, st.sup_KR],
      L_le := hD_half.2.2.2.2.2.1, S_le := hD_half.2.2.2.2.2.2, disj_LS := hD_half.2.2.2.2.1,
      sup_LS := by rw [sup_assoc, hD_half.2.2.2.1, st.sup_LS], remEquiv := hrem },
    hC_half.1, hC_half.2.1, hC_half.2.2.1, hC_half.2.2.2.1, hr_mem, rfl, L₁, L₂, hL₁₂, heC_L₁⟩

private lemma cjw_step {ι : Type w} {M : Type v} [AddCommGroup M] [Module A M]
    {G : ι → Type v} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hG : ∀ i, HasTwoExchange A (G i)) {C D : Submodule A M} (hCD : IsCompl C D)
    (st : CJWStepData A M ι G C D) (x : M) (hxC : x ∈ C) :
    ∃ (F' : Finset ι) (C_piece : Submodule A M) (st' : CJWStepData A M ι G C D),
      st'.R ≤ st.R ∧ C_piece ≤ st.R ∧ C_piece ⊓ st'.R = ⊥ ∧ C_piece ⊔ st'.R = st.R ∧
      x ∈ st.K ⊔ C_piece ∧ st'.K = st.K ⊔ C_piece ∧
      ∃ (L₁ L₂ : Submodule A (⨁ i : F', G i.val)), IsCompl L₁ L₂ ∧ Nonempty (C_piece ≃ₗ[A] L₁) := by
  classical
  obtain ⟨k, hkK, r, hrR, hkr⟩ := Submodule.mem_sup.mp (st.sup_KR.symm ▸ hxC)
  obtain ⟨eY⟩ := st.remEquiv
  let F_sub := (eY ⟨r, Submodule.mem_sup_left hrR⟩).support
  obtain ⟨F', C_piece, st', h1, h2, h3, h4, hr_mem, h6, L₁, L₂, h7, h8⟩ :=
    cjw_step_from_split hG hCD st eY F_sub r hrR (mem_directSumSubmodule_support eY _)
  exact ⟨F', C_piece, st', h1, h2, h3, h4, hkr ▸ Submodule.add_mem_sup hkK hr_mem, h6,
    L₁, L₂, h7, h8⟩

/-- **Countable Crawley–Jónsson–Warfield (via `HasTwoExchange`)**: if `M ≃ₗ[A] ⨁ i, G i` where
each `G i` satisfies `Module.HasTwoExchange A (G i)` and `C` is a countably generated direct
summand of `M` (`IsCompl C D`), then `C` decomposes as an internal direct sum `⨆ n : ℕ, K n`
where each `K n` is isomorphic to a direct summand of a finite direct sum `⨁ i : F n, G i.1`. -/
theorem exists_linearEquiv_directSum_of_isCountablyGenerated_of_isCompl {ι : Type w} {M : Type v}
    [AddCommGroup M] [Module A M] {G : ι → Type v} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hG : ∀ i, HasTwoExchange A (G i)) (eM : M ≃ₗ[A] ⨁ i, G i)
    {C D : Submodule A M} (hCD : IsCompl C D) (hC : IsCountablyGenerated A C) :
    ∃ (F : ℕ → Finset ι) (K : ℕ → Submodule A C),
      iSupIndep K ∧ ⨆ n, K n = ⊤ ∧
      ∀ n, ∃ L₁ L₂ : Submodule A (⨁ i : F n, G i.val),
        IsCompl L₁ L₂ ∧ Nonempty (K n ≃ₗ[A] L₁) := by
  classical
  obtain ⟨x, hx⟩ := isCountablyGenerated_iff.mp hC
  let eEmpty : ι ≃ {i : ι // i ∉ (∅ : Finset ι)} :=
    ⟨fun i ↦ ⟨i, Finset.notMem_empty i⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let st0 : CJWStepData A M ι G C D :=
    { F := ∅, K := ⊥, R := C, L := ⊥, S := D,
      K_le := bot_le, R_le := le_rfl, disj_KR := disjoint_bot_left, sup_KR := bot_sup_eq C,
      L_le := bot_le, S_le := le_rfl, disj_LS := disjoint_bot_left, sup_LS := bot_sup_eq D,
      remEquiv := ⟨((LinearEquiv.ofEq _ _ hCD.sup_eq_top).trans
        (Submodule.topEquiv (R := A) (M := M))).trans
        (eM.trans (DirectSum.lequivCongrLeft A eEmpty))⟩ }
  let stepFn : ℕ → CJWStepData A M ι G C D × Finset ι × Submodule A M :=
    Nat.rec (st0, ∅, ⊥) fun n prev ↦
      let res := cjw_step hG hCD prev.1 (x n : M) (x n).property
      (res.choose_spec.choose_spec.choose, res.choose, res.choose_spec.choose)
  let st : ℕ → CJWStepData A M ι G C D := fun n ↦ (stepFn n).1
  let F : ℕ → Finset ι := fun n ↦ (stepFn (n + 1)).2.1
  let C_piece : ℕ → Submodule A M := fun n ↦ (stepFn (n + 1)).2.2
  have hstep : ∀ n,
      (st (n + 1)).R ≤ (st n).R ∧ C_piece n ≤ (st n).R ∧
      C_piece n ⊓ (st (n + 1)).R = ⊥ ∧ C_piece n ⊔ (st (n + 1)).R = (st n).R ∧
      (x n : M) ∈ (st n).K ⊔ C_piece n ∧ (st (n + 1)).K = (st n).K ⊔ C_piece n ∧
      ∃ (L₁ L₂ : Submodule A (⨁ i : F n, G i.val)),
        IsCompl L₁ L₂ ∧ Nonempty (C_piece n ≃ₗ[A] L₁) := fun n ↦
    (cjw_step hG hCD (st n) (x n : M) (x n).property).choose_spec.choose_spec.choose_spec
  have hK_eq_iSup : ∀ n, (st n).K = ⨆ m < n, C_piece m := by
    intro n
    induction n with
    | zero => simp [st, stepFn, st0]
    | succ n ih =>
      rw [(hstep n).2.2.2.2.2.1, ih]
      refine le_antisymm
        (sup_le (iSup₂_le fun m hm ↦ le_iSup₂_of_le m (Nat.lt_succ_of_lt hm) le_rfl)
          (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl))
        (iSup₂_le fun m hm ↦ ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
      · exact le_sup_of_le_left (le_iSup₂_of_le m hm' le_rfl)
      · exact le_sup_of_le_right le_rfl
  have hR_anti : Antitone (fun n ↦ (st n).R) := antitone_nat_of_succ_le fun n ↦ (hstep n).1
  let K : ℕ → Submodule A C := fun n ↦ (C_piece n).comap C.subtype
  have hK_le_C : ∀ n, C_piece n ≤ C := fun n ↦ (hstep n).2.1.trans (st n).R_le
  have hK_indep : iSupIndep K := by
    intro n
    rw [Submodule.disjoint_def]
    rintro ⟨z, hzC⟩ hzKn hzSup
    have hsup_le : (⨆ m, ⨆ (_ : m ≠ n), K m).map C.subtype ≤ (st n).K ⊔ (st (n + 1)).R := by
      rw [Submodule.map_iSup]
      refine iSup_le fun m ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hm ↦ ?_
      dsimp only [K]; rw [Submodule.map_comap_subtype, inf_of_le_right (hK_le_C m)]
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · exact le_sup_of_le_left (hK_eq_iSup n ▸ le_iSup₂_of_le m hlt le_rfl)
      · exact le_sup_of_le_right ((hstep m).2.1.trans (hR_anti (Nat.succ_le_of_lt hgt)))
    obtain ⟨k, hk, r, hr, hkr⟩ := Submodule.mem_sup.mp (hsup_le ⟨⟨z, hzC⟩, hzSup, rfl⟩)
    have hk0 : k = 0 := Submodule.disjoint_def.mp (st n).disj_KR k hk (by
      rw [eq_sub_of_add_eq hkr]; exact (st n).R.sub_mem ((hstep n).2.1 hzKn) ((hstep n).1 hr))
    have hzRn1 : z ∈ (st (n + 1)).R := by
      have hkr' : k + r = C.subtype ⟨z, hzC⟩ := hkr
      rw [hk0, zero_add] at hkr'
      change C.subtype ⟨z, hzC⟩ ∈ (st (n + 1)).R
      rw [← hkr']; exact hr
    exact Subtype.ext ((Submodule.mem_bot A).mp ((hstep n).2.2.1 ▸ ⟨hzKn, hzRn1⟩))
  have hK_top : ⨆ n, K n = ⊤ := by
    rw [eq_top_iff, ← hx, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have hxn : (x n : M) ∈ C_piece n ⊔ (st n).K := by
      rw [sup_comm]; exact (hstep n).2.2.2.2.1
    have hle : C_piece n ⊔ (st n).K ≤ (⨆ m, K m).map C.subtype := by
      rw [hK_eq_iSup n, Submodule.map_iSup]
      refine sup_le (le_iSup_of_le n ?_) (iSup₂_le fun m _ ↦ le_iSup_of_le m ?_)
      · dsimp only [K]; rw [Submodule.map_comap_subtype, inf_of_le_right (hK_le_C n)]
      · dsimp only [K]; rw [Submodule.map_comap_subtype, inf_of_le_right (hK_le_C m)]
    obtain ⟨y, hy, hyx⟩ := hle hxn
    exact (C.injective_subtype hyx) ▸ hy
  refine ⟨F, K, hK_indep, hK_top, fun n ↦ ?_⟩
  obtain ⟨L₁, L₂, hL, ⟨heC⟩⟩ := (hstep n).2.2.2.2.2.2
  exact ⟨L₁, L₂, hL, ⟨(Submodule.comapSubtypeEquivOfLe (hK_le_C n)).trans heC⟩⟩

/-- **Countable Crawley–Jónsson–Warfield (countable direct-sum hypothesis)**: if
`M ≃ₗ[A] ⨁ i : ι, G i` with `[Countable ι]`, where each `G i` is countably generated and satisfies
`Module.HasTwoExchange A (G i)`, then any direct summand `C` of `M` decomposes as an internal
direct sum `⨆ n : ℕ, K n` where each `K n` is isomorphic to a direct summand of a finite direct
sum `⨁ i : F n, G i.1`. -/
theorem exists_linearEquiv_directSum_of_countable_of_isCompl {ι : Type w} [Countable ι]
    {M : Type v} [AddCommGroup M] [Module A M] {G : ι → Type v}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hG : ∀ i, HasTwoExchange A (G i)) (hGcg : ∀ i, IsCountablyGenerated A (G i))
    (eM : M ≃ₗ[A] ⨁ i, G i) {C D : Submodule A M} (hCD : IsCompl C D) :
    ∃ (F : ℕ → Finset ι) (K : ℕ → Submodule A C),
      iSupIndep K ∧ ⨆ n, K n = ⊤ ∧
      ∀ n, ∃ L₁ L₂ : Submodule A (⨁ i : F n, G i.val),
        IsCompl L₁ L₂ ∧ Nonempty (K n ≃ₗ[A] L₁) := by
  have hM : IsCountablyGenerated A M :=
    (isCountablyGenerated_congr eM).mpr (IsCountablyGenerated.directSum hGcg)
  exact exists_linearEquiv_directSum_of_isCountablyGenerated_of_isCompl hG eM hCD
    (hM.of_isCompl hCD)

private theorem exists_sub_linearEquiv_of_isCompl_finite_aux :
    ∀ (n : ℕ) {ι : Type w} [Finite ι] {M : Type v} [AddCommGroup M] [Module A M]
      {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)],
      Nat.card ι = n → (∀ i, IsLocalRing (Module.End A (G i))) →
      (M ≃ₗ[A] ⨁ i, G i) → ∀ {P Q : Submodule A M}, IsCompl P Q →
      ∃ p : ι → Prop, Nonempty (P ≃ₗ[A] ⨁ i : {i // p i}, G i.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ M _ _ G _ _ hn hGloc eM P Q hPQ
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · have : Subsingleton M :=
      eM.toEquiv.subsingleton (α := M) (β := ⨁ i : ι, G i)
    refine ⟨fun _ ↦ False, ⟨LinearEquiv.ofSubsingleton P (⨁ i : {i // False}, G i.val)⟩⟩
  · have : Nonempty ι := ⟨i₀⟩
    let B₁ : Submodule A M := directSumSubmodule eM {i₀}
    let B₂ : Submodule A M := directSumSubmodule eM {i₀}ᶜ
    have hB : IsCompl B₁ B₂ := directSumSubmodule_isCompl eM {i₀}
    let eSing : G i₀ ≃ₗ[A] ⨁ i : ({i₀} : Set ι), G i.val :=
      (LinearEquiv.ofInjective (DirectSum.lof A ({i₀} : Set ι) (fun i ↦ G i.val) ⟨i₀, rfl⟩)
        (fun _ _ h ↦ DFinsupp.single_injective (i := (⟨i₀, rfl⟩ : ({i₀} : Set ι))) h)).trans
        (LinearEquiv.ofTop _ (eq_top_iff.mpr <| (DFinsupp.iSup_range_lsingle (R := A)
          (M := fun i : ({i₀} : Set ι) ↦ G i.val)).symm.trans_le
            (iSup_le fun ⟨i, hi⟩ ↦ by subst hi; exact le_rfl)))
    obtain ⟨eB₁_ds⟩ := directSumSubmodule_linearEquiv eM {i₀}
    let heB₁ : G i₀ ≃ₗ[A] ↥B₁ := eSing.trans eB₁_ds.symm
    have hB₁_loc : IsLocalRing (Module.End A B₁) :=
      have := hGloc i₀; heB₁.conjRingEquiv.isLocalRing
    have hB₁_2ex : HasTwoExchange A B₁ := @hasTwoExchange_of_isLocalRing_end A _ B₁ _ _ hB₁_loc
    have hB₁_ind : TauCeti.IsIndecomposableModule A B₁ :=
      have := hB₁_loc; TauCeti.isIndecomposableModule_of_isLocalRing_end
    obtain ⟨P', hP', Q', hQ', P₀, _, Q₀, _, _, hPP'_inf, hPP'_sup, _, _, _,
        _, ⟨ePQ₀_B₁⟩, ⟨ePQ'_B₂⟩⟩ := twoExchange_refine_isCompl hB₁_2ex hB hPQ
    have hPQ₀_disj : Disjoint P₀ Q₀ := hPQ.disjoint.mono
      (by rw [← hPP'_sup]; exact le_sup_left) (by rw [← ‹Q₀ ⊔ Q' = Q›]; exact le_sup_left)
    have hPQ₀_ind : TauCeti.IsIndecomposableModule A ↥(P₀ ⊔ Q₀) :=
      hB₁_ind.of_linearEquiv ePQ₀_B₁.symm
    have hP₀_or_Q₀ : P₀ = ⊥ ∨ Q₀ = ⊥ :=
      ((TauCeti.isIndecomposableModule_coe_iff (P₀ ⊔ Q₀)).mp hPQ₀_ind).2
        P₀ Q₀ le_sup_left le_sup_right hPQ₀_disj rfl
    have hPQ'_sub : IsCompl (P'.comap (P' ⊔ Q').subtype) (Q'.comap (P' ⊔ Q').subtype) :=
      isCompl_comap_sup (hPQ.disjoint.mono hP' hQ')
    obtain ⟨eB₂_ds⟩ := directSumSubmodule_linearEquiv eM {i₀}ᶜ
    have hcard_lt : Nat.card {j : ι // j ≠ i₀} < n := by
      rw [← hn]
      have : Fintype ι := Fintype.ofFinite ι
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_unique]
      exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one
    obtain ⟨p', ⟨eP'⟩⟩ := ih _ hcard_lt rfl (fun j ↦ hGloc j.val) (ePQ'_B₂.trans eB₂_ds) hPQ'_sub
    have hP'_eq : P' ≃ₗ[A] ⨁ j : {j : {j : ι // j ≠ i₀} // p' j}, G j.val.val :=
      (Submodule.comapSubtypeEquivOfLe le_sup_left).symm.trans eP'
    rcases hP₀_or_Q₀ with hP0 | hQ0
    · let p : ι → Prop := fun i ↦ if hi : i = i₀ then False else p' ⟨i, hi⟩
      let eIdx : {j : {j : ι // j ≠ i₀} // p' j} ≃ {i : ι // p i} :=
        { toFun := fun ⟨⟨i, hi⟩, hp⟩ ↦ ⟨i, by simp [p, hi, hp]⟩
          invFun := fun ⟨i, hp⟩ ↦ ⟨⟨i, fun h ↦ by simp [p, h] at hp⟩, by
            have hi : i ≠ i₀ := fun h ↦ by simp [p, h] at hp
            simpa [p, hi] using hp⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact ⟨p, ⟨(LinearEquiv.ofEq _ _ (by rw [← hPP'_sup, hP0, bot_sup_eq])).trans
        (hP'_eq.trans (DirectSum.lequivCongrLeft A eIdx))⟩⟩
    · let p : ι → Prop := fun i ↦ if hi : i = i₀ then True else p' ⟨i, hi⟩
      have hP₀_le : P₀ ≤ P := by rw [← hPP'_sup]; exact le_sup_left
      have hsubPP' : IsCompl (P₀.comap P.subtype) (P'.comap P.subtype) := by
        have hsub : ∀ S : Submodule A M, P₀ ⊔ P' = S →
            IsCompl (P₀.comap S.subtype) (P'.comap S.subtype) := by
          rintro S rfl; exact isCompl_comap_sup (disjoint_iff.mpr hPP'_inf)
        exact hsub P hPP'_sup
      have hePP' : ↥P ≃ₗ[A] ↥P₀ × ↥P' :=
        (Submodule.prodEquivOfIsCompl (P₀.comap P.subtype) (P'.comap P.subtype) hsubPP').symm.trans
          (LinearEquiv.prodCongr
            (Submodule.comapSubtypeEquivOfLe hP₀_le) (Submodule.comapSubtypeEquivOfLe hP'))
      have hP_prod : P ≃ₗ[A] G i₀ × (⨁ j : {j : {j : ι // j ≠ i₀} // p' j}, G j.val.val) :=
        hePP'.trans (LinearEquiv.prodCongr
          (((LinearEquiv.ofEq _ _ (by rw [hQ0, sup_bot_eq])).trans ePQ₀_B₁).trans heB₁.symm)
          hP'_eq)
      let optIdx : Option {j : {j : ι // j ≠ i₀} // p' j} ≃ {i : ι // p i} :=
        { toFun := fun o ↦ match o with
            | none => ⟨i₀, by simp [p]⟩
            | some j => ⟨j.val.val, by simp [p, j.val.property, j.property]⟩
          invFun := fun ⟨i, hi⟩ ↦
            if h : i = i₀ then none else some ⟨⟨i, h⟩, by simpa [p, h] using hi⟩
          left_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.val.property]
          right_inv := fun ⟨i, hi⟩ ↦ by by_cases h : i = i₀ <;> simp [h] }
      let f_opt : Option {j : {j : ι // j ≠ i₀} // p' j} → ι := Option.elim' i₀ (fun j ↦ j.val.val)
      have hf_opt : ∀ k : {i : ι // p i}, f_opt (optIdx.symm k) = k.val := fun ⟨i, hi⟩ ↦ by
        by_cases h : i = i₀ <;> simp [optIdx, f_opt, h]
      have hds_opt :=
        (DirectSum.lequivProdDirectSum (R := A) (α := fun o ↦ G (f_opt o))).symm.trans
          ((DirectSum.lequivCongrLeft A optIdx).trans
            (DirectSum.congrLinearEquiv fun k ↦ linearEquivOfIndexEq G (hf_opt k)))
      exact ⟨p, ⟨hP_prod.trans hds_opt⟩⟩

/-- Every direct summand of a finite direct sum `⨁ i : ι, G i` of modules with local endomorphism
rings is isomorphic to a sub-direct-sum `⨁ i : {i // p i}, G i.1`. -/
theorem exists_sub_linearEquiv_of_isCompl_finite {ι : Type w} [Finite ι]
    {M : Type v} [AddCommGroup M] [Module A M] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i))) (eM : M ≃ₗ[A] ⨁ i, G i)
    {P Q : Submodule A M} (hPQ : IsCompl P Q) :
    ∃ p : ι → Prop, Nonempty (P ≃ₗ[A] ⨁ i : {i // p i}, G i.val) :=
  exists_sub_linearEquiv_of_isCompl_finite_aux (Nat.card ι) rfl hGloc eM hPQ

end CountableCJW

/-! ### Kaplansky's decomposition lemma (Anderson–Fuller 26.1) -/

section Kaplansky

variable {A : Type u} [Ring A]

private lemma iSupIndep_of_disjoint_iSup_lt {ι : Type*} [LinearOrder ι]
    {P : Type*} [AddCommGroup P] [Module A P] {K : ι → Submodule A P}
    (hK : ∀ i, Disjoint (K i) (⨆ j < i, K j)) :
    iSupIndep K := by
  classical
  rw [iSupIndep_iff_supIndep]
  intro s
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact Finset.supIndep_empty _
  let m := s.max' hs
  have hm : m ∈ s := s.max'_mem hs
  let s' := s.erase m
  have hs'card : s'.card < n := by
    rw [← hcard, ← Finset.card_erase_add_one hm]; exact Nat.lt_succ_self _
  have hs' : s'.SupIndep K := ih s'.card hs'card s' rfl
  have hdisj : Disjoint (K m) (s'.sup K) := (hK m).mono_right (Finset.sup_le fun j hj ↦
    le_iSup₂_of_le j (lt_of_le_of_ne (s.le_max' j (Finset.mem_erase.mp hj).2)
      (Finset.mem_erase.mp hj).1) le_rfl)
  exact (Finset.insert_erase hm) ▸ hs'.insert hdisj

private def KaplanskyInv {ι : Type w} [DecidableEq ι] {M : Type v} [AddCommGroup M] [Module A M]
    {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (eM : M ≃ₗ[A] ⨁ i, G i) {P Q : Submodule A M} (hPQ : IsCompl P Q) (J : Set ι) : Prop :=
  ∀ a ∈ directSumSubmodule eM J, (P.projection Q hPQ a : M) ∈ directSumSubmodule eM J

private lemma kaplansky_extend {ι : Type w} [DecidableEq ι] {M : Type v} [AddCommGroup M]
    [Module A M] {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hGcg : ∀ i, IsCountablyGenerated A (G i)) (eM : M ≃ₗ[A] ⨁ i, G i)
    {P Q : Submodule A M} (hPQ : IsCompl P Q) (J₀ : Set ι)
    (hJ₀ : KaplanskyInv eM hPQ J₀) (x : M) :
    ∃ ΔJ : Set ι, ΔJ ⊆ J₀ᶜ ∧ ΔJ.Countable ∧
      x ∈ directSumSubmodule eM (J₀ ∪ ΔJ) ∧ KaplanskyInv eM hPQ (J₀ ∪ ΔJ) := by
  classical
  let A₀ : Submodule A M := directSumSubmodule eM J₀
  let B₀ : Submodule A M := directSumSubmodule eM J₀ᶜ
  have hA₀B₀ : IsCompl A₀ B₀ := directSumSubmodule_isCompl eM J₀
  let πA₀ : M →ₗ[A] M := A₀.projection B₀ hA₀B₀
  let πB₀ : M →ₗ[A] M := B₀.projection A₀ hA₀B₀.symm
  let πP : M →ₗ[A] M := P.projection Q hPQ
  let K0 : Set ι := ((eM (πB₀ x)).support : Set ι)
  have hK0_sub : K0 ⊆ J₀ᶜ :=
    support_subset_of_mem_directSumSubmodule eM (Submodule.projection_apply_mem hA₀B₀.symm x)
  have hK0_cnt : K0.Countable := (eM (πB₀ x)).support.countable_toSet
  have hstep : ∀ S : Set ι, S ⊆ J₀ᶜ → S.Countable →
      ∃ S' : Set ι, S ⊆ S' ∧ S' ⊆ J₀ᶜ ∧ S'.Countable ∧
        (directSumSubmodule eM S).map (πB₀ ∘ₗ πP) ≤ directSumSubmodule eM S' := by
    intro S hSJ hScnt
    have hScg : IsCountablyGenerated A (directSumSubmodule eM S) :=
      directSumSubmodule_isCountablyGenerated hGcg eM hScnt
    let C : Submodule A M := (directSumSubmodule eM S).map (πB₀ ∘ₗ πP)
    let fC : directSumSubmodule eM S →ₗ[A] C :=
      { toFun := fun z ↦ ⟨(πB₀ ∘ₗ πP) z.val, z.val, z.property, rfl⟩
        map_add' := fun a b ↦ Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun r a ↦ Subtype.ext (map_smul _ r a.val) }
    have hCcg : IsCountablyGenerated A C :=
      hScg.of_surjective fC fun ⟨_, z, hz, hy⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hy⟩
    obtain ⟨T, hTcnt, hCT⟩ := exists_countable_directSumSubmodule_le eM hCcg
    refine ⟨S ∪ (T ∩ J₀ᶜ), Set.subset_union_left,
      Set.union_subset hSJ Set.inter_subset_right,
      hScnt.union (hTcnt.mono Set.inter_subset_left), ?_⟩
    intro y hy
    have hyB₀ : y ∈ B₀ := by
      rcases hy with ⟨z, _, rfl⟩; exact Submodule.projection_apply_mem hA₀B₀.symm _
    have hsupp : ((eM y).support : Set ι) ⊆ T ∩ J₀ᶜ :=
      Set.subset_inter (support_subset_of_mem_directSumSubmodule eM (hCT hy))
        (support_subset_of_mem_directSumSubmodule eM hyB₀)
    exact directSumSubmodule_mono eM (hsupp.trans Set.subset_union_right)
      (mem_directSumSubmodule_support eM y)
  let seq : ℕ → {S : Set ι // S ⊆ J₀ᶜ ∧ S.Countable} :=
    Nat.rec ⟨K0, hK0_sub, hK0_cnt⟩ fun _ prev ↦
      let res := hstep prev.val prev.property.1 prev.property.2
      ⟨res.choose, res.choose_spec.2.1, res.choose_spec.2.2.1⟩
  let K : ℕ → Set ι := fun n ↦ (seq n).val
  have hK_map : ∀ n, (directSumSubmodule eM (K n)).map (πB₀ ∘ₗ πP) ≤
      directSumSubmodule eM (K (n + 1)) := fun n ↦
    (hstep (K n) (seq n).property.1 (seq n).property.2).choose_spec.2.2.2
  let ΔJ : Set ι := ⋃ n, K n
  refine ⟨ΔJ, Set.iUnion_subset fun n ↦ (seq n).property.1,
    Set.countable_iUnion fun n ↦ (seq n).property.2, ?_, ?_⟩
  · have hxsum : πA₀ x + πB₀ x = x := Submodule.projection_add_projection_eq_self hA₀B₀ x
    rw [← hxsum, directSumSubmodule_union]
    exact Submodule.add_mem_sup (Submodule.projection_apply_mem hA₀B₀ x)
      (directSumSubmodule_mono eM (Set.subset_iUnion K 0)
        (mem_directSumSubmodule_support eM (πB₀ x)))
  · intro a ha
    rw [directSumSubmodule_union, directSumSubmodule_iUnion] at ha ⊢
    have hle : A₀ ⊔ ⨆ n, directSumSubmodule eM (K n) ≤
        (A₀ ⊔ ⨆ n, directSumSubmodule eM (K n)).comap πP := by
      refine sup_le (fun z hz ↦ Submodule.mem_comap.mpr (Submodule.mem_sup_left (hJ₀ z hz)))
        (iSup_le fun n z hz ↦ ?_)
      have hz_sum : πA₀ (πP z) + πB₀ (πP z) = πP z :=
        Submodule.projection_add_projection_eq_self hA₀B₀ (πP z)
      rw [Submodule.mem_comap, ← hz_sum]
      exact Submodule.add_mem_sup (Submodule.projection_apply_mem hA₀B₀ _)
        (Submodule.mem_iSup_of_mem (n + 1) (hK_map n ⟨z, hz, rfl⟩))
    exact hle ha

private lemma kaplansky_step_split {ι : Type w} [DecidableEq ι] {M : Type v} [AddCommGroup M]
    [Module A M] {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hGcg : ∀ i, IsCountablyGenerated A (G i)) (eM : M ≃ₗ[A] ⨁ i, G i)
    {P Q : Submodule A M} (hPQ : IsCompl P Q) {J₀ ΔJ : Set ι}
    (hdisj : Disjoint J₀ ΔJ) (hΔcnt : ΔJ.Countable)
    (hJ₀ : KaplanskyInv eM hPQ J₀) (hJ₁ : KaplanskyInv eM hPQ (J₀ ∪ ΔJ)) :
    ∃ K : Submodule A P,
      Disjoint ((directSumSubmodule eM J₀).comap P.subtype) K ∧
      ((directSumSubmodule eM J₀).comap P.subtype) ⊔ K =
        (directSumSubmodule eM (J₀ ∪ ΔJ)).comap P.subtype ∧
      IsCountablyGenerated A K := by
  let A₀ : Submodule A M := directSumSubmodule eM J₀
  let B : Submodule A M := directSumSubmodule eM ΔJ
  let A₁ : Submodule A M := directSumSubmodule eM (J₀ ∪ ΔJ)
  have hA₁_eq : A₀ ⊔ B = A₁ := (directSumSubmodule_union eM J₀ ΔJ).symm
  have hA₀_le : A₀ ≤ A₁ := hA₁_eq ▸ le_sup_left
  have hB_le : B ≤ A₁ := hA₁_eq ▸ le_sup_right
  have hAB_disj : Disjoint A₀ B := directSumSubmodule_disjoint eM hdisj
  have hBcg : IsCountablyGenerated A B := directSumSubmodule_isCountablyGenerated hGcg eM hΔcnt
  let πP : M →ₗ[A] M := P.projection Q hPQ
  let πQ : M →ₗ[A] M := Q.projection P hPQ.symm
  have hPQ_sum : ∀ m : M, πP m + πQ m = m := Submodule.projection_add_projection_eq_self hPQ
  have hJ₀Q : ∀ a ∈ A₀, πQ a ∈ A₀ := fun a ha ↦ by
    rw [show πQ a = a - πP a from eq_sub_of_add_eq' (hPQ_sum a)]; exact A₀.sub_mem ha (hJ₀ a ha)
  let A₀' : Submodule A A₁ := A₀.comap A₁.subtype
  let B' : Submodule A A₁ := B.comap A₁.subtype
  have hA₀B' : IsCompl A₀' B' := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxA hxB ↦
      Subtype.ext (Submodule.disjoint_def.mp hAB_disj (x : M) hxA hxB),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.mp (show (x : M) ∈ A₀ ⊔ B by rw [hA₁_eq]; exact x.property)
    exact Submodule.mem_sup.mpr ⟨⟨a, hA₀_le ha⟩, ha, ⟨b, hB_le hb⟩, hb, Subtype.ext hab⟩
  let P₁ : Submodule A A₁ := P.comap A₁.subtype
  let Q₁ : Submodule A A₁ := Q.comap A₁.subtype
  have hPQ₁ : IsCompl P₁ Q₁ := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxP hxQ ↦
      Subtype.ext (Submodule.disjoint_def.mp hPQ.disjoint (x : M) hxP hxQ),
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩
    have hxP : (⟨πP (x : M), hJ₁ (x : M) x.property⟩ : A₁) ∈ P₁ :=
      Submodule.projection_apply_mem hPQ (x : M)
    have hqA₁ : πQ (x : M) ∈ A₁ := by
      rw [show πQ (x : M) = (x : M) - πP (x : M) from eq_sub_of_add_eq' (hPQ_sum (x : M))]
      exact A₁.sub_mem x.property (hJ₁ (x : M) x.property)
    have hxQ : (⟨πQ (x : M), hqA₁⟩ : A₁) ∈ Q₁ := Submodule.projection_apply_mem hPQ.symm (x : M)
    exact Submodule.mem_sup.mpr ⟨_, hxP, _, hxQ, Subtype.ext (hPQ_sum (x : M))⟩
  let P₀' : Submodule A A₁ := (A₀ ⊓ P).comap A₁.subtype
  let Q₀' : Submodule A A₁ := (A₀ ⊓ Q).comap A₁.subtype
  have hPQ₀_sup : P₀' ⊔ Q₀' = A₀' := by
    refine le_antisymm (sup_le (fun _ h ↦ h.1) (fun _ h ↦ h.1)) fun x hxA₀ ↦ ?_
    have hxP : πP (x : M) ∈ A₀ ⊓ P := ⟨hJ₀ (x : M) hxA₀, Submodule.projection_apply_mem hPQ _⟩
    have hxQ : πQ (x : M) ∈ A₀ ⊓ Q := ⟨hJ₀Q (x : M) hxA₀, Submodule.projection_apply_mem hPQ.symm _⟩
    exact Submodule.mem_sup.mpr
      ⟨⟨πP (x : M), hA₀_le hxP.1⟩, hxP, ⟨πQ (x : M), hA₀_le hxQ.1⟩, hxQ,
       Subtype.ext (hPQ_sum (x : M))⟩
  let ρ : A₁ →ₗ[A] A₀' := A₀'.projectionOnto B' hA₀B'
  let mkProj : ∀ {U : Submodule A M} (π : M →ₗ[A] M),
      (∀ z ∈ A₀, π z ∈ A₀) → (∀ m, π m ∈ U) →
      ↥(U.comap A₁.subtype) →ₗ[A]
        ↥(((A₀ ⊓ U).comap A₁.subtype).comap (U.comap A₁.subtype).subtype) := fun {U} π hπA hπU ↦
    { toFun := fun p ↦ ⟨⟨⟨π (A₀'.subtype (ρ p.val) : M), hA₀_le (hπA _ (ρ p.val).property)⟩, hπU _⟩,
        ⟨hπA _ (ρ p.val).property, hπU _⟩⟩
      map_add' := fun p q ↦ by
        ext1; ext1; ext1
        change π ((A₀'.subtype (ρ (p.val + q.val)) : A₁) : M) =
          π ((A₀'.subtype (ρ p.val) : A₁) : M) + π ((A₀'.subtype (ρ q.val) : A₁) : M)
        simp only [map_add, Submodule.coe_add]
      map_smul' := fun r p ↦ by
        ext1; ext1; ext1
        change π ((A₀'.subtype (ρ (r • p.val)) : A₁) : M) =
          r • π ((A₀'.subtype (ρ p.val) : A₁) : M)
        simp only [map_smul, Submodule.coe_smul] }
  let σ : P₁ →ₗ[A] ↥(P₀'.comap P₁.subtype) := mkProj πP hJ₀ (Submodule.projection_apply_mem hPQ)
  let τ : Q₁ →ₗ[A] ↥(Q₀'.comap Q₁.subtype) :=
    mkProj πQ hJ₀Q (Submodule.projection_apply_mem hPQ.symm)
  have hmkProj_idem : ∀ {U : Submodule A M} (π : M →ₗ[A] M) (hπA : ∀ z ∈ A₀, π z ∈ A₀)
      (hπU : ∀ m, π m ∈ U) (hπL : ∀ m ∈ U, π m = m)
      (x : ↥(((A₀ ⊓ U).comap A₁.subtype).comap (U.comap A₁.subtype).subtype)),
      mkProj π hπA hπU x = x := fun π _ _ hπL x ↦ by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    have hρ : ρ x.val.val = ⟨x.val.val, x.property.1⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hA₀B' x.property.1
    change π ((A₀'.subtype (ρ x.val.val) : A₁) : M) = ((x.val.val : A₁) : M)
    rw [hρ]; exact hπL _ x.property.2
  have hσ_idem : ∀ x : ↥(P₀'.comap P₁.subtype), σ x = x :=
    hmkProj_idem πP hJ₀ _ fun _ h ↦ Submodule.projection_apply_of_mem_left hPQ h
  have hτ_idem : ∀ x : ↥(Q₀'.comap Q₁.subtype), τ x = x :=
    hmkProj_idem πQ hJ₀Q _ fun _ h ↦ Submodule.projection_apply_of_mem_left hPQ.symm h
  let K' : Submodule A A₁ := (LinearMap.ker σ).map P₁.subtype
  let L' : Submodule A A₁ := (LinearMap.ker τ).map Q₁.subtype
  have hsplit : ∀ {U₁ U₀' : Submodule A A₁}
      (f : U₁ →ₗ[A] ↥(U₀'.comap U₁.subtype)), U₀' ≤ U₁ →
      (∀ x : ↥(U₀'.comap U₁.subtype), f x = x) →
      Disjoint U₀' ((LinearMap.ker f).map U₁.subtype) ∧
        U₀' ⊔ (LinearMap.ker f).map U₁.subtype = U₁ := by
    intro U₁ U₀' f hU₀ hf
    have hcompl : IsCompl (U₀'.comap U₁.subtype) (LinearMap.ker f) :=
      LinearMap.isCompl_of_proj hf
    refine ⟨Submodule.disjoint_def.mpr fun x hx0 ⟨y, hyker, hyx⟩ ↦ ?_,
      le_antisymm (sup_le hU₀ (Submodule.map_subtype_le _ _)) fun x hxU ↦ ?_⟩
    · have hy0 : y ∈ U₀'.comap U₁.subtype := by change U₁.subtype y ∈ U₀'; rw [hyx]; exact hx0
      have h0 := hf ⟨y, hy0⟩
      rw [LinearMap.mem_ker.mp hyker] at h0
      exact hyx ▸ congrArg (fun t : ↥(U₀'.comap U₁.subtype) ↦ (t.val.val : A₁)) h0.symm
    · obtain ⟨u, hu, v, hv, huv⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (Submodule.mem_top : (⟨x, hxU⟩ : U₁) ∈ ⊤))
      have hxuv : (u : A₁) + (v : A₁) = x := congrArg (fun t : U₁ ↦ (t : A₁)) huv
      exact hxuv ▸ Submodule.add_mem_sup hu ⟨v, hv, rfl⟩
  have hK'_split : Disjoint P₀' K' ∧ P₀' ⊔ K' = P₁ := hsplit σ (fun _ h ↦ h.2) hσ_idem
  have hL'_split : Disjoint Q₀' L' ∧ Q₀' ⊔ L' = Q₁ := hsplit τ (fun _ h ↦ h.2) hτ_idem
  have hK'_le : K' ≤ P₁ := Submodule.map_subtype_le _ _
  have hL'_le : L' ≤ Q₁ := Submodule.map_subtype_le _ _
  have hKL_compl : IsCompl A₀' (K' ⊔ L') := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rintro a haA hkl
      obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hkl
      have hkP : (k : M) ∈ P := hK'_le hk
      have hlQ : (l : M) ∈ Q := hL'_le hl
      have hπPk : πP ((k + l : A₁) : M) = (k : M) := by
        rw [Submodule.coe_add, map_add, Submodule.projection_apply_of_mem_left hPQ hkP,
          Submodule.projection_apply_of_mem_right hPQ hlQ, add_zero]
      have hπQl : πQ ((k + l : A₁) : M) = (l : M) := by
        rw [Submodule.coe_add, map_add, Submodule.projection_apply_of_mem_right hPQ.symm hkP,
          Submodule.projection_apply_of_mem_left hPQ.symm hlQ, zero_add]
      have hk0 : k = 0 := Submodule.disjoint_def.mp hK'_split.1 k
        ⟨by change (k : M) ∈ A₀; rw [← hπPk]; exact hJ₀ _ haA, hkP⟩ hk
      have hl0 : l = 0 := Submodule.disjoint_def.mp hL'_split.1 l
        ⟨by change (l : M) ∈ A₀; rw [← hπQl]; exact hJ₀Q _ haA, hlQ⟩ hl
      rw [hk0, hl0, add_zero]
    · rw [eq_top_iff, ← hPQ₁.sup_eq_top, ← hK'_split.2, ← hL'_split.2, ← hPQ₀_sup]
      refine sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_left))
        (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_right le_sup_right))
  have hKL_cg : IsCountablyGenerated A ↥(K' ⊔ L') :=
    (isCountablyGenerated_congr ((A₀'.quotientEquivOfIsCompl (K' ⊔ L') hKL_compl).symm.trans
      ((A₀'.quotientEquivOfIsCompl B' hA₀B').trans
        (Submodule.comapSubtypeEquivOfLe (hA₁_eq ▸ le_sup_right))))).mpr hBcg
  have hK'_cg : IsCountablyGenerated A K' :=
    (isCountablyGenerated_congr (Submodule.comapSubtypeEquivOfLe le_sup_left)).mp
      (hKL_cg.of_isCompl (isCompl_comap_sup (hPQ₁.disjoint.mono hK'_le hL'_le)))
  let K_M : Submodule A M := K'.map A₁.subtype
  have hK_M_le_P : K_M ≤ P := fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hK'_le hx
  let K : Submodule A P := K_M.comap P.subtype
  refine ⟨K, Submodule.disjoint_def.mpr fun ⟨x, hxP⟩ hxA₀ ⟨y, hy, hyx⟩ ↦ ?_,
      le_antisymm (sup_le (fun ⟨x, hxP⟩ hxA₀ ↦ hA₀_le hxA₀)
        fun ⟨x, hxP⟩ ⟨y, hy, hyx⟩ ↦ by change P.subtype ⟨x, hxP⟩ ∈ A₁; rw [← hyx]; exact y.property)
        fun ⟨x, hxP⟩ hxA₁ ↦ ?_,
      (isCountablyGenerated_congr ((Submodule.comapSubtypeEquivOfLe hK_M_le_P).trans
        (Submodule.equivMapOfInjective _ A₁.injective_subtype K').symm)).mpr hK'_cg⟩
  · have hxA₁ : x ∈ A₁ := hA₀_le hxA₀
    exact Subtype.ext (congrArg (fun t : ↥A₁ ↦ (t : M))
      (Submodule.disjoint_def.mp hK'_split.1 ⟨x, hxA₁⟩ ⟨hxA₀, hxP⟩
        ((Subtype.ext hyx : y = ⟨x, hxA₁⟩) ▸ hy)))
  · have hxP₁ : (⟨x, hxA₁⟩ : ↥A₁) ∈ P₀' ⊔ K' :=
      hK'_split.2.symm ▸ (hxP : (⟨x, hxA₁⟩ : ↥A₁) ∈ P₁)
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hxP₁
    exact Submodule.mem_sup.mpr ⟨⟨(u : M), hu.2⟩, hu.1,
      ⟨(v : M), hK'_le hv⟩, ⟨v, hv, rfl⟩, Subtype.ext (by simpa using congrArg Subtype.val huv)⟩

/-- **Kaplansky's decomposition lemma (Anderson–Fuller 26.1)**: every direct summand `P` of an
arbitrary direct sum `⨁ i, G i` of countably generated `A`-modules decomposes as an internal
direct sum of countably generated submodules of `P`. -/
theorem kaplansky_directSum_decomposition {ι : Type w} {M : Type v}
    [AddCommGroup M] [Module A M] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hGcg : ∀ i, IsCountablyGenerated A (G i))
    (eM : M ≃ₗ[A] ⨁ i, G i) {P Q : Submodule A M} (hPQ : IsCompl P Q) :
    ∃ (κ : Type v) (K : κ → Submodule A P),
      iSupIndep K ∧ ⨆ k, K k = ⊤ ∧ ∀ k, IsCountablyGenerated A (K k) := by
  classical
  let θ : Ordinal.{v} := Ordinal.type (WellOrderingRel (α := M))
  let State : Type w := {J : Set ι // KaplanskyInv eM hPQ J}
  have hInv0 : KaplanskyInv eM hPQ ∅ := fun a ha ↦ by
    rw [directSumSubmodule_empty, Submodule.mem_bot] at ha ⊢; rw [ha, map_zero]
  let stepNext : Ordinal.{v} → State → State := fun a prev ↦
    if ha : a < θ then
      let ext := kaplansky_extend hGcg eM hPQ prev.val prev.property
        (Ordinal.enum (WellOrderingRel (α := M)) ⟨a, ha⟩)
      ⟨prev.val ∪ ext.choose, ext.choose_spec.2.2.2⟩
    else prev
  let stepLim : ∀ a : Ordinal.{v}, Order.IsSuccLimit a → (∀ b < a, State) → State :=
    fun a _ f ↦ ⟨⋃ b : Set.Iio a, (f b.val b.property).val, fun x hx ↦ by
      rw [directSumSubmodule_iUnion] at hx ⊢
      have hle :
          (⨆ b : Set.Iio a, directSumSubmodule eM (f b.val b.property).val).map
            (P.projection Q hPQ) ≤
          ⨆ b : Set.Iio a, directSumSubmodule eM (f b.val b.property).val := by
        rw [Submodule.map_iSup]
        exact iSup_le fun b ↦
          le_iSup_of_le b (fun y ⟨z, hz, hy⟩ ↦ hy ▸ (f b.val b.property).property z hz)
      exact hle (Submodule.mem_map_of_mem hx)⟩
  let stepFn : Ordinal.{v} → State := fun o ↦ Ordinal.limitRecOn o ⟨∅, hInv0⟩ stepNext stepLim
  let J : Ordinal.{v} → Set ι := fun o ↦ (stepFn o).val
  have hJ_inv : ∀ o, KaplanskyInv eM hPQ (J o) := fun o ↦ (stepFn o).property
  have hJ_zero : J 0 = ∅ := by dsimp [J, stepFn]; rw [Ordinal.limitRecOn_zero]
  have hJ_succ : ∀ (a : Ordinal.{v}) (ha : a < θ),
      ∃ ΔJ : Set ι, ΔJ ⊆ (J a)ᶜ ∧ ΔJ.Countable ∧
        Ordinal.enum (WellOrderingRel (α := M)) ⟨a, ha⟩ ∈ directSumSubmodule eM (J a ∪ ΔJ) ∧
        J (a + 1) = J a ∪ ΔJ := by
    intro a ha
    let ext := kaplansky_extend hGcg eM hPQ (J a) (hJ_inv a)
      (Ordinal.enum (WellOrderingRel (α := M)) ⟨a, ha⟩)
    refine ⟨ext.choose, ext.choose_spec.1, ext.choose_spec.2.1, ext.choose_spec.2.2.1, ?_⟩
    dsimp only [J, stepFn]; rw [Ordinal.limitRecOn_add_one]; dsimp only [stepNext]
    split_ifs
    rfl
  have hJ_limit : ∀ o : Ordinal.{v}, Order.IsSuccLimit o → J o = ⋃ b : Set.Iio o, J b.val := by
    intro o ho; dsimp only [J, stepFn]; rw [Ordinal.limitRecOn_limit _ _ _ _ ho]
  have hJ_mono : Monotone J := by
    intro a b hab
    induction b using Ordinal.limitRecOn generalizing a with
    | zero => rw [nonpos_iff_eq_zero.mp hab]
    | add_one b ih =>
      have hstep : J b ⊆ J (b + 1) := by
        by_cases hb : b < θ
        · obtain ⟨ΔJ, _, _, _, heq⟩ := hJ_succ b hb; rw [heq]; exact Set.subset_union_left
        · dsimp only [J, stepFn]; rw [Ordinal.limitRecOn_add_one]; dsimp only [stepNext]
          split_ifs
          exact Set.Subset.rfl
      rcases lt_or_eq_of_le hab with hlt | rfl
      · exact (ih (Order.lt_add_one_iff.mp hlt)).trans hstep
      · exact Set.Subset.rfl
    | limit b hb _ =>
      rcases lt_or_eq_of_le hab with hlt | rfl
      · rw [hJ_limit b hb]; exact Set.subset_iUnion (fun c : Set.Iio b ↦ J c.val) ⟨a, hlt⟩
      · exact Set.Subset.rfl
  let A_ord : Ordinal.{v} → Submodule A M := fun o ↦ directSumSubmodule eM (J o)
  have hA_mono : Monotone A_ord := fun _ _ hab ↦ directSumSubmodule_mono eM (hJ_mono hab)
  have hA_top : A_ord θ = ⊤ := eq_top_iff.mpr fun m _ ↦ by
    let a : Ordinal.{v} := Ordinal.typein (WellOrderingRel (α := M)) m
    have ha : a < θ := Ordinal.typein_lt_type _ m
    obtain ⟨ΔJ, _, _, hm_mem, hJ_eq⟩ := hJ_succ a ha
    rw [Ordinal.enum_typein _ m, ← hJ_eq] at hm_mem
    exact hA_mono (Order.add_one_le_of_lt ha) hm_mem
  have hstep_split : ∀ α : Set.Iio θ,
      ∃ K : Submodule A P, Disjoint ((A_ord α.val).comap P.subtype) K ∧
        ((A_ord α.val).comap P.subtype) ⊔ K = (A_ord (α.val + 1)).comap P.subtype ∧
        IsCountablyGenerated A K := fun α ↦ by
    obtain ⟨ΔJ, hΔsub, hΔcnt, _, hJ_eq⟩ := hJ_succ α.val α.property
    obtain ⟨K, hdisj, hsup, hcg⟩ := kaplansky_step_split hGcg eM hPQ
      (disjoint_compl_right.mono_right hΔsub) hΔcnt (hJ_inv α.val) (hJ_eq ▸ hJ_inv (α.val + 1))
    exact ⟨K, hdisj, by simpa [A_ord, hJ_eq] using hsup, hcg⟩
  let K_ord : Set.Iio θ → Submodule A P := fun α ↦ (hstep_split α).choose
  have hP_prefix : ∀ o : Ordinal.{v}, o ≤ θ →
      (⨆ (α : Set.Iio θ) (_ : α.val < o), K_ord α) = (A_ord o).comap P.subtype := by
    intro o ho
    induction o using Ordinal.limitRecOn with
    | zero =>
      have hA0 : A_ord 0 = ⊥ := by simp [A_ord, hJ_zero, directSumSubmodule_empty]
      simp [hA0]
    | add_one a ih =>
      have haθ : a < θ := lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) ho
      let α₀ : Set.Iio θ := ⟨a, haθ⟩
      have hset : (⨆ (α : Set.Iio θ) (_ : α.val < a + 1), K_ord α) =
          (⨆ (α : Set.Iio θ) (_ : α.val < a), K_ord α) ⊔ K_ord α₀ := by
        refine le_antisymm (iSup₂_le fun α hα ↦ ?_) (sup_le (iSup₂_le fun α hα ↦ ?_) ?_)
        · rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hα) with hlt | heq
          · exact le_sup_of_le_left (le_iSup₂_of_le α hlt le_rfl)
          · exact (Subtype.ext heq : α = α₀) ▸ le_sup_right
        · exact le_iSup₂_of_le α (lt_trans hα (Order.lt_add_one_iff.mpr le_rfl)) le_rfl
        · exact le_iSup₂_of_le α₀ (Order.lt_add_one_iff.mpr le_rfl) le_rfl
      rw [hset, ih haθ.le, (hstep_split α₀).choose_spec.2.1]
    | limit o ho_lim ih =>
      have hA_comap : (A_ord o).comap P.subtype =
          ⨆ b : Set.Iio o, (A_ord b.val).comap P.subtype := by
        refine le_antisymm ?_ (iSup_le fun b x hx ↦ hA_mono b.property.le hx)
        rintro ⟨x, hxP⟩ hxA
        have hxAo : x ∈ ⨆ b : Set.Iio o, A_ord b.val := by
          change x ∈ A_ord o at hxA
          rwa [show A_ord o = ⨆ b : Set.Iio o, A_ord b.val by
            simp only [A_ord, hJ_limit o ho_lim, directSumSubmodule_iUnion]] at hxA
        have : Nonempty (Set.Iio o) := ho_lim.nonempty_Iio.to_subtype
        have hdir : Directed (· ≤ ·) fun b : Set.Iio o ↦ A_ord b.val :=
          fun a b ↦ ⟨max a b, hA_mono (le_max_left a.val b.val), hA_mono (le_max_right a.val b.val)⟩
        obtain ⟨b, hxb⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hxAo
        exact Submodule.mem_iSup_of_mem b hxb
      have hK_split : (⨆ (α : Set.Iio θ) (_ : α.val < o), K_ord α) =
          ⨆ b : Set.Iio o, ⨆ (α : Set.Iio θ) (_ : α.val < b.val), K_ord α := by
        refine le_antisymm (iSup₂_le fun α hα ↦ ?_) (iSup_le fun b ↦ iSup₂_le fun α hα ↦ ?_)
        · have hsucc : α.val + 1 < o := by rw [← Order.succ_eq_add_one]; exact ho_lim.succ_lt hα
          exact le_iSup_of_le ⟨α.val + 1, hsucc⟩
            (le_iSup₂_of_le α (Order.lt_add_one_iff.mpr le_rfl) le_rfl)
        · exact le_iSup₂_of_le α (lt_trans hα b.property) le_rfl
      rw [hK_split, hA_comap]
      exact iSup_congr fun b ↦ ih b.val b.property (b.property.le.trans ho)
  have hK_indep : iSupIndep K_ord := iSupIndep_of_disjoint_iSup_lt fun α ↦ by
    have hlt : (⨆ β < α, K_ord β) = ⨆ (β : Set.Iio θ) (_ : β.val < α.val), K_ord β := rfl
    rw [hlt, hP_prefix α.val α.property.le]; exact (hstep_split α).choose_spec.1.symm
  have hK_top : ⨆ α : Set.Iio θ, K_ord α = ⊤ := by
    have heq : (⨆ α : Set.Iio θ, K_ord α) = ⨆ (α : Set.Iio θ) (_ : α.val < θ), K_ord α :=
      le_antisymm (iSup_le fun α ↦ le_iSup₂_of_le α α.property le_rfl)
        (iSup₂_le fun α _ ↦ le_iSup_of_le α le_rfl)
    rw [heq, hP_prefix θ le_rfl, hA_top, Submodule.comap_top]
  let eIdx : M ≃ Set.Iio θ := (Ordinal.enum (WellOrderingRel (α := M))).toEquiv.symm
  refine ⟨M, fun m ↦ K_ord (eIdx m), hK_indep.comp eIdx.injective, ?_,
    fun m ↦ (hstep_split (eIdx m)).choose_spec.2.2⟩
  rw [eIdx.surjective.iSup_comp K_ord, hK_top]

end Kaplansky

/-! ### The Crawley–Jónsson–Warfield theorem (Anderson–Fuller 26.5) -/

section CrawleyJonssonWarfield

variable {A : Type u} [Ring A]

private noncomputable def directSumSumEquivProd {α₁ : Type w} {α₂ : Type x} {ι : Type*}
    (G : ι → Type y) [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (f₁ : α₁ → ι) (f₂ : α₂ → ι) :
    ((⨁ a, G (f₁ a)) × (⨁ b, G (f₂ b))) ≃ₗ[A] ⨁ t : α₁ ⊕ α₂, G (Sum.elim f₁ f₂ t) := by
  classical
  let β : Option PUnit → Type (max w x) := fun o ↦ match o with
    | none => ULift.{x} α₁
    | some _ => ULift.{w} α₂
  let eSum : (Σ o : Option PUnit, β o) ≃ α₁ ⊕ α₂ :=
    { toFun := fun ⟨o, j⟩ ↦ match o, j with
        | none, a => Sum.inl a.down | some _, b => Sum.inr b.down
      invFun := fun | Sum.inl a => ⟨none, ⟨a⟩⟩ | Sum.inr b => ⟨some (), ⟨b⟩⟩
      left_inv := fun ⟨o, j⟩ ↦ match o, j with | none, ⟨_⟩ => rfl | some (), ⟨_⟩ => rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl }
  let idx : ∀ o : Option PUnit, β o → ι := fun o j ↦ Sum.elim f₁ f₂ (eSum ⟨o, j⟩)
  let δ : Option PUnit → Type (max y w x) := fun o ↦ ⨁ j : β o, G (idx o j)
  let e₁ : (⨁ a, G (f₁ a)) ≃ₗ[A] δ none :=
    (DirectSum.lequivCongrLeft A Equiv.ulift.symm).trans
      (DirectSum.congrLinearEquiv fun _ ↦ LinearEquiv.refl A _)
  let e2p : α₂ ≃ Σ _ : PUnit, ULift.{w} α₂ :=
    ⟨fun b ↦ ⟨(), ⟨b⟩⟩, fun p ↦ p.2.down, fun _ ↦ rfl, fun ⟨(), ⟨_⟩⟩ ↦ rfl⟩
  let e₂ : (⨁ b, G (f₂ b)) ≃ₗ[A] ⨁ p : PUnit, δ (some p) :=
    (DirectSum.lequivCongrLeft A e2p).trans
      ((DirectSum.congrLinearEquiv fun _ ↦ LinearEquiv.refl A _).trans
        (DirectSum.sigmaLcurryEquiv A (δ := fun p o ↦ G (idx (some p) o))))
  exact (LinearEquiv.prodCongr e₁ e₂).trans <|
    (DirectSum.lequivProdDirectSum A (α := δ)).symm.trans <|
      (DirectSum.sigmaLcurryEquiv A (δ := fun o j ↦ G (idx o j))).symm.trans <|
        (DirectSum.lequivCongrLeft A eSum).trans (DirectSum.congrLinearEquiv fun t ↦ by
          have h : Sum.elim f₁ f₂ (eSum (eSum.symm t)) = Sum.elim f₁ f₂ t :=
            congrArg _ (eSum.apply_symm_apply t)
          cases t <;> exact LinearEquiv.refl A _)

private lemma exists_linearEquiv_directSum_of_isCompl_cjw {ι : Type w} {M : Type v}
    [AddCommGroup M] [Module A M] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hGcg : ∀ i, IsCountablyGenerated A (G i))
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (eM : M ≃ₗ[A] ⨁ i, G i) {P Q : Submodule A M} (hPQ : IsCompl P Q) :
    ∃ (α : Type (max v w)) (f : α → ι), Nonempty (P ≃ₗ[A] ⨁ a : α, G (f a)) := by
  classical
  obtain ⟨κ, K, hKi, hKt, hKcg⟩ := kaplansky_directSum_decomposition hGcg eM hPQ
  let M_u := ULift.{y, v} M
  let G_u : ι → Type (max v y) := fun i ↦ ULift.{v, y} (G i)
  let e_M : M_u ≃ₗ[A] M := ULift.moduleEquiv
  let e_G : ∀ i, G_u i ≃ₗ[A] G i := fun _ ↦ ULift.moduleEquiv
  let eM_u : M_u ≃ₗ[A] ⨁ i, G_u i :=
    e_M.trans (eM.trans (DirectSum.congrLinearEquiv fun i ↦ (e_G i).symm))
  have hG_u2ex : ∀ i, HasTwoExchange A (G_u i) := fun i ↦ by
    have : IsLocalRing (Module.End A (G_u i)) :=
      have := hGloc i
      (e_G i).symm.conjRingEquiv.isLocalRing
    exact hasTwoExchange_of_isLocalRing_end
  have hK_piece : ∀ k : κ, ∃ (β : Type w) (f : β → ι), Nonempty (K k ≃ₗ[A] ⨁ b : β, G (f b)) := by
    intro k
    let K_M : Submodule A M := (K k).map P.subtype
    let K_M' : Submodule A M := (⨆ j, ⨆ (_ : j ≠ k), K j).map P.subtype ⊔ Q
    have hK_compl : IsCompl K_M K_M' := by
      have hP_sub : IsCompl (K k) (⨆ j, ⨆ (_ : j ≠ k), K j) := hKi.isCompl_biSup_ne hKt k
      refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
      · rintro x ⟨a, ha, rfl⟩ hx'
        obtain ⟨_, ⟨b, hb, rfl⟩, q, hq, hbq⟩ := Submodule.mem_sup.mp hx'
        have hbq' : (b : M) + q = (a : M) := hbq
        have hsub : (a : M) - (b : M) = q := (eq_sub_of_add_eq' hbq').symm
        have hq0 : q = 0 := Submodule.disjoint_def.mp hPQ.disjoint q
          (hsub ▸ P.sub_mem a.property b.property) hq
        have ha0 : a = 0 := Submodule.disjoint_def.mp hP_sub.disjoint a ha
          ((Subtype.ext (sub_eq_zero.mp (hsub.trans hq0))) ▸ hb)
        simp [ha0]
      · rw [eq_top_iff, ← hPQ.sup_eq_top]
        refine sup_le (fun x hxP ↦ ?_) (le_sup_of_le_right le_sup_right)
        obtain ⟨a, ha, b, hb, hab⟩ :=
          Submodule.mem_sup.mp (hP_sub.sup_eq_top.symm ▸ (Submodule.mem_top : (⟨x, hxP⟩ : P) ∈ ⊤))
        have hx_eq : (a : M) + (b : M) = x := congrArg Subtype.val hab
        rw [← hx_eq]
        exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ (Submodule.mem_sup_left ⟨b, hb, rfl⟩)
    let K_u : Submodule A M_u := K_M.comap e_M.toLinearMap
    let K'_u : Submodule A M_u := K_M'.comap e_M.toLinearMap
    have hKu_compl : IsCompl K_u K'_u := by
      refine ⟨Submodule.disjoint_def.mpr fun z hz1 hz2 ↦ e_M.injective
          (Submodule.disjoint_def.mp hK_compl.disjoint (e_M z) hz1 hz2),
        codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun z ↦ ?_)⟩
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Submodule.mem_sup.mp (hK_compl.sup_eq_top.symm ▸ (Submodule.mem_top : e_M z ∈ ⊤))
      exact Submodule.mem_sup.mpr
        ⟨e_M.symm a, by simpa [K_u] using ha, e_M.symm b, by simpa [K'_u] using hb,
         e_M.injective (by simp [hab])⟩
    have heK_u : K k ≃ₗ[A] K_u :=
      (Submodule.equivMapOfInjective _ P.injective_subtype _).trans
        ((Submodule.equivMapOfInjective e_M.symm.toLinearMap e_M.symm.injective K_M).trans
          (LinearEquiv.ofEq _ _ (by ext z; simp [K_u, e_M])))
    obtain ⟨F, K_sub, hKsi, hKst, hKsn⟩ :=
      exists_linearEquiv_directSum_of_isCountablyGenerated_of_isCompl hG_u2ex eM_u hKu_compl
        ((isCountablyGenerated_congr heK_u).mp (hKcg k))
    have hpiece : ∀ n : ℕ, ∃ p : F n → Prop,
        Nonempty (K_sub n ≃ₗ[A] ⨁ i : {i : F n // p i}, G i.val) := by
      intro n
      obtain ⟨L₁, L₂, hL, ⟨heKL⟩⟩ := hKsn n
      let eFG : (⨁ i : F n, G_u i.val) ≃ₗ[A] ⨁ i : F n, G i.val :=
        DirectSum.congrLinearEquiv fun i ↦ e_G i.val
      let L₁' : Submodule A (⨁ i : F n, G i.val) := L₁.map eFG.toLinearMap
      let L₂' : Submodule A (⨁ i : F n, G i.val) := L₂.map eFG.toLinearMap
      have hL' : IsCompl L₁' L₂' := (Submodule.orderIsoMapComap eFG).isCompl hL
      obtain ⟨p, ⟨eLp⟩⟩ := exists_sub_linearEquiv_of_isCompl_finite
        (fun i : F n ↦ hGloc i.val) (LinearEquiv.refl A _) hL'
      exact ⟨p, ⟨heKL.trans ((Submodule.equivMapOfInjective _ eFG.injective L₁).trans eLp)⟩⟩
    choose p hp using hpiece
    let β := Σ n : ℕ, {j : F n // p n j}
    let f : β → ι := fun t ↦ t.2.val.val
    have hK_u_eq : K_u ≃ₗ[A] ⨁ t : β, G (f t) := by
      have hInt : DirectSum.IsInternal K_sub :=
        (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top K_sub).mpr ⟨hKsi, hKst⟩
      exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap K_sub) hInt).symm.trans
        ((DirectSum.congrLinearEquiv fun n ↦ (hp n).some).trans
          (DirectSum.sigmaLcurryEquiv A).symm)
    exact ⟨β, f, ⟨heK_u.trans hK_u_eq⟩⟩
  choose β f hf using hK_piece
  let α : Type (max v w) := Σ k : κ, β k
  have hPInt : DirectSum.IsInternal K :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top K).mpr ⟨hKi, hKt⟩
  exact ⟨α, fun t ↦ f t.1 t.2,
    ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap K) hPInt).symm.trans
      ((DirectSum.congrLinearEquiv fun k ↦ (hf k).some).trans
        (DirectSum.sigmaLcurryEquiv A).symm)⟩⟩

/-- **Crawley–Jónsson–Warfield Theorem (Anderson–Fuller 26.5)**: if `M ≃ₗ[A] ⨁ i : ι, G i`
where each `G i` is countably generated and has a local endomorphism ring
`IsLocalRing (Module.End A (G i))`, then for any complementary direct-sum decomposition
`IsCompl P Q` of `M`, there exists a subset `S : Set ι` such that `P ≃ₗ[A] ⨁ i : S, G i.1`
and `Q ≃ₗ[A] ⨁ i : (Sᶜ : Set ι), G i.1`. -/
theorem crawleyJonssonWarfield {ι : Type w} {M : Type v} [AddCommGroup M] [Module A M]
    {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hGcg : ∀ i, IsCountablyGenerated A (G i))
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (eM : M ≃ₗ[A] ⨁ i, G i) {P Q : Submodule A M} (hPQ : IsCompl P Q) :
    ∃ S : Set ι,
      Nonempty (P ≃ₗ[A] ⨁ i : S, G i.val) ∧ Nonempty (Q ≃ₗ[A] ⨁ i : (Sᶜ : Set ι), G i.val) := by
  classical
  obtain ⟨αP, fP, ⟨eP⟩⟩ := exists_linearEquiv_directSum_of_isCompl_cjw hGcg hGloc eM hPQ
  obtain ⟨αQ, fQ, ⟨eQ⟩⟩ := exists_linearEquiv_directSum_of_isCompl_cjw hGcg hGloc eM hPQ.symm
  let eAll : (⨁ t : αP ⊕ αQ, G (Sum.elim fP fQ t)) ≃ₗ[A] ⨁ i : ι, G i :=
    (directSumSumEquivProd G fP fQ).symm.trans
      ((LinearEquiv.prodCongr eP.symm eQ.symm).trans
        ((Submodule.prodEquivOfIsCompl P Q hPQ).trans eM))
  have hHind : ∀ i, TauCeti.IsIndecomposableModule A (G i) := fun i ↦
    have := hGloc i
    TauCeti.isIndecomposableModule_of_isLocalRing_end
  obtain ⟨σ, hσ⟩ := exists_equiv_linearEquiv_of_infinite_directSumEquiv eAll
    (fun t ↦ hGloc (Sum.elim fP fQ t)) hHind
  let S : Set ι := Set.range (σ ∘ Sum.inl)
  let equivRange : ∀ {γ : Type (max v w)} (g : γ → ι), Function.Injective g → (γ ≃ Set.range g) :=
    fun g hg ↦
      { toFun := fun x ↦ ⟨g x, ⟨x, rfl⟩⟩
        invFun := fun i ↦ i.property.choose
        left_inv := fun x ↦ hg (⟨x, rfl⟩ : ∃ y, g y = g x).choose_spec
        right_inv := fun i ↦ Subtype.ext i.property.choose_spec }
  have hSc_eq : (Sᶜ : Set ι) = Set.range (σ ∘ Sum.inr) := Set.ext fun i ↦ by
    constructor
    · intro hi; rcases hσi : σ.symm i with a | b
      · exfalso; exact hi ⟨a, by change σ (Sum.inl a) = i; rw [← hσi, σ.apply_symm_apply]⟩
      · exact ⟨b, by change σ (Sum.inr b) = i; rw [← hσi, σ.apply_symm_apply]⟩
    · rintro ⟨b, rfl⟩ ⟨a, ha⟩; cases σ.injective ha
  let hmk : ∀ {U : Type v} [AddCommGroup U] [Module A U] {β : Type (max v w)}
      {f g : β → ι} (hg : Function.Injective g) (eU : U ≃ₗ[A] ⨁ b : β, G (f b))
      (hcomp : ∀ b, Nonempty (G (f b) ≃ₗ[A] G (g b))),
      Nonempty (U ≃ₗ[A] ⨁ i : Set.range g, G i.val) := by
    intro U _ _ β f g hg eU hcomp
    let eR : β ≃ Set.range g := equivRange g hg
    exact ⟨eU.trans ((DirectSum.congrLinearEquiv fun b ↦ (hcomp b).some).trans
      ((DirectSum.lequivCongrLeft A eR).trans (DirectSum.congrLinearEquiv fun i ↦
        linearEquivOfIndexEq G (congrArg Subtype.val (eR.apply_symm_apply i)))))⟩
  refine ⟨S, hmk (σ.injective.comp Sum.inl_injective) eP fun a ↦ hσ (Sum.inl a), ?_⟩
  obtain ⟨eQ0⟩ := hmk (σ.injective.comp Sum.inr_injective) eQ fun b ↦ hσ (Sum.inr b)
  exact ⟨eQ0.trans (DirectSum.lequivCongrLeft A (Equiv.subtypeEquivRight fun i ↦ by
    change i ∈ Set.range (σ ∘ Sum.inr) ↔ i ∈ Sᶜ; rw [hSc_eq]))⟩

/-- **Crawley–Jónsson–Warfield Theorem (finitely generated summands)**: if
`M ≃ₗ[A] ⨁ i : ι, G i` where each `G i` is finitely generated and has a local endomorphism ring,
then any complementary direct-sum decomposition `IsCompl P Q` of `M` admits `S : Set ι` with
`P ≃ₗ[A] ⨁ i : S, G i.1` and `Q ≃ₗ[A] ⨁ i : (Sᶜ : Set ι), G i.1`. -/
theorem crawleyJonssonWarfield_of_finite {ι : Type w} {M : Type v} [AddCommGroup M] [Module A M]
    {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (hGfin : ∀ i, Module.Finite A (G i))
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (eM : M ≃ₗ[A] ⨁ i, G i) {P Q : Submodule A M} (hPQ : IsCompl P Q) :
    ∃ S : Set ι,
      Nonempty (P ≃ₗ[A] ⨁ i : S, G i.val) ∧ Nonempty (Q ≃ₗ[A] ⨁ i : (Sᶜ : Set ι), G i.val) :=
  crawleyJonssonWarfield (fun i ↦ @IsCountablyGenerated.of_finite A _ (G i) _ _ (hGfin i))
    hGloc eM hPQ

end CrawleyJonssonWarfield

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

private theorem isLocalRing_end_int_zmod_four : IsLocalRing (Module.End ℤ (ZMod 4)) := by
  have hind : TauCeti.IsIndecomposableModule ℤ (ZMod 4) := by
    rw [TauCeti.isIndecomposableModule_iff_isIndecomposableModule_of_algebraMap_surjective
      (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 4))),
      TauCeti.isIndecomposableModule_self_iff]
    refine ⟨⟨⟨0, 1, by decide⟩⟩, ?_⟩
    change ∀ e : ZMod 4, e * e = e → e = 0 ∨ e = 1
    decide
  exact TauCeti.isLocalRing_end_of_isIndecomposable
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) hind

private theorem isLocalRing_end_rat : IsLocalRing (Module.End ℚ ℚ) :=
  TauCeti.isLocalRing_end_of_isIndecomposable
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    (TauCeti.isIndecomposableModule_self ℚ)

private theorem exists_isCompl_directSum_nat_const {A : Type u} [Ring A] {M : Type v}
    [AddCommGroup M] [Module A M] (hfin : Module.Finite A M)
    (hloc : IsLocalRing (Module.End A M)) :
    ∃ P Q : Submodule A (⨁ _ : ℕ, M), IsCompl P Q ∧ Infinite P ∧ Infinite Q ∧
      ∃ S : Set ℕ, Nonempty (P ≃ₗ[A] ⨁ _ : S, M) ∧
        Nonempty (Q ≃ₗ[A] ⨁ _ : (Sᶜ : Set ℕ), M) ∧
        Cardinal.mk S = ℵ₀ ∧ Cardinal.mk (Sᶜ : Set ℕ) = ℵ₀ := by
  classical
  have : Nontrivial M := TauCeti.nontrivial_of_nontrivial_end (R := A)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
  let e0 := LinearEquiv.refl A (⨁ _ : ℕ, M)
  let S0 : Set ℕ := {n : ℕ | Even n}
  let P := directSumSubmodule e0 S0
  let Q := directSumSubmodule e0 S0ᶜ
  have hPQ : IsCompl P Q := directSumSubmodule_isCompl e0 S0
  have hS0_inf : Infinite S0 := Infinite.of_injective
    (fun n : ℕ ↦ (⟨2 * n, ⟨n, two_mul n⟩⟩ : S0))
    (fun _ _ h ↦ by have := congrArg Subtype.val h; dsimp only at this; omega)
  have hS0c_inf : Infinite (S0ᶜ : Set ℕ) := Infinite.of_injective
    (fun n : ℕ ↦ (⟨2 * n + 1, fun ⟨k, hk⟩ ↦ by omega⟩ : (S0ᶜ : Set ℕ)))
    (fun _ _ h ↦ by have := congrArg Subtype.val h; dsimp only at this; omega)
  obtain ⟨eP0⟩ := directSumSubmodule_linearEquiv e0 S0
  obtain ⟨eQ0⟩ := directSumSubmodule_linearEquiv e0 S0ᶜ
  have hInf : ∀ {T : Set ℕ} (_ : Infinite T) (U : Submodule A (⨁ _ : ℕ, M)),
      (U ≃ₗ[A] ⨁ _ : T, M) → Infinite U := fun {T} _ U eU ↦
    eU.symm.toEquiv.infinite_iff.mp <| Infinite.of_injective
      (fun n : T ↦ DirectSum.lof A T (fun _ ↦ M) n x₀) fun a b hab ↦ by
        by_contra hne
        have h := DFunLike.congr_fun hab a; dsimp only at h
        rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne (β := fun _ ↦ M) b a x₀ hne] at h
        exact hx₀ h
  have hP_inf : Infinite P := hInf hS0_inf P eP0
  have hQ_inf : Infinite Q := hInf hS0c_inf Q eQ0
  obtain ⟨S, ⟨eP⟩, ⟨eQ⟩⟩ := crawleyJonssonWarfield_of_finite (fun _ ↦ hfin) (fun _ ↦ hloc) e0 hPQ
  have hcard : ∀ (T₁ T₂ : Set ℕ), Nonempty ((⨁ _ : T₁, M) ≃ₗ[A] ⨁ _ : T₂, M) →
      Cardinal.mk T₁ = Cardinal.mk T₂ := fun T₁ T₂ ⟨eT⟩ ↦ by
    have hc := cardinal_eq_of_infinite_directSum eT (fun _ ↦ hloc)
      (fun _ ↦ TauCeti.isIndecomposableModule_of_isLocalRing_end) M
    have heq : ∀ T : Set ℕ, Cardinal.mk {i : T // Nonempty (M ≃ₗ[A] M)} = Cardinal.mk T :=
      fun T ↦ Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun _ ↦ ⟨LinearEquiv.refl A M⟩)
    rwa [heq T₁, heq T₂] at hc
  have hmk_nat : ∀ T : Set ℕ, Infinite T → Cardinal.mk T = ℵ₀ := fun T _ ↦
    le_antisymm ((Cardinal.mk_subtype_le (fun n : ℕ ↦ n ∈ T)).trans_eq Cardinal.mk_nat)
      (Cardinal.aleph0_le_mk T)
  exact ⟨P, Q, hPQ, hP_inf, hQ_inf, S, ⟨eP⟩, ⟨eQ⟩,
    (hcard S0 S ⟨eP0.symm.trans eP⟩).symm.trans (hmk_nat S0 hS0_inf),
    (hcard (S0ᶜ : Set ℕ) (Sᶜ : Set ℕ) ⟨eQ0.symm.trans eQ⟩).symm.trans
      (hmk_nat (S0ᶜ : Set ℕ) hS0c_inf)⟩

/-- The infinite direct sum `⨁ _ : ℕ, ZMod 4` is countably generated as a `ℤ`-module. -/
theorem isCountablyGenerated_directSum_nat_zmod_four : IsCountablyGenerated ℤ (⨁ _ : ℕ, ZMod 4) :=
  IsCountablyGenerated.directSum fun _ ↦ IsCountablyGenerated.of_finite

/-- The infinite direct sum `⨁ _ : ℕ, ℚ` is countably generated as a `ℚ`-vector space. -/
theorem isCountablyGenerated_directSum_nat_rat : IsCountablyGenerated ℚ (⨁ _ : ℕ, ℚ) :=
  IsCountablyGenerated.directSum fun _ ↦ IsCountablyGenerated.of_finite

/-- `⨁ _ : ℕ, ZMod 4` admits an infinite complementary splitting `IsCompl P Q` with
`P ≃ₗ[ℤ] ⨁ _ : S, ZMod 4` and `Q ≃ₗ[ℤ] ⨁ _ : (Sᶜ : Set ℕ), ZMod 4` (`#S = #Sᶜ = ℵ₀`). -/
theorem exists_isCompl_directSum_nat_zmod_four :
    ∃ P Q : Submodule ℤ (⨁ _ : ℕ, ZMod 4), IsCompl P Q ∧ Infinite P ∧ Infinite Q ∧
      ∃ S : Set ℕ, Nonempty (P ≃ₗ[ℤ] ⨁ _ : S, ZMod 4) ∧
        Nonempty (Q ≃ₗ[ℤ] ⨁ _ : (Sᶜ : Set ℕ), ZMod 4) ∧
        Cardinal.mk S = ℵ₀ ∧ Cardinal.mk (Sᶜ : Set ℕ) = ℵ₀ :=
  exists_isCompl_directSum_nat_const inferInstance isLocalRing_end_int_zmod_four

/-- `⨁ _ : ℕ, ℚ` admits an infinite complementary splitting `IsCompl P Q` with
`P ≃ₗ[ℚ] ⨁ _ : S, ℚ` and `Q ≃ₗ[ℚ] ⨁ _ : (Sᶜ : Set ℕ), ℚ` (`#S = #Sᶜ = ℵ₀`). -/
theorem exists_isCompl_directSum_nat_rat :
    ∃ P Q : Submodule ℚ (⨁ _ : ℕ, ℚ), IsCompl P Q ∧ Infinite P ∧ Infinite Q ∧
      ∃ S : Set ℕ, Nonempty (P ≃ₗ[ℚ] ⨁ _ : S, ℚ) ∧
        Nonempty (Q ≃ₗ[ℚ] ⨁ _ : (Sᶜ : Set ℕ), ℚ) ∧
        Cardinal.mk S = ℵ₀ ∧ Cardinal.mk (Sᶜ : Set ℕ) = ℵ₀ :=
  exists_isCompl_directSum_nat_const inferInstance isLocalRing_end_rat

end Witnesses

end Module
