/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.Combinatorics.Hindman

/-!
# Stone--Čech Compactification of a Discrete Semigroup

This module develops `Ultrafilter S` of a discrete semigroup `S` as a compact Hausdorff right
topological semigroup via scoped instances under `PaperLib.UltrafilterSemigroup` (without orphan
global instances), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Scoped Stone--Čech semigroup instances (`PaperLib.UltrafilterSemigroup`).
2. Left-translation preimage membership, principal ultrafilter action, left-translation
   continuity, and inclusion of `pure s` in `topologicalCentre (Ultrafilter S)`.
3. Multiplicative--additive transport `Ultrafilter.multiplicativeHomeomorph`.
4. Universal semigroup extension (`Ultrafilter.extend_mul_of_mem_topologicalCentre`,
   `Ultrafilter.extend_add_of_mem_topologicalCentre`).
5. Star subsets `Ultrafilter.betaStar` / `Ultrafilter.betaAddStar` and Hindman--Strauss Lemma 4.14.
6. The Stone--Čech remainder `Ultrafilter.remainderSet` (`β S*`) as a closed nonempty two-sided
   ideal containing `minimalIdeal`, clopen lifting of two-sided ideals of `S`, and the minimal-ideal
   and minimal-idempotent bridge for injective semigroup homomorphisms (Hindman--Strauss
   Theorem 1.65).

## Main declarations

- `PaperLib.UltrafilterSemigroup.instMul`, `PaperLib.UltrafilterSemigroup.instAdd`,
  `PaperLib.UltrafilterSemigroup.instSemigroup`, `PaperLib.UltrafilterSemigroup.instAddSemigroup`,
  `PaperLib.UltrafilterSemigroup.instIsRightTopologicalSemigroup`,
  `PaperLib.UltrafilterSemigroup.instIsRightTopologicalSemigroupMultiplicative`.
- `Ultrafilter.mem_mul_iff_leftPreimageSet`, `Ultrafilter.pure_mul`,
  `Ultrafilter.mem_pure_mul_iff`, `Ultrafilter.pure_mul_pure`, `Ultrafilter.pureMulHom`,
  `Ultrafilter.continuous_pure_mul`, `Ultrafilter.pure_mem_topologicalCentre`,
  `Ultrafilter.ofAdd_pure_mem_topologicalCentre` (with `@[to_additive]` counterparts).
- `Ultrafilter.multiplicativeHomeomorph`,
  `Ultrafilter.isLeftIdeal_preimage_multiplicativeHomeomorph_iff`,
  `Ultrafilter.isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff`,
  `Ultrafilter.isTwoSidedIdeal_preimage_multiplicativeHomeomorph_iff`,
  `Ultrafilter.mem_minimalIdeal_multiplicativeHomeomorph_iff`,
  `Ultrafilter.isMinimalIdempotentElem_multiplicativeHomeomorph_iff`.
- `Ultrafilter.extend_mul_of_mem_topologicalCentre`,
  `Ultrafilter.extend_add_of_mem_topologicalCentre`.
- `Ultrafilter.betaStar`, `Ultrafilter.betaAddStar`,
  `Ultrafilter.betaStar_mem_of_isIdempotentElem`, `Ultrafilter.leftPreimageSet_betaStar_mem`.
- `Ultrafilter.remainderSet`, `Ultrafilter.isClosed_remainderSet`,
  `Ultrafilter.remainderSet_nonempty`, `Ultrafilter.isTwoSidedIdeal_remainderSet`,
  `Ultrafilter.isAddTwoSidedIdeal_remainderSet`, `Ultrafilter.minimalIdeal_subset_remainderSet`,
  `Ultrafilter.addMinimalIdeal_subset_remainderSet`.
- `Ultrafilter.isTwoSidedIdeal_mem_of_isTwoSidedIdeal`,
  `Ultrafilter.minimalIdeal_subset_mem_of_isTwoSidedIdeal`,
  `Ultrafilter.isAddTwoSidedIdeal_mem_of_isTwoSidedIdeal`,
  `Ultrafilter.addMinimalIdeal_subset_mem_of_isTwoSidedIdeal`,
  `Ultrafilter.map_mem_minimalIdeal_iff_of_injective`,
  `Ultrafilter.isMinimalIdempotentElem_map_iff_of_injective`,
  `Ultrafilter.minimalIdeal_subset_range_map_of_isTwoSidedIdeal`,
  `Ultrafilter.map_mem_minimalIdeal_iff_of_isTwoSidedIdeal_range`,
  `Ultrafilter.isMinimalIdempotentElem_map_iff_of_isTwoSidedIdeal_range`,
  `Ultrafilter.map_mem_addMinimalIdeal_iff_of_injective`,
  `Ultrafilter.isAddMinimalIdempotentElem_map_iff_of_injective`,
  `Ultrafilter.addMinimalIdeal_subset_range_map_of_isTwoSidedIdeal`,
  `Ultrafilter.map_mem_addMinimalIdeal_iff_of_isTwoSidedIdeal_range`,
  `Ultrafilter.isAddMinimalIdempotentElem_map_iff_of_isTwoSidedIdeal_range`.

## References

- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981, DOI `10.1515/9781400855162`.
- V. Bergelson and N. Hindman, *Nonmetrizable topological dynamics and Ramsey theory*, Trans. Amer.
  Math. Soc. 320 (1990), 293--320, DOI `10.1090/s0002-9947-1990-0982232-5`.
- N. Hindman and D. Strauss, *Algebra in the Stone--Čech Compactification*, De Gruyter, 2011,
  DOI `10.1515/9783110258356` (Theorem 1.65, Lemma 4.14, Chapter 4).
* Sayan Goswami, *An infinitary Zero sum theorem*, arXiv:2202.01070 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set Topology

/-! ### 1. Scoped Stone--Čech Semigroup Instances -/

namespace PaperLib.UltrafilterSemigroup

/-- Scoped Stone--Čech addition on `Ultrafilter S`. -/
scoped instance instAdd {S : Type*} [Add S] : Add (Ultrafilter S) := Ultrafilter.add

/-- Scoped Stone--Čech multiplication on `Ultrafilter S`. -/
@[to_additive existing]
scoped instance instMul {S : Type*} [Mul S] : Mul (Ultrafilter S) := Ultrafilter.mul

/-- Scoped Stone--Čech additive semigroup structure on `Ultrafilter S`. -/
scoped instance instAddSemigroup {S : Type*} [AddSemigroup S] :
    AddSemigroup (Ultrafilter S) :=
  Ultrafilter.addSemigroup

/-- Scoped Stone--Čech semigroup structure on `Ultrafilter S`. -/
@[to_additive existing]
scoped instance instSemigroup {S : Type*} [Semigroup S] : Semigroup (Ultrafilter S) :=
  Ultrafilter.semigroup

/-- Scoped right topological semigroup structure on `Ultrafilter S`. -/
@[expose] scoped instance instIsRightTopologicalSemigroup {S : Type*} [Semigroup S] :
    IsRightTopologicalSemigroup (Ultrafilter S) := ⟨Ultrafilter.continuous_mul_left⟩

/-- Scoped right topological semigroup structure on `Multiplicative (Ultrafilter S)` for an
additive semigroup `S`. -/
@[expose] scoped instance instIsRightTopologicalSemigroupMultiplicative {S : Type*}
    [AddSemigroup S] : IsRightTopologicalSemigroup (Multiplicative (Ultrafilter S)) where
  continuous_mul_right y :=
    Homeomorph.ofAdd.continuous.comp
      ((Ultrafilter.continuous_add_left y.toAdd).comp Homeomorph.ofAdd.symm.continuous)

end PaperLib.UltrafilterSemigroup

/-! ### 2. Membership, Principal Ultrafilters, and Topological Centre -/

namespace Ultrafilter

section OperationsAndCentre

open scoped PaperLib.UltrafilterSemigroup

private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
    simpa [Set.preimage] using ultrafilter_isOpen_basic (f ⁻¹' s)

/-- Membership in the Stone--Čech product `p * q` expressed via left-translation preimages. -/
@[to_additive mem_add_iff_leftAddPreimageSet
  /-- Membership in the Stone--Čech sum `p + q` expressed via additive left-translation
  preimages. -/]
theorem mem_mul_iff_leftPreimageSet {S : Type*} [Semigroup S] {p q : Ultrafilter S} {A : Set S} :
    A ∈ p * q ↔ {s : S | Set.leftPreimageSet s A ∈ q} ∈ p := Iff.rfl

/-- Left multiplication of `q : Ultrafilter S` by a principal ultrafilter `pure x` equals the
pushforward `q.map (x * ·)`. -/
@[to_additive (attr := simp, grind =)
  /-- Left addition of `q : Ultrafilter S` by a principal ultrafilter `pure x` equals the
  pushforward `q.map (x + ·)`. -/]
theorem pure_mul {S : Type*} [Mul S] (x : S) (q : Ultrafilter S) :
    (pure x : Ultrafilter S) * q = q.map (x * ·) :=
  Ultrafilter.ext fun _ ↦ Iff.rfl

/-- Membership in `(pure x : Ultrafilter S) * q` via `Set.leftPreimageSet x A`. -/
@[to_additive
  /-- Membership in `(pure x : Ultrafilter S) + q` via `Set.leftAddPreimageSet x A`. -/]
theorem mem_pure_mul_iff {S : Type*} [Semigroup S] {x : S} {q : Ultrafilter S} {A : Set S} :
    A ∈ (pure x : Ultrafilter S) * q ↔ Set.leftPreimageSet x A ∈ q := Iff.rfl

/-- Product of two principal ultrafilters `pure x` and `pure y`. -/
@[to_additive /-- Sum of two principal ultrafilters `pure x` and `pure y`. -/]
theorem pure_mul_pure {S : Type*} [Mul S] (x y : S) :
    (pure x : Ultrafilter S) * pure y = pure (x * y) := by
  rw [pure_mul, Ultrafilter.map_pure]

/-- The canonical semigroup homomorphism `s ↦ pure s` from `S` to `Ultrafilter S`. -/
@[to_additive
  /-- The canonical additive semigroup homomorphism `s ↦ pure s` from `S` to `Ultrafilter S`. -/]
def pureMulHom (S : Type*) [Mul S] : S →ₙ* Ultrafilter S where
  toFun := pure
  map_mul' := pure_mul_pure

/-- Definitional formula for `Ultrafilter.pureMulHom`. -/
@[to_additive /-- Definitional formula for `Ultrafilter.pureAddHom`. -/]
theorem pureMulHom_def (S : Type*) [Mul S] :
    (pureMulHom S : S → Ultrafilter S) = pure := by rfl

@[to_additive (attr := simp, grind =)]
theorem pureMulHom_apply {S : Type*} [Mul S] (s : S) : pureMulHom S s = pure s := by rfl

/-- Left multiplication by a principal ultrafilter `q ↦ pure s * q` is continuous on
`Ultrafilter S`. -/
@[to_additive
  /-- Left addition by a principal ultrafilter `q ↦ pure s + q` is continuous on
  `Ultrafilter S`. -/]
theorem continuous_pure_mul {S : Type*} [Mul S] (s : S) :
    Continuous (fun q : Ultrafilter S ↦ (pure s : Ultrafilter S) * q) := by
  simpa only [pure_mul] using continuous_ultrafilter_map (s * ·)

/-- Every principal ultrafilter `pure s` belongs to `topologicalCentre (Ultrafilter S)`. -/
theorem pure_mem_topologicalCentre {S : Type*} [Semigroup S] (s : S) :
    (pure s : Ultrafilter S) ∈ topologicalCentre (Ultrafilter S) :=
  mem_topologicalCentre_iff.mpr (continuous_pure_mul s)

/-- Every principal ultrafilter `Multiplicative.ofAdd (pure s)` belongs to
`topologicalCentre (Multiplicative (Ultrafilter S))`. -/
theorem ofAdd_pure_mem_topologicalCentre {S : Type*} [AddSemigroup S] (s : S) :
    Multiplicative.ofAdd (pure s : Ultrafilter S) ∈
      topologicalCentre (Multiplicative (Ultrafilter S)) :=
  mem_topologicalCentre_iff.mpr <| Homeomorph.ofAdd.continuous.comp
    ((continuous_pure_add s).comp Homeomorph.ofAdd.symm.continuous)

@[to_additive]
private lemma map_mul_of_mulHom {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T)
    (p q : Ultrafilter S) : (p * q).map f = p.map f * q.map f := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p * q), f x ∈ A) ↔ (∀ᶠ y in ↑(p.map f * q.map f), y ∈ A)
  simp only [Ultrafilter.eventually_mul, Ultrafilter.coe_map, Filter.eventually_map, map_mul]

end OperationsAndCentre

/-! ### 3. Multiplicative--Additive Ultrafilter Transport -/

section MultiplicativeTransport

open scoped PaperLib.UltrafilterSemigroup

/-- Canonical homeomorphism `Ultrafilter S ≃ₜ Ultrafilter (Multiplicative S)` induced by
`Multiplicative.ofAdd`. -/
@[expose] def multiplicativeHomeomorph (S : Type*) :
    Ultrafilter S ≃ₜ Ultrafilter (Multiplicative S) where
  toFun := Ultrafilter.map Multiplicative.ofAdd
  invFun := Ultrafilter.map Multiplicative.toAdd
  left_inv p := by simp [Function.comp_def]
  right_inv p := by simp [Function.comp_def]
  continuous_toFun :=
    ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
      simpa [Set.preimage] using ultrafilter_isOpen_basic (Multiplicative.ofAdd ⁻¹' s)
  continuous_invFun :=
    ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
      simpa [Set.preimage] using ultrafilter_isOpen_basic (Multiplicative.toAdd ⁻¹' s)

@[simp, grind =]
theorem multiplicativeHomeomorph_apply {S : Type*} (p : Ultrafilter S) :
    multiplicativeHomeomorph S p = p.map Multiplicative.ofAdd := rfl

@[simp, grind =]
theorem multiplicativeHomeomorph_symm_apply {S : Type*} (p : Ultrafilter (Multiplicative S)) :
    (multiplicativeHomeomorph S).symm p = p.map Multiplicative.toAdd := rfl

/-- On principal ultrafilters, `multiplicativeHomeomorph S` acts by `Multiplicative.ofAdd`. -/
theorem multiplicativeHomeomorph_pure {S : Type*} (s : S) :
    multiplicativeHomeomorph S (pure s) = pure (Multiplicative.ofAdd s) := rfl

/-- `Ultrafilter.multiplicativeHomeomorph` transforms Stone--Čech addition on `Ultrafilter S`
into Stone--Čech multiplication on `Ultrafilter (Multiplicative S)`. -/
theorem multiplicativeHomeomorph_map_add {S : Type*} [Add S] (p q : Ultrafilter S) :
    multiplicativeHomeomorph S (p + q) =
      multiplicativeHomeomorph S p * multiplicativeHomeomorph S q := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p + q), Multiplicative.ofAdd x ∈ A) ↔
    (∀ᶠ u in ↑(p.map Multiplicative.ofAdd * q.map Multiplicative.ofAdd), u ∈ A)
  simp only [Ultrafilter.eventually_add, Ultrafilter.eventually_mul, Ultrafilter.coe_map,
    Filter.eventually_map]
  rfl

/-- The inverse of `Ultrafilter.multiplicativeHomeomorph` transforms Stone--Čech multiplication on
`Ultrafilter (Multiplicative S)` into Stone--Čech addition on `Ultrafilter S`. -/
theorem multiplicativeHomeomorph_symm_mul {S : Type*} [Add S]
    (p q : Ultrafilter (Multiplicative S)) :
    (multiplicativeHomeomorph S).symm (p * q) =
      (multiplicativeHomeomorph S).symm p + (multiplicativeHomeomorph S).symm q := by
  apply (multiplicativeHomeomorph S).injective
  rw [Homeomorph.apply_symm_apply, multiplicativeHomeomorph_map_add,
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

private lemma mem_preimage_multiplicativeHomeomorph_symm {S : Type*}
    {I : Set (Ultrafilter (Multiplicative S))} {x : Ultrafilter (Multiplicative S)} :
    (multiplicativeHomeomorph S).symm x ∈ multiplicativeHomeomorph S ⁻¹' I ↔ x ∈ I := by
  simp [Set.mem_preimage, Function.comp_def]

private lemma preimage_multiplicativeHomeomorph_symm {S : Type*} (L : Set (Ultrafilter S)) :
    (multiplicativeHomeomorph S ⁻¹' ((multiplicativeHomeomorph S).symm ⁻¹' L) :
      Set (Ultrafilter S)) = L := by ext p; simp [Function.comp_def]

private lemma preimage_multiplicativeHomeomorph_self {S : Type*}
    (L : Set (Ultrafilter (Multiplicative S))) :
    ((multiplicativeHomeomorph S).symm ⁻¹' (multiplicativeHomeomorph S ⁻¹' L) :
      Set (Ultrafilter (Multiplicative S))) = L := by ext p; simp [Function.comp_def]

/-- Transport of left ideals across `Ultrafilter.multiplicativeHomeomorph`. -/
theorem isLeftIdeal_preimage_multiplicativeHomeomorph_iff {S : Type*} [Add S]
    {L : Set (Ultrafilter (Multiplicative S))} :
    AddSemigroup.IsLeftIdeal (Ultrafilter S) (multiplicativeHomeomorph S ⁻¹' L) ↔
      Semigroup.IsLeftIdeal (Ultrafilter (Multiplicative S)) L := by
  rw [AddSemigroup.isLeftIdeal_iff, Semigroup.isLeftIdeal_iff]
  refine ⟨fun ⟨⟨p, hp⟩, hL⟩ ↦ ⟨⟨multiplicativeHomeomorph S p, hp⟩, fun s x hx ↦ ?_⟩,
      fun ⟨⟨p, hp⟩, hL⟩ ↦ ⟨⟨(multiplicativeHomeomorph S).symm p,
        mem_preimage_multiplicativeHomeomorph_symm.mpr hp⟩, fun s x hx ↦ ?_⟩⟩
  · have hmem := hL ((multiplicativeHomeomorph S).symm s) ((multiplicativeHomeomorph S).symm x)
      (mem_preimage_multiplicativeHomeomorph_symm.mpr hx)
    change multiplicativeHomeomorph S
      ((multiplicativeHomeomorph S).symm s + (multiplicativeHomeomorph S).symm x) ∈ L at hmem
    rwa [← multiplicativeHomeomorph_symm_mul, Homeomorph.apply_symm_apply] at hmem
  · change multiplicativeHomeomorph S (s + x) ∈ L; rw [multiplicativeHomeomorph_map_add]
    exact hL (multiplicativeHomeomorph S s) (multiplicativeHomeomorph S x) hx

/-- Transport of minimal left ideals across `Ultrafilter.multiplicativeHomeomorph`. -/
theorem isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff {S : Type*} [Add S]
    {L : Set (Ultrafilter (Multiplicative S))} :
    AddSemigroup.IsMinimalLeftIdeal (Ultrafilter S) (multiplicativeHomeomorph S ⁻¹' L) ↔
      Semigroup.IsMinimalLeftIdeal (Ultrafilter (Multiplicative S)) L := by
  rw [AddSemigroup.isMinimalLeftIdeal_iff, Semigroup.isMinimalLeftIdeal_iff,
    isLeftIdeal_preimage_multiplicativeHomeomorph_iff]
  refine and_congr Iff.rfl ⟨fun h J hJL hJ ↦ ?_, fun h J hJL hJ ↦ ?_⟩
  · have hEq := h (Set.preimage_mono hJL) (isLeftIdeal_preimage_multiplicativeHomeomorph_iff.mpr hJ)
    exact (preimage_multiplicativeHomeomorph_self J).symm.trans
      ((congrArg ((multiplicativeHomeomorph S).symm ⁻¹' ·) hEq).trans
        (preimage_multiplicativeHomeomorph_self L))
  · have hJ' : Semigroup.IsLeftIdeal (Ultrafilter (Multiplicative S))
        ((multiplicativeHomeomorph S).symm ⁻¹' J) := by
      rw [← isLeftIdeal_preimage_multiplicativeHomeomorph_iff,
        preimage_multiplicativeHomeomorph_symm]
      exact hJ
    exact (preimage_multiplicativeHomeomorph_symm J).symm.trans
      (congrArg (multiplicativeHomeomorph S ⁻¹' ·) (h (fun _ hx ↦ hJL hx) hJ'))

/-- Transport of two-sided ideals across `Ultrafilter.multiplicativeHomeomorph`. -/
theorem isTwoSidedIdeal_preimage_multiplicativeHomeomorph_iff {S : Type*} [AddSemigroup S]
    {I : Set (Ultrafilter (Multiplicative S))} :
    AddSemigroup.IsTwoSidedIdeal (multiplicativeHomeomorph S ⁻¹' I) ↔
      Semigroup.IsTwoSidedIdeal I := by
  rw [AddSemigroup.isTwoSidedIdeal_iff, Semigroup.isTwoSidedIdeal_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩,
      fun ⟨hL, hR⟩ ↦ ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩⟩
  · have h := hL ((multiplicativeHomeomorph S).symm s) ((multiplicativeHomeomorph S).symm x)
      (mem_preimage_multiplicativeHomeomorph_symm.mpr hx)
    change multiplicativeHomeomorph S
      ((multiplicativeHomeomorph S).symm s + (multiplicativeHomeomorph S).symm x) ∈ I at h
    rwa [← multiplicativeHomeomorph_symm_mul, Homeomorph.apply_symm_apply] at h
  · have h := hR ((multiplicativeHomeomorph S).symm x) ((multiplicativeHomeomorph S).symm s)
      (mem_preimage_multiplicativeHomeomorph_symm.mpr hx)
    change multiplicativeHomeomorph S
      ((multiplicativeHomeomorph S).symm x + (multiplicativeHomeomorph S).symm s) ∈ I at h
    rwa [← multiplicativeHomeomorph_symm_mul, Homeomorph.apply_symm_apply] at h
  · change multiplicativeHomeomorph S (s + x) ∈ I; rw [multiplicativeHomeomorph_map_add]
    exact hL (multiplicativeHomeomorph S s) (multiplicativeHomeomorph S x) hx
  · change multiplicativeHomeomorph S (x + s) ∈ I; rw [multiplicativeHomeomorph_map_add]
    exact hR (multiplicativeHomeomorph S x) (multiplicativeHomeomorph S s) hx

/-- Transport of membership in the minimal kernel across `Ultrafilter.multiplicativeHomeomorph`. -/
theorem mem_minimalIdeal_multiplicativeHomeomorph_iff {S : Type*} [Add S] {p : Ultrafilter S} :
    p ∈ AddSemigroup.minimalIdeal (Ultrafilter S) ↔
      multiplicativeHomeomorph S p ∈ Semigroup.minimalIdeal (Ultrafilter (Multiplicative S)) := by
  rw [AddSemigroup.mem_minimalIdeal_iff, Semigroup.mem_minimalIdeal_iff]
  refine ⟨fun ⟨L, hL, hpL⟩ ↦ ⟨(multiplicativeHomeomorph S).symm ⁻¹' L, ?_, ?_⟩,
      fun ⟨L, hL, hpL⟩ ↦ ⟨multiplicativeHomeomorph S ⁻¹' L,
        isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff.mpr hL, hpL⟩⟩
  · rw [← isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff,
      preimage_multiplicativeHomeomorph_symm]
    exact hL
  · simpa [Set.mem_preimage, Function.comp_def] using hpL

/-- Transport of minimal idempotents across `Ultrafilter.multiplicativeHomeomorph`. -/
theorem isMinimalIdempotentElem_multiplicativeHomeomorph_iff {S : Type*} [Add S]
    {p : Ultrafilter S} :
    AddSemigroup.IsMinimalIdempotentElem p ↔
      Semigroup.IsMinimalIdempotentElem (multiplicativeHomeomorph S p) := by
  rw [AddSemigroup.isMinimalIdempotentElem_iff, Semigroup.isMinimalIdempotentElem_iff]
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨?_, fun g hg hle ↦ ?_⟩,
      fun ⟨hp, hmin⟩ ↦ ⟨?_, fun f hf hfp hpf ↦ ?_⟩⟩
  · rw [isIdempotentElem_iff, ← multiplicativeHomeomorph_map_add, hp]
  · rw [Semigroup.idempotentLE_iff] at hle
    have hgf : (multiplicativeHomeomorph S).symm g + (multiplicativeHomeomorph S).symm g =
        (multiplicativeHomeomorph S).symm g := by rw [← multiplicativeHomeomorph_symm_mul, hg.eq]
    have hgp : (multiplicativeHomeomorph S).symm g + p =
        (multiplicativeHomeomorph S).symm g := by
      have h1 := congrArg (multiplicativeHomeomorph S).symm hle.1
      rwa [multiplicativeHomeomorph_symm_mul, Homeomorph.symm_apply_apply] at h1
    have hpg : p + (multiplicativeHomeomorph S).symm g =
        (multiplicativeHomeomorph S).symm g := by
      have h2 := congrArg (multiplicativeHomeomorph S).symm hle.2
      rwa [multiplicativeHomeomorph_symm_mul, Homeomorph.symm_apply_apply] at h2
    exact (Homeomorph.apply_symm_apply (multiplicativeHomeomorph S) g).symm.trans
      (congrArg (multiplicativeHomeomorph S)
        (hmin ((multiplicativeHomeomorph S).symm g) hgf hgp hpg))
  · exact (multiplicativeHomeomorph S).injective (by rw [multiplicativeHomeomorph_map_add, hp.eq])
  · have hle : Semigroup.IdempotentLE (multiplicativeHomeomorph S f)
        (multiplicativeHomeomorph S p) := Semigroup.idempotentLE_iff.mpr
      ⟨by rw [← multiplicativeHomeomorph_map_add, hfp],
        by rw [← multiplicativeHomeomorph_map_add, hpf]⟩
    have hf_idem : IsIdempotentElem (multiplicativeHomeomorph S f) := by
      rw [isIdempotentElem_iff, ← multiplicativeHomeomorph_map_add, hf]
    exact (multiplicativeHomeomorph S).injective (hmin _ hf_idem hle)

end MultiplicativeTransport

/-! ### 4. Universal Semigroup Extension Property -/

section UniversalProperty

open scoped PaperLib.UltrafilterSemigroup

/-- **Universal semigroup extension property**: any semigroup homomorphism `f : S →ₙ* K` into a
compact Hausdorff right topological semigroup `K` whose image lies in `topologicalCentre K`
extends via `Ultrafilter.extend f` to a continuous semigroup homomorphism `Ultrafilter S → K`. -/
theorem extend_mul_of_mem_topologicalCentre {S K : Type*} [Semigroup S] [Semigroup K]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [IsRightTopologicalSemigroup K]
    (f : S →ₙ* K) (hf : ∀ s : S, f s ∈ topologicalCentre K) (p q : Ultrafilter S) :
    Ultrafilter.extend f (p * q) = Ultrafilter.extend f p * Ultrafilter.extend f q := by
  have hleft : ∀ s : S, ∀ q' : Ultrafilter S,
      Ultrafilter.extend f (pure s * q') = f s * Ultrafilter.extend f q' := fun s ↦ congrFun <|
    ((continuous_ultrafilter_extend f).comp (continuous_pure_mul s)).ext_on denseRange_pure
      ((mem_topologicalCentre_iff.mp (hf s)).comp (continuous_ultrafilter_extend f))
      fun _ ⟨t, ht⟩ ↦ by subst ht; simp [map_mul]
  exact congrFun (((continuous_ultrafilter_extend f).comp
      (Ultrafilter.continuous_mul_left q)).ext_on denseRange_pure
    ((IsRightTopologicalSemigroup.continuous_mul_right (Ultrafilter.extend f q)).comp
      (continuous_ultrafilter_extend f))
    fun _ ⟨s, hs⟩ ↦ by subst hs; simpa [ultrafilter_extend_pure] using hleft s q) p

/-- **Additive universal semigroup extension property**: any additive semigroup homomorphism
`f : S →ₙ+ K` into a compact Hausdorff space `K` satisfying
`IsRightTopologicalSemigroup (Multiplicative K)` whose image lies in the topological centre extends
via `Ultrafilter.extend f` to an additive semigroup homomorphism `Ultrafilter S → K`. -/
theorem extend_add_of_mem_topologicalCentre {S K : Type*} [AddSemigroup S] [AddSemigroup K]
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [IsRightTopologicalSemigroup (Multiplicative K)] (f : S →ₙ+ K)
    (hf : ∀ s : S, Multiplicative.ofAdd (f s) ∈ topologicalCentre (Multiplicative K))
    (p q : Ultrafilter S) :
    Ultrafilter.extend f (p + q) = Ultrafilter.extend f p + Ultrafilter.extend f q := by
  have hleft : ∀ s : S, ∀ q' : Ultrafilter S,
      Ultrafilter.extend f (pure s + q') = f s + Ultrafilter.extend f q' := fun s ↦ congrFun <|
    ((continuous_ultrafilter_extend f).comp (continuous_pure_add s)).ext_on denseRange_pure
      ((Homeomorph.ofAdd.symm.continuous.comp ((mem_topologicalCentre_iff.mp (hf s)).comp
        Homeomorph.ofAdd.continuous)).comp (continuous_ultrafilter_extend f))
      fun _ ⟨t, ht⟩ ↦ by subst ht; simp [map_add]
  have hcontR : Continuous (fun x : K ↦ x + Ultrafilter.extend f q) :=
    Homeomorph.ofAdd.symm.continuous.comp ((IsRightTopologicalSemigroup.continuous_mul_right
      (Multiplicative.ofAdd (Ultrafilter.extend f q))).comp Homeomorph.ofAdd.continuous)
  exact congrFun (((continuous_ultrafilter_extend f).comp
      (Ultrafilter.continuous_add_left q)).ext_on denseRange_pure
    (hcontR.comp (continuous_ultrafilter_extend f))
    fun _ ⟨s, hs⟩ ↦ by subst hs; simpa [ultrafilter_extend_pure] using hleft s q) p

end UniversalProperty

/-! ### 5. Star Subsets and Hindman--Strauss Lemma 4.14 -/

section BetaStar

open scoped PaperLib.UltrafilterSemigroup

/-- The *star subset* $A^\star(p) = \{x \in A \mid \{y \in S \mid x \cdot y \in A\} \in p\}$
associated with an ultrafilter `p` and subset `A ⊆ S`. -/
@[to_additive betaAddStar
  /-- The *additive star subset* $A^\star(p) = \{x \in A \mid \{y \in S \mid x + y \in A\} \in p\}$
  associated with an ultrafilter `p` and subset `A ⊆ S`. -/]
def betaStar {S : Type*} [Mul S] (p : Ultrafilter S) (A : Set S) : Set S :=
  {x ∈ A | {y : S | x * y ∈ A} ∈ p}

@[to_additive betaAddStar_def]
theorem betaStar_def {S : Type*} [Mul S] (p : Ultrafilter S) (A : Set S) :
    betaStar p A = {x ∈ A | {y : S | x * y ∈ A} ∈ p} := by rfl

@[to_additive betaAddStar_eq_leftAddPreimageSet]
theorem betaStar_eq_leftPreimageSet {S : Type*} [Semigroup S] (p : Ultrafilter S) (A : Set S) :
    betaStar p A = {x ∈ A | Set.leftPreimageSet x A ∈ p} := by rfl

@[to_additive (attr := simp, grind =) mem_betaAddStar_iff]
theorem mem_betaStar_iff {S : Type*} [Mul S] {p : Ultrafilter S} {A : Set S} {x : S} :
    x ∈ betaStar p A ↔ x ∈ A ∧ {y : S | x * y ∈ A} ∈ p := by rfl

@[to_additive mem_betaAddStar_iff_leftAddPreimageSet]
theorem mem_betaStar_iff_leftPreimageSet {S : Type*} [Semigroup S] {p : Ultrafilter S}
    {A : Set S} {x : S} :
    x ∈ betaStar p A ↔ x ∈ A ∧ Set.leftPreimageSet x A ∈ p := by rfl

/-- The star subset `betaStar p A` is contained in `A`. -/
@[to_additive betaAddStar_subset
  /-- The additive star subset `betaAddStar p A` is contained in `A`. -/]
theorem betaStar_subset {S : Type*} [Mul S] (p : Ultrafilter S) (A : Set S) :
    betaStar p A ⊆ A := fun _ hx ↦ hx.1

/-- For an idempotent ultrafilter `p * p = p` and any `A ∈ p`, `betaStar p A ∈ p`. -/
@[to_additive betaAddStar_mem_of_add_self
  /-- For an additive idempotent ultrafilter `p + p = p` and any `A ∈ p`, `betaAddStar p A ∈ p`. -/]
theorem betaStar_mem_of_isIdempotentElem {S : Type*} [Mul S] {p : Ultrafilter S} {A : Set S}
    (hp : p * p = p) (hA : A ∈ p) : betaStar p A ∈ p := by
  have hpp : {x : S | {y : S | x * y ∈ A} ∈ p} ∈ p := by
    change ∀ᶠ x in (p : Filter S), ∀ᶠ y in (p : Filter S), x * y ∈ A
    rw [← Ultrafilter.eventually_mul, hp]; exact hA
  exact Filter.inter_mem hA hpp

/-- **Hindman--Strauss Lemma 4.14**: for an idempotent ultrafilter `p * p = p` on a semigroup `S`
and `x ∈ betaStar p A`, we have `Set.leftPreimageSet x (betaStar p A) ∈ p`. -/
@[to_additive leftAddPreimageSet_betaAddStar_mem
  /-- **Hindman--Strauss Lemma 4.14 (additive form)**: for an additive idempotent ultrafilter
  `p + p = p` on an additive semigroup `S` and `x ∈ betaAddStar p A`, we have
  `Set.leftAddPreimageSet x (betaAddStar p A) ∈ p`. -/]
theorem leftPreimageSet_betaStar_mem {S : Type*} [Semigroup S] {p : Ultrafilter S} {A : Set S}
    (hp : p * p = p) {x : S} (hx : x ∈ betaStar p A) :
    Set.leftPreimageSet x (betaStar p A) ∈ p := by
  have hxleft : Set.leftPreimageSet x A ∈ p := (mem_betaStar_iff_leftPreimageSet.mp hx).2
  have hpp : {y : S | Set.leftPreimageSet y (Set.leftPreimageSet x A) ∈ p} ∈ p :=
    mem_mul_iff_leftPreimageSet.mp (hp.symm ▸ hxleft)
  refine Filter.mem_of_superset (Filter.inter_mem hxleft hpp) fun y hy ↦ ?_
  rw [Set.mem_leftPreimageSet_iff, mem_betaStar_iff_leftPreimageSet]
  refine ⟨Set.mem_leftPreimageSet_iff.mp hy.1, ?_⟩
  have heq : Set.leftPreimageSet (x * y) A = Set.leftPreimageSet y (Set.leftPreimageSet x A) := by
    ext z; simp only [Set.mem_leftPreimageSet_iff, mul_assoc]
  exact heq ▸ hy.2

end BetaStar

/-! ### 6. Stone--Čech Remainder Ideal, Ideal Lifting, and Injective Homomorphism Kernel Bridge -/

section RemainderAndBridge

open scoped PaperLib.UltrafilterSemigroup

/-- The *Stone--Čech remainder* `β S* = (Set.range pure)ᶜ` of nonprincipal ultrafilters on `S`. -/
def remainderSet (S : Type*) : Set (Ultrafilter S) := (Set.range (pure : S → Ultrafilter S))ᶜ

theorem remainderSet_def (S : Type*) :
    remainderSet S = (Set.range (pure : S → Ultrafilter S))ᶜ := by rfl

@[grind =]
theorem mem_remainderSet_iff {S : Type*} {p : Ultrafilter S} :
    p ∈ remainderSet S ↔ ∀ s : S, p ≠ pure s := by
  simp [remainderSet_def, Set.mem_range, eq_comm]

/-- An ultrafilter `p` lies in `remainderSet S` if and only if no finite subset of `S` belongs
to `p`. -/
theorem mem_remainderSet_iff_not_mem_of_finite {S : Type*} {p : Ultrafilter S} :
    p ∈ remainderSet S ↔ ∀ A : Set S, A.Finite → A ∉ p := by
  refine ⟨fun hp A hAfin hAp ↦ ?_, fun h ↦ mem_remainderSet_iff.mpr fun s hs ↦ ?_⟩
  · obtain ⟨s, _, hsp⟩ := Ultrafilter.eq_pure_of_finite_mem hAfin hAp
    exact mem_remainderSet_iff.mp hp s hsp
  · exact h {s} (Set.finite_singleton s) (hs ▸ Ultrafilter.mem_pure.mpr rfl)

/-- The Stone--Čech remainder `remainderSet S` is closed in `Ultrafilter S`. -/
theorem isClosed_remainderSet (S : Type*) : IsClosed (remainderSet S) := by
  have hrng : Set.range (pure : S → Ultrafilter S) = ⋃ s : S, {p : Ultrafilter S | {s} ∈ p} := by
    ext p; simp only [Set.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs ▸ Ultrafilter.mem_pure.mpr rfl⟩,
      fun ⟨s, hs⟩ ↦ ⟨s, (Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr hs)).symm⟩⟩
  rw [remainderSet_def, hrng, isClosed_compl_iff]
  exact isOpen_iUnion fun s ↦ ultrafilter_isOpen_basic {s}

/-- For any infinite type `S`, `Filter.hyperfilter S` belongs to `remainderSet S`. -/
theorem hyperfilter_mem_remainderSet (S : Type*) [Infinite S] :
    Filter.hyperfilter S ∈ remainderSet S :=
  mem_remainderSet_iff_not_mem_of_finite.mpr fun _ hA ↦ hA.notMem_hyperfilter

/-- For any infinite type `S`, `remainderSet S` is nonempty. -/
theorem remainderSet_nonempty (S : Type*) [Infinite S] : (remainderSet S).Nonempty :=
  ⟨Filter.hyperfilter S, hyperfilter_mem_remainderSet S⟩

/-- On any finite type `S`, `remainderSet S` is empty. -/
theorem remainderSet_eq_empty_of_finite (S : Type*) [Finite S] : remainderSet S = ∅ := by
  ext p; simp only [mem_remainderSet_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
  exact Ultrafilter.eq_pure_of_finite p

private lemma leftPreimageSet_singleton_notMem_of_mem_remainder {S : Type*} [Semigroup S]
    (hleft : ∀ s b : S, ({t : S | s * t = b}).Finite) {u : Ultrafilter S}
    (hu : u ∈ remainderSet S) (b : S) : {s : S | Set.leftPreimageSet s {b} ∈ u} = ∅ := by
  ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have hfin : (Set.leftPreimageSet s {b}).Finite := by
    change ({t : S | s * t = b}).Finite; exact hleft s b
  exact mem_remainderSet_iff_not_mem_of_finite.mp hu _ hfin

/-- Whenever every left fiber `{t | s * t = b}` and right fiber `{t | t * s = b}` in a semigroup
`S` is finite, `remainderSet S` is a two-sided ideal of `Ultrafilter S`. -/
theorem isTwoSidedIdeal_remainderSet {S : Type*} [Semigroup S]
    (hleft : ∀ s b : S, ({t : S | s * t = b}).Finite)
    (hright : ∀ s b : S, ({t : S | t * s = b}).Finite) :
    Semigroup.IsTwoSidedIdeal (remainderSet S) := by
  refine ⟨fun p q hq ↦ mem_remainderSet_iff.mpr fun b hmul ↦ ?_,
      fun q p hq ↦ mem_remainderSet_iff.mpr fun b hmul ↦ ?_⟩
  · have hb : {b} ∈ p * q := hmul ▸ Ultrafilter.mem_pure.mpr rfl
    rw [mem_mul_iff_leftPreimageSet,
      leftPreimageSet_singleton_notMem_of_mem_remainder hleft hq] at hb
    exact Ultrafilter.empty_notMem hb
  · have hb : {b} ∈ q * p := hmul ▸ Ultrafilter.mem_pure.mpr rfl
    rw [mem_mul_iff_leftPreimageSet] at hb
    by_cases hp : p ∈ remainderSet S
    · rw [leftPreimageSet_singleton_notMem_of_mem_remainder hleft hp] at hb
      exact Ultrafilter.empty_notMem hb
    · rw [mem_remainderSet_iff] at hp; push Not at hp
      rcases hp with ⟨t, rfl⟩
      have heq : {s : S | Set.leftPreimageSet s {b} ∈ (pure t : Ultrafilter S)} =
          {s : S | s * t = b} := by ext s; simp
      rw [heq] at hb
      exact mem_remainderSet_iff_not_mem_of_finite.mp hq _ (hright t b) hb

/-- On any left- and right-cancellative semigroup `S`, `remainderSet S` is a two-sided ideal of
`Ultrafilter S`. -/
theorem isTwoSidedIdeal_remainderSet_of_isCancelMul {S : Type*} [Semigroup S]
    [IsLeftCancelMul S] [IsRightCancelMul S] : Semigroup.IsTwoSidedIdeal (remainderSet S) :=
  isTwoSidedIdeal_remainderSet
    (fun _ _ ↦ Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ mul_left_cancel (h₁.trans h₂.symm))
    (fun _ _ ↦ Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ mul_right_cancel (h₁.trans h₂.symm))

/-- On any infinite weakly left- and right-cancellative semigroup `S`, the minimal kernel
`Semigroup.minimalIdeal (Ultrafilter S)` is contained in `remainderSet S`. -/
theorem minimalIdeal_subset_remainderSet {S : Type*} [Semigroup S] [Infinite S]
    (hleft : ∀ s b : S, ({t : S | s * t = b}).Finite)
    (hright : ∀ s b : S, ({t : S | t * s = b}).Finite) :
    Semigroup.minimalIdeal (Ultrafilter S) ⊆ remainderSet S :=
  Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal (isTwoSidedIdeal_remainderSet hleft hright)
    (remainderSet_nonempty S)

/-- On any infinite left- and right-cancellative semigroup `S`, the minimal kernel
`Semigroup.minimalIdeal (Ultrafilter S)` is contained in `remainderSet S`. -/
theorem minimalIdeal_subset_remainderSet_of_isCancelMul {S : Type*} [Semigroup S] [Infinite S]
    [IsLeftCancelMul S] [IsRightCancelMul S] :
    Semigroup.minimalIdeal (Ultrafilter S) ⊆ remainderSet S :=
  Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal isTwoSidedIdeal_remainderSet_of_isCancelMul
    (remainderSet_nonempty S)

private lemma preimage_multiplicativeHomeomorph_remainderSet (S : Type*) :
    multiplicativeHomeomorph S ⁻¹' remainderSet (Multiplicative S) = remainderSet S := by
  ext p; simp only [Set.mem_preimage, mem_remainderSet_iff]
  refine ⟨fun h s hs ↦ h (Multiplicative.ofAdd s) (by rw [hs, multiplicativeHomeomorph_pure]),
    fun h y hy ↦ h y.toAdd ((multiplicativeHomeomorph S).injective (by simpa using hy))⟩

/-- Additive version of `Ultrafilter.isTwoSidedIdeal_remainderSet`: whenever every left and right
additive fiber in `S` is finite, `remainderSet S` is an additive two-sided ideal of
`Ultrafilter S`. -/
theorem isAddTwoSidedIdeal_remainderSet {S : Type*} [AddSemigroup S]
    (hleft : ∀ s b : S, ({t : S | s + t = b}).Finite)
    (hright : ∀ s b : S, ({t : S | t + s = b}).Finite) :
    AddSemigroup.IsTwoSidedIdeal (remainderSet S) := by
  rw [← preimage_multiplicativeHomeomorph_remainderSet,
    isTwoSidedIdeal_preimage_multiplicativeHomeomorph_iff]
  exact isTwoSidedIdeal_remainderSet
    (fun s b ↦ ((hleft s.toAdd b.toAdd).preimage Multiplicative.toAdd.injective.injOn).subset
      fun t ht ↦ by simpa [Multiplicative.ext_iff] using ht)
    (fun s b ↦ ((hright s.toAdd b.toAdd).preimage Multiplicative.toAdd.injective.injOn).subset
      fun t ht ↦ by simpa [Multiplicative.ext_iff] using ht)

/-- On any left- and right-cancellative additive semigroup `S`, `remainderSet S` is an additive
two-sided ideal of `Ultrafilter S`. -/
theorem isAddTwoSidedIdeal_remainderSet_of_isCancelAdd {S : Type*} [AddSemigroup S]
    [IsLeftCancelAdd S] [IsRightCancelAdd S] : AddSemigroup.IsTwoSidedIdeal (remainderSet S) :=
  isAddTwoSidedIdeal_remainderSet
    (fun _ _ ↦ Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ add_left_cancel (h₁.trans h₂.symm))
    (fun _ _ ↦ Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ add_right_cancel (h₁.trans h₂.symm))

/-- On any infinite weakly left- and right-cancellative additive semigroup `S`,
`AddSemigroup.minimalIdeal (Ultrafilter S)` is contained in `remainderSet S`. -/
theorem addMinimalIdeal_subset_remainderSet {S : Type*} [AddSemigroup S] [Infinite S]
    (hleft : ∀ s b : S, ({t : S | s + t = b}).Finite)
    (hright : ∀ s b : S, ({t : S | t + s = b}).Finite) :
    AddSemigroup.minimalIdeal (Ultrafilter S) ⊆ remainderSet S :=
  AddSemigroup.minimalIdeal_subset_of_isTwoSidedIdeal
    (isAddTwoSidedIdeal_remainderSet hleft hright) (remainderSet_nonempty S)

/-- On any infinite left- and right-cancellative additive semigroup `S`,
`AddSemigroup.minimalIdeal (Ultrafilter S)` is contained in `remainderSet S`. -/
theorem addMinimalIdeal_subset_remainderSet_of_isCancelAdd {S : Type*} [AddSemigroup S] [Infinite S]
    [IsLeftCancelAdd S] [IsRightCancelAdd S] :
    AddSemigroup.minimalIdeal (Ultrafilter S) ⊆ remainderSet S :=
  AddSemigroup.minimalIdeal_subset_of_isTwoSidedIdeal
    isAddTwoSidedIdeal_remainderSet_of_isCancelAdd (remainderSet_nonempty S)

/-! #### Clopen Ideal Lifting and Injective Homomorphism Kernel Bridge -/

private lemma map_injective_of_injective_aux {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (Ultrafilter.map f) := by
  intro q₁ q₂ hq; ext A
  have h1 : A ∈ q₁ ↔ f '' A ∈ q₁.map f := by
    rw [Ultrafilter.mem_map, Set.preimage_image_eq A hf]
  have h2 : A ∈ q₂ ↔ f '' A ∈ q₂.map f := by
    rw [Ultrafilter.mem_map, Set.preimage_image_eq A hf]
  rw [h1, h2, hq]

private lemma range_map_eq_mem_range_aux {α β : Type*} (f : α → β) :
    Set.range (Ultrafilter.map f) = {p : Ultrafilter β | Set.range f ∈ p} := by
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ Ultrafilter.mem_map.mpr
      (Filter.mem_of_superset Filter.univ_mem fun a _ ↦ ⟨a, rfl⟩), fun hrange ↦ ?_⟩
  have hne : (Filter.comap f (p : Filter β)).NeBot := Filter.comap_neBot_iff.mpr fun t ht ↦ by
    obtain ⟨_, hy, a, rfl⟩ := p.nonempty_of_mem (Filter.inter_mem ht hrange)
    exact ⟨a, hy⟩
  exact ⟨Ultrafilter.of (Filter.comap f (p : Filter β)),
    Ultrafilter.eq_of_le ((Filter.map_mono (Ultrafilter.of_le _)).trans Filter.map_comap_le)⟩

/-- Every two-sided ideal `I ⊆ S` of a semigroup `S` lifts to the clopen two-sided ideal
`{p : Ultrafilter S | I ∈ p}` of `Ultrafilter S`. -/
theorem isTwoSidedIdeal_mem_of_isTwoSidedIdeal {S : Type*} [Semigroup S] {I : Set S}
    (hI : Semigroup.IsTwoSidedIdeal I) :
    Semigroup.IsTwoSidedIdeal {p : Ultrafilter S | I ∈ p} := by
  refine ⟨fun s p hp ↦ ?_, fun p s hp ↦ ?_⟩
  · change I ∈ s * p; rw [mem_mul_iff_leftPreimageSet]
    exact Filter.mem_of_superset Filter.univ_mem fun t _ ↦
      Filter.mem_of_superset hp fun a ha ↦ hI.1 t a ha
  · change I ∈ p * s; rw [mem_mul_iff_leftPreimageSet]
    refine Filter.mem_of_superset hp fun t ht ↦ ?_
    have huniv : Set.leftPreimageSet t I = Set.univ := by
      ext u; simp only [Set.mem_leftPreimageSet_iff, Set.mem_univ, iff_true]; exact hI.2 t u ht
    rw [Set.mem_ofPred_eq, huniv]; exact Filter.univ_mem

/-- If `I ⊆ S` is a nonempty two-sided ideal of a semigroup `S`, then every ultrafilter in
`Semigroup.minimalIdeal (Ultrafilter S)` contains `I`. -/
theorem minimalIdeal_subset_mem_of_isTwoSidedIdeal {S : Type*} [Semigroup S] {I : Set S}
    (hI : Semigroup.IsTwoSidedIdeal I) (hIne : I.Nonempty) :
    Semigroup.minimalIdeal (Ultrafilter S) ⊆ {p : Ultrafilter S | I ∈ p} := by
  obtain ⟨a, ha⟩ := hIne
  exact Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal
    (isTwoSidedIdeal_mem_of_isTwoSidedIdeal hI) ⟨pure a, Ultrafilter.mem_pure.mpr ha⟩

/-- Every additive two-sided ideal `I ⊆ S` of an additive semigroup `S` lifts to the clopen
additive two-sided ideal `{p : Ultrafilter S | I ∈ p}` of `Ultrafilter S`. -/
theorem isAddTwoSidedIdeal_mem_of_isTwoSidedIdeal {S : Type*} [AddSemigroup S] {I : Set S}
    (hI : AddSemigroup.IsTwoSidedIdeal I) :
    AddSemigroup.IsTwoSidedIdeal {p : Ultrafilter S | I ∈ p} := by
  refine ⟨fun s p hp ↦ ?_, fun p s hp ↦ ?_⟩
  · change I ∈ s + p; rw [mem_add_iff_leftAddPreimageSet]
    exact Filter.mem_of_superset Filter.univ_mem fun t _ ↦
      Filter.mem_of_superset hp fun a ha ↦ hI.1 t a ha
  · change I ∈ p + s; rw [mem_add_iff_leftAddPreimageSet]
    refine Filter.mem_of_superset hp fun t ht ↦ ?_
    have huniv : Set.leftAddPreimageSet t I = Set.univ := by
      ext u; simp only [Set.mem_leftAddPreimageSet_iff, Set.mem_univ, iff_true]; exact hI.2 t u ht
    rw [Set.mem_ofPred_eq, huniv]; exact Filter.univ_mem

/-- If `I ⊆ S` is a nonempty additive two-sided ideal of an additive semigroup `S`, then every
ultrafilter in `AddSemigroup.minimalIdeal (Ultrafilter S)` contains `I`. -/
theorem addMinimalIdeal_subset_mem_of_isTwoSidedIdeal {S : Type*} [AddSemigroup S] {I : Set S}
    (hI : AddSemigroup.IsTwoSidedIdeal I) (hIne : I.Nonempty) :
    AddSemigroup.minimalIdeal (Ultrafilter S) ⊆ {p : Ultrafilter S | I ∈ p} := by
  obtain ⟨a, ha⟩ := hIne
  exact AddSemigroup.minimalIdeal_subset_of_isTwoSidedIdeal
    (isAddTwoSidedIdeal_mem_of_isTwoSidedIdeal hI) ⟨pure a, Ultrafilter.mem_pure.mpr ha⟩

/-- **Minimal-kernel bridge for injective semigroup homomorphisms (Hindman--Strauss Theorem 1.65)**:
if `f : S →ₙ* T` is injective and `Set.range (Ultrafilter.map f)` meets
`Semigroup.minimalIdeal (Ultrafilter T)`, then `q ∈ K(β S) ↔ q.map f ∈ K(β T)`. -/
theorem map_mem_minimalIdeal_iff_of_injective {S T : Type*} [Semigroup S] [Semigroup T]
    {f : S →ₙ* T} (hf : Function.Injective f)
    (hne : (Set.range (Ultrafilter.map f) ∩ Semigroup.minimalIdeal (Ultrafilter T)).Nonempty)
    {q : Ultrafilter S} :
    q ∈ Semigroup.minimalIdeal (Ultrafilter S) ↔
      q.map f ∈ Semigroup.minimalIdeal (Ultrafilter T) := by
  constructor
  · intro hq
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀K⟩ := hne
    have hI : Semigroup.IsTwoSidedIdeal
        (Ultrafilter.map f ⁻¹' Semigroup.minimalIdeal (Ultrafilter T)) :=
      ⟨fun s x hx ↦ by
          change (s * x).map f ∈ Semigroup.minimalIdeal (Ultrafilter T)
          rw [map_mul_of_mulHom f]
          exact Semigroup.isTwoSidedIdeal_minimalIdeal.1 (s.map f) (x.map f) hx,
       fun x s hx ↦ by
          change (x * s).map f ∈ Semigroup.minimalIdeal (Ultrafilter T)
          rw [map_mul_of_mulHom f]
          exact Semigroup.isTwoSidedIdeal_minimalIdeal.2 (x.map f) (s.map f) hx⟩
    exact Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal hI ⟨q₀, hq₀K⟩ hq
  · intro hqf
    have _ : Nonempty S := ⟨(q.nonempty_of_mem Filter.univ_mem).some⟩
    obtain ⟨L₀, hL₀sub, hL₀min⟩ := Semigroup.exists_isMinimalLeftIdeal_subset
      (Semigroup.isLeftIdeal_principalLeftIdeal q)
    obtain ⟨e, heL₀, he_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hL₀min
    have hqeK : q * e ∈ Semigroup.minimalIdeal (Ultrafilter S) :=
      Semigroup.isTwoSidedIdeal_minimalIdeal.1 q e (hL₀min.subset_minimalIdeal heL₀)
    obtain ⟨t, ht⟩ := Semigroup.mem_principalLeftIdeal_iff.mp (hL₀sub heL₀)
    have hef_prin : e.map f ∈ Semigroup.principalLeftIdeal (q.map f) :=
      Semigroup.mem_principalLeftIdeal_iff.mpr
        ⟨t.map f, by rw [← map_mul_of_mulHom f, ht]⟩
    obtain ⟨L_T, hLTmin, hqfLT⟩ := Semigroup.mem_minimalIdeal_iff.mp hqf
    have hefLT : e.map f ∈ L_T := (hLTmin.principalLeftIdeal_eq_of_mem hqfLT) ▸ hef_prin
    have hef_idem : IsIdempotentElem (e.map f) := by
      rw [isIdempotentElem_iff, ← map_mul_of_mulHom f, he_idem.eq]
    have hmul : (q * e).map f = q.map f := by
      rw [map_mul_of_mulHom f]
      exact Semigroup.mul_eq_self_of_mem_isMinimalLeftIdeal_of_isIdempotentElem
        hLTmin hqfLT hefLT hef_idem
    exact (map_injective_of_injective_aux hf hmul) ▸ hqeK

/-- **Minimal-idempotent bridge for injective semigroup homomorphisms**: under the hypotheses of
`Ultrafilter.map_mem_minimalIdeal_iff_of_injective`, `q` is a minimal idempotent of `Ultrafilter S`
if and only if `q.map f` is a minimal idempotent of `Ultrafilter T`. -/
theorem isMinimalIdempotentElem_map_iff_of_injective {S T : Type*} [Semigroup S] [Semigroup T]
    {f : S →ₙ* T} (hf : Function.Injective f)
    (hne : (Set.range (Ultrafilter.map f) ∩ Semigroup.minimalIdeal (Ultrafilter T)).Nonempty)
    {q : Ultrafilter S} :
    Semigroup.IsMinimalIdempotentElem q ↔ Semigroup.IsMinimalIdempotentElem (q.map f) := by
  have _ : Nonempty S := ⟨(q.nonempty_of_mem Filter.univ_mem).some⟩
  have _ : Nonempty T := ⟨f (Classical.arbitrary S)⟩
  rw [Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal,
    Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal,
    map_mem_minimalIdeal_iff_of_injective hf hne, isIdempotentElem_iff, isIdempotentElem_iff,
    ← map_mul_of_mulHom f, (map_injective_of_injective_aux hf).eq_iff]

/-- If `f : S →ₙ* T` is a semigroup homomorphism from a nonempty semigroup `S` whose range is a
two-sided ideal of `T`, then `Semigroup.minimalIdeal (Ultrafilter T)` is contained in
`Set.range (Ultrafilter.map f)`. -/
theorem minimalIdeal_subset_range_map_of_isTwoSidedIdeal {S T : Type*} [Nonempty S]
    [Semigroup S] [Semigroup T] {f : S →ₙ* T} (hI : Semigroup.IsTwoSidedIdeal (Set.range f)) :
    Semigroup.minimalIdeal (Ultrafilter T) ⊆ Set.range (Ultrafilter.map f) := by
  rw [range_map_eq_mem_range_aux]
  exact minimalIdeal_subset_mem_of_isTwoSidedIdeal hI (Set.range_nonempty f)

/-- Specialization of `Ultrafilter.map_mem_minimalIdeal_iff_of_injective` when `Set.range f` is a
two-sided ideal of `T`. -/
theorem map_mem_minimalIdeal_iff_of_isTwoSidedIdeal_range {S T : Type*} [Semigroup S] [Semigroup T]
    {f : S →ₙ* T} (hf : Function.Injective f) (hI : Semigroup.IsTwoSidedIdeal (Set.range f))
    {q : Ultrafilter S} :
    q ∈ Semigroup.minimalIdeal (Ultrafilter S) ↔
      q.map f ∈ Semigroup.minimalIdeal (Ultrafilter T) := by
  have _ : Nonempty S := ⟨(q.nonempty_of_mem Filter.univ_mem).some⟩
  have _ : Nonempty T := ⟨f (Classical.arbitrary S)⟩
  obtain ⟨p₀, hp₀⟩ := Semigroup.minimalIdeal_nonempty (S := Ultrafilter T)
  exact map_mem_minimalIdeal_iff_of_injective hf
    ⟨p₀, minimalIdeal_subset_range_map_of_isTwoSidedIdeal hI hp₀, hp₀⟩

/-- Specialization of `Ultrafilter.isMinimalIdempotentElem_map_iff_of_injective` when `Set.range f`
is a two-sided ideal of `T`. -/
theorem isMinimalIdempotentElem_map_iff_of_isTwoSidedIdeal_range {S T : Type*} [Semigroup S]
    [Semigroup T] {f : S →ₙ* T} (hf : Function.Injective f)
    (hI : Semigroup.IsTwoSidedIdeal (Set.range f)) {q : Ultrafilter S} :
    Semigroup.IsMinimalIdempotentElem q ↔ Semigroup.IsMinimalIdempotentElem (q.map f) := by
  have _ : Nonempty S := ⟨(q.nonempty_of_mem Filter.univ_mem).some⟩
  have _ : Nonempty T := ⟨f (Classical.arbitrary S)⟩
  obtain ⟨p₀, hp₀⟩ := Semigroup.minimalIdeal_nonempty (S := Ultrafilter T)
  exact isMinimalIdempotentElem_map_iff_of_injective hf
    ⟨p₀, minimalIdeal_subset_range_map_of_isTwoSidedIdeal hI hp₀, hp₀⟩

private def mulHomOfAddHom {S T : Type*} [AddSemigroup S] [AddSemigroup T] (f : S →ₙ+ T) :
    Multiplicative S →ₙ* Multiplicative T where
  toFun x := Multiplicative.ofAdd (f x.toAdd)
  map_mul' x y := by
    change Multiplicative.ofAdd (f (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd (f x.toAdd) * Multiplicative.ofAdd (f y.toAdd)
    rw [map_add, ofAdd_add]

private lemma map_mulHomOfAddHom_multiplicativeHomeomorph {S T : Type*} [AddSemigroup S]
    [AddSemigroup T] (f : S →ₙ+ T) (q : Ultrafilter S) :
    (multiplicativeHomeomorph S q).map (mulHomOfAddHom f) =
      multiplicativeHomeomorph T (q.map f) := by
  simp only [multiplicativeHomeomorph_apply, Ultrafilter.map_map]
  rfl

/-- Additive minimal-kernel bridge for injective additive semigroup homomorphisms. -/
theorem map_mem_addMinimalIdeal_iff_of_injective {S T : Type*} [AddSemigroup S] [AddSemigroup T]
    {f : S →ₙ+ T} (hf : Function.Injective f)
    (hne : (Set.range (Ultrafilter.map f) ∩ AddSemigroup.minimalIdeal (Ultrafilter T)).Nonempty)
    {q : Ultrafilter S} :
    q ∈ AddSemigroup.minimalIdeal (Ultrafilter S) ↔
      q.map f ∈ AddSemigroup.minimalIdeal (Ultrafilter T) := by
  have hf' : Function.Injective (mulHomOfAddHom f) := fun x y hxy ↦
    Multiplicative.toAdd.injective (hf (Multiplicative.ofAdd.injective hxy))
  have hne' : (Set.range (Ultrafilter.map (mulHomOfAddHom f)) ∩
      Semigroup.minimalIdeal (Ultrafilter (Multiplicative T))).Nonempty := by
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀K⟩ := hne
    refine ⟨multiplicativeHomeomorph T (q₀.map f),
      ⟨multiplicativeHomeomorph S q₀, map_mulHomOfAddHom_multiplicativeHomeomorph f q₀⟩,
      mem_minimalIdeal_multiplicativeHomeomorph_iff.mp hq₀K⟩
  rw [mem_minimalIdeal_multiplicativeHomeomorph_iff,
    mem_minimalIdeal_multiplicativeHomeomorph_iff,
    ← map_mulHomOfAddHom_multiplicativeHomeomorph]
  exact map_mem_minimalIdeal_iff_of_injective hf' hne'

/-- Additive minimal-idempotent bridge for injective additive semigroup homomorphisms. -/
theorem isAddMinimalIdempotentElem_map_iff_of_injective {S T : Type*} [AddSemigroup S]
    [AddSemigroup T] {f : S →ₙ+ T} (hf : Function.Injective f)
    (hne : (Set.range (Ultrafilter.map f) ∩ AddSemigroup.minimalIdeal (Ultrafilter T)).Nonempty)
    {q : Ultrafilter S} :
    AddSemigroup.IsMinimalIdempotentElem q ↔ AddSemigroup.IsMinimalIdempotentElem (q.map f) := by
  have _ : Nonempty S := ⟨(q.nonempty_of_mem Filter.univ_mem).some⟩
  have _ : Nonempty T := ⟨f (Classical.arbitrary S)⟩
  rw [AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal,
    AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal,
    map_mem_addMinimalIdeal_iff_of_injective hf hne,
    ← map_add_of_addHom f, (map_injective_of_injective_aux hf).eq_iff]

/-- If `f : S →ₙ+ T` is an additive semigroup homomorphism from a nonempty additive semigroup `S`
whose range is an additive two-sided ideal of `T`, then
`AddSemigroup.minimalIdeal (Ultrafilter T) ⊆ Set.range (Ultrafilter.map f)`. -/
theorem addMinimalIdeal_subset_range_map_of_isTwoSidedIdeal {S T : Type*} [Nonempty S]
    [AddSemigroup S] [AddSemigroup T] {f : S →ₙ+ T}
    (hI : AddSemigroup.IsTwoSidedIdeal (Set.range f)) :
    AddSemigroup.minimalIdeal (Ultrafilter T) ⊆ Set.range (Ultrafilter.map f) := by
  rw [range_map_eq_mem_range_aux]
  exact addMinimalIdeal_subset_mem_of_isTwoSidedIdeal hI (Set.range_nonempty f)

/-- Specialization of `Ultrafilter.map_mem_addMinimalIdeal_iff_of_injective` when `Set.range f` is
an additive two-sided ideal of `T`. -/
theorem map_mem_addMinimalIdeal_iff_of_isTwoSidedIdeal_range {S T : Type*} [AddSemigroup S]
    [AddSemigroup T] {f : S →ₙ+ T} (hf : Function.Injective f)
    (hI : AddSemigroup.IsTwoSidedIdeal (Set.range f)) {q : Ultrafilter S} :
    q ∈ AddSemigroup.minimalIdeal (Ultrafilter S) ↔
      q.map f ∈ AddSemigroup.minimalIdeal (Ultrafilter T) := by
  have _ : Nonempty S := ⟨(q.nonempty_of_mem Filter.univ_mem).some⟩
  have _ : Nonempty T := ⟨f (Classical.arbitrary S)⟩
  obtain ⟨p₀, hp₀⟩ := AddSemigroup.minimalIdeal_nonempty (S := Ultrafilter T)
  exact map_mem_addMinimalIdeal_iff_of_injective hf
    ⟨p₀, addMinimalIdeal_subset_range_map_of_isTwoSidedIdeal hI hp₀, hp₀⟩

/-- Specialization of `Ultrafilter.isAddMinimalIdempotentElem_map_iff_of_injective` when
`Set.range f` is an additive two-sided ideal of `T`. -/
theorem isAddMinimalIdempotentElem_map_iff_of_isTwoSidedIdeal_range {S T : Type*} [AddSemigroup S]
    [AddSemigroup T] {f : S →ₙ+ T} (hf : Function.Injective f)
    (hI : AddSemigroup.IsTwoSidedIdeal (Set.range f)) {q : Ultrafilter S} :
    AddSemigroup.IsMinimalIdempotentElem q ↔ AddSemigroup.IsMinimalIdempotentElem (q.map f) := by
  have _ : Nonempty S := ⟨(q.nonempty_of_mem Filter.univ_mem).some⟩
  have _ : Nonempty T := ⟨f (Classical.arbitrary S)⟩
  obtain ⟨p₀, hp₀⟩ := AddSemigroup.minimalIdeal_nonempty (S := Ultrafilter T)
  exact isAddMinimalIdempotentElem_map_iff_of_injective hf
    ⟨p₀, addMinimalIdeal_subset_range_map_of_isTwoSidedIdeal hI hp₀, hp₀⟩

end RemainderAndBridge

end Ultrafilter
