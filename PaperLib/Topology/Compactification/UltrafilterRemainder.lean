/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.SetTheory.Cardinal.IdealSaturation
public import PaperLib.Topology.Compactification.StoneCechChar

import Mathlib.Data.Nat.Pairing
import PaperLib.Topology.Connected.UltrafilterTree

/-!
# Free Ultrafilter Remainders, Quotients by Finite Subsets, and Separable Compact Images

This module connects the remainder `{U : Ultrafilter α // U.IsFree}` ($\alpha^*$) of a discrete
space $\alpha$ with the Boolean algebra quotient $\mathcal{P}(\alpha)/\mathit{fin}$
(`(Order.Ideal.finiteIdeal α).BooleanQuotient`) and Stone duality, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Free ultrafilters and compactification remainders**: characterization of `Ultrafilter.IsFree`
   as the complement of `Set.range pure`, closedness and compactness of
   `{U : Ultrafilter α | U.IsFree}`, and the canonical remainder homeomorphism
   `(Set.range stoneCechUnit)ᶜ ≃ₜ {U : Ultrafilter α // U.IsFree}` for any discrete space `α`.
2. **Clopen and Stone duality for $\mathcal{P}(\alpha)/\mathit{fin}$**: the canonical order
   isomorphism `Order.Ideal.finiteQuotientOrderIsoClopens : (Order.Ideal.finiteIdeal
   α).BooleanQuotient ≃o TopologicalSpace.Clopens {U : Ultrafilter α // U.IsFree}` and the Stone
   spectrum homeomorphism `TopologicalSpace.stoneSpectrumFiniteQuotientHomeomorph : StoneSpectrum
   (Order.Ideal.finiteIdeal α).BooleanQuotient ≃ₜ {U : Ultrafilter α // U.IsFree}`.
3. **Continuous surjections from $\mathbb{N}^*$ onto separable compact Hausdorff spaces**: every
   nonempty separable compact Hausdorff space $K$ is a continuous image of
   `{U : Ultrafilter ℕ // U.IsFree}`, giving an injective `BoundedLatticeHom` from `Clopens K`
   into $\mathcal{P}(\mathbb{N})/\mathit{fin}$; together with the contravariant Stone-duality bridge
   between continuous surjections `C(X, Y)` and injective
   `BoundedLatticeHom (Clopens Y) (Clopens X)` for compact Hausdorff totally disconnected spaces.
4. **Domain-authentic witnesses**: nontriviality on `ℕ` versus emptiness/subsingleton collapse on
   `Fin 2`, positive separable compact surjection onto `Bool`, and essentiality of `[Nonempty K]`
   witnessed on `Empty`.

## Main definitions

* `TopologicalSpace.stoneCechRemainderHomeomorphFreeUltrafilter`: canonical homeomorphism between
  the Stone--Čech remainder `(Set.range stoneCechUnit)ᶜ` of a discrete space `α` and
  `{U : Ultrafilter α // U.IsFree}`.
* `Order.Ideal.finiteQuotientBasicClopen`: basic clopen realization sending `[s]` in
  $\mathcal{P}(\alpha)/\mathit{fin}$ to `{U : {U : Ultrafilter α // U.IsFree} | s ∈ U.1}`.
* `Order.Ideal.finiteQuotientOrderIsoClopens`: canonical order isomorphism between
  `(Order.Ideal.finiteIdeal α).BooleanQuotient` and
  `TopologicalSpace.Clopens {U : Ultrafilter α // U.IsFree}`.
* `TopologicalSpace.stoneSpectrumFiniteQuotientHomeomorph`: Stone duality homeomorphism
  `StoneSpectrum (Order.Ideal.finiteIdeal α).BooleanQuotient ≃ₜ {U : Ultrafilter α // U.IsFree}`.

## Main results

* `Ultrafilter.setOf_isFree_eq_compactificationRemainder`, `Ultrafilter.isClosed_setOf_isFree`,
  `Ultrafilter.instCompactSpaceIsFreeSubtype`: remainder characterization, closedness, and
  compactness of `{U : Ultrafilter α // U.IsFree}`.
* `Order.Ideal.sdiff_mem_finiteIdeal_iff_forall_isFree`,
  `Order.Ideal.symmDiff_mem_finiteIdeal_iff_forall_isFree`,
  `Order.Ideal.finiteQuotientBasicClopen_bijective`,
  `Order.Ideal.mem_finiteQuotientOrderIsoClopens_symm_iff`,
  `Order.Ideal.nontrivial_finiteIdeal_booleanQuotient_iff_infinite`: duality between
  $\mathcal{P}(\alpha)/\mathit{fin}$ and `{U : Ultrafilter α // U.IsFree}`.
* `TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat`,
  `BooleanAlgebra.exists_injective_boundedLatticeHom_finiteQuotient`,
  `StoneSpectrum.exists_continuous_surjective_iff_exists_injective_boundedLatticeHom`: continuous
  images of $\mathbb{N}^*$, embeddings of clopen algebras into
  $\mathcal{P}(\mathbb{N})/\mathit{fin}$, and Stone duality for surjections and embeddings.
* `Ultrafilter.nonempty_isFree_nat`, `Order.Ideal.nontrivial_finiteIdeal_booleanQuotient_nat`,
  `Ultrafilter.isEmpty_isFree_fin_two`,
  `Order.Ideal.subsingleton_finiteIdeal_booleanQuotient_fin_two`,
  `TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat_bool`,
  `TopologicalSpace.not_exists_continuousMap_ultrafilterRemainder_nat_empty`: positive, negative,
  and hypothesis-sharpness witnesses.

## References

* E. Čech, *On Bicompact Spaces*, Ann. of Math. **38** (1937), 823–844,
  `doi:10.2307/1968839`.
* I. I. Parovičenko, *On a universal bicompactum of weight $\aleph$*, in: *Topology and Its
  Applications*, Birkhäuser, 1993, `doi:10.1007/978-3-0348-7524-0_8`.
* R. Sikorski, *Boolean Algebras*, 3rd ed., Springer-Verlag, Berlin, 1969,
  `doi:10.1007/978-3-642-85820-8`.
* M. H. Stone, *Applications of the theory of Boolean rings to general topology*, Trans. Amer.
  Math. Soc. **41** (1937), 375–481, `doi:10.1090/s0002-9947-1937-1501905-7`.
* R. C. Walker, *The Stone-Čech Compactification*, Springer-Verlag, Berlin, 1974,
  `doi:10.1007/978-3-642-61935-9`.
* Klaas Pieter Hart, *Many subalgebras of $\mathcal{P}(ω)/\mathit{fin}$*, arXiv:2303.08491
  (2023) (source licensed under CC BY 4.0).

## Tags

ultrafilter remainder, Stone-Cech compactification, Boolean quotient, Stone duality,
separable compact space
-/

public section

open Filter Set Topology
open scoped symmDiff

/-! ### 1. Free ultrafilters as the remainder of a discrete space -/

namespace Ultrafilter

section RemainderTopology

variable {α : Type*}

/-- The set `{U : Ultrafilter α | U.IsFree}` of free ultrafilters coincides with
`TopologicalSpace.compactificationRemainder (pure : α → Ultrafilter α)`. -/
theorem setOf_isFree_eq_compactificationRemainder (α : Type*) :
    {U : Ultrafilter α | U.IsFree} =
      TopologicalSpace.compactificationRemainder (pure : α → Ultrafilter α) := by
  ext U
  rw [Set.mem_ofPred_eq, TopologicalSpace.mem_compactificationRemainder_iff,
    ← isFree_iff_notMem_range_pure U]

/-- The set `{U : Ultrafilter α | U.IsFree}` of free ultrafilters is closed in `Ultrafilter α`. -/
theorem isClosed_setOf_isFree (α : Type*) : IsClosed {U : Ultrafilter α | U.IsFree} := by
  have heq : {U : Ultrafilter α | U.IsFree} =
      ⋂ a : α, {U : Ultrafilter α | ({a} : Set α)ᶜ ∈ U} := by
    ext U
    simp only [Set.mem_ofPred_eq, mem_iInter, Ultrafilter.compl_mem_iff_notMem]
    refine ⟨fun h a ↦ (isFree_iff_notMem_of_finite U).mp h {a} (finite_singleton a),
      fun h ↦ (isFree_iff_notMem_range_pure U).mpr ?_⟩
    rintro ⟨a, rfl⟩
    exact h a rfl
  rw [heq]
  exact isClosed_iInter fun a ↦ ultrafilter_isClosed_basic ({a}ᶜ)

/-- Compactness of the free-ultrafilter remainder `{U : Ultrafilter α // U.IsFree}`. -/
instance instCompactSpaceIsFreeSubtype (α : Type*) :
    CompactSpace {U : Ultrafilter α // U.IsFree} :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_isFree α).isCompact

end RemainderTopology

end Ultrafilter

namespace TopologicalSpace

section StoneCechRemainder

/-- Canonical homeomorphism between the Stone--Čech remainder `(Set.range stoneCechUnit)ᶜ` of a
discrete space `α` and the subspace `{U : Ultrafilter α // U.IsFree}` of free ultrafilters. -/
@[expose] noncomputable def stoneCechRemainderHomeomorphFreeUltrafilter (α : Type*)
    [TopologicalSpace α] [DiscreteTopology α] :
    compactificationRemainder (stoneCechUnit : α → StoneCech α) ≃ₜ
      {U : Ultrafilter α // U.IsFree} :=
  let e := (compactificationEquivStoneCechOfDiscrete (I := α)).symm
  let g := e.toHomeomorph
  have himg : g ⁻¹' {U : Ultrafilter α | U.IsFree} =
      compactificationRemainder (stoneCechUnit : α → StoneCech α) := by
    ext z
    simp only [mem_preimage, Set.mem_ofPred_eq, Ultrafilter.isFree_iff_notMem_range_pure,
      mem_compactificationRemainder_iff, g]
    constructor
    · rintro h ⟨x, rfl⟩
      exact h ⟨x, (e.apply_iota x).symm⟩
    · rintro h ⟨x, hx⟩
      apply h
      refine ⟨x, ?_⟩
      simpa [e.apply_iota] using congrArg e.toHomeomorph.symm hx
  have hmap : ∀ z ∈ compactificationRemainder (stoneCechUnit : α → StoneCech α),
      (g z).IsFree := fun _ hz ↦ (himg ▸ hz :)
  have hinv : ∀ U : {U : Ultrafilter α // U.IsFree},
      g.symm U.val ∈ compactificationRemainder (stoneCechUnit : α → StoneCech α) := fun U ↦ by
    rw [← himg, mem_preimage, g.apply_symm_apply]
    exact U.property
  { toFun := fun z ↦ ⟨g z.val, hmap z.val z.property⟩
    invFun := fun U ↦ ⟨g.symm U.val, hinv U⟩
    left_inv := fun z ↦ Subtype.ext (g.symm_apply_apply z.val)
    right_inv := fun U ↦ Subtype.ext (g.apply_symm_apply U.val)
    continuous_toFun := (g.continuous.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := (g.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }

/-- Underlying ultrafilter of `stoneCechRemainderHomeomorphFreeUltrafilter α z`. -/
@[simp, grind =]
theorem coe_stoneCechRemainderHomeomorphFreeUltrafilter (α : Type*)
    [TopologicalSpace α] [DiscreteTopology α]
    (z : compactificationRemainder (stoneCechUnit : α → StoneCech α)) :
    (stoneCechRemainderHomeomorphFreeUltrafilter α z : Ultrafilter α) =
      (compactificationEquivStoneCechOfDiscrete (I := α)).symm.toHomeomorph z.val := rfl

/-- Underlying `StoneCech` point of `(stoneCechRemainderHomeomorphFreeUltrafilter α).symm U`. -/
@[simp, grind =]
theorem coe_stoneCechRemainderHomeomorphFreeUltrafilter_symm (α : Type*)
    [TopologicalSpace α] [DiscreteTopology α] (U : {U : Ultrafilter α // U.IsFree}) :
    ((stoneCechRemainderHomeomorphFreeUltrafilter α).symm U : StoneCech α) =
      (compactificationEquivStoneCechOfDiscrete (I := α)).toHomeomorph U.val := rfl

end StoneCechRemainder

end TopologicalSpace

/-! ### 2. Quotient $\mathcal{P}(\alpha)/\mathit{fin}$, clopens, and Stone spectrum -/

namespace Order.Ideal

section FiniteQuotientDuality

variable {α : Type*}

/-- A difference `s \ t` is finite if and only if every free ultrafilter containing `s` also
contains `t`. -/
theorem sdiff_mem_finiteIdeal_iff_forall_isFree {s t : Set α} :
    s \ t ∈ finiteIdeal α ↔ ∀ U : Ultrafilter α, U.IsFree → s ∈ U → t ∈ U := by
  refine ⟨fun hsU U hU hs ↦ ?_, fun hfree ↦ ?_⟩
  · have hcompl : (s \ t)ᶜ ∈ U :=
      (Ultrafilter.isFree_iff_compl_mem_of_finite U).mp hU _ ((mem_finiteIdeal_iff (s \ t)).mp hsU)
    have hinter : s ∩ (s \ t)ᶜ ∈ U := Filter.inter_mem hs hcompl
    exact Filter.mem_of_superset hinter fun x ⟨hx_s, hx_not⟩ ↦
      by_contra fun hx_nt ↦ hx_not ⟨hx_s, hx_nt⟩
  · by_contra hinf
    rw [mem_finiteIdeal_iff] at hinf
    let F : Filter α := Filter.cofinite ⊓ Filter.principal (s \ t)
    have hne : F.NeBot := Filter.cofinite_inf_principal_neBot_iff.mpr hinf
    let U : Ultrafilter α := Ultrafilter.of F
    have hUF : (U : Filter α) ≤ F := Ultrafilter.of_le F
    have hUfree : U.IsFree := hUF.trans inf_le_left
    have hUdiff : s \ t ∈ U := hUF (Filter.mem_inf_of_right (Filter.mem_principal_self (s \ t)))
    have hsU : s ∈ U := Filter.mem_of_superset hUdiff sdiff_subset
    have htU : t ∈ U := hfree U hUfree hsU
    exact U.empty_notMem <| Filter.mem_of_superset (Filter.inter_mem hUdiff htU)
      Set.sdiff_inter_self.subset

/-- A symmetric difference `s ∆ t` is finite if and only if every free ultrafilter treats `s` and
`t` identically. -/
theorem symmDiff_mem_finiteIdeal_iff_forall_isFree {s t : Set α} :
    s ∆ t ∈ finiteIdeal α ↔ ∀ U : Ultrafilter α, U.IsFree → (s ∈ U ↔ t ∈ U) := by
  simp only [symmDiff_def]
  constructor
  · intro h U hU
    have h1 : s \ t ∈ finiteIdeal α := (finiteIdeal α).lower subset_union_left h
    have h2 : t \ s ∈ finiteIdeal α := (finiteIdeal α).lower subset_union_right h
    exact ⟨sdiff_mem_finiteIdeal_iff_forall_isFree.mp h1 U hU,
      sdiff_mem_finiteIdeal_iff_forall_isFree.mp h2 U hU⟩
  · intro h
    have h1 : s \ t ∈ finiteIdeal α :=
      sdiff_mem_finiteIdeal_iff_forall_isFree.mpr fun U hU hs ↦ (h U hU).mp hs
    have h2 : t \ s ∈ finiteIdeal α :=
      sdiff_mem_finiteIdeal_iff_forall_isFree.mpr fun U hU ht ↦ (h U hU).mpr ht
    exact (finiteIdeal α).sup_mem h1 h2

/-- Basic clopen realization sending `[s]` in $\mathcal{P}(\alpha)/\mathit{fin}$ to
`{U : {U : Ultrafilter α // U.IsFree} | s ∈ U.1}`. -/
@[expose] def finiteQuotientBasicClopen (α : Type*) :
    (finiteIdeal α).BooleanQuotient → TopologicalSpace.Clopens {U : Ultrafilter α // U.IsFree} :=
  Quotient.lift
    (fun s : Set α ↦
      ⟨{U : {U : Ultrafilter α // U.IsFree} | s ∈ U.val},
        ⟨(ultrafilter_isClosed_basic s).preimage continuous_subtypeVal,
          (ultrafilter_isOpen_basic s).preimage continuous_subtypeVal⟩⟩)
    fun _ _ h ↦ TopologicalSpace.Clopens.ext <| Set.ext fun U ↦
      symmDiff_mem_finiteIdeal_iff_forall_isFree.mp h U.val U.property

private lemma mem_biUnion_ultrafilter_iff {ι : Type*} (t : Finset ι) (s : ι → Set α)
    (U : Ultrafilter α) : (⋃ i ∈ t, s i) ∈ U ↔ ∃ i ∈ t, s i ∈ U := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Ultrafilter.empty_notMem]
  | insert a t _ ih =>
    have hEq : (⋃ i ∈ insert a t, s i) = s a ∪ ⋃ i ∈ t, s i := by
      ext x
      simp [Finset.mem_insert]
    rw [hEq, Ultrafilter.union_mem_iff, ih]
    simp [Finset.mem_insert]

/-- The basic clopen realization `finiteQuotientBasicClopen α` is a bijection from
`(finiteIdeal α).BooleanQuotient` onto
`TopologicalSpace.Clopens {U : Ultrafilter α // U.IsFree}`. -/
theorem finiteQuotientBasicClopen_bijective (α : Type*) :
    Function.Bijective (finiteQuotientBasicClopen α) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun K ↦ ?_⟩
  · induction q₁ using BooleanQuotient.ind with | h s =>
    induction q₂ using BooleanQuotient.ind with | h t =>
    rw [mkBooleanQuotient_eq_iff, symmDiff_mem_finiteIdeal_iff_forall_isFree]
    intro U hU
    exact SetLike.ext_iff.mp h ⟨U, hU⟩
  · have hex : ∀ U : K, ∃ s : Set α, U.val.val ∈ {w : Ultrafilter α | s ∈ w} ∧
        {w : {w : Ultrafilter α // w.IsFree} | s ∈ w.val} ⊆ K := by
      intro U
      obtain ⟨V, hVo, hVpre⟩ := isOpen_induced_iff.mp K.isOpen
      have hUV : U.val.val ∈ V := by
        change U.val ∈ Subtype.val ⁻¹' V
        rw [hVpre]
        exact U.property
      obtain ⟨_, ⟨s, rfl⟩, hUs, hsV⟩ :=
        ultrafilterBasis_is_basis.exists_subset_of_mem_open hUV hVo
      refine ⟨s, hUs, fun w hw ↦ ?_⟩
      rw [← hVpre]
      exact hsV hw
    choose s hs_mem hs_sub using hex
    obtain ⟨t, ht⟩ := K.isClosed.isCompact.elim_finite_subcover
      (fun u : K ↦ {w : {w : Ultrafilter α // w.IsFree} | s u ∈ w.val})
      (fun u ↦ (ultrafilter_isOpen_basic (s u)).preimage continuous_subtypeVal)
      fun U hU ↦ Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hs_mem ⟨U, hU⟩⟩
    refine ⟨(finiteIdeal α).mkBooleanQuotient (⋃ u ∈ t, s u),
      TopologicalSpace.Clopens.ext <| Set.ext fun w ↦ ?_⟩
    change (⋃ u ∈ t, s u) ∈ w.val ↔ w ∈ (K : Set _)
    rw [mem_biUnion_ultrafilter_iff]
    refine ⟨fun ⟨u, _, hwu⟩ ↦ hs_sub u hwu, fun hwK ↦ ?_⟩
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using ht hwK

variable (α) in
/-- Canonical order isomorphism `(Order.Ideal.finiteIdeal α).BooleanQuotient ≃o
TopologicalSpace.Clopens {U : Ultrafilter α // U.IsFree}` sending `[s]` to the basic clopen set
`{U | s ∈ U.1}` of the free-ultrafilter remainder. -/
@[expose] noncomputable def finiteQuotientOrderIsoClopens :
    (finiteIdeal α).BooleanQuotient ≃o
      TopologicalSpace.Clopens {U : Ultrafilter α // U.IsFree} where
  toEquiv := Equiv.ofBijective (finiteQuotientBasicClopen α) (finiteQuotientBasicClopen_bijective α)
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using BooleanQuotient.ind with | h s =>
    induction q₂ using BooleanQuotient.ind with | h t =>
    change ({U : {U : Ultrafilter α // U.IsFree} | s ∈ U.val} : Set _) ⊆
        {U : {U : Ultrafilter α // U.IsFree} | t ∈ U.val} ↔
      (finiteIdeal α).mkBooleanQuotient s ≤ (finiteIdeal α).mkBooleanQuotient t
    rw [mkBooleanQuotient_le_iff, sdiff_mem_finiteIdeal_iff_forall_isFree]
    exact ⟨fun h U hU hs ↦ @h ⟨U, hU⟩ hs, fun h U hs ↦ h U.val U.property hs⟩

/-- Definitional equality between `finiteQuotientOrderIsoClopens α` and
`finiteQuotientBasicClopen α`. -/
theorem finiteQuotientOrderIsoClopens_def :
    (finiteQuotientOrderIsoClopens α :
      (finiteIdeal α).BooleanQuotient →
        TopologicalSpace.Clopens {U : Ultrafilter α // U.IsFree}) =
      finiteQuotientBasicClopen α := rfl

/-- Underlying subset of `finiteQuotientOrderIsoClopens α ((finiteIdeal α).mkBooleanQuotient s)`.
-/
@[simp, grind =]
theorem coe_finiteQuotientOrderIsoClopens_apply_mk (s : Set α) :
    (finiteQuotientOrderIsoClopens α ((finiteIdeal α).mkBooleanQuotient s) :
      Set {U : Ultrafilter α // U.IsFree}) = {U | s ∈ U.val} := rfl

/-- Membership characterization for
`finiteQuotientOrderIsoClopens α ((finiteIdeal α).mkBooleanQuotient s)`. -/
@[simp, grind =]
theorem mem_finiteQuotientOrderIsoClopens_apply_mk (s : Set α)
    (U : {U : Ultrafilter α // U.IsFree}) :
    U ∈ finiteQuotientOrderIsoClopens α ((finiteIdeal α).mkBooleanQuotient s) ↔ s ∈ U.val :=
  Iff.rfl

/-- Membership characterization along the inverse of `finiteQuotientOrderIsoClopens α`. -/
theorem mem_finiteQuotientOrderIsoClopens_symm_iff
    {K : TopologicalSpace.Clopens {U : Ultrafilter α // U.IsFree}}
    {U : {U : Ultrafilter α // U.IsFree}} {s : Set α}
    (hs : (finiteQuotientOrderIsoClopens α).symm K = (finiteIdeal α).mkBooleanQuotient s) :
    s ∈ U.val ↔ U ∈ K := by
  have hK : finiteQuotientOrderIsoClopens α ((finiteIdeal α).mkBooleanQuotient s) = K := by
    rw [← hs, OrderIso.apply_symm_apply]
  rw [← hK, mem_finiteQuotientOrderIsoClopens_apply_mk]

/-- The quotient Boolean algebra $\mathcal{P}(\alpha)/\mathit{fin}$ is nontrivial if and only if
`α` is infinite. -/
theorem nontrivial_finiteIdeal_booleanQuotient_iff_infinite (α : Type*) :
    Nontrivial (finiteIdeal α).BooleanQuotient ↔ Infinite α := by
  rw [nontrivial_booleanQuotient_iff_isProper, isProper_iff_top_notMem, Set.top_eq_univ,
    mem_finiteIdeal_iff, Set.finite_univ_iff, not_finite_iff_infinite]

end FiniteQuotientDuality

end Order.Ideal

namespace TopologicalSpace

section StoneSpectrumRemainder

/-- Canonical Stone duality homeomorphism `StoneSpectrum (Order.Ideal.finiteIdeal
α).BooleanQuotient ≃ₜ {U : Ultrafilter α // U.IsFree}` sending a prime filter `U` of
$\mathcal{P}(\alpha)/\mathit{fin}$ to the free ultrafilter `{s | [s] ∈ U}`. -/
@[expose] noncomputable def stoneSpectrumFiniteQuotientHomeomorph (α : Type*) :
    StoneSpectrum (Order.Ideal.finiteIdeal α).BooleanQuotient ≃ₜ
      {U : Ultrafilter α // U.IsFree} :=
  let eIso := Order.Ideal.finiteQuotientOrderIsoClopens α
  let comapIso : StoneSpectrum (Clopens {U : Ultrafilter α // U.IsFree}) ≃ₜ
      StoneSpectrum (Order.Ideal.finiteIdeal α).BooleanQuotient :=
    let toHom : BoundedLatticeHom (Order.Ideal.finiteIdeal α).BooleanQuotient
        (Clopens {U : Ultrafilter α // U.IsFree}) :=
      { toFun := eIso
        map_sup' := map_sup eIso
        map_inf' := map_inf eIso
        map_top' := map_top eIso
        map_bot' := map_bot eIso }
    let invHom : BoundedLatticeHom (Clopens {U : Ultrafilter α // U.IsFree})
        (Order.Ideal.finiteIdeal α).BooleanQuotient :=
      { toFun := eIso.symm
        map_sup' := map_sup eIso.symm
        map_inf' := map_inf eIso.symm
        map_top' := map_top eIso.symm
        map_bot' := map_bot eIso.symm }
    let f := StoneSpectrum.comap toHom
    let g := StoneSpectrum.comap invHom
    { toFun := f
      invFun := g
      left_inv := fun U ↦ StoneSpectrum.ext <| SetLike.ext fun K ↦ by
        simp [f, g, toHom, invHom]
      right_inv := fun U ↦ StoneSpectrum.ext <| SetLike.ext fun q ↦ by
        simp [f, g, toHom, invHom]
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
  (comapIso.symm.trans (StoneSpectrum.evalHomeomorph {U : Ultrafilter α // U.IsFree}).symm)

/-- Membership characterization for `stoneSpectrumFiniteQuotientHomeomorph α U`: `s` belongs to
the free ultrafilter `stoneSpectrumFiniteQuotientHomeomorph α U` if and only if `[s] ∈ U`. -/
@[simp, grind =]
theorem mem_stoneSpectrumFiniteQuotientHomeomorph_iff {α : Type*}
    (U : StoneSpectrum (Order.Ideal.finiteIdeal α).BooleanQuotient) (s : Set α) :
    s ∈ (stoneSpectrumFiniteQuotientHomeomorph α U).val ↔
      (Order.Ideal.finiteIdeal α).mkBooleanQuotient s ∈ U := by
  let w := stoneSpectrumFiniteQuotientHomeomorph α U
  have hw : StoneSpectrum.evalPoint {U : Ultrafilter α // U.IsFree} w =
      (StoneSpectrum.evalHomeomorph {U : Ultrafilter α // U.IsFree}) w := rfl
  change s ∈ w.val ↔ (Order.Ideal.finiteIdeal α).mkBooleanQuotient s ∈ U
  rw [← Order.Ideal.mem_finiteQuotientOrderIsoClopens_apply_mk s w]
  change Order.Ideal.finiteQuotientOrderIsoClopens α
      ((Order.Ideal.finiteIdeal α).mkBooleanQuotient s) ∈
      StoneSpectrum.evalPoint {U : Ultrafilter α // U.IsFree} w ↔ _
  rw [hw]
  have hspec : (StoneSpectrum.evalHomeomorph {U : Ultrafilter α // U.IsFree}) w =
      StoneSpectrum.comap
        { toFun := (Order.Ideal.finiteQuotientOrderIsoClopens α).symm
          map_sup' := map_sup _
          map_inf' := map_inf _
          map_top' := map_top _
          map_bot' := map_bot _ } U := by
    simp [w, stoneSpectrumFiniteQuotientHomeomorph]
  rw [hspec, StoneSpectrum.mem_comap]
  simp

/-- Membership characterization for `(stoneSpectrumFiniteQuotientHomeomorph α).symm w` on quotient
classes `[s]`. -/
@[simp, grind =]
theorem mem_stoneSpectrumFiniteQuotientHomeomorph_symm_mk_iff {α : Type*}
    (w : {U : Ultrafilter α // U.IsFree}) (s : Set α) :
    (Order.Ideal.finiteIdeal α).mkBooleanQuotient s ∈
        (stoneSpectrumFiniteQuotientHomeomorph α).symm w ↔ s ∈ w.val := by
  rw [← mem_stoneSpectrumFiniteQuotientHomeomorph_iff, Homeomorph.apply_symm_apply]

end StoneSpectrumRemainder

end TopologicalSpace

/-! ### 3. Continuous surjections from $\mathbb{N}^*$ onto separable compact Hausdorff spaces -/

namespace TopologicalSpace

/-- Every nonempty separable compact Hausdorff space $K$ is a continuous image of
`{U : Ultrafilter ℕ // U.IsFree}` ($\mathbb{N}^*$). -/
theorem exists_continuous_surjective_ultrafilterRemainder_nat {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [SeparableSpace K] [Nonempty K] :
    ∃ p : C({U : Ultrafilter ℕ // U.IsFree}, K), Function.Surjective p := by
  let x : ℕ → K := TopologicalSpace.denseSeq K
  have hx_dense : DenseRange x := TopologicalSpace.denseRange_denseSeq K
  let y : ℕ → K := fun n ↦ x n.unpair.1
  refine ⟨⟨fun U ↦ ultrafilterPointLim y U.val,
    (continuous_ultrafilterPointLim y).comp continuous_subtypeVal⟩, fun k ↦ ?_⟩
  let F : Filter ℕ := Filter.atTop ⊓ Filter.comap y (𝓝 k)
  have hne : F.NeBot := Filter.inf_neBot_iff.mpr fun A hA B hB ↦ by
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hA
    obtain ⟨V, hVk, hVB⟩ := Filter.mem_comap.mp hB
    obtain ⟨_, hmV, ⟨m, rfl⟩⟩ := hx_dense.inter_open_nonempty (interior V) isOpen_interior
      ⟨k, mem_interior_iff_mem_nhds.mpr hVk⟩
    exact ⟨Nat.pair m N, hN _ (Nat.right_le_pair m N),
      hVB (by simpa [y] using interior_subset hmV)⟩
  let U : Ultrafilter ℕ := Ultrafilter.of F
  have hUF : (U : Filter ℕ) ≤ F := Ultrafilter.of_le F
  have hUfree : U.IsFree := (Ultrafilter.isFree_nat_iff U).mpr (hUF.trans inf_le_left)
  have hUtend : (U.map y : Filter K) ≤ 𝓝 k := Filter.tendsto_iff_comap.mpr (hUF.trans inf_le_right)
  exact ⟨⟨U, hUfree⟩, (ultrafilterPointLim_eq_iff).mpr hUtend⟩

end TopologicalSpace

namespace BooleanAlgebra

/-- For every nonempty separable compact Hausdorff space $K$, there exists an injective
bounded lattice homomorphism `TopologicalSpace.Clopens K →
(Order.Ideal.finiteIdeal ℕ).BooleanQuotient`. -/
theorem exists_injective_boundedLatticeHom_finiteQuotient {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace.SeparableSpace K] [Nonempty K] :
    ∃ e : BoundedLatticeHom (TopologicalSpace.Clopens K)
        (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      Function.Injective e := by
  obtain ⟨p, hp⟩ := TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat (K := K)
  let eIso := (Order.Ideal.finiteQuotientOrderIsoClopens ℕ).symm
  let psi : BoundedLatticeHom (TopologicalSpace.Clopens {U : Ultrafilter ℕ // U.IsFree})
      (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
    { toFun := eIso
      map_sup' := map_sup eIso
      map_inf' := map_inf eIso
      map_top' := map_top eIso
      map_bot' := map_bot eIso }
  refine ⟨psi.comp (TopologicalSpace.Clopens.comapHom p), eIso.injective.comp fun U V hUV ↦ ?_⟩
  exact TopologicalSpace.Clopens.ext <| Set.preimage_injective.mpr hp <|
    (TopologicalSpace.Clopens.coe_comap p U).symm.trans <|
      (congrArg SetLike.coe hUV).trans (TopologicalSpace.Clopens.coe_comap p V)

end BooleanAlgebra

namespace StoneSpectrum

/-- Contravariant Stone duality between continuous surjections `C(X, Y)` and Boolean algebra
embeddings `BoundedLatticeHom (Clopens Y) (Clopens X)` for compact Hausdorff totally disconnected
spaces `X` and `Y`. -/
theorem exists_continuous_surjective_iff_exists_injective_boundedLatticeHom {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] :
    (∃ s : C(X, Y), Function.Surjective s) ↔
      ∃ f : BoundedLatticeHom (TopologicalSpace.Clopens Y) (TopologicalSpace.Clopens X),
        Function.Injective f := by
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨TopologicalSpace.Clopens.comapHom s, fun U V hUV ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · exact TopologicalSpace.Clopens.ext <| Set.preimage_injective.mpr hs <|
      (TopologicalSpace.Clopens.coe_comap s U).symm.trans <|
        (congrArg SetLike.coe hUV).trans (TopologicalSpace.Clopens.coe_comap s V)
  · let eX := evalHomeomorph X
    let eY := evalHomeomorph Y
    let sY : C(StoneSpectrum (TopologicalSpace.Clopens Y), Y) :=
      ⟨eY.symm, eY.symm.continuous⟩
    let sX : C(X, StoneSpectrum (TopologicalSpace.Clopens X)) :=
      ⟨eX, eX.continuous⟩
    let s : C(X, Y) := (sY.comp (comap f)).comp sX
    refine ⟨s, ?_⟩
    change Function.Surjective (fun x ↦ eY.symm (comap f (eX x)))
    exact eY.symm.surjective.comp (((surjective_comap_iff_injective f).mpr hf).comp eX.surjective)

end StoneSpectrum

/-! ### 4. Domain-authentic positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive witness: the remainder `{U : Ultrafilter ℕ // U.IsFree}` is nonempty, witnessed by
`Filter.hyperfilter ℕ`. -/
theorem Ultrafilter.nonempty_isFree_nat : Nonempty {U : Ultrafilter ℕ // U.IsFree} :=
  ⟨⟨Filter.hyperfilter ℕ, Ultrafilter.isFree_hyperfilter ℕ⟩⟩

/-- Positive witness: $\mathcal{P}(\mathbb{N})/\mathit{fin}$ is nontrivial. -/
theorem Order.Ideal.nontrivial_finiteIdeal_booleanQuotient_nat :
    Nontrivial (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  (Order.Ideal.nontrivial_finiteIdeal_booleanQuotient_iff_infinite ℕ).mpr inferInstance

/-- Negative witness: `{U : Ultrafilter (Fin 2) // U.IsFree}` is empty. -/
theorem Ultrafilter.isEmpty_isFree_fin_two : IsEmpty {U : Ultrafilter (Fin 2) // U.IsFree} :=
  ⟨fun ⟨_, hU⟩ ↦ (inferInstance : Finite (Fin 2)).not_infinite hU.infinite⟩

/-- Negative witness: $\mathcal{P}(\mathrm{Fin}\,2)/\mathit{fin}$ collapses to a subsingleton. -/
theorem Order.Ideal.subsingleton_finiteIdeal_booleanQuotient_fin_two :
    Subsingleton (Order.Ideal.finiteIdeal (Fin 2)).BooleanQuotient :=
  not_nontrivial_iff_subsingleton.mp <| fun h ↦
    (inferInstance : Finite (Fin 2)).not_infinite
      ((Order.Ideal.nontrivial_finiteIdeal_booleanQuotient_iff_infinite (Fin 2)).mp h)

/-- Positive separable compact image witness: $\mathbb{N}^*$ maps continuously and surjectively
onto `Bool`. -/
theorem TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat_bool :
    ∃ p : C({U : Ultrafilter ℕ // U.IsFree}, Bool), Function.Surjective p :=
  TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat

/-- Hypothesis-sharpness witness: `[Nonempty K]` cannot be dropped in
`exists_continuous_surjective_ultrafilterRemainder_nat`, as witnessed by `K = Empty`. -/
theorem TopologicalSpace.not_exists_continuousMap_ultrafilterRemainder_nat_empty :
    ¬ ∃ p : C({U : Ultrafilter ℕ // U.IsFree}, Empty), Function.Surjective p := by
  rintro ⟨p, _⟩
  exact Empty.elim (p ⟨Filter.hyperfilter ℕ, Ultrafilter.isFree_hyperfilter ℕ⟩)

end Witnesses
