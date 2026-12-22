module

public import PaperLib.Dynamics.Minimal.EllisSemigroup.Basic
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.Topology.Algebra.RightTopologicalSemigroup

import Mathlib.Topology.Algebra.Semigroup

/-!
# Compact Right Topological Semigroups, Minimal Idempotents, and Kennedy–Marrakchi Theorem

This module develops the structure of idempotents and minimal left ideals in compact Hausdorff
right topological semigroups, together with Kennedy's lemma and Marrakchi's equivalence for compact
affine right topological semigroups:

1. **Idempotent partial order and similarity**: the natural partial order `e ≤ f` (`e * f = e` and
   `f * e = e`), minimal idempotents (`Semigroup.IsMinimalIdempotentElem`), similarity
   `e ~ f` (`e = f * e` and `f = e * f`), and the absorption–similarity lemma.
2. **Compact Hausdorff right topological semigroups**: Ellis's lemma, principal left ideals `S * x`,
   minimal closed left ideals and their coincidence with minimal left ideals, existence of minimal
   idempotents below any idempotent, and the characterization of minimal idempotents via minimal
   principal left ideals.
3. **Compact affine right topological semigroups**: Marrakchi's equivalence (`e * x * e = e` for all
   minimal idempotents iff every minimal left ideal is left-zero) and Kennedy's lemma via the
   Markov–Kakutani fixed-point theorem (`exists_fixedPoint_of_continuousOn_affine`), both for
   arbitrary convex right-topological subsets of locally convex spaces and for subsemigroups of
   right-distributive real algebras.
4. **`[Nontrivial]` separation witnesses** on `ℤ` and `RightZeroSemigroup (Fin 2)`.

## Main declarations

- `Semigroup.IdempotentLE`, `Semigroup.idempotentPartialOrder`,
  `Semigroup.IsMinimalIdempotentElem`, `Semigroup.IdempotentSim`,
  `Semigroup.isIdempotentElem_mul_of_mul_eq`,
  `Semigroup.idempotentSim_of_isMinimalIdempotentElem_of_mul_eq`: idempotent partial order,
  minimality, similarity, and absorption.
- `Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup`,
  `Semigroup.principalLeftIdeal`, `Semigroup.IsMinimalClosedLeftIdeal`,
  `Semigroup.exists_isMinimalClosedLeftIdeal_subset`,
  `Semigroup.isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal`,
  `Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal`,
  `Semigroup.isMinimalIdempotentElem_iff_principalLeftIdeal_isMinimalLeftIdeal`,
  `Semigroup.exists_isMinimalIdempotentElem_idempotentLE`,
  `Semigroup.exists_isMinimalIdempotentElem`: Ellis–Numakura structure theory of compact Hausdorff
  right topological semigroups.
- `Semigroup.forall_isMinimalLeftIdeal_leftZero_iff_forall_isMinimalIdempotentElem_mul_mul_eq`,
  `Semigroup.mul_eq_left_of_isMinimalLeftIdeal_affine`,
  `Semigroup.isLeftZeroSemigroup_of_isMinimalLeftIdeal_affine`,
  `Semigroup.mul_mul_eq_self_of_isMinimalIdempotentElem_affine`,
  `Subsemigroup.mul_eq_left_of_isMinimalLeftIdeal_affine`,
  `Subsemigroup.mul_mul_eq_self_of_isMinimalIdempotentElem_affine`: Marrakchi's equivalence and
  Kennedy's lemma.
- `Semigroup.exists_nontrivial_compactRightTopological_witnesses`: `[Nontrivial]` positive and
  negative witnesses.

## References

* Thomas Sinclair, *A short proof of the existence of the injective envelope of an operator
  space*, arXiv:2507.10931 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace Semigroup

/-! ### 1. Idempotent Partial Order and Similarity -/

section IdempotentOrder

variable {S : Type*}

/-- The natural partial order on idempotents of a multiplicative carrier `S`:
`e ≤ f` iff `e * f = e` and `f * e = e`. -/
def IdempotentLE [Mul S] (e f : S) : Prop := e * f = e ∧ f * e = e

/-- Definitional unfolding of `Semigroup.IdempotentLE`. -/
theorem idempotentLE_def [Mul S] (e f : S) :
    IdempotentLE e f = (e * f = e ∧ f * e = e) := rfl

/-- Equivalence characterization of `Semigroup.IdempotentLE`. -/
@[simp, grind =]
theorem idempotentLE_iff [Mul S] {e f : S} :
    IdempotentLE e f ↔ e * f = e ∧ f * e = e := Iff.rfl

theorem IdempotentLE.mul_right [Mul S] {e f : S} (h : IdempotentLE e f) : e * f = e := h.1

theorem IdempotentLE.mul_left [Mul S] {e f : S} (h : IdempotentLE e f) : f * e = e := h.2

/-- Every idempotent is `IdempotentLE`-below itself. -/
theorem IdempotentLE.refl [Mul S] {e : S} (he : IsIdempotentElem e) : IdempotentLE e e :=
  ⟨he.eq, he.eq⟩

/-- Antisymmetry of `Semigroup.IdempotentLE`. -/
theorem IdempotentLE.antisymm [Mul S] {e f : S} (hef : IdempotentLE e f)
    (hfe : IdempotentLE f e) : e = f := hef.2.symm.trans hfe.1

/-- Transitivity of `Semigroup.IdempotentLE` in a semigroup. -/
theorem IdempotentLE.trans [Semigroup S] {e f g : S} (hef : IdempotentLE e f)
    (hfg : IdempotentLE f g) : IdempotentLE e g :=
  ⟨by rw [← hef.1, mul_assoc, hfg.1], by rw [← hef.2, ← mul_assoc, hfg.2]⟩

/-- The partial order `IdempotentLE` on the subtype `{e : S // IsIdempotentElem e}` of
idempotents of a semigroup `S`. -/
@[instance_reducible]
def idempotentPartialOrder (S : Type*) [Semigroup S] :
    PartialOrder {e : S // IsIdempotentElem e} where
  le e f := IdempotentLE e.val f.val
  le_refl e := IdempotentLE.refl e.property
  le_trans _ _ _ := IdempotentLE.trans
  le_antisymm _ _ hef hfe := Subtype.ext (IdempotentLE.antisymm hef hfe)

@[simp, grind =]
theorem idempotentPartialOrder_le_iff [Semigroup S] (e f : {e : S // IsIdempotentElem e}) :
    @LE.le _ (idempotentPartialOrder S).toLE e f ↔ IdempotentLE e.val f.val := Iff.rfl

/-- An element `e : S` is a *minimal idempotent* if `e` is idempotent and every idempotent `f`
with `IdempotentLE f e` equals `e`. -/
def IsMinimalIdempotentElem [Mul S] (e : S) : Prop :=
  IsIdempotentElem e ∧ ∀ f : S, IsIdempotentElem f → IdempotentLE f e → f = e

/-- Definitional unfolding of `Semigroup.IsMinimalIdempotentElem`. -/
theorem isMinimalIdempotentElem_def [Mul S] (e : S) :
    IsMinimalIdempotentElem e =
      (IsIdempotentElem e ∧ ∀ f : S, IsIdempotentElem f → IdempotentLE f e → f = e) := rfl

/-- Equivalence characterization of `Semigroup.IsMinimalIdempotentElem`. -/
@[simp, grind =]
theorem isMinimalIdempotentElem_iff [Mul S] {e : S} :
    IsMinimalIdempotentElem e ↔
      IsIdempotentElem e ∧ ∀ f : S, IsIdempotentElem f → IdempotentLE f e → f = e := Iff.rfl

/-- A minimal idempotent is idempotent. -/
theorem IsMinimalIdempotentElem.isIdempotentElem [Mul S] {e : S}
    (he : IsMinimalIdempotentElem e) : IsIdempotentElem e := he.1

/-- Any idempotent `IdempotentLE`-below a minimal idempotent `e` equals `e`. -/
theorem IsMinimalIdempotentElem.eq_of_idempotentLE [Mul S] {e f : S}
    (he : IsMinimalIdempotentElem e) (hf : IsIdempotentElem f) (hfe : IdempotentLE f e) :
    f = e := he.2 f hf hfe

/-- Two elements `e, f : S` are *similar* (`e ~ f`) if `e = f * e` and `f = e * f`. -/
def IdempotentSim [Mul S] (e f : S) : Prop := e = f * e ∧ f = e * f

/-- Definitional unfolding of `Semigroup.IdempotentSim`. -/
theorem idempotentSim_def [Mul S] (e f : S) :
    IdempotentSim e f = (e = f * e ∧ f = e * f) := rfl

/-- Equivalence characterization of `Semigroup.IdempotentSim`. -/
@[simp, grind =]
theorem idempotentSim_iff [Mul S] {e f : S} :
    IdempotentSim e f ↔ e = f * e ∧ f = e * f := Iff.rfl

/-- Reflexivity of `Semigroup.IdempotentSim` on idempotents. -/
theorem IdempotentSim.refl [Mul S] {e : S} (he : IsIdempotentElem e) : IdempotentSim e e :=
  ⟨he.eq.symm, he.eq.symm⟩

/-- Symmetry of `Semigroup.IdempotentSim`. -/
theorem IdempotentSim.symm [Mul S] {e f : S} (h : IdempotentSim e f) : IdempotentSim f e :=
  ⟨h.2, h.1⟩

/-- Commutativity of `Semigroup.IdempotentSim`. -/
theorem idempotentSim_comm [Mul S] {e f : S} : IdempotentSim e f ↔ IdempotentSim f e :=
  ⟨IdempotentSim.symm, IdempotentSim.symm⟩

/-- Transitivity of `Semigroup.IdempotentSim` in a semigroup. -/
theorem IdempotentSim.trans [Semigroup S] {e f g : S} (hef : IdempotentSim e f)
    (hfg : IdempotentSim f g) : IdempotentSim e g :=
  ⟨calc e = f * e := hef.1
    _ = (g * f) * e := congrArg (· * e) hfg.1
    _ = g * (f * e) := mul_assoc _ _ _
    _ = g * e := congrArg (g * ·) hef.1.symm,
   calc g = f * g := hfg.2
    _ = (e * f) * g := congrArg (· * g) hef.2
    _ = e * (f * g) := mul_assoc _ _ _
    _ = e * g := congrArg (e * ·) hfg.2.symm⟩

/-- **Absorption lemma (left absorption)**: if `e` and `f` are idempotents in a semigroup `S` with
`f * e = e`, then `e * f` is an idempotent satisfying `IdempotentLE (e * f) f`. -/
theorem isIdempotentElem_mul_of_mul_eq [Semigroup S] {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hfe : f * e = e) :
    IsIdempotentElem (e * f) ∧ IdempotentLE (e * f) f :=
  ⟨by rw [isIdempotentElem_iff, mul_assoc, ← mul_assoc f e f, hfe, ← mul_assoc, he.eq],
    ⟨by rw [mul_assoc, hf.eq], by rw [← mul_assoc, hfe]⟩⟩

/-- **Absorption lemma (right absorption)**: if `e` and `f` are idempotents in a semigroup `S` with
`e * f = e`, then `f * e` is an idempotent satisfying `IdempotentLE (f * e) f`. -/
theorem isIdempotentElem_mul_of_mul_eq_right [Semigroup S] {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hef : e * f = e) :
    IsIdempotentElem (f * e) ∧ IdempotentLE (f * e) f :=
  ⟨by rw [isIdempotentElem_iff, mul_assoc, ← mul_assoc e f e, hef, ← mul_assoc,
      mul_assoc f e e, he.eq],
    ⟨by rw [mul_assoc, hef], by rw [← mul_assoc, hf.eq]⟩⟩

/-- **Similarity from minimal absorption**: if `f` is a minimal idempotent, `e` is an idempotent,
and `f * e = e`, then `IdempotentSim e f`. -/
theorem idempotentSim_of_isMinimalIdempotentElem_of_mul_eq [Semigroup S] {e f : S}
    (hf : IsMinimalIdempotentElem f) (he : IsIdempotentElem e) (hfe : f * e = e) :
    IdempotentSim e f := by
  obtain ⟨hef_idem, hef_le⟩ := isIdempotentElem_mul_of_mul_eq he hf.isIdempotentElem hfe
  exact ⟨hfe.symm, (hf.eq_of_idempotentLE hef_idem hef_le).symm⟩

end IdempotentOrder

/-! ### 2. Compact Hausdorff Right Topological Semigroups -/

section CompactRTS

/-- **Ellis's lemma**: every nonempty compact Hausdorff right topological semigroup contains an
idempotent. -/
theorem exists_isIdempotentElem_of_isRightTopologicalSemigroup {S : Type*} [Nonempty S]
    [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [IsRightTopologicalSemigroup S] : ∃ e : S, IsIdempotentElem e :=
  exists_idempotent_of_compact_t2_of_continuous_mul_left
    IsRightTopologicalSemigroup.continuous_mul_right

section PrincipalAndMinimalClosed

variable {S : Type*}

/-- The *principal left ideal* `S * x = {s * x | s ∈ S}` generated by `x : S`. -/
def principalLeftIdeal [Mul S] (x : S) : Set S := Set.range (· * x)

/-- Definitional unfolding of `Semigroup.principalLeftIdeal`. -/
theorem principalLeftIdeal_def [Mul S] (x : S) :
    principalLeftIdeal x = Set.range (· * x) := rfl

/-- Membership in `Semigroup.principalLeftIdeal x`. -/
@[simp, grind =]
theorem mem_principalLeftIdeal_iff [Mul S] {x y : S} :
    y ∈ principalLeftIdeal x ↔ ∃ s : S, s * x = y := Iff.rfl

/-- An idempotent `e` belongs to its own principal left ideal `S * e`. -/
theorem mem_principalLeftIdeal_self [Mul S] {e : S} (he : IsIdempotentElem e) :
    e ∈ principalLeftIdeal e := ⟨e, he.eq⟩

/-- Every element `y ∈ S * e` with `e` idempotent satisfies `y * e = y`. -/
theorem mul_eq_self_of_mem_principalLeftIdeal [Semigroup S] {e y : S} (he : IsIdempotentElem e)
    (hy : y ∈ principalLeftIdeal e) : y * e = y := by
  rcases hy with ⟨s, rfl⟩; rw [mul_assoc, he.eq]

/-- In a nonempty semigroup `S`, every principal left ideal `S * x` is a left ideal. -/
theorem isLeftIdeal_principalLeftIdeal [Nonempty S] [Semigroup S] (x : S) :
    IsLeftIdeal S (principalLeftIdeal x) := by
  refine ⟨⟨Classical.arbitrary S * x, Classical.arbitrary S, rfl⟩, fun s _ ⟨t, ht⟩ ↦ ?_⟩
  exact ⟨s * t, (mul_assoc s t x).trans (congrArg (s * ·) ht)⟩

/-- In a compact right topological semigroup, every principal left ideal `S * x` is compact. -/
theorem isCompact_principalLeftIdeal [Semigroup S] [TopologicalSpace S] [CompactSpace S]
    [IsRightTopologicalSemigroup S] (x : S) : IsCompact (principalLeftIdeal x) :=
  isCompact_range (IsRightTopologicalSemigroup.continuous_mul_right x)

/-- In a compact Hausdorff right topological semigroup, every principal left ideal `S * x` is
closed. -/
theorem isClosed_principalLeftIdeal [Semigroup S] [TopologicalSpace S] [CompactSpace S]
    [T2Space S] [IsRightTopologicalSemigroup S] (x : S) : IsClosed (principalLeftIdeal x) :=
  (isCompact_principalLeftIdeal x).isClosed

variable (S) in
/-- A subset `J ⊆ S` is a *minimal closed left ideal* if `J` is a closed left ideal and every
closed left ideal `K ⊆ J` equals `J`. -/
def IsMinimalClosedLeftIdeal [Mul S] [TopologicalSpace S] (J : Set S) : Prop :=
  IsLeftIdeal S J ∧ IsClosed J ∧ ∀ ⦃K : Set S⦄, K ⊆ J → IsLeftIdeal S K → IsClosed K → K = J

variable (S) in
/-- Definitional unfolding of `Semigroup.IsMinimalClosedLeftIdeal`. -/
theorem isMinimalClosedLeftIdeal_def [Mul S] [TopologicalSpace S] (J : Set S) :
    IsMinimalClosedLeftIdeal S J =
      (IsLeftIdeal S J ∧ IsClosed J ∧
        ∀ ⦃K : Set S⦄, K ⊆ J → IsLeftIdeal S K → IsClosed K → K = J) := rfl

/-- Equivalence characterization of `Semigroup.IsMinimalClosedLeftIdeal`. -/
@[simp, grind =]
theorem isMinimalClosedLeftIdeal_iff [Mul S] [TopologicalSpace S] {J : Set S} :
    IsMinimalClosedLeftIdeal S J ↔
      IsLeftIdeal S J ∧ IsClosed J ∧ ∀ ⦃K : Set S⦄, K ⊆ J → IsLeftIdeal S K → IsClosed K → K = J :=
  Iff.rfl

theorem IsMinimalClosedLeftIdeal.isLeftIdeal [Mul S] [TopologicalSpace S] {J : Set S}
    (hJ : IsMinimalClosedLeftIdeal S J) : IsLeftIdeal S J := hJ.1

theorem IsMinimalClosedLeftIdeal.isClosed [Mul S] [TopologicalSpace S] {J : Set S}
    (hJ : IsMinimalClosedLeftIdeal S J) : IsClosed J := hJ.2.1

theorem IsMinimalClosedLeftIdeal.nonempty [Mul S] [TopologicalSpace S] {J : Set S}
    (hJ : IsMinimalClosedLeftIdeal S J) : J.Nonempty := hJ.1.nonempty

theorem IsMinimalClosedLeftIdeal.mul_mem [Mul S] [TopologicalSpace S] {J : Set S}
    (hJ : IsMinimalClosedLeftIdeal S J) (s : S) {p : S} (hp : p ∈ J) : s * p ∈ J :=
  hJ.1.mul_mem s hp

theorem IsMinimalClosedLeftIdeal.eq_of_subset [Mul S] [TopologicalSpace S] {J K : Set S}
    (hJ : IsMinimalClosedLeftIdeal S J) (hKJ : K ⊆ J) (hK : IsLeftIdeal S K)
    (hKcl : IsClosed K) : K = J := hJ.2.2 hKJ hK hKcl

end PrincipalAndMinimalClosed

section CompactMinimalClosedSubset

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S]

/-- Every closed left ideal `I` of a compact semigroup contains a minimal closed left ideal
`J ⊆ I`. -/
theorem exists_isMinimalClosedLeftIdeal_subset {I : Set S} (hI : IsLeftIdeal S I)
    (hIcl : IsClosed I) : ∃ J ⊆ I, IsMinimalClosedLeftIdeal S J := by
  let F : Set (Set S) := {K | K ⊆ I ∧ IsLeftIdeal S K ∧ IsClosed K}
  have hzorn : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ F, ∀ s ∈ c, lb ⊆ s := by
    intro c hcF hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set S)) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Subset.rfl⟩
    have hne_inter : (⋂ s : c, (s : Set S)).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set S)) hdir (fun s ↦ (hcF s.property).2.1.nonempty)
        (fun s ↦ (hcF s.property).2.2.isCompact) (fun s ↦ (hcF s.property).2.2)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨(biInter_subset_of_mem hs₀).trans (hcF hs₀).1,
      ⟨by rwa [biInter_eq_iInter], fun r p hp ↦ ?_⟩,
      isClosed_biInter fun s hs ↦ (hcF hs).2.2⟩, fun s hs ↦ biInter_subset_of_mem hs⟩
    rw [mem_iInter₂] at hp ⊢
    exact fun s hs ↦ (hcF hs).2.1.mul_mem r (hp s hs)
  obtain ⟨J, hJI, hJmin⟩ := zorn_superset_nonempty F hzorn I ⟨Subset.rfl, hI, hIcl⟩
  obtain ⟨_, hJideal, hJcl⟩ := hJmin.prop
  refine ⟨J, hJI, hJideal, hJcl, fun K hKJ hK hKcl ↦
    Subset.antisymm hKJ (hJmin.le_of_le ⟨hKJ.trans hJI, hK, hKcl⟩ hKJ)⟩

end CompactMinimalClosedSubset

section CompactHausdorffRTS

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [IsRightTopologicalSemigroup S]

/-- If `J` is a minimal closed left ideal of a compact Hausdorff right topological semigroup, then
`principalLeftIdeal x = J` for every `x ∈ J`. -/
theorem principalLeftIdeal_eq_of_isMinimalClosedLeftIdeal {J : Set S}
    (hJ : IsMinimalClosedLeftIdeal S J) {x : S} (hx : x ∈ J) : principalLeftIdeal x = J := by
  have : Nonempty S := ⟨x⟩
  exact hJ.eq_of_subset (by rintro _ ⟨s, rfl⟩; exact hJ.mul_mem s hx)
    (isLeftIdeal_principalLeftIdeal x) (isClosed_principalLeftIdeal x)

/-- In a compact Hausdorff right topological semigroup, minimal left ideals and minimal closed left
ideals coincide. -/
theorem isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal {J : Set S} :
    IsMinimalLeftIdeal S J ↔ IsMinimalClosedLeftIdeal S J := by
  refine ⟨fun hJ ↦ ?_, fun hJ ↦ ⟨hJ.isLeftIdeal, fun K hKJ hK ↦ Subset.antisymm hKJ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hJ.nonempty
    have : Nonempty S := ⟨x⟩
    have hprin : principalLeftIdeal x = J :=
      hJ.eq_of_subset (by rintro _ ⟨s, rfl⟩; exact hJ.mul_mem s hx)
        (isLeftIdeal_principalLeftIdeal x)
    exact ⟨hJ.isLeftIdeal, hprin ▸ isClosed_principalLeftIdeal x,
      fun K hKJ hK _ ↦ hJ.eq_of_subset hKJ hK⟩
  · obtain ⟨x, hx⟩ := hK.nonempty
    rw [← principalLeftIdeal_eq_of_isMinimalClosedLeftIdeal hJ (hKJ hx)]
    rintro _ ⟨s, rfl⟩
    exact hK.mul_mem s hx

/-- Every minimal left ideal `J` of a compact Hausdorff right topological semigroup satisfies
`principalLeftIdeal x = J` for every `x ∈ J`. -/
theorem principalLeftIdeal_eq_of_isMinimalLeftIdeal {J : Set S} (hJ : IsMinimalLeftIdeal S J)
    {x : S} (hx : x ∈ J) : principalLeftIdeal x = J :=
  principalLeftIdeal_eq_of_isMinimalClosedLeftIdeal
    (isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal.mp hJ) hx

/-- Every minimal left ideal in a compact Hausdorff right topological semigroup is closed. -/
theorem isClosed_of_isMinimalLeftIdeal {J : Set S} (hJ : IsMinimalLeftIdeal S J) : IsClosed J :=
  (isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal.mp hJ).isClosed

/-- Every minimal left ideal in a compact Hausdorff right topological semigroup is compact. -/
theorem isCompact_of_isMinimalLeftIdeal {J : Set S} (hJ : IsMinimalLeftIdeal S J) : IsCompact J :=
  (isClosed_of_isMinimalLeftIdeal hJ).isCompact

/-- Every minimal left ideal in a compact Hausdorff right topological semigroup contains an
idempotent. -/
theorem exists_isIdempotentElem_mem_of_isMinimalLeftIdeal {J : Set S}
    (hJ : IsMinimalLeftIdeal S J) : ∃ e ∈ J, IsIdempotentElem e :=
  exists_idempotent_in_compact_subsemigroup IsRightTopologicalSemigroup.continuous_mul_right J
    hJ.nonempty (isCompact_of_isMinimalLeftIdeal hJ) fun _ _ _ hy ↦ hJ.mul_mem _ hy

/-- If `J` is a minimal left ideal of a compact Hausdorff right topological semigroup, `g ∈ J`,
and `h ∈ J` is idempotent, then `g * h = g`. -/
theorem mul_eq_self_of_mem_isMinimalLeftIdeal_of_isIdempotentElem {J : Set S}
    (hJ : IsMinimalLeftIdeal S J) {g h : S} (hg : g ∈ J) (hh : h ∈ J)
    (hh_idem : IsIdempotentElem h) : g * h = g := by
  have hmem : g ∈ principalLeftIdeal h :=
    (principalLeftIdeal_eq_of_isMinimalLeftIdeal hJ hh).symm ▸ hg
  exact mul_eq_self_of_mem_principalLeftIdeal hh_idem hmem

/-- Every idempotent in a minimal left ideal of a compact Hausdorff right topological semigroup is
a minimal idempotent. -/
theorem isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal {J : Set S}
    (hJ : IsMinimalLeftIdeal S J) {f : S} (hf : f ∈ J) (hf_idem : IsIdempotentElem f) :
    IsMinimalIdempotentElem f := by
  refine ⟨hf_idem, fun g hg_idem hgf ↦ ?_⟩
  have hgJ : g ∈ J := hgf.mul_right ▸ hJ.mul_mem g hf
  exact hgf.mul_left.symm.trans
    (mul_eq_self_of_mem_isMinimalLeftIdeal_of_isIdempotentElem hJ hf hgJ hg_idem)

private theorem exists_minimal_leftIdeal_idempotent_subset_principal {f : S} :
    ∃ J ⊆ principalLeftIdeal f, IsMinimalLeftIdeal S J ∧ ∃ g ∈ J, IsIdempotentElem g := by
  have : Nonempty S := ⟨f⟩
  obtain ⟨J, hJsub, hJcl⟩ := exists_isMinimalClosedLeftIdeal_subset
    (isLeftIdeal_principalLeftIdeal f) (isClosed_principalLeftIdeal f)
  have hJ : IsMinimalLeftIdeal S J := isMinimalLeftIdeal_iff_isMinimalClosedLeftIdeal.mpr hJcl
  exact ⟨J, hJsub, hJ, exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hJ⟩

/-- If `f : S` is a minimal idempotent in a compact Hausdorff right topological semigroup, then
`principalLeftIdeal f` is a minimal left ideal. -/
theorem isMinimalLeftIdeal_principalLeftIdeal_of_isMinimalIdempotentElem {f : S}
    (hf : IsMinimalIdempotentElem f) : IsMinimalLeftIdeal S (principalLeftIdeal f) := by
  obtain ⟨J, hJsub, hJ, g, hgJ, hg_idem⟩ :=
    exists_minimal_leftIdeal_idempotent_subset_principal (f := f)
  have hgf : g * f = g := mul_eq_self_of_mem_principalLeftIdeal hf.isIdempotentElem (hJsub hgJ)
  obtain ⟨hfg_idem, hfg_le⟩ :=
    isIdempotentElem_mul_of_mul_eq_right hg_idem hf.isIdempotentElem hgf
  have hfJ : f ∈ J := hf.eq_of_idempotentLE hfg_idem hfg_le ▸ hJ.mul_mem f hgJ
  exact (Subset.antisymm hJsub fun _ ⟨s, hs⟩ ↦ hs ▸ hJ.mul_mem s hfJ) ▸ hJ

/-- An idempotent `f : S` in a compact Hausdorff right topological semigroup is minimal if and only
if its principal left ideal `principalLeftIdeal f` is a minimal left ideal. -/
theorem isMinimalIdempotentElem_iff_principalLeftIdeal_isMinimalLeftIdeal {f : S}
    (hf : IsIdempotentElem f) :
    IsMinimalIdempotentElem f ↔ IsMinimalLeftIdeal S (principalLeftIdeal f) :=
  ⟨isMinimalLeftIdeal_principalLeftIdeal_of_isMinimalIdempotentElem, fun hJ ↦
    isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hJ (mem_principalLeftIdeal_self hf) hf⟩

/-- For every idempotent `e` in a compact Hausdorff right topological semigroup `S`, there exists
a minimal idempotent `f` with `IdempotentLE f e`. -/
theorem exists_isMinimalIdempotentElem_idempotentLE {e : S} (he : IsIdempotentElem e) :
    ∃ f : S, IsMinimalIdempotentElem f ∧ IdempotentLE f e := by
  obtain ⟨J, hJsub, hJ, g, hgJ, hg_idem⟩ :=
    exists_minimal_leftIdeal_idempotent_subset_principal (f := e)
  have hge : g * e = g := mul_eq_self_of_mem_principalLeftIdeal he (hJsub hgJ)
  obtain ⟨heg_idem, heg_le⟩ := isIdempotentElem_mul_of_mul_eq_right hg_idem he hge
  exact ⟨e * g, isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hJ (hJ.mul_mem e hgJ) heg_idem,
    heg_le⟩

/-- Every nonempty compact Hausdorff right topological semigroup contains a minimal idempotent. -/
theorem exists_isMinimalIdempotentElem [Nonempty S] :
    ∃ f : S, IsMinimalIdempotentElem f := by
  obtain ⟨e, he⟩ := exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := S)
  obtain ⟨f, hf, _⟩ := exists_isMinimalIdempotentElem_idempotentLE he
  exact ⟨f, hf⟩

end CompactHausdorffRTS

end CompactRTS

/-! ### 3. Compact Affine Right Topological Semigroups — Kennedy & Marrakchi -/

section MarrakchiAndKennedy

/-- **Marrakchi's equivalence**: in any compact Hausdorff right topological semigroup `S`, every
minimal left ideal is a left-zero semigroup (`x * y = x` for all `x, y ∈ J`) if and only if every
minimal idempotent `e` satisfies `e * x * e = e` for all `x : S`. -/
theorem forall_isMinimalLeftIdeal_leftZero_iff_forall_isMinimalIdempotentElem_mul_mul_eq
    {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [IsRightTopologicalSemigroup S] :
    (∀ J : Set S, IsMinimalLeftIdeal S J → ∀ x ∈ J, ∀ y ∈ J, x * y = x) ↔
      (∀ e : S, IsMinimalIdempotentElem e → ∀ x : S, e * x * e = e) := by
  refine ⟨fun hJ_lz e he x ↦ ?_, fun h_exe J hJ x hx y hy ↦ ?_⟩
  · have hprin := isMinimalLeftIdeal_principalLeftIdeal_of_isMinimalIdempotentElem he
    have he_mem : e ∈ principalLeftIdeal e := mem_principalLeftIdeal_self he.isIdempotentElem
    have hxe_mem : x * e ∈ principalLeftIdeal e := ⟨x, rfl⟩
    simpa only [mul_assoc] using hJ_lz (principalLeftIdeal e) hprin e he_mem (x * e) hxe_mem
  · obtain ⟨f, hfJ, hf_idem⟩ := exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hJ
    have hf_min : IsMinimalIdempotentElem f :=
      isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hJ hfJ hf_idem
    have hy_mem : y ∈ principalLeftIdeal f :=
      (principalLeftIdeal_eq_of_isMinimalLeftIdeal hJ hfJ).symm ▸ hy
    rcases hy_mem with ⟨b, rfl⟩
    have hxf : x * f = x :=
      mul_eq_self_of_mem_isMinimalLeftIdeal_of_isIdempotentElem hJ hx hfJ hf_idem
    calc x * (b * f) = (x * f) * (b * f) := by rw [hxf]
      _ = x * (f * b * f) := by simp only [mul_assoc]
      _ = x * f := by rw [h_exe f hf_min b]
      _ = x := hxf

/-- Bundled `Subsemigroup` associated with a left ideal `L : Set S`. -/
def IsLeftIdeal.toSubsemigroup {S : Type*} [Semigroup S] {L : Set S} (hL : IsLeftIdeal S L) :
    Subsemigroup S where
  carrier := L
  mul_mem' {_ _} _ hy := hL.mul_mem _ hy

@[simp, grind =]
theorem IsLeftIdeal.coe_toSubsemigroup {S : Type*} [Semigroup S] {L : Set S}
    (hL : IsLeftIdeal S L) : (hL.toSubsemigroup : Set S) = L := rfl

section AffineConvex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]

/-- **Kennedy's lemma** (convex subset form): in a compact affine right topological semigroup
`S ⊆ V` inside a Hausdorff locally convex real topological vector space `V`, every minimal left
ideal `J ⊆ S` satisfies `x * y = x` for all `x, y ∈ J`. -/
theorem mul_eq_left_of_isMinimalLeftIdeal_affine {S : Set V} (hSne : S.Nonempty)
    (hScomp : IsCompact S) (hSconv : Convex ℝ S) [Semigroup S] [IsRightTopologicalSemigroup S]
    (hSaff : ∀ (x₁ x₂ y : S) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((⟨a • x₁.val + b • x₂.val, hSconv x₁.property x₂.property ha hb hab⟩ : S) * y).val =
        a • (x₁ * y).val + b • (x₂ * y).val)
    {J : Set S} (hJ : IsMinimalLeftIdeal S J) : ∀ x ∈ J, ∀ y ∈ J, x * y = x := by
  classical
  have : Nonempty S := hSne.to_subtype
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  intro x hx y hy
  have hprin : principalLeftIdeal y = J := principalLeftIdeal_eq_of_isMinimalLeftIdeal hJ hy
  let K : Set V := Subtype.val '' J
  have hKS : K ⊆ S := by rintro _ ⟨u, _, rfl⟩; exact u.property
  have hKne : K.Nonempty := hJ.nonempty.image _
  have hKcomp : IsCompact K := (isCompact_of_isMinimalLeftIdeal hJ).image continuous_subtypeVal
  have hKconv : Convex ℝ K := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
    rcases hprin.symm ▸ hu₁ with ⟨z₁, rfl⟩
    rcases hprin.symm ▸ hu₂ with ⟨z₂, rfl⟩
    refine ⟨⟨a • z₁.val + b • z₂.val, hSconv z₁.property z₂.property ha hb hab⟩ * y,
      hprin ▸ ⟨_, rfl⟩, ?_⟩
    exact hSaff z₁ z₂ y a b ha hb hab
  let f : V → V := fun v ↦ if hv : v ∈ S then (⟨v, hv⟩ * y).val else 0
  have hf_val : ∀ (v : V) (hv : v ∈ S), f v = (⟨v, hv⟩ * y).val := fun v hv ↦ by
    simp only [f]
    split_ifs
    rfl
  have hfK : MapsTo f K K := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u * y, hJ.mul_mem u hy, (hf_val u.val u.property).symm⟩
  have hfcont : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    let φ : K → S := fun k ↦ ⟨k.val, hKS k.property⟩
    have hφ : Continuous φ :=
      Topology.IsInducing.subtypeVal.continuous_iff.2 continuous_subtypeVal
    have hmul : Continuous (fun s : S ↦ (s * y).val) :=
      continuous_subtypeVal.comp (IsRightTopologicalSemigroup.continuous_mul_right y)
    exact (hmul.comp hφ).congr fun k ↦ (hf_val k.val (hKS k.property)).symm
  have hfaff : ∀ u₁ ∈ K, ∀ u₂ ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • u₁ + b • u₂) = a • f u₁ + b • f u₂ := by
    rintro _ ⟨u₁, _, rfl⟩ _ ⟨u₂, _, rfl⟩ a b ha hb hab
    have hmem : a • u₁.val + b • u₂.val ∈ S := hSconv u₁.property u₂.property ha hb hab
    rw [hf_val _ hmem, hf_val u₁.val u₁.property, hf_val u₂.val u₂.property]
    exact hSaff u₁ u₂ y a b ha hb hab
  obtain ⟨v₀, ⟨x₀, hx₀J, rfl⟩, hv₀⟩ :=
    exists_fixedPoint_of_continuousOn_affine hKne hKcomp hKconv hfK hfcont hfaff
  have hx₀_fix : x₀ * y = x₀ := Subtype.ext <|
    (hf_val x₀.val x₀.property).symm.trans hv₀
  let F : Set S := {z ∈ J | z * y = z}
  have hFJ : F = J := hJ.eq_of_subset (fun _ hz ↦ hz.1)
    ⟨⟨x₀, hx₀J, hx₀_fix⟩, fun s _ hz ↦ ⟨hJ.mul_mem s hz.1, by rw [mul_assoc, hz.2]⟩⟩
  exact (hFJ ▸ hx).2

/-- Every element of a minimal left ideal of a compact affine right topological semigroup is
idempotent. -/
theorem isIdempotentElem_of_mem_isMinimalLeftIdeal_affine {S : Set V} (hSne : S.Nonempty)
    (hScomp : IsCompact S) (hSconv : Convex ℝ S) [Semigroup S] [IsRightTopologicalSemigroup S]
    (hSaff : ∀ (x₁ x₂ y : S) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((⟨a • x₁.val + b • x₂.val, hSconv x₁.property x₂.property ha hb hab⟩ : S) * y).val =
        a • (x₁ * y).val + b • (x₂ * y).val)
    {J : Set S} (hJ : IsMinimalLeftIdeal S J) {x : S} (hx : x ∈ J) : IsIdempotentElem x :=
  mul_eq_left_of_isMinimalLeftIdeal_affine hSne hScomp hSconv hSaff hJ x hx x hx

/-- Every minimal left ideal of a compact affine right topological semigroup is a left-zero
semigroup. -/
theorem isLeftZeroSemigroup_of_isMinimalLeftIdeal_affine {S : Set V} (hSne : S.Nonempty)
    (hScomp : IsCompact S) (hSconv : Convex ℝ S) [Semigroup S] [IsRightTopologicalSemigroup S]
    (hSaff : ∀ (x₁ x₂ y : S) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((⟨a • x₁.val + b • x₂.val, hSconv x₁.property x₂.property ha hb hab⟩ : S) * y).val =
        a • (x₁ * y).val + b • (x₂ * y).val)
    {J : Set S} (hJ : IsMinimalLeftIdeal S J) : IsLeftZeroSemigroup hJ.isLeftIdeal.toSubsemigroup :=
  fun x y ↦ Subtype.ext <|
    mul_eq_left_of_isMinimalLeftIdeal_affine hSne hScomp hSconv hSaff hJ x.val x.property y.val
        y.property

/-- **Marrakchi's theorem** (convex subset form): in a compact affine right topological semigroup
`S ⊆ V`, every minimal idempotent `e : S` satisfies `e * x * e = e` for all `x : S`. -/
theorem mul_mul_eq_self_of_isMinimalIdempotentElem_affine {S : Set V} (hSne : S.Nonempty)
    (hScomp : IsCompact S) (hSconv : Convex ℝ S) [Semigroup S] [IsRightTopologicalSemigroup S]
    (hSaff : ∀ (x₁ x₂ y : S) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((⟨a • x₁.val + b • x₂.val, hSconv x₁.property x₂.property ha hb hab⟩ : S) * y).val =
        a • (x₁ * y).val + b • (x₂ * y).val)
    {e : S} (he : IsMinimalIdempotentElem e) (x : S) : e * x * e = e := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  exact (forall_isMinimalLeftIdeal_leftZero_iff_forall_isMinimalIdempotentElem_mul_mul_eq.mp
    fun _ hJ ↦ mul_eq_left_of_isMinimalLeftIdeal_affine hSne hScomp hSconv hSaff hJ) e he x

end AffineConvex

private theorem subsemigroup_right_affine {V : Type*} [AddCommGroup V] [Module ℝ V] [Semigroup V]
    [RightDistribClass V] [IsScalarTower ℝ V V] {S : Subsemigroup V}
    (hSconv : Convex ℝ (S : Set V)) (x₁ x₂ y : S) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ((⟨a • x₁.val + b • x₂.val, hSconv x₁.property x₂.property ha hb hab⟩ : S) * y).val =
      a • (x₁ * y).val + b • (x₂ * y).val := by
  change (a • x₁.val + b • x₂.val) * y.val = a • (x₁.val * y.val) + b • (x₂.val * y.val)
  rw [add_mul, smul_mul_assoc, smul_mul_assoc]

section SubsemigroupAffine

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
  [Semigroup V] [RightDistribClass V] [IsScalarTower ℝ V V]

/-- **Kennedy's lemma** for a nonempty compact convex right-topological subsemigroup
`S : Subsemigroup V`: every minimal left ideal `J ⊆ S` satisfies `x * y = x` for all `x, y ∈ J`. -/
theorem _root_.Subsemigroup.mul_eq_left_of_isMinimalLeftIdeal_affine {S : Subsemigroup V}
    (hSne : (S : Set V).Nonempty) (hScomp : IsCompact (S : Set V)) (hSconv : Convex ℝ (S : Set V))
    [IsRightTopologicalSemigroup S] {J : Set S} (hJ : IsMinimalLeftIdeal S J) :
    ∀ x ∈ J, ∀ y ∈ J, x * y = x := by
  let _ : Semigroup (S : Set V) := inferInstanceAs (Semigroup S)
  let _ : IsRightTopologicalSemigroup (S : Set V) := inferInstanceAs (IsRightTopologicalSemigroup S)
  exact Semigroup.mul_eq_left_of_isMinimalLeftIdeal_affine hSne hScomp hSconv
    (subsemigroup_right_affine hSconv) hJ

/-- Every element of a minimal left ideal of a nonempty compact convex right-topological
subsemigroup `S : Subsemigroup V` is idempotent. -/
theorem _root_.Subsemigroup.isIdempotentElem_of_mem_isMinimalLeftIdeal_affine {S : Subsemigroup V}
    (hSne : (S : Set V).Nonempty) (hScomp : IsCompact (S : Set V)) (hSconv : Convex ℝ (S : Set V))
    [IsRightTopologicalSemigroup S] {J : Set S} (hJ : IsMinimalLeftIdeal S J) {x : S}
    (hx : x ∈ J) : IsIdempotentElem x := by
  let _ : Semigroup (S : Set V) := inferInstanceAs (Semigroup S)
  let _ : IsRightTopologicalSemigroup (S : Set V) := inferInstanceAs (IsRightTopologicalSemigroup S)
  exact Semigroup.isIdempotentElem_of_mem_isMinimalLeftIdeal_affine hSne hScomp hSconv
    (subsemigroup_right_affine hSconv) hJ hx

/-- Every minimal left ideal of a nonempty compact convex right-topological subsemigroup
`S : Subsemigroup V` is a left-zero semigroup. -/
theorem _root_.Subsemigroup.isLeftZeroSemigroup_of_isMinimalLeftIdeal_affine {S : Subsemigroup V}
    (hSne : (S : Set V).Nonempty) (hScomp : IsCompact (S : Set V)) (hSconv : Convex ℝ (S : Set V))
    [IsRightTopologicalSemigroup S] {J : Set S} (hJ : IsMinimalLeftIdeal S J) :
    IsLeftZeroSemigroup hJ.isLeftIdeal.toSubsemigroup := by
  let _ : Semigroup (S : Set V) := inferInstanceAs (Semigroup S)
  let _ : IsRightTopologicalSemigroup (S : Set V) := inferInstanceAs (IsRightTopologicalSemigroup S)
  exact Semigroup.isLeftZeroSemigroup_of_isMinimalLeftIdeal_affine hSne hScomp hSconv
    (subsemigroup_right_affine hSconv) hJ

/-- **Marrakchi's theorem** for a nonempty compact convex right-topological subsemigroup
`S : Subsemigroup V`: every minimal idempotent `e : S` satisfies `e * x * e = e` for all
`x : S`. -/
theorem _root_.Subsemigroup.mul_mul_eq_self_of_isMinimalIdempotentElem_affine {S : Subsemigroup V}
    (hSne : (S : Set V).Nonempty) (hScomp : IsCompact (S : Set V)) (hSconv : Convex ℝ (S : Set V))
    [IsRightTopologicalSemigroup S] {e : S} (he : IsMinimalIdempotentElem e) (x : S) :
    e * x * e = e := by
  let _ : Semigroup (S : Set V) := inferInstanceAs (Semigroup S)
  let _ : IsRightTopologicalSemigroup (S : Set V) := inferInstanceAs (IsRightTopologicalSemigroup S)
  exact Semigroup.mul_mul_eq_self_of_isMinimalIdempotentElem_affine hSne hScomp hSconv
    (subsemigroup_right_affine hSconv) he x

end SubsemigroupAffine

end MarrakchiAndKennedy

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive and negative witnesses for `IdempotentLE`, `IsMinimalIdempotentElem`,
`IdempotentSim`, and `IsMinimalClosedLeftIdeal` on `ℤ` and `RightZeroSemigroup (Fin 2)`. -/
theorem exists_nontrivial_compactRightTopological_witnesses :
    (IdempotentLE (0 : ℤ) 1 ∧ ¬ IdempotentLE (1 : ℤ) 0) ∧
      (IsMinimalIdempotentElem (0 : ℤ) ∧ ¬ IsMinimalIdempotentElem (1 : ℤ)) ∧
      ((⟨0⟩ : RightZeroSemigroup (Fin 2)) ≠ ⟨1⟩ ∧
        IdempotentSim (⟨0⟩ : RightZeroSemigroup (Fin 2)) ⟨1⟩ ∧
        ¬ IdempotentSim (0 : ℤ) 1) ∧
      ∃ (S : Type) (_ : Semigroup S) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
        (_ : IsRightTopologicalSemigroup S) (_ : Nontrivial S) (J : Set S),
        IsMinimalClosedLeftIdeal S J ∧ ¬ IsMinimalClosedLeftIdeal S (Set.univ : Set S) := by
  let _ : TopologicalSpace (RightZeroSemigroup (Fin 2)) := ⊥
  have _ : DiscreteTopology (RightZeroSemigroup (Fin 2)) := ⟨rfl⟩
  have _ : IsRightTopologicalSemigroup (RightZeroSemigroup (Fin 2)) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have h0_idem : IsIdempotentElem (0 : ℤ) := by norm_num [IsIdempotentElem]
  have h0_min : IsMinimalIdempotentElem (0 : ℤ) :=
    ⟨h0_idem, fun f _ hle ↦ by simpa using hle.1.symm⟩
  have hJ_min : IsMinimalClosedLeftIdeal (RightZeroSemigroup (Fin 2)) ({⟨0⟩} : Set _) := by
    refine ⟨⟨singleton_nonempty _, fun s p hp ↦ ?_⟩, isClosed_discrete _, fun K hKJ hK _ ↦ ?_⟩
    · rw [mem_singleton_iff.mp hp, RightZeroSemigroup.mul_eq]
      exact mem_singleton _
    · obtain ⟨x, hxK⟩ := hK.nonempty
      rw [mem_singleton_iff.mp (hKJ hxK)] at hxK
      exact Subset.antisymm hKJ (singleton_subset_iff.mpr hxK)
  have huniv_not : ¬ IsMinimalClosedLeftIdeal (RightZeroSemigroup (Fin 2))
      (Set.univ : Set (RightZeroSemigroup (Fin 2))) := fun h ↦ by
    have heq := h.eq_of_subset (subset_univ _) hJ_min.isLeftIdeal hJ_min.isClosed
    have h1 : (⟨1⟩ : RightZeroSemigroup (Fin 2)) ∈ ({⟨0⟩} : Set _) := heq ▸ mem_univ _
    exact absurd (congrArg RightZeroSemigroup.val (mem_singleton_iff.mp h1)) (by decide)
  refine ⟨⟨by simp, fun h ↦ by simp at h⟩,
    ⟨h0_min, fun h ↦ absurd (h.eq_of_idempotentLE h0_idem (by simp)) (by norm_num)⟩,
    ⟨fun h ↦ absurd (congrArg RightZeroSemigroup.val h) (by decide), ⟨rfl, rfl⟩,
      fun h ↦ by simp at h⟩,
    RightZeroSemigroup (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, {⟨0⟩}, hJ_min, huniv_not⟩

end Witnesses

end Semigroup

end
