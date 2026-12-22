module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultraspaces and the Steiner–Fröhlich Representation of $T_1$ Topologies

This module develops the theory of **ultraspaces** (maximal non-discrete topologies, or atoms of
`TopologicalSpace X` in Mathlib's coarser-is-larger lattice order) and the **Steiner–Fröhlich
representation theorem** for $T_1$ topologies under standard Lean axioms, following G. Fröhlich
(1964) and A. K. Steiner (1966).

## Lattice order convention

In Mathlib's `CompleteLattice (TopologicalSpace X)`:
- `⊥` is the **discrete** topology (finest: every subset is open),
- `⊤` is the **indiscrete** topology (coarsest: only `∅` and `Set.univ` are open), and
- `t₁ ≤ t₂` means `t₁` is **finer** than `t₂` (`t₂.IsOpen S → t₁.IsOpen S`).

Consequently, classical lattice *infima* (intersections of families of open sets, i.e., coarsest
common coarsenings / finest common coarsenings depending on orientation) in literature where the
discrete topology is the top element correspond to Mathlib's supremum `sSup`: a set $S$ is open in
`sSup T` if and only if $S$ is open in every $t \in T$ (`isOpen_sSup_iff`). Dualizing classical
coatom terminology accordingly, ultraspaces other than `⊥` are **atoms** (`IsAtom`) of
`TopologicalSpace X`.

## Main declarations

- `TopologicalSpace.ultraspace`: the ultraspace topology attached to a basepoint `x: X` and an
  ultrafilter `U: Ultrafilter X`, with open sets `{S: Set X | x ∈ S → S ∈ U}`.
- `TopologicalSpace.ultraspace_def`, `TopologicalSpace.isOpen_ultraspace_iff`,
  `TopologicalSpace.isClosed_ultraspace_iff`, `TopologicalSpace.isClosed_ultraspace_iff_mem_imp`,
  `TopologicalSpace.isOpen_singleton_ultraspace_of_ne`,
  `TopologicalSpace.isOpen_singleton_ultraspace_self_iff`,
  `TopologicalSpace.ultraspace_pure_self`, `TopologicalSpace.ultraspace_eq_bot_iff`,
  `TopologicalSpace.nhds_ultraspace_eq`, `TopologicalSpace.nhds_ultraspace_eq_pure_of_ne`,
  `TopologicalSpace.ultraspace_le_iff`: complete structural API for ultraspaces.
- `TopologicalSpace.eq_bot_or_eq_ultraspace_of_le`,
  `TopologicalSpace.bot_lt_ultraspace_of_ne_pure`,
  `TopologicalSpace.bot_lt_ultraspace_of_le_cofinite`,
  `TopologicalSpace.isAtom_ultraspace_of_ne_pure`,
  `TopologicalSpace.isAtom_ultraspace_of_le_cofinite`: atom property in `TopologicalSpace X`.
- `TopologicalSpace.IsFreeUltraspace`, `TopologicalSpace.isFreeUltraspace_def`,
  `TopologicalSpace.isFreeUltraspace_iff`, `TopologicalSpace.isFreeUltraspace_ultraspace_iff`,
  `TopologicalSpace.t1Space_ultraspace_of_le_cofinite`,
  `TopologicalSpace.t2Space_ultraspace_of_le_cofinite`,
  `TopologicalSpace.T1Space.of_isFreeUltraspace`,
  `TopologicalSpace.T2Space.of_isFreeUltraspace`,
  `TopologicalSpace.finite_not_isOpen_singleton_of_sSup_finite_ultraspace`,
  `TopologicalSpace.finite_not_isOpen_singleton_of_sSup_finite_isFreeUltraspace`: free
  ultraspaces, Hausdorff separation, and finite suprema.
- `TopologicalSpace.eq_sSup_ultraspace`,
  `TopologicalSpace.eq_sSup_isFreeUltraspace_of_t1Space`,
  `TopologicalSpace.t1Space_iff_eq_sSup_isFreeUltraspace`,
  `TopologicalSpace.nonempty_isFreeUltraspace_le_cofinite`,
  `TopologicalSpace.nonempty_isFreeUltraspace_le_cofiniteTopology_nat`: the Steiner–Fröhlich
  representation of $T_1$ topologies as suprema of free ultraspaces, together with non-vacuity
  witnesses for `TopologicalSpace.cofinite` on any infinite type and on `ℕ`.

## Source correspondence

- Literature: G. Fröhlich, *Das Halbordnungssystem der topologischen Räume auf einer Menge*,
  Math. Ann. **156** (1964), 79–95; A. K. Steiner, *The lattice of topologies: Structure and
  complementation*, Trans. Amer. Math. Soc. **122** (1966), 379–398, §1.1.
- `TopologicalSpace.ultraspace`,
  `TopologicalSpace.ultraspace_def`, `TopologicalSpace.IsFreeUltraspace`,
  `TopologicalSpace.isFreeUltraspace_def`, `TopologicalSpace.isFreeUltraspace_iff`.
- `TopologicalSpace.isOpen_ultraspace_iff`,
  `TopologicalSpace.isClosed_ultraspace_iff`, `TopologicalSpace.isClosed_ultraspace_iff_mem_imp`,
  `TopologicalSpace.isOpen_singleton_ultraspace_of_ne`,
  `TopologicalSpace.isOpen_singleton_ultraspace_self_iff`,
  `TopologicalSpace.ultraspace_pure_self`, `TopologicalSpace.ultraspace_eq_bot_iff`,
  `TopologicalSpace.nhds_ultraspace_eq`, `TopologicalSpace.nhds_ultraspace_eq_pure_of_ne`,
  `TopologicalSpace.ultraspace_le_iff`.
-
  `TopologicalSpace.eq_bot_or_eq_ultraspace_of_le`,
  `TopologicalSpace.bot_lt_ultraspace_of_ne_pure`,
  `TopologicalSpace.bot_lt_ultraspace_of_le_cofinite`,
  `TopologicalSpace.isAtom_ultraspace_of_ne_pure`,
  `TopologicalSpace.isAtom_ultraspace_of_le_cofinite`,
  `TopologicalSpace.t1Space_ultraspace_of_le_cofinite`,
  `TopologicalSpace.t2Space_ultraspace_of_le_cofinite`,
  `TopologicalSpace.T1Space.of_isFreeUltraspace`,
  `TopologicalSpace.T2Space.of_isFreeUltraspace`,
  `TopologicalSpace.isFreeUltraspace_ultraspace_iff`,
  `TopologicalSpace.finite_not_isOpen_singleton_of_sSup_finite_isFreeUltraspace`.
- `TopologicalSpace.eq_sSup_ultraspace`,
  `TopologicalSpace.eq_sSup_isFreeUltraspace_of_t1Space`,
  `TopologicalSpace.t1Space_iff_eq_sSup_isFreeUltraspace`,
  `TopologicalSpace.nonempty_isFreeUltraspace_le_cofiniteTopology_nat`.

## References

* Jiri Adamek, Miroslav Husek, Jiri Rosicky, Walter Tholen, *Smallness in Topology*,
  arXiv:2302.00050 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace TopologicalSpace

universe u

section Basic

variable {X : Type u}

/-- The **ultraspace** topology on `X` associated with a point `x : X` and an ultrafilter
`U : Ultrafilter X`. A subset `S : Set X` is open if and only if `x ∈ S` implies `S ∈ U`; in
particular, every subset not containing `x` is open, so every point `y ≠ x` is isolated. -/
@[implicit_reducible]
def ultraspace (x : X) (U : Ultrafilter X) : TopologicalSpace X where
  IsOpen S := x ∈ S → S ∈ U
  isOpen_univ _ := Filter.univ_mem
  isOpen_inter _ _ h₁ h₂ hx := Filter.inter_mem (h₁ hx.1) (h₂ hx.2)
  isOpen_sUnion _ h𝒜 hx :=
    let ⟨S, hS𝒜, hxS⟩ := hx
    Filter.mem_of_superset (h𝒜 S hS𝒜 hxS) (Set.subset_sUnion_of_mem hS𝒜)

/-- Explicit constructor characterization of `TopologicalSpace.ultraspace`. -/
theorem ultraspace_def (x : X) (U : Ultrafilter X) :
    ultraspace x U =
      { IsOpen := fun S ↦ x ∈ S → S ∈ U
        isOpen_univ := fun _ ↦ Filter.univ_mem
        isOpen_inter := fun _ _ h₁ h₂ hx ↦ Filter.inter_mem (h₁ hx.1) (h₂ hx.2)
        isOpen_sUnion := fun _ h𝒜 hx ↦
          let ⟨S, hS𝒜, hxS⟩ := hx
          Filter.mem_of_superset (h𝒜 S hS𝒜 hxS) (Set.subset_sUnion_of_mem hS𝒜) } := by
  rfl

/-- A set `S` is open in `ultraspace x U` if and only if `x ∈ S` implies `S ∈ U`. -/
@[simp]
theorem isOpen_ultraspace_iff {x : X} {U : Ultrafilter X} {S : Set X} :
    (ultraspace x U).IsOpen S ↔ (x ∈ S → S ∈ U) :=
  Iff.rfl

/-- A set `S` is closed in `ultraspace x U` if and only if `x ∉ S` implies `Sᶜ ∈ U`. -/
@[simp]
theorem isClosed_ultraspace_iff {x : X} {U : Ultrafilter X} {S : Set X} :
    @IsClosed X (ultraspace x U) S ↔ (x ∉ S → Sᶜ ∈ U) := by
  let _ : TopologicalSpace X := ultraspace x U
  exact isOpen_compl_iff.symm.trans isOpen_ultraspace_iff

/-- Because `U` is an ultrafilter, a set `S` is closed in `ultraspace x U` if and only if
`S ∈ U` implies `x ∈ S`. -/
theorem isClosed_ultraspace_iff_mem_imp {x : X} {U : Ultrafilter X} {S : Set X} :
    @IsClosed X (ultraspace x U) S ↔ (S ∈ U → x ∈ S) := by
  rw [isClosed_ultraspace_iff, Ultrafilter.compl_mem_iff_notMem]
  tauto

/-- Every singleton `{y}` distinct from the basepoint `x` is open in `ultraspace x U`. -/
theorem isOpen_singleton_ultraspace_of_ne {x y : X} (U : Ultrafilter X) (hy : y ≠ x) :
    (ultraspace x U).IsOpen {y} :=
  isOpen_ultraspace_iff.mpr fun hxy ↦ False.elim (hy (Set.mem_singleton_iff.mp hxy).symm)

/-- The basepoint singleton `{x}` is open in `ultraspace x U` if and only if `U = pure x`. -/
theorem isOpen_singleton_ultraspace_self_iff {x : X} {U : Ultrafilter X} :
    (ultraspace x U).IsOpen {x} ↔ U = pure x := by
  rw [isOpen_ultraspace_iff]
  refine ⟨fun h ↦ Ultrafilter.coe_inj.mp (Filter.ext fun S ↦ ?_),
    fun h _ ↦ h ▸ Filter.mem_pure.mpr (Set.mem_singleton x)⟩
  have hxU : ({x} : Set X) ∈ (U : Filter X) := h (Set.mem_singleton x)
  simp only [Ultrafilter.coe_pure, Filter.mem_pure]
  refine ⟨fun hSU ↦ ?_, fun hxS ↦ Filter.mem_of_superset hxU (Set.singleton_subset_iff.mpr hxS)⟩
  by_contra hnot
  have hempty : S ∩ {x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzS, hzx⟩ ↦
    hnot ((Set.mem_singleton_iff.mp hzx) ▸ hzS)
  exact Filter.empty_notMem (U : Filter X) (hempty ▸ Filter.inter_mem hSU hxU)

/-- The ultraspace attached to `x` and the principal ultrafilter `pure x` is the discrete topology
`⊥`. -/
@[simp]
theorem ultraspace_pure_self (x : X) : ultraspace x (pure x) = ⊥ := by
  let _ : TopologicalSpace X := ⊥
  have _ : DiscreteTopology X := ⟨rfl⟩
  ext S
  exact iff_of_true (isOpen_ultraspace_iff.mpr fun hx ↦ Filter.mem_pure.mpr hx) (isOpen_discrete S)

/-- An ultraspace `ultraspace x U` equals the discrete topology `⊥` if and only if `U = pure x`. -/
theorem ultraspace_eq_bot_iff {x : X} {U : Ultrafilter X} :
    ultraspace x U = ⊥ ↔ U = pure x := by
  let _ : TopologicalSpace X := ⊥
  have _ : DiscreteTopology X := ⟨rfl⟩
  exact ⟨fun h ↦ isOpen_singleton_ultraspace_self_iff.mp (h ▸ isOpen_discrete {x}),
    fun h ↦ h ▸ ultraspace_pure_self x⟩

/-- In `ultraspace x U`, the neighborhood filter of the basepoint `x` is `(U : Filter X) ⊔ pure x`.
In Mathlib's filter lattice, a set belongs to `(U : Filter X) ⊔ pure x` if and only if it belongs
to `U` and contains `x`. -/
theorem nhds_ultraspace_eq (x : X) (U : Ultrafilter X) :
    @nhds X (ultraspace x U) x = (U : Filter X) ⊔ pure x := by
  let _ : TopologicalSpace X := ultraspace x U
  ext S
  rw [mem_nhds_iff, Filter.mem_sup, Filter.mem_pure]
  exact ⟨fun ⟨V, hVS, hVo, hxV⟩ ↦ ⟨Filter.mem_of_superset (isOpen_ultraspace_iff.mp hVo hxV) hVS,
      hVS hxV⟩,
    fun ⟨hSU, hxS⟩ ↦ ⟨S, Subset.rfl, isOpen_ultraspace_iff.mpr fun _ ↦ hSU, hxS⟩⟩

/-- In `ultraspace x U`, every point `y ≠ x` is isolated, so its neighborhood filter is `pure y`. -/
theorem nhds_ultraspace_eq_pure_of_ne {x y : X} (U : Ultrafilter X) (hy : y ≠ x) :
    @nhds X (ultraspace x U) y = pure y := by
  let _ : TopologicalSpace X := ultraspace x U
  apply le_antisymm _ (pure_le_nhds y)
  rw [Filter.le_pure_iff]
  exact IsOpen.mem_nhds (isOpen_singleton_ultraspace_of_ne U hy) (Set.mem_singleton y)

/-- In Mathlib's coarser-is-larger order on `TopologicalSpace X`, `ultraspace x U ≤ t`
(`ultraspace x U` is finer than `t`) if and only if the ultrafilter `U` converges to `x` in `t`,
i.e., `(U : Filter X) ≤ @nhds X t x`. -/
theorem ultraspace_le_iff {x : X} {U : Ultrafilter X} {t : TopologicalSpace X} :
    ultraspace x U ≤ t ↔ (U : Filter X) ≤ @nhds X t x := by
  let _ : TopologicalSpace X := t
  rw [TopologicalSpace.le_def, le_nhds_iff]
  exact ⟨fun h S hxS hS ↦ isOpen_ultraspace_iff.mp (h S hS) hxS,
    fun h S hS ↦ isOpen_ultraspace_iff.mpr fun hxS ↦ h S hxS hS⟩

end Basic

section Atom

variable {X : Type u}

private lemma ne_pure_of_le_cofinite {U : Ultrafilter X}
    (hU : (U : Filter X) ≤ Filter.cofinite) (x : X) : U ≠ pure x := by
  rintro rfl
  have hcompl : ({x} : Set X)ᶜ ∈ (pure x : Filter X) :=
    hU (Set.finite_singleton x).compl_mem_cofinite
  exact hcompl rfl

/-- Any topology `t` finer than or equal to `ultraspace x U` (`t ≤ ultraspace x U`) is either the
discrete topology `⊥` or `ultraspace x U` itself. -/
theorem eq_bot_or_eq_ultraspace_of_le {x : X} {U : Ultrafilter X} {t : TopologicalSpace X}
    (ht : t ≤ ultraspace x U) : t = ⊥ ∨ t = ultraspace x U := by
  by_cases hx : t.IsOpen {x}
  · left
    refine eq_bot_of_singletons_open fun y ↦ ?_
    by_cases hyx : y = x
    · exact hyx ▸ hx
    · exact IsOpen.mono (isOpen_singleton_ultraspace_of_ne U hyx) ht
  · right
    refine le_antisymm ht (TopologicalSpace.le_def.mpr fun S hS ↦ isOpen_ultraspace_iff.mpr ?_)
    intro hxS
    by_contra hSU
    have hcompl : Sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hSU
    have hunion : (ultraspace x U).IsOpen (Sᶜ ∪ {x}) :=
      isOpen_ultraspace_iff.mpr fun _ ↦ Filter.mem_of_superset hcompl Set.subset_union_left
    have hinter : t.IsOpen (S ∩ (Sᶜ ∪ {x})) := t.isOpen_inter _ _ hS (IsOpen.mono hunion ht)
    have hEq : S ∩ (Sᶜ ∪ {x}) = {x} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hzS, hz⟩ ↦ hz.resolve_left (not_not.mpr hzS), fun hzx ↦ ⟨hzx ▸ hxS, Or.inr hzx⟩⟩
    exact hx (hEq ▸ hinter)

/-- Whenever `U ≠ pure x`, `ultraspace x U` is strictly coarser than the discrete topology `⊥`. -/
theorem bot_lt_ultraspace_of_ne_pure {x : X} {U : Ultrafilter X} (hU : U ≠ pure x) :
    ⊥ < ultraspace x U :=
  bot_lt_iff_ne_bot.mpr (ultraspace_eq_bot_iff.not.mpr hU)

/-- For any ultrafilter `U` finer than `Filter.cofinite` and any basepoint `x : X`,
`ultraspace x U` is strictly coarser than the discrete topology `⊥`. -/
theorem bot_lt_ultraspace_of_le_cofinite (x : X) {U : Ultrafilter X}
    (hU : (U : Filter X) ≤ Filter.cofinite) : ⊥ < ultraspace x U :=
  bot_lt_ultraspace_of_ne_pure (ne_pure_of_le_cofinite hU x)

/-- Whenever `U ≠ pure x`, `ultraspace x U` is an atom in the complete lattice
`TopologicalSpace X`. -/
theorem isAtom_ultraspace_of_ne_pure {x : X} {U : Ultrafilter X} (hU : U ≠ pure x) :
    IsAtom (ultraspace x U) :=
  ⟨ultraspace_eq_bot_iff.not.mpr hU,
    fun _ ht ↦ (eq_bot_or_eq_ultraspace_of_le ht.le).resolve_right ht.ne⟩

/-- For any ultrafilter `U` finer than `Filter.cofinite` and any basepoint `x : X`,
`ultraspace x U` is an atom in `TopologicalSpace X`. -/
theorem isAtom_ultraspace_of_le_cofinite (x : X) {U : Ultrafilter X}
    (hU : (U : Filter X) ≤ Filter.cofinite) : IsAtom (ultraspace x U) :=
  isAtom_ultraspace_of_ne_pure (ne_pure_of_le_cofinite hU x)

end Atom

section FreeUltraspace

variable {X : Type u}

/-- A topology `t` on `X` is a **free ultraspace** if `t = ultraspace x U` for some basepoint
`x : X` and some free (non-principal) ultrafilter `U : Ultrafilter X`, i.e., an ultrafilter finer
than `Filter.cofinite`. -/
def IsFreeUltraspace (t : TopologicalSpace X) : Prop :=
  ∃ (x : X) (U : Ultrafilter X), (U : Filter X) ≤ Filter.cofinite ∧ t = ultraspace x U

/-- Explicit definitional equality for `TopologicalSpace.IsFreeUltraspace`. -/
theorem isFreeUltraspace_def (t : TopologicalSpace X) :
    IsFreeUltraspace t =
      (∃ (x : X) (U : Ultrafilter X), (U : Filter X) ≤ Filter.cofinite ∧ t = ultraspace x U) := by
  rfl

/-- Equivalence characterization of `TopologicalSpace.IsFreeUltraspace`. -/
theorem isFreeUltraspace_iff {t : TopologicalSpace X} :
    IsFreeUltraspace t ↔
      ∃ (x : X) (U : Ultrafilter X), (U : Filter X) ≤ Filter.cofinite ∧ t = ultraspace x U :=
  Iff.rfl

/-- Every ultraspace attached to a free ultrafilter (`U ≤ Filter.cofinite`) satisfies the $T_1$
separation axiom. -/
theorem t1Space_ultraspace_of_le_cofinite (x : X) {U : Ultrafilter X}
    (hU : (U : Filter X) ≤ Filter.cofinite) : @T1Space X (ultraspace x U) :=
  @T1Space.mk X (ultraspace x U) fun y ↦
    isClosed_ultraspace_iff.mpr fun _ ↦ hU (Set.finite_singleton y).compl_mem_cofinite

/-- Every ultraspace attached to a free ultrafilter (`U ≤ Filter.cofinite`) is Hausdorff ($T_2$). -/
theorem t2Space_ultraspace_of_le_cofinite (x : X) {U : Ultrafilter X}
    (hU : (U : Filter X) ≤ Filter.cofinite) : @T2Space X (ultraspace x U) := by
  refine @T2Space.mk X (ultraspace x U) fun a b hab ↦ ?_
  by_cases ha : a = x
  · have hb : b ≠ x := fun hbx ↦ hab (ha.trans hbx.symm)
    exact ⟨{b}ᶜ, {b},
      isOpen_ultraspace_iff.mpr fun _ ↦ hU (Set.finite_singleton b).compl_mem_cofinite,
      isOpen_singleton_ultraspace_of_ne U hb, hab, Set.mem_singleton b, disjoint_compl_left⟩
  · exact ⟨{a}, {a}ᶜ, isOpen_singleton_ultraspace_of_ne U ha,
      isOpen_ultraspace_iff.mpr fun _ ↦ hU (Set.finite_singleton a).compl_mem_cofinite,
      Set.mem_singleton a, hab.symm, disjoint_compl_right⟩

/-- Every free ultraspace satisfies the $T_1$ separation axiom. -/
theorem T1Space.of_isFreeUltraspace {t : TopologicalSpace X} (ht : IsFreeUltraspace t) :
    @T1Space X t :=
  let ⟨x, _, hU, hEq⟩ := ht
  hEq ▸ t1Space_ultraspace_of_le_cofinite x hU

/-- Every free ultraspace is a Hausdorff ($T_2$) space. -/
theorem T2Space.of_isFreeUltraspace {t : TopologicalSpace X} (ht : IsFreeUltraspace t) :
    @T2Space X t :=
  let ⟨x, _, hU, hEq⟩ := ht
  hEq ▸ t2Space_ultraspace_of_le_cofinite x hU

/-- An ultraspace `ultraspace x U` is a free ultraspace if and only if `U` is finer than
`Filter.cofinite`. -/
theorem isFreeUltraspace_ultraspace_iff {x : X} {U : Ultrafilter X} :
    IsFreeUltraspace (ultraspace x U) ↔ (U : Filter X) ≤ Filter.cofinite := by
  refine ⟨?_, fun hU ↦ ⟨x, U, hU, rfl⟩⟩
  rintro ⟨x', U', hU', hEq⟩
  have hnotOpen' : ¬ (ultraspace x' U').IsOpen {x'} :=
    isOpen_singleton_ultraspace_self_iff.not.mpr (ne_pure_of_le_cofinite hU' x')
  have hxx' : x' = x := by
    by_contra hne
    exact hnotOpen' (hEq ▸ isOpen_singleton_ultraspace_of_ne U hne)
  subst hxx'
  have hxnotMem : ({x'} : Set X) ∉ U :=
    fun hxU ↦ hnotOpen' (hEq ▸ isOpen_ultraspace_iff.mpr fun _ ↦ hxU)
  have hxcompl : ({x'} : Set X)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hxnotMem
  intro S hScof
  have hSU' : S ∪ {x'} ∈ U' := Filter.mem_of_superset (hU' hScof) Set.subset_union_left
  have hOpen : (ultraspace x' U).IsOpen (S ∪ {x'}) :=
    hEq.symm ▸ isOpen_ultraspace_iff.mpr fun _ ↦ hSU'
  have hSU : S ∪ {x'} ∈ U := isOpen_ultraspace_iff.mp hOpen (Or.inr rfl)
  refine Filter.mem_of_superset (Filter.inter_mem hSU hxcompl) ?_
  rintro z ⟨hz | rfl, hzx⟩
  · exact hz
  · exact False.elim (hzx rfl)

/-- In the supremum `sSup M` of a finite family `M` of ultraspaces on `X`, at most finitely many
singletons fail to be open. -/
theorem finite_not_isOpen_singleton_of_sSup_finite_ultraspace
    {M : Set (TopologicalSpace X)} (hM : M.Finite)
    (hultra : ∀ t ∈ M, ∃ x U, t = ultraspace x U) :
    {x : X | ¬ (sSup M).IsOpen {x}}.Finite := by
  have hsub : {x : X | ¬ (sSup M).IsOpen {x}} ⊆ ⋃ t ∈ M, {x : X | ¬ t.IsOpen {x}} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    have hx' : ¬ ∀ t ∈ M, IsOpen[t] {x} := fun hall ↦ hx (isOpen_sSup_iff.mpr hall)
    push Not at hx'
    rcases hx' with ⟨t, htM, htx⟩
    exact Set.mem_biUnion htM htx
  refine (hM.biUnion fun t htM ↦ ?_).subset hsub
  rcases hultra t htM with ⟨x₀, U, rfl⟩
  refine (Set.finite_singleton x₀).subset fun x hx ↦ ?_
  by_contra hne
  exact hx (isOpen_singleton_ultraspace_of_ne U hne)

/-- In the supremum `sSup M` of a finite family `M` of free ultraspaces on `X`, at most finitely
many singletons fail to be open. -/
theorem finite_not_isOpen_singleton_of_sSup_finite_isFreeUltraspace
    {M : Set (TopologicalSpace X)} (hM : M.Finite) (hfree : ∀ t ∈ M, IsFreeUltraspace t) :
    {x : X | ¬ (sSup M).IsOpen {x}}.Finite :=
  finite_not_isOpen_singleton_of_sSup_finite_ultraspace hM fun t htM ↦
    let ⟨x, U, _, hEq⟩ := hfree t htM
    ⟨x, U, hEq⟩

end FreeUltraspace

section SteinerFrohlich

variable {X : Type u}

/-- Every topology `t` on `X` equals the supremum (`sSup` in Mathlib's coarser-is-larger lattice
order) of all ultraspaces finer than or equal to `t`. -/
theorem eq_sSup_ultraspace (t : TopologicalSpace X) :
    t = sSup {u : TopologicalSpace X | (∃ x U, u = ultraspace x U) ∧ u ≤ t} := by
  refine le_antisymm ?_ (sSup_le fun _ hu ↦ hu.2)
  let _ : TopologicalSpace X := t
  refine TopologicalSpace.le_def.mpr fun S hS ↦ isOpen_iff_mem_nhds.mpr fun x hxS ↦ ?_
  refine Filter.mem_iff_ultrafilter.mpr fun U hU ↦ ?_
  have hmem : ultraspace x U ∈ {u : TopologicalSpace X | (∃ x U, u = ultraspace x U) ∧ u ≤ t} :=
    ⟨⟨x, U, rfl⟩, ultraspace_le_iff.mpr hU⟩
  exact isOpen_ultraspace_iff.mp (isOpen_sSup_iff.mp hS _ hmem) hxS

/-- **Steiner–Fröhlich representation (forward direction)**: every $T_1$ topology `t` on `X`
equals the supremum (`sSup`) of all free ultraspaces finer than or equal to `t`. -/
theorem eq_sSup_isFreeUltraspace_of_t1Space (t : TopologicalSpace X) (ht : @T1Space X t) :
    t = sSup {u : TopologicalSpace X | IsFreeUltraspace u ∧ u ≤ t} := by
  refine le_antisymm ?_ (sSup_le fun _ hu ↦ hu.2)
  let _ : TopologicalSpace X := t
  have _ : T1Space X := ht
  refine TopologicalSpace.le_def.mpr fun S hS ↦ isOpen_iff_mem_nhds.mpr fun x hxS ↦ ?_
  refine Filter.mem_iff_ultrafilter.mpr fun U hU ↦ ?_
  rcases Ultrafilter.le_cofinite_or_eq_pure U with hcof | ⟨y, rfl⟩
  · have hmem : ultraspace x U ∈ {u : TopologicalSpace X | IsFreeUltraspace u ∧ u ≤ t} :=
      ⟨⟨x, U, hcof, rfl⟩, ultraspace_le_iff.mpr hU⟩
    exact isOpen_ultraspace_iff.mp (isOpen_sSup_iff.mp hS _ hmem) hxS
  · exact (pure_le_nhds_iff.mp hU).symm ▸ Filter.mem_pure.mpr hxS

private lemma t1Space_sSup {T : Set (TopologicalSpace X)} (hT : ∀ u ∈ T, @T1Space X u) :
    @T1Space X (sSup T) :=
  @T1Space.mk X (sSup T) fun x ↦ isClosed_sSup_iff.mpr fun u hu ↦ @T1Space.t1 X u (hT u hu) x

/-- **Steiner–Fröhlich theorem**: a topology `t` on `X` satisfies the $T_1$ separation axiom if and
only if `t` equals the supremum (`sSup`) of all free ultraspaces finer than or equal to `t`. -/
theorem t1Space_iff_eq_sSup_isFreeUltraspace (t : TopologicalSpace X) :
    @T1Space X t ↔ t = sSup {u : TopologicalSpace X | IsFreeUltraspace u ∧ u ≤ t} :=
  ⟨eq_sSup_isFreeUltraspace_of_t1Space t,
    fun h ↦ h ▸ t1Space_sSup fun _ hu ↦ T1Space.of_isFreeUltraspace hu.1⟩

/-- On any infinite type `X`, there exists a non-discrete free ultraspace finer than or equal to
the cofinite topology `TopologicalSpace.cofinite`. -/
theorem nonempty_isFreeUltraspace_le_cofinite (X : Type u) [Infinite X] :
    ∃ u : TopologicalSpace X, IsFreeUltraspace u ∧ u ≤ TopologicalSpace.cofinite ∧ u ≠ ⊥ := by
  rcases (inferInstance : Nonempty X) with ⟨x₀⟩
  let U : Ultrafilter X := Filter.hyperfilter X
  have hU : (U : Filter X) ≤ Filter.cofinite := Filter.hyperfilter_le_cofinite
  refine ⟨ultraspace x₀ U, ⟨x₀, U, hU, rfl⟩, ?_,
    (bot_lt_ultraspace_of_le_cofinite x₀ hU).ne'⟩
  exact TopologicalSpace.le_def.mpr fun S hS ↦
    isOpen_ultraspace_iff.mpr fun hx₀S ↦ hU (Filter.mem_cofinite.mpr (hS ⟨x₀, hx₀S⟩))

/-- Concrete non-vacuity witness on `ℕ`: there exists a non-discrete free ultraspace finer than or
equal to the cofinite topology `TopologicalSpace.cofinite` on `ℕ`. -/
theorem nonempty_isFreeUltraspace_le_cofiniteTopology_nat :
    ∃ u : TopologicalSpace ℕ, IsFreeUltraspace u ∧ u ≤ TopologicalSpace.cofinite ∧ u ≠ ⊥ :=
  nonempty_isFreeUltraspace_le_cofinite ℕ

end SteinerFrohlich

end TopologicalSpace
