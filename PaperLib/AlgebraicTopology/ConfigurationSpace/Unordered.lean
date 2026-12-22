module

public import PaperLib.AlgebraicTopology.Operad.Configuration
public import PaperLib.Topology.Constructions.Sym.Configuration

/-!
# Coordinate-Free Unordered Configuration Spaces and Symmetric-Group Coverings

Given a type `X` and an indexing type `I`, the coordinate-free ordered configuration space
`OrderedConfigurationSpace X I` carries a free left action of `Equiv.Perm I` by inverse-coordinate
reindexing `(σ • p) i = p (σ⁻¹ i)`. This module defines the coordinate-free unordered configuration
space `UnorderedConfigurationSpace X I` as the orbit quotient of `OrderedConfigurationSpace X I` by
`Equiv.Perm I` with the quotient topology, and establishes its support bijection, unconditional
properness, Hausdorff regular covering structure, functoriality, boundary cases, and canonical
homeomorphism with `PaperLib.Sym.configSet X n`.

## Main declarations

- `PaperLib.Topology.OrderedConfigurationSpace.instSMulPerm`,
  `PaperLib.Topology.OrderedConfigurationSpace.instMulActionPerm`,
  `PaperLib.Topology.OrderedConfigurationSpace.perm_smul_def`,
  `PaperLib.Topology.OrderedConfigurationSpace.perm_smul_apply`,
  `PaperLib.Topology.OrderedConfigurationSpace.instIsCancelSMulPerm`,
  `PaperLib.Topology.OrderedConfigurationSpace.instContinuousConstSMulPerm`,
  `PaperLib.Topology.OrderedConfigurationSpace.finHomeomorphOrderedConfigSet`: free continuous
  left `Equiv.Perm I`-action on `OrderedConfigurationSpace X I` and standard-arity ordered
  homeomorphism.
- `PaperLib.Topology.UnorderedConfigurationSpace`,
  `PaperLib.Topology.UnorderedConfigurationSpace.mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.inductionOn`,
  `PaperLib.Topology.UnorderedConfigurationSpace.lift`,
  `PaperLib.Topology.UnorderedConfigurationSpace.support`,
  `PaperLib.Topology.UnorderedConfigurationSpace.mk_eq_mk_iff_range_eq`,
  `PaperLib.Topology.UnorderedConfigurationSpace.support_ext`,
  `PaperLib.Topology.UnorderedConfigurationSpace.supportEquiv`,
  `PaperLib.Topology.UnorderedConfigurationSpace.ncard_support`,
  `PaperLib.Topology.UnorderedConfigurationSpace.natCard_support`,
  `PaperLib.Topology.UnorderedConfigurationSpace.supportFiniteEquiv`: coordinate-free unordered
  configuration space, orbit projection, support extensionality, and set-theoretic support
  bijections.
- `PaperLib.Topology.UnorderedConfigurationSpace.isOpenQuotientMap_mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.fiberEquiv`,
  `PaperLib.Topology.UnorderedConfigurationSpace.natCard_fiber`,
  `PaperLib.Topology.UnorderedConfigurationSpace.isClosedMap_mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.isProperMap_mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.instT2Space`,
  `PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.isCoveringMap_mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.isLocalHomeomorph_mk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.isFiniteCover_mk`: unconditional open/closed/proper
  quotient structure, `Equiv.Perm I`-torsor fibers, Hausdorffness, and regular covering properties.
- `PaperLib.Topology.UnorderedConfigurationSpace.mapOfEmbedding`,
  `PaperLib.Topology.UnorderedConfigurationSpace.isEmbedding_mapOfEmbedding`,
  `PaperLib.Topology.UnorderedConfigurationSpace.isOpenEmbedding_mapOfEmbedding`,
  `PaperLib.Topology.UnorderedConfigurationSpace.congrHomeomorph`,
  `PaperLib.Topology.UnorderedConfigurationSpace.reindexHomeomorph`,
  `PaperLib.Topology.UnorderedConfigurationSpace.uniqueHomeomorph`,
  `PaperLib.Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet`,
  `PaperLib.Topology.UnorderedConfigurationSpace.instNontrivialIntFinThree`: functoriality,
  boundary homeomorphisms, unconditional `PaperLib.Sym.configSet X n` bridge, and nontriviality on
  `ℤ`.

## References

* Marko Slapar, *Polynomial convexity with degree bounds*, arXiv:2403.14529 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Topology

open _root_.Topology
open ContinuousMap

universe u v w

/-! ### Left `Equiv.Perm I`-action and standard-arity model on `OrderedConfigurationSpace` -/

namespace OrderedConfigurationSpace

section SetTheoretic
variable {X : Type u} {I : Type v}

/-- Canonical left action of `Equiv.Perm I` on `OrderedConfigurationSpace X I` by inverse-coordinate
reindexing `σ • p = p.reindex σ⁻¹`, so `(σ • p) i = p (σ⁻¹ i)`. -/
instance instSMulPerm : SMul (Equiv.Perm I) (OrderedConfigurationSpace X I) :=
  ⟨fun σ p ↦ p.reindex σ⁻¹⟩

/-- Definitional unfolding of the left `Equiv.Perm I`-scalar multiplication on
`OrderedConfigurationSpace X I`. -/
lemma perm_smul_def (σ : Equiv.Perm I) (p : OrderedConfigurationSpace X I) :
    σ • p = p.reindex σ⁻¹ := rfl

@[simp, grind =] lemma perm_smul_apply (σ : Equiv.Perm I) (p : OrderedConfigurationSpace X I)
    (i : I) : (σ • p) i = p (σ⁻¹ i) := p.reindex_apply σ⁻¹ i

/-- Left multiplicative action of `Equiv.Perm I` on `OrderedConfigurationSpace X I`. -/
instance instMulActionPerm : MulAction (Equiv.Perm I) (OrderedConfigurationSpace X I) where
  one_smul p := by rw [perm_smul_def, inv_one]; exact p.reindex_refl
  mul_smul σ τ p := by ext i; simp [mul_inv_rev]

/-- Freeness of the left `Equiv.Perm I`-action on `OrderedConfigurationSpace X I`:
`σ • p = p` holds if and only if `σ = 1`. -/
@[simp] theorem perm_smul_eq_self_iff (σ : Equiv.Perm I) (p : OrderedConfigurationSpace X I) :
    σ • p = p ↔ σ = 1 := by rw [perm_smul_def, reindex_eq_self_iff, inv_eq_one]

/-- The left `Equiv.Perm I`-action on `OrderedConfigurationSpace X I` is free (`IsCancelSMul`). -/
instance instIsCancelSMulPerm : IsCancelSMul (Equiv.Perm I) (OrderedConfigurationSpace X I) where
  right_cancel' σ τ p h := inv_injective <| by
    ext i; exact p.injective (by simpa only [perm_smul_apply] using DFunLike.congr_fun h i)

end SetTheoretic

section Topological
variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- For any topological space `X`, `Equiv.Perm I` acts continuously on
`OrderedConfigurationSpace X I`. -/
instance instContinuousConstSMulPerm :
    ContinuousConstSMul (Equiv.Perm I) (OrderedConfigurationSpace X I) where
  continuous_const_smul σ := by
    have heq : (fun p : OrderedConfigurationSpace X I ↦ σ • p) = ⇑(reindexHomeomorph σ⁻¹) := by
      ext p i; simp [perm_smul_def]
    rw [heq]; exact (reindexHomeomorph σ⁻¹).continuous

end Topological

section FinOrderedModel

/-- Canonical homeomorphism between `OrderedConfigurationSpace X (Fin n)` and
`↥(PaperLib.Sym.orderedConfigSet X n)`. -/
def finHomeomorphOrderedConfigSet (X : Type*) [TopologicalSpace X] (n : ℕ) :
    OrderedConfigurationSpace X (Fin n) ≃ₜ ↥(PaperLib.Sym.orderedConfigSet X n) where
  toFun p := ⟨⇑p, PaperLib.Sym.mem_orderedConfigSet.mpr p.injective⟩
  invFun q := ⟨q.val, PaperLib.Sym.mem_orderedConfigSet.mp q.property⟩
  left_inv p := by ext i; rfl
  right_inv q := by ext i; rfl
  continuous_toFun := continuous_coe.subtype_mk _
  continuous_invFun := continuous_iff.mpr fun i ↦ (continuous_apply i).comp continuous_subtypeVal

/-- Definitional unfolding of the forward map of `finHomeomorphOrderedConfigSet`. -/
lemma finHomeomorphOrderedConfigSet_def (X : Type*) [TopologicalSpace X] (n : ℕ)
    (p : OrderedConfigurationSpace X (Fin n)) :
    finHomeomorphOrderedConfigSet X n p =
      ⟨⇑p, PaperLib.Sym.mem_orderedConfigSet.mpr p.injective⟩ := by
  unfold finHomeomorphOrderedConfigSet; rfl

@[simp, grind =] theorem coe_finHomeomorphOrderedConfigSet_apply (X : Type*) [TopologicalSpace X]
    (n : ℕ) (p : OrderedConfigurationSpace X (Fin n)) :
    ((finHomeomorphOrderedConfigSet X n p : PaperLib.Sym.orderedConfigSet X n) : Fin n → X) =
      ⇑p := by
  unfold finHomeomorphOrderedConfigSet; rfl

@[simp, grind =] theorem finHomeomorphOrderedConfigSet_apply_coe (X : Type*) [TopologicalSpace X]
    (n : ℕ) (p : OrderedConfigurationSpace X (Fin n)) (i : Fin n) :
    (finHomeomorphOrderedConfigSet X n p).val i = p i := by
  rw [coe_finHomeomorphOrderedConfigSet_apply]

@[simp, grind =] theorem finHomeomorphOrderedConfigSet_symm_apply (X : Type*) [TopologicalSpace X]
    (n : ℕ) (q : ↥(PaperLib.Sym.orderedConfigSet X n)) (i : Fin n) :
    (finHomeomorphOrderedConfigSet X n).symm q i = q.val i := by
  unfold finHomeomorphOrderedConfigSet; rfl

/-- `OrderedConfigurationSpace.finHomeomorphOrderedConfigSet` is `Equiv.Perm (Fin n)`-equivariant
with respect to the left reindexing actions. -/
theorem finHomeomorphOrderedConfigSet_smul (X : Type*) [TopologicalSpace X] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (p : OrderedConfigurationSpace X (Fin n)) :
    finHomeomorphOrderedConfigSet X n (σ • p) =
      σ • finHomeomorphOrderedConfigSet X n p := by ext i; simp [Function.comp_apply]

end FinOrderedModel
end OrderedConfigurationSpace

/-! ### Coordinate-free unordered configuration space and support bijection -/

/-- Coordinate-free unordered configuration space of `I`-indexed pairwise distinct points in `X`,
defined as the orbit quotient of `OrderedConfigurationSpace X I` by `Equiv.Perm I`. -/
def UnorderedConfigurationSpace (X : Type u) (I : Type v) : Type (max u v) :=
  Quotient (MulAction.orbitRel (Equiv.Perm I) (OrderedConfigurationSpace X I))

namespace UnorderedConfigurationSpace

section SetTheoretic
variable {X : Type u} {I : Type v}

/-- Canonical orbit projection `OrderedConfigurationSpace X I → UnorderedConfigurationSpace X I`. -/
def mk : OrderedConfigurationSpace X I → UnorderedConfigurationSpace X I :=
  Quotient.mk (MulAction.orbitRel (Equiv.Perm I) (OrderedConfigurationSpace X I))

/-- Surjectivity of the canonical orbit projection `UnorderedConfigurationSpace.mk`. -/
theorem mk_surjective : Function.Surjective (mk (X := X) (I := I)) := Quotient.mk_surjective

/-- Quotient induction principle for `UnorderedConfigurationSpace X I`. -/
@[elab_as_elim] protected theorem inductionOn {motive : UnorderedConfigurationSpace X I → Prop}
    (c : UnorderedConfigurationSpace X I)
    (h : ∀ p : OrderedConfigurationSpace X I, motive (mk p)) : motive c :=
  Quotient.inductionOn c h

/-- Universal descent of an `Equiv.Perm I`-invariant function out of
`OrderedConfigurationSpace X I` to `UnorderedConfigurationSpace X I`. -/
protected def lift {α : Sort*} (f : OrderedConfigurationSpace X I → α)
    (h : ∀ (σ : Equiv.Perm I) (p : OrderedConfigurationSpace X I), f (σ • p) = f p) :
    UnorderedConfigurationSpace X I → α :=
  Quotient.lift f fun _ q hpq ↦ by
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hpq); exact h σ q

@[simp, grind =] protected theorem lift_mk {α : Sort*} (f : OrderedConfigurationSpace X I → α)
    (h : ∀ (σ : Equiv.Perm I) (p : OrderedConfigurationSpace X I), f (σ • p) = f p)
    (p : OrderedConfigurationSpace X I) :
    UnorderedConfigurationSpace.lift f h (mk p) = f p := by
  unfold UnorderedConfigurationSpace.lift mk; rfl

/-- Two ordered configurations represent the same unordered configuration if and only if one is a
left `Equiv.Perm I`-translate of the other. -/
theorem mk_eq_mk_iff {p q : OrderedConfigurationSpace X I} :
    mk p = mk q ↔ ∃ σ : Equiv.Perm I, σ • q = p := by
  unfold mk UnorderedConfigurationSpace
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

/-- Orbit-membership form of `UnorderedConfigurationSpace.mk_eq_mk_iff`. -/
theorem mk_eq_mk_iff_mem_orbit {p q : OrderedConfigurationSpace X I} :
    mk p = mk q ↔ p ∈ MulAction.orbit (Equiv.Perm I) q := by
  rw [mk_eq_mk_iff, MulAction.mem_orbit_iff]

/-- Reindexing form of `UnorderedConfigurationSpace.mk_eq_mk_iff`: `mk p = mk q` holds if and only
if `p.reindex σ = q` for some permutation `σ : Equiv.Perm I`. -/
theorem mk_eq_mk_iff_exists_reindex {p q : OrderedConfigurationSpace X I} :
    mk p = mk q ↔ ∃ σ : Equiv.Perm I, p.reindex σ = q := by
  rw [mk_eq_mk_iff]
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨σ, by ext i; simpa using (DFunLike.congr_fun h (σ i)).symm⟩,
    fun ⟨σ, h⟩ ↦ ⟨σ, by ext i; simpa using DFunLike.congr_fun h.symm (σ⁻¹ i)⟩⟩

@[simp, grind =] theorem mk_smul (σ : Equiv.Perm I) (p : OrderedConfigurationSpace X I) :
    mk (σ • p) = mk p := mk_eq_mk_iff.mpr ⟨σ, rfl⟩

@[simp, grind =] theorem mk_reindex (σ : Equiv.Perm I) (p : OrderedConfigurationSpace X I) :
    mk (p.reindex σ) = mk p :=
  mk_eq_mk_iff_exists_reindex.mpr ⟨σ⁻¹, p.reindex_symm_reindex σ⟩

/-- Underlying support subset `c.support ⊆ X` of an unordered configuration
`c : UnorderedConfigurationSpace X I`, descended from `p ↦ Set.range (⇑p)`. -/
def support (c : UnorderedConfigurationSpace X I) : Set X :=
  UnorderedConfigurationSpace.lift (fun p ↦ Set.range (⇑p))
    (fun σ p ↦ by
      ext x; simp only [Set.mem_range, OrderedConfigurationSpace.perm_smul_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩) c

/-- Definitional unfolding of `UnorderedConfigurationSpace.support`. -/
lemma support_def (c : UnorderedConfigurationSpace X I) :
    c.support = UnorderedConfigurationSpace.lift (fun p ↦ Set.range (⇑p))
      (fun σ p ↦ by
        ext x; simp only [Set.mem_range, OrderedConfigurationSpace.perm_smul_apply]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩) c := by
  unfold support; rfl

@[simp, grind =] theorem support_mk (p : OrderedConfigurationSpace X I) :
    (mk p).support = Set.range (⇑p) := by unfold support; rw [UnorderedConfigurationSpace.lift_mk]

/-- An element `x : X` belongs to `(mk p).support` if and only if `x` is hit by some coordinate
`p i`. -/
@[grind =] theorem mem_support_mk {p : OrderedConfigurationSpace X I} {x : X} :
    x ∈ (mk p).support ↔ ∃ i : I, p i = x := by rw [support_mk, Set.mem_range]

/-- Two ordered configurations represent the same unordered configuration if and only if they have
the exact same underlying range in `X`. -/
theorem mk_eq_mk_iff_range_eq {p q : OrderedConfigurationSpace X I} :
    mk p = mk q ↔ Set.range (⇑p) = Set.range (⇑q) := by
  refine ⟨fun h ↦ by simpa only [support_mk] using congrArg support h, fun h ↦ ?_⟩
  let ep : I ≃ ↥(Set.range (⇑p)) := Equiv.ofInjective (⇑p) p.injective
  let eq : I ≃ ↥(Set.range (⇑q)) := Equiv.ofInjective (⇑q) q.injective
  let σ : Equiv.Perm I := eq.trans ((Set.equivOfEq h.symm).trans ep.symm)
  refine mk_eq_mk_iff_exists_reindex.mpr ⟨σ, ?_⟩
  ext i
  have hσ : p (σ i) = q i := by
    change (ep (ep.symm (Set.equivOfEq h.symm (eq i))) : X) = q i; simp [ep, eq]
  simpa using hσ

/-- An unordered configuration is uniquely determined by its underlying support set in `X`. -/
theorem support_injective : Function.Injective (support (X := X) (I := I)) := by
  intro c c' h
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  induction c' using UnorderedConfigurationSpace.inductionOn with | h q => ?_
  exact mk_eq_mk_iff_range_eq.mpr h

/-- Extensionality of `UnorderedConfigurationSpace X I` via equality of support sets in `X`. -/
@[ext] theorem support_ext {c c' : UnorderedConfigurationSpace X I} (h : c.support = c'.support) :
    c = c' := support_injective h

private def configOfSupportEquiv {S : Set X} (e : I ≃ S) : OrderedConfigurationSpace X I :=
  ⟨fun i ↦ (e i : X), Subtype.val_injective.comp e.injective⟩

/-- Canonical set-theoretic equivalence identifying `UnorderedConfigurationSpace X I` via `support`
with `{S : Set X // Nonempty (I ≃ S)}`. -/
noncomputable def supportEquiv :
    UnorderedConfigurationSpace X I ≃ {S : Set X // Nonempty (I ≃ S)} where
  toFun c := ⟨c.support, by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    exact ⟨Equiv.ofInjective (⇑p) p.injective⟩⟩
  invFun s := mk (configOfSupportEquiv (Classical.choice s.property))
  left_inv c := by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    apply support_ext; rw [support_mk, support_mk]
    let e : I ≃ ↥(Set.range (⇑p)) := Classical.choice ⟨Equiv.ofInjective (⇑p) p.injective⟩
    ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  right_inv := fun ⟨S, hS⟩ ↦ by
    ext x; simp only [support_mk, configOfSupportEquiv, Set.mem_range]
    let e : I ≃ S := Classical.choice hS
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- The forward map of `supportEquiv` sends an unordered configuration to its underlying support
set. -/
@[simp, grind =] theorem coe_supportEquiv_apply (c : UnorderedConfigurationSpace X I) :
    (supportEquiv c : Set X) = c.support := by unfold supportEquiv; rfl

@[simp, grind =] theorem supportEquiv_symm_support (s : {S : Set X // Nonempty (I ≃ S)}) :
    (supportEquiv.symm s).support = s.val := congrArg Subtype.val (supportEquiv.apply_symm_apply s)

/-- When `I` is finite, the support of every unordered configuration in `X` is finite. -/
theorem finite_support [Finite I] (c : UnorderedConfigurationSpace X I) : c.support.Finite := by
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  rw [support_mk]; exact Set.finite_range (⇑p)

/-- For any indexing type `I`, `Nat.card c.support` equals `Nat.card I` (including `0` when `I` is
infinite). -/
@[grind =] theorem natCard_support (c : UnorderedConfigurationSpace X I) :
    Nat.card c.support = Nat.card I := by
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  rw [support_mk]; exact Nat.card_range_of_injective p.injective

/-- For any indexing type `I`, `(c.support).ncard` equals `Nat.card I` (simp normal form of
`natCard_support` under `Nat.card_coe_set_eq`). -/
@[simp, grind =] theorem ncard_support (c : UnorderedConfigurationSpace X I) :
    c.support.ncard = Nat.card I := by
  rw [← Nat.card_coe_set_eq, natCard_support]

/-- For finite `I`, `support` identifies `UnorderedConfigurationSpace X I` bijectively with
`{S : Set X // S.Finite ∧ Nat.card S = Nat.card I}`. -/
noncomputable def supportFiniteEquiv [Finite I] :
    UnorderedConfigurationSpace X I ≃ {S : Set X // S.Finite ∧ Nat.card S = Nat.card I} :=
  supportEquiv.trans
    { toFun := fun s ↦ ⟨s.val, let ⟨e⟩ := s.property
        ⟨Set.finite_coe_iff.mpr (Finite.of_equiv I e), (Nat.card_congr e).symm⟩⟩
      invFun := fun s ↦ ⟨s.val, by
        have : Finite s.val := Set.finite_coe_iff.mp s.property.1
        exact ⟨(Finite.equivFin I).trans (Finite.equivFinOfCardEq s.property.2).symm⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The forward map of `supportFiniteEquiv` sends an unordered configuration to its underlying
support set. -/
@[grind =] theorem coe_supportFiniteEquiv_apply [Finite I]
    (c : UnorderedConfigurationSpace X I) :
    (supportFiniteEquiv c : Set X) = c.support := by
  unfold supportFiniteEquiv; exact coe_supportEquiv_apply c

/-- The inverse map of `supportFiniteEquiv` reconstructs an unordered configuration whose support
equals the given finite subset `s.1 ⊆ X` of cardinality `Nat.card I`. -/
@[grind =] theorem supportFiniteEquiv_symm_support [Finite I]
    (s : {S : Set X // S.Finite ∧ Nat.card S = Nat.card I}) :
    (supportFiniteEquiv.symm s).support = s.val :=
  congrArg Subtype.val (supportFiniteEquiv.apply_symm_apply s)

/-- Explicit `Equiv.Perm I`-torsor equivalence onto the point-fiber `mk ⁻¹' {mk p}` over `mk p`. -/
noncomputable def fiberEquiv (p : OrderedConfigurationSpace X I) :
    Equiv.Perm I ≃ (mk ⁻¹' {mk p}) :=
  Equiv.ofBijective (fun σ ↦ ⟨σ • p, mk_smul σ p⟩)
    ⟨fun σ τ h ↦ IsCancelSMul.right_cancel σ τ p (congrArg Subtype.val h),
      fun ⟨_, hq⟩ ↦ let ⟨σ, hσ⟩ := mk_eq_mk_iff.mp hq; ⟨σ, Subtype.ext hσ⟩⟩

/-- Definitional unfolding of `UnorderedConfigurationSpace.fiberEquiv`. -/
theorem fiberEquiv_def (p : OrderedConfigurationSpace X I) :
    fiberEquiv p = Equiv.ofBijective (fun σ ↦ ⟨σ • p, mk_smul σ p⟩)
      ⟨fun σ τ h ↦ IsCancelSMul.right_cancel σ τ p (congrArg Subtype.val h),
        fun ⟨_, hq⟩ ↦ let ⟨σ, hσ⟩ := mk_eq_mk_iff.mp hq; ⟨σ, Subtype.ext hσ⟩⟩ := by
  unfold fiberEquiv; rfl

@[simp, grind =] theorem coe_fiberEquiv_apply (p : OrderedConfigurationSpace X I)
    (σ : Equiv.Perm I) :
    ((fiberEquiv p σ : ↥(mk ⁻¹' {mk p})) : OrderedConfigurationSpace X I) = σ • p := by
  rw [fiberEquiv_def]; exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ σ)

/-- For finite `I`, every point-fiber of `UnorderedConfigurationSpace.mk` has exact cardinality
`(Nat.card I)!`. -/
theorem natCard_fiber [Finite I] (c : UnorderedConfigurationSpace X I) :
    Nat.card (mk ⁻¹' {c}) = (Nat.card I).factorial := by
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  rw [← Nat.card_congr (fiberEquiv p), Nat.card_perm]

/-- On an empty index type `I`, there is a unique unordered configuration in `X`. -/
instance instUniqueOfIsEmpty [IsEmpty I] : Unique (UnorderedConfigurationSpace X I) where
  default := mk default
  uniq c := by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    exact congrArg mk (Subsingleton.elim p default)

/-- No unordered configuration indexed by a nontrivial type `I` can exist in a subsingleton target
`X`. -/
instance instIsEmptyOfSubsingleton [Subsingleton X] [Nontrivial I] :
    IsEmpty (UnorderedConfigurationSpace X I) :=
  ⟨fun c ↦ by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    exact isEmptyElim p⟩

end SetTheoretic

/-! ### Unconditional quotient, properness, and Hausdorff regular covering -/

section Topological
variable {X : Type u} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  {I : Type v} {I' : Type w}

/-- Quotient topology on `UnorderedConfigurationSpace X I` coinduced by the orbit projection from
`OrderedConfigurationSpace X I`. -/
instance instTopologicalSpace : TopologicalSpace (UnorderedConfigurationSpace X I) :=
  inferInstanceAs (TopologicalSpace
    (Quotient (MulAction.orbitRel (Equiv.Perm I) (OrderedConfigurationSpace X I))))

/-- Continuity of the canonical orbit projection `UnorderedConfigurationSpace.mk` (without
separation assumptions on `X`). -/
@[continuity, fun_prop] theorem continuous_mk : Continuous (mk (X := X) (I := I)) :=
  continuous_quotient_mk'

/-- Unconditionally (without separation assumptions on `X`), `UnorderedConfigurationSpace.mk` is a
topological quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk (X := X) (I := I)) := isQuotientMap_quot_mk

/-- Universal continuity characterization out of `UnorderedConfigurationSpace X I` along `mk`. -/
theorem continuous_iff_comp_mk {Z : Type*} [TopologicalSpace Z]
    {g : UnorderedConfigurationSpace X I → Z} :
    Continuous g ↔ Continuous (g ∘ mk) := isQuotientMap_mk.continuous_iff

/-- Unconditionally (without separation assumptions on `X`), `UnorderedConfigurationSpace.mk` is an
open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk (X := X) (I := I)) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Unconditionally (without separation assumptions on `X`), `UnorderedConfigurationSpace.mk` is an
open map. -/
theorem isOpenMap_mk : IsOpenMap (mk (X := X) (I := I)) := isOpenQuotientMap_mk.isOpenMap

/-- For finite `I` (and without separation assumptions on `X`), `UnorderedConfigurationSpace.mk` is
a closed map. -/
theorem isClosedMap_mk [Finite I] : IsClosedMap (mk (X := X) (I := I)) := fun K hK ↦ by
  let _ := MulAction.orbitRel (Equiv.Perm I) (OrderedConfigurationSpace X I)
  rw [← isQuotientMap_mk.isCoinducing.isClosed_preimage]
  change IsClosed (Quotient.mk' ⁻¹' (Quotient.mk' '' K))
  rw [MulAction.quotient_preimage_image_eq_union_mul]
  exact isClosed_iUnion_of_finite fun σ ↦ (Homeomorph.smul σ).isClosedMap K hK

/-- For finite `I` (and without separation assumptions on `X`), `UnorderedConfigurationSpace.mk` is
a Bourbaki-proper map. -/
theorem isProperMap_mk [Finite I] : IsProperMap (mk (X := X) (I := I)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_mk, isClosedMap_mk, fun c ↦ ?_⟩
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  have hfin : (mk ⁻¹' {mk p}).Finite :=
    Set.finite_coe_iff.mpr (Finite.of_equiv _ (fiberEquiv p))
  exact hfin.isCompact

/-- Over a Hausdorff space `X` and a finite index set `I`, `UnorderedConfigurationSpace X I` is
Hausdorff. -/
instance instT2Space [T2Space X] [Finite I] : T2Space (UnorderedConfigurationSpace X I) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk]
  have hrel : {q : OrderedConfigurationSpace X I × OrderedConfigurationSpace X I |
        mk q.1 = mk q.2} = ⋃ σ : Equiv.Perm I, {q | σ • q.2 = q.1} := by
    ext q; simp [mk_eq_mk_iff]
  rw [hrel]
  exact isClosed_iUnion_of_finite fun σ ↦
    isClosed_eq ((continuous_const_smul σ).comp continuous_snd) continuous_fst

/-- Over a Hausdorff space `X` and a finite index set `I`, `UnorderedConfigurationSpace.mk` is a
regular `Equiv.Perm I`-quotient covering map. -/
theorem isQuotientCoveringMap_mk [T2Space X] [Finite I] :
    IsQuotientCoveringMap (mk (X := X) (I := I)) (Equiv.Perm I) where
  __ := isQuotientMap_mk
  apply_eq_iff_mem_orbit := mk_eq_mk_iff_mem_orbit
  disjoint p := by
    obtain ⟨V, hV_open, hV_disj⟩ := (Set.finite_range (⇑p)).t2_separation
    let U : Set (OrderedConfigurationSpace X I) := {q | ∀ i : I, q i ∈ V (p i)}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ i : I, (fun q : OrderedConfigurationSpace X I ↦ q i) ⁻¹' V (p i) := by
        ext q; simp [U]
      rw [hU_eq]
      exact isOpen_iInter_of_finite fun i ↦
        (hV_open (p i)).2.preimage (OrderedConfigurationSpace.continuous_eval i)
    refine ⟨U, hU_open.mem_nhds (fun i ↦ (hV_open (p i)).1), fun σ ⟨_, ⟨q, hqU, rfl⟩, hσqU⟩ ↦ ?_⟩
    ext i; simp only [Equiv.Perm.one_apply]; by_contra hne
    have hne_inv : σ⁻¹ i ≠ i :=
      fun h ↦ hne ((σ.apply_symm_apply i).symm.trans (congrArg σ h)).symm
    have hdisj : Disjoint (V (p i)) (V (p (σ⁻¹ i))) :=
      hV_disj ⟨i, rfl⟩ ⟨σ⁻¹ i, rfl⟩ (p.injective.ne hne_inv.symm)
    have h1 : q (σ⁻¹ i) ∈ V (p i) := by
      simpa only [OrderedConfigurationSpace.perm_smul_apply] using hσqU i
    exact Set.disjoint_left.mp hdisj h1 (hqU (σ⁻¹ i))

/-- Over a Hausdorff space `X` and a finite index set `I`, `UnorderedConfigurationSpace.mk` is a
covering map. -/
theorem isCoveringMap_mk [T2Space X] [Finite I] : IsCoveringMap (mk (X := X) (I := I)) :=
  isQuotientCoveringMap_mk.isCoveringMap

/-- Over a Hausdorff space `X` and a finite index set `I`, `UnorderedConfigurationSpace.mk` is a
local homeomorphism. -/
theorem isLocalHomeomorph_mk [T2Space X] [Finite I] : IsLocalHomeomorph (mk (X := X) (I := I)) :=
  isQuotientCoveringMap_mk.isLocalHomeomorph

/-- Over a Hausdorff space `X` and a finite index set `I`, `UnorderedConfigurationSpace.mk` is a
surjective finite cover (`TauCeti.IsFiniteCover`) of constant fiber degree `(Nat.card I)!`. -/
theorem isFiniteCover_mk [T2Space X] [Finite I] :
    TauCeti.IsFiniteCover (mk (X := X) (I := I)) where
  isCoveringMap := isCoveringMap_mk
  surjective := mk_surjective
  finite_fiber c := by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    exact Finite.of_equiv _ (fiberEquiv p)

/-! ### Functoriality along embeddings, homeomorphisms, and index bijections -/

/-- Functorial pushforward of unordered configurations along a topological embedding `f : X → Y`. -/
def mapOfEmbedding {f : X → Y} (hf : IsEmbedding f) :
    C(UnorderedConfigurationSpace X I, UnorderedConfigurationSpace Y I) where
  toFun := UnorderedConfigurationSpace.lift
    (fun p ↦ mk (OrderedConfigurationSpace.mapOfEmbedding hf p))
    (fun σ p ↦ by
      have hcomm : OrderedConfigurationSpace.mapOfEmbedding hf (σ • p) =
          σ • OrderedConfigurationSpace.mapOfEmbedding hf p := by ext i; simp
      rw [hcomm, mk_smul])
  continuous_toFun := continuous_iff_comp_mk.mpr
    (continuous_mk.comp (OrderedConfigurationSpace.mapOfEmbedding hf).continuous)

/-- Definitional unfolding of the underlying map of `UnorderedConfigurationSpace.mapOfEmbedding`. -/
theorem mapOfEmbedding_def {f : X → Y} (hf : IsEmbedding f) (c : UnorderedConfigurationSpace X I) :
    mapOfEmbedding hf c = UnorderedConfigurationSpace.lift
      (fun p ↦ mk (OrderedConfigurationSpace.mapOfEmbedding hf p))
      (fun σ p ↦ by
        have hcomm : OrderedConfigurationSpace.mapOfEmbedding hf (σ • p) =
            σ • OrderedConfigurationSpace.mapOfEmbedding hf p := by ext i; simp
        rw [hcomm, mk_smul]) c := by unfold mapOfEmbedding; rfl

@[simp, grind =] theorem mapOfEmbedding_mk {f : X → Y} (hf : IsEmbedding f)
    (p : OrderedConfigurationSpace X I) :
    mapOfEmbedding hf (mk p) = mk (OrderedConfigurationSpace.mapOfEmbedding hf p) := by
  rw [mapOfEmbedding_def, UnorderedConfigurationSpace.lift_mk]

@[simp, grind =] theorem support_mapOfEmbedding {f : X → Y} (hf : IsEmbedding f)
    (c : UnorderedConfigurationSpace X I) :
    (mapOfEmbedding hf c).support = f '' c.support := by
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  rw [mapOfEmbedding_mk, support_mk, support_mk]; ext y; simp

/-- Pushforward of unordered configurations along a topological embedding `f : X → Y` is itself a
topological embedding. -/
theorem isEmbedding_mapOfEmbedding {f : X → Y} (hf : IsEmbedding f) :
    IsEmbedding (UnorderedConfigurationSpace.mapOfEmbedding (I := I) hf) := by
  refine isEmbedding_of_isOpenQuotientMap_of_isInducing
    (OrderedConfigurationSpace.mapOfEmbedding (I := I) hf)
    (mapOfEmbedding (I := I) hf) mk mk (funext fun p ↦ mapOfEmbedding_mk hf p)
    (OrderedConfigurationSpace.isEmbedding_mapOfEmbedding hf).isInducing
    isQuotientMap_mk isOpenQuotientMap_mk
    (fun c c' h ↦ support_injective <| hf.injective.image_injective <| by
      simpa only [support_mapOfEmbedding] using congrArg support h) ?_
  rintro q ⟨_, ⟨p, rfl⟩, hmk⟩
  obtain ⟨σ, rfl⟩ := mk_eq_mk_iff.mp hmk.symm
  exact ⟨σ • p, by ext i; simp⟩

/-- For finite `I`, pushforward of unordered configurations along an open embedding `f : X → Y` is
an open embedding. -/
theorem isOpenEmbedding_mapOfEmbedding [Finite I] {f : X → Y} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (mapOfEmbedding (I := I) hf.isEmbedding) := by
  refine ⟨isEmbedding_mapOfEmbedding hf.isEmbedding, ?_⟩
  have hrange_ord : Set.range (OrderedConfigurationSpace.mapOfEmbedding (I := I) hf.isEmbedding) =
      ⋂ i : I, (fun q : OrderedConfigurationSpace Y I ↦ q i) ⁻¹' Set.range f := by
    ext q; simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun ⟨p, hp⟩ i ↦ ⟨p i, hp ▸
      (OrderedConfigurationSpace.mapOfEmbedding_apply hf.isEmbedding p i).symm⟩, fun h ↦ ?_⟩
    choose g hg using h
    have hginj : Function.Injective g := fun i j hij ↦
      q.injective (by rw [← hg i, ← hg j, hij])
    refine ⟨⟨g, hginj⟩, ?_⟩
    ext i
    rw [OrderedConfigurationSpace.mapOfEmbedding_apply, OrderedConfigurationSpace.mk_apply]
    exact hg i
  have hopen_ord : IsOpen
      (Set.range (OrderedConfigurationSpace.mapOfEmbedding (I := I) hf.isEmbedding)) := by
    rw [hrange_ord]
    exact isOpen_iInter_of_finite fun i ↦
      hf.isOpen_range.preimage (OrderedConfigurationSpace.continuous_eval i)
  have hrange_eq : Set.range ⇑(mapOfEmbedding (I := I) hf.isEmbedding) =
      mk '' Set.range (OrderedConfigurationSpace.mapOfEmbedding (I := I) hf.isEmbedding) := by
    ext d; simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨c, rfl⟩
      induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
      exact ⟨OrderedConfigurationSpace.mapOfEmbedding hf.isEmbedding p, ⟨p, rfl⟩,
        (mapOfEmbedding_mk hf.isEmbedding p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨mk p, mapOfEmbedding_mk hf.isEmbedding p⟩
  rw [hrange_eq]; exact isOpenMap_mk _ hopen_ord

/-- Homeomorphism of unordered configuration spaces induced by a homeomorphism `h : X ≃ₜ Y`. -/
def congrHomeomorph (h : X ≃ₜ Y) :
    UnorderedConfigurationSpace X I ≃ₜ UnorderedConfigurationSpace Y I where
  toFun := mapOfEmbedding h.isEmbedding
  invFun := mapOfEmbedding h.symm.isEmbedding
  left_inv c := by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    rw [mapOfEmbedding_mk, mapOfEmbedding_mk]; congr 1; ext i; simp
  right_inv d := by
    induction d using UnorderedConfigurationSpace.inductionOn with | h q => ?_
    rw [mapOfEmbedding_mk, mapOfEmbedding_mk]; congr 1; ext i; simp
  continuous_toFun := (mapOfEmbedding h.isEmbedding).continuous
  continuous_invFun := (mapOfEmbedding h.symm.isEmbedding).continuous

@[simp, grind =] theorem congrHomeomorph_mk (h : X ≃ₜ Y) (p : OrderedConfigurationSpace X I) :
    congrHomeomorph h (mk p) = mk (OrderedConfigurationSpace.congrHomeomorph h p) := by
  have heq : congrHomeomorph h (mk p) = mapOfEmbedding h.isEmbedding (mk p) := by
    unfold congrHomeomorph; rfl
  rw [heq, mapOfEmbedding_mk]; congr 1; ext i; simp

@[simp, grind =] theorem support_congrHomeomorph (h : X ≃ₜ Y)
    (c : UnorderedConfigurationSpace X I) :
    (congrHomeomorph h c).support = h '' c.support := by
  unfold congrHomeomorph; exact support_mapOfEmbedding h.isEmbedding c

@[simp] theorem congrHomeomorph_symm (h : X ≃ₜ Y) :
    (congrHomeomorph (I := I) h).symm = congrHomeomorph h.symm := by
  ext c : 1; unfold congrHomeomorph; rfl

@[simp] theorem congrHomeomorph_refl :
    congrHomeomorph (I := I) (Homeomorph.refl X) = Homeomorph.refl _ := by
  ext c : 1
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  rw [congrHomeomorph_mk]; change _ = mk p; congr 1; ext i; simp

@[simp] theorem congrHomeomorph_trans {Z : Type*} [TopologicalSpace Z] (h₁ : X ≃ₜ Y) (h₂ : Y ≃ₜ Z) :
    (congrHomeomorph (I := I) h₁).trans (congrHomeomorph (I := I) h₂) =
      congrHomeomorph (h₁.trans h₂) := by
  ext c : 1
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  simp only [Homeomorph.trans_apply, congrHomeomorph_mk]; congr 1; ext i; simp

private def reindexFwd (e : I' ≃ I) :
    UnorderedConfigurationSpace X I → UnorderedConfigurationSpace X I' :=
  UnorderedConfigurationSpace.lift
    (fun p ↦ mk (OrderedConfigurationSpace.reindexHomeomorph e p))
    (fun σ p ↦ by
      have hcomm : OrderedConfigurationSpace.reindexHomeomorph e (σ • p) =
          (Equiv.permCongr e.symm σ) • OrderedConfigurationSpace.reindexHomeomorph e p := by
        ext i'; simp [Equiv.permCongr_def]
      rw [hcomm, mk_smul])

private lemma reindexFwd_mk (e : I' ≃ I) (p : OrderedConfigurationSpace X I) :
    reindexFwd (X := X) e (mk p) = mk (p.reindex e) := by
  unfold reindexFwd
  rw [UnorderedConfigurationSpace.lift_mk, OrderedConfigurationSpace.reindexHomeomorph_apply]

/-- Homeomorphism of unordered configuration spaces induced by a bijection of index sets
`e : I' ≃ I`, descended from `OrderedConfigurationSpace.reindexHomeomorph e`. -/
def reindexHomeomorph (e : I' ≃ I) :
    UnorderedConfigurationSpace X I ≃ₜ UnorderedConfigurationSpace X I' where
  toFun := reindexFwd e
  invFun := reindexFwd e.symm
  left_inv c := by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    rw [reindexFwd_mk, reindexFwd_mk]; simp
  right_inv d := by
    induction d using UnorderedConfigurationSpace.inductionOn with | h q => ?_
    rw [reindexFwd_mk, reindexFwd_mk]; congr 1; ext i'; simp
  continuous_toFun := continuous_iff_comp_mk.mpr <| by
    have heq : reindexFwd (X := X) e ∘ mk =
        mk ∘ OrderedConfigurationSpace.reindexHomeomorph e := by
      funext p
      simp [Function.comp_apply, reindexFwd_mk]
    rw [heq]
    exact continuous_mk.comp (OrderedConfigurationSpace.reindexHomeomorph e).continuous
  continuous_invFun := continuous_iff_comp_mk.mpr <| by
    have heq : reindexFwd (X := X) e.symm ∘ mk =
        mk ∘ OrderedConfigurationSpace.reindexHomeomorph e.symm := by
      funext p
      simp [Function.comp_apply, reindexFwd_mk]
    rw [heq]
    exact continuous_mk.comp (OrderedConfigurationSpace.reindexHomeomorph e.symm).continuous

@[simp, grind =] theorem reindexHomeomorph_mk (e : I' ≃ I) (p : OrderedConfigurationSpace X I) :
    reindexHomeomorph e (mk p) = mk (p.reindex e) := by
  have heq : reindexHomeomorph e (mk p) = reindexFwd e (mk p) := by unfold reindexHomeomorph; rfl
  rw [heq, reindexFwd_mk]

@[simp] theorem reindexHomeomorph_symm (e : I' ≃ I) :
    (reindexHomeomorph (X := X) e).symm = reindexHomeomorph e.symm := by
  ext d : 1; unfold reindexHomeomorph; rfl

@[simp] theorem reindexHomeomorph_refl :
    reindexHomeomorph (X := X) (Equiv.refl I) = Homeomorph.refl _ := by
  ext c : 1; induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_; simp

@[simp] theorem reindexHomeomorph_trans {I₁ I₂ I₃ : Type*} (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) :
    (reindexHomeomorph (X := X) e₂).trans (reindexHomeomorph (X := X) e₁) =
      reindexHomeomorph (e₁.trans e₂) := by
  ext c : 1
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  simp [OrderedConfigurationSpace.reindex_trans]

@[simp, grind =] theorem support_reindexHomeomorph (e : I' ≃ I)
    (c : UnorderedConfigurationSpace X I) :
    (reindexHomeomorph e c).support = c.support := by
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  rw [reindexHomeomorph_mk, support_mk, support_mk]; ext x
  simp only [Set.mem_range, OrderedConfigurationSpace.reindex_apply]
  exact ⟨fun ⟨i', hi'⟩ ↦ ⟨e i', hi'⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩

private def uniqueEval [Unique I] : UnorderedConfigurationSpace X I → X :=
  UnorderedConfigurationSpace.lift
    (fun p ↦ OrderedConfigurationSpace.uniqueHomeomorph p)
    (fun σ p ↦ by simp [Subsingleton.elim (σ⁻¹ default) default])

private lemma uniqueEval_mk [Unique I] (p : OrderedConfigurationSpace X I) :
    uniqueEval (mk p) = p default := by
  unfold uniqueEval
  rw [UnorderedConfigurationSpace.lift_mk, OrderedConfigurationSpace.uniqueHomeomorph_apply]

/-- On a singleton index type `I`, `UnorderedConfigurationSpace X I` is canonically homeomorphic to
`X`. -/
def uniqueHomeomorph [Unique I] : UnorderedConfigurationSpace X I ≃ₜ X where
  toFun := uniqueEval
  invFun x := mk (OrderedConfigurationSpace.uniqueHomeomorph.symm x)
  left_inv c := by
    induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    change mk (OrderedConfigurationSpace.uniqueHomeomorph (I := I).symm (uniqueEval (mk p))) = mk p
    rw [uniqueEval_mk]
    congr 1
    exact OrderedConfigurationSpace.ext fun i ↦ by
      rw [OrderedConfigurationSpace.uniqueHomeomorph_symm_apply]
      exact congrArg p (Subsingleton.elim default i)
  right_inv x := by rw [uniqueEval_mk, OrderedConfigurationSpace.uniqueHomeomorph_symm_apply]
  continuous_toFun := continuous_iff_comp_mk.mpr <| by
    have heq : uniqueEval (X := X) (I := I) ∘ mk = OrderedConfigurationSpace.uniqueHomeomorph := by
      funext p; simp [Function.comp_apply, uniqueEval_mk]
    rw [heq]; exact OrderedConfigurationSpace.uniqueHomeomorph.continuous
  continuous_invFun := continuous_mk.comp OrderedConfigurationSpace.uniqueHomeomorph.symm.continuous

@[simp, grind =] theorem uniqueHomeomorph_mk [Unique I] (p : OrderedConfigurationSpace X I) :
    uniqueHomeomorph (mk p) = p default := by
  have heq : uniqueHomeomorph (mk p) = uniqueEval (mk p) := by unfold uniqueHomeomorph; rfl
  rw [heq, uniqueEval_mk]

@[simp, grind =] theorem uniqueHomeomorph_symm_apply [Unique I] (x : X) :
    uniqueHomeomorph.symm x = mk (OrderedConfigurationSpace.uniqueHomeomorph (I := I).symm x) := by
  unfold uniqueHomeomorph; rfl

/-- For a singleton index type `I`, the unordered configuration `uniqueHomeomorph.symm x` has
singleton support `{x}`. -/
@[grind =] theorem support_uniqueHomeomorph_symm [Unique I] (x : X) :
    (uniqueHomeomorph (I := I).symm x).support = {x} := by
  rw [uniqueHomeomorph_symm_apply, support_mk]; ext y; simp [eq_comm]

end Topological

/-! ### Canonical bridge to `PaperLib.Sym.configSet X n` -/

section SymBridge

private def toSymConfigSet (X : Type*) [TopologicalSpace X] (n : ℕ) :
    UnorderedConfigurationSpace X (Fin n) → ↥(PaperLib.Sym.configSet X n) :=
  UnorderedConfigurationSpace.lift
    (fun p ↦ PaperLib.Sym.configOfFn
      (OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n p))
    (fun σ p ↦ by
      rw [OrderedConfigurationSpace.finHomeomorphOrderedConfigSet_smul]
      exact PaperLib.Sym.configOfFn_eq_iff_mem_orbit.mpr (MulAction.mem_orbit _ σ))

private lemma toSymConfigSet_mk (X : Type*) [TopologicalSpace X] (n : ℕ)
    (p : OrderedConfigurationSpace X (Fin n)) :
    toSymConfigSet X n (mk p) =
      PaperLib.Sym.configOfFn (OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n p) := by
  unfold toSymConfigSet; rw [UnorderedConfigurationSpace.lift_mk]

private lemma bijective_toSymConfigSet (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Function.Bijective (toSymConfigSet X n) := by
  refine ⟨fun c c' h ↦ ?_, fun s ↦ ?_⟩
  · induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    induction c' using UnorderedConfigurationSpace.inductionOn with | h q => ?_
    rw [toSymConfigSet_mk, toSymConfigSet_mk, PaperLib.Sym.configOfFn_eq_iff_mem_orbit,
      MulAction.mem_orbit_iff] at h
    obtain ⟨σ, hσ⟩ := h
    rw [← OrderedConfigurationSpace.finHomeomorphOrderedConfigSet_smul] at hσ
    exact mk_eq_mk_iff.mpr
      ⟨σ, (OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n).injective hσ⟩
  · obtain ⟨q, rfl⟩ := PaperLib.Sym.configOfFn_surjective s
    exact ⟨mk ((OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n).symm q),
      by rw [toSymConfigSet_mk, Homeomorph.apply_symm_apply]⟩

private noncomputable def finEquivSymConfigSet (X : Type*) [TopologicalSpace X] (n : ℕ) :
    UnorderedConfigurationSpace X (Fin n) ≃ ↥(PaperLib.Sym.configSet X n) :=
  Equiv.ofBijective (toSymConfigSet X n) (bijective_toSymConfigSet X n)

private lemma finEquivSymConfigSet_mk (X : Type*) [TopologicalSpace X] (n : ℕ)
    (p : OrderedConfigurationSpace X (Fin n)) :
    finEquivSymConfigSet X n (mk p) =
      PaperLib.Sym.configOfFn (OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n p) := by
  unfold finEquivSymConfigSet
  exact (Equiv.ofBijective_apply (toSymConfigSet X n)
    (bijective_toSymConfigSet X n) (mk p)).trans (toSymConfigSet_mk X n p)

/-- Unconditionally (without separation assumptions on `X`), descending the unordered-tuple
projection `OrderedConfigurationSpace X (Fin n) → ↥(PaperLib.Sym.configSet X n)` yields a canonical
homeomorphism `UnorderedConfigurationSpace X (Fin n) ≃ₜ ↥(PaperLib.Sym.configSet X n)` onto the
collision-free locus in the `n`-th symmetric power `Sym X n`. -/
noncomputable def finHomeomorphSymConfigSet (X : Type*) [TopologicalSpace X] (n : ℕ) :
    UnorderedConfigurationSpace X (Fin n) ≃ₜ ↥(PaperLib.Sym.configSet X n) where
  toEquiv := finEquivSymConfigSet X n
  continuous_toFun := isQuotientMap_mk.continuous_iff.mpr <| by
    have heq : (finEquivSymConfigSet X n).toFun ∘ mk =
        PaperLib.Sym.configOfFn ∘ OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n :=
      funext (finEquivSymConfigSet_mk X n)
    rw [heq]
    exact PaperLib.Sym.continuous_configOfFn.comp
      (OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n).continuous
  continuous_invFun := by
    have hquot : IsQuotientMap
        (PaperLib.Sym.configOfFn ∘ OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n) :=
      PaperLib.Sym.isOpenQuotientMap_configOfFn.isQuotientMap.comp
        (OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n).isQuotientMap
    refine hquot.continuous_iff.mpr ?_
    have heq : (finEquivSymConfigSet X n).invFun ∘
        (PaperLib.Sym.configOfFn ∘ OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n) =
          mk :=
      funext fun p ↦ by
        change (finEquivSymConfigSet X n).symm
          (PaperLib.Sym.configOfFn
            (OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n p)) = mk p
        rw [← finEquivSymConfigSet_mk X n p]
        exact (finEquivSymConfigSet X n).symm_apply_apply (mk p)
    rw [heq]
    exact continuous_mk

/-- On orbit representatives `mk p`, `finHomeomorphSymConfigSet X n` evaluates to
`PaperLib.Sym.configOfFn` of the corresponding point in `PaperLib.Sym.orderedConfigSet X n`. -/
@[grind =] theorem finHomeomorphSymConfigSet_mk (X : Type*) [TopologicalSpace X] (n : ℕ)
    (p : OrderedConfigurationSpace X (Fin n)) :
    finHomeomorphSymConfigSet X n (mk p) =
      PaperLib.Sym.configOfFn (OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n p) := by
  unfold finHomeomorphSymConfigSet; exact finEquivSymConfigSet_mk X n p

@[simp, grind =] theorem coe_finHomeomorphSymConfigSet_mk (X : Type*) [TopologicalSpace X] (n : ℕ)
    (p : OrderedConfigurationSpace X (Fin n)) :
    ((finHomeomorphSymConfigSet X n (mk p) : PaperLib.Sym.configSet X n) : Sym X n) =
      Sym.ofFn (⇑p) := by
  rw [finHomeomorphSymConfigSet_mk, PaperLib.Sym.coe_configOfFn,
    OrderedConfigurationSpace.coe_finHomeomorphOrderedConfigSet_apply]

@[simp, grind =] theorem finHomeomorphSymConfigSet_symm_configOfFn (X : Type*) [TopologicalSpace X]
    (n : ℕ) (q : ↥(PaperLib.Sym.orderedConfigSet X n)) :
    (finHomeomorphSymConfigSet X n).symm (PaperLib.Sym.configOfFn q) =
      mk ((OrderedConfigurationSpace.finHomeomorphOrderedConfigSet X n).symm q) := by
  apply (finHomeomorphSymConfigSet X n).injective
  rw [Homeomorph.apply_symm_apply, finHomeomorphSymConfigSet_mk, Homeomorph.apply_symm_apply]

@[simp, grind =] theorem mem_coe_finHomeomorphSymConfigSet_iff {X : Type*} [TopologicalSpace X]
    {n : ℕ} {c : UnorderedConfigurationSpace X (Fin n)} {x : X} :
    x ∈ ((finHomeomorphSymConfigSet X n c : PaperLib.Sym.configSet X n) : Sym X n) ↔
      x ∈ c.support := by
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  rw [coe_finHomeomorphSymConfigSet_mk, support_mk, Sym.mem_ofFn, Set.mem_range]

end SymBridge

/-! ### Domain-authentic non-vacuity and non-tautology witnesses on `ℤ` -/

section Witnesses

/-- Domain-authentic degree-`3` witness on `ℤ`: the two distinct ordered configurations
`![0, 1, 2]` and `![2, 0, 1]` in `OrderedConfigurationSpace ℤ (Fin 3)` project to the exact same
unordered configuration in `UnorderedConfigurationSpace ℤ (Fin 3)` with support `{0, 1, 2}` and
`mk`-fiber of exact cardinality `3! = 6`, whereas `![0, 1, 3]` projects to a strictly distinct
unordered configuration. -/
private theorem exists_three_int_witness :
    ∃ p₁ p₂ p₃ : OrderedConfigurationSpace ℤ (Fin 3),
      ⇑p₁ = ![0, 1, 2] ∧ ⇑p₂ = ![2, 0, 1] ∧ ⇑p₃ = ![0, 1, 3] ∧
      p₁ ≠ p₂ ∧ mk p₁ = mk p₂ ∧ (mk p₁).support = ({0, 1, 2} : Set ℤ) ∧
      Nat.card (mk ⁻¹' {mk p₁}) = 6 ∧ mk p₁ ≠ mk p₃ := by
  let p₁ : OrderedConfigurationSpace ℤ (Fin 3) := ⟨![0, 1, 2], by decide⟩
  let p₂ : OrderedConfigurationSpace ℤ (Fin 3) := ⟨![2, 0, 1], by decide⟩
  let p₃ : OrderedConfigurationSpace ℤ (Fin 3) := ⟨![0, 1, 3], by decide⟩
  have hsupp₁ : Set.range (⇑p₁) = ({0, 1, 2} : Set ℤ) := by
    ext x; simp only [p₁, OrderedConfigurationSpace.mk_apply, Set.mem_range, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hsupp₂ : Set.range (⇑p₂) = ({0, 1, 2} : Set ℤ) := by
    ext x; simp only [p₂, OrderedConfigurationSpace.mk_apply, Set.mem_range, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨p₁, p₂, p₃, rfl, rfl, rfl, ?_, mk_eq_mk_iff_range_eq.mpr (hsupp₁.trans hsupp₂.symm),
    by rw [support_mk, hsupp₁], by rw [natCard_fiber, Nat.card_fin]; rfl, ?_⟩
  · intro h12; have h0 : p₁ 0 = p₂ 0 := DFunLike.congr_fun h12 0; simp [p₁, p₂] at h0
  · intro h13
    have hmem : (3 : ℤ) ∈ (mk p₁).support := by rw [h13, mem_support_mk]; exact ⟨2, rfl⟩
    rw [support_mk, hsupp₁] at hmem; simp at hmem

/-- `UnorderedConfigurationSpace ℤ (Fin 3)` is a nontrivial type, witnessed by `{0, 1, 2}` and
`{0, 1, 3}`. -/
instance instNontrivialIntFinThree : Nontrivial (UnorderedConfigurationSpace ℤ (Fin 3)) := by
  obtain ⟨p₁, _, p₃, _, _, _, _, _, _, _, hne⟩ := exists_three_int_witness
  exact ⟨mk p₁, mk p₃, hne⟩

end Witnesses

end UnorderedConfigurationSpace

end PaperLib.Topology
