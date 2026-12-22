module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import PaperLib.ModelTheory.Fraisse.RamseyTransfer

import Mathlib.Basic.Denumerable
import Mathlib.Data.Rat.Encodable
import Mathlib.GroupTheory.CosetCover
import Mathlib.Order.Interval.Set.Infinite

/-!
# Automorphism Algebraic Closure, Neumann Separation, and Orbit Completion

B. H. Neumann's orbit-separation lemma for group actions with infinite orbits, the
automorphism-group algebraic closure $\mathrm{acl}_{\mathrm{Aut}}$ and no-algebraicity on
first-order structures, quantifier-free types and $R$-ultrahomogeneity, and canonical
orbit-completion expansions preserving the permutation automorphism group and algebraic closure.

## Main declarations

- `PaperLib.MulAction.exists_disjoint_smul_of_infinite_orbit_on`,
  `PaperLib.MulAction.exists_disjoint_smul_of_forall_infinite_orbit`,
  `PaperLib.MulAction.exists_disjoint_smul_finset_of_forall_infinite_orbit`,
  `PaperLib.MulAction.exists_disjoint_smul_multiplicative_int`,
  `PaperLib.MulAction.not_exists_disjoint_smul_perm_fin2`: Neumann's orbit-separation lemma
  (per-element and global infinite-orbit forms), its `Finset` specialization, and positive/negative
  witnesses.
- `PaperLib.FirstOrder.Language.autFixingSubgroup`, `PaperLib.FirstOrder.Language.autOrbit`,
  `PaperLib.FirstOrder.Language.autAcl`, `PaperLib.FirstOrder.Language.tupleAutAcl`,
  `PaperLib.FirstOrder.Language.finitaryAutAcl`,
  `PaperLib.FirstOrder.Language.AutAction.instSMul`,
  `PaperLib.FirstOrder.Language.AutAction.instMulAction`: pointwise stabilizers, automorphism
  orbits, automorphism-group and finitary algebraic closure, and scoped `M ≃[L] M` action on `M`.
- `PaperLib.FirstOrder.Language.autAcl_union_of_finite`,
  `PaperLib.FirstOrder.Language.autAcl_union_autAcl_empty`,
  `PaperLib.FirstOrder.Language.finitaryAutAcl_eq_autAcl_of_finite`,
  `PaperLib.FirstOrder.Language.finitaryAutAcl_idempotent`,
  `PaperLib.FirstOrder.Language.funMap_mem_tupleAutAcl`,
  `PaperLib.FirstOrder.Language.Equiv.image_autAcl`,
  `PaperLib.FirstOrder.Language.autAcl_eq_of_aut_eq`,
  `PaperLib.FirstOrder.Language.infinite_orbit_of_not_mem_autAcl_empty`,
  `PaperLib.FirstOrder.Language.exists_disjoint_image_of_disjoint_autAcl_empty`: finite absorption,
  finitary closure, function-symbol inclusion, isomorphism/automorphism invariance, stabilization,
  and Neumann orbit separation outside a finite `autAcl L ∅`.
- `PaperLib.FirstOrder.Language.HasNoAlgebraicity`,
  `PaperLib.FirstOrder.Language.HasNoAlgebraicity.funMap_mem_range`,
  `PaperLib.FirstOrder.Language.HasNoAlgebraicity.isEmpty_functions_zero`,
  `PaperLib.FirstOrder.Language.hasNoAlgebraicity_iff_forall_tuple`,
  `PaperLib.FirstOrder.Language.hasNoAlgebraicity_iff_forall_infinite_orbit`,
  `PaperLib.FirstOrder.Language.hasNoAlgebraicity_empty_nat`,
  `PaperLib.FirstOrder.Language.hasNoAlgebraicity_rat_order`,
  `PaperLib.FirstOrder.Language.not_hasNoAlgebraicity_of_finite`,
  `PaperLib.FirstOrder.Language.exists_infinite_autAcl_empty_strict_subset`: no-algebraicity
  predicate, characterizations, positive/negative witnesses, and infinite-base sharpness witness.
- `PaperLib.FirstOrder.Language.SameQFType`,
  `PaperLib.FirstOrder.Language.isUltrahomogeneous_iff_sameQFType`,
  `PaperLib.FirstOrder.Language.CapturesQFType`,
  `PaperLib.FirstOrder.Language.IsRUltrahomogeneous`: quantifier-free type equivalence,
  characterization of `IsUltrahomogeneous` over arbitrary languages, and $R$-ultrahomogeneity.
- `PaperLib.FirstOrder.Language.tupleOrbitSetoid`, `PaperLib.FirstOrder.Language.orbitLanguage`,
  `PaperLib.FirstOrder.Language.orbitInclusion`, `PaperLib.FirstOrder.Language.orbitStructure`,
  `PaperLib.FirstOrder.Language.OrbitExpanded`,
  `PaperLib.FirstOrder.Language.autEquivOrbitExpanded`,
  `PaperLib.FirstOrder.Language.autAcl_orbitExpanded`,
  `PaperLib.FirstOrder.Language.isRUltrahomogeneous_orbitExpanded`: canonical orbit-completion
  expansion, exact automorphism-group and `autAcl` preservation, and unconditional
  $R$-ultrahomogeneity.

## References

* Clinton Conley, Colin Jahel, Aristotelis Panagiotopoulos, *Quasi-invariant measures
  concentrating on countable structures*, arXiv:2408.07454 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Pointwise

universe u v u' v' w w'

/-! ### 1. Neumann's Orbit-Separation Lemma -/

namespace PaperLib.MulAction

open _root_.MulAction

section NeumannSeparation
variable {G Ω : Type*} [Group G] [_root_.MulAction G Ω]

/-- **Neumann's separation lemma**: if every element of a finite subset `Γ ⊆ Ω` has infinite
`G`-orbit, then for any finite `Δ ⊆ Ω` there exists `g : G` such that `g • Γ` is disjoint from
`Δ`. -/
theorem exists_disjoint_smul_of_infinite_orbit_on {Γ Δ : Set Ω}
    (hinf : ∀ x ∈ Γ, (orbit G x).Infinite) (hΓ : Γ.Finite) (hΔ : Δ.Finite) :
    ∃ g : G, Disjoint (g • Γ) Δ := by
  classical
  by_contra! hndisj
  let s : Finset (Ω × Ω) := (hΓ.prod hΔ).toFinset.filter fun p ↦ ∃ g : G, g • p.1 = p.2
  let g₀ : s → G := fun p ↦ (Finset.mem_filter.mp p.property).2.choose
  have hg₀ (p : s) : g₀ p • p.val.1 = p.val.2 := (Finset.mem_filter.mp p.property).2.choose_spec
  let H : s → Subgroup G := fun p ↦ stabilizer G p.val.1
  have hcovers : ⋃ p ∈ (Finset.univ : Finset s), g₀ p • (H p : Set G) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    obtain ⟨_, ⟨x, hxΓ, rfl⟩, hyΔ⟩ := Set.not_disjoint_iff.mp (hndisj g)
    have hmem : (x, g • x) ∈ s := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_prod]
      exact ⟨⟨hxΓ, hyΔ⟩, ⟨g, rfl⟩⟩
    let p : s := ⟨(x, g • x), hmem⟩
    refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ p, ?_⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact (hg₀ p).symm
  obtain ⟨p, -, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcovers
  have : Finite (G ⧸ H p) := @Subgroup.finite_quotient_of_finiteIndex _ _ (H p) hfi
  have hpΓ : p.val.1 ∈ Γ :=
    (Set.mem_prod.mp ((Set.Finite.mem_toFinset (hΓ.prod hΔ)).mp
        (Finset.mem_filter.mp p.property).1)).1
  exact hinf p.val.1 hpΓ <| Set.finite_coe_iff.mp <|
    Finite.of_equiv (G ⧸ H p) (orbitEquivQuotientStabilizer G p.val.1).symm

/-- **Neumann's separation lemma** (global infinite-orbit form): if every `G`-orbit on `Ω` is
infinite, then any two finite subsets `Γ, Δ ⊆ Ω` can be separated by some `g : G`. -/
theorem exists_disjoint_smul_of_forall_infinite_orbit
    (hinf : ∀ x : Ω, (orbit G x).Infinite) {Γ Δ : Set Ω}
    (hΓ : Γ.Finite) (hΔ : Δ.Finite) : ∃ g : G, Disjoint (g • Γ) Δ :=
  exists_disjoint_smul_of_infinite_orbit_on (fun x _ ↦ hinf x) hΓ hΔ

/-- `Finset` specialization of
`PaperLib.MulAction.exists_disjoint_smul_of_forall_infinite_orbit`. -/
theorem exists_disjoint_smul_finset_of_forall_infinite_orbit [DecidableEq Ω]
    (hinf : ∀ x : Ω, (orbit G x).Infinite) (Γ Δ : Finset Ω) :
    ∃ g : G, Disjoint (g • Γ) Δ := by
  obtain ⟨g, hg⟩ :=
    exists_disjoint_smul_of_forall_infinite_orbit hinf Γ.finite_toSet Δ.finite_toSet
  exact ⟨g, Finset.disjoint_coe.mp (by simpa [Finset.coe_smul_finset] using hg)⟩

namespace FixingSubgroupCompl

/-- Scoped action of pointwise stabilizers on the complement `{x : Ω // x ∉ s}`. -/
scoped instance instSMulFixingSubgroupCompl {s : Set Ω} :
    SMul (fixingSubgroup G s) {x : Ω // x ∉ s} where
  smul g x := ⟨(g : G) • x.val, fun hgx ↦ x.property <| by
    have hinv := (mem_fixingSubgroup_iff G).mp g⁻¹.property ((g : G) • x.val) hgx
    rw [Subgroup.coe_inv, inv_smul_smul] at hinv; exact hinv.symm ▸ hgx⟩

@[scoped simp] theorem fixingSubgroupCompl_coe_smul {s : Set Ω} (g : fixingSubgroup G s)
    (x : {x : Ω // x ∉ s}) : ((g • x : {x : Ω // x ∉ s}) : Ω) = (g : G) • (x : Ω) := rfl

/-- Scoped `MulAction` of `fixingSubgroup G s` on the complement `{x : Ω // x ∉ s}`. -/
scoped instance instMulActionFixingSubgroupCompl {s : Set Ω} :
    _root_.MulAction (fixingSubgroup G s) {x : Ω // x ∉ s} where
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

end FixingSubgroupCompl
end NeumannSeparation

/-- Positive benchmark for Neumann's separation lemma: the translation action of `Multiplicative ℤ`
on `ℤ` has all orbits infinite and separates every pair of finite subsets of `ℤ`. -/
theorem exists_disjoint_smul_multiplicative_int {Γ Δ : Set ℤ}
    (hΓ : Γ.Finite) (hΔ : Δ.Finite) : ∃ g : Multiplicative ℤ, Disjoint (g • Γ) Δ := by
  refine exists_disjoint_smul_of_forall_infinite_orbit (fun x ↦ ?_) hΓ hΔ
  have horb : orbit (Multiplicative ℤ) x = Set.univ :=
    Set.eq_univ_of_forall fun y ↦
      ⟨Multiplicative.ofAdd (y - x), show (y - x) + x = y from sub_add_cancel y x⟩
  exact horb ▸ Set.infinite_univ

/-- Sharpness witness for Neumann's separation lemma: when `Equiv.Perm (Fin 2)` acts on `Fin 2`,
every orbit is finite, and the finite subsets `{0}` and `Set.univ` cannot be separated. -/
theorem not_exists_disjoint_smul_perm_fin2 :
    (∀ x : Fin 2, (orbit (Equiv.Perm (Fin 2)) x).Finite) ∧
      ({0} : Set (Fin 2)).Finite ∧ (Set.univ : Set (Fin 2)).Finite ∧
      ¬ ∃ g : Equiv.Perm (Fin 2),
        Disjoint (g • ({0} : Set (Fin 2))) (Set.univ : Set (Fin 2)) := by
  refine ⟨fun _ ↦ Set.toFinite _, Set.finite_singleton 0, Set.finite_univ, ?_⟩
  rintro ⟨g, hg⟩
  exact Set.disjoint_iff.mp hg ⟨⟨0, rfl, rfl⟩, Set.mem_univ (g • (0 : Fin 2))⟩

end PaperLib.MulAction

/-! ### 2. Automorphism Algebraic Closure and No-Algebraicity -/

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
  _root_.CategoryTheory
open scoped PaperLib.FirstOrder.Language.AutGroup

/-- The subgroup of `L`-automorphisms of `M` fixing a parameter set `A` pointwise. -/
@[expose] def autFixingSubgroup (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) :
    Subgroup (M ≃[L] M) where
  carrier := {g : M ≃[L] M | ∀ a ∈ A, g a = a}
  mul_mem' {g h} hg hh a ha := by change g (h a) = a; rw [hh a ha, hg a ha]
  one_mem' _ _ := rfl
  inv_mem' {g} hg a ha := by change g.symm a = a; exact g.symm_apply_eq.mpr (hg a ha).symm

@[grind =] theorem mem_autFixingSubgroup_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Set M} {g : M ≃[L] M} :
    g ∈ autFixingSubgroup L A ↔ ∀ a ∈ A, g a = a := Iff.rfl

/-- The orbit of `b : M` under the pointwise stabilizer `autFixingSubgroup L A`. -/
@[expose] def autOrbit (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) (b : M) :
    Set M :=
  {y : M | ∃ g ∈ autFixingSubgroup L A, g b = y}

@[grind =] theorem mem_autOrbit_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} {b y : M} : y ∈ autOrbit L A b ↔ ∃ g ∈ autFixingSubgroup L A, g b = y := Iff.rfl

/-- Automorphism-group algebraic closure $\mathrm{acl}_{\mathrm{Aut}}(A)$: the set of elements of
`M` whose orbit under `autFixingSubgroup L A` is finite. -/
@[expose] def autAcl (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) : Set M :=
  {b : M | (autOrbit L A b).Finite}

theorem autAcl_def (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) :
    autAcl L A = {b : M | (autOrbit L A b).Finite} := rfl

/-- Automorphism-group algebraic closure of the range of a finite tuple `a : Fin n → M`. -/
@[expose] def tupleAutAcl (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}
    (a : Fin n → M) : Set M := autAcl L (Set.range a)

theorem tupleAutAcl_def (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}
    (a : Fin n → M) : tupleAutAcl L a = autAcl L (Set.range a) := rfl

/-- Finitary automorphism-group algebraic closure `acl_Aut^fin(S)`: union of `autAcl L F` over
all finite subsets `F ⊆ S`. -/
@[expose] def finitaryAutAcl (L : Language.{u, v}) {M : Type w} [L.Structure M] (S : Set M) :
    Set M :=
  ⋃ (F : Finset M) (_ : (F : Set M) ⊆ S), autAcl L (F : Set M)

theorem finitaryAutAcl_def (L : Language.{u, v}) {M : Type w} [L.Structure M] (S : Set M) :
    finitaryAutAcl L S = ⋃ (F : Finset M) (_ : (F : Set M) ⊆ S), autAcl L (F : Set M) := rfl

namespace AutAction
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Scoped evaluation action of first-order automorphisms `M ≃[L] M` on `M`. -/
scoped instance instSMul : SMul (M ≃[L] M) M := ⟨fun g x ↦ g x⟩

theorem smul_def (g : M ≃[L] M) (x : M) : g • x = g x := rfl

/-- Scoped `MulAction` of the automorphism group `M ≃[L] M` on `M`. -/
scoped instance instMulAction : MulAction (M ≃[L] M) M where
  one_smul _ := rfl; mul_smul _ _ _ := rfl

@[scoped simp] theorem autFixingSubgroup_eq_fixingSubgroup (A : Set M) :
    autFixingSubgroup L A = fixingSubgroup (M ≃[L] M) A := by
  ext g; simp [mem_autFixingSubgroup_iff, mem_fixingSubgroup_iff, smul_def]

@[scoped simp] theorem autOrbit_eq_orbit (A : Set M) (b : M) :
    autOrbit L A b = MulAction.orbit (autFixingSubgroup L A) b := by
  ext y; exact ⟨fun ⟨g, hg, hy⟩ ↦ ⟨⟨g, hg⟩, hy⟩, fun ⟨g, hy⟩ ↦ ⟨g.val, g.property, hy⟩⟩

theorem mem_autAcl_iff_finite_orbit {A : Set M} {b : M} :
    b ∈ autAcl L A ↔ (MulAction.orbit (autFixingSubgroup L A) b).Finite := by
  rw [autAcl_def]; change (autOrbit L A b).Finite ↔ _; rw [autOrbit_eq_orbit]

end AutAction

section AutAclProperties
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

@[simp, grind =] theorem mem_autAcl_iff {A : Set M} {b : M} :
    b ∈ autAcl L A ↔ (autOrbit L A b).Finite := Iff.rfl

@[simp, grind =] theorem mem_tupleAutAcl_iff {n : ℕ} {a : Fin n → M} {b : M} :
    b ∈ tupleAutAcl L a ↔ b ∈ autAcl L (Set.range a) := Iff.rfl

@[grind =] theorem mem_finitaryAutAcl_iff {S : Set M} {b : M} :
    b ∈ finitaryAutAcl L S ↔ ∃ F : Finset M, (F : Set M) ⊆ S ∧ b ∈ autAcl L (F : Set M) := by
  simp [finitaryAutAcl_def]

/-- Every element of `A` has singleton orbit under `autFixingSubgroup L A` and hence belongs to
`autAcl L A`. -/
theorem subset_autAcl {A : Set M} : A ⊆ autAcl L A := fun a ha ↦
  (Set.finite_singleton a).subset <| by
    rintro _ ⟨g, hg, rfl⟩
    exact Set.mem_singleton_iff.mpr (mem_autFixingSubgroup_iff.mp hg a ha)

/-- Monotonicity of `autAcl`: enlarging the parameter set shrinks the pointwise stabilizer and thus
enlarges the set of finite-orbit elements. -/
theorem autAcl_mono {A B : Set M} (hAB : A ⊆ B) : autAcl L A ⊆ autAcl L B := fun _ hb ↦
  hb.subset <| by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, fun a ha ↦ hg a (hAB ha), rfl⟩

open scoped AutAction in
/-- **Finite absorption for `autAcl`**: adjoining a finite subset `B ⊆ autAcl L A` does not enlarge
`autAcl L A`. -/
theorem autAcl_union_of_finite {A B : Set M} (hB : B.Finite) (hBA : B ⊆ autAcl L A) :
    autAcl L (A ∪ B) = autAcl L A := by
  refine Set.Subset.antisymm (fun c hc ↦ ?_) (autAcl_mono Set.subset_union_left)
  rw [AutAction.mem_autAcl_iff_finite_orbit] at hc ⊢
  let GA := autFixingSubgroup L A
  let K : Subgroup GA := (autFixingSubgroup L (A ∪ B)).subgroupOf GA
  have : Finite B := hB.to_subtype
  have hKeq : K = ⨅ b : B, MulAction.stabilizer GA (b : M) := by
    ext g
    rw [Subgroup.mem_subgroupOf, mem_autFixingSubgroup_iff, Subgroup.mem_iInf]
    refine ⟨fun hg b ↦ MulAction.mem_stabilizer_iff.mpr (hg b.val
        (Or.inr b.property)), fun hg x hx ↦ ?_⟩
    rcases hx with hxA | hxB
    · exact mem_autFixingSubgroup_iff.mp g.property x hxA
    · exact MulAction.mem_stabilizer_iff.mp (hg ⟨x, hxB⟩)
  have hstab_fi (b : B) : (MulAction.stabilizer GA (b : M)).FiniteIndex := by
    have : Finite (MulAction.orbit GA (b : M)) :=
      (AutAction.mem_autAcl_iff_finite_orbit.mp (hBA b.property)).to_subtype
    have : Finite (GA ⧸ MulAction.stabilizer GA (b : M)) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer GA (b : M))
    exact Subgroup.finiteIndex_of_finite_quotient
  have : K.FiniteIndex := hKeq ▸ Subgroup.finiteIndex_iInf hstab_fi
  have : Finite (GA ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have horbK : (MulAction.orbit K c).Finite :=
    hc.subset <| by rintro _ ⟨k, rfl⟩; exact ⟨⟨k.val.val, Subgroup.mem_subgroupOf.mp k.property⟩,
        rfl⟩
  have : Finite (MulAction.orbit K c) := horbK.to_subtype
  refine (Set.finite_range fun p : (GA ⧸ K) × MulAction.orbit K c ↦
    (Quotient.out p.1 : GA) • (p.2 : M)).subset ?_
  rintro _ ⟨g, rfl⟩
  let q : GA ⧸ K := QuotientGroup.mk g
  let k : K := ⟨(Quotient.out q)⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q)⟩
  refine ⟨(q, ⟨k • c, ⟨k, rfl⟩⟩), ?_⟩
  change (Quotient.out q : GA) • (((Quotient.out q)⁻¹ * g : GA) • c) = g • c
  rw [← mul_smul, mul_inv_cancel_left]

/-- Adjoining `autAcl L ∅` to any parameter set `A` leaves `autAcl L A` unchanged whenever
`autAcl L ∅` is finite. -/
theorem autAcl_union_autAcl_empty {A : Set M} (hemp : (autAcl L (∅ : Set M)).Finite) :
    autAcl L (A ∪ autAcl L (∅ : Set M)) = autAcl L A :=
  autAcl_union_of_finite hemp (autAcl_mono (Set.empty_subset A))

/-- When `autAcl L ∅` is finite, `autAcl` is idempotent at `autAcl L ∅`. -/
theorem autAcl_autAcl_empty_of_finite (hemp : (autAcl L (∅ : Set M)).Finite) :
    autAcl L (autAcl L (∅ : Set M)) = autAcl L (∅ : Set M) := by
  simpa [Set.empty_union] using autAcl_union_autAcl_empty (A := (∅ : Set M)) hemp

/-- Extensivity of `finitaryAutAcl`: `S ⊆ finitaryAutAcl L S`. -/
theorem subset_finitaryAutAcl {S : Set M} : S ⊆ finitaryAutAcl L S := fun x hx ↦
  mem_finitaryAutAcl_iff.mpr ⟨{x}, by simp [hx], subset_autAcl (by simp)⟩

/-- Monotonicity of `finitaryAutAcl`. -/
theorem finitaryAutAcl_mono {S T : Set M} (hST : S ⊆ T) :
    finitaryAutAcl L S ⊆ finitaryAutAcl L T := fun _ hb ↦ by
  obtain ⟨F, hFS, hbF⟩ := mem_finitaryAutAcl_iff.mp hb
  exact mem_finitaryAutAcl_iff.mpr ⟨F, hFS.trans hST, hbF⟩

/-- On finite subsets `A`, `finitaryAutAcl L A = autAcl L A`. -/
theorem finitaryAutAcl_eq_autAcl_of_finite {A : Set M} (hA : A.Finite) :
    finitaryAutAcl L A = autAcl L A := by
  refine Set.Subset.antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨F, hFA, hbF⟩ := mem_finitaryAutAcl_iff.mp hb
    exact autAcl_mono hFA hbF
  · exact mem_finitaryAutAcl_iff.mpr ⟨hA.toFinset, by simp, by simpa using hb⟩

/-- **Idempotence of `finitaryAutAcl`**: `finitaryAutAcl L (finitaryAutAcl L S) =
finitaryAutAcl L S` for every subset `S ⊆ M`. -/
theorem finitaryAutAcl_idempotent (S : Set M) :
    finitaryAutAcl L (finitaryAutAcl L S) = finitaryAutAcl L S := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_) subset_finitaryAutAcl
  obtain ⟨F, hFS, hxF⟩ := mem_finitaryAutAcl_iff.mp hx
  have hpick : ∀ u : F, ∃ A : Finset M, (A : Set M) ⊆ S ∧ u.val ∈ autAcl L (A : Set M) :=
    fun u ↦ mem_finitaryAutAcl_iff.mp (hFS u.property)
  let A : Finset M := Finset.univ.biUnion fun u : F ↦ (hpick u).choose
  have hAS : (A : Set M) ⊆ S := by
    intro y hy
    rcases Finset.mem_coe.mp hy |> Finset.mem_biUnion.mp with ⟨u, -, hyu⟩
    exact (hpick u).choose_spec.1 hyu
  have hFA : (F : Set M) ⊆ autAcl L (A : Set M) := by
    intro u hu
    refine autAcl_mono ?_ (hpick ⟨u, hu⟩).choose_spec.2
    intro y hy
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, hy⟩)
  have hxA : x ∈ autAcl L (A : Set M) := by
    rw [← autAcl_union_of_finite F.finite_toSet hFA]
    exact autAcl_mono Set.subset_union_right hxF
  exact mem_finitaryAutAcl_iff.mpr ⟨A, hAS, hxA⟩

/-- Every `L`-function evaluation `Structure.funMap f a` lies in `tupleAutAcl L a`. -/
theorem funMap_mem_tupleAutAcl {n : ℕ} (f : L.Functions n) (a : Fin n → M) :
    Structure.funMap f a ∈ tupleAutAcl L a :=
  (Set.finite_singleton (Structure.funMap f a)).subset <| by
    rintro _ ⟨g, hg, rfl⟩
    have hcomp : g ∘ a = a := funext fun i ↦ mem_autFixingSubgroup_iff.mp hg (a i) ⟨i, rfl⟩
    rw [Set.mem_singleton_iff, g.map_fun, hcomp]

/-- Isomorphism equivariance of membership in `autAcl`. -/
nonrec theorem Equiv.mem_autAcl_iff (e : M ≃[L] N) {A : Set M} {b : M} :
    e b ∈ autAcl L (e '' A) ↔ b ∈ autAcl L A := by
  rw [PaperLib.FirstOrder.Language.mem_autAcl_iff, PaperLib.FirstOrder.Language.mem_autAcl_iff]
  have horb : autOrbit L (e '' A) (e b) = e '' autOrbit L A b := by
    ext y; constructor
    · rintro ⟨h, hh, rfl⟩
      have hg : e.symm.comp (h.comp e) ∈ autFixingSubgroup L A := by
        rw [mem_autFixingSubgroup_iff]; intro a ha
        have hfix := mem_autFixingSubgroup_iff.mp hh (e a) ⟨a, ha, rfl⟩
        exact e.injective (by simpa using hfix)
      exact ⟨(e.symm.comp (h.comp e)) b, ⟨e.symm.comp (h.comp e), hg, rfl⟩, by
        change e (e.symm (h (e b))) = h (e b); simp⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have hh : e.comp (g.comp e.symm) ∈ autFixingSubgroup L (e '' A) := by
        rw [mem_autFixingSubgroup_iff]; rintro _ ⟨a, ha, rfl⟩
        have hfix : g a = a := mem_autFixingSubgroup_iff.mp hg a ha
        change e (g (e.symm (e a))) = e a; simp [hfix]
      exact ⟨e.comp (g.comp e.symm), hh, by change e (g (e.symm (e b))) = e (g b); simp⟩
  rw [horb, Set.finite_image_iff e.injective.injOn]

/-- Isomorphisms commute with `autAcl`. -/
theorem Equiv.image_autAcl (e : M ≃[L] N) (A : Set M) :
    e '' autAcl L A = autAcl L (e '' A) := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, (Equiv.mem_autAcl_iff e).mp (by rwa [e.apply_symm_apply]),
    e.apply_symm_apply y⟩⟩
  rintro ⟨b, hb, rfl⟩; exact (Equiv.mem_autAcl_iff e).mpr hb

/-- Isomorphisms commute with `tupleAutAcl`. -/
theorem Equiv.image_tupleAutAcl (e : M ≃[L] N) {n : ℕ} (a : Fin n → M) :
    e '' tupleAutAcl L a = tupleAutAcl L (e ∘ a) := by
  rw [tupleAutAcl_def, tupleAutAcl_def, Equiv.image_autAcl e (Set.range a), Set.range_comp]

private lemma image_eq_self_of_mem_autFixingSubgroup {A : Set M} {g : M ≃[L] M}
    (hg : g ∈ autFixingSubgroup L A) : g '' A = A := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, mem_autFixingSubgroup_iff.mp hg x hx⟩⟩
  rintro ⟨a, ha, rfl⟩; exact (mem_autFixingSubgroup_iff.mp hg a ha).symm ▸ ha

/-- `autFixingSubgroup L A` stabilizes `autAcl L A` setwise (with membership equivalence). -/
theorem mem_autAcl_of_mem_autFixingSubgroup {A : Set M} {g : M ≃[L] M}
    (hg : g ∈ autFixingSubgroup L A) {b : M} :
    g b ∈ autAcl L A ↔ b ∈ autAcl L A := by
  simpa [image_eq_self_of_mem_autFixingSubgroup hg] using
    Equiv.mem_autAcl_iff g (A := A) (b := b)

/-- Every automorphism in `autFixingSubgroup L A` maps `autAcl L A` onto itself. -/
theorem image_autAcl_of_mem_autFixingSubgroup {A : Set M} {g : M ≃[L] M}
    (hg : g ∈ autFixingSubgroup L A) : g '' autAcl L A = autAcl L A := by
  simpa [image_eq_self_of_mem_autFixingSubgroup hg] using Equiv.image_autAcl g A

/-- Global `(M ≃[L] M)`-invariance of membership in `autAcl L ∅`. -/
theorem Equiv.mem_autAcl_empty_iff (g : M ≃[L] M) {b : M} :
    g b ∈ autAcl L (∅ : Set M) ↔ b ∈ autAcl L (∅ : Set M) := by
  simpa using Equiv.mem_autAcl_iff g (A := (∅ : Set M)) (b := b)

/-- Global `(M ≃[L] M)`-invariance of `autAcl L ∅`. -/
@[simp] theorem Equiv.image_autAcl_empty (g : M ≃[L] M) :
    g '' autAcl L (∅ : Set M) = autAcl L (∅ : Set M) := by
  simpa using Equiv.image_autAcl g (∅ : Set M)

/-- **Infinite orbits outside a finite `autAcl L ∅`**: if `E = autAcl L ∅` is finite, then every
`x ∉ E` has infinite orbit under `autFixingSubgroup L E`. -/
theorem infinite_orbit_of_not_mem_autAcl_empty (hemp : (autAcl L (∅ : Set M)).Finite)
    {x : M} (hx : x ∉ autAcl L (∅ : Set M)) :
    (autOrbit L (autAcl L (∅ : Set M)) x).Infinite := by
  have hxnot : x ∉ autAcl L (autAcl L (∅ : Set M)) :=
    (autAcl_autAcl_empty_of_finite hemp).symm ▸ hx
  exact hxnot

open scoped PaperLib.MulAction.FixingSubgroupCompl AutAction in
/-- **Neumann separation outside a finite `autAcl L ∅` in `M`**: if `autAcl L ∅` is finite and
`Γ, Δ ⊆ M` are finite with `Γ` disjoint from `autAcl L ∅`, then some automorphism fixing
`autAcl L ∅` pointwise maps `Γ` disjointly from `Δ`. -/
theorem exists_disjoint_image_of_disjoint_autAcl_empty (hemp : (autAcl L (∅ : Set M)).Finite)
    {Γ Δ : Set M} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
    (hΓE : Disjoint Γ (autAcl L (∅ : Set M))) :
    ∃ g ∈ autFixingSubgroup L (autAcl L (∅ : Set M)), Disjoint (g '' Γ) Δ := by
  let C := {x : M // x ∉ autAcl L (∅ : Set M)}
  have hinf : ∀ x : C,
      (MulAction.orbit (fixingSubgroup (M ≃[L] M) (autAcl L (∅ : Set M))) x).Infinite :=
    fun x hfin ↦ by
      have himg : Subtype.val '' MulAction.orbit
          (fixingSubgroup (M ≃[L] M) (autAcl L (∅ : Set M))) x =
          autOrbit L (autAcl L (∅ : Set M)) x.val := by
        ext y
        exact ⟨by rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g.val,
            (AutAction.autFixingSubgroup_eq_fixingSubgroup (L := L) (M :=
                M) _).symm ▸ g.property, rfl⟩,
          by rintro ⟨g, hg, rfl⟩
             have hg' : g ∈ fixingSubgroup (M ≃[L] M) (autAcl L (∅ : Set M)) :=
               AutAction.autFixingSubgroup_eq_fixingSubgroup (L := L) (M := M) _ ▸ hg
             exact ⟨(⟨g, hg'⟩ : fixingSubgroup (M ≃[L] M) (autAcl L (∅ : Set M))) • x,
               ⟨⟨g, hg'⟩, rfl⟩, rfl⟩⟩
      exact infinite_orbit_of_not_mem_autAcl_empty hemp x.property (himg ▸ hfin.image Subtype.val)
  obtain ⟨g, hdisj⟩ := PaperLib.MulAction.exists_disjoint_smul_of_forall_infinite_orbit hinf
    (hΓ.preimage Subtype.val_injective.injOn) (hΔ.preimage Subtype.val_injective.injOn)
  refine ⟨g.val, (AutAction.autFixingSubgroup_eq_fixingSubgroup (L := L) (M :=
      M) _).symm ▸ g.property,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hxΓ, rfl⟩ hxΔ
  let xc : C := ⟨x, Set.disjoint_left.mp hΓE hxΓ⟩
  have hmem : g • xc ∈ g • ((Subtype.val : C → M) ⁻¹' Γ) := Set.mem_smul_set.mpr ⟨xc, hxΓ, rfl⟩
  exact Set.disjoint_left.mp hdisj hmem (show (g • xc).val ∈ Δ from hxΔ)
end AutAclProperties

section AutAclInvariance
variable {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}} {M : Type w}
  [Language.Structure L₁ M] [Language.Structure L₂ M]

/-- **Automorphism-group invariance of `autAcl`**: two structures on `M` with the same underlying
permutation automorphisms have identical `autAcl` on every subset `A ⊆ M`. -/
theorem autAcl_eq_of_aut_eq
    (haut : ∀ σ : _root_.Equiv.Perm M,
      (∃ g₁ : M ≃[L₁] M, g₁.toEquiv = σ) ↔ (∃ g₂ : M ≃[L₂] M, g₂.toEquiv = σ))
    (A : Set M) : autAcl L₁ A = autAcl L₂ A := by
  ext b; rw [mem_autAcl_iff, mem_autAcl_iff]
  suffices autOrbit L₁ A b = autOrbit L₂ A b by rw [this]
  ext y; constructor
  · rintro ⟨g₁, hg₁A, rfl⟩
    obtain ⟨g₂, hg₂⟩ := (haut g₁.toEquiv).mp ⟨g₁, rfl⟩
    have hco (x : M) : g₂ x = g₁ x := DFunLike.congr_fun hg₂ x
    have hg₂A : g₂ ∈ autFixingSubgroup L₂ A := mem_autFixingSubgroup_iff.mpr fun a ha ↦ by
      rw [hco a]; exact mem_autFixingSubgroup_iff.mp hg₁A a ha
    exact ⟨g₂, hg₂A, hco b⟩
  · rintro ⟨g₂, hg₂A, rfl⟩
    obtain ⟨g₁, hg₁⟩ := (haut g₂.toEquiv).mpr ⟨g₂, rfl⟩
    have hco (x : M) : g₁ x = g₂ x := DFunLike.congr_fun hg₁ x
    have hg₁A : g₁ ∈ autFixingSubgroup L₁ A := mem_autFixingSubgroup_iff.mpr fun a ha ↦ by
      rw [hco a]; exact mem_autFixingSubgroup_iff.mp hg₂A a ha
    exact ⟨g₁, hg₁A, hco b⟩

/-- Automorphism-group invariance of `tupleAutAcl`. -/
theorem tupleAutAcl_eq_of_aut_eq
    (haut : ∀ σ : _root_.Equiv.Perm M,
      (∃ g₁ : M ≃[L₁] M, g₁.toEquiv = σ) ↔ (∃ g₂ : M ≃[L₂] M, g₂.toEquiv = σ))
    {n : ℕ} (a : Fin n → M) : tupleAutAcl L₁ a = tupleAutAcl L₂ a :=
  autAcl_eq_of_aut_eq haut (Set.range a)
end AutAclInvariance

/-- **No algebraicity**: an `L`-structure `M` has no algebraicity if `autAcl L s = s` for every
finite subset `s : Finset M`. -/
@[expose] def HasNoAlgebraicity (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ s : Finset M, autAcl L (s : Set M) = (s : Set M)

theorem hasNoAlgebraicity_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    HasNoAlgebraicity L M = ∀ s : Finset M, autAcl L (s : Set M) = (s : Set M) := rfl

section NoAlgebraicity
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

@[grind =] theorem hasNoAlgebraicity_iff :
    HasNoAlgebraicity L M ↔ ∀ s : Finset M, autAcl L (s : Set M) = (s : Set M) := Iff.rfl

/-- Under `HasNoAlgebraicity`, every `Set.Finite` parameter set equals its `autAcl`. -/
theorem HasNoAlgebraicity.autAcl_eq_of_finite (h : HasNoAlgebraicity L M) {A : Set M}
    (hA : A.Finite) : autAcl L A = A := by simpa using h hA.toFinset

/-- Under `HasNoAlgebraicity`, `autAcl L ∅ = ∅`. -/
theorem HasNoAlgebraicity.autAcl_empty_eq (h : HasNoAlgebraicity L M) :
    autAcl L (∅ : Set M) = ∅ := by simpa using h ∅

/-- Tuple characterization of `HasNoAlgebraicity`: every finite tuple has trivial algebraic
closure `tupleAutAcl L a = Set.range a`. -/
theorem hasNoAlgebraicity_iff_forall_tuple :
    HasNoAlgebraicity L M ↔ ∀ {n : ℕ} (a : Fin n → M), tupleAutAcl L a = Set.range a := by
  classical
  refine ⟨fun h n a ↦ h.autAcl_eq_of_finite (Set.finite_range a), fun h s ↦ ?_⟩
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let a : Fin (Fintype.card s) → M := fun i ↦ (e i : M)
  have hrange : Set.range a = (s : Set M) := by
    ext x; simp only [a, Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  simpa [tupleAutAcl_def, hrange] using h a

/-- Under `HasNoAlgebraicity`, every function symbol evaluation stays inside the range of its
input tuple. -/
theorem HasNoAlgebraicity.funMap_mem_range (h : HasNoAlgebraicity L M) {n : ℕ}
    (f : L.Functions n) (a : Fin n → M) : Structure.funMap f a ∈ Set.range a := by
  rw [← hasNoAlgebraicity_iff_forall_tuple.mp h a]
  exact funMap_mem_tupleAutAcl f a

/-- Any structure with no algebraicity has no constant (`0`-ary function) symbols. -/
theorem HasNoAlgebraicity.isEmpty_functions_zero (h : HasNoAlgebraicity L M) :
    IsEmpty (L.Functions 0) :=
  ⟨fun f ↦ by simpa using h.funMap_mem_range f Fin.elim0⟩

/-- Infinite-orbit characterization of `HasNoAlgebraicity`: every element outside a finite set `s`
has infinite orbit under `autFixingSubgroup L s`. -/
theorem hasNoAlgebraicity_iff_forall_infinite_orbit :
    HasNoAlgebraicity L M ↔
      ∀ (s : Finset M) (b : M), b ∉ s → (autOrbit L (s : Set M) b).Infinite := by
  rw [hasNoAlgebraicity_iff]
  refine ⟨fun h s b hbs hfin ↦ ?_, fun h s ↦ Set.Subset.antisymm (fun b hb ↦ ?_) subset_autAcl⟩
  · have hb : b ∈ autAcl L (s : Set M) := hfin
    rw [h s, Finset.mem_coe] at hb; exact hbs hb
  · by_contra hbs; rw [Finset.mem_coe] at hbs; exact h s b hbs hb

/-- Isomorphism transfer for `HasNoAlgebraicity`. -/
theorem Equiv.hasNoAlgebraicity_iff (e : M ≃[L] N) :
    HasNoAlgebraicity L M ↔ HasNoAlgebraicity L N := by
  rw [hasNoAlgebraicity_iff_forall_tuple, hasNoAlgebraicity_iff_forall_tuple]
  refine ⟨fun h n b ↦ ?_, fun h n a ↦ ?_⟩
  · have hca : e ∘ (e.symm ∘ b) = b := funext fun i ↦ e.apply_symm_apply (b i)
    rw [← hca, ← Equiv.image_tupleAutAcl e (e.symm ∘ b), h (e.symm ∘ b), ← Set.range_comp]
  · have hcb : e.symm ∘ (e ∘ a) = a := funext fun i ↦ e.symm_apply_apply (a i)
    rw [← hcb, ← Equiv.image_tupleAutAcl e.symm (e ∘ a), h (e ∘ a), ← Set.range_comp]

/-- In any finite structure `M`, every subset has `autAcl L A = Set.univ`. -/
theorem autAcl_eq_univ_of_finite [Finite M] (A : Set M) : autAcl L A = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Set.toFinite _

/-- Negative witness on nonempty finite structures: no nonempty finite `L`-structure satisfies
`HasNoAlgebraicity`. -/
theorem not_hasNoAlgebraicity_of_finite [Finite M] [Nonempty M] : ¬ HasNoAlgebraicity L M :=
  fun h ↦ by
    have hemp : autAcl L ((∅ : Finset M) : Set M) = (∅ : Set M) := by simpa using h ∅
    rw [autAcl_eq_univ_of_finite] at hemp; exact Set.univ_nonempty.ne_empty hemp
end NoAlgebraicity

section NoAlgebraicityWitnesses
/-- Every infinite structure over `Language.empty` has no algebraicity. -/
theorem hasNoAlgebraicity_empty_of_infinite (M : Type w) [Infinite M]
    [Language.empty.Structure M] : HasNoAlgebraicity Language.empty M := by
  classical
  rw [hasNoAlgebraicity_iff_forall_infinite_orbit]; intro s b hbs
  refine (insert b s).finite_toSet.infinite_compl.mono fun y hy ↦ ?_
  rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, not_or] at hy
  let g : M ≃[Language.empty] M :=
    { toEquiv := _root_.Equiv.swap b y
      map_fun' := fun f ↦ Empty.elim f
      map_rel' := fun R ↦ Empty.elim R }
  have hg : g ∈ autFixingSubgroup Language.empty (s : Set M) :=
    mem_autFixingSubgroup_iff.mpr fun x hx ↦
      _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ hbs (h ▸ hx)) (fun h ↦ hy.2 (h ▸ hx))
  exact mem_autOrbit_iff.mpr ⟨g, hg, _root_.Equiv.swap_apply_left b y⟩

/-- Positive witness on `ℕ` over `Language.empty`: `ℕ` satisfies `HasNoAlgebraicity`. -/
theorem hasNoAlgebraicity_empty_nat :
    @HasNoAlgebraicity Language.empty ℕ Language.emptyStructure :=
  @hasNoAlgebraicity_empty_of_infinite ℕ _ Language.emptyStructure

/-- Every countable nonempty model of `Language.order.dlo` has no algebraicity. -/
theorem hasNoAlgebraicity_order_of_dlo (M : Type w) [Language.order.Structure M]
    [Countable M] [Nonempty M] [M ⊨ Language.order.dlo] :
    HasNoAlgebraicity Language.order M := by
  classical
  let _ := Language.order.linearOrderOfModels M
  have := Language.order.denselyOrdered_of_dlo M
  have := Language.order.noTopOrder_of_dlo M
  have := NoTopOrder.to_noMaxOrder M
  have hUH : Language.order.IsUltrahomogeneous M :=
    (isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable).2
      (dlo_isExtensionPair M M)
  rw [hasNoAlgebraicity_iff_forall_infinite_orbit]; intro s b hbs
  have hext (c : M) (hcut : ∀ x ∈ s, (x < c ↔ x < b) ∧ (c < x ↔ b < x)) :
      c ∈ autOrbit Language.order (s : Set M) b := by
    let S : Language.order.Substructure M :=
      { carrier := insert b (s : Set M), fun_mem := fun f ↦ Empty.elim f }
    have : Finite S := ((s.finite_toSet).insert b).to_subtype
    let f₀ : S → M := fun y ↦ if (y : M) = b then c else (y : M)
    have hf₀ : StrictMono f₀ := by
      intro y₁ y₂ hy; change (y₁ : M) < (y₂ : M) at hy
      by_cases h₁ : (y₁ : M) = b
      · have h₂ : (y₂ : M) ≠ b := fun h ↦ lt_irrefl b (by rwa [h₁, h] at hy)
        simp only [f₀, h₁, h₂, ↓reduceIte]
        exact (hcut y₂.val (y₂.property.resolve_left h₂)).2.mpr (h₁ ▸ hy)
      · by_cases h₂ : (y₂ : M) = b
        · simp only [f₀, h₁, h₂, ↓reduceIte]
          exact (hcut y₁.val (y₁.property.resolve_left h₁)).1.mpr (h₂ ▸ hy)
        · simp only [f₀, h₁, h₂, ↓reduceIte]; exact hy
    obtain ⟨g, hg⟩ := hUH S Substructure.FG.of_finite
      (StrongHomClass.toEmbedding (OrderEmbedding.ofStrictMono f₀ hf₀))
    have hg_apply (y : S) : g y.val = f₀ y := (DFunLike.congr_fun hg y).symm
    have hgfix : g ∈ autFixingSubgroup Language.order (s : Set M) :=
      mem_autFixingSubgroup_iff.mpr fun x hx ↦ by
        have hxb : x ≠ b := fun h ↦ hbs (h ▸ hx)
        simpa [f₀, hxb] using hg_apply ⟨x, Or.inr hx⟩
    exact mem_autOrbit_iff.mpr ⟨g, hgfix, by simpa [f₀] using hg_apply ⟨b, Or.inl rfl⟩⟩
  let U : Finset M := s.filter (b < ·)
  rcases U.eq_empty_or_nonempty with hU | hU
  · refine (Set.Ioi_infinite b).mono fun c hc ↦ hext c fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hc
    have hxb : x < b := lt_of_le_of_ne (not_lt.mp fun hbx ↦ by
      have : x ∈ U := Finset.mem_filter.mpr ⟨hx, hbx⟩; simp [hU] at this) (fun h ↦ hbs (h ▸ hx))
    exact ⟨iff_of_true (hxb.trans hc) hxb,
      iff_of_false (not_lt_of_gt (hxb.trans hc)) (not_lt_of_gt hxb)⟩
  · let u : M := U.min' hU
    have hbu : b < u := (Finset.mem_filter.mp (U.min'_mem hU)).2
    refine (Set.Ioo_infinite hbu).mono fun c hc ↦ hext c fun x hx ↦ ?_
    obtain ⟨hbc, hcu⟩ := Set.mem_Ioo.mp hc
    rcases lt_or_gt_of_ne (fun h : x = b ↦ hbs (h ▸ hx)) with hxb | hbx
    · exact ⟨iff_of_true (hxb.trans hbc) hxb,
        iff_of_false (not_lt_of_gt (hxb.trans hbc)) (not_lt_of_gt hxb)⟩
    · have hcx : c < x := lt_of_lt_of_le hcu (U.min'_le x (Finset.mem_filter.mpr ⟨hx, hbx⟩))
      exact ⟨iff_of_false (not_lt_of_gt hcx) (not_lt_of_gt hbx), iff_of_true hcx hbx⟩

/-- Positive witness on `(ℚ, ≤)`: the rational linear order satisfies `HasNoAlgebraicity`. -/
theorem hasNoAlgebraicity_rat_order :
    @HasNoAlgebraicity Language.order ℚ (Language.orderStructure ℚ) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  exact hasNoAlgebraicity_order_of_dlo ℚ

private inductive InfiniteBaseSharpRel : ℕ → Type where
  | isInt : InfiniteBaseSharpRel 1
  | isBlock (n : ℕ) : InfiniteBaseSharpRel 1
  | succInt : InfiniteBaseSharpRel 2
  | succBlock (n : ℕ) : InfiniteBaseSharpRel 2
  | modEq (n : ℕ) : InfiniteBaseSharpRel 2

private lemma countable_infiniteBaseSharpRel (k : ℕ) : Countable (InfiniteBaseSharpRel k) := by
  let enc : InfiniteBaseSharpRel k → ℕ
    | .isInt => 0
    | .succInt => 1
    | .isBlock n => 2 + 3 * n
    | .succBlock n => 3 + 3 * n
    | .modEq n => 4 + 3 * n
  refine Function.Injective.countable (f := enc) fun a b h ↦ ?_
  cases a <;> cases b <;> simp_all [enc] <;> omega

private def infiniteBaseSharpLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := InfiniteBaseSharpRel

private abbrev InfiniteBaseSharpCarrier : Type := ℤ ⊕ (Σ n : ℕ, Fin (2 ^ (n + 1)))

@[instance_reducible]
private noncomputable def infiniteBaseSharpStruct :
    infiniteBaseSharpLang.Structure InfiniteBaseSharpCarrier where
  funMap f _ := Empty.elim f
  RelMap
    | .isInt, x => ∃ z : ℤ, x 0 = Sum.inl z
    | .isBlock n, x => ∃ u : Fin (2 ^ (n + 1)), x 0 = Sum.inr ⟨n, u⟩
    | .succInt, x => ∃ z : ℤ, x 0 = Sum.inl z ∧ x 1 = Sum.inl (z + 1)
    | .succBlock n, x => ∃ u : Fin (2 ^ (n + 1)), x 0 = Sum.inr ⟨n, u⟩ ∧
        x 1 = Sum.inr ⟨n, ⟨(u.val + 1) % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩⟩
    | .modEq n, x => ∃ (z : ℤ) (u : Fin (2 ^ (n + 1))),
        x 0 = Sum.inl z ∧ x 1 = Sum.inr ⟨n, u⟩ ∧ (u.val : ℤ) = z % (2 ^ (n + 1) : ℤ)

private def infiniteBaseSharpShift1 : InfiniteBaseSharpCarrier → InfiniteBaseSharpCarrier
  | Sum.inl z => Sum.inl (z + 1)
  | Sum.inr ⟨n, u⟩ => Sum.inr ⟨n, ⟨(u.val + 1) % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩⟩

private def infiniteBaseSharpShift1Inv : InfiniteBaseSharpCarrier → InfiniteBaseSharpCarrier
  | Sum.inl z => Sum.inl (z - 1)
  | Sum.inr ⟨n, u⟩ =>
      Sum.inr ⟨n, ⟨(u.val + (2 ^ (n + 1) - 1)) % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩⟩

private lemma mod_succ_mod_pred {u m : ℕ} (hm : 1 ≤ m) (hu : u < m) :
    ((u + 1) % m + (m - 1)) % m = u := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show u + 1 + (m - 1) = u + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma mod_pred_mod_succ {u m : ℕ} (hm : 1 ≤ m) (hu : u < m) :
    ((u + (m - 1)) % m + 1) % m = u := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show u + (m - 1) + 1 = u + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private noncomputable def infiniteBaseSharpAut1 :
    @Language.Equiv infiniteBaseSharpLang InfiniteBaseSharpCarrier InfiniteBaseSharpCarrier
      infiniteBaseSharpStruct infiniteBaseSharpStruct :=
  let _ := infiniteBaseSharpStruct
  { toFun := infiniteBaseSharpShift1
    invFun := infiniteBaseSharpShift1Inv
    left_inv := fun x ↦ by
      rcases x with z | ⟨n, u⟩
      · simp [infiniteBaseSharpShift1, infiniteBaseSharpShift1Inv]
      · simp only [infiniteBaseSharpShift1, infiniteBaseSharpShift1Inv, Sum.inr.injEq,
          Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff]
        exact mod_succ_mod_pred Nat.one_le_two_pow u.isLt
    right_inv := fun x ↦ by
      rcases x with z | ⟨n, u⟩
      · simp [infiniteBaseSharpShift1, infiniteBaseSharpShift1Inv]
      · simp only [infiniteBaseSharpShift1, infiniteBaseSharpShift1Inv, Sum.inr.injEq,
          Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff]
        exact mod_pred_mod_succ Nat.one_le_two_pow u.isLt
    map_fun' := fun f _ ↦ Empty.elim f
    map_rel' := fun {m} R x ↦ by
      cases R with
      | isInt =>
        constructor
        · rintro ⟨z, hz⟩
          rcases h0 : x 0 with z0 | ⟨n0, u0⟩ <;>
            simp only [Function.comp_apply, infiniteBaseSharpShift1, h0, reduceCtorEq,
              Sum.inl.injEq] at hz
          exact ⟨z0, h0⟩
        · rintro ⟨z, hz⟩; exact ⟨z + 1, by simp [infiniteBaseSharpShift1, hz]⟩
      | isBlock n =>
        constructor
        · rintro ⟨u, hu⟩
          rcases h0 : x 0 with z0 | ⟨n0, u0⟩ <;>
            simp only [Function.comp_apply, infiniteBaseSharpShift1, h0, reduceCtorEq,
              Sum.inr.injEq, Sigma.mk.injEq] at hu
          rcases hu with ⟨rfl, _⟩; exact ⟨u0, h0⟩
        · rintro ⟨u, hu⟩
          exact ⟨⟨(u.val + 1) % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩,
            by simp [infiniteBaseSharpShift1, hu]⟩
      | succInt =>
        constructor
        · rintro ⟨z, hz0, hz1⟩
          rcases h0 : x 0 with z0 | ⟨n0, u0⟩ <;> rcases h1 : x 1 with z1 | ⟨n1, u1⟩ <;>
            simp only [Function.comp_apply, infiniteBaseSharpShift1, h0, h1, reduceCtorEq,
              Sum.inl.injEq] at hz0 hz1
          refine ⟨z0, h0, ?_⟩; rw [h1]; congr 1; omega
        · rintro ⟨z, hz0, hz1⟩
          exact ⟨z + 1, by simp [infiniteBaseSharpShift1, hz0],
            by simp [infiniteBaseSharpShift1, hz1]⟩
      | succBlock n =>
        constructor
        · rintro ⟨u, hu0, hu1⟩
          rcases h0 : x 0 with z0 | ⟨n0, u0⟩ <;> rcases h1 : x 1 with z1 | ⟨n1, u1⟩ <;>
            simp only [Function.comp_apply, infiniteBaseSharpShift1, h0, h1, reduceCtorEq,
              Sum.inr.injEq, Sigma.mk.injEq] at hu0 hu1
          rcases hu0 with ⟨hn0, hu0'⟩; subst n0
          rcases hu1 with ⟨hn1, hu1'⟩; subst n1
          simp only [heq_eq_eq, Fin.ext_iff] at hu0' hu1'
          refine ⟨u0, h0, ?_⟩; rw [h1]; congr 2; ext
          have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
          rw [← mod_succ_mod_pred hpow u1.isLt, hu1', ← hu0']
          exact mod_succ_mod_pred hpow (Nat.mod_lt _ (by positivity))
        · rintro ⟨u, hu0, hu1⟩
          refine ⟨⟨(u.val + 1) % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩,
            by simp [infiniteBaseSharpShift1, hu0], by simp [infiniteBaseSharpShift1, hu1]⟩
      | modEq n =>
        constructor
        · rintro ⟨z, u, hz0, hu1, hmod⟩
          rcases h0 : x 0 with z0 | ⟨n0, u0⟩ <;> rcases h1 : x 1 with z1 | ⟨n1, u1⟩ <;>
            simp only [Function.comp_apply, infiniteBaseSharpShift1, h0, h1, reduceCtorEq,
              Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq] at hz0 hu1
          rcases hu1 with ⟨hn1, hu1'⟩; subst n1
          simp only [heq_eq_eq, Fin.ext_iff] at hu1'
          refine ⟨z0, u1, h0, h1, ?_⟩
          have hm : (u1.val : ℤ) < (2 ^ (n + 1) : ℤ) := by exact_mod_cast u1.isLt
          have hu1z : ((u1.val : ℤ) + 1) % (2 ^ (n + 1) : ℤ) =
              (z0 + 1) % (2 ^ (n + 1) : ℤ) := by
            have := congrArg (fun t : ℕ ↦ (t : ℤ)) hu1'
            push_cast [Int.natCast_emod] at this
            simpa [hz0] using this.trans hmod
          calc (u1.val : ℤ)
              = (u1.val : ℤ) % (2 ^ (n + 1) : ℤ) :=
                (Int.emod_eq_of_lt (by positivity) hm).symm
            _ = ((u1.val : ℤ) + 1 - 1) % (2 ^ (n + 1) : ℤ) := by ring_nf
            _ = (((u1.val : ℤ) + 1) % (2 ^ (n + 1) : ℤ) - 1 % (2 ^ (n + 1) : ℤ)) %
                  (2 ^ (n + 1) : ℤ) := Int.sub_emod _ _ _
            _ = ((z0 + 1) % (2 ^ (n + 1) : ℤ) - 1 % (2 ^ (n + 1) : ℤ)) %
                  (2 ^ (n + 1) : ℤ) := by rw [hu1z]
            _ = (z0 + 1 - 1) % (2 ^ (n + 1) : ℤ) := (Int.sub_emod _ _ _).symm
            _ = z0 % (2 ^ (n + 1) : ℤ) := by ring_nf
        · rintro ⟨z, u, hz0, hu1, hmod⟩
          refine ⟨z + 1, ⟨(u.val + 1) % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩,
            by simp [infiniteBaseSharpShift1, hz0], by simp [infiniteBaseSharpShift1, hu1], ?_⟩
          push_cast [Int.natCast_emod]
          have hu_lt : (u.val : ℤ) < (2 ^ (n + 1) : ℤ) := by exact_mod_cast u.isLt
          have hadd : ((u.val : ℤ) + 1) % (2 ^ (n + 1) : ℤ) =
              ((u.val : ℤ) % (2 ^ (n + 1) : ℤ) + 1 % (2 ^ (n + 1) : ℤ)) % (2 ^ (n + 1) : ℤ) :=
            Int.add_emod _ _ _
          rw [hadd, Int.emod_eq_of_lt (by positivity) hu_lt, hmod, ← Int.add_emod] }

private lemma infiniteBaseSharpAut1_zpow_inl (k z : ℤ) :
    ((infiniteBaseSharpAut1 ^ k : @Language.Equiv infiniteBaseSharpLang InfiniteBaseSharpCarrier
        InfiniteBaseSharpCarrier infiniteBaseSharpStruct infiniteBaseSharpStruct)
      (Sum.inl z)) = Sum.inl (z + k) := by
  let _ := infiniteBaseSharpStruct
  revert z
  refine Int.induction_on k (fun z ↦ by simp) (fun m hm z ↦ ?_) (fun m hm z ↦ ?_)
  · rw [zpow_add, zpow_one, PaperLib.FirstOrder.Language.Equiv.mul_apply]
    change (infiniteBaseSharpAut1 ^ (m : ℤ)) (infiniteBaseSharpAut1 (Sum.inl z)) = _
    have h1 : infiniteBaseSharpAut1 (Sum.inl z) = Sum.inl (z + 1) := rfl
    rw [h1, hm (z + 1)]; ring_nf
  · rw [sub_eq_add_neg, zpow_add, zpow_neg_one, PaperLib.FirstOrder.Language.Equiv.mul_apply]
    change (infiniteBaseSharpAut1 ^ (-(m : ℤ))) (infiniteBaseSharpAut1⁻¹ (Sum.inl z)) = _
    have hinv : infiniteBaseSharpAut1⁻¹ (Sum.inl z) = Sum.inl (z - 1) := rfl
    rw [hinv, hm (z - 1)]; ring_nf

/-- **Infinite-base sharpness for `autAcl`**: finiteness of `B` in `autAcl_union_of_finite` is
essential; there exist a countable relational language `L` and a structure on `ℕ` whose empty
algebraic closure `E := autAcl L ∅` is infinite and satisfies `autAcl L E = Set.univ ≠ E`. -/
theorem exists_infinite_autAcl_empty_strict_subset :
    ∃ (L : Language.{0, 0}) (_ : ∀ n, Countable (L.Relations n)) (_ : L.IsRelational)
      (_ : L.Structure ℕ), (autAcl L (∅ : Set ℕ)).Infinite ∧ autAcl L (∅ : Set ℕ) ≠ Set.univ ∧
        autAcl L (autAcl L (∅ : Set ℕ)) = Set.univ := by
  classical
  let _ : infiniteBaseSharpLang.Structure InfiniteBaseSharpCarrier := infiniteBaseSharpStruct
  have hRelCount : ∀ n, Countable (infiniteBaseSharpLang.Relations n) :=
    countable_infiniteBaseSharpRel
  have hIsRel : infiniteBaseSharpLang.IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)
  have hinr_acl (n : ℕ) (u : Fin (2 ^ (n + 1))) :
      (Sum.inr ⟨n, u⟩ : InfiniteBaseSharpCarrier) ∈
        autAcl infiniteBaseSharpLang (∅ : Set InfiniteBaseSharpCarrier) := by
    refine (Set.finite_range fun v : Fin (2 ^ (n + 1)) ↦
      (Sum.inr ⟨n, v⟩ : InfiniteBaseSharpCarrier)).subset ?_
    rintro _ ⟨g, -, rfl⟩
    obtain ⟨v, hv⟩ := (g.map_rel (InfiniteBaseSharpRel.isBlock n)
      ![Sum.inr ⟨n, u⟩]).mpr ⟨u, rfl⟩
    exact ⟨v, hv.symm⟩
  have he_inf : (autAcl infiniteBaseSharpLang (∅ : Set InfiniteBaseSharpCarrier)).Infinite :=
    (Set.infinite_range_of_injective
      (f := fun n : ℕ ↦ (Sum.inr ⟨n, ⟨0, by positivity⟩⟩ : InfiniteBaseSharpCarrier))
      fun n₁ n₂ h ↦ (Sigma.mk.inj (Sum.inr.inj h)).1).mono
      (by rintro _ ⟨n, rfl⟩; exact hinr_acl n ⟨0, by positivity⟩)
  have hzero_not : (Sum.inl 0 : InfiniteBaseSharpCarrier) ∉
      autAcl infiniteBaseSharpLang (∅ : Set InfiniteBaseSharpCarrier) := by
    intro hfin
    refine (Set.infinite_range_of_injective fun a b
      (h : (Sum.inl a : InfiniteBaseSharpCarrier) = Sum.inl b) ↦ Sum.inl.inj h) (hfin.subset ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨infiniteBaseSharpAut1 ^ k, mem_autFixingSubgroup_iff.mpr fun _ h ↦ h.elim,
      by simpa using infiniteBaseSharpAut1_zpow_inl k 0⟩
  have _he_ne_univ : autAcl infiniteBaseSharpLang (∅ : Set InfiniteBaseSharpCarrier) ≠ Set.univ :=
    fun h ↦ hzero_not (h.symm ▸ Set.mem_univ _)
  have he_fix_id : ∀ g ∈ autFixingSubgroup infiniteBaseSharpLang
      (autAcl infiniteBaseSharpLang (∅ : Set InfiniteBaseSharpCarrier)), g = 1 := by
    intro g hg
    obtain ⟨k, hk0⟩ := (g.map_rel InfiniteBaseSharpRel.isInt ![Sum.inl 0]).mpr ⟨0, rfl⟩
    have hzl (z : ℤ) : g (Sum.inl z) = Sum.inl (z + k) := by
      refine Int.induction_on z (by simpa using hk0) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
      · obtain ⟨w, hw0, hw1⟩ := (g.map_rel InfiniteBaseSharpRel.succInt
          ![Sum.inl m, Sum.inl (m + 1)]).mpr ⟨m, rfl, rfl⟩
        change g (Sum.inl m) = Sum.inl w at hw0; change g (Sum.inl (m + 1)) = Sum.inl (w + 1) at hw1
        rw [hm] at hw0; obtain rfl := Sum.inl.inj hw0; rw [hw1]; ring_nf
      · obtain ⟨w, hw0, hw1⟩ := (g.map_rel InfiniteBaseSharpRel.succInt
          ![Sum.inl (-(m : ℤ) - 1), Sum.inl (-(m : ℤ))]).mpr ⟨-(m : ℤ) - 1, rfl, by simp⟩
        change g (Sum.inl (-(m : ℤ) - 1)) = Sum.inl w at hw0
        change g (Sum.inl (-(m : ℤ))) = Sum.inl (w + 1) at hw1
        rw [hm] at hw1; have h := Sum.inl.inj hw1; rw [hw0]; congr 1; omega
    have hzk (n : ℕ) : (2 ^ (n + 1) : ℤ) ∣ k := by
      have hfix0 : g (Sum.inr ⟨n, ⟨0, by positivity⟩⟩) = Sum.inr ⟨n, ⟨0, by positivity⟩⟩ :=
        mem_autFixingSubgroup_iff.mp hg _ (hinr_acl n ⟨0, by positivity⟩)
      obtain ⟨z', u', hz', hu', hmod⟩ := (g.map_rel (InfiniteBaseSharpRel.modEq n)
        ![Sum.inl 0, Sum.inr ⟨n, ⟨0, by positivity⟩⟩]).mpr
        ⟨0, ⟨0, by positivity⟩, rfl, rfl, by simp⟩
      change g (Sum.inl 0) = Sum.inl z' at hz'
      change g (Sum.inr ⟨n, ⟨0, by positivity⟩⟩) = Sum.inr ⟨n, u'⟩ at hu'
      rw [hzl 0, zero_add] at hz'; rw [hfix0] at hu'; obtain rfl := Sum.inl.inj hz'
      obtain ⟨_, hu'eq⟩ := Sigma.mk.inj (Sum.inr.inj hu')
      simp only [heq_eq_eq, Fin.ext_iff] at hu'eq
      rw [← hu'eq] at hmod; exact Int.dvd_of_emod_eq_zero hmod.symm
    have hk_eq : k = 0 := Int.natAbs_eq_zero.mp <| Nat.eq_zero_of_dvd_of_lt
      (Int.natCast_dvd.mp (hzk k.natAbs))
      (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega)))
    ext x; rcases x with z | ⟨n, u⟩
    · simp [hzl z, hk_eq]
    · obtain ⟨z', u', hz', hu', hmod⟩ := (g.map_rel (InfiniteBaseSharpRel.modEq n)
        ![Sum.inl (u.val : ℤ), Sum.inr ⟨n, u⟩]).mpr
        ⟨(u.val : ℤ), u, rfl, rfl, (Int.emod_eq_of_lt (by positivity)
            (by exact_mod_cast u.isLt)).symm⟩
      change g (Sum.inl (u.val : ℤ)) = Sum.inl z' at hz'
      change g (Sum.inr ⟨n, u⟩) = Sum.inr ⟨n, u'⟩ at hu'
      rw [hzl (u.val : ℤ), hk_eq, add_zero] at hz'; obtain rfl := Sum.inl.inj hz'
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.isLt)] at hmod
      rw [hu', show u' = u from Fin.ext (by exact_mod_cast hmod)]; rfl
  have he_acl_univ : autAcl infiniteBaseSharpLang
      (autAcl infiniteBaseSharpLang (∅ : Set InfiniteBaseSharpCarrier)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (Set.finite_singleton x).subset <| by
      rintro _ ⟨g, hg, rfl⟩; simp [he_fix_id g hg]
  have _ : Infinite InfiniteBaseSharpCarrier := Infinite.of_injective Sum.inl Sum.inl_injective
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := InfiniteBaseSharpCarrier) (β := ℕ)
  let S : infiniteBaseSharpLang.Structure ℕ := e.inducedStructure
  let eIso : @Language.Equiv infiniteBaseSharpLang InfiniteBaseSharpCarrier ℕ _ S :=
    { toEquiv := e, map_fun' := fun f _ ↦ Empty.elim f, map_rel' := fun R x ↦ by
        let _ := S
        change infiniteBaseSharpStruct.RelMap R (e.symm ∘ (e ∘ x)) ↔
          infiniteBaseSharpStruct.RelMap R x
        have hx : e.symm ∘ (e ∘ x) = x := funext fun i ↦ e.symm_apply_apply (x i)
        rw [hx] }
  have he_img (A : Set InfiniteBaseSharpCarrier) :
      @autAcl infiniteBaseSharpLang ℕ S (e '' A) =
        e '' autAcl infiniteBaseSharpLang A := by
    change @autAcl infiniteBaseSharpLang ℕ S (eIso '' A) = eIso '' autAcl infiniteBaseSharpLang A
    exact (Equiv.image_autAcl eIso A).symm
  have he_empty : @autAcl infiniteBaseSharpLang ℕ S (∅ : Set ℕ) =
      e '' autAcl infiniteBaseSharpLang (∅ : Set InfiniteBaseSharpCarrier) := by
    simpa using he_img ∅
  refine ⟨infiniteBaseSharpLang, hRelCount, hIsRel, S, he_empty ▸ he_inf.image e.injective.injOn,
    fun h ↦ ?_, ?_⟩
  · have hmem : e (Sum.inl 0) ∈ @autAcl infiniteBaseSharpLang ℕ S (∅ : Set ℕ) :=
      h.symm ▸ Set.mem_univ _
    rw [he_empty] at hmem; obtain ⟨x, hx, hxe⟩ := hmem; exact hzero_not (e.injective hxe ▸ hx)
  · rw [he_empty, he_img, he_acl_univ, Set.image_univ_of_surjective e.surjective]
end NoAlgebraicityWitnesses

/-! ### 3. Quantifier-Free Types, Ultrahomogeneity, and $R$-Ultrahomogeneity -/

/-- Two `n`-tuples `a, b : Fin n → M` have the same quantifier-free `L`-type if they satisfy the
same quantifier-free `L`-formulas in `Fin n` free variables. -/
@[expose] def SameQFType (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}
    (a b : Fin n → M) : Prop :=
  ∀ φ : L.Formula (Fin n), φ.IsQF → (φ.Realize a ↔ φ.Realize b)

theorem sameQFType_def (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}
    (a b : Fin n → M) :
    SameQFType L a b = ∀ φ : L.Formula (Fin n), φ.IsQF → (φ.Realize a ↔ φ.Realize b) := rfl

section QFType
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

@[grind =] theorem sameQFType_iff {n : ℕ} {a b : Fin n → M} :
    SameQFType L a b ↔ ∀ φ : L.Formula (Fin n), φ.IsQF → (φ.Realize a ↔ φ.Realize b) := Iff.rfl

/-- Reflexivity of `SameQFType`. -/
@[refl] theorem SameQFType.refl {n : ℕ} (a : Fin n → M) : SameQFType L a a := fun _ _ ↦ Iff.rfl

/-- Symmetry of `SameQFType`. -/
@[symm] theorem SameQFType.symm {n : ℕ} {a b : Fin n → M} (h : SameQFType L a b) :
    SameQFType L b a := fun φ hφ ↦ (h φ hφ).symm

/-- Transitivity of `SameQFType`. -/
@[trans] theorem SameQFType.trans {n : ℕ} {a b c : Fin n → M}
    (hab : SameQFType L a b) (hbc : SameQFType L b c) :
    SameQFType L a c := fun φ hφ ↦ (hab φ hφ).trans (hbc φ hφ)

variable (L M) in
/-- `SameQFType L` is an equivalence relation on `Fin n → M`. -/
theorem sameQFType_equivalence (n : ℕ) : Equivalence (@SameQFType L M _ n) :=
  ⟨SameQFType.refl, SameQFType.symm, SameQFType.trans⟩

/-- Every `L`-embedding preserves and reflects realization of quantifier-free bounded formulas. -/
theorem Embedding.realize_boundedFormula_of_isQF (f : M ↪[L] N) {α : Type*} {k : ℕ}
    {φ : L.BoundedFormula α k} (hφ : φ.IsQF) {v : α → M} {xs : Fin k → M} :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction hφ with
  | falsum => rfl
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      simp only [BoundedFormula.realize_bdEqual, ← Sum.comp_elim, HomClass.realize_term,
        f.injective.eq_iff]
    | rel R ts =>
      simp only [BoundedFormula.realize_rel, ← Sum.comp_elim, HomClass.realize_term]
      exact f.map_rel R _
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_imp, ih₁, ih₂]

/-- Every `L`-embedding preserves and reflects realization of quantifier-free formulas. -/
theorem Embedding.realize_formula_of_isQF (f : M ↪[L] N) {α : Type*} {φ : L.Formula α}
    (hφ : φ.IsQF) {v : α → M} : φ.Realize (f ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← Embedding.realize_boundedFormula_of_isQF f hφ,
    Unique.eq_default (f ∘ default)]

/-- `L`-embeddings preserve and reflect `SameQFType`. -/
theorem Embedding.sameQFType_comp_iff (f : M ↪[L] N) {n : ℕ} {a b : Fin n → M} :
    SameQFType L (f ∘ a) (f ∘ b) ↔ SameQFType L a b :=
  ⟨fun h φ hφ ↦ by
    rw [← Embedding.realize_formula_of_isQF f hφ (v := a),
      ← Embedding.realize_formula_of_isQF f hφ (v := b)]
    exact h φ hφ,
   fun h φ hφ ↦ by
    rw [Embedding.realize_formula_of_isQF f hφ (v := a),
      Embedding.realize_formula_of_isQF f hφ (v := b)]
    exact h φ hφ⟩

/-- `L`-isomorphisms preserve and reflect `SameQFType`. -/
theorem Equiv.sameQFType_comp_iff (e : M ≃[L] N) {n : ℕ} {a b : Fin n → M} :
    SameQFType L (e ∘ a) (e ∘ b) ↔ SameQFType L a b :=
  Embedding.sameQFType_comp_iff e.toEmbedding

/-- Applying an `L`-automorphism to a tuple preserves its quantifier-free type. -/
theorem Equiv.sameQFType_comp_self (g : M ≃[L] M) {n : ℕ} (a : Fin n → M) :
    SameQFType L (g ∘ a) a := fun φ _ ↦ StrongHomClass.realize_formula g φ

/-- **Tuple quantifier-free type characterization of ultrahomogeneity**: for any language `L`
(with arbitrary function and relation symbols) and any `L`-structure `M`, `M` is ultrahomogeneous
if and only if any two finite tuples have the same quantifier-free type precisely when they lie in
the same `(M ≃[L] M)`-orbit. -/
theorem isUltrahomogeneous_iff_sameQFType :
    L.IsUltrahomogeneous M ↔
      ∀ {n : ℕ} (a b : Fin n → M), SameQFType L a b ↔ ∃ g : M ≃[L] M, g ∘ a = b := by
  classical
  refine ⟨fun hUH n a b ↦ ⟨fun hqf ↦ ?_, ?_⟩, fun h S hSfg f ↦ ?_⟩
  · have hterm_eq (t₁ t₂ : L.Term (Fin n)) :
        t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b := by
      let φ : L.Formula (Fin n) := (t₁.relabel Sum.inl).bdEqual (t₂.relabel Sum.inl)
      simpa [φ, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_relabel] using
        hqf φ (BoundedFormula.IsAtomic.equal _ _).isQF
    have hterm_rel {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (Fin n)) :
        Structure.RelMap R (fun j ↦ (ts j).realize a) ↔
          Structure.RelMap R (fun j ↦ (ts j).realize b) := by
      let φ : L.Formula (Fin n) := R.boundedFormula (fun j ↦ (ts j).relabel Sum.inl)
      simpa [φ, Formula.Realize, BoundedFormula.realize_rel, Term.realize_relabel] using
        hqf φ (BoundedFormula.IsAtomic.rel R _).isQF
    let S : L.Substructure M := Substructure.closure L (Set.range a)
    have hex_mem : ∀ x ∈ S, ∃ t : L.Term (Fin n), t.realize a = x := fun x hx ↦
      Substructure.closure_induction (p := fun y ↦ ∃ t : L.Term (Fin n), t.realize a = y) hx
        (fun _ hy ↦ by obtain ⟨i, rfl⟩ := hy; exact ⟨Term.var i, rfl⟩)
        (fun {_} F xs hxs ↦ ⟨Term.func F (fun j ↦ (hxs j).choose),
          by simp [Term.realize, fun j ↦ (hxs j).choose_spec]⟩)
    let chosenTerm : S → L.Term (Fin n) := fun x ↦ (hex_mem x.val x.property).choose
    have hchosen (x : S) : (chosenTerm x).realize a = x.val :=
        (hex_mem x.val x.property).choose_spec
    let f₀ : S → M := fun x ↦ (chosenTerm x).realize b
    have hf₀_term (t : L.Term (Fin n)) (htS : t.realize a ∈ S) :
        f₀ ⟨t.realize a, htS⟩ = t.realize b :=
      (hterm_eq (chosenTerm ⟨t.realize a, htS⟩) t).mp (hchosen ⟨t.realize a, htS⟩)
    let emb : S ↪[L] M :=
      { toFun := f₀
        inj' := fun x y hxy ↦ Subtype.ext <| by
          rw [← hchosen x, ← hchosen y]
          exact (hterm_eq (chosenTerm x) (chosenTerm y)).mpr hxy
        map_fun' := fun {k} F xs ↦ by
          let t : L.Term (Fin n) := Term.func F (fun j ↦ chosenTerm (xs j))
          have ht_a : t.realize a = (Structure.funMap F xs : S).val := by
            change Structure.funMap F (fun j ↦ (chosenTerm (xs j)).realize a) =
              Structure.funMap F (Subtype.val ∘ xs)
            exact congrArg (Structure.funMap F) (funext fun j ↦ hchosen (xs j))
          have hmem : t.realize a ∈ S := ht_a ▸ (Structure.funMap F xs : S).property
          have hval : (⟨t.realize a, hmem⟩ : S) = Structure.funMap F xs := Subtype.ext ht_a
          rw [← hval, hf₀_term t hmem]; rfl
        map_rel' := fun {k} R xs ↦ by
          have hxs_a : (fun j ↦ (chosenTerm (xs j)).realize a) = (fun j ↦ (xs j).val) :=
            funext fun j ↦ hchosen (xs j)
          change Structure.RelMap R (fun j ↦ (chosenTerm (xs j)).realize b) ↔
            Structure.RelMap R (fun j ↦ (xs j).val)
          rw [← hxs_a]; exact (hterm_rel R (fun j ↦ chosenTerm (xs j))).symm }
    obtain ⟨g, hg⟩ := hUH S (Substructure.fg_closure (Set.finite_range a)) emb
    refine ⟨g, funext fun i ↦ ?_⟩
    have hai : a i ∈ S := Substructure.subset_closure ⟨i, rfl⟩
    exact (DFunLike.congr_fun hg ⟨a i, hai⟩).symm.trans (hf₀_term (Term.var i) hai)
  · rintro ⟨g, rfl⟩; exact (Equiv.sameQFType_comp_self g a).symm
  · obtain ⟨s, rfl⟩ := hSfg
    let C := Substructure.closure L (s : Set M)
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    let aS : Fin (Fintype.card s) → C :=
        fun i ↦ ⟨(e i).val, Substructure.subset_closure (e i).property⟩
    let a : Fin (Fintype.card s) → M := C.subtype ∘ aS
    let b : Fin (Fintype.card s) → M := f ∘ aS
    have hqf : SameQFType L a b := fun φ hφ ↦ by
      rw [Embedding.realize_formula_of_isQF C.subtype hφ, Embedding.realize_formula_of_isQF f hφ]
    obtain ⟨g, hg⟩ := (h a b).mp hqf
    refine ⟨g, Language.Embedding.ext fun x ↦ ?_⟩
    have hp : ∀ y ∈ C, ∃ hy : y ∈ C, f ⟨y, hy⟩ = g y := fun y hyC ↦
      Substructure.closure_induction hyC
        (fun z hz ↦ by
          let i : Fin (Fintype.card s) := e.symm ⟨z, hz⟩
          have haS : aS i = ⟨z, Substructure.subset_closure hz⟩ :=
            Subtype.ext (congrArg (Subtype.val : s → M)
              (_root_.Equiv.apply_symm_apply e ⟨z, hz⟩))
          exact ⟨Substructure.subset_closure hz, by simpa [a, b, haS] using (congr_fun hg i).symm⟩)
        (fun {k} F xs ih ↦ by
          let xsS : Fin k → C := fun j ↦ ⟨xs j, (ih j).choose⟩
          have hmem : Structure.funMap F xs ∈ C := C.fun_mem F xs fun j ↦ (ih j).choose
          refine ⟨hmem, ?_⟩
          have hval : (⟨Structure.funMap F xs, hmem⟩ : C) = Structure.funMap F xsS := rfl
          rw [hval, f.map_fun F xsS, g.map_fun F xs]
          exact congrArg (Structure.funMap F) (funext fun j ↦ (ih j).choose_spec))
    exact (hp x.val x.property).choose_spec

/-- Isomorphism transfer for `IsUltrahomogeneous`. -/
theorem Equiv.isUltrahomogeneous_iff (e : M ≃[L] N) :
    L.IsUltrahomogeneous M ↔ L.IsUltrahomogeneous N := by
  rw [isUltrahomogeneous_iff_sameQFType, isUltrahomogeneous_iff_sameQFType]
  refine ⟨fun hM n a b ↦ ?_, fun hN n a b ↦ ?_⟩
  · have hca : e ∘ (e.symm ∘ a) = a := funext fun i ↦ e.apply_symm_apply (a i)
    have hcb : e ∘ (e.symm ∘ b) = b := funext fun i ↦ e.apply_symm_apply (b i)
    rw [← hca, ← hcb, Equiv.sameQFType_comp_iff e, hM (e.symm ∘ a) (e.symm ∘ b)]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨e.comp (g.comp e.symm), funext fun i ↦ ?_⟩,
      fun ⟨h, hh⟩ ↦ ⟨e.symm.comp (h.comp e), funext fun i ↦ ?_⟩⟩
    · change e (g (e.symm (e (e.symm (a i))))) = e (e.symm (b i))
      rw [e.symm_apply_apply]; exact congrArg e (congr_fun hg i)
    · have hhi := congr_fun hh i
      change h (e (e.symm (a i))) = e (e.symm (b i)) at hhi
      exact e.injective (by simpa using hhi)
  · rw [← Equiv.sameQFType_comp_iff e, hN (e ∘ a) (e ∘ b)]
    refine ⟨fun ⟨h, hh⟩ ↦ ⟨e.symm.comp (h.comp e), funext fun i ↦ by
        simpa using congrArg e.symm (congr_fun hh i)⟩,
      fun ⟨g, hg⟩ ↦ ⟨e.comp (g.comp e.symm), funext fun i ↦ by
        change e (g (e.symm (e (a i)))) = e (b i)
        rw [e.symm_apply_apply]; exact congrArg e (congr_fun hg i)⟩⟩
end QFType

/-- An `n`-ary relation symbol `R : L.Relations n` captures the quantifier-free type of a tuple
`a : Fin n → M` if `RelMap R b ↔ SameQFType L a b` for every `b : Fin n → M`. -/
@[expose] def CapturesQFType (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}
    (R : L.Relations n) (a : Fin n → M) : Prop :=
  ∀ b : Fin n → M, Structure.RelMap R b ↔ SameQFType L a b

theorem capturesQFType_def (L : Language.{u, v}) {M : Type w} [L.Structure M] {n : ℕ}
    (R : L.Relations n) (a : Fin n → M) :
    CapturesQFType L R a = ∀ b : Fin n → M, Structure.RelMap R b ↔ SameQFType L a b := rfl

/-- **$R$-ultrahomogeneity**: an `L`-structure `M` is $R$-ultrahomogeneous if it is
ultrahomogeneous and every finite tuple's quantifier-free type is captured by a single basic
relation symbol of `L`. -/
@[expose] def IsRUltrahomogeneous (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  L.IsUltrahomogeneous M ∧ ∀ {n : ℕ} (a : Fin n → M), ∃ R : L.Relations n, CapturesQFType L R a

theorem isRUltrahomogeneous_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsRUltrahomogeneous L M =
      (L.IsUltrahomogeneous M ∧
        ∀ {n : ℕ} (a : Fin n → M), ∃ R : L.Relations n, CapturesQFType L R a) := rfl

section RUltrahomogeneous
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

@[grind =] theorem capturesQFType_iff {n : ℕ} {R : L.Relations n} {a : Fin n → M} :
    CapturesQFType L R a ↔ ∀ b : Fin n → M, Structure.RelMap R b ↔ SameQFType L a b := Iff.rfl

@[grind =] theorem isRUltrahomogeneous_iff :
    IsRUltrahomogeneous L M ↔
      L.IsUltrahomogeneous M ∧
        ∀ {n : ℕ} (a : Fin n → M), ∃ R : L.Relations n, CapturesQFType L R a := Iff.rfl

/-- Isomorphisms preserve `CapturesQFType`. -/
theorem Equiv.capturesQFType_comp_iff (e : M ≃[L] N) {n : ℕ} {R : L.Relations n}
    {a : Fin n → M} : CapturesQFType L R (e ∘ a) ↔ CapturesQFType L R a := by
  rw [capturesQFType_iff, capturesQFType_iff]
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · rw [← e.map_rel R b, h (e ∘ b), Equiv.sameQFType_comp_iff e]
  · have hcb : e ∘ (e.symm ∘ b) = b := funext fun i ↦ e.apply_symm_apply (b i)
    rw [← hcb, e.map_rel R (e.symm ∘ b), h (e.symm ∘ b), ← Equiv.sameQFType_comp_iff e]

/-- Isomorphism transfer for `IsRUltrahomogeneous`. -/
nonrec theorem Equiv.isRUltrahomogeneous_iff (e : M ≃[L] N) :
    IsRUltrahomogeneous L M ↔ IsRUltrahomogeneous L N := by
  rw [isRUltrahomogeneous_iff, isRUltrahomogeneous_iff, Equiv.isUltrahomogeneous_iff e]
  refine and_congr_right fun _ ↦ ⟨fun h n b ↦ ?_, fun h n a ↦ ?_⟩
  · obtain ⟨R, hR⟩ := h (e.symm ∘ b)
    have hcb : e ∘ (e.symm ∘ b) = b := funext fun i ↦ e.apply_symm_apply (b i)
    exact ⟨R, hcb ▸ (Equiv.capturesQFType_comp_iff e).mpr hR⟩
  · obtain ⟨R, hR⟩ := h (e ∘ a)
    exact ⟨R, (Equiv.capturesQFType_comp_iff e).mp hR⟩
end RUltrahomogeneous

/-! ### 4. Canonical Orbit-Completion Expansion -/

/-- Setoid of diagonal `(M ≃[L] M)`-orbits on `Fin n → M`, where `g` acts by `g ∘ a`. -/
@[expose] def tupleOrbitSetoid (L : Language.{u, v}) (M : Type w) [L.Structure M] (n : ℕ) :
    Setoid (Fin n → M) where
  r a b := ∃ g : M ≃[L] M, g ∘ a = b
  iseqv :=
    ⟨fun _ ↦ ⟨1, rfl⟩,
     fun ⟨g, hg⟩ ↦ ⟨g.symm, funext fun i ↦ by rw [← hg]; simp⟩,
     fun {a b c} ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨h.comp g, funext fun i ↦ by
       change h (g (a i)) = c i
       rw [show g (a i) = b i from congr_fun hg i]
       exact congr_fun hh i⟩⟩

/-- Two `n`-tuples are equivalent under `tupleOrbitSetoid L M n` iff some `L`-automorphism maps
one to the other. -/
theorem tupleOrbitSetoid_rel_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    {a b : Fin n → M} : (tupleOrbitSetoid L M n).r a b ↔ ∃ g : M ≃[L] M, g ∘ a = b := Iff.rfl

/-- **Canonical orbit-completion language**: keeps the function symbols of `L` and adjoins one
`n`-ary relation symbol for every `(M ≃[L] M)`-orbit on `Fin n → M`. -/
@[expose] def orbitLanguage (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Language.{u, max v w} where
  Functions n := L.Functions n
  Relations n := L.Relations n ⊕ Quotient (tupleOrbitSetoid L M n)

/-- Countability of `n`-ary relation symbols of `orbitLanguage L M` when `L` has countably many
`n`-ary relations and `M` is countable. -/
instance instCountableOrbitLanguageRelations (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [∀ n, Countable (L.Relations n)] [Countable M] (n : ℕ) :
    Countable ((orbitLanguage L M).Relations n) := by
  change Countable (L.Relations n ⊕ Quotient (tupleOrbitSetoid L M n))
  have : Countable (Quotient (tupleOrbitSetoid L M n)) := Quotient.mk_surjective.countable
  infer_instance

/-- Named theorem form of `instCountableOrbitLanguageRelations`. -/
theorem countable_orbitLanguage_relations (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [∀ n, Countable (L.Relations n)] [Countable M] :
    ∀ n, Countable ((orbitLanguage L M).Relations n) :=
  instCountableOrbitLanguageRelations L M

/-- Countability of `(orbitLanguage L M).Symbols` when `L.Symbols` and `M` are countable. -/
instance instCountableOrbitLanguageSymbols (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Countable L.Symbols] [Countable M] : Countable (orbitLanguage L M).Symbols := by
  have hfun : Countable (Σ l, L.Functions l) := Language.Countable.countable_functions
  have hrelSigma : Countable (Σ l, L.Relations l) :=
    Function.Injective.countable (Sum.inr_injective (α := Σ l, L.Functions l))
  have hrel (n : ℕ) : Countable (L.Relations n) :=
    Function.Injective.countable (f := fun r : L.Relations n ↦ (⟨n, r⟩ : Σ l, L.Relations l))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have horbRel : Countable (Σ l, (orbitLanguage L M).Relations l) := by
    have (l : ℕ) : Countable ((orbitLanguage L M).Relations l) :=
      instCountableOrbitLanguageRelations L M l
    infer_instance
  exact @instCountableSum (Σ l, L.Functions l) (Σ l, (orbitLanguage L M).Relations l) hfun horbRel

/-- Canonical language inclusion `L →ᴸ orbitLanguage L M`. -/
@[expose] def orbitInclusion (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L →ᴸ orbitLanguage L M where
  onFunction _ := id
  onRelation _ := Sum.inl

@[simp] theorem orbitInclusion_onFunction {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (f : L.Functions n) : (orbitInclusion L M).onFunction f = f := rfl

@[simp] theorem orbitInclusion_onRelation {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (R : L.Relations n) : (orbitInclusion L M).onRelation R = Sum.inl R := rfl

/-- `orbitInclusion L M` is injective on all function and relation symbols. -/
theorem orbitInclusion_injective (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (orbitInclusion L M).Injective :=
  ⟨fun {_} _ _ h ↦ h, fun {_} _ _ h ↦ Sum.inl.inj h⟩

/-- Canonical `(orbitLanguage L M)`-structure on `M`, interpreting `Sum.inl R` as `RelMap R` and
`Sum.inr q` at `b` as `Quotient.mk (tupleOrbitSetoid L M n) b = q`. -/
@[expose, instance_reducible]
def orbitStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (orbitLanguage L M).Structure M where
  funMap {n} f xs := @Structure.funMap L M _ n f xs
  RelMap {n} r xs :=
    match r with
    | Sum.inl R => @Structure.RelMap L M _ n R xs
    | Sum.inr q => Quotient.mk (tupleOrbitSetoid L M n) xs = q

/-- Type synonym for `M` equipped with its canonical orbit-completion structure
`orbitStructure L M` over `orbitLanguage L M`. -/
@[expose] def OrbitExpanded (_L : Language.{u, v}) (M : Type w) : Type w := M

/-- Canonical `(orbitLanguage L M)`-structure instance on `OrbitExpanded L M`. -/
instance instStructureOrbitExpanded (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (orbitLanguage L M).Structure (OrbitExpanded L M) := orbitStructure L M

section OrbitExpandedAPI
variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

@[simp] theorem orbitExpanded_funMap {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    @Structure.funMap (orbitLanguage L M) (OrbitExpanded L M) _ n f xs =
      @Structure.funMap L M _ n f xs := rfl

@[simp] theorem orbitExpanded_relMap_inl {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    @Structure.RelMap (orbitLanguage L M) (OrbitExpanded L M) _ n (Sum.inl R) xs ↔
      @Structure.RelMap L M _ n R xs := Iff.rfl

@[simp] theorem orbitExpanded_relMap_inr {n : ℕ} (q : Quotient (tupleOrbitSetoid L M n))
    (xs : Fin n → M) :
    @Structure.RelMap (orbitLanguage L M) (OrbitExpanded L M) _ n (Sum.inr q) xs ↔
      Quotient.mk (tupleOrbitSetoid L M n) xs = q := Iff.rfl

/-- Pulling `OrbitExpanded L M` back along `orbitInclusion L M` recovers the original
`L.Structure M`. -/
theorem reduct_orbitExpanded :
    ((orbitInclusion L M).reduct (OrbitExpanded L M) : L.Structure M) = ‹L.Structure M› :=
  Structure.ext rfl rfl

/-- **Automorphism-group preservation under orbit completion**: `(M ≃[L] M)` is canonically
isomorphic to `(OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M)` via the identity on
underlying permutations of `M`. -/
@[expose] def autEquivOrbitExpanded :
    (M ≃[L] M) ≃* (OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M) where
  toFun g :=
    { toEquiv := g.toEquiv
      map_fun' := fun {n} f xs ↦ by
        change g (@Structure.funMap L M _ n f xs) = @Structure.funMap L M _ n f (g ∘ xs)
        exact g.map_fun f xs
      map_rel' := fun {n} r xs ↦ by
        cases r with
        | inl R =>
          change @Structure.RelMap L M _ n R (g ∘ xs) ↔ @Structure.RelMap L M _ n R xs
          exact g.map_rel R xs
        | inr q =>
          have horb : Quotient.mk (tupleOrbitSetoid L M n) (g ∘ xs) =
              Quotient.mk (tupleOrbitSetoid L M n) xs :=
            Quotient.sound ((tupleOrbitSetoid_rel_iff (L := L) (M := M)).mpr ⟨g.symm,
              funext fun i ↦ g.symm_apply_apply (xs i)⟩)
          change (Quotient.mk (tupleOrbitSetoid L M n) (g ∘ xs) = q) ↔
            (Quotient.mk (tupleOrbitSetoid L M n) xs = q)
          rw [horb] }
  invFun h :=
    { toEquiv := h.toEquiv
      map_fun' := fun {n} f xs ↦ by
        change h (@Structure.funMap (orbitLanguage L M) (OrbitExpanded L M) _ n f xs) =
          @Structure.funMap (orbitLanguage L M) (OrbitExpanded L M) _ n f (h ∘ xs)
        exact h.map_fun f xs
      map_rel' := fun {n} R xs ↦ by
        change @Structure.RelMap (orbitLanguage L M) (OrbitExpanded L M) _ n (Sum.inl R) (h ∘ xs) ↔
          @Structure.RelMap (orbitLanguage L M) (OrbitExpanded L M) _ n (Sum.inl R) xs
        exact h.map_rel (Sum.inl R) xs }
  left_inv _ := Language.Equiv.ext fun _ ↦ rfl
  right_inv _ := Language.Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Language.Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem autEquivOrbitExpanded_apply (g : M ≃[L] M) (x : M) :
    autEquivOrbitExpanded L M g x = g x := rfl

@[simp, grind =] theorem autEquivOrbitExpanded_symm_apply
    (h : OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M) (x : M) :
    (autEquivOrbitExpanded L M).symm h x = h x := rfl

@[simp] theorem autEquivOrbitExpanded_toEquiv (g : M ≃[L] M) :
    (autEquivOrbitExpanded L M g).toEquiv = g.toEquiv := rfl

@[simp] theorem autEquivOrbitExpanded_symm_toEquiv
    (h : OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M) :
    ((autEquivOrbitExpanded L M).symm h).toEquiv = h.toEquiv := rfl

/-- `M` and `OrbitExpanded L M` induce the exact same permutation automorphisms on `M`. -/
theorem aut_eq_orbitExpanded (σ : _root_.Equiv.Perm M) :
    (∃ g : M ≃[L] M, g.toEquiv = σ) ↔
      (∃ h : OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M, h.toEquiv = σ) :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨autEquivOrbitExpanded L M g, hg⟩,
    fun ⟨h, hh⟩ ↦ ⟨(autEquivOrbitExpanded L M).symm h, hh⟩⟩

/-- `autEquivOrbitExpanded L M` preserves membership in `autFixingSubgroup` on every subset `A`. -/
@[simp] theorem mem_fixingSubgroup_autEquivOrbitExpanded_iff {A : Set M} {g : M ≃[L] M} :
    autEquivOrbitExpanded L M g ∈
      autFixingSubgroup (orbitLanguage L M) (M := OrbitExpanded L M) A ↔
      g ∈ autFixingSubgroup L A := Iff.rfl

/-- Group isomorphism between pointwise stabilizers of `A` in `M ≃[L] M` and in
`OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M`. -/
@[expose] def fixingSubgroupOrbitExpandedEquiv (A : Set M) :
    autFixingSubgroup L A ≃*
      autFixingSubgroup (orbitLanguage L M) (M := OrbitExpanded L M) A where
  toFun g := ⟨autEquivOrbitExpanded L M g.val, g.property⟩
  invFun h := ⟨(autEquivOrbitExpanded L M).symm h.val, h.property⟩
  left_inv g := Subtype.ext ((autEquivOrbitExpanded L M).symm_apply_apply g.val)
  right_inv h := Subtype.ext ((autEquivOrbitExpanded L M).apply_symm_apply h.val)
  map_mul' g₁ g₂ := Subtype.ext (map_mul (autEquivOrbitExpanded L M) g₁.val g₂.val)

/-- Group isomorphism between pointwise tuple stabilizers in `M ≃[L] M` and in
`OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M`. -/
@[expose] def fixingSubgroupTupleOrbitExpandedEquiv {n : ℕ} (a : Fin n → M) :
    autFixingSubgroup L (Set.range a) ≃*
      autFixingSubgroup (orbitLanguage L M) (M := OrbitExpanded L M) (Set.range a) :=
  fixingSubgroupOrbitExpandedEquiv L M (Set.range a)

/-- **Algebraic closure invariance under orbit completion**: `autAcl` on `OrbitExpanded L M`
coincides identically with `autAcl L` on `M`. -/
@[simp] theorem autAcl_orbitExpanded (A : Set M) :
    autAcl (orbitLanguage L M) (M := OrbitExpanded L M) A = autAcl L A :=
  @autAcl_eq_of_aut_eq (orbitLanguage L M) L M (orbitStructure L M) _
    (fun σ ↦ (aut_eq_orbitExpanded L M σ).symm) A

/-- Tuple algebraic closure on `OrbitExpanded L M` coincides with `tupleAutAcl L`. -/
@[simp] theorem tupleAutAcl_orbitExpanded {n : ℕ} (a : Fin n → M) :
    tupleAutAcl (orbitLanguage L M) (M := OrbitExpanded L M) a = tupleAutAcl L a :=
  autAcl_orbitExpanded L M (Set.range a)

/-- `OrbitExpanded L M` satisfies `HasNoAlgebraicity` if and only if `M` does. -/
theorem hasNoAlgebraicity_orbitExpanded_iff :
    HasNoAlgebraicity (orbitLanguage L M) (OrbitExpanded L M) ↔ HasNoAlgebraicity L M := by
  change (∀ s : Finset M, autAcl (orbitLanguage L M) (M := OrbitExpanded L M) (s : Set M) =
      (s : Set M)) ↔ ∀ s : Finset M, autAcl L (s : Set M) = (s : Set M)
  exact forall_congr' fun s ↦ by rw [autAcl_orbitExpanded L M (s : Set M)]; exact Iff.rfl

/-- In `OrbitExpanded L M`, the adjoined orbit relation `Sum.inr ⟦a⟧` captures the quantifier-free
`(orbitLanguage L M)`-type of `a`. -/
theorem capturesQFType_orbitExpanded_inr {n : ℕ} (a : Fin n → M) :
    CapturesQFType (orbitLanguage L M) (M := OrbitExpanded L M)
      (Sum.inr (Quotient.mk (tupleOrbitSetoid L M n) a)) a := by
  intro b; rw [orbitExpanded_relMap_inr L M _ b]
  refine ⟨fun hq ↦ ?_, fun hqf ↦ ?_⟩
  · obtain ⟨g, hg⟩ := (tupleOrbitSetoid_rel_iff (L := L) (M := M)).mp (Quotient.exact hq)
    let h : OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M :=
      autEquivOrbitExpanded L M g.symm
    have hha : h ∘ (a : Fin n → OrbitExpanded L M) = b := funext fun i ↦ by
      change g.symm (a i) = b i; rw [← congr_fun hg i]; exact g.symm_apply_apply (b i)
    rw [← hha]; exact (Equiv.sameQFType_comp_self h a).symm
  · let R : (orbitLanguage L M).Relations n := Sum.inr (Quotient.mk (tupleOrbitSetoid L M n) a)
    let φ : (orbitLanguage L M).Formula (Fin n) := R.boundedFormula (fun i ↦ Term.var (Sum.inl i))
    have hφ : φ.IsQF := (BoundedFormula.IsAtomic.rel R _).isQF
    have ha : @Formula.Realize (orbitLanguage L M) (OrbitExpanded L M) _ _ φ a := rfl
    exact (hqf φ hφ).mp ha

/-- `OrbitExpanded L M` is ultrahomogeneous over `orbitLanguage L M`. -/
theorem isUltrahomogeneous_orbitExpanded :
    (orbitLanguage L M).IsUltrahomogeneous (OrbitExpanded L M) := by
  rw [isUltrahomogeneous_iff_sameQFType]; intro n a b
  refine ⟨fun hqf ↦ ?_, fun ⟨h, hh⟩ ↦ hh ▸ (Equiv.sameQFType_comp_self h a).symm⟩
  have hrel_map := (capturesQFType_orbitExpanded_inr L M a b).mpr hqf
  rw [orbitExpanded_relMap_inr L M _ b] at hrel_map
  obtain ⟨g, hg⟩ := (tupleOrbitSetoid_rel_iff (L := L) (M := M)).mp (Quotient.exact hrel_map)
  refine ⟨autEquivOrbitExpanded L M g.symm, funext fun i ↦ ?_⟩
  change g.symm (a i) = b i; rw [← congr_fun hg i]; exact g.symm_apply_apply (b i)

/-- **Orbit completion theorem**: for any language `L` and any `L`-structure `M`, the canonical
orbit-completion expansion `OrbitExpanded L M` over `orbitLanguage L M` is unconditionally
$R$-ultrahomogeneous. -/
theorem isRUltrahomogeneous_orbitExpanded :
    IsRUltrahomogeneous (orbitLanguage L M) (OrbitExpanded L M) :=
  ⟨isUltrahomogeneous_orbitExpanded L M,
    fun a ↦ ⟨Sum.inr (Quotient.mk (tupleOrbitSetoid L M _) a),
      capturesQFType_orbitExpanded_inr L M a⟩⟩
end OrbitExpandedAPI
end PaperLib.FirstOrder.Language
