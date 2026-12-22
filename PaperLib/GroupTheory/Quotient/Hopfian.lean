module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCollapse
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisContractibility
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubeComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubes
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisJanuszkiewicz
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotient
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientCovering
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.GromovHyperbolic
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.InversionMedian
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Linearity
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.VirtualFibering
public import Mathlib.GroupTheory.CoprodI

import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.ResiduallyFinite

/-!
# Residually Finite Permanence, Hopfian Groups, Malcev's Theorem, and Free-Product Functoriality

Permanence properties and divisible counterexamples for residually finite groups
(`Group.ResiduallyFinite`, `AddGroup.ResiduallyFinite`), Hopfian groups (`Group.IsHopfian`,
`AddGroup.IsHopfian`), Malcev's theorem bridged from `TauCeti` with applications to cyclic, free,
right-angled Coxeter, and right-angled Artin groups, unilateral left shift counterexamples on
`ℕ → G`, and functoriality, reduced-word injectivity, binary-to-indexed equivalence, and finite
generation for free products (`Monoid.Coprod`, `Monoid.CoprodI`).

For the companion ring- and algebra-endomorphism notions (`PaperLib.Ring.IsHopfian`,
`PaperLib.Algebra.IsHopfian`), the implication `AddGroup.IsHopfian R → PaperLib.Ring.IsHopfian R`
(`PaperLib.Ring.IsHopfian.of_addGroupIsHopfian`), and the strict separation witness on
`Polynomial ℤ`, see `PaperLib.RingTheory.Noetherian.Hopfian`.

## Main declarations

* `Group.residuallyFinite_iff_forall_exists_fintype_monoidHom`,
  `Group.ResiduallyFinite.of_injective`, `MulEquiv.residuallyFinite_iff`,
  `Group.instResiduallyFinitePi`, `AddGroup.instResiduallyFiniteInt`: homomorphism
  characterization, embedding/isomorphism permanence, direct products, and residual finiteness of
  `ℤ`.
* `Group.not_residuallyFinite_of_radicable`, `AddGroup.not_residuallyFinite_of_divisible`,
  `AddGroup.not_residuallyFinite_rat`: non-residual-finiteness of nontrivial radicable/divisible
  groups and `ℚ`.
* `Group.IsHopfian`, `AddGroup.IsHopfian`, `Group.isHopfian_iff`,
  `Group.IsHopfian.mulAutOfSurjective`: Hopfian group classes and automorphism promotion.
* `Group.ResiduallyFinite.instIsHopfian`, `AddGroup.ResiduallyFinite.instIsHopfian`,
  `Group.ResiduallyFinite.isHopfian`, `FreeGroup.instIsHopfian`,
  `SimpleGraph.instIsHopfianRightAngledCoxeterGroup`,
  `SimpleGraph.instIsHopfianRightAngledArtinGroup`: Malcev's theorem and concrete Hopfian groups.
* `Group.natShiftMonoidHom`, `Group.not_injective_natShiftMonoidHom`,
  `Group.not_isHopfian_nat_arrow`, `AddGroup.not_isHopfian_nat_arrow_int`,
  `Group.not_isHopfian_multiplicative_nat_arrow_int`: non-Hopfian unilateral left shifts.
* `Monoid.CoprodI.map`, `Monoid.CoprodI.map_injective`, `Monoid.Coprod.boolFamily`,
  `Monoid.Coprod.mulEquivCoprodIBool`, `Monoid.Coprod.instGroupFG`,
  `Monoid.CoprodI.instGroupFG`: functoriality, injectivity, binary-to-indexed isomorphism, and
  finite generation of free products.

## References

* Marc Lackenby, *Every finite group admits a just finite presentation*, arXiv:2605.10402 (2026)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### Residual Finiteness Permanence and Divisible Counterexamples -/

/-- A group `G` is residually finite if and only if for every non-identity `g : G` there exist a
finite group `Q` and a group homomorphism `φ : G →* Q` such that `φ g ≠ 1`. -/
@[to_additive /-- An additive group `G` is residually finite if and only if for every nonzero
`g : G` there exist a finite additive group `Q` and an additive group homomorphism `φ : G →+ Q`
such that `φ g ≠ 0`. -/]
theorem Group.residuallyFinite_iff_forall_exists_fintype_monoidHom.{u} (G : Type u) [Group G] :
    Group.ResiduallyFinite G ↔
      ∀ g : G, g ≠ 1 → ∃ (Q : Type u) (_ : Group Q) (_ : Fintype Q) (φ : G →* Q), φ g ≠ 1 := by
  refine ⟨fun _ g hg ↦ ?_, fun h ↦
    Group.residuallyFinite_of_forall_exists_finite_monoidHom.{u} fun g hg ↦ ?_⟩
  · classical
    obtain ⟨N, hgN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
    have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    refine ⟨G ⧸ N.toSubgroup, inferInstance, Fintype.ofFinite (G ⧸ N.toSubgroup),
      QuotientGroup.mk' N.toSubgroup, ?_⟩
    rwa [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      FiniteIndexNormalSubgroup.mem_toSubgroup_iff]
  · obtain ⟨Q, _, _, φ, hφ⟩ := h g hg
    exact ⟨Q, inferInstance, inferInstance, φ, hφ⟩

/-- Any group admitting an injective group homomorphism into a residually finite group is
residually finite. -/
@[to_additive /-- Any additive group admitting an injective additive group homomorphism into a
residually finite additive group is residually finite. -/]
theorem Group.ResiduallyFinite.of_injective {G : Type*} {H : Type*} [Group G] [Group H]
    [Group.ResiduallyFinite H] {f : G →* H} (hf : Function.Injective f) :
    Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  exact fun g hg ↦ hf <| (Group.eq_one_of_forall_finiteIndexNormalSubgroup (f g) fun K ↦
    hg (K.comap f)).trans (map_one f).symm

/-- Residual finiteness is invariant under group isomorphism. -/
@[to_additive /-- Residual finiteness is invariant under additive group isomorphism. -/]
theorem MulEquiv.residuallyFinite_iff {G : Type*} {H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.ResiduallyFinite G ↔ Group.ResiduallyFinite H :=
  ⟨fun _ ↦ Group.ResiduallyFinite.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
   fun _ ↦ Group.ResiduallyFinite.of_injective (f := e.toMonoidHom) e.injective⟩

namespace Group

/-- The multiplicative copy `Multiplicative A` of a residually finite additive group `A` is
residually finite. -/
instance instResiduallyFiniteMultiplicative {A : Type*} [AddGroup A]
    [AddGroup.ResiduallyFinite A] : Group.ResiduallyFinite (Multiplicative A) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  obtain ⟨N, hgN⟩ := AddGroup.exists_finiteIndexNormalAddSubgroup_notMem (Multiplicative.toAdd g)
    fun h ↦ hg (Multiplicative.toAdd.injective h)
  have : Finite (A ⧸ N.toAddSubgroup) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨Multiplicative (A ⧸ N.toAddSubgroup), inferInstance, inferInstance,
    AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' N.toAddSubgroup), fun hq ↦ hgN ?_⟩
  rw [← FiniteIndexNormalAddSubgroup.mem_toAddSubgroup_iff, ← QuotientAddGroup.eq_zero_iff]
  exact Multiplicative.ofAdd.injective hq

end Group

namespace AddGroup

/-- The additive copy `Additive G` of a residually finite group `G` is residually finite. -/
instance instResiduallyFiniteAdditive {G : Type*} [Group G]
    [Group.ResiduallyFinite G] : AddGroup.ResiduallyFinite (Additive G) := by
  refine AddGroup.residuallyFinite_of_forall_exists_finite_addMonoidHom fun a ha ↦ ?_
  obtain ⟨N, haN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (Additive.toMul a)
    fun h ↦ ha (Additive.toMul.injective h)
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨Additive (G ⧸ N.toSubgroup), inferInstance, inferInstance,
    MonoidHom.toAdditive (QuotientGroup.mk' N.toSubgroup), fun hq ↦ haN ?_⟩
  rw [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff, ← QuotientGroup.eq_one_iff]
  exact Additive.ofMul.injective hq

end AddGroup

/-- `Multiplicative A` is residually finite if and only if `A` is residually finite. -/
@[simp]
theorem Group.residuallyFinite_multiplicative_iff {A : Type*} [AddGroup A] :
    Group.ResiduallyFinite (Multiplicative A) ↔ AddGroup.ResiduallyFinite A :=
  ⟨fun _ ↦ (AddEquiv.residuallyFinite_iff (AddEquiv.additiveMultiplicative A)).mp inferInstance,
   fun _ ↦ inferInstance⟩

/-- `Additive G` is residually finite if and only if `G` is residually finite. -/
@[simp]
theorem AddGroup.residuallyFinite_additive_iff {G : Type*} [Group G] :
    AddGroup.ResiduallyFinite (Additive G) ↔ Group.ResiduallyFinite G :=
  ⟨fun _ ↦ (MulEquiv.residuallyFinite_iff (MulEquiv.multiplicativeAdditive G)).mp inferInstance,
   fun _ ↦ inferInstance⟩

namespace Group

/-- Any indexed direct product of residually finite groups is residually finite. -/
@[to_additive
  /-- Any indexed direct product of residually finite additive groups is residually finite. -/]
instance instResiduallyFinitePi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Group.ResiduallyFinite (G i)] : Group.ResiduallyFinite ((i : ι) → G i) :=
  Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mpr fun g hg ↦ funext fun i ↦
    Group.eq_one_of_forall_finiteIndexNormalSubgroup (g i) fun K ↦
      hg (K.comap (Pi.evalMonoidHom G i))

end Group

namespace AddGroup

/-- The additive group `ℤ` of integers is residually finite. -/
instance instResiduallyFiniteInt : AddGroup.ResiduallyFinite ℤ := by
  refine AddGroup.residuallyFinite_of_forall_exists_finite_addMonoidHom.{0} fun n hn ↦ ?_
  let M : ℕ := n.natAbs + 1
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  refine ⟨ZMod M, inferInstance, inferInstance, Int.castAddHom (ZMod M), fun hcast ↦ ?_⟩
  have hdvd : (M : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n M).mp hcast
  have hle : M ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdvd)
  omega

end AddGroup

/-- No nontrivial radicable group (one in which every element admits `n`-th roots for all `n > 0`)
is residually finite. -/
@[to_additive AddGroup.not_residuallyFinite_of_divisible
  /-- No nontrivial divisible additive group (one in which every element is divisible by every
  positive integer `n > 0`) is residually finite. -/]
theorem Group.not_residuallyFinite_of_radicable {G : Type*} [Group G] [Nontrivial G]
    (hrad : ∀ n : ℕ, 0 < n → ∀ g : G, ∃ h : G, h ^ n = g) : ¬ Group.ResiduallyFinite G := by
  intro _
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hgN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨h, hh⟩ := hrad (Nat.card (G ⧸ N.toSubgroup)) Nat.card_pos g
  have hq : (g : G ⧸ N.toSubgroup) = 1 := by rw [← hh, QuotientGroup.mk_pow, pow_card_eq_one']
  exact hgN ((QuotientGroup.eq_one_iff g).mp hq)

/-- The additive group `ℚ` of rational numbers is not residually finite. -/
theorem AddGroup.not_residuallyFinite_rat : ¬ AddGroup.ResiduallyFinite ℚ :=
  AddGroup.not_residuallyFinite_of_divisible fun n hn q ↦
    ⟨q / n, by rw [nsmul_eq_mul, mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hn.ne')]⟩

/-! ### Hopfian Groups, Malcev's Theorem, and Unilateral Shifts -/

/-- An additive group `A` is Hopfian if every surjective additive group endomorphism of `A` is
injective. -/
class AddGroup.IsHopfian (A : Type*) [AddGroup A] : Prop where
  /-- Every surjective additive endomorphism of a Hopfian additive group is injective. -/
  injective_of_surjective : ∀ ⦃φ : A →+ A⦄, Function.Surjective φ → Function.Injective φ

/-- A group `G` is Hopfian if every surjective group endomorphism of `G` is injective. -/
@[to_additive]
class Group.IsHopfian (G : Type*) [Group G] : Prop where
  /-- Every surjective endomorphism of a Hopfian group is injective. -/
  injective_of_surjective : ∀ ⦃φ : G →* G⦄, Function.Surjective φ → Function.Injective φ

/-- Characterization of `Group.IsHopfian` in terms of surjective group endomorphisms. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddGroup.IsHopfian` in terms of surjective additive group
  endomorphisms. -/]
theorem Group.isHopfian_iff (G : Type*) [Group G] :
    Group.IsHopfian G ↔ ∀ φ : G →* G, Function.Surjective φ → Function.Injective φ :=
  ⟨fun h _ hφ ↦ h.injective_of_surjective hφ, fun h ↦ ⟨fun _ hφ ↦ h _ hφ⟩⟩

/-- Every surjective endomorphism of a Hopfian group is bijective. -/
@[to_additive /-- Every surjective additive endomorphism of a Hopfian additive group is
bijective. -/]
theorem Group.IsHopfian.bijective_of_surjective {G : Type*} [Group G] [Group.IsHopfian G]
    {φ : G →* G} (hφ : Function.Surjective φ) : Function.Bijective φ :=
  ⟨Group.IsHopfian.injective_of_surjective hφ, hφ⟩

/-- Promote a surjective endomorphism of a Hopfian group to a group automorphism `MulAut G`. -/
@[to_additive /-- Promote a surjective additive endomorphism of a Hopfian additive group to an
additive group automorphism `AddAut A`. -/]
noncomputable def Group.IsHopfian.mulAutOfSurjective {G : Type*} [Group G] [Group.IsHopfian G]
    (φ : G →* G) (hφ : Function.Surjective φ) : MulAut G :=
  MulEquiv.ofBijective φ (Group.IsHopfian.bijective_of_surjective hφ)

/-- Definitional unfolding of `Group.IsHopfian.mulAutOfSurjective`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.IsHopfian.addAutOfSurjective`. -/]
theorem Group.IsHopfian.mulAutOfSurjective_def {G : Type*} [Group G] [Group.IsHopfian G]
    (φ : G →* G) (hφ : Function.Surjective φ) :
    Group.IsHopfian.mulAutOfSurjective φ hφ =
      MulEquiv.ofBijective φ (Group.IsHopfian.bijective_of_surjective hφ) := by rfl

/-- Applying `Group.IsHopfian.mulAutOfSurjective φ hφ` to `g` yields `φ g`. -/
@[to_additive (attr := simp, grind =)
  /-- Applying `AddGroup.IsHopfian.addAutOfSurjective φ hφ` to `a` yields `φ a`. -/]
theorem Group.IsHopfian.mulAutOfSurjective_apply {G : Type*} [Group G] [Group.IsHopfian G]
    (φ : G →* G) (hφ : Function.Surjective φ) (g : G) :
    Group.IsHopfian.mulAutOfSurjective φ hφ g = φ g := by rfl

/-- Every surjective endomorphism of a Hopfian group has trivial kernel. -/
@[to_additive /-- Every surjective additive endomorphism of a Hopfian additive group has trivial
kernel. -/]
theorem Group.IsHopfian.ker_eq_bot_of_surjective {G : Type*} [Group G] [Group.IsHopfian G]
    {φ : G →* G} (hφ : Function.Surjective φ) : φ.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff φ).mpr (Group.IsHopfian.injective_of_surjective hφ)

/-- Hopficity transfers forward along a group isomorphism. -/
@[to_additive /-- Hopficity of additive groups transfers forward along an additive group
isomorphism. -/]
theorem Group.IsHopfian.of_mulEquiv {G : Type*} {H : Type*} [Group G] [Group H]
    [Group.IsHopfian G] (e : G ≃* H) : Group.IsHopfian H where
  injective_of_surjective φ hφ := by
    have hinj : Function.Injective ((e.symm.toMonoidHom.comp φ).comp e.toMonoidHom) :=
      Group.IsHopfian.injective_of_surjective (e.symm.surjective.comp (hφ.comp e.surjective))
    exact fun _ _ hxy ↦ e.symm.injective (hinj (by simp [hxy]))

/-- Hopficity is invariant under group isomorphism. -/
@[to_additive /-- Hopficity is invariant under additive group isomorphism. -/]
theorem MulEquiv.isHopfian_iff {G : Type*} {H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsHopfian G ↔ Group.IsHopfian H :=
  ⟨fun _ ↦ Group.IsHopfian.of_mulEquiv e, fun _ ↦ Group.IsHopfian.of_mulEquiv e.symm⟩

namespace Group

/-- The multiplicative copy `Multiplicative A` of a Hopfian additive group `A` is Hopfian. -/
instance instIsHopfianMultiplicative {A : Type*} [AddGroup A] [AddGroup.IsHopfian A] :
    Group.IsHopfian (Multiplicative A) where
  injective_of_surjective φ hφ := by
    have hψ : Function.Surjective (AddMonoidHom.toMultiplicative.symm φ) := fun b ↦
      let ⟨x, hx⟩ := hφ (Multiplicative.ofAdd b)
      ⟨Multiplicative.toAdd x, congrArg Multiplicative.toAdd hx⟩
    have hinj := AddGroup.IsHopfian.injective_of_surjective hψ
    exact fun _ _ hxy ↦ Multiplicative.toAdd.injective (hinj (congrArg Multiplicative.toAdd hxy))

end Group

namespace AddGroup

/-- The additive copy `Additive G` of a Hopfian group `G` is Hopfian. -/
instance instIsHopfianAdditive {G : Type*} [Group G] [Group.IsHopfian G] :
    AddGroup.IsHopfian (Additive G) where
  injective_of_surjective φ hφ := by
    have hψ : Function.Surjective (MonoidHom.toAdditive.symm φ) := fun g ↦
      let ⟨x, hx⟩ := hφ (Additive.ofMul g)
      ⟨Additive.toMul x, congrArg Additive.toMul hx⟩
    have hinj := Group.IsHopfian.injective_of_surjective hψ
    exact fun _ _ hxy ↦ Additive.toMul.injective (hinj (congrArg Additive.toMul hxy))

end AddGroup

/-- `Multiplicative A` is Hopfian if and only if `A` is Hopfian. -/
theorem Group.isHopfian_multiplicative_iff {A : Type*} [AddGroup A] :
    Group.IsHopfian (Multiplicative A) ↔ AddGroup.IsHopfian A :=
  ⟨fun _ ↦ (AddEquiv.isHopfian_iff (AddEquiv.additiveMultiplicative A)).mp inferInstance,
   fun _ ↦ inferInstance⟩

/-- `Additive G` is Hopfian if and only if `G` is Hopfian. -/
theorem AddGroup.isHopfian_additive_iff {G : Type*} [Group G] :
    AddGroup.IsHopfian (Additive G) ↔ Group.IsHopfian G :=
  ⟨fun _ ↦ (MulEquiv.isHopfian_iff (MulEquiv.multiplicativeAdditive G)).mp inferInstance,
   fun _ ↦ inferInstance⟩

namespace Group

/-- Every finite group is Hopfian. -/
@[to_additive /-- Every finite additive group is Hopfian. -/]
instance (priority := 100) instIsHopfianOfFinite (G : Type*) [Group G] [Finite G] :
    Group.IsHopfian G where
  injective_of_surjective _ hφ := Finite.injective_iff_surjective.mpr hφ

end Group

namespace AddGroup.ResiduallyFinite

/-- **Malcev's theorem** (additive form): every finitely generated residually finite additive
group is Hopfian. -/
instance (priority := 100) instIsHopfian (A : Type*) [AddGroup A] [AddGroup.FG A]
    [AddGroup.ResiduallyFinite A] : AddGroup.IsHopfian A :=
  have : Group.IsHopfian (Multiplicative A) :=
    ⟨fun _ hφ ↦ Group.ResiduallyFinite.injective_of_surjective hφ⟩
  Group.isHopfian_multiplicative_iff.mp this

end AddGroup.ResiduallyFinite

namespace Group.ResiduallyFinite

/-- **Malcev's theorem**: every finitely generated residually finite group is Hopfian. -/
@[to_additive existing]
instance (priority := 100) instIsHopfian (G : Type*) [Group G] [Group.FG G]
    [Group.ResiduallyFinite G] : Group.IsHopfian G where
  injective_of_surjective _ hφ := Group.ResiduallyFinite.injective_of_surjective hφ

end Group.ResiduallyFinite

/-- **Malcev's theorem**: any finitely generated group that is residually finite is Hopfian. -/
@[to_additive /-- **Malcev's theorem**: any finitely generated additive group that is residually
finite is Hopfian. -/]
theorem Group.ResiduallyFinite.isHopfian {G : Type*} [Group G] [Group.FG G]
    (hRF : Group.ResiduallyFinite G) : Group.IsHopfian G :=
  Group.ResiduallyFinite.instIsHopfian G

/-- The additive group `ℤ` of integers is Hopfian. -/
theorem AddGroup.isHopfian_int : AddGroup.IsHopfian ℤ := inferInstance

/-- The infinite cyclic group `Multiplicative ℤ` is Hopfian. -/
theorem Group.isHopfian_multiplicative_int : Group.IsHopfian (Multiplicative ℤ) := inferInstance

namespace FreeGroup

/-- Every finite-rank free group is Hopfian. -/
instance instIsHopfian {α : Type*} [Finite α] : Group.IsHopfian (FreeGroup α) :=
  inferInstance

end FreeGroup

namespace SimpleGraph

/-- Every right-angled Coxeter group on a finite simple graph is Hopfian. -/
instance instIsHopfianRightAngledCoxeterGroup {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Group.IsHopfian Γ.RightAngledCoxeterGroup := by
  have : Group.FG Γ.RightAngledCoxeterGroup :=
    Group.fg_iff.mpr ⟨Set.range Γ.rightAngledCoxeterSystem.simple,
      Γ.rightAngledCoxeterSystem.subgroupClosure_range_simple, Set.finite_range _⟩
  exact inferInstance

/-- Every right-angled Artin group on a finite simple graph is Hopfian. -/
instance instIsHopfianRightAngledArtinGroup {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Group.IsHopfian Γ.RightAngledArtinGroup := by
  have : Group.FG Γ.RightAngledArtinGroup :=
    Group.fg_iff.mpr ⟨Set.range (TauCeti.ArtinGroup.gen Γ.rightAngledCoxeterMatrix),
      TauCeti.ArtinGroup.closure_range_gen Γ.rightAngledCoxeterMatrix, Set.finite_range _⟩
  exact inferInstance

end SimpleGraph

/-- The unilateral left shift endomorphism `σ(f)(n) = f(n + 1)` on countable sequences `ℕ → G`. -/
@[to_additive /-- The unilateral left shift additive endomorphism `σ(f)(n) = f(n + 1)` on
countable sequences `ℕ → A`. -/]
def Group.natShiftMonoidHom (G : Type*) [Group G] : (ℕ → G) →* (ℕ → G) where
  toFun f n := f (n + 1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Function-level unfolding of `Group.natShiftMonoidHom`. -/
@[to_additive /-- Function-level unfolding of `AddGroup.natShiftAddMonoidHom`. -/]
theorem Group.natShiftMonoidHom_def (G : Type*) [Group G] (f : ℕ → G) :
    Group.natShiftMonoidHom G f = fun n ↦ f (n + 1) := by rfl

/-- Evaluating `Group.natShiftMonoidHom G f` at index `n` yields `f (n + 1)`. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluating `AddGroup.natShiftAddMonoidHom A f` at index `n` yields `f (n + 1)`. -/]
theorem Group.natShiftMonoidHom_apply {G : Type*} [Group G] (f : ℕ → G) (n : ℕ) :
    Group.natShiftMonoidHom G f n = f (n + 1) := by rfl

/-- For every group `G`, the unilateral left shift on `ℕ → G` is surjective. -/
@[to_additive /-- For every additive group `A`, the unilateral left shift on `ℕ → A` is
surjective. -/]
theorem Group.natShiftMonoidHom_surjective (G : Type*) [Group G] :
    Function.Surjective (Group.natShiftMonoidHom G) := fun g ↦
  ⟨fun n ↦ match n with | 0 => 1 | k + 1 => g k, funext fun _ ↦ rfl⟩

/-- For any nontrivial group `G`, the unilateral left shift on `ℕ → G` is not injective. -/
@[to_additive /-- For any nontrivial additive group `A`, the unilateral left shift on `ℕ → A` is
not injective. -/]
theorem Group.not_injective_natShiftMonoidHom (G : Type*) [Group G] [Nontrivial G] :
    ¬ Function.Injective (Group.natShiftMonoidHom G) := by
  intro hinj
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let e₀ : ℕ → G := fun n ↦ match n with | 0 => g₀ | _ + 1 => 1
  have heq : Group.natShiftMonoidHom G e₀ = Group.natShiftMonoidHom G 1 := funext fun _ ↦ rfl
  exact hg₀ (congrFun (hinj heq) 0)

/-- For any nontrivial group `G`, the countable direct power `ℕ → G` is not Hopfian. -/
@[to_additive /-- For any nontrivial additive group `A`, the countable direct power `ℕ → A` is not
Hopfian. -/]
theorem Group.not_isHopfian_nat_arrow (G : Type*) [Group G] [Nontrivial G] :
    ¬ Group.IsHopfian (ℕ → G) :=
  fun h ↦ Group.not_injective_natShiftMonoidHom G
    (h.injective_of_surjective (Group.natShiftMonoidHom_surjective G))

/-- The residually finite additive group `ℕ → ℤ` is not Hopfian. -/
theorem AddGroup.not_isHopfian_nat_arrow_int : ¬ AddGroup.IsHopfian (ℕ → ℤ) :=
  AddGroup.not_isHopfian_nat_arrow ℤ

/-- The residually finite group `Multiplicative (ℕ → ℤ)` is not Hopfian. -/
theorem Group.not_isHopfian_multiplicative_nat_arrow_int :
    ¬ Group.IsHopfian (Multiplicative (ℕ → ℤ)) :=
  fun h ↦ AddGroup.not_isHopfian_nat_arrow_int (Group.isHopfian_multiplicative_iff.mp h)

/-! ### Free-Product Functoriality, Injectivity, and Finite Generation -/

namespace Monoid.CoprodI

/-- Functorial monoid homomorphism on indexed free products (`Monoid.CoprodI`) induced by a family
of monoid homomorphisms `f : ∀ i, M i →* N i`. -/
def map {ι : Type*} {M : ι → Type*} {N : ι → Type*} [∀ i, Monoid (M i)] [∀ i, Monoid (N i)]
    (f : ∀ i, M i →* N i) : CoprodI M →* CoprodI N :=
  lift fun i ↦ (of (M := N) (i := i)).comp (f i)

/-- Definitional unfolding of `Monoid.CoprodI.map`. -/
theorem map_def {ι : Type*} {M : ι → Type*} {N : ι → Type*} [∀ i, Monoid (M i)]
    [∀ i, Monoid (N i)] (f : ∀ i, M i →* N i) :
    map f = lift fun i ↦ (of (M := N) (i := i)).comp (f i) := by rfl

/-- Evaluating `Monoid.CoprodI.map f` on an embedded generator `of m` yields `of (f i m)`. -/
@[simp, grind =]
theorem map_of {ι : Type*} {M : ι → Type*} {N : ι → Type*} [∀ i, Monoid (M i)]
    [∀ i, Monoid (N i)] (f : ∀ i, M i →* N i) {i : ι} (m : M i) :
    map f (of m) = of (f i m) :=
  lift_of _ m

/-- Identity functoriality law for `Monoid.CoprodI.map`. -/
@[simp, grind =]
theorem map_id {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] :
    map (fun i ↦ MonoidHom.id (M i)) = MonoidHom.id (CoprodI M) := by ext i m; simp

/-- Functoriality of `Monoid.CoprodI.map` under familywise composition of monoid homomorphisms. -/
theorem map_comp {ι : Type*} {M : ι → Type*} {N : ι → Type*} {P : ι → Type*} [∀ i, Monoid (M i)]
    [∀ i, Monoid (N i)] [∀ i, Monoid (P i)] (g : ∀ i, N i →* P i) (f : ∀ i, M i →* N i) :
    map (fun i ↦ (g i).comp (f i)) = (map g).comp (map f) := by ext i m; simp

/-- If every factor homomorphism `f i : M i →* N i` is injective, then the induced free-product
homomorphism `Monoid.CoprodI.map f` is injective. -/
theorem map_injective {ι : Type*} {M : ι → Type*} {N : ι → Type*} [∀ i, Monoid (M i)]
    [∀ i, Monoid (N i)] {f : ∀ i, M i →* N i} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (map f) := by
  classical
  let mapLetter : (Σ i, M i) → Σ i, N i := fun l ↦ ⟨l.1, f l.1 l.2⟩
  have hmapLetter_inj : Function.Injective mapLetter := by
    rintro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ h
    obtain ⟨rfl, hm⟩ := Sigma.mk.inj_iff.mp h
    exact Sigma.ext rfl (heq_of_eq (hf i₁ (eq_of_heq hm)))
  let mapWord : Word M → Word N := fun w ↦
    { toList := w.toList.map mapLetter
      ne_one := fun l' hl' ↦ by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        exact fun h1 ↦ w.ne_one l hl (hf l.1 (h1.trans (map_one (f l.1)).symm))
      chain_ne := List.isChain_map_of_isChain mapLetter (fun _ _ hne ↦ hne) w.chain_ne }
  have hprod : ∀ w : Word M, map f w.prod = (mapWord w).prod := fun w ↦ by
    simp only [Word.prod, mapWord, mapLetter, map_list_prod, List.map_map]; rfl
  intro x y hxy
  have hx : (Word.equiv x).prod = x := Word.equiv.symm_apply_apply x
  have hy : (Word.equiv y).prod = y := Word.equiv.symm_apply_apply y
  have hprod_eq : (mapWord (Word.equiv x)).prod = (mapWord (Word.equiv y)).prod := by
    rw [← hprod, ← hprod, hx, hy, hxy]
  have hlist_eq : (Word.equiv x).toList = (Word.equiv y).toList :=
    List.map_injective_iff.mpr hmapLetter_inj
      (congrArg Word.toList (Word.equiv.symm.injective hprod_eq))
  exact Word.equiv.injective (Word.ext hlist_eq)

/-- Any finite-index-set free product of finitely generated groups is finitely generated. -/
instance instGroupFG {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, Group (M i)]
    [∀ i, Group.FG (M i)] : Group.FG (CoprodI M) := by
  choose S hS hSfin using fun i ↦ Group.fg_iff.mp (inferInstance : Group.FG (M i))
  refine Group.fg_iff.mpr ⟨⋃ i, of (M := M) (i := i) '' S i, ?_,
    Set.finite_iUnion fun i ↦ (hSfin i).image _⟩
  rw [Subgroup.eq_top_iff']
  intro x
  induction x using induction_on with
  | one => exact one_mem _
  | of i m =>
    have hm : m ∈ Subgroup.closure (S i) := hS i ▸ Subgroup.mem_top m
    have hmap : of (M := M) (i := i) m ∈ Subgroup.closure (of (M := M) (i := i) '' S i) := by
      rw [← MonoidHom.map_closure]; exact Subgroup.mem_map_of_mem _ hm
    exact Subgroup.closure_mono (Set.subset_iUnion _ i) hmap
  | mul _ _ hx hy => exact mul_mem hx hy

end Monoid.CoprodI

namespace Monoid.Coprod

section BoolFamily

universe u v

/-- Two-factor `Bool`-indexed family lifting `G : Type u` at `true` and `H : Type v` at `false` to
the common universe `Type (max u v)`. -/
@[expose]
def boolFamily (G : Type u) (H : Type v) (b : Bool) : Type (max u v) :=
  Bool.rec (ULift.{u} H) (ULift.{v} G) b

/-- Definitional unfolding of `Monoid.Coprod.boolFamily`. -/
theorem boolFamily_def (G : Type u) (H : Type v) (b : Bool) :
    boolFamily G H b = Bool.rec (ULift.{u} H) (ULift.{v} G) b := by rfl

/-- Factorwise group structure on `Monoid.Coprod.boolFamily G H`. -/
instance instGroupBoolFamily (G : Type u) (H : Type v) [Group G] [Group H] (b : Bool) :
    Group (boolFamily G H b) :=
  Bool.rec (motive := fun b ↦ Group (boolFamily G H b))
    (inferInstanceAs (Group (ULift.{u} H))) (inferInstanceAs (Group (ULift.{v} G))) b

/-- Canonical group isomorphism between the binary free product `Monoid.Coprod G H` and the
`Bool`-indexed free product `Monoid.CoprodI (Monoid.Coprod.boolFamily G H)`. -/
def mulEquivCoprodIBool (G : Type u) (H : Type v) [Group G] [Group H] :
    Coprod G H ≃* CoprodI (boolFamily G H) :=
  MonoidHom.toMulEquiv
    (lift ((CoprodI.of (M := boolFamily G H) (i := true)).comp MulEquiv.ulift.symm.toMonoidHom)
      ((CoprodI.of (M := boolFamily G H) (i := false)).comp MulEquiv.ulift.symm.toMonoidHom))
    (CoprodI.lift fun b ↦ match b with
      | true => inl.comp MulEquiv.ulift.toMonoidHom
      | false => inr.comp MulEquiv.ulift.toMonoidHom)
    (by ext <;> rfl)
    (by refine CoprodI.ext_hom _ _ fun b ↦ ?_; cases b <;> ext ⟨_⟩ <;> rfl)

/-- Definitional unfolding of `Monoid.Coprod.mulEquivCoprodIBool`. -/
theorem mulEquivCoprodIBool_def (G : Type u) (H : Type v) [Group G] [Group H] :
    mulEquivCoprodIBool G H =
      MonoidHom.toMulEquiv
        (lift ((CoprodI.of (M := boolFamily G H) (i := true)).comp MulEquiv.ulift.symm.toMonoidHom)
          ((CoprodI.of (M := boolFamily G H) (i := false)).comp MulEquiv.ulift.symm.toMonoidHom))
        (CoprodI.lift fun b ↦ match b with
          | true => inl.comp MulEquiv.ulift.toMonoidHom
          | false => inr.comp MulEquiv.ulift.toMonoidHom)
        (by ext <;> rfl)
        (by refine CoprodI.ext_hom _ _ fun b ↦ ?_; cases b <;> ext ⟨_⟩ <;> rfl) := by rfl

/-- Evaluating `Monoid.Coprod.mulEquivCoprodIBool G H` on `inl g` embeds `ULift.up g` in the `true`
factor. -/
@[simp, grind =]
theorem mulEquivCoprodIBool_apply_inl {G : Type u} {H : Type v} [Group G] [Group H]
    (g : G) :
    mulEquivCoprodIBool G H (inl g) =
      CoprodI.of (M := boolFamily G H) (i := true) (ULift.up g) := by rfl

/-- Evaluating `Monoid.Coprod.mulEquivCoprodIBool G H` on `inr h` embeds `ULift.up h` in the `false`
factor. -/
@[simp, grind =]
theorem mulEquivCoprodIBool_apply_inr {G : Type u} {H : Type v} [Group G] [Group H]
    (h : H) :
    mulEquivCoprodIBool G H (inr h) =
      CoprodI.of (M := boolFamily G H) (i := false) (ULift.up h) := by rfl

/-- Evaluating `(Monoid.Coprod.mulEquivCoprodIBool G H).symm` on an element of the `true` factor
yields `inl (ULift.down x)`. -/
@[simp, grind =]
theorem mulEquivCoprodIBool_symm_apply_of_true {G : Type u} {H : Type v} [Group G]
    [Group H] (x : boolFamily G H true) :
    (mulEquivCoprodIBool G H).symm (CoprodI.of (M := boolFamily G H) (i := true) x) =
      inl (ULift.down x) := by rfl

/-- Evaluating `(Monoid.Coprod.mulEquivCoprodIBool G H).symm` on an element of the `false` factor
yields `inr (ULift.down x)`. -/
@[simp, grind =]
theorem mulEquivCoprodIBool_symm_apply_of_false {G : Type u} {H : Type v} [Group G]
    [Group H] (x : boolFamily G H false) :
    (mulEquivCoprodIBool G H).symm (CoprodI.of (M := boolFamily G H) (i := false) x) =
      inr (ULift.down x) := by rfl

end BoolFamily

/-- The binary free product of two finitely generated groups is finitely generated. -/
instance instGroupFG (G : Type*) (H : Type*) [Group G] [Group H] [Group.FG G] [Group.FG H] :
    Group.FG (Coprod G H) := by
  obtain ⟨SG, hSG, hSGfin⟩ := Group.fg_iff.mp ‹Group.FG G›
  obtain ⟨SH, hSH, hSHfin⟩ := Group.fg_iff.mp ‹Group.FG H›
  refine Group.fg_iff.mpr ⟨inl '' SG ∪ inr '' SH, ?_, (hSGfin.image _).union (hSHfin.image _)⟩
  rw [Subgroup.closure_union, ← MonoidHom.map_closure, ← MonoidHom.map_closure, hSG, hSH,
    Subgroup.map_top, Subgroup.map_top, range_inl_sup_range_inr]

end Monoid.Coprod

end
