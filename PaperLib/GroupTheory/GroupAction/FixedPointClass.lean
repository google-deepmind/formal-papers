module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import TauCeti.GroupTheory.QuotientGroup.Basic

import Mathlib.GroupTheory.QuotientGroup.Simple
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Primitive
import PaperLib.Meta.Megatheorem

/-!
# Transitive Fixed-Point Counting, Centralizer Transitivity, Novelty Subgroups, and Complements

This module develops transitive fixed-point census identities via conjugacy classes, the canonical
centralizer action and conjugacy-fusion transitivity criterion on fixed-point sets, normal
transitivity and novelty subgroups for almost simple primitive permutation groups with cyclic
outer automorphism groups, and Schur–Zassenhaus complement and element conjugacy corollaries.

## Main declarations

- `MulAction.mem_orbit_conjAct_iff_isConj`,
  `MulAction.mem_orbit_conjAct_iff_exists_conj`,
  `MulAction.natCard_fixedBy_mul_natCard_conjClass`,
  `MulAction.natCard_conjClass_dvd_mul`,
  `MulAction.natCard_fixedBy_eq_div`: transitive fixed-point counting via conjugacy-class
  intersections with point stabilizers.
- `MulAction.centralizerFixedBySubMulAction`,
  `MulAction.instMulActionCentralizerFixedBy`,
  `MulAction.centralizer_smul_fixedBy_coe`,
  `MulAction.isPretransitive_centralizer_fixedBy_iff`,
  `MulAction.isPretransitive_centralizer_fixedBy_iff_orbit_inter_eq`,
  `MulAction.natCard_fixedBy_eq_index_subgroupOf_centralizer`,
  `MulAction.natCard_fixedBy_mul_natCard_centralizer_inf_stabilizer`,
  `MulAction.natCard_fixedBy_eq_div_centralizer_inf_stabilizer`,
  `MulAction.natCard_centralizer_stabilizer_eq_natCard_inf`: canonical centralizer action on
  `MulAction.fixedBy Ω g`, conjugacy-fusion transitivity characterization, and exact index and
  cardinality formulas.
- `MulAction.isPretransitive_of_isPreprimitive_of_normal_not_le_stabilizer`,
  `Subgroup.IsNoveltySubgroup`, `Subgroup.isNoveltySubgroup_def`,
  `Subgroup.isNoveltySubgroup_iff`, `Subgroup.prime_index_of_isCoatom_of_isCyclic`,
  `MulAction.isPreprimitive_socle_of_isAlmostSimpleSocle`: normal transitivity, novelty subgroups,
  prime-index coatoms of finite cyclic groups, and primitive socle reduction for almost simple
  groups with cyclic `MulAut.OutAut N`.
- `Subgroup.IsComplement'.exists_conj_eq_of_card_eq_of_isMulCommutative`,
  `Subgroup.IsComplement'.exists_conj_eq_of_card_eq_of_isSolvable`,
  `Subgroup.IsComplement'.exists_conj_eq_of_isSolvable_left`,
  `Subgroup.IsComplement'.exists_conj_eq_of_isSolvable_right`,
  `Subgroup.IsComplement'.exists_conj_eq_of_coprime`,
  `Subgroup.IsComplement'.exists_conj_eq_of_card_eq`,
  `Subgroup.IsComplement'.exists_mem_conj_of_orderOf_dvd_of_isMulCommutative`,
  `Subgroup.IsComplement'.exists_mem_conj_of_orderOf_dvd_of_isSolvable`,
  `Subgroup.IsComplement'.exists_mem_conj_of_orderOf_dvd`,
  `ConjClasses.orderOf`, `ConjClasses.orderOf_mk`,
  `Subgroup.IsComplement'.natCard_conjClasses_orderOf_le_of_isMulCommutative`,
  `Subgroup.IsComplement'.natCard_conjClasses_orderOf_le_of_isSolvable`,
  `Subgroup.IsComplement'.natCard_conjClasses_orderOf_le`: Schur–Zassenhaus complement conjugacy,
  element conjugacy into complements, and conjugacy-class count bounds for abelian normal
  subgroups, finite solvable groups, solvable-factor extensions, and general finite groups via
  Feit–Thompson odd-order solvability.
- Concrete `[Nontrivial]` witnesses and sharpness counterexamples on `Equiv.Perm (Fin 3)`,
  `Equiv.Perm (Fin 4)`, `Equiv.Perm (Fin 5)`, and `alternatingGroup (Fin 5)`.

## References

* Vishnuram Arumugam, *Large Ree groups acting point and line-primitively on finite generalised
  quadrangles*, arXiv:2610.39690 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Transitive fixed-point counting via conjugacy classes -/

namespace MulAction

section FixedPointCounting

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- Membership in the conjugation orbit `MulAction.orbit (ConjAct G) g` is equivalent to
conjugacy `IsConj g x`. -/
theorem mem_orbit_conjAct_iff_isConj {g x : G} :
    x ∈ orbit (ConjAct G) g ↔ IsConj g x := by
  rw [ConjAct.mem_orbit_conjAct, isConj_comm]

/-- Elementwise conjugation characterization of membership in `MulAction.orbit (ConjAct G) g`. -/
theorem mem_orbit_conjAct_iff_exists_conj {g x : G} :
    x ∈ orbit (ConjAct G) g ↔ ∃ h : G, h * g * h⁻¹ = x := by
  rw [mem_orbit_conjAct_iff_isConj, isConj_iff]

/-- **Transitive fixed-point product identity**: for a finite group $G$ acting pretransitively on
$\Omega$, any point $\alpha \in \Omega$, and any $g \in G$,
$$|\Omega^g| \cdot |g^G| = |\Omega| \cdot |g^G \cap G_\alpha|.$$ -/
theorem natCard_fixedBy_mul_natCard_conjClass [Finite G] [IsPretransitive G Ω]
    (α : Ω) (g : G) :
    Nat.card (fixedBy Ω g) * Nat.card (orbit (ConjAct G) g) =
      Nat.card Ω * Nat.card ((orbit (ConjAct G) g ∩ (stabilizer G α : Set G) : Set G)) := by
  let eΩ : G ⧸ stabilizer G α ≃ Ω := TauCeti.quotientStabilizerEquiv G α
  have hfix : Nat.card (fixedBy Ω g) = Nat.card (fixedBy (G ⧸ stabilizer G α) g) := by
    refine (Nat.card_congr (eΩ.subtypeEquiv fun q ↦ ?_)).symm
    simp only [mem_fixedBy, eΩ]
    rw [← TauCeti.quotientStabilizerEquiv_smul G α g q]
    exact (TauCeti.quotientStabilizerEquiv G α).injective.eq_iff.symm
  have hcoset := Subgroup.natCard_fixedBy_mul_natCard (stabilizer G α) g
  have horb_card :
      Nat.card (orbit (ConjAct G) g) * Nat.card (stabilizer (ConjAct G) g) = Nat.card G := by
    have hmul := (Subgroup.centralizer ({g} : Set G)).index_mul_card
    have hidx : (Subgroup.centralizer ({g} : Set G)).index = Nat.card (orbit (ConjAct G) g) := by
      rw [ConjAct.orbit_eq_carrier_conjClasses, ConjClasses.card_carrier_mk]
    have hcent :
        Nat.card (Subgroup.centralizer ({g} : Set G)) = Nat.card (stabilizer (ConjAct G) g) := by
      refine Nat.card_congr (ConjAct.toConjAct.toEquiv.subtypeEquiv fun x ↦ ?_)
      rw [Subgroup.centralizer_eq_comap_stabilizer]
      rfl
    rwa [hidx, hcent] at hmul
  have hinter :
      Nat.card {x : G // x ∈ (ConjClasses.mk g).carrier ∧ x ∈ stabilizer G α} =
        Nat.card ((orbit (ConjAct G) g ∩ (stabilizer G α : Set G) : Set G)) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    rw [ConjAct.orbit_eq_carrier_conjClasses]
    rfl
  have hΩ_mul : Nat.card Ω * Nat.card (stabilizer G α) = Nat.card G := by
    rw [← Nat.card_congr eΩ, ← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have hposG : 0 < Nat.card G := Nat.card_pos
  have hstep :
      Nat.card (fixedBy Ω g) * Nat.card (orbit (ConjAct G) g) * Nat.card G =
        Nat.card Ω *
          Nat.card ((orbit (ConjAct G) g ∩ (stabilizer G α : Set G) : Set G)) * Nat.card G := by
    calc Nat.card (fixedBy Ω g) * Nat.card (orbit (ConjAct G) g) * Nat.card G
        = Nat.card (fixedBy (G ⧸ stabilizer G α) g) * Nat.card (orbit (ConjAct G) g) *
            (Nat.card Ω * Nat.card (stabilizer G α)) := by rw [hfix, hΩ_mul]
      _ = (Nat.card (fixedBy (G ⧸ stabilizer G α) g) * Nat.card (stabilizer G α)) *
            Nat.card (orbit (ConjAct G) g) * Nat.card Ω := by ring
      _ = (Nat.card (stabilizer (ConjAct G) g) *
            Nat.card {x : G // x ∈ (ConjClasses.mk g).carrier ∧ x ∈ stabilizer G α}) *
            Nat.card (orbit (ConjAct G) g) * Nat.card Ω := by rw [hcoset]
      _ = Nat.card Ω *
            Nat.card ((orbit (ConjAct G) g ∩ (stabilizer G α : Set G) : Set G)) *
            (Nat.card (orbit (ConjAct G) g) * Nat.card (stabilizer (ConjAct G) g)) := by
              rw [hinter]; ring
      _ = Nat.card Ω *
            Nat.card ((orbit (ConjAct G) g ∩ (stabilizer G α : Set G) : Set G)) *
            Nat.card G := by rw [horb_card]
  exact Nat.eq_of_mul_eq_mul_right hposG hstep

/-- Exact divisibility companion to `MulAction.natCard_fixedBy_mul_natCard_conjClass`:
$|g^G|$ divides $|\Omega| \cdot |g^G \cap G_\alpha|$. -/
theorem natCard_conjClass_dvd_mul [Finite G] [IsPretransitive G Ω] (α : Ω) (g : G) :
    Nat.card (orbit (ConjAct G) g) ∣
      Nat.card Ω * Nat.card ((orbit (ConjAct G) g ∩ (stabilizer G α : Set G) : Set G)) :=
  ⟨Nat.card (fixedBy Ω g), by
    rw [← natCard_fixedBy_mul_natCard_conjClass α g, mul_comm]⟩

/-- **Transitive fixed-point division formula**: for finite $G$ acting pretransitively on $\Omega$,
$\alpha \in \Omega$, and $g \in G$,
$$|\Omega^g| = \frac{|\Omega| \cdot |g^G \cap G_\alpha|}{|g^G|}.$$ -/
theorem natCard_fixedBy_eq_div [Finite G] [IsPretransitive G Ω] (α : Ω) (g : G) :
    Nat.card (fixedBy Ω g) =
      Nat.card Ω * Nat.card ((orbit (ConjAct G) g ∩ (stabilizer G α : Set G) : Set G)) /
        Nat.card (orbit (ConjAct G) g) := by
  have hpos : 0 < Nat.card (orbit (ConjAct G) g) := by
    have : Nonempty (orbit (ConjAct G) g) := ⟨⟨g, mem_orbit_self g⟩⟩
    exact Nat.card_pos
  rw [← natCard_fixedBy_mul_natCard_conjClass α g, Nat.mul_div_cancel _ hpos]

end FixedPointCounting

/-! ### 2. Centralizer action and transitivity criterion on fixed points -/

section CentralizerFixedBy

variable {G : Type*} [Group G]

/-- The fixed-point set `MulAction.fixedBy Ω g` as a `SubMulAction` of `Ω` under the centralizer
`Subgroup.centralizer ({g} : Set G)`. -/
def centralizerFixedBySubMulAction (Ω : Type*) [MulAction G Ω] (g : G) :
    SubMulAction (Subgroup.centralizer ({g} : Set G)) Ω where
  carrier := fixedBy Ω g
  smul_mem' c x hx := by
    rw [mem_fixedBy] at hx ⊢
    have hcomm : g * (c : G) = (c : G) * g :=
      (Subgroup.mem_centralizer_singleton_iff.mp c.property).symm
    change g • ((c : G) • x) = (c : G) • x
    rw [← mul_smul, hcomm, mul_smul, hx]

/-- Definitional equality for the carrier of `MulAction.centralizerFixedBySubMulAction`. -/
theorem centralizerFixedBySubMulAction_carrier (Ω : Type*) [MulAction G Ω] (g : G) :
    (centralizerFixedBySubMulAction Ω g : Set Ω) = fixedBy Ω g := rfl

variable {Ω : Type*} [MulAction G Ω]

/-- Canonical `MulAction` of `Subgroup.centralizer ({g} : Set G)` on `MulAction.fixedBy Ω g`. -/
instance instMulActionCentralizerFixedBy (g : G) :
    MulAction (Subgroup.centralizer ({g} : Set G)) (fixedBy Ω g) :=
  (centralizerFixedBySubMulAction Ω g).mulAction

/-- Evaluation of the canonical centralizer action on `MulAction.fixedBy Ω g`. -/
@[simp, grind =]
theorem centralizer_smul_fixedBy_coe (g : G)
    (c : Subgroup.centralizer ({g} : Set G)) (x : fixedBy Ω g) :
    ((c • x : fixedBy Ω g) : Ω) = (c : G) • (x : Ω) := rfl

/-- **Centralizer transitivity criterion on fixed points (elementwise form)**:
for a pretransitive action of $G$ on $\Omega$, $g \in G$, and $\alpha \in \Omega^g$, the
centralizer $C_G(g)$ acts pretransitively on $\Omega^g$ if and only if every $G$-conjugate of $g$
lying in $G_\alpha$ is already $G_\alpha$-conjugate to $g$. -/
theorem isPretransitive_centralizer_fixedBy_iff [IsPretransitive G Ω]
    {g : G} {α : Ω} (hα : α ∈ fixedBy Ω g) :
    IsPretransitive (Subgroup.centralizer ({g} : Set G)) (fixedBy Ω g) ↔
      ∀ x ∈ stabilizer G α, IsConj g x → ∃ h ∈ stabilizer G α, h * g * h⁻¹ = x := by
  constructor
  · intro htr x hx hconj
    obtain ⟨k, hk⟩ := isConj_iff.mp hconj
    have hβ : k⁻¹ • α ∈ fixedBy Ω g := by
      rw [mem_fixedBy]
      have hkx : (k * g * k⁻¹) • α = α := hk.symm ▸ mem_stabilizer_iff.mp hx
      calc g • (k⁻¹ • α) = (k⁻¹ * (k * g * k⁻¹)) • α := by rw [← mul_smul]; group
        _ = k⁻¹ • ((k * g * k⁻¹) • α) := mul_smul _ _ _
        _ = k⁻¹ • α := by rw [hkx]
    obtain ⟨c, hc⟩ := htr.exists_smul_eq ⟨α, hα⟩ ⟨k⁻¹ • α, hβ⟩
    have hc_val : (c : G) • α = k⁻¹ • α := congrArg Subtype.val hc
    have hkcmem : k * (c : G) ∈ stabilizer G α := by
      rw [mem_stabilizer_iff, mul_smul, hc_val, smul_inv_smul]
    refine ⟨k * (c : G), hkcmem, ?_⟩
    have hcomm : (c : G) * g = g * (c : G) :=
      Subgroup.mem_centralizer_singleton_iff.mp c.property
    calc (k * (c : G)) * g * (k * (c : G))⁻¹
        = k * ((c : G) * g) * (c : G)⁻¹ * k⁻¹ := by group
      _ = k * (g * (c : G)) * (c : G)⁻¹ * k⁻¹ := by rw [hcomm]
      _ = k * g * k⁻¹ := by group
      _ = x := hk
  · intro hfusion
    rw [isPretransitive_iff_base (⟨α, hα⟩ : fixedBy Ω g)]
    rintro ⟨β, hβ⟩
    obtain ⟨k, hk⟩ := exists_smul_eq G α β
    have hx_mem : k⁻¹ * g * k ∈ stabilizer G α := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hk, mem_fixedBy.mp hβ, ← hk, inv_smul_smul]
    have hx_conj : IsConj g (k⁻¹ * g * k) :=
      isConj_iff.mpr ⟨k⁻¹, by simp [mul_assoc]⟩
    obtain ⟨h, hh, hconj⟩ := hfusion (k⁻¹ * g * k) hx_mem hx_conj
    have hkh_cent : k * h ∈ Subgroup.centralizer ({g} : Set G) := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h1 : (k * h) * g * (k * h)⁻¹ = g := by
        calc (k * h) * g * (k * h)⁻¹ = k * (h * g * h⁻¹) * k⁻¹ := by group
          _ = k * (k⁻¹ * g * k) * k⁻¹ := by rw [hconj]
          _ = g := by group
      exact mul_inv_eq_iff_eq_mul.mp h1
    refine ⟨⟨k * h, hkh_cent⟩, Subtype.ext ?_⟩
    change (k * h) • α = β
    rw [mul_smul, mem_stabilizer_iff.mp hh, hk]

/-- **Centralizer transitivity criterion on fixed points (set-equality form)**:
$C_G(g)$ acts pretransitively on $\Omega^g$ if and only if
$g^G \cap G_\alpha = g^{G_\alpha}$. -/
theorem isPretransitive_centralizer_fixedBy_iff_orbit_inter_eq [IsPretransitive G Ω]
    {g : G} {α : Ω} (hα : α ∈ fixedBy Ω g) :
    IsPretransitive (Subgroup.centralizer ({g} : Set G)) (fixedBy Ω g) ↔
      orbit (ConjAct G) g ∩ (stabilizer G α : Set G) =
        {x : G | ∃ h ∈ stabilizer G α, h * g * h⁻¹ = x} := by
  rw [isPretransitive_centralizer_fixedBy_iff hα]
  constructor
  · intro hfusion
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, mem_orbit_conjAct_iff_isConj]
    exact ⟨fun ⟨hconj, hx⟩ ↦ hfusion x hx hconj,
      fun ⟨h, hh, heq⟩ ↦ ⟨isConj_iff.mpr ⟨h, heq⟩,
        heq ▸ (stabilizer G α).mul_mem ((stabilizer G α).mul_mem hh hα)
          ((stabilizer G α).inv_mem hh)⟩⟩
  · intro heq x hx hconj
    have hmem : x ∈ orbit (ConjAct G) g ∩ (stabilizer G α : Set G) :=
      ⟨mem_orbit_conjAct_iff_isConj.mpr hconj, hx⟩
    rwa [heq] at hmem

/-- The point stabilizer of `⟨α, hα⟩ : fixedBy Ω g` under the canonical action of `C_G(g)` is
`(stabilizer G α).subgroupOf (Subgroup.centralizer {g})`. -/
@[simp]
theorem stabilizer_centralizer_fixedBy {g : G} {α : Ω} (hα : α ∈ fixedBy Ω g) :
    stabilizer (Subgroup.centralizer ({g} : Set G)) (⟨α, hα⟩ : fixedBy Ω g) =
      (stabilizer G α).subgroupOf (Subgroup.centralizer ({g} : Set G)) := by
  ext c
  simp only [mem_stabilizer_iff, Subtype.ext_iff, centralizer_smul_fixedBy_coe,
    Subgroup.mem_subgroupOf]

/-- **Exact index formula for transitive centralizer actions on fixed points**:
when $C_G(g)$ acts pretransitively on $\Omega^g$ and $\alpha \in \Omega^g$,
$$|\Omega^g| = [C_G(g) : C_G(g) \cap G_\alpha].$$ -/
theorem natCard_fixedBy_eq_index_subgroupOf_centralizer {g : G} {α : Ω}
    (hα : α ∈ fixedBy Ω g)
    [IsPretransitive (Subgroup.centralizer ({g} : Set G)) (fixedBy Ω g)] :
    Nat.card (fixedBy Ω g) =
      ((stabilizer G α).subgroupOf (Subgroup.centralizer ({g} : Set G))).index := by
  rw [← stabilizer_centralizer_fixedBy hα,
    index_stabilizer_of_transitive (Subgroup.centralizer ({g} : Set G)) (⟨α, hα⟩ : fixedBy Ω g)]

/-- **Product cardinality formula for transitive centralizer actions on fixed points**:
when $C_G(g)$ acts pretransitively on $\Omega^g$ and $\alpha \in \Omega^g$,
$$|\Omega^g| \cdot |C_G(g) \cap G_\alpha| = |C_G(g)|.$$ -/
theorem natCard_fixedBy_mul_natCard_centralizer_inf_stabilizer {g : G} {α : Ω}
    (hα : α ∈ fixedBy Ω g)
    [IsPretransitive (Subgroup.centralizer ({g} : Set G)) (fixedBy Ω g)] :
    Nat.card (fixedBy Ω g) *
        Nat.card (Subgroup.centralizer ({g} : Set G) ⊓ stabilizer G α : Subgroup G) =
      Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  rw [natCard_fixedBy_eq_index_subgroupOf_centralizer hα]
  have hsub :
      Nat.card ((stabilizer G α).subgroupOf (Subgroup.centralizer ({g} : Set G))) =
        Nat.card (Subgroup.centralizer ({g} : Set G) ⊓ stabilizer G α : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← hsub, Subgroup.index_mul_card]

/-- **Division cardinality formula for transitive centralizer actions on fixed points**:
for finite $G$, when $C_G(g)$ acts pretransitively on $\Omega^g$ and $\alpha \in \Omega^g$,
$$|\Omega^g| = |C_G(g)| / |C_G(g) \cap G_\alpha|.$$ -/
theorem natCard_fixedBy_eq_div_centralizer_inf_stabilizer [Finite G] {g : G} {α : Ω}
    (hα : α ∈ fixedBy Ω g)
    [IsPretransitive (Subgroup.centralizer ({g} : Set G)) (fixedBy Ω g)] :
    Nat.card (fixedBy Ω g) =
      Nat.card (Subgroup.centralizer ({g} : Set G)) /
        Nat.card (Subgroup.centralizer ({g} : Set G) ⊓ stabilizer G α : Subgroup G) := by
  have hpos : 0 < Nat.card (Subgroup.centralizer ({g} : Set G) ⊓ stabilizer G α : Subgroup G) :=
    Nat.card_pos
  rw [← natCard_fixedBy_mul_natCard_centralizer_inf_stabilizer hα, Nat.mul_div_cancel _ hpos]

/-- Identification of the centralizer of $g$ inside $G_\alpha$ with $C_G(g) \cap G_\alpha$. -/
theorem natCard_centralizer_stabilizer_eq_natCard_inf {g : G} {α : Ω}
    (hα : α ∈ fixedBy Ω g) :
    Nat.card
        (Subgroup.centralizer ({(⟨g, mem_stabilizer_iff.mpr (mem_fixedBy.mp hα)⟩ :
          stabilizer G α)} : Set (stabilizer G α))) =
      Nat.card (Subgroup.centralizer ({g} : Set G) ⊓ stabilizer G α : Subgroup G) := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, ?_, x.val.property⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, ?_⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  · exact Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp x.property))
  · exact Subgroup.mem_centralizer_singleton_iff.mpr
      (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property.1))

end CentralizerFixedBy

end MulAction

/-! ### 3. Normal transitivity, novelty subgroups, and primitive socle reduction -/

section NoveltyAndReduction

namespace MulAction

/-- **Normal transitivity in primitive actions**: if $G$ acts preprimitively on $\Omega$ and
$N \trianglelefteq G$ is a normal subgroup not contained in a point stabilizer $G_\alpha$, then $N$
acts pretransitively on $\Omega$. -/
theorem isPretransitive_of_isPreprimitive_of_normal_not_le_stabilizer {G Ω : Type*} [Group G]
    [MulAction G Ω] [IsPreprimitive G Ω]
    {N : Subgroup G} [N.Normal] (α : Ω) (hN : ¬ N ≤ stabilizer G α) :
    IsPretransitive N Ω := by
  refine IsQuasiPreprimitive.isPretransitive_of_normal fun hfix ↦ hN ?_
  intro n hn
  rw [mem_stabilizer_iff]
  have hmem : α ∈ fixedPoints N Ω := hfix ▸ Set.mem_univ α
  exact hmem ⟨n, hn⟩

end MulAction

namespace Subgroup

/-- A maximal subgroup $M \le G$ is a **novelty subgroup** relative to a subgroup $N \le G$ if
$N \not\le M$ and $M \cap N$ (`M.subgroupOf N`) is not a maximal subgroup of $N$. -/
def IsNoveltySubgroup {G : Type*} [Group G] (N M : Subgroup G) : Prop :=
  IsCoatom M ∧ ¬ N ≤ M ∧ ¬ IsCoatom (M.subgroupOf N)

/-- Definitional equality unfolding `Subgroup.IsNoveltySubgroup`. -/
theorem isNoveltySubgroup_def {G : Type*} [Group G] (N M : Subgroup G) :
    IsNoveltySubgroup N M = (IsCoatom M ∧ ¬ N ≤ M ∧ ¬ IsCoatom (M.subgroupOf N)) := rfl

/-- Characterization of `Subgroup.IsNoveltySubgroup`. -/
@[simp, grind =]
theorem isNoveltySubgroup_iff {G : Type*} [Group G] {N M : Subgroup G} :
    IsNoveltySubgroup N M ↔ IsCoatom M ∧ ¬ N ≤ M ∧ ¬ IsCoatom (M.subgroupOf N) := Iff.rfl

/-- In any cyclic group $C$, every maximal subgroup $K \le C$ has prime index. -/
theorem prime_index_of_isCoatom_of_isCyclic {C : Type*} [Group C] [IsCyclic C]
    {K : Subgroup C} (hK : IsCoatom K) : K.index.Prime := by
  let _ : CommGroup C :=
    { mul_comm := IsCyclic.isMulCommutative.is_comm.comm }
  have hnorm : K.Normal := inferInstance
  have hsimple : IsSimpleGroup (C ⧸ K) := Group.isSimpleGroup_of_isCoatom hK
  rw [K.index_eq_card]
  exact IsSimpleGroup.prime_card

end Subgroup

namespace MulAction

/-- **Almost-simple primitive socle reduction**: let $G$ be a group acting preprimitively on a
nontrivial set $\Omega$ with almost-simple socle $N \trianglelefteq G$ (`N.IsAlmostSimpleSocle`).
If $\mathrm{Out}(N)$ is cyclic, $G$ has no novelty subgroups relative to $N$, and $|\Omega|$ is not
prime, then $N$ itself acts preprimitively on $\Omega$. -/
theorem isPreprimitive_socle_of_isAlmostSimpleSocle {G Ω : Type*} [Group G]
    [MulAction G Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    {N : Subgroup G} (hN : N.IsAlmostSimpleSocle) [IsCyclic (MulAut.OutAut N)]
    (hnoNov : ∀ M : Subgroup G, ¬ Subgroup.IsNoveltySubgroup N M)
    (hnotPrime : ¬ (Nat.card Ω).Prime) :
    IsPreprimitive N Ω := by
  have hNnorm : N.Normal := hN.normal
  obtain ⟨α⟩ : Nonempty Ω := inferInstance
  have hMmax : IsCoatom (stabilizer G α) :=
    IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G α
  have hNnotle : ¬ N ≤ stabilizer G α := by
    intro hNle
    have hcycQuot : IsCyclic (G ⧸ N) :=
      isCyclic_of_injective hN.quotientToOutAut hN.quotientToOutAut_injective
    let q := QuotientGroup.mk' N
    have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
    let K : Subgroup (G ⧸ N) := (stabilizer G α).map q
    have hK_comap : K.comap q = stabilizer G α := by
      rw [Subgroup.comap_map_eq_self]
      rwa [QuotientGroup.ker_mk']
    have hK_max : IsCoatom K := by
      refine ⟨fun htop ↦ hMmax.1 (by rw [← hK_comap, htop, Subgroup.comap_top]), fun L hlt ↦ ?_⟩
      have hMlt : stabilizer G α < L.comap q :=
        lt_of_le_of_ne (by rw [← hK_comap]; exact Subgroup.comap_mono hlt.le) fun heq ↦ hlt.ne <| by
          simpa [Subgroup.map_comap_eq_self_of_surjective hq_surj] using
            congrArg (Subgroup.map q) heq
      simpa [Subgroup.map_comap_eq_self_of_surjective hq_surj,
        Subgroup.map_top_of_surjective _ hq_surj] using congrArg (Subgroup.map q) (hMmax.2 _ hMlt)
    have hK_prime : K.index.Prime := Subgroup.prime_index_of_isCoatom_of_isCyclic hK_max
    have hidx_eq : (stabilizer G α).index = K.index := by
      rw [← hK_comap, Subgroup.index_comap_of_surjective K hq_surj]
    rw [index_stabilizer_of_transitive G α] at hidx_eq
    exact hnotPrime (hidx_eq ▸ hK_prime)
  have hNtrans : IsPretransitive N Ω :=
    isPretransitive_of_isPreprimitive_of_normal_not_le_stabilizer α hNnotle
  have hNmax : IsCoatom ((stabilizer G α).subgroupOf N) := by
    by_contra hnotMax
    exact hnoNov (stabilizer G α) ⟨hMmax, hNnotle, hnotMax⟩
  have hstab_eq : stabilizer N α = (stabilizer G α).subgroupOf N := rfl
  exact (isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer N α).mpr
    ⟨hNtrans, hstab_eq ▸ hNmax⟩

end MulAction

end NoveltyAndReduction

/-! ### 4. Schur–Zassenhaus complement and element conjugacy corollaries -/

section ComplementConjugacy

/-- The common order of all elements in a conjugacy class `c : ConjClasses G`. -/
noncomputable def ConjClasses.orderOf {G : Type*} [Group G] (c : ConjClasses G) : ℕ :=
  Quotient.lift _root_.orderOf
    (fun _ _ (h : IsConj _ _) ↦ by
      obtain ⟨u, rfl⟩ := isConj_iff.mp h
      exact ((MulAut.conj u).orderOf_eq _).symm) c

/-- Definitional equality unfolding `ConjClasses.orderOf`. -/
theorem ConjClasses.orderOf_def {G : Type*} [Group G] (c : ConjClasses G) :
    c.orderOf = Quotient.lift _root_.orderOf
      (fun _ _ (h : IsConj _ _) ↦ by
        obtain ⟨u, rfl⟩ := isConj_iff.mp h
        exact ((MulAut.conj u).orderOf_eq _).symm) c := rfl

/-- Evaluating `ConjClasses.orderOf` on `ConjClasses.mk g` returns `orderOf g`. -/
@[simp, grind =]
theorem ConjClasses.orderOf_mk {G : Type*} [Group G] (g : G) :
    (ConjClasses.mk g).orderOf = _root_.orderOf g := rfl

namespace Subgroup

section CardEqConjugacy

variable {G : Type*} [Group G] [Finite G] {N K M : Subgroup G}

private lemma isComplement'_of_card_eq_of_coprime (hNK : N.IsComplement' K)
    (hcop : (Nat.card N).Coprime (Nat.card K)) (hcard : Nat.card M = Nat.card K) :
    N.IsComplement' M := by
  have hdisj : Disjoint N M := by
    rw [disjoint_iff_inf_le]
    intro x ⟨hxN, hxM⟩
    have h1 : _root_.orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hxN
    have h2 : _root_.orderOf x ∣ Nat.card K := hcard ▸ Subgroup.orderOf_dvd_natCard M hxM
    have hord : _root_.orderOf x = 1 :=
      Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hord)
  have hmul : Nat.card N * Nat.card M = Nat.card G := by
    rw [hcard, ← Nat.card_prod]
    exact Nat.card_congr hNK.equiv.symm
  exact Subgroup.isComplement'_of_card_mul_and_disjoint hmul hdisj

private lemma isHallPiSubgroup_of_isComplement'_of_coprime (hNK : N.IsComplement' K)
    (hcop : (Nat.card N).Coprime (Nat.card K)) :
    K.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card K} := by
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun _ _ hdvd ↦ hdvd, fun p hp hdvdK hdvdIdx ↦ ?_⟩
  rw [hNK.index_eq_card] at hdvdIdx
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdIdx hdvdK)

/-- **Complement conjugacy by order (abelian normal subgroup)**: if $N \trianglelefteq G$ is
abelian with right complement $K$ of coprime order and $M \le G$ satisfies $|M| = |K|$, then
$M = K^x$ for some $x \in G$. -/
theorem IsComplement'.exists_conj_eq_of_card_eq_of_isMulCommutative [N.Normal]
    [IsMulCommutative N] (hNK : N.IsComplement' K)
    (hcop : (Nat.card N).Coprime (Nat.card K)) (hcard : Nat.card M = Nat.card K) :
    ∃ x : G, MulAut.conj x • K = M := by
  have hNM : N.IsComplement' M := isComplement'_of_card_eq_of_coprime hNK hcop hcard
  have hcopIdx : (Nat.card N).Coprime N.index := by
    rwa [hNK.symm.index_eq_card]
  obtain ⟨n, -, hn⟩ :=
    IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime hcopIdx hNK hNM
  exact ⟨n, hn⟩

/-- **Complement conjugacy by order (solvable ambient group)**: if $G$ is finite solvable,
$N \le G$ has right complement $K$ of coprime order, and $M \le G$ satisfies
$|M| = |K|$, then $M = K^x$ for some $x \in G$. -/
theorem IsComplement'.exists_conj_eq_of_card_eq_of_isSolvable [Group.IsSolvable G]
    (hNK : N.IsComplement' K) (hcop : (Nat.card N).Coprime (Nat.card K))
    (hcard : Nat.card M = Nat.card K) :
    ∃ x : G, MulAut.conj x • K = M := by
  have hNM : N.IsComplement' M := isComplement'_of_card_eq_of_coprime hNK hcop hcard
  have hK : K.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card K} :=
    isHallPiSubgroup_of_isComplement'_of_coprime hNK hcop
  have hM : M.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card K} := by
    have h := isHallPiSubgroup_of_isComplement'_of_coprime hNM (hcard.symm ▸ hcop)
    rwa [hcard] at h
  exact hK.exists_conj_eq hM

end CardEqConjugacy

section SchurZassenhausHelpers

private lemma map_mk'_conj_smul {G : Type*} [Group G] {M₀ K : Subgroup G} [M₀.Normal] (x : G) :
    (MulAut.conj x • K).map (QuotientGroup.mk' M₀) =
      MulAut.conj (QuotientGroup.mk' M₀ x) • (K.map (QuotientGroup.mk' M₀)) := by
  ext y
  rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨x⁻¹ * g * x, by simpa [MulAut.conj_apply] using
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hg, by simp⟩
  · rintro ⟨k, hk, hky⟩
    refine ⟨x * k * x⁻¹, by simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.conj_apply, mul_assoc] using hk, ?_⟩
    have h1 : (QuotientGroup.mk' M₀) (x * k * x⁻¹) =
        MulAut.conj (QuotientGroup.mk' M₀ x) ((QuotientGroup.mk' M₀) k) := by
      simp [MulAut.conj_apply]
    rw [h1, hky]
    simp [MulAut.smul_def, MulAut.conj_apply, mul_assoc]

private lemma isComplement'_conj_smul {G : Type*} [Group G] {N K : Subgroup G} [N.Normal]
    (hNK : N.IsComplement' K) (x : G) : N.IsComplement' (MulAut.conj x • K) := by
  rw [← Subgroup.isLocalComplement_top_iff, Subgroup.isLocalComplement_iff, ← disjoint_iff]
  have heq : MulAut.conj x • N = N := by ext g; simp
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro g ⟨hgN, hgK⟩
    have hgN' : (MulAut.conj x)⁻¹ g ∈ N :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (heq.symm ▸ hgN)
    have hgK' : (MulAut.conj x)⁻¹ g ∈ K := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hgK
    exact Subgroup.mem_bot.mpr ((MulAut.conj x)⁻¹.injective
      (by simpa using Subgroup.mem_bot.mp (hNK.disjoint.le_bot ⟨hgN', hgK'⟩)))
  · have hsup := congrArg ((MulAut.conj x) • ·) hNK.sup_eq_top
    rw [Subgroup.smul_sup, heq] at hsup
    simpa using hsup

private lemma isComplement'_map_quotient_left {G : Type*} [Group G] {N K M₀ : Subgroup G}
    [N.Normal] [M₀.Normal] (hNK : N.IsComplement' K) (hM₀N : M₀ ≤ N) :
    (N.map (QuotientGroup.mk' M₀)).IsComplement' (K.map (QuotientGroup.mk' M₀)) := by
  let q := QuotientGroup.mk' M₀
  have : (N.map q).Normal := Subgroup.Normal.map ‹_› q (QuotientGroup.mk'_surjective M₀)
  rw [← Subgroup.isLocalComplement_top_iff, Subgroup.isLocalComplement_iff, ← disjoint_iff,
    disjoint_iff_inf_le]
  refine ⟨?_, ?_⟩
  · rintro y ⟨hyN, hyK⟩
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hyN
    obtain ⟨k, hk, hqk⟩ := Subgroup.mem_map.mp hyK
    have hkN : k ∈ N := by
      have : k = n * (k⁻¹ * n)⁻¹ := by group
      exact this ▸ N.mul_mem hn (N.inv_mem (hM₀N (QuotientGroup.eq.mp hqk)))
    simp [← hqk, Subgroup.mem_bot.mp (hNK.disjoint.le_bot ⟨hkN, hk⟩)]
  · rw [← Subgroup.map_sup, hNK.sup_eq_top,
      Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective M₀)]

private lemma isComplement'_map_quotient_right {G : Type*} [Group G] {N K P₁ : Subgroup G}
    [N.Normal] [P₁.Normal] (hNK : N.IsComplement' K) (hP₁K : P₁ ≤ K) :
    (N.map (QuotientGroup.mk' P₁)).IsComplement' (K.map (QuotientGroup.mk' P₁)) := by
  let q := QuotientGroup.mk' P₁
  have : (N.map q).Normal := Subgroup.Normal.map ‹_› q (QuotientGroup.mk'_surjective P₁)
  rw [← Subgroup.isLocalComplement_top_iff, Subgroup.isLocalComplement_iff, ← disjoint_iff,
    disjoint_iff_inf_le]
  refine ⟨?_, ?_⟩
  · rintro y ⟨hyN, hyK⟩
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hyN
    obtain ⟨k, hk, hqk⟩ := Subgroup.mem_map.mp hyK
    have hnK : n ∈ K := by
      have : n = k * (k⁻¹ * n) := (mul_inv_cancel_left k n).symm
      exact this ▸ K.mul_mem hk (hP₁K (QuotientGroup.eq.mp hqk))
    simp [Subgroup.mem_bot.mp (hNK.disjoint.le_bot ⟨hn, hnK⟩)]
  · rw [← Subgroup.map_sup, hNK.sup_eq_top,
      Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective P₁)]

private lemma isSolvable_map_subgroup {G G' : Type*} [Group G] [Group G'] {N : Subgroup G}
    [Group.IsSolvable N] (f : G →* G') : Group.IsSolvable (N.map f) :=
  Group.isSolvable_of_surjective (f := (f.domRestrict N).codRestrict (N.map f)
    fun x ↦ Subgroup.mem_map_of_mem f x.property) fun ⟨_, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩

private lemma natCard_map_dvd {G G' : Type*} [Group G] [Group G'] (N : Subgroup G) (f : G →* G') :
    Nat.card (N.map f) ∣ Nat.card N :=
  Subgroup.card_dvd_of_surjective (f := (f.domRestrict N).codRestrict (N.map f)
    fun x ↦ Subgroup.mem_map_of_mem f x.property) fun ⟨_, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩

private lemma isMinimalNormal_isPGroup_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Nontrivial G] [Group.IsSolvable G] :
    ∃ (P : Subgroup G) (p : ℕ), P.Normal ∧ P ≠ ⊥ ∧ p.Prime ∧ IsPGroup p P := by
  obtain ⟨N, hNmin, -⟩ :=
    Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (K := (⊤ : Subgroup G)) top_ne_bot
  have hNnorm : N.Normal := hNmin.normal
  have hcomm : IsMulCommutative N := hNmin.isMulCommutative_of_isSolvable
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime ((N.one_lt_card_iff_ne_bot).mpr hNmin.ne_bot).ne'
  let P : Subgroup N :=
    { carrier := {x : N | ∃ k : ℕ, x ^ p ^ k = 1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
        exact ⟨ka + kb, by
          rw [Commute.mul_pow (mul_comm' a b), pow_add, pow_mul, ha, one_pow, one_mul,
            pow_mul', hb, one_pow]⟩
      inv_mem' := by rintro a ⟨ka, ha⟩; exact ⟨ka, by rw [inv_pow, ha, inv_one]⟩ }
  have hPchar : P.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_le]
    intro ϕ x hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by simpa [← map_pow] using congrArg ϕ.symm hk⟩
  have hPmap_norm : (P.map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  have hPne : P.map N.subtype ≠ ⊥ := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p (Nat.minFac_dvd _)
    intro hbot
    have hxP : x ∈ P := ⟨1, by rw [pow_one, ← hx, pow_orderOf_eq_one]⟩
    have hx1 : (x : G) = 1 := by
      have hmem : (x : G) ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_map_of_mem N.subtype hxP
      simpa using hmem
    have hx1' : x = 1 := Subtype.ext hx1
    rw [hx1', orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hPeq : P.map N.subtype = N :=
    (hNmin.eq_bot_or_eq_self hPmap_norm (Subgroup.map_subtype_le P)).resolve_left hPne
  refine ⟨N, p, hNnorm, hNmin.ne_bot, hp, fun x ↦ ?_⟩
  have hx : (x : G) ∈ P.map N.subtype := hPeq.symm ▸ x.property
  obtain ⟨y, hyP, hyx⟩ := Subgroup.mem_map.mp hx
  exact Subtype.ext hyx ▸ hyP

private noncomputable def complementQuotientEquiv {G : Type*} [Group G]
    {N H : Subgroup G} [N.Normal] (Pbar : Subgroup (G ⧸ N))
    (hHK : H.map (QuotientGroup.mk' N) = Pbar)
    [(N.subgroupOf H).Normal] : (H ⧸ N.subgroupOf H) ≃* Pbar := by
  let q := QuotientGroup.mk' N
  let f : H →* Pbar :=
    (q.domRestrict H).codRestrict Pbar fun x ↦ hHK ▸ Subgroup.mem_map_of_mem q x.property
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hxH, hxy⟩ := Subgroup.mem_map.mp (hHK.symm ▸ hy)
    exact ⟨⟨x, hxH⟩, Subtype.ext hxy⟩
  have hker : f.ker = N.subgroupOf H := by
    ext ⟨x, _⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)

private lemma sylow_step_of_isSolvable_right {G : Type*} [Group G] [Finite G]
    {N K M : Subgroup G} [N.Normal] [Group.IsSolvable K] (hNK : N.IsComplement' K)
    (hNM : N.IsComplement' M) (hcop : (Nat.card N).Coprime (Nat.card K)) (hKne : K ≠ ⊥) :
    ∃ (H P₁ : Subgroup G) (h : G), h ∈ H ∧ H.Normal ∧ N ≤ H ∧ P₁ ≠ ⊥ ∧
      (MulAut.conj h • K) ⊓ H = P₁ ∧ M ⊓ H = P₁ := by
  have hGN_solv : Group.IsSolvable (G ⧸ N) :=
    (MulEquiv.isSolvable_congr hNK.symm.QuotientMulEquiv).mpr inferInstance
  have hGN_nt : Nontrivial (G ⧸ N) := by
    rw [← Finite.one_lt_card_iff_nontrivial, Nat.card_congr hNK.symm.QuotientMulEquiv.toEquiv]
    exact (K.one_lt_card_iff_ne_bot).mpr hKne
  obtain ⟨Pbar, p, hPbar_norm, hPbar_ne, hp, hPbar_p⟩ :=
    isMinimalNormal_isPGroup_of_isSolvable (G := G ⧸ N)
  have : Fact p.Prime := ⟨hp⟩
  let q := QuotientGroup.mk' N
  let H : Subgroup G := Pbar.comap q
  have hH_norm : H.Normal := Subgroup.Normal.comap hPbar_norm q
  have hNH : N ≤ H := fun n hn ↦ by
    change q n ∈ Pbar
    have hq1 : q n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [hq1]
    exact Pbar.one_mem
  have hN_H_norm : (N.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  let K₁ : Subgroup H := (K ⊓ H).subgroupOf H
  let M₁ : Subgroup H := (M ⊓ H).subgroupOf H
  have hcK : (N.subgroupOf H).IsComplement' K₁ :=
    (hNK.isLocalComplement_inf hNH).isComplement'_subgroupOf
  have hcM : (N.subgroupOf H).IsComplement' M₁ :=
    (hNM.isLocalComplement_inf hNH).isComplement'_subgroupOf
  have hq_equiv := complementQuotientEquiv Pbar
    (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Pbar)
  have hK₁_equiv_Pbar : K₁ ≃* Pbar := hcK.symm.QuotientMulEquiv.symm.trans hq_equiv
  have hM₁_equiv_Pbar : M₁ ≃* Pbar := hcM.symm.QuotientMulEquiv.symm.trans hq_equiv
  have hp_not_dvd_N : ¬p ∣ Nat.card N := by
    obtain ⟨a, ha⟩ := hPbar_p.exists_card_eq
    have ha_pos : a ≠ 0 := by
      rintro rfl
      rw [pow_zero] at ha
      exact (Pbar.one_lt_card_iff_ne_bot.mpr hPbar_ne).ne' ha
    have hp_dvd_K : p ∣ Nat.card K := by
      have hd : Nat.card Pbar ∣ Nat.card (G ⧸ N) :=
        Subgroup.card_dvd_of_injective Pbar.subtype Pbar.subtype_injective
      rw [Nat.card_congr hNK.symm.QuotientMulEquiv.toEquiv] at hd
      exact (ha ▸ dvd_pow_self p ha_pos).trans hd
    exact fun hN ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hN hp_dvd_K)
  have hK₁_hall : K₁.IsHallPiSubgroup {p} := by
    rw [Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨isPiGroup_singleton_iff_isPGroup.mpr (hPbar_p.of_equiv hK₁_equiv_Pbar.symm),
      fun r _ hrp ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hrp, hcK.index_eq_card,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv]
    exact hp_not_dvd_N
  have hM₁_hall : M₁.IsHallPiSubgroup {p} := by
    rw [Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨isPiGroup_singleton_iff_isPGroup.mpr (hPbar_p.of_equiv hM₁_equiv_Pbar.symm),
      fun r _ hrp ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hrp, hcM.index_eq_card,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv]
    exact hp_not_dvd_N
  obtain ⟨S_K, hSK⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hK₁_hall
  obtain ⟨S_M, hSM⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hM₁_hall
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H S_K S_M
  have hsmul : MulAut.conj h • K₁ = M₁ := by
    have hcoe : ((h • S_K : Sylow p H) : Subgroup H) = S_M := congrArg (·.toSubgroup) hh
    change MulAut.conj h • (S_K : Subgroup H) = S_M at hcoe
    rwa [hSK, hSM] at hcoe
  have hmap_eq : (MulAut.conj (h : G) • K) ⊓ H = M ⊓ H := by
    have h1 : ((MulAut.conj (h : G) • K) ⊓ H).subgroupOf H = MulAut.conj h • K₁ := by
      have : (MulAut.conj (h : G) • K) ⊓ H = MulAut.conj (h : G) • (K ⊓ H) := by
        ext x
        simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
          MulAut.smul_def]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hH_norm.conj_mem' x hx2 h⟩,
          fun ⟨hx1, hx2⟩ ↦ ⟨hx1, by simpa [mul_assoc] using hH_norm.conj_mem _ hx2 h⟩⟩
      rw [this, Subgroup.conj_smul_subgroupOf inf_le_right h]
    have h2 := congrArg (Subgroup.map H.subtype) (h1.trans hsmul)
    rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_right,
      Subgroup.map_subgroupOf_eq_of_le inf_le_right] at h2
  have hP₁_ne : M ⊓ H ≠ ⊥ := by
    intro hbot
    have hcard1 : Nat.card M₁ = 1 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : M ⊓ H ≤ H)).toEquiv, hbot]
      simp
    exact (Pbar.one_lt_card_iff_ne_bot.mpr hPbar_ne).ne'
      ((Nat.card_congr hM₁_equiv_Pbar.symm.toEquiv).trans hcard1)
  exact ⟨H, M ⊓ H, h, h.property, hH_norm, hNH, hP₁_ne, hmap_eq, rfl⟩

private lemma le_normalizer_inf_of_normal {G : Type*} [Group G] {K H : Subgroup G}
    [hH : H.Normal] : K ≤ Subgroup.normalizer ((K ⊓ H : Subgroup G) : Set G) := by
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro y
  rw [Subgroup.mem_inf, Subgroup.mem_inf]
  refine ⟨fun ⟨hyK, hyH⟩ ↦
    ⟨K.mul_mem (K.mul_mem hk hyK) (K.inv_mem hk), hH.conj_mem y hyH k⟩, fun ⟨hyK, hyH⟩ ↦ ?_⟩
  have hy : y = k⁻¹ * (k * y * k⁻¹) * k := by group
  exact ⟨hy ▸ K.mul_mem (K.mul_mem (K.inv_mem hk) hyK) hk,
    hy ▸ hH.conj_mem' (k * y * k⁻¹) hyH k⟩

private lemma isLocalComplement_inf_right {G : Type*} [Group G] {N K NG : Subgroup G}
    (hNK : N.IsComplement' K) (hKNG : K ≤ NG) : (N ⊓ NG).IsLocalComplement K NG := by
  refine ⟨disjoint_iff.mp (hNK.disjoint.mono_left inf_le_left),
    le_antisymm (sup_le inf_le_right hKNG) fun x hx ↦ ?_⟩
  obtain ⟨⟨⟨n, hn⟩, ⟨k, hk⟩⟩, hnk, _⟩ := hNK.existsUnique x
  have hnk' : n * k = x := hnk
  have hnNG : n ∈ NG := by
    have : n = x * k⁻¹ := eq_mul_inv_iff_mul_eq.mpr hnk'
    rw [this]
    exact NG.mul_mem hx (NG.inv_mem (hKNG hk))
  rw [← hnk']
  exact (N ⊓ NG ⊔ K).mul_mem (Subgroup.mem_sup_left ⟨hn, hnNG⟩) (Subgroup.mem_sup_right hk)

end SchurZassenhausHelpers

section CardEqConjugacy

variable {G : Type*} [Group G] [Finite G] {N K M : Subgroup G}

private lemma exists_conj_eq_of_isSolvable_left_aux :
    ∀ (n : ℕ) {G : Type*} [Group G] [Finite G] {N K M : Subgroup G} [N.Normal]
      [Group.IsSolvable N], Nat.card G = n → N.IsComplement' K → N.IsComplement' M →
      (Nat.card N).Coprime (Nat.card K) → ∃ x : G, MulAut.conj x • K = M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ N K M _ _ hcard hNK hNM hcop
    by_cases hNbot : N = ⊥
    · subst hNbot
      have hKtop : K = ⊤ := by simpa using hNK.sup_eq_top
      have hMtop : M = ⊤ := by simpa using hNM.sup_eq_top
      exact ⟨1, by simp [hKtop, hMtop]⟩
    · have : Nontrivial N :=
        Finite.one_lt_card_iff_nontrivial.mp (N.one_lt_card_iff_ne_bot.mpr hNbot)
      let M₀ : Subgroup G := (⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆).map N.subtype
      have hM₀_char : (⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆).Characteristic :=
        Subgroup.commutator_characteristic ⊤ ⊤
      have hM₀_norm : M₀.Normal := ConjAct.normal_of_characteristic_of_normal
      have hM₀_lt_N : M₀ < N := by
        have hlt : ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆ < ⊤ :=
          Group.IsSolvable.commutator_lt_of_ne_bot (G := N) top_ne_bot
        refine lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ hlt.ne ?_
        have hcomap := congrArg (Subgroup.comap N.subtype) heq
        rw [Subgroup.comap_map_eq_self_of_injective N.subtype_injective _] at hcomap
        ext x
        simpa using congrArg (x ∈ ·) hcomap
      by_cases hM₀_bot : M₀ = ⊥
      · have hcomm_bot : ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆ = ⊥ := by
          simpa [M₀, Subgroup.map_eq_bot_iff, N.subtype_injective] using hM₀_bot
        have : IsMulCommutative N := by
          rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hcomm_bot
          exact .of_comm fun a b ↦
            (Subgroup.mem_centralizer_iff.mp (hcomm_bot trivial) b trivial).symm
        have hcopIdx : (Nat.card N).Coprime N.index := by rwa [hNK.symm.index_eq_card]
        obtain ⟨u, -, hu⟩ :=
          Subgroup.IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime hcopIdx hNK hNM
        exact ⟨u, hu⟩
      · have hM₀_le_N : M₀ ≤ N := hM₀_lt_N.le
        let q := QuotientGroup.mk' M₀
        have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective M₀
        have hlt_quot : Nat.card (G ⧸ M₀) < n := by
          rw [← hcard, ← M₀.card_mul_index, M₀.index_eq_card]
          exact lt_mul_of_one_lt_left Nat.card_pos (M₀.one_lt_card_iff_ne_bot.mpr hM₀_bot)
        have hN_q_norm : (N.map q).Normal := Subgroup.Normal.map ‹_› q hq_surj
        have hN_q_solv : Group.IsSolvable (N.map q) := isSolvable_map_subgroup q
        have hcop_q : (Nat.card (N.map q)).Coprime (Nat.card (K.map q)) :=
          (hcop.coprime_dvd_left (natCard_map_dvd N q)).coprime_dvd_right (natCard_map_dvd K q)
        obtain ⟨qx, hqx⟩ := ih (Nat.card (G ⧸ M₀)) hlt_quot rfl
          (isComplement'_map_quotient_left hNK hM₀_le_N)
          (isComplement'_map_quotient_left hNM hM₀_le_N) hcop_q
        obtain ⟨x, rfl⟩ := hq_surj qx
        let K' : Subgroup G := MulAut.conj x • K
        have hNK' : N.IsComplement' K' := isComplement'_conj_smul hNK x
        have hmap_eq : K'.map q = M.map q := by rw [map_mk'_conj_smul, hqx]
        have hle_H : K' ≤ M₀ ⊔ M := by
          intro k hk
          obtain ⟨m, hm, hmq⟩ := Subgroup.mem_map.mp (hmap_eq ▸ Subgroup.mem_map_of_mem q hk)
          have hkm : m⁻¹ * k ∈ M₀ := QuotientGroup.eq.mp hmq
          have : k = m * (m⁻¹ * k) := (mul_inv_cancel_left m k).symm
          exact this ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_right hm) (Subgroup.mem_sup_left hkm)
        let H : Subgroup G := M₀ ⊔ M
        have hM₀H : M₀ ≤ H := le_sup_left
        have hMH : M ≤ H := le_sup_right
        have hloc_M : M₀.IsLocalComplement M H :=
          ⟨disjoint_iff.mp (hNM.disjoint.mono_left hM₀_le_N), rfl⟩
        have hM₀_H_norm : (M₀.subgroupOf H).Normal := Subgroup.normal_subgroupOf
        have hcM : (M₀.subgroupOf H).IsComplement' (M.subgroupOf H) :=
          hloc_M.isComplement'_subgroupOf
        have hdisj_K' : Disjoint (M₀.subgroupOf H) (K'.subgroupOf H) := by
          rw [disjoint_iff_inf_le]
          rintro y ⟨hy1, hy2⟩
          exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp
            (hNK'.disjoint.le_bot ⟨hM₀_le_N hy1, hy2⟩)))
        have hcard_K' : Nat.card (K'.subgroupOf H) = Nat.card K :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle_H).toEquiv).trans
            (Nat.card_congr ((MulAut.conj x).subgroupMap K).symm.toEquiv)
        have hMeq : Nat.card M = Nat.card K :=
          mul_left_cancel₀ Nat.card_pos.ne' (hNM.card_mul_card.trans hNK.card_mul_card.symm)
        have hcard_M : Nat.card (M.subgroupOf H) = Nat.card K :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMH).toEquiv).trans hMeq
        have hcK' : (M₀.subgroupOf H).IsComplement' (K'.subgroupOf H) :=
          Subgroup.isComplement'_of_card_mul_and_disjoint
            (by rw [hcard_K', ← hcard_M]; exact hcM.card_mul_card) hdisj_K'
        have hlt_H : Nat.card H < n := by
          rw [← hcard, ← hNK.card_mul_card, ← hloc_M.card_mul_card, hMeq]
          have hM₀_lt_card : Nat.card M₀ < Nat.card N := by
            refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hM₀_le_N))
              fun hce ↦ hM₀_lt_N.ne ?_
            have htop : M₀.subgroupOf N = ⊤ := (Subgroup.card_eq_iff_eq_top _).mp
              ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM₀_le_N).toEquiv).trans hce)
            have hmap := congrArg (Subgroup.map N.subtype) htop
            rwa [Subgroup.map_subgroupOf_eq_of_le hM₀_le_N, Subgroup.map_top,
              Subgroup.range_subtype] at hmap
          exact Nat.mul_lt_mul_of_pos_right hM₀_lt_card Nat.card_pos
        have hM₀_solv : Group.IsSolvable (M₀.subgroupOf H) :=
          (MulEquiv.isSolvable_congr (Subgroup.subgroupOfEquivOfLe hM₀H)).mpr
            ((MulEquiv.isSolvable_congr (Subgroup.subgroupOfEquivOfLe hM₀_le_N)).mp inferInstance)
        have hcop_H : (Nat.card (M₀.subgroupOf H)).Coprime (Nat.card (K'.subgroupOf H)) := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM₀H).toEquiv, hcard_K']
          exact hcop.coprime_dvd_left (Subgroup.card_dvd_of_le hM₀_le_N)
        obtain ⟨y, hy⟩ := ih (Nat.card H) hlt_H rfl hcK' hcM hcop_H
        refine ⟨(y : G) * x, ?_⟩
        have hy' : (MulAut.conj (y : G) • K').subgroupOf H = M.subgroupOf H := by
          rw [← Subgroup.conj_smul_subgroupOf hle_H y]; exact hy
        have hmap := congrArg (Subgroup.map H.subtype) hy'
        rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le hle_H y),
          Subgroup.map_subgroupOf_eq_of_le hMH] at hmap
        simpa [K', mul_smul] using hmap

private lemma exists_conj_eq_of_isSolvable_right_aux :
    ∀ (n : ℕ) {G : Type*} [Group G] [Finite G] {N K M : Subgroup G} [N.Normal]
      [Group.IsSolvable K], Nat.card G = n → N.IsComplement' K → N.IsComplement' M →
      (Nat.card N).Coprime (Nat.card K) → ∃ x : G, MulAut.conj x • K = M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ N K M _ _ hcard hNK hNM hcop
    by_cases hKbot : K = ⊥
    · subst hKbot
      have hMcard1 : Nat.card M = 1 := by
        have h1 : Nat.card N * Nat.card M = Nat.card N * 1 := by
          simpa using hNM.card_mul_card.trans hNK.card_mul_card.symm
        exact mul_left_cancel₀ Nat.card_pos.ne' h1
      have hMbot : M = ⊥ := by
        by_contra hMne
        exact (M.one_lt_card_iff_ne_bot.mpr hMne).ne' hMcard1
      exact ⟨1, by simp [hMbot]⟩
    · obtain ⟨H, P₁, h, _, hH_norm, _, hP₁_ne, hK'H, hMH⟩ :=
        sylow_step_of_isSolvable_right hNK hNM hcop hKbot
      let K' : Subgroup G := MulAut.conj h • K
      have hNK' : N.IsComplement' K' := isComplement'_conj_smul hNK h
      have hK'_solv : Group.IsSolvable K' :=
        (MulEquiv.isSolvable_congr ((MulAut.conj h).subgroupMap K)).mp inferInstance
      have hK'P₁ : P₁ ≤ K' := hK'H ▸ inf_le_left
      have hMP₁ : P₁ ≤ M := hMH ▸ inf_le_left
      have hK'_norm_P₁ : K' ≤ Subgroup.normalizer (P₁ : Set G) :=
        hK'H ▸ le_normalizer_inf_of_normal
      have hM_norm_P₁ : M ≤ Subgroup.normalizer (P₁ : Set G) :=
        hMH ▸ le_normalizer_inf_of_normal
      let NG : Subgroup G := Subgroup.normalizer (P₁ : Set G)
      by_cases hNG_top : NG = ⊤
      · have hP₁_norm : P₁.Normal := Subgroup.normalizer_eq_top_iff.mp hNG_top
        let q := QuotientGroup.mk' P₁
        have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective P₁
        have hlt_quot : Nat.card (G ⧸ P₁) < n := by
          rw [← hcard, ← P₁.card_mul_index, P₁.index_eq_card]
          exact lt_mul_of_one_lt_left Nat.card_pos (P₁.one_lt_card_iff_ne_bot.mpr hP₁_ne)
        have hN_q_norm : (N.map q).Normal := Subgroup.Normal.map ‹_› q hq_surj
        have hK'_q_solv : Group.IsSolvable (K'.map q) := isSolvable_map_subgroup q
        have hcop_q : (Nat.card (N.map q)).Coprime (Nat.card (K'.map q)) := by
          have hK'card : Nat.card K' = Nat.card K :=
            Nat.card_congr ((MulAut.conj h).subgroupMap K).symm.toEquiv
          exact (hcop.coprime_dvd_left (natCard_map_dvd N q)).coprime_dvd_right
            (hK'card ▸ natCard_map_dvd K' q)
        obtain ⟨qg, hqg⟩ := ih (Nat.card (G ⧸ P₁)) hlt_quot rfl
          (isComplement'_map_quotient_right hNK' hK'P₁)
          (isComplement'_map_quotient_right hNM hMP₁) hcop_q
        obtain ⟨g, rfl⟩ := hq_surj qg
        have hmap_eq : (MulAut.conj g • K').map q = M.map q := by rw [map_mk'_conj_smul, hqg]
        have hP₁_le_conj : P₁ ≤ MulAut.conj g • K' := fun p hp ↦
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (hK'P₁ (by
            simpa [MulAut.conj_apply] using hP₁_norm.conj_mem' p hp g))
        have hEq : MulAut.conj g • K' = M := by
          have hsup := Subgroup.map_eq_map_iff.mp hmap_eq
          rwa [QuotientGroup.ker_mk', sup_of_le_left hP₁_le_conj,
            sup_of_le_left hMP₁] at hsup
        exact ⟨g * h, by simpa [K', mul_smul] using hEq⟩
      · have hlt_NG : Nat.card NG < n := by
          rw [← hcard]
          refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_injective
            NG.subtype NG.subtype_injective)) fun heq ↦
            hNG_top ((Subgroup.card_eq_iff_eq_top NG).mp heq)
        have hN_NG_norm : ((N ⊓ NG).subgroupOf NG).Normal := by
          have : (N ⊓ NG).subgroupOf NG = N.subgroupOf NG := by ext ⟨x, _⟩; simp
          rw [this]
          exact Subgroup.normal_subgroupOf
        have hcK' : ((N ⊓ NG).subgroupOf NG).IsComplement' (K'.subgroupOf NG) :=
          (isLocalComplement_inf_right hNK' hK'_norm_P₁).isComplement'_subgroupOf
        have hcM : ((N ⊓ NG).subgroupOf NG).IsComplement' (M.subgroupOf NG) :=
          (isLocalComplement_inf_right hNM hM_norm_P₁).isComplement'_subgroupOf
        have hK'_NG_solv : Group.IsSolvable (K'.subgroupOf NG) :=
          (MulEquiv.isSolvable_congr (Subgroup.subgroupOfEquivOfLe hK'_norm_P₁)).mpr hK'_solv
        have hcop_NG :
            (Nat.card ((N ⊓ NG).subgroupOf NG)).Coprime (Nat.card (K'.subgroupOf NG)) := by
          have hd1 : Nat.card ((N ⊓ NG).subgroupOf NG) ∣ Nat.card N := by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv]
            exact Subgroup.card_dvd_of_le inf_le_left
          have hK'eq : Nat.card (K'.subgroupOf NG) = Nat.card K :=
            (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK'_norm_P₁).toEquiv).trans
              (Nat.card_congr ((MulAut.conj h).subgroupMap K).symm.toEquiv)
          exact hK'eq ▸ hcop.coprime_dvd_left hd1
        obtain ⟨y, hy⟩ := ih (Nat.card NG) hlt_NG rfl hcK' hcM hcop_NG
        refine ⟨(y : G) * h, ?_⟩
        have hy' : (MulAut.conj (y : G) • K').subgroupOf NG = M.subgroupOf NG := by
          rw [← Subgroup.conj_smul_subgroupOf hK'_norm_P₁ y]; exact hy
        have hmap := congrArg (Subgroup.map NG.subtype) hy'
        rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le hK'_norm_P₁ y),
          Subgroup.map_subgroupOf_eq_of_le hM_norm_P₁] at hmap
        simpa [K', mul_smul] using hmap

/-- **Schur–Zassenhaus complement conjugacy (solvable normal subgroup)**: if $N \trianglelefteq G$
is solvable and $K, M$ are coprime right complements of $N$ in the finite group $G$, then
$M = K^x$ for some $x \in G$. -/
theorem IsComplement'.exists_conj_eq_of_isSolvable_left [N.Normal] [Group.IsSolvable N]
    (hNK : N.IsComplement' K) (hNM : N.IsComplement' M)
    (hcop : (Nat.card N).Coprime (Nat.card K)) :
    ∃ x : G, MulAut.conj x • K = M :=
  exists_conj_eq_of_isSolvable_left_aux (Nat.card G) rfl hNK hNM hcop

/-- **Schur–Zassenhaus complement conjugacy (solvable quotient)**: if $N \trianglelefteq G$ has
solvable right complement $K$ of coprime order in the finite group $G$, and $M$ is another right
complement of $N$, then $M = K^x$ for some $x \in G$. -/
theorem IsComplement'.exists_conj_eq_of_isSolvable_right [N.Normal] [Group.IsSolvable K]
    (hNK : N.IsComplement' K) (hNM : N.IsComplement' M)
    (hcop : (Nat.card N).Coprime (Nat.card K)) :
    ∃ x : G, MulAut.conj x • K = M :=
  exists_conj_eq_of_isSolvable_right_aux (Nat.card G) rfl hNK hNM hcop

/-- **General Schur–Zassenhaus complement conjugacy**: if $N \trianglelefteq G$ has coprime right
complements $K, M$ in the finite group $G$, then $M = K^x$ for some $x \in G$ (via Feit–Thompson
odd-order solvability of either $N$ or $K$). -/
@[megatheorem_corollary]
theorem IsComplement'.exists_conj_eq_of_coprime [N.Normal]
    (hNK : N.IsComplement' K) (hNM : N.IsComplement' M)
    (hcop : (Nat.card N).Coprime (Nat.card K)) :
    ∃ x : G, MulAut.conj x • K = M := by
  have hodd : Odd (Nat.card N) ∨ Odd (Nat.card K) := by
    by_contra! hev
    have h2 : 2 ∣ Nat.gcd (Nat.card N) (Nat.card K) :=
      Nat.dvd_gcd (even_iff_two_dvd.mp hev.1) (even_iff_two_dvd.mp hev.2)
    rw [hcop.gcd_eq_one] at h2; omega
  rcases hodd with hN_odd | hK_odd
  · have : Group.IsSolvable N := Group.isSolvable_of_odd_natCard hN_odd
    exact hNK.exists_conj_eq_of_isSolvable_left hNM hcop
  · have : Group.IsSolvable K := Group.isSolvable_of_odd_natCard hK_odd
    exact hNK.exists_conj_eq_of_isSolvable_right hNM hcop

/-- **General complement conjugacy by order**: if $N \trianglelefteq G$ has right complement $K$
of coprime order in the finite group $G$, and $M \le G$ satisfies $|M| = |K|$, then $M = K^x$ for
some $x \in G$. -/
@[megatheorem_corollary]
theorem IsComplement'.exists_conj_eq_of_card_eq [N.Normal]
    (hNK : N.IsComplement' K) (hcop : (Nat.card N).Coprime (Nat.card K))
    (hcard : Nat.card M = Nat.card K) :
    ∃ x : G, MulAut.conj x • K = M :=
  hNK.exists_conj_eq_of_coprime (isComplement'_of_card_eq_of_coprime hNK hcop hcard) hcop

end CardEqConjugacy

section ElementAndClassConjugacy

variable {G : Type*} [Group G] [Finite G] {N K : Subgroup G}

private lemma exists_mem_conj_of_orderOf_dvd_with [N.Normal] (hNK : N.IsComplement' K)
    (hcop : (Nat.card N).Coprime (Nat.card K)) {g : G} (hg : _root_.orderOf g ∣ Nat.card K)
    (hconj : ∀ {M : Subgroup G}, N ≤ M → (N.subgroupOf M).Normal →
      (N.subgroupOf M).IsComplement' ((K ⊓ M).subgroupOf M) →
      (N.subgroupOf M).IsComplement' ((Subgroup.zpowers g).subgroupOf M) →
      (Nat.card (N.subgroupOf M)).Coprime (Nat.card ((K ⊓ M).subgroupOf M)) →
      ∃ m : M, MulAut.conj m • ((K ⊓ M).subgroupOf M) = (Subgroup.zpowers g).subgroupOf M) :
    ∃ h : G, g ∈ MulAut.conj h • K := by
  let Z : Subgroup G := Subgroup.zpowers g
  let M : Subgroup G := N ⊔ Z
  have hNL : N ≤ M := le_sup_left
  have hZL : Z ≤ M := le_sup_right
  have hZcard : Nat.card Z = _root_.orderOf g := Nat.card_zpowers g
  have hdisjNZ : Disjoint N Z := by
    rw [disjoint_iff_inf_le]
    intro x ⟨hxN, hxZ⟩
    have h1 : _root_.orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hxN
    have h2 : _root_.orderOf x ∣ Nat.card K :=
      (Subgroup.orderOf_dvd_natCard Z hxZ).trans (hZcard ▸ hg)
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
      (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)))
  have hlocZ : N.IsLocalComplement Z M := ⟨disjoint_iff.mp hdisjNZ, rfl⟩
  have hlocK : N.IsLocalComplement K (⊤ : Subgroup G) :=
    ⟨disjoint_iff.mp hNK.disjoint, hNK.sup_eq_top⟩
  have hlocKM : N.IsLocalComplement (K ⊓ M) M := hlocK.restrict hNL le_top
  let N_M : Subgroup M := N.subgroupOf M
  have hNM_norm : N_M.Normal := Subgroup.normal_subgroupOf
  have hc₁ : N_M.IsComplement' ((K ⊓ M).subgroupOf M) := hlocKM.isComplement'_subgroupOf
  have hc₂ : N_M.IsComplement' (Z.subgroupOf M) := hlocZ.isComplement'_subgroupOf
  have hcop_NM : (Nat.card N_M).Coprime (Nat.card ((K ⊓ M).subgroupOf M)) := by
    have hcard_eq : Nat.card ((K ⊓ M).subgroupOf M) = Nat.card (Z.subgroupOf M) :=
      mul_left_cancel₀ Nat.card_pos.ne' (hc₁.card_mul_card.trans hc₂.card_mul_card.symm)
    rw [hcard_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNL).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZL).toEquiv, hZcard]
    exact hcop.coprime_dvd_right hg
  obtain ⟨m, hm⟩ := hconj hNL hNM_norm hc₁ hc₂ hcop_NM
  refine ⟨(m : G), ?_⟩
  have hm' : (MulAut.conj (m : G) • (K ⊓ M)).subgroupOf M = Z.subgroupOf M := by
    rw [← Subgroup.conj_smul_subgroupOf inf_le_right m]; exact hm
  have heq' : MulAut.conj (m : G) • (K ⊓ M) = Z := by
    have hmap := congrArg (Subgroup.map M.subtype) hm'
    rwa [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le inf_le_right m),
      Subgroup.map_subgroupOf_eq_of_le hZL] at hmap
  have hgZ : g ∈ MulAut.conj (m : G) • (K ⊓ M) := heq'.symm ▸ Subgroup.mem_zpowers g
  exact (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr inf_le_left) hgZ

/-- **Element conjugacy into a complement (abelian normal subgroup)**: if $N \trianglelefteq G$ is
abelian with right complement $K$ of coprime order and $g \in G$ has `orderOf g ∣ Nat.card K`, then
$g \in K^h$ for some $h \in G$. -/
theorem IsComplement'.exists_mem_conj_of_orderOf_dvd_of_isMulCommutative [N.Normal]
    [IsMulCommutative N] (hNK : N.IsComplement' K)
    (hcop : (Nat.card N).Coprime (Nat.card K)) {g : G} (hg : _root_.orderOf g ∣ Nat.card K) :
    ∃ h : G, g ∈ MulAut.conj h • K :=
  exists_mem_conj_of_orderOf_dvd_with hNK hcop hg fun {M} hNL _ hc₁ hc₂ hcop_NM ↦ by
    have hNM_equiv := Subgroup.subgroupOfEquivOfLe hNL
    have hNM_comm : IsMulCommutative (N.subgroupOf M) :=
      .of_comm fun a b ↦ hNM_equiv.injective (by simp [mul_comm' (hNM_equiv a) (hNM_equiv b)])
    have hcopIdx : (Nat.card (N.subgroupOf M)).Coprime (N.subgroupOf M).index := by
      rwa [hc₁.symm.index_eq_card]
    obtain ⟨m, -, hm⟩ :=
      IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime hcopIdx hc₁ hc₂
    exact ⟨m, hm⟩

/-- **Element conjugacy into a complement (solvable ambient group)**: if $G$ is finite solvable,
$N \le G$ has right complement $K$ of coprime order, and $g \in G$ has
`orderOf g ∣ Nat.card K`, then $g \in K^h$ for some $h \in G$. -/
theorem IsComplement'.exists_mem_conj_of_orderOf_dvd_of_isSolvable [Group.IsSolvable G]
    (hNK : N.IsComplement' K) (hcop : (Nat.card N).Coprime (Nat.card K)) {g : G}
    (hg : _root_.orderOf g ∣ Nat.card K) :
    ∃ h : G, g ∈ MulAut.conj h • K := by
  have hK : K.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card K} :=
    isHallPiSubgroup_of_isComplement'_of_coprime hNK hcop
  have hZpi : IsPiGroup {p : ℕ | p ∣ Nat.card K} (Subgroup.zpowers g) :=
    isPiGroup_iff_prime_dvd_card.mpr fun _ _ hdvd ↦
      (Nat.card_zpowers g ▸ hdvd).trans hg
  obtain ⟨h, hh⟩ := hK.exists_conj_le_of_isPiGroup hZpi
  refine ⟨h⁻¹, ?_⟩
  have hmem : MulAut.conj h g ∈ K :=
    hh (Subgroup.smul_mem_pointwise_smul g (MulAut.conj h) (Subgroup.zpowers g)
      (Subgroup.mem_zpowers g))
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv]
  exact hmem

/-- **General element conjugacy into a complement**: if $N \trianglelefteq G$ has right complement
$K$ of coprime order in the finite group $G$, and $g \in G$ has `orderOf g ∣ Nat.card K`, then
$g \in K^h$ for some $h \in G$. -/
@[megatheorem_corollary]
theorem IsComplement'.exists_mem_conj_of_orderOf_dvd [N.Normal]
    (hNK : N.IsComplement' K) (hcop : (Nat.card N).Coprime (Nat.card K)) {g : G}
    (hg : _root_.orderOf g ∣ Nat.card K) :
    ∃ h : G, g ∈ MulAut.conj h • K :=
  exists_mem_conj_of_orderOf_dvd_with hNK hcop hg fun _ _ hc₁ hc₂ hcop_NM ↦
    hc₁.exists_conj_eq_of_coprime hc₂ hcop_NM

private lemma natCard_conjClasses_orderOf_le_of_exists_mem_conj (K : Subgroup G) (d : ℕ)
    (hmem : ∀ g : G, _root_.orderOf g = d → ∃ h : G, g ∈ MulAut.conj h • K) :
    Nat.card {c : ConjClasses G // c.orderOf = d} ≤
      Nat.card {c : ConjClasses K // c.orderOf = d} := by
  let f : {c : ConjClasses K // c.orderOf = d} → {c : ConjClasses G // c.orderOf = d} :=
    fun c ↦ ⟨ConjClasses.map K.subtype c.val, by
      obtain ⟨k, hk⟩ := ConjClasses.exists_rep c.val
      have hord : _root_.orderOf k = d := by rw [← ConjClasses.orderOf_mk, hk, c.property]
      rw [← hk]
      change (ConjClasses.mk (k : G)).orderOf = d
      rw [ConjClasses.orderOf_mk, Subgroup.orderOf_coe, hord]⟩
  refine Nat.card_le_card_of_surjective f ?_
  rintro ⟨c, hc⟩
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  have hord : _root_.orderOf g = d := by simpa using hc
  obtain ⟨h, hh⟩ := hmem g hord
  have hk_mem : h⁻¹ * g * h ∈ K := by
    have h1 := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hh
    simpa [MulAut.smul_def, MulAut.conj_apply] using h1
  let k : K := ⟨h⁻¹ * g * h, hk_mem⟩
  have hk_conj : MulAut.conj h (k : G) = g := by simp [k, mul_assoc]
  have hconj : IsConj (k : G) g := isConj_iff.mpr ⟨h, by simpa [MulAut.conj_apply] using hk_conj⟩
  refine ⟨⟨ConjClasses.mk k, ?_⟩, Subtype.ext ?_⟩
  · rw [ConjClasses.orderOf_mk, ← Subgroup.orderOf_coe, ← (MulAut.conj h).orderOf_eq (k : G),
      hk_conj, hord]
  · change ConjClasses.mk (k : G) = ConjClasses.mk g
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr hconj

/-- **Conjugacy-class count bound (abelian normal subgroup)**: for $G = N \rtimes K$ with abelian
$N \trianglelefteq G$, $\gcd(|N|, |K|) = 1$, and $d \mid |K|$, the number of $G$-conjugacy classes
of elements of order $d$ is at most the number of $K$-conjugacy classes of elements of order $d$. -/
theorem IsComplement'.natCard_conjClasses_orderOf_le_of_isMulCommutative [N.Normal]
    [IsMulCommutative N] (hNK : N.IsComplement' K)
    (hcop : (Nat.card N).Coprime (Nat.card K)) {d : ℕ} (hd : d ∣ Nat.card K) :
    Nat.card {c : ConjClasses G // c.orderOf = d} ≤
      Nat.card {c : ConjClasses K // c.orderOf = d} :=
  natCard_conjClasses_orderOf_le_of_exists_mem_conj K d fun _ hg ↦
    hNK.exists_mem_conj_of_orderOf_dvd_of_isMulCommutative hcop (hg ▸ hd)

/-- **Conjugacy-class count bound (solvable ambient group)**: for finite solvable $G = N \rtimes K$
with $N \le G$, $\gcd(|N|, |K|) = 1$, and $d \mid |K|$, the number of $G$-conjugacy
classes of elements of order $d$ is at most the number of $K$-conjugacy classes of elements of
order $d$. -/
theorem IsComplement'.natCard_conjClasses_orderOf_le_of_isSolvable [Group.IsSolvable G]
    (hNK : N.IsComplement' K) (hcop : (Nat.card N).Coprime (Nat.card K))
    {d : ℕ} (hd : d ∣ Nat.card K) :
    Nat.card {c : ConjClasses G // c.orderOf = d} ≤
      Nat.card {c : ConjClasses K // c.orderOf = d} :=
  natCard_conjClasses_orderOf_le_of_exists_mem_conj K d fun _ hg ↦
    hNK.exists_mem_conj_of_orderOf_dvd_of_isSolvable hcop (hg ▸ hd)

/-- **General conjugacy-class count bound**: for a finite group $G = N \rtimes K$ with
$N \trianglelefteq G$, $\gcd(|N|, |K|) = 1$, and $d \mid |K|$, the number of $G$-conjugacy
classes of elements of order $d$ is at most the number of $K$-conjugacy classes of elements of
order $d$. -/
@[megatheorem_corollary]
theorem IsComplement'.natCard_conjClasses_orderOf_le [N.Normal]
    (hNK : N.IsComplement' K) (hcop : (Nat.card N).Coprime (Nat.card K))
    {d : ℕ} (hd : d ∣ Nat.card K) :
    Nat.card {c : ConjClasses G // c.orderOf = d} ≤
      Nat.card {c : ConjClasses K // c.orderOf = d} :=
  natCard_conjClasses_orderOf_le_of_exists_mem_conj K d fun _ hg ↦
    hNK.exists_mem_conj_of_orderOf_dvd hcop (hg ▸ hd)

end ElementAndClassConjugacy

end Subgroup

end ComplementConjugacy

/-! ### 5. Concrete nontrivial witnesses and sharpness counterexamples -/

section ConcreteWitnesses

/-- Concrete witness for `MulAction.natCard_fixedBy_mul_natCard_conjClass` and
`MulAction.isPretransitive_centralizer_fixedBy_iff` on $\mathrm{Sym}(3)$ acting on `Fin 3`:
for the transposition $(1\ 2)$ fixing $0$, $|\Omega^{(1\,2)}| = 1$,
$|(1\,2)^{\mathrm{Sym}(3)}| = 3$, $|(1\,2)^{\mathrm{Sym}(3)} \cap \mathrm{Stab}(0)| = 1$, and
$C_{\mathrm{Sym}(3)}((1\,2))$ acts transitively on the fixed-point set. -/
theorem perm_fin_three_fixedBy_swap_witness :
    let g : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    (0 : Fin 3) ∈ MulAction.fixedBy (Fin 3) g ∧
      Nat.card (MulAction.fixedBy (Fin 3) g) = 1 ∧
      Nat.card (MulAction.orbit (ConjAct (Equiv.Perm (Fin 3))) g) = 3 ∧
      Nat.card ((MulAction.orbit (ConjAct (Equiv.Perm (Fin 3))) g ∩
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) : Set (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3)))) = 1 ∧
      MulAction.IsPretransitive (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 3))))
        (MulAction.fixedBy (Fin 3) g) := by
  let g : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h0 : (0 : Fin 3) ∈ MulAction.fixedBy (Fin 3) g := by decide
  have hfix : MulAction.fixedBy (Fin 3) g = {(0 : Fin 3)} := by
    ext x
    fin_cases x <;> simp only [MulAction.mem_fixedBy, Set.mem_singleton_iff, g] <;> decide
  have hcard_fix : Nat.card (MulAction.fixedBy (Fin 3) g) = 1 := by
    rw [hfix, Nat.card_coe_set_eq, Set.ncard_singleton]
  have htrans : MulAction.IsPretransitive
      (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 3))))
      (MulAction.fixedBy (Fin 3) g) := by
    refine ⟨fun x y ↦ ⟨1, Subtype.ext ?_⟩⟩
    have hx : (x : Fin 3) = 0 := Set.mem_singleton_iff.mp (hfix ▸ x.property)
    have hy : (y : Fin 3) = 0 := Set.mem_singleton_iff.mp (hfix ▸ y.property)
    simp [hx, hy]
  have hcard_cent :
      Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 3)))) = 2 := by
    have hcent_eq :
        Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 3))) = Subgroup.zpowers g := by
      refine le_antisymm (fun x hx ↦ ?_)
        (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
      have hcomm : g * x = x * g := (Subgroup.mem_centralizer_singleton_iff.mp hx).symm
      have hx0 : x 0 = 0 := by
        have h0' : g (x 0) = x (g 0) := Equiv.Perm.congr_fun hcomm 0
        have hg0 : g 0 = 0 := by decide
        rw [hg0] at h0'
        exact Set.mem_singleton_iff.mp (hfix ▸ h0')
      have hx_cases : x = 1 ∨ x = g := by
        have hperm : ∀ σ : Equiv.Perm (Fin 3), σ 0 = 0 → σ = 1 ∨ σ = g := by decide
        exact hperm x hx0
      rcases hx_cases with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers g
    rw [hcent_eq, Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨1, 2, by decide, rfl⟩]
  have hcard_orb : Nat.card (MulAction.orbit (ConjAct (Equiv.Perm (Fin 3))) g) = 3 := by
    rw [ConjAct.orbit_eq_carrier_conjClasses, ConjClasses.card_carrier_mk]
    have hmul := (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 3)))).index_mul_card
    rw [hcard_cent, Nat.card_perm, Nat.card_fin] at hmul
    simp only [Nat.factorial] at hmul
    omega
  have hcard_inter :
      Nat.card ((MulAction.orbit (ConjAct (Equiv.Perm (Fin 3))) g ∩
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) : Set (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3)))) = 1 := by
    have hprod := MulAction.natCard_fixedBy_mul_natCard_conjClass (0 : Fin 3) g
    rw [hcard_fix, hcard_orb, Nat.card_fin] at hprod
    omega
  exact ⟨h0, hcard_fix, hcard_orb, hcard_inter, htrans⟩

/-- Concrete witness for `MulAction.isPreprimitive_socle_of_isAlmostSimpleSocle`:
$\mathrm{Sym}(5)$ acts primitively on `Fin 5` with almost-simple socle $A_5$, and $A_5$ itself acts
primitively on `Fin 5` (showing that `MulAction.stabilizer (Equiv.Perm (Fin 5)) 0` is not a
novelty subgroup relative to $A_5$). -/
theorem perm_fin_five_socle_primitive_witness :
    (alternatingGroup (Fin 5)).IsAlmostSimpleSocle ∧
      MulAction.IsPreprimitive (Equiv.Perm (Fin 5)) (Fin 5) ∧
      MulAction.IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) ∧
      ¬ Subgroup.IsNoveltySubgroup (alternatingGroup (Fin 5))
        (MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) := by
  have hA5prim : MulAction.IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) :=
    alternatingGroup.isPreprimitive_of_three_le_card (Fin 5) (by simp)
  refine ⟨Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five, inferInstance, hA5prim, ?_⟩
  rw [Subgroup.isNoveltySubgroup_iff]
  rintro ⟨-, -, hnotMax⟩
  exact hnotMax (MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive
    (alternatingGroup (Fin 5)) (0 : Fin 5))

/-- Sharpness counterexample for the non-prime-cardinality hypothesis `¬ (Nat.card Ω).Prime` in
`MulAction.isPreprimitive_socle_of_isAlmostSimpleSocle`: $\mathrm{Sym}(5)$ acts primitively on the
$2$-element coset space $\mathrm{Sym}(5) / A_5$ (of prime cardinality $2$), with almost-simple
socle $A_5$, yet $A_5$ acts trivially and hence fails to act primitively (or even transitively) on
$\mathrm{Sym}(5) / A_5$. -/
theorem perm_fin_five_quotient_alternating_sharpness_witness :
    let Ω := Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)
    Nontrivial Ω ∧
      Nat.card Ω = 2 ∧
      (Nat.card Ω).Prime ∧
      (alternatingGroup (Fin 5)).IsAlmostSimpleSocle ∧
      MulAction.IsPreprimitive (Equiv.Perm (Fin 5)) Ω ∧
      ¬ MulAction.IsPretransitive (alternatingGroup (Fin 5)) Ω ∧
      ¬ MulAction.IsPreprimitive (alternatingGroup (Fin 5)) Ω := by
  let Ω := Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)
  have hcard : Nat.card Ω = 2 := by
    rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two]
  have hnt : Nontrivial Ω := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hprime : (Nat.card Ω).Prime := hcard ▸ Nat.prime_two
  have hprim : MulAction.IsPreprimitive (Equiv.Perm (Fin 5)) Ω :=
    MulAction.IsPreprimitive.of_prime_card hprime
  have hnotTrans : ¬ MulAction.IsPretransitive (alternatingGroup (Fin 5)) Ω := by
    intro htr
    obtain ⟨⟨a, ha⟩, heq⟩ := htr.exists_smul_eq
      (QuotientGroup.mk (1 : Equiv.Perm (Fin 5)) : Ω)
      (QuotientGroup.mk (Equiv.swap 0 1) : Ω)
    have hq : (QuotientGroup.mk a : Ω) = QuotientGroup.mk (Equiv.swap 0 1) := by
      have h1 : (QuotientGroup.mk (a * 1) : Ω) = QuotientGroup.mk (Equiv.swap 0 1) := heq
      rwa [mul_one] at h1
    have hmem : a⁻¹ * Equiv.swap (0 : Fin 5) 1 ∈ alternatingGroup (Fin 5) :=
      QuotientGroup.eq.mp hq
    have hsw : Equiv.swap (0 : Fin 5) 1 ∈ alternatingGroup (Fin 5) := by
      have hmul := (alternatingGroup (Fin 5)).mul_mem ha hmem
      rwa [mul_inv_cancel_left] at hmul
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 5) 1) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp hsw
    revert hsign
    decide
  exact ⟨hnt, hcard, hprime, Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five,
    hprim, hnotTrans, fun h ↦ hnotTrans h.toIsPretransitive⟩

/-- Concrete positive witness for `Subgroup.IsNoveltySubgroup`: in $\mathrm{Sym}(4)$ with
$N = \langle \mathrm{finRotate}(4) \rangle \cong C_4$ and $M = \mathrm{Stab}(0)$, $M$ is maximal
in $\mathrm{Sym}(4)$ with $N \not\le M$, while $M \cap N = \bot$ is not maximal in $N$ because
$\bot < \langle \mathrm{finRotate}(4)^2 \rangle < N$. -/
theorem isNoveltySubgroup_zpowers_finRotate_four_stabilizer :
    Subgroup.IsNoveltySubgroup (Subgroup.zpowers (finRotate 4))
      (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)) := by
  let N : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (finRotate 4)
  let M : Subgroup (Equiv.Perm (Fin 4)) := MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)
  have hMmax : IsCoatom M :=
    MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (Equiv.Perm (Fin 4)) (0 : Fin 4)
  have hNnotle : ¬ N ≤ M := by
    intro hle
    have hfix : finRotate 4 0 = 0 := hle (Subgroup.mem_zpowers (finRotate 4))
    revert hfix; decide
  have hMN_bot : M.subgroupOf N = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨g, hg⟩ hgM
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hfix : (finRotate 4 ^ k) 0 = 0 := hgM
    have hmod : (finRotate 4 ^ k) = finRotate 4 ^ (k % 4) := by
      have hk : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
      conv_lhs => rw [hk, zpow_add, zpow_mul]
      have h4 : finRotate 4 ^ (4 : ℤ) = 1 := by decide
      rw [h4, one_zpow, one_mul]
    change finRotate 4 ^ k = 1
    rw [hmod] at hfix ⊢
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr
    · rw [hr, zpow_zero]
    · rw [hr] at hfix; exact absurd hfix (by decide)
    · rw [hr] at hfix; exact absurd hfix (by decide)
    · rw [hr] at hfix; exact absurd hfix (by decide)
  have hnotMax : ¬ IsCoatom (M.subgroupOf N) := by
    rw [hMN_bot]
    intro hbot
    let g2 : N := ⟨finRotate 4 ^ 2, pow_mem (Subgroup.mem_zpowers _) 2⟩
    let L : Subgroup N := Subgroup.zpowers g2
    have hLgt : ⊥ < L := by
      rw [bot_lt_iff_ne_bot, Subgroup.zpowers_ne_bot]
      intro h1
      have hv : (finRotate 4 ^ 2 : Equiv.Perm (Fin 4)) = 1 := congrArg Subtype.val h1
      revert hv; decide
    have hLtop : L = ⊤ := hbot.2 L hLgt
    have hmem : (⟨finRotate 4, Subgroup.mem_zpowers _⟩ : N) ∈ L :=
      hLtop.symm ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hv : (finRotate 4 ^ 2) ^ k = finRotate 4 := congrArg Subtype.val hk
    have hsq : (finRotate 4 ^ 2 : Equiv.Perm (Fin 4)) ^ (2 : ℤ) = 1 := by decide
    have hmod : (finRotate 4 ^ 2 : Equiv.Perm (Fin 4)) ^ k =
        (finRotate 4 ^ 2) ^ (k % 2) := by
      have hk2 : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      conv_lhs => rw [hk2, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    rw [hmod] at hv
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
    · rw [h0, zpow_zero] at hv; revert hv; decide
    · rw [h1, zpow_one] at hv; revert hv; decide
  exact ⟨hMmax, hNnotle, hnotMax⟩

/-- Concrete witness for the Schur–Zassenhaus complement and element conjugacy corollaries on
$\mathrm{Sym}(3) = A_3 \rtimes \langle (0\ 1) \rangle$:
$A_3$ is abelian normal of order $3$, $K = \langle (0\ 1) \rangle$ is a complement of coprime order
$2$, every subgroup of order $2$ (such as $\langle (1\ 2) \rangle$) is conjugate to $K$, every
element of order $2$ lies in a conjugate of $K$, and the conjugacy-class count bound at order $2$
holds (`1 ≤ 1`). -/
theorem perm_fin_three_complement_conjugacy_witness :
    let N := alternatingGroup (Fin 3)
    let K := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let M := Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
    N.Normal ∧ IsMulCommutative N ∧ N.IsComplement' K ∧
      (Nat.card N).Coprime (Nat.card K) ∧
      Nat.card M = Nat.card K ∧
      (∃ x : Equiv.Perm (Fin 3), MulAut.conj x • K = M) ∧
      (∃ h : Equiv.Perm (Fin 3), Equiv.swap (0 : Fin 3) 2 ∈ MulAut.conj h • K) ∧
      Nat.card {c : ConjClasses (Equiv.Perm (Fin 3)) // c.orderOf = 2} ≤
        Nat.card {c : ConjClasses K // c.orderOf = 2} := by
  let N := alternatingGroup (Fin 3)
  let K := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let M := Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
  have hcommN : IsMulCommutative N := alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have hcardN : Nat.card N = 3 := by rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hcardK : Nat.card K = 2 := by
    rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
  have hcardM : Nat.card M = 2 := by
    rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨1, 2, by decide, rfl⟩]
  have hcop : (Nat.card N).Coprime (Nat.card K) := by rw [hcardN, hcardK]; decide
  have hdisj : Disjoint N K := by
    rw [disjoint_iff_inf_le]; intro x ⟨hxN, hxK⟩
    have h1 : orderOf x ∣ 3 := by
      have hd := Subgroup.orderOf_dvd_natCard N hxN
      rwa [hcardN] at hd
    have h2 : orderOf x ∣ 2 := by
      have hd := Subgroup.orderOf_dvd_natCard K hxK
      rwa [hcardK] at hd
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
      (Nat.dvd_one.mp ((by decide : Nat.Coprime 3 2).gcd_eq_one ▸ Nat.dvd_gcd h1 h2)))
  have hcomp : N.IsComplement' K :=
    Subgroup.isComplement'_of_card_mul_and_disjoint
      (by rw [hcardN, hcardK, Nat.card_perm, Nat.card_fin]; decide) hdisj
  have hord02 : orderOf (Equiv.swap (0 : Fin 3) 2) = 2 :=
    Equiv.Perm.IsSwap.orderOf ⟨0, 2, by decide, rfl⟩
  exact ⟨inferInstance, hcommN, hcomp, hcop, hcardM.trans hcardK.symm,
    hcomp.exists_conj_eq_of_card_eq_of_isMulCommutative hcop (hcardM.trans hcardK.symm),
    hcomp.exists_mem_conj_of_orderOf_dvd_of_isMulCommutative hcop (by rw [hord02, hcardK]),
    hcomp.natCard_conjClasses_orderOf_le_of_isMulCommutative hcop (by rw [hcardK])⟩

end ConcreteWitnesses
