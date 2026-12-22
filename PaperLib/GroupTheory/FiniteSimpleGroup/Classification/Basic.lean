module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Suzuki
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeA.SplitTitsSystem
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeB.Two
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeC

import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Elementary
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.LieTypeFinite
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Mathieu.Eleven

/-!
# Classification Predicates and Unconditional Cases on `TauCeti.CFSGIndex`

Foundations (under standard Lean axioms) for
`PaperLib.GroupTheory.FiniteSimpleGroup.Classification`:

1. **Derived central quotients and classification predicates (`TauCeti.DerivedCentralQuotient`,
   `TauCeti.CarrierSimplicityStatement`, `TauCeti.BidirectionalClassificationStatement`,
   `TauCeti.OrderRefinedClassificationStatement`)**: any cyclic derived central quotient
   $[G, G] / Z([G, G])$ is a subsingleton, so any simple derived central quotient is automatically
   nonabelian simple; carrier simplicity, bidirectional classification, and order-refined
   classification extend `TauCeti.ClassificationStatement`.
2. **Unconditional finiteness, simplicity, classical equivalences, and universe transfer**:
   prime-order cyclic simplicity of `(CFSGIndex.cyclic p hp).Group`, nonabelian simplicity of
   `(CFSGIndex.alternating n hn).Group` ($n \ge 5$), unconditional finiteness of `d.FixedPoints`
   and `d.Group` for every `d : ValidLieTypeIndex`, nonabelian simplicity and classical
   isomorphisms on valid $A_r(q) \simeq \mathrm{PSL}_{r+1}(\mathbb{F}_q)$,
   $B_2(q) \simeq \mathrm{PSp}_4(\mathbb{F}_q)$,
   $C_r(q) \simeq \mathrm{PSp}_{2r}(\mathbb{F}_q)$, and
   ${}^2 B_2(2^{2m+1}) \simeq \mathrm{Sz}(2^{2m+1})$, nonabelian simplicity of
   `SporadicName.M11.Group`, and universe-transfer equivalences.

## Main declarations

- `TauCeti.DerivedCentralQuotient.instSubsingletonOfIsCyclic`,
  `TauCeti.DerivedCentralQuotient.not_isPrimeCyclicSimple`,
  `TauCeti.DerivedCentralQuotient.instIsNonabelianSimple`.
- `TauCeti.CarrierSimplicityStatement`, `TauCeti.BidirectionalClassificationStatement`,
  `TauCeti.OrderRefinedClassificationStatement`, `TauCeti.classificationStatement_iff_of_universe`,
  `TauCeti.BidirectionalClassificationStatement.of_universe`,
  `TauCeti.bidirectionalClassificationStatement_iff_of_universe`,
  `TauCeti.OrderRefinedClassificationStatement.of_universe`,
  `TauCeti.orderRefinedClassificationStatement_iff_of_universe`.
- `TauCeti.CFSGIndex.isPrimeCyclicSimple_cyclic`,
  `TauCeti.CFSGIndex.not_isNonabelianSimple_cyclic`,
  `TauCeti.CFSGIndex.instIsNonabelianSimpleAlternating`, `TauCeti.CFSGIndex.instFiniteLie`,
  `TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA`,
  `TauCeti.ValidLieTypeIndex.isNonabelianSimple_A`,
  `TauCeti.ValidLieTypeIndex.projectiveSymplecticEquivGroupBTwo`,
  `TauCeti.ValidLieTypeIndex.isNonabelianSimple_B_two`,
  `TauCeti.ValidLieTypeIndex.projectiveSymplecticEquivGroupC`,
  `TauCeti.ValidLieTypeIndex.isNonabelianSimple_C`,
  `TauCeti.ValidLieTypeIndex.suzukiGroupEquivGroupSuzuki`,
  `TauCeti.ValidLieTypeIndex.isNonabelianSimple_suzuki`,
  `TauCeti.SporadicName.instIsNonabelianSimpleGroupM11`,
  `TauCeti.CFSGIndex.instIsNonabelianSimpleSporadicM11`.
-/

@[expose] public section

open scoped commutatorElement

/-! ### Derived central quotients and classification statement predicates -/

namespace TauCeti

namespace DerivedCentralQuotient

section General

variable {G : Type*} [Group G]

/-- Any cyclic derived central quotient $[G, G] / Z([G, G])$ is a subsingleton, since cyclicity of
$K / Z(K)$ forces commutativity of $K = [G, G]$. -/
instance instSubsingletonOfIsCyclic [IsCyclic (DerivedCentralQuotient G)] :
    Subsingleton (DerivedCentralQuotient G) :=
  subsingleton_iff.mpr (isMulCommutative_of_isCyclic_quotient_center_self ↥(commutator G))

/-- No derived central quotient $[G, G] / Z([G, G])$ is a prime-order cyclic simple group. -/
theorem not_isPrimeCyclicSimple : ¬ _root_.Group.IsPrimeCyclicSimple (DerivedCentralQuotient G) :=
  fun h ↦ by
    have : IsCyclic (DerivedCentralQuotient G) := h.isCyclic
    exact @not_subsingleton (DerivedCentralQuotient G) h.isSimpleGroup.toNontrivial inferInstance

/-- Whenever the derived central quotient $[G, G] / Z([G, G])$ is a simple group, it is
automatically a nonabelian simple group. -/
instance instIsNonabelianSimple [IsSimpleGroup (DerivedCentralQuotient G)] :
    _root_.Group.IsNonabelianSimple (DerivedCentralQuotient G) :=
  (IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple
    (DerivedCentralQuotient G)).resolve_left not_isPrimeCyclicSimple

end General

end DerivedCentralQuotient

section ClassificationPredicates

universe u v

/-- **Carrier simplicity property**: every carrier `i.Group` indexed by `TauCeti.CFSGIndex` is a
finite simple group, and is nonabelian simple if and only if `i` does not belong to the
prime-order cyclic family. -/
def CarrierSimplicityStatement : Prop :=
  ∀ i : CFSGIndex, Finite i.Group ∧ IsSimpleGroup i.Group ∧
    (_root_.Group.IsNonabelianSimple i.Group ↔ ¬ i.IsCyclicFamily)

/-- Definitional equality unfolding `TauCeti.CarrierSimplicityStatement`. -/
theorem carrierSimplicityStatement_def :
    CarrierSimplicityStatement =
      ∀ i : CFSGIndex, Finite i.Group ∧ IsSimpleGroup i.Group ∧
        (_root_.Group.IsNonabelianSimple i.Group ↔ ¬ i.IsCyclicFamily) := rfl

/-- Characterization unfolding `TauCeti.CarrierSimplicityStatement`. -/
@[grind =]
theorem carrierSimplicityStatement_iff :
    CarrierSimplicityStatement ↔
      ∀ i : CFSGIndex, Finite i.Group ∧ IsSimpleGroup i.Group ∧
        (_root_.Group.IsNonabelianSimple i.Group ↔ ¬ i.IsCyclicFamily) := Iff.rfl

/-- Extract finiteness of `i.Group` from `CarrierSimplicityStatement`. -/
theorem CarrierSimplicityStatement.finite (h : CarrierSimplicityStatement) (i : CFSGIndex) :
    Finite i.Group := (h i).1

/-- Extract simplicity of `i.Group` from `CarrierSimplicityStatement`. -/
theorem CarrierSimplicityStatement.isSimpleGroup (h : CarrierSimplicityStatement)
    (i : CFSGIndex) : IsSimpleGroup i.Group := (h i).2.1

/-- Extract the nonabelian simplicity characterization from `CarrierSimplicityStatement`. -/
theorem CarrierSimplicityStatement.isNonabelianSimple_iff_not_isCyclicFamily
    (h : CarrierSimplicityStatement) (i : CFSGIndex) :
    _root_.Group.IsNonabelianSimple i.Group ↔ ¬ i.IsCyclicFamily := (h i).2.2

/-- **Bidirectional classification property** in group universe `u`: every finite simple group in
`Type u` is isomorphic to some listed carrier `i.Group`, and every listed carrier satisfies
`CarrierSimplicityStatement`. -/
def BidirectionalClassificationStatement : Prop :=
  ClassificationStatement.{u} ∧ CarrierSimplicityStatement

/-- Definitional equality unfolding `TauCeti.BidirectionalClassificationStatement`. -/
theorem bidirectionalClassificationStatement_def :
    BidirectionalClassificationStatement.{u} =
      (ClassificationStatement.{u} ∧ CarrierSimplicityStatement) := rfl

/-- Characterization unfolding `TauCeti.BidirectionalClassificationStatement`. -/
@[grind =]
theorem bidirectionalClassificationStatement_iff :
    BidirectionalClassificationStatement.{u} ↔
      ClassificationStatement.{u} ∧ CarrierSimplicityStatement := Iff.rfl

/-- Extract `ClassificationStatement.{u}` from `BidirectionalClassificationStatement.{u}`. -/
theorem BidirectionalClassificationStatement.classificationStatement
    (h : BidirectionalClassificationStatement.{u}) : ClassificationStatement.{u} := h.1

/-- Extract `CarrierSimplicityStatement` from `BidirectionalClassificationStatement.{u}`. -/
theorem BidirectionalClassificationStatement.carrierSimplicityStatement
    (h : BidirectionalClassificationStatement.{u}) : CarrierSimplicityStatement := h.2

/-- **Order-refined bidirectional classification property** in group universe `u`: the
bidirectional classification property together with the exact cardinality identity
`Nat.card i.Group = i.expectedOrder` for every `i : CFSGIndex`. -/
def OrderRefinedClassificationStatement : Prop :=
  BidirectionalClassificationStatement.{u} ∧ ∀ i : CFSGIndex, Nat.card i.Group = i.expectedOrder

/-- Definitional equality unfolding `TauCeti.OrderRefinedClassificationStatement`. -/
theorem orderRefinedClassificationStatement_def :
    OrderRefinedClassificationStatement.{u} =
      (BidirectionalClassificationStatement.{u} ∧
        ∀ i : CFSGIndex, Nat.card i.Group = i.expectedOrder) := rfl

/-- Characterization unfolding `TauCeti.OrderRefinedClassificationStatement`. -/
@[grind =]
theorem orderRefinedClassificationStatement_iff :
    OrderRefinedClassificationStatement.{u} ↔
      BidirectionalClassificationStatement.{u} ∧
        ∀ i : CFSGIndex, Nat.card i.Group = i.expectedOrder := Iff.rfl

/-- Extract `BidirectionalClassificationStatement.{u}` from
`OrderRefinedClassificationStatement.{u}`. -/
theorem OrderRefinedClassificationStatement.bidirectionalClassificationStatement
    (h : OrderRefinedClassificationStatement.{u}) :
    BidirectionalClassificationStatement.{u} := h.1

/-- Extract `Nat.card i.Group = i.expectedOrder` from
`OrderRefinedClassificationStatement.{u}`. -/
theorem OrderRefinedClassificationStatement.natCard_group_eq_expectedOrder
    (h : OrderRefinedClassificationStatement.{u}) (i : CFSGIndex) :
    Nat.card i.Group = i.expectedOrder := h.2 i

/-- If a simple carrier `i.Group` satisfies `Nat.card i.Group = i.expectedOrder`, then it is
nonabelian simple automatically whenever `¬ i.IsCyclicFamily` (since non-cyclic expected orders
are composite). -/
theorem OrderRefinedClassificationStatement.isNonabelianSimple_iff_not_isCyclicFamily
    {i : CFSGIndex} [IsSimpleGroup i.Group] (hcard : Nat.card i.Group = i.expectedOrder) :
    _root_.Group.IsNonabelianSimple i.Group ↔ ¬ i.IsCyclicFamily := by
  refine ⟨fun h hc ↦ ?_, fun hnc ↦ ?_⟩
  · cases i with
    | cyclic p _ =>
      exact h.not_isMulCommutative (inferInstanceAs (IsMulCommutative (Multiplicative (ZMod p))))
    | alternating _ _ | lie _ | sporadic _ => exact hc
  · refine (IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple i.Group).resolve_left
      fun hcyc ↦ ?_
    exact i.not_prime_expectedOrder_of_not_isCyclicFamily hnc (hcard ▸ hcyc.prime_natCard)

/-! ### Unconditional finiteness, simplicity, classical equivalences, and universe transfer -/

/-- Equivalence between `ClassificationStatement` in any two universes `u` and `v`. -/
theorem classificationStatement_iff_of_universe :
    ClassificationStatement.{u} ↔ ClassificationStatement.{v} :=
  ⟨ClassificationStatement.of_universe, ClassificationStatement.of_universe⟩

/-- **Universe transfer for `BidirectionalClassificationStatement`**: if the bidirectional
classification property holds in universe `v`, it holds in universe `u`. -/
theorem BidirectionalClassificationStatement.of_universe
    (h : BidirectionalClassificationStatement.{v}) :
    BidirectionalClassificationStatement.{u} :=
  ⟨ClassificationStatement.of_universe h.1, h.2⟩

/-- `BidirectionalClassificationStatement` is equivalent across any two group universes. -/
theorem bidirectionalClassificationStatement_iff_of_universe :
    BidirectionalClassificationStatement.{u} ↔ BidirectionalClassificationStatement.{v} :=
  ⟨BidirectionalClassificationStatement.of_universe,
    BidirectionalClassificationStatement.of_universe⟩

/-- **Universe transfer for `OrderRefinedClassificationStatement`**: if the order-refined
classification property holds in universe `v`, it holds in universe `u`. -/
theorem OrderRefinedClassificationStatement.of_universe
    (h : OrderRefinedClassificationStatement.{v}) :
    OrderRefinedClassificationStatement.{u} :=
  ⟨BidirectionalClassificationStatement.of_universe h.1, h.2⟩

/-- `OrderRefinedClassificationStatement` is equivalent across any two group universes. -/
theorem orderRefinedClassificationStatement_iff_of_universe :
    OrderRefinedClassificationStatement.{u} ↔ OrderRefinedClassificationStatement.{v} :=
  ⟨OrderRefinedClassificationStatement.of_universe,
    OrderRefinedClassificationStatement.of_universe⟩

end ClassificationPredicates

namespace CFSGIndex

/-- Every prime-order cyclic carrier `(CFSGIndex.cyclic p hp).Group` is unconditionally a
prime-order cyclic simple group. -/
theorem isPrimeCyclicSimple_cyclic (p : ℕ) (hp : p.Prime) :
    _root_.Group.IsPrimeCyclicSimple (cyclic p hp).Group :=
  ⟨p, hp, ⟨MulEquiv.refl (Multiplicative (ZMod p))⟩⟩

/-- No prime-order cyclic carrier `(CFSGIndex.cyclic p hp).Group` is nonabelian simple. -/
theorem not_isNonabelianSimple_cyclic (p : ℕ) (hp : p.Prime) :
    ¬ _root_.Group.IsNonabelianSimple (cyclic p hp).Group :=
  fun h ↦ _root_.Group.not_isPrimeCyclicSimple_and_isNonabelianSimple (cyclic p hp).Group
    ⟨isPrimeCyclicSimple_cyclic p hp, h⟩

/-- Every alternating carrier `(CFSGIndex.alternating n hn).Group` ($5 \le n$) is unconditionally
finite. -/
instance instFiniteAlternating (n : ℕ) (hn : 5 ≤ n) : Finite (alternating n hn).Group :=
  inferInstanceAs (Finite (alternatingGroup (Fin n)))

/-- Every alternating carrier `(CFSGIndex.alternating n hn).Group` ($5 \le n$) is unconditionally
a nonabelian simple group. -/
instance instIsNonabelianSimpleAlternating (n : ℕ) (hn : 5 ≤ n) :
    _root_.Group.IsNonabelianSimple (alternating n hn).Group := by
  have : IsSimpleGroup (alternating n hn).Group := isSimpleGroup_alternating n hn
  refine ⟨fun hc ↦ ?_⟩
  have hle : Nat.card (Fin n) ≤ 3 := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
  rw [Nat.card_fin] at hle
  omega

/-- Every Lie-type carrier `(CFSGIndex.lie d).Group` on the classification list is unconditionally
finite. -/
instance instFiniteLie (d : ValidLieTypeIndex) : Finite (lie d).Group := d.finite

end CFSGIndex

namespace ValidLieTypeIndex

/-- Every Lie-type candidate group `d.Group` carries a canonical `Finite` instance. -/
instance instFiniteGroup (d : ValidLieTypeIndex) : Finite d.Group := d.finite

/-- Explicit isomorphism $\mathrm{PSL}_{r+1}(\mathbb{F}_q) \simeq* G(A_r(q))$ onto the assembled
classification carrier `ValidLieTypeIndex.Group ⟨LieTypeIndex.A r q, hv⟩`. -/
noncomputable def projectiveSpecialLinearEquivGroupA (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.A r q).Valid) :
    Matrix.ProjectiveSpecialLinearGroup (Fin ((TypeALieIndex.ofA r q hv).val.rank + 1))
        (GaloisField (TypeALieIndex.ofA r q hv).val.characteristic
          (TypeALieIndex.ofA r q hv).val.fieldExponent) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.A r q, hv⟩ :=
  (TypeALieIndex.projectiveSpecialLinearEquivGroup r q hv).trans <|
    FixedPointCandidate.congr (MulEquiv.refl _) <|
      MonoidHom.ext <| DFunLike.congr_fun <|
        (GraphTwistedIndex.steinberg_A hv).symm.trans (ValidLieTypeIndex.steinberg_A hv).symm

/-- Pointwise evaluation formula for `projectiveSpecialLinearEquivGroupA`. -/
@[simp]
theorem projectiveSpecialLinearEquivGroupA_apply (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.A r q).Valid)
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin ((TypeALieIndex.ofA r q hv).val.rank + 1))
      (GaloisField (TypeALieIndex.ofA r q hv).val.characteristic
        (TypeALieIndex.ofA r q hv).val.fieldExponent)) :
    projectiveSpecialLinearEquivGroupA r q hv g =
      FixedPointCandidate.congr (MulEquiv.refl _)
        (MonoidHom.ext <| DFunLike.congr_fun <|
          (GraphTwistedIndex.steinberg_A hv).symm.trans (ValidLieTypeIndex.steinberg_A hv).symm)
        (TypeALieIndex.projectiveSpecialLinearEquivGroup r q hv g) := rfl

/-- Every valid untwisted type-$A$ carrier $G(A_r(q))$ is unconditionally nonabelian simple. -/
theorem isNonabelianSimple_A {r : ℕ} {q : PrimePower} (hv : (LieTypeIndex.A r q).Valid) :
    _root_.Group.IsNonabelianSimple (ValidLieTypeIndex.Group ⟨LieTypeIndex.A r q, hv⟩) :=
  have := isSimpleGroup_A hv
  DerivedCentralQuotient.instIsNonabelianSimple

/-- Explicit isomorphism $\mathrm{PSp}_4(\mathbb{F}_q) \simeq* G(B_2(q))$ onto the assembled
classification carrier `ValidLieTypeIndex.Group ⟨LieTypeIndex.B 2 q, hv⟩`. -/
noncomputable def projectiveSymplecticEquivGroupBTwo (q : PrimePower)
    (hv : (LieTypeIndex.B 2 q).Valid) :
    GLSymplecticFin 2 (GaloisField (TypeB2LieIndex.of q hv).val.val.characteristic
          (TypeB2LieIndex.of q hv).val.val.fieldExponent) ⧸
        Subgroup.center (GLSymplecticFin 2
          (GaloisField (TypeB2LieIndex.of q hv).val.val.characteristic
            (TypeB2LieIndex.of q hv).val.val.fieldExponent)) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.B 2 q, hv⟩ :=
  (TypeB2LieIndex.of q hv).projectiveSymplecticEquivGroup.trans <|
    FixedPointCandidate.congr (MulEquiv.refl _) <|
      MonoidHom.ext <| DFunLike.congr_fun <|
        (GraphTwistedIndex.steinberg_B hv).symm.trans (ValidLieTypeIndex.steinberg_B hv).symm

/-- Pointwise evaluation formula for `projectiveSymplecticEquivGroupBTwo`. -/
@[simp]
theorem projectiveSymplecticEquivGroupBTwo_apply (q : PrimePower)
    (hv : (LieTypeIndex.B 2 q).Valid)
    (g : GLSymplecticFin 2
        (GaloisField (TypeB2LieIndex.of q hv).val.val.characteristic
          (TypeB2LieIndex.of q hv).val.val.fieldExponent) ⧸
      Subgroup.center (GLSymplecticFin 2
        (GaloisField (TypeB2LieIndex.of q hv).val.val.characteristic
          (TypeB2LieIndex.of q hv).val.val.fieldExponent))) :
    projectiveSymplecticEquivGroupBTwo q hv g =
      FixedPointCandidate.congr (MulEquiv.refl _)
        (MonoidHom.ext <| DFunLike.congr_fun <|
          (GraphTwistedIndex.steinberg_B hv).symm.trans (ValidLieTypeIndex.steinberg_B hv).symm)
        ((TypeB2LieIndex.of q hv).projectiveSymplecticEquivGroup g) := rfl

/-- Every valid $B_2(q)$ carrier $G(B_2(q))$ is unconditionally nonabelian simple. -/
theorem isNonabelianSimple_B_two {q : PrimePower} (hv : (LieTypeIndex.B 2 q).Valid) :
    _root_.Group.IsNonabelianSimple (ValidLieTypeIndex.Group ⟨LieTypeIndex.B 2 q, hv⟩) :=
  have := isSimpleGroup_B_two hv
  DerivedCentralQuotient.instIsNonabelianSimple

/-- Explicit isomorphism $\mathrm{PSp}_{2r}(\mathbb{F}_q) \simeq* G(C_r(q))$ onto the assembled
classification carrier `ValidLieTypeIndex.Group ⟨LieTypeIndex.C r q, hv⟩`. -/
noncomputable def projectiveSymplecticEquivGroupC (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.C r q).Valid) :
    GLSymplecticFin ((TypeCLieIndex.of r q hv).carrierRank + 1)
        (GaloisField (TypeCLieIndex.of r q hv).val.characteristic
          (TypeCLieIndex.of r q hv).val.fieldExponent) ⧸
        Subgroup.center (GLSymplecticFin ((TypeCLieIndex.of r q hv).carrierRank + 1)
          (GaloisField (TypeCLieIndex.of r q hv).val.characteristic
            (TypeCLieIndex.of r q hv).val.fieldExponent)) ≃*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.C r q, hv⟩ :=
  (TypeCLieIndex.of r q hv).projectiveSymplecticEquivGroup.trans <|
    FixedPointCandidate.congr (MulEquiv.refl _) <|
      MonoidHom.ext <| DFunLike.congr_fun <|
        (GraphTwistedIndex.steinberg_C hv).symm.trans (ValidLieTypeIndex.steinberg_C hv).symm

/-- Pointwise evaluation formula for `projectiveSymplecticEquivGroupC`. -/
@[simp]
theorem projectiveSymplecticEquivGroupC_apply (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.C r q).Valid)
    (g : GLSymplecticFin ((TypeCLieIndex.of r q hv).carrierRank + 1)
        (GaloisField (TypeCLieIndex.of r q hv).val.characteristic
          (TypeCLieIndex.of r q hv).val.fieldExponent) ⧸
      Subgroup.center (GLSymplecticFin ((TypeCLieIndex.of r q hv).carrierRank + 1)
        (GaloisField (TypeCLieIndex.of r q hv).val.characteristic
          (TypeCLieIndex.of r q hv).val.fieldExponent))) :
    projectiveSymplecticEquivGroupC r q hv g =
      FixedPointCandidate.congr (MulEquiv.refl _)
        (MonoidHom.ext <| DFunLike.congr_fun <|
          (GraphTwistedIndex.steinberg_C hv).symm.trans (ValidLieTypeIndex.steinberg_C hv).symm)
        ((TypeCLieIndex.of r q hv).projectiveSymplecticEquivGroup g) := rfl

/-- Every valid type-$C$ carrier $G(C_r(q))$ is unconditionally nonabelian simple. -/
theorem isNonabelianSimple_C {r : ℕ} {q : PrimePower} (hv : (LieTypeIndex.C r q).Valid) :
    _root_.Group.IsNonabelianSimple (ValidLieTypeIndex.Group ⟨LieTypeIndex.C r q, hv⟩) :=
  have := isSimpleGroup_C hv
  DerivedCentralQuotient.instIsNonabelianSimple

/-- Explicit isomorphism $\mathrm{Sz}(2^{2m+1}) \simeq* G({}^2 B_2(2^{2m+1}))$ onto the assembled
classification carrier `ValidLieTypeIndex.Group ⟨LieTypeIndex.suzuki m, hv⟩`. -/
noncomputable def suzukiGroupEquivGroupSuzuki (m : ℕ)
    (hv : (LieTypeIndex.suzuki m).Valid) :
    ↥(suzukiGroup m) ≃* ValidLieTypeIndex.Group ⟨LieTypeIndex.suzuki m, hv⟩ :=
  (SuzukiLieIndex.groupEquivSuzukiGroup m hv).symm.trans <|
    FixedPointCandidate.congr (MulEquiv.refl _) <|
      MonoidHom.ext <| DFunLike.congr_fun <| (ValidLieTypeIndex.steinberg_suzuki hv).symm

/-- Pointwise evaluation formula for `suzukiGroupEquivGroupSuzuki`. -/
@[simp]
theorem suzukiGroupEquivGroupSuzuki_apply (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid)
    (g : ↥(suzukiGroup m)) :
    suzukiGroupEquivGroupSuzuki m hv g =
      FixedPointCandidate.congr (MulEquiv.refl _)
        (MonoidHom.ext <| DFunLike.congr_fun <| (ValidLieTypeIndex.steinberg_suzuki hv).symm)
        ((SuzukiLieIndex.groupEquivSuzukiGroup m hv).symm g) := rfl

/-- Every valid Suzuki carrier $G({}^2 B_2(2^{2m+1}))$ is unconditionally nonabelian simple. -/
theorem isNonabelianSimple_suzuki {m : ℕ} (hv : (LieTypeIndex.suzuki m).Valid) :
    _root_.Group.IsNonabelianSimple (ValidLieTypeIndex.Group ⟨LieTypeIndex.suzuki m, hv⟩) :=
  have := isSimpleGroup_suzuki hv
  DerivedCentralQuotient.instIsNonabelianSimple

end ValidLieTypeIndex

namespace SporadicName

/-- The finitely presented Mathieu carrier `SporadicName.M11.Group` is unconditionally a
nonabelian simple group. -/
instance instIsNonabelianSimpleGroupM11 : _root_.Group.IsNonabelianSimple M11.Group := by
  refine (_root_.IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple M11.Group).resolve_left
    fun hcyc ↦ M11.not_prime_expectedOrder ?_
  have hcard : Nat.card M11.Group = M11.expectedOrder :=
    CFSGIndex.natCard_group_eq_expectedOrder_M11
  exact hcard ▸ hcyc.prime_natCard

end SporadicName

namespace CFSGIndex

/-- The sporadic carrier `(CFSGIndex.sporadic .M11).Group` is unconditionally finite. -/
instance instFiniteSporadicM11 : Finite (sporadic .M11).Group := SporadicName.finite_group_M11

/-- The sporadic carrier `(CFSGIndex.sporadic .M11).Group` is unconditionally nonabelian simple. -/
instance instIsNonabelianSimpleSporadicM11 :
    _root_.Group.IsNonabelianSimple (sporadic .M11).Group :=
  SporadicName.instIsNonabelianSimpleGroupM11

end CFSGIndex

end TauCeti
