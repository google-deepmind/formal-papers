module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.SemisimpleSocle

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.OrderClassification
import PaperLib.Meta.Megatheorem
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.LieTypeFinite

/-!
# The Classification of Finite Simple Groups and Semisimple Socles

Module deriving the Classification of Finite Simple Groups corollaries
`TauCeti.exists_mulEquiv_cfsgIndex` and
`TauCeti.CFSGIndex.finite_isSimpleGroup_and_natCard_eq_expectedOrder` from the canonical
order-preserving characterization
`PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff`, together with
further `@[megatheorem_corollary]` consequences (including CFSG identification of semisimple socle
composition factors) and (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
counterexamples, while re-exporting foundations under standard Lean axioms from its submodules:

- `PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic`: derived central quotients,
  classification statement predicates, unconditional finiteness/simplicity/classical isomorphisms,
  and universe-transfer equivalences.
- `PaperLib.GroupTheory.FiniteSimpleGroup.Classification.SemisimpleSocle`: proved in Lean with
  standard axioms, semisimple
  socle structure, faithfulness modulo the solvable radical, and concrete witnesses.
- **This module**: proved under standard Lean axioms, base-case and sharpness witnesses on
  $\mathbb{Z}/2\mathbb{Z}$, $A_5$,
  $M_{11}$, $\mathbb{Z}/4\mathbb{Z}$, and $\mathrm{PSL}_2(\mathbb{Q})$; canonical CFSG
  megatheorems and `@[megatheorem_corollary]` consequences.

## Main declarations

- Re-exported from `Classification.Basic`: `TauCeti.CarrierSimplicityStatement`,
  `TauCeti.BidirectionalClassificationStatement`, `TauCeti.OrderRefinedClassificationStatement`,
  `TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA`,
  `TauCeti.ValidLieTypeIndex.projectiveSymplecticEquivGroupBTwo`,
  `TauCeti.ValidLieTypeIndex.projectiveSymplecticEquivGroupC`,
  `TauCeti.ValidLieTypeIndex.suzukiGroupEquivGroupSuzuki`,
  `TauCeti.SporadicName.instIsNonabelianSimpleGroupM11`.
- Re-exported from `Classification.SemisimpleSocle`:
  `Group.IsCharacteristicallySimple.isSimpleGroup_of_isMinimalNormal`,
  `Subgroup.centralizer_socle_eq_bot_of_solvableRadical_eq_bot`,
  `Subgroup.socleConjHom_injective_of_solvableRadical_eq_bot`,
  `Subgroup.isNonabelianSimple_of_compositionMultiplicity_socle_pos`,
  `Subgroup.socleConjHom_quotient_solvableRadical_injective`.
- `TauCeti.exists_mulEquiv_cfsgIndex_multiplicative_zmod_two`,
  `TauCeti.exists_mulEquiv_cfsgIndex_alternatingGroup_fin_five`,
  `TauCeti.exists_mulEquiv_cfsgIndex_sporadic_M11`,
  `TauCeti.not_isSimpleGroup_and_expectedOrder_ne_multiplicative_zmod_four`,
  `TauCeti.infinite_isSimpleGroup_psl_two_rat`.
- `TauCeti.exists_mulEquiv_cfsgIndex`,
  `TauCeti.CFSGIndex.finite_isSimpleGroup_and_natCard_eq_expectedOrder`,
  `TauCeti.classificationStatement`, `TauCeti.CFSGIndex.finite_group`,
  `TauCeti.CFSGIndex.isSimpleGroup_group`, `TauCeti.CFSGIndex.natCard_group_eq_expectedOrder`,
  `TauCeti.CFSGIndex.isNonabelianSimple_iff_not_isCyclicFamily`,
  `TauCeti.carrierSimplicityStatement`, `TauCeti.bidirectionalClassificationStatement`,
  `TauCeti.orderRefinedClassificationStatement`,
  `TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple`,
  `TauCeti.sixty_le_natCard_of_isNonabelianSimple`,
  `TauCeti.even_natCard_of_isNonabelianSimple`,
  `TauCeti.not_exists_mulEquiv_cfsgIndex_multiplicative_zmod_four`,
  `TauCeti.not_exists_mulEquiv_cfsgIndex_psl_two_rat`,
  `Subgroup.exists_cfsgIndex_not_isCyclicFamily_of_compositionMultiplicity_socle_pos`,
  `Subgroup.exists_cfsgIndex_not_isCyclicFamily_stepFactor_socle`.
-/

@[expose] public section

namespace TauCeti

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section ClassificationWitnesses

/-- Base case (under standard Lean axioms) for the classification of finite simple groups in the
prime-order cyclic
family: $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is isomorphic to the cyclic carrier at
$p = 2$. -/
theorem exists_mulEquiv_cfsgIndex_multiplicative_zmod_two :
    ∃ i : CFSGIndex, i.IsCyclicFamily ∧ Nonempty (Multiplicative (ZMod 2) ≃* i.Group) :=
  ⟨.cyclic 2 Nat.prime_two, trivial, ⟨MulEquiv.refl _⟩⟩

/-- Base case (under standard Lean axioms) for the classification of finite simple groups in the
alternating family:
$A_5$ is isomorphic to the non-cyclic carrier `(CFSGIndex.alternating 5 _).Group`. -/
theorem exists_mulEquiv_cfsgIndex_alternatingGroup_fin_five :
    ∃ i : CFSGIndex, ¬ i.IsCyclicFamily ∧ Nonempty (alternatingGroup (Fin 5) ≃* i.Group) :=
  ⟨.alternating 5 (by decide), by simp, ⟨MulEquiv.refl _⟩⟩

/-- Base case (under standard Lean axioms) for the classification of finite simple groups in the
sporadic family:
`SporadicName.M11.Group` is isomorphic to the non-cyclic sporadic carrier for $M_{11}$. -/
theorem exists_mulEquiv_cfsgIndex_sporadic_M11 :
    ∃ i : CFSGIndex, ¬ i.IsCyclicFamily ∧ Nonempty (SporadicName.M11.Group ≃* i.Group) :=
  ⟨.sporadic .M11, by simp, ⟨MulEquiv.refl _⟩⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for dropping `[IsSimpleGroup
G]`:
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ is finite and nontrivial, not simple, has order
$4$ distinct from every `i.expectedOrder` on `CFSGIndex`, and is unconditionally non-isomorphic to
every cyclic, alternating, and Lie-type carrier on `CFSGIndex`. -/
theorem not_isSimpleGroup_and_expectedOrder_ne_multiplicative_zmod_four :
    Finite (Multiplicative (ZMod 4)) ∧
      Nontrivial (Multiplicative (ZMod 4)) ∧
      ¬ IsSimpleGroup (Multiplicative (ZMod 4)) ∧
      (∀ i : CFSGIndex, i.expectedOrder ≠ Nat.card (Multiplicative (ZMod 4))) ∧
      (∀ i : CFSGIndex,
        (∃ p hp, i = .cyclic p hp) ∨ (∃ n hn, i = .alternating n hn) ∨
            (∃ d, i = .lie d) →
          IsEmpty (Multiplicative (ZMod 4) ≃* i.Group)) := by
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hnt : Nontrivial (Multiplicative (ZMod 4)) :=
    _root_.Group.not_isCharacteristicallySimple_multiplicative_zmod_four.1
  have hns : ¬ IsSimpleGroup (Multiplicative (ZMod 4)) := fun h ↦
    _root_.Group.not_isCharacteristicallySimple_multiplicative_zmod_four.2
      (@_root_.Group.IsSimpleGroup.isCharacteristicallySimple _ _ h)
  refine ⟨inferInstance, hnt, hns, fun i ↦ ?_, fun i hi ↦ ⟨fun e ↦ ?_⟩⟩
  · rw [hcard]
    cases i with
    | cyclic p hp =>
      intro h
      simp only [CFSGIndex.expectedOrder_cyclic] at h
      exact absurd (h ▸ hp) (by decide)
    | alternating n hn =>
      have h60 := (CFSGIndex.alternating n hn).sixty_le_expectedOrder_of_not_isCyclicFamily
        (by simp)
      omega
    | lie d =>
      have h60 := (CFSGIndex.lie d).sixty_le_expectedOrder_of_not_isCyclicFamily (by simp)
      omega
    | sporadic s =>
      have h60 := (CFSGIndex.sporadic s).sixty_le_expectedOrder_of_not_isCyclicFamily (by simp)
      omega
  · rcases hi with ⟨p, hp, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨d, rfl⟩
    · have hp4 : p = 4 := by
        rw [← CFSGIndex.expectedOrder_cyclic p hp,
          ← CFSGIndex.natCard_group_eq_expectedOrder_cyclic,
          ← Nat.card_congr e.toEquiv, hcard]
      exact absurd (hp4 ▸ hp) (by decide)
    · have h60 := (CFSGIndex.alternating n hn).sixty_le_expectedOrder_of_not_isCyclicFamily
        (by simp)
      rw [← CFSGIndex.natCard_group_eq_expectedOrder_alternating, ← Nat.card_congr e.toEquiv,
        hcard] at h60
      omega
    · have : IsCyclic d.Group := isCyclic_of_surjective e.toMonoidHom e.surjective
      have : Subsingleton d.Group := DerivedCentralQuotient.instSubsingletonOfIsCyclic
      exact @not_subsingleton (Multiplicative (ZMod 4)) hnt e.injective.subsingleton

private def unitriangularSL2Rat (q : ℚ) : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then q else 0, by
    rw [Matrix.det_fin_two]
    simp⟩

private def diagTwoSL2Rat : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 2⁻¹ else 0, by
    rw [Matrix.det_fin_two]
    norm_num⟩

private lemma unitriangularSL2Rat_mul (a b : ℚ) :
    unitriangularSL2Rat a * unitriangularSL2Rat b = unitriangularSL2Rat (a + b) := by
  ext i j
  change ((unitriangularSL2Rat a).val * (unitriangularSL2Rat b).val) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [unitriangularSL2Rat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma unitriangularSL2Rat_zero : unitriangularSL2Rat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitriangularSL2Rat]

private lemma inv_unitriangularSL2Rat (a : ℚ) :
    (unitriangularSL2Rat a)⁻¹ = unitriangularSL2Rat (-a) :=
  inv_eq_of_mul_eq_one_right
    (by rw [unitriangularSL2Rat_mul, add_neg_cancel, unitriangularSL2Rat_zero])

private lemma infinite_psl_two_rat :
    Infinite (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (QuotientGroup.mk (unitriangularSL2Rat (n : ℚ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ)) fun m n h ↦ ?_
  rw [QuotientGroup.eq, inv_unitriangularSL2Rat, unitriangularSL2Rat_mul] at h
  have hcomm : diagTwoSL2Rat * unitriangularSL2Rat (-(m : ℚ) + (n : ℚ)) =
      unitriangularSL2Rat (-(m : ℚ) + (n : ℚ)) * diagTwoSL2Rat :=
    Subgroup.mem_center_iff.mp h diagTwoSL2Rat
  have h01 : (diagTwoSL2Rat.val * (unitriangularSL2Rat (-(m : ℚ) + (n : ℚ))).val) 0 1 =
      ((unitriangularSL2Rat (-(m : ℚ) + (n : ℚ))).val * diagTwoSL2Rat.val) 0 1 :=
    congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℚ ↦ M.val 0 1) hcomm
  simp only [Matrix.mul_apply, Fin.sum_univ_two, diagTwoSL2Rat, unitriangularSL2Rat,
    Matrix.of_apply] at h01
  norm_num at h01
  exact Nat.cast_injective (R := ℚ) (by linarith)

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for dropping `[Finite G]`:
$\mathrm{PSL}_2(\mathbb{Q})$ is an infinite simple group whose totalized cardinality $0$ differs
from every positive `i.expectedOrder` on `CFSGIndex`, and which is unconditionally non-isomorphic
to every cyclic, alternating, and Lie-type carrier on `CFSGIndex`. -/
theorem infinite_isSimpleGroup_psl_two_rat :
    Infinite (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ) ∧
      IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ) ∧
      (∀ i : CFSGIndex,
        i.expectedOrder ≠ Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ)) ∧
      (∀ i : CFSGIndex,
        (∃ p hp, i = .cyclic p hp) ∨ (∃ n hn, i = .alternating n hn) ∨
            (∃ d, i = .lie d) →
          IsEmpty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ ≃* i.Group)) := by
  have hinf : Infinite (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ) := infinite_psl_two_rat
  have hsimp : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_sq_ne_one (a := (2 : ℚ))
      (by norm_num) (by norm_num)
  refine ⟨hinf, hsimp, fun i ↦ ?_, fun i hi ↦ ⟨fun e ↦ ?_⟩⟩
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.ne_of_gt i.expectedOrder_pos
  · have hfin : Finite i.Group := by
      rcases hi with ⟨p, hp, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨d, rfl⟩
      · have : NeZero p := ⟨hp.ne_zero⟩
        exact inferInstanceAs (Finite (Multiplicative (ZMod p)))
      · exact inferInstanceAs (Finite (alternatingGroup (Fin n)))
      · exact d.finite
    exact hinf.not_finite (Finite.of_equiv i.Group e.symm.toEquiv)

end ClassificationWitnesses

/-! ### Canonical CFSG megatheorems and corollaries -/

section ClassificationMegatheorems

universe u

/-- **Classification of Finite Simple Groups (completeness)**: every finite simple group $G$ is
isomorphic to one of the explicit carriers `i.Group` indexed by `TauCeti.CFSGIndex` — namely a
prime-order cyclic group $\mathbb{Z}/p\mathbb{Z}$, an alternating group $A_n$ ($n \ge 5$), a
finite simple group of Lie type (untwisted Chevalley, twisted Steinberg, Suzuki, Ree, or the Tits
group ${}^2 F_4(2)'$), or one of the $26$ sporadic simple groups.

References: D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple
Groups*, Numbers 1–10, AMS (1994–2023); M. Aschbacher and S. D. Smith, *The Classification of
Quasithin Groups* I–II, AMS (2004). -/
@[megatheorem_corollary]
theorem exists_mulEquiv_cfsgIndex (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] :
    ∃ i : CFSGIndex, Nonempty (G ≃* i.Group) := by
  obtain ⟨i, he, _⟩ :=
    (PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff G
      (Nat.card G)).mp ⟨‹Finite G›, ‹IsSimpleGroup G›, rfl⟩
  exact ⟨i, he⟩

/-- **Classification of Finite Simple Groups (carrier finiteness, simplicity, and exact orders)**:
every explicit carrier `i.Group` indexed by `TauCeti.CFSGIndex` is finite and simple, and its
exact cardinality equals `i.expectedOrder`.

References: C. Chevalley, *Sur certains groupes simples*, Tôhoku Math. J. **7** (1955), 14–66;
R. Steinberg, *Lectures on Chevalley Groups*, Yale Univ. (1968); J. Tits, *Algebraic and abstract
simple groups*, Ann. of Math. **80** (1964), 313–329; J. H. Conway, R. T. Curtis, S. P. Norton,
R. A. Parker, and R. A. Wilson, *ATLAS of Finite Groups*, Clarendon Press (1985); D. Gorenstein,
R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups* (1994–2023). -/
@[megatheorem_corollary]
theorem CFSGIndex.finite_isSimpleGroup_and_natCard_eq_expectedOrder (i : CFSGIndex) :
    Finite i.Group ∧ IsSimpleGroup i.Group ∧ Nat.card i.Group = i.expectedOrder :=
  (PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff
    i.Group i.expectedOrder).mpr ⟨i, ⟨MulEquiv.refl _⟩, rfl⟩

/-- Bridge from `TauCeti.exists_mulEquiv_cfsgIndex` to the `Prop`-packaged
`TauCeti.ClassificationStatement.{u}`. -/
@[megatheorem_corollary]
theorem classificationStatement : ClassificationStatement.{u} :=
  classificationStatement_iff.mpr fun G hG hfin hsimp ↦ @exists_mulEquiv_cfsgIndex G hG hfin hsimp

/-- Every carrier `i.Group` on `TauCeti.CFSGIndex` is finite. -/
@[megatheorem_corollary]
theorem CFSGIndex.finite_group (i : CFSGIndex) : Finite i.Group :=
  i.finite_isSimpleGroup_and_natCard_eq_expectedOrder.1

/-- Every carrier `i.Group` on `TauCeti.CFSGIndex` is a simple group. -/
@[megatheorem_corollary]
theorem CFSGIndex.isSimpleGroup_group (i : CFSGIndex) : IsSimpleGroup i.Group :=
  i.finite_isSimpleGroup_and_natCard_eq_expectedOrder.2.1

/-- Every carrier `i.Group` on `TauCeti.CFSGIndex` has exact cardinality `i.expectedOrder`. -/
@[megatheorem_corollary]
theorem CFSGIndex.natCard_group_eq_expectedOrder (i : CFSGIndex) :
    Nat.card i.Group = i.expectedOrder :=
  i.finite_isSimpleGroup_and_natCard_eq_expectedOrder.2.2

/-- A listed carrier `i.Group` on `TauCeti.CFSGIndex` is nonabelian simple if and only if `i`
does not lie in the prime-order cyclic family. -/
@[megatheorem_corollary]
theorem CFSGIndex.isNonabelianSimple_iff_not_isCyclicFamily (i : CFSGIndex) :
    _root_.Group.IsNonabelianSimple i.Group ↔ ¬ i.IsCyclicFamily := by
  have : IsSimpleGroup i.Group := i.isSimpleGroup_group
  exact OrderRefinedClassificationStatement.isNonabelianSimple_iff_not_isCyclicFamily
    i.natCard_group_eq_expectedOrder

/-- Bridge to `TauCeti.CarrierSimplicityStatement`. -/
@[megatheorem_corollary]
theorem carrierSimplicityStatement : CarrierSimplicityStatement :=
  fun i ↦ ⟨i.finite_group, i.isSimpleGroup_group, i.isNonabelianSimple_iff_not_isCyclicFamily⟩

/-- Bridge to `TauCeti.BidirectionalClassificationStatement.{u}`. -/
@[megatheorem_corollary]
theorem bidirectionalClassificationStatement : BidirectionalClassificationStatement.{u} :=
  ⟨classificationStatement.{u}, carrierSimplicityStatement⟩

/-- Bridge to `TauCeti.OrderRefinedClassificationStatement.{u}`. -/
@[megatheorem_corollary]
theorem orderRefinedClassificationStatement : OrderRefinedClassificationStatement.{u} :=
  ⟨bidirectionalClassificationStatement.{u}, CFSGIndex.natCard_group_eq_expectedOrder⟩

/-- Every finite nonabelian simple group $G$ is isomorphic to a non-cyclic carrier `i.Group` on
`TauCeti.CFSGIndex`. -/
@[megatheorem_corollary]
theorem exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple (G : Type u) [Group G] [Finite G]
    [_root_.Group.IsNonabelianSimple G] :
    ∃ i : CFSGIndex, ¬ i.IsCyclicFamily ∧ Nonempty (G ≃* i.Group) := by
  obtain ⟨i, ⟨e⟩⟩ := exists_mulEquiv_cfsgIndex G
  refine ⟨i, fun hcyc ↦ ?_, ⟨e⟩⟩
  cases i with
  | cyclic p hp =>
    exact CFSGIndex.not_isNonabelianSimple_cyclic p hp
      (_root_.Group.IsNonabelianSimple.of_mulEquiv e)
  | alternating _ _ | lie _ | sporadic _ => exact hcyc

/-- Every finite nonabelian simple group has order at least $60$. -/
@[megatheorem_corollary]
theorem sixty_le_natCard_of_isNonabelianSimple (G : Type u) [Group G] [Finite G]
    [_root_.Group.IsNonabelianSimple G] : 60 ≤ Nat.card G := by
  obtain ⟨i, hi, ⟨e⟩⟩ := exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple G
  rw [Nat.card_congr e.toEquiv, i.natCard_group_eq_expectedOrder]
  exact i.sixty_le_expectedOrder_of_not_isCyclicFamily hi

/-- Every finite nonabelian simple group has even order. -/
@[megatheorem_corollary]
theorem even_natCard_of_isNonabelianSimple (G : Type u) [Group G] [Finite G]
    [_root_.Group.IsNonabelianSimple G] : Even (Nat.card G) := by
  obtain ⟨i, hi, ⟨e⟩⟩ := exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple G
  rw [Nat.card_congr e.toEquiv, i.natCard_group_eq_expectedOrder]
  exact i.even_expectedOrder_of_not_isCyclicFamily hi

/-- Refutation of the CFSG conclusion on the non-simple finite group
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
@[megatheorem_corollary]
theorem not_exists_mulEquiv_cfsgIndex_multiplicative_zmod_four :
    ¬ ∃ i : CFSGIndex, Nonempty (Multiplicative (ZMod 4) ≃* i.Group) := by
  rintro ⟨i, ⟨e⟩⟩
  have : IsSimpleGroup i.Group := i.isSimpleGroup_group
  exact not_isSimpleGroup_and_expectedOrder_ne_multiplicative_zmod_four.2.2.1 e.isSimpleGroup

/-- Refutation of the CFSG conclusion on the infinite simple group $\mathrm{PSL}_2(\mathbb{Q})$. -/
@[megatheorem_corollary]
theorem not_exists_mulEquiv_cfsgIndex_psl_two_rat :
    ¬ ∃ i : CFSGIndex,
      Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℚ ≃* i.Group) := by
  rintro ⟨i, ⟨e⟩⟩
  have : Finite i.Group := i.finite_group
  exact infinite_isSimpleGroup_psl_two_rat.1.not_finite (Finite.of_equiv i.Group e.symm.toEquiv)

end ClassificationMegatheorems

end TauCeti

/-! ### CFSG identification of semisimple socle composition factors -/

section SemisimpleSocleCFSGCorollaries

universe u

variable {G : Type u} [Group G] [Finite G]

/-- By the classification of finite simple groups (`TauCeti.exists_mulEquiv_cfsgIndex`), any group
`Q` occurring with positive composition multiplicity in `↥(Subgroup.socle G)` (where
`Subgroup.solvableRadical G = ⊥`) is isomorphic to a non-cyclic carrier `i.Group` on
`TauCeti.CFSGIndex`. -/
@[megatheorem_corollary]
theorem Subgroup.exists_cfsgIndex_not_isCyclicFamily_of_compositionMultiplicity_socle_pos
    (hsol : Subgroup.solvableRadical G = ⊥)
    {Q : Type*} [Group Q] (hpos : 0 < Group.compositionMultiplicity Q ↥(Subgroup.socle G)) :
    ∃ i : TauCeti.CFSGIndex, ¬ i.IsCyclicFamily ∧ Nonempty (Q ≃* i.Group) := by
  obtain ⟨_, _⟩ := Subgroup.isNonabelianSimple_of_compositionMultiplicity_socle_pos hsol hpos
  exact TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple Q

/-- **CFSG identification of semisimple socle composition factors**: every step factor
`s.StepFactor k` along a composition series `s` of `↥(Subgroup.socle G)` in a finite group $G$
with $\mathrm{Sol}(G) = \bot$ is isomorphic to a non-cyclic carrier `i.Group` on
`TauCeti.CFSGIndex`. -/
@[megatheorem_corollary]
theorem Subgroup.exists_cfsgIndex_not_isCyclicFamily_stepFactor_socle
    (hsol : Subgroup.solvableRadical G = ⊥)
    {s : CompositionSeries (Subgroup ↥(Subgroup.socle G))} (hs : Subgroup.IsCompositionSeries s)
    (k : Fin s.length) :
    ∃ i : TauCeti.CFSGIndex, ¬ i.IsCyclicFamily ∧ Nonempty (s.StepFactor k ≃* i.Group) := by
  have hpos : 0 < Group.compositionMultiplicity (s.StepFactor k) ↥(Subgroup.socle G) := by
    rw [← s.factorMultiplicity_eq_compositionMultiplicity (s.StepFactor k) hs,
      CompositionSeries.factorMultiplicity_def]
    exact @Nat.card_pos _ ⟨⟨k, ⟨MulEquiv.refl _⟩⟩⟩ _
  exact Subgroup.exists_cfsgIndex_not_isCyclicFamily_of_compositionMultiplicity_socle_pos hsol hpos


end SemisimpleSocleCFSGCorollaries
