module

public import PaperLib.RepresentationTheory.WreathProduct.CycleDecomposition
public import TauCeti.Combinatorics.Young.Partitions

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SigmaCongr

/-!
# Colored Cycle Types and Specht's Conjugacy Classification for Finite Wreath Products

For a finite group `G` and `n : ℕ`, each element `π = (f, σ)` of the finite permutation wreath
product `TauCeti.WreathProduct G (Fin n) = (Fin n → G) ⋊ Equiv.Perm (Fin n)` carries an orbit-level
cycle conjugacy class map `RepresentationTheory.WreathProduct.cycleClass` (constructed in
`PaperLib.RepresentationTheory.WreathProduct.CycleDecomposition`). Grouping `⟨σ⟩`-orbits by
their `cycleClass` value yields the colored cycle-type map
`RepresentationTheory.WreathProduct.cycleType : ConjClasses G → YoungDiagram`.

This module develops colored cycle types and Specht's conjugacy classification for finite wreath
products:

1. **Colored cycle types**:
   the colored cycle-type map `RepresentationTheory.WreathProduct.cycleType` (requiring zero
   `[DecidableEq]` assumptions on `G`), its row-length multiset formula, cell-count and
   total-weight identities, and evaluations at `1` and `SemidirectProduct.inr σ`.
2. **Specht's conjugacy classification and rank-two separation witnesses**:
   Specht's conjugacy theorem `RepresentationTheory.WreathProduct.isConj_iff_cycleType_eq`,
   surjectivity onto weight-`n` Young-diagram families
   `RepresentationTheory.WreathProduct.exists_cycleType_eq`, the bundled equivalence
   `RepresentationTheory.WreathProduct.conjClassesEquivCycleType`, and positive and negative
   conjugacy witnesses on `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)`.

## Main declarations

* `RepresentationTheory.WreathProduct.cyclePartsMultiset`,
  `RepresentationTheory.WreathProduct.cycleClassPartition`,
  `RepresentationTheory.WreathProduct.cycleType`,
  `RepresentationTheory.WreathProduct.coe_rowLens_cycleType`,
  `RepresentationTheory.WreathProduct.card_cycleType`,
  `RepresentationTheory.WreathProduct.finsum_card_cycleType`,
  `RepresentationTheory.WreathProduct.sum_card_cycleType`,
  `RepresentationTheory.WreathProduct.cycleType_one`,
  `RepresentationTheory.WreathProduct.cycleType_inr`: colored cycle types.
* `RepresentationTheory.WreathProduct.isConj_iff_cycleType_eq`,
  `RepresentationTheory.WreathProduct.exists_cycleType_eq_of_finsum`,
  `RepresentationTheory.WreathProduct.exists_cycleType_eq`,
  `RepresentationTheory.WreathProduct.conjClassCycleType`,
  `RepresentationTheory.WreathProduct.conjClassesEquivCycleType`: Specht's conjugacy classification.
* `RepresentationTheory.WreathProduct.isConj_swap_base_witness`,
  `RepresentationTheory.WreathProduct.not_isConj_same_right_witness`,
  `RepresentationTheory.WreathProduct.not_isConj_same_color_diff_shape_witness`: positive and
  negative conjugacy separation witnesses in `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)`.

## References

* Ron M. Adin, Yuval Roichman, *On characters of wreath products*, arXiv:2107.11899 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Function

namespace RepresentationTheory.WreathProduct

/-! ### 1. Colored cycle-type map and Specht's conjugacy classification -/

section CycleType

variable {G : Type*} [Group G]

/-- Multiset of sizes `Nat.card O.orbit` of all `⟨π.right⟩`-orbits `O` on `Fin n` with
`cycleClass π O = γ`. -/
noncomputable def cyclePartsMultiset {n : ℕ} (π : TauCeti.WreathProduct G (Fin n))
    (γ : ConjClasses G) : Multiset ℕ :=
  have : Finite {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = γ} :=
    have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
      Finite.of_surjective (Quotient.mk'' : Fin n → _) Quotient.mk''_surjective
    Subtype.finite
  let instFT : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = γ} := Fintype.ofFinite _
  (@Finset.univ _ instFT).val.map fun O ↦ Nat.card O.val.orbit

private theorem pos_of_mem_cyclePartsMultiset {n : ℕ} (π : TauCeti.WreathProduct G (Fin n))
    (γ : ConjClasses G) {m : ℕ} (hm : m ∈ cyclePartsMultiset π γ) : 0 < m := by
  unfold cyclePartsMultiset at hm
  obtain ⟨O, -, rfl⟩ := Multiset.mem_map.mp hm
  have : Nonempty O.val.orbit := O.val.nonempty_orbit.to_subtype
  exact Nat.card_pos

/-- Partition formed by the sizes of the `⟨π.right⟩`-orbits on `Fin n` whose `cycleClass` is `γ`.
-/
noncomputable def cycleClassPartition {n : ℕ} (π : TauCeti.WreathProduct G (Fin n))
    (γ : ConjClasses G) : (cyclePartsMultiset π γ).sum.Partition where
  parts := cyclePartsMultiset π γ
  parts_pos := pos_of_mem_cyclePartsMultiset π γ
  parts_sum := rfl

/-- The parts multiset of `cycleClassPartition π γ` is `cyclePartsMultiset π γ`. -/
@[simp]
theorem parts_cycleClassPartition {n : ℕ} (π : TauCeti.WreathProduct G (Fin n))
    (γ : ConjClasses G) :
    (cycleClassPartition π γ).parts = cyclePartsMultiset π γ := (rfl)

/-- **Colored cycle type** of `π : TauCeti.WreathProduct G (Fin n)`, sending each conjugacy class
`γ : ConjClasses G` to `YoungDiagram.ofPartition` of the partition formed by the sizes
`Nat.card O.orbit` of all `⟨π.right⟩`-orbits `O` on `Fin n` with `cycleClass π O = γ`. -/
noncomputable def cycleType {n : ℕ} (π : TauCeti.WreathProduct G (Fin n)) :
    ConjClasses G → YoungDiagram :=
  fun γ ↦ YoungDiagram.ofPartition (cycleClassPartition π γ)

/-- Unfolding identity for `RepresentationTheory.WreathProduct.cycleType`. -/
theorem cycleType_def {n : ℕ} (π : TauCeti.WreathProduct G (Fin n)) (γ : ConjClasses G) :
    cycleType π γ = YoungDiagram.ofPartition (cycleClassPartition π γ) := (rfl)

/-- Coercing `(cycleType π γ).rowLens` to `Multiset ℕ` recovers the multiset of orbit sizes
`Nat.card O.1.orbit` over `{O // cycleClass π O = γ}` (for any `Fintype` enumeration of that
fiber). -/
theorem coe_rowLens_cycleType {n : ℕ} (π : TauCeti.WreathProduct G (Fin n))
    (γ : ConjClasses G)
    [inst : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = γ}] :
    ((cycleType π γ).rowLens : Multiset ℕ) =
      (@Finset.univ _ inst).val.map fun O ↦ Nat.card O.val.orbit := by
  rw [cycleType_def, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq,
    parts_cycleClassPartition]
  unfold cyclePartsMultiset
  dsimp only
  have hinst : Fintype.ofFinite
      {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
        cycleClass π O = γ} = inst := Subsingleton.elim _ inst
  rw [hinst]

/-- The number of cells `(cycleType π γ).card` equals the number of coordinates `x : Fin n` whose
cycle word lies in the conjugacy class `γ`. -/
theorem card_cycleType {n : ℕ} (π : TauCeti.WreathProduct G (Fin n)) (γ : ConjClasses G) :
    (cycleType π γ).card = Nat.card {x : Fin n // ConjClasses.mk (π.cycleWord x) = γ} := by
  classical
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
    Finite.of_surjective (Quotient.mk'' : Fin n → _) Quotient.mk''_surjective
  let _ : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = γ} := Fintype.ofFinite _
  rw [← YoungDiagram.sum_rowLens_eq_card, ← Multiset.sum_coe, coe_rowLens_cycleType,
    ← Finset.sum_eq_multiset_sum, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨p.2.val,
        (cycleClass_eq_of_mem_orbit π p.2.property).symm.trans p.1.property⟩
      invFun := fun x ↦ ⟨⟨Quotient.mk'' x.val, by rw [cycleClass_mk, x.property]⟩,
        ⟨x.val, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, hx⟩⟩ ↦ by
        ext; · exact MulAction.orbitRel.Quotient.mem_orbit.mp hx
        · rfl
      right_inv := fun _ ↦ rfl }

/-- Summing `(cycleType π γ).card` via `finsum` over all `γ : ConjClasses G` gives `n`. -/
theorem finsum_card_cycleType [Finite G] {n : ℕ} (π : TauCeti.WreathProduct G (Fin n)) :
    ∑ᶠ γ : ConjClasses G, (cycleType π γ).card = n := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [card_cycleType]
  rw [← Nat.card_sigma]
  exact (Nat.card_congr
    (Equiv.sigmaFiberEquiv fun x : Fin n ↦ ConjClasses.mk (π.cycleWord x))).trans (Nat.card_fin n)

/-- Summing `(cycleType π γ).card` over all `γ : ConjClasses G` gives `n`. -/
theorem sum_card_cycleType [Finite G] [Fintype (ConjClasses G)] {n : ℕ}
    (π : TauCeti.WreathProduct G (Fin n)) :
    ∑ γ : ConjClasses G, (cycleType π γ).card = n := by
  rw [← finsum_eq_sum_of_fintype, finsum_card_cycleType]

/-- For an unsigned permutation `SemidirectProduct.inr σ`, `cycleType` at `ConjClasses.mk 1` is the
Young diagram of `(TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)`. -/
@[simp]
theorem cycleType_inr_mk_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cycleType (SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)) (ConjClasses.mk 1) =
      YoungDiagram.ofPartition ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)) := by
  classical
  set π : TauCeti.WreathProduct G (Fin n) := SemidirectProduct.inr σ
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
    Finite.of_surjective (Quotient.mk'' : Fin n → _) Quotient.mk''_surjective
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n)) :=
    Fintype.ofFinite _
  let _ : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = ConjClasses.mk 1} := Fintype.ofFinite _
  apply YoungDiagram.equivListRowLens.injective; ext1
  simp only [YoungDiagram.equivListRowLens_apply_coe,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  rw [← YoungDiagram.sort_coe_rowLens (cycleType π (ConjClasses.mk 1))]
  apply congrArg (fun m : Multiset ℕ ↦ m.sort (· ≥ ·))
  rw [coe_rowLens_cycleType, TauCeti.parts_partitionEquivConjClasses_symm_mk,
    ← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_eq_map_card_orbit]
  let e : {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = ConjClasses.mk 1} ≃
      MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n) :=
    Equiv.subtypeUnivEquiv fun O ↦ cycleClass_inr σ O
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ ↦ rfl

/-- For an unsigned permutation `SemidirectProduct.inr σ`, `cycleType` vanishes (`⊥`) at every
non-identity conjugacy class `γ ≠ ConjClasses.mk 1`. -/
theorem cycleType_inr_of_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {γ : ConjClasses G}
    (hγ : γ ≠ ConjClasses.mk 1) :
    cycleType (SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)) γ = ⊥ := by
  classical
  set π : TauCeti.WreathProduct G (Fin n) := SemidirectProduct.inr σ
  have : IsEmpty {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = γ} := ⟨fun ⟨O, hO⟩ ↦ hγ (hO.symm.trans (cycleClass_inr σ O))⟩
  let _ : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = γ} := Fintype.ofIsEmpty
  have hcard : (cycleType π γ).card = 0 := by
    rw [← YoungDiagram.sum_rowLens_eq_card, ← Multiset.sum_coe, coe_rowLens_cycleType]; simp
  exact YoungDiagram.ext (Finset.card_eq_zero.mp hcard)

/-- Complete characterization of `cycleType` on `SemidirectProduct.inr σ`. -/
theorem cycleType_inr {n : ℕ} (σ : Equiv.Perm (Fin n)) (γ : ConjClasses G) :
    (γ = ConjClasses.mk 1 →
      cycleType (SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)) γ =
        YoungDiagram.ofPartition ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ))) ∧
    (γ ≠ ConjClasses.mk 1 →
      cycleType (SemidirectProduct.inr σ : TauCeti.WreathProduct G (Fin n)) γ = ⊥) :=
  ⟨fun h ↦ h ▸ cycleType_inr_mk_one σ, cycleType_inr_of_ne σ⟩

/-- At `1 : TauCeti.WreathProduct G (Fin n)`, `cycleType` at `ConjClasses.mk 1` is `(1ⁿ)`. -/
@[simp]
theorem cycleType_one_mk_one {n : ℕ} :
    cycleType (1 : TauCeti.WreathProduct G (Fin n)) (ConjClasses.mk 1) =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n) := by
  have hone : (1 : TauCeti.WreathProduct G (Fin n)) = SemidirectProduct.inr 1 := rfl
  rw [hone, cycleType_inr_mk_one]
  congr 1; apply Nat.Partition.ext
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition_one,
    Fintype.card_fin, TauCeti.Nat.Partition.ones_parts]

/-- At `1 : TauCeti.WreathProduct G (Fin n)`, `cycleType` at `γ ≠ ConjClasses.mk 1` is `⊥`. -/
theorem cycleType_one_of_ne {n : ℕ} {γ : ConjClasses G}
    (hγ : γ ≠ ConjClasses.mk 1) : cycleType (1 : TauCeti.WreathProduct G (Fin n)) γ = ⊥ :=
  cycleType_inr_of_ne 1 hγ

/-- Complete characterization of `cycleType (1 : TauCeti.WreathProduct G (Fin n))`. -/
theorem cycleType_one {n : ℕ} (γ : ConjClasses G) :
    (γ = ConjClasses.mk 1 →
      cycleType (1 : TauCeti.WreathProduct G (Fin n)) γ =
        YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) ∧
    (γ ≠ ConjClasses.mk 1 → cycleType (1 : TauCeti.WreathProduct G (Fin n)) γ = ⊥) :=
  ⟨fun h ↦ h ▸ cycleType_one_mk_one, cycleType_one_of_ne⟩

/-! #### Orbit bijections and base-group conjugation helpers for Specht's theorem -/

private def partialCycleWord {ι : Type*} (π : TauCeti.WreathProduct G ι) (x₀ : ι) (k : ℕ) : G :=
  ((List.range k).reverse.map fun r ↦ π.left ((π.right ^ r) x₀)).prod

private lemma partialCycleWord_zero {ι : Type*} (π : TauCeti.WreathProduct G ι) (x₀ : ι) :
    partialCycleWord π x₀ 0 = 1 := by simp [partialCycleWord]

private lemma partialCycleWord_succ {ι : Type*} (π : TauCeti.WreathProduct G ι) (x₀ : ι) (k : ℕ) :
    partialCycleWord π x₀ (k + 1) = π.left ((π.right ^ k) x₀) * partialCycleWord π x₀ k := by
  simp [partialCycleWord, List.range_succ]

private lemma partialCycleWord_natCard_orbit {ι : Type*} (π : TauCeti.WreathProduct G ι) (x₀ : ι) :
    partialCycleWord π x₀ (Nat.card (MulAction.orbit (Subgroup.zpowers π.right) x₀)) =
      π.cycleWord x₀ := by rw [TauCeti.WreathProduct.cycleWord_def]; rfl

private lemma finCongr_finRotate {a b : ℕ} (h : a = b) (j : Fin a) :
    finCongr h (finRotate a j) = finRotate b (finCongr h j) := by subst h; rfl

private noncomputable def orbitBase {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) : Fin n :=
  O.nonempty_orbit.choose

private lemma orbitBase_mem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
    orbitBase σ O ∈ O.orbit := O.nonempty_orbit.choose_spec

private lemma orbit_eq_orbit_orbitBase {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
    O.orbit = MulAction.orbit (Subgroup.zpowers σ) (orbitBase σ O) := by
  conv_lhs =>
    rw [← MulAction.orbitRel.Quotient.mem_orbit.mp (orbitBase_mem σ O),
      MulAction.orbitRel.Quotient.orbit_mk]

private noncomputable def orbitPointEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) :
    Fin (Nat.card O.orbit) ≃ O.orbit := by
  classical
  let _ : Fintype O.orbit := Fintype.ofFinite _
  have hm_eq : Function.minimalPeriod σ (orbitBase σ O) = Nat.card O.orbit := by
    change Function.minimalPeriod (σ • ·) (orbitBase σ O) = Nat.card O.orbit
    rw [MulAction.minimalPeriod_eq_card, ← Nat.card_eq_fintype_card, ← orbit_eq_orbit_orbitBase]
  let f : Fin (Nat.card O.orbit) → O.orbit := fun j ↦
    ⟨(σ ^ (j : ℕ)) (orbitBase σ O), MulAction.orbitRel.Quotient.mapsTo_smul_orbit
      (⟨σ ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) _⟩ : Subgroup.zpowers σ)
      O (orbitBase_mem σ O)⟩
  have hinj_lt {a b : Fin (Nat.card O.orbit)} (hab : (a : ℕ) < (b : ℕ)) : f a ≠ f b := fun h ↦ by
    have hper : Function.IsPeriodicPt σ ((b : ℕ) - (a : ℕ)) (orbitBase σ O) := by
      change (σ ^ ((b : ℕ) - (a : ℕ))) (orbitBase σ O) = orbitBase σ O
      exact (σ ^ (a : ℕ)).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
        exact (congrArg Subtype.val h).symm)
    have hm_le := hper.minimalPeriod_le (Nat.sub_pos_of_lt hab)
    have hb := b.isLt; omega
  have hinj : Function.Injective f := fun a b h ↦ by
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with hab | hab | hab
    · exact (hinj_lt hab h).elim
    · exact Fin.ext hab
    · exact (hinj_lt hab h.symm).elim
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]⟩)

private lemma orbitPointEquiv_apply_val {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) (j : Fin (Nat.card O.orbit)) :
    ((orbitPointEquiv σ O j : O.orbit) : Fin n) = (σ ^ (j : ℕ)) (orbitBase σ O) := rfl

private lemma orbitPointEquiv_step {n : ℕ} (σ : Equiv.Perm (Fin n))
    (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)) (j : Fin (Nat.card O.orbit)) :
    σ (orbitPointEquiv σ O j : Fin n) =
      (orbitPointEquiv σ O (finRotate (Nat.card O.orbit) j) : Fin n) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.mpr j.pos
  rw [orbitPointEquiv_apply_val, orbitPointEquiv_apply_val]
  let j' : Fin (k + 1) := finCongr hk j
  have hrot_val : (finRotate (Nat.card O.orbit) j : ℕ) = (finRotate (k + 1) j' : ℕ) :=
    congrArg Fin.val (finCongr_finRotate hk j)
  rw [show (j : ℕ) = (j' : ℕ) from rfl, hrot_val]
  by_cases hj : j' = Fin.last k
  · rw [hj, finRotate_last, Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq, Fin.val_last,
      ← Equiv.Perm.mul_apply, ← pow_succ', ← hk, orbit_eq_orbit_orbitBase]
    exact TauCeti.WreathProduct.pow_natCard_orbit_apply
      (SemidirectProduct.inr σ : TauCeti.WreathProduct Unit (Fin n)) _
  · rw [coe_finRotate_of_ne_last hj, pow_succ', Equiv.Perm.mul_apply]

private theorem isConj_of_right_eq_of_forall_isConj_cycleWord {n : ℕ}
    {π₁ π₂ : TauCeti.WreathProduct G (Fin n)} (hright : π₁.right = π₂.right)
    (hconj : ∀ x : Fin n, IsConj (π₁.cycleWord x) (π₂.cycleWord x)) :
    IsConj π₁ π₂ := by
  set σ := π₁.right
  let uBase : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n) → G :=
    fun O ↦ (isConj_iff.mp (hconj (orbitBase σ O))).choose
  have huBase (O) :
      π₂.cycleWord (orbitBase σ O) * uBase O * (π₁.cycleWord (orbitBase σ O))⁻¹ = uBase O := by
    have hu : uBase O * π₁.cycleWord (orbitBase σ O) * (uBase O)⁻¹ = π₂.cycleWord (orbitBase σ O) :=
      (isConj_iff.mp (hconj (orbitBase σ O))).choose_spec
    rw [← hu]; group
  let hOrb (O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n))
      (z : Fin n) (hz : z ∈ O.orbit) : G :=
    let r : ℕ := ((orbitPointEquiv σ O).symm ⟨z, hz⟩ : ℕ)
    partialCycleWord π₂ (orbitBase σ O) (r + 1) * uBase O *
      (partialCycleWord π₁ (orbitBase σ O) (r + 1))⁻¹
  let h : Fin n → G := fun z ↦
    hOrb (Quotient.mk'' z) z (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
  have hh_eq (O₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n))
      (y : Fin n) (hy : y ∈ O₀.orbit) : h y = hOrb O₀ y hy := by
    have hmk : Quotient.mk'' y = O₀ := MulAction.orbitRel.Quotient.mem_orbit.mp hy
    subst hmk; rfl
  refine isConj_iff.mpr ⟨SemidirectProduct.inl h, SemidirectProduct.ext (funext fun z ↦ ?_) ?_⟩
  · simp only [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.inv_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.mul_right,
      one_mul, inv_one, Equiv.Perm.smul_def, Equiv.Perm.coe_one, id_eq]
    set O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n) := Quotient.mk'' z
    have hzO : z ∈ O.orbit := MulAction.orbitRel.Quotient.mem_orbit.mpr rfl
    have hz_inv_O : σ⁻¹ z ∈ O.orbit :=
      MulAction.orbitRel.Quotient.mapsTo_smul_orbit
        (⟨σ⁻¹, Subgroup.inv_mem _ (Subgroup.mem_zpowers σ)⟩ : Subgroup.zpowers σ) O hzO
    change h z * π₁.left z * (h (σ⁻¹ z))⁻¹ = π₂.left z
    rw [hh_eq O z hzO, hh_eq O (σ⁻¹ z) hz_inv_O]
    dsimp only [hOrb]
    set e := orbitPointEquiv σ O
    set j : Fin (Nat.card O.orbit) := e.symm ⟨z, hzO⟩
    have hj_val : (e j : Fin n) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzO⟩)
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
      have hz_eq : z = orbitBase σ O := by
        rw [← hj_val, orbitPointEquiv_apply_val, hj0, pow_zero, Equiv.Perm.coe_one, id_eq]
      have hrot_last : (finRotate (Nat.card O.orbit) ⟨k, hk ▸ Nat.lt_succ_self k⟩ : ℕ) = 0 := by
        have hc := congrArg Fin.val (finCongr_finRotate hk ⟨k, hk ▸ Nat.lt_succ_self k⟩)
        rwa [show finCongr hk ⟨k, hk ▸ Nat.lt_succ_self k⟩ = Fin.last k from rfl,
          finRotate_last, Fin.val_zero] at hc
      have hlast_eq : (e ⟨k, hk ▸ Nat.lt_succ_self k⟩ : Fin n) = σ⁻¹ z := σ.injective (by
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, orbitPointEquiv_step, hz_eq,
          orbitPointEquiv_apply_val, hrot_last, pow_zero, Equiv.Perm.coe_one, id_eq])
      have hidx_inv : ((e.symm ⟨σ⁻¹ z, hz_inv_O⟩ : Fin (Nat.card O.orbit)) : ℕ) + 1 =
          Nat.card O.orbit := by
        have hsymm : e.symm ⟨σ⁻¹ z, hz_inv_O⟩ = ⟨k, hk ▸ Nat.lt_succ_self k⟩ :=
          e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext hlast_eq.symm)
        rw [hsymm, Fin.val_mk, hk]
      have hcard1 : Nat.card (MulAction.orbit (Subgroup.zpowers π₁.right) (orbitBase σ O)) =
          Nat.card O.orbit := (orbit_eq_orbit_orbitBase σ O).symm ▸ rfl
      have hcard2 : Nat.card (MulAction.orbit (Subgroup.zpowers π₂.right) (orbitBase σ O)) =
          Nat.card O.orbit := by rw [← hright, hcard1]
      rw [hj0, hidx_inv, ← hcard1, partialCycleWord_natCard_orbit π₁, hcard1, ← hcard2,
        partialCycleWord_natCard_orbit π₂, huBase O, partialCycleWord_succ, partialCycleWord_succ,
        partialCycleWord_zero, partialCycleWord_zero, pow_zero, pow_zero, Equiv.Perm.coe_one,
        id_eq, mul_one, mul_one, congrArg π₁.left hz_eq, congrArg π₂.left hz_eq]
      group
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.mpr hjpos
      have hq_lt : q < Nat.card O.orbit := by have := j.isLt; omega
      have hprev_eq : (e ⟨q, hq_lt⟩ : Fin n) = σ⁻¹ z := σ.injective (by
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, orbitPointEquiv_apply_val, Fin.val_mk,
          ← Equiv.Perm.mul_apply, ← pow_succ', ← hq, ← orbitPointEquiv_apply_val σ O j, hj_val])
      have hidx_inv : ((e.symm ⟨σ⁻¹ z, hz_inv_O⟩ : Fin (Nat.card O.orbit)) : ℕ) = q := by
        have hsymm : e.symm ⟨σ⁻¹ z, hz_inv_O⟩ = ⟨q, hq_lt⟩ :=
          e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext hprev_eq.symm)
        rw [hsymm]
      have hz_pow1 : (π₁.right ^ (q + 1)) (orbitBase σ O) = z := by
        rw [← hq, ← orbitPointEquiv_apply_val σ O j, hj_val]
      rw [hq, hidx_inv, partialCycleWord_succ π₂ (orbitBase σ O) (q + 1),
        partialCycleWord_succ π₁ (orbitBase σ O) (q + 1), hz_pow1,
        show (π₂.right ^ (q + 1)) (orbitBase σ O) = z by rw [← hright, hz_pow1]]
      group
  · simpa using hright

private lemma exists_equiv_of_multiset_map_univ_eq {α β δ : Type*} [Fintype α] [Fintype β]
    {f : α → δ} {g : β → δ}
    (h : (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  have hcount (d : δ) : Fintype.card {a : α // f a = d} = Fintype.card {b : β // g b = d} := by
    have hc := congrArg (Multiset.count d) h
    simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [eq_comm] using hc
  let ed (d : δ) : {a : α // f a = d} ≃ {b : β // g b = d} := Fintype.equivOfCardEq (hcount d)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight ed).trans (Equiv.sigmaFiberEquiv g)),
    fun a ↦ (ed (f a) ⟨a, rfl⟩).property⟩

/-- **Specht's conjugacy classification**: two elements `π₁, π₂ : TauCeti.WreathProduct G (Fin n)`
of a finite wreath product are conjugate if and only if they have the same colored cycle type. -/
theorem isConj_iff_cycleType_eq {n : ℕ} {π₁ π₂ : TauCeti.WreathProduct G (Fin n)} :
    IsConj π₁ π₂ ↔ cycleType π₁ = cycleType π₂ := by
  classical
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n)) :=
    Finite.of_surjective (Quotient.mk'' : Fin n → _) Quotient.mk''_surjective
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π₂.right) (Fin n)) :=
    Finite.of_surjective (Quotient.mk'' : Fin n → _) Quotient.mk''_surjective
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n)) :=
    Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers π₂.right) (Fin n)) :=
    Fintype.ofFinite _
  constructor
  · intro hconj
    obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
    funext γ
    let _ : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n) //
        cycleClass π₁ O = γ} := Fintype.ofFinite _
    let _ : Fintype {O : MulAction.orbitRel.Quotient
        (Subgroup.zpowers (g * π₁ * g⁻¹).right) (Fin n) //
        cycleClass (g * π₁ * g⁻¹) O = γ} := Fintype.ofFinite _
    apply YoungDiagram.equivListRowLens.injective; ext1
    simp only [YoungDiagram.equivListRowLens_apply_coe]
    rw [← YoungDiagram.sort_coe_rowLens (cycleType (g * π₁ * g⁻¹) γ),
      ← YoungDiagram.sort_coe_rowLens (cycleType π₁ γ)]
    apply congrArg (fun m : Multiset ℕ ↦ m.sort (· ≥ ·))
    rw [coe_rowLens_cycleType, coe_rowLens_cycleType]
    let eγ : {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n) //
        cycleClass π₁ O = γ} ≃
        {O : MulAction.orbitRel.Quotient (Subgroup.zpowers (g * π₁ * g⁻¹).right) (Fin n) //
        cycleClass (g * π₁ * g⁻¹) O = γ} :=
      { toFun := fun ⟨O, hO⟩ ↦ ⟨conjOrbitEquiv g π₁ O, by rw [cycleClass_conjOrbitEquiv, hO]⟩
        invFun := fun ⟨O', hO'⟩ ↦ ⟨(conjOrbitEquiv g π₁).symm O', by
          rw [← cycleClass_conjOrbitEquiv g π₁, (conjOrbitEquiv g π₁).apply_symm_apply, hO']⟩
        left_inv := fun ⟨O, _⟩ ↦ Subtype.ext ((conjOrbitEquiv g π₁).symm_apply_apply O)
        right_inv := fun ⟨O', _⟩ ↦ Subtype.ext ((conjOrbitEquiv g π₁).apply_symm_apply O') }
    rw [← Finset.map_univ_equiv eγ, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ ↦ (natCard_orbit_conjOrbitEquiv g π₁ x.val).symm
  · intro hct
    have hfib (γ : ConjClasses G) :
        ∃ e : {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n) //
            cycleClass π₁ O = γ} ≃
            {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₂.right) (Fin n) //
            cycleClass π₂ O = γ},
          ∀ O, Nat.card (e O).val.orbit = Nat.card O.val.orbit := by
      let _ : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n) //
          cycleClass π₁ O = γ} := Fintype.ofFinite _
      let _ : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₂.right) (Fin n) //
          cycleClass π₂ O = γ} := Fintype.ofFinite _
      exact exists_equiv_of_multiset_map_univ_eq
        (f := fun O : {O // cycleClass π₁ O = γ} ↦ Nat.card O.val.orbit)
        (g := fun O : {O // cycleClass π₂ O = γ} ↦ Nat.card O.val.orbit)
        (by rw [← coe_rowLens_cycleType, ← coe_rowLens_cycleType, hct])
    choose eγ heγ using hfib
    let E : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n) ≃
        MulAction.orbitRel.Quotient (Subgroup.zpowers π₂.right) (Fin n) :=
      (Equiv.sigmaFiberEquiv (cycleClass π₁)).symm.trans
        ((Equiv.sigmaCongrRight eγ).trans (Equiv.sigmaFiberEquiv (cycleClass π₂)))
    have hE_class (O) : cycleClass π₂ (E O) = cycleClass π₁ O :=
      (eγ (cycleClass π₁ O) ⟨O, rfl⟩).property
    have hE_card (O) : Nat.card (E O).orbit = Nat.card O.orbit :=
      heγ (cycleClass π₁ O) ⟨O, rfl⟩
    let eOrb (O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n)) :
        O.orbit ≃ (E O).orbit :=
      (orbitPointEquiv π₁.right O).symm.trans
        ((finCongr (hE_card O).symm).trans (orbitPointEquiv π₂.right (E O)))
    let τ : Equiv.Perm (Fin n) :=
      (MulAction.selfEquivSigmaOrbits' (Subgroup.zpowers π₁.right) (Fin n)).trans
        ((Equiv.sigmaCongr E eOrb).trans
          (MulAction.selfEquivSigmaOrbits' (Subgroup.zpowers π₂.right) (Fin n)).symm)
    have hτ_orb (x : Fin n) : τ x ∈ (E (Quotient.mk'' x)).orbit :=
      (eOrb (Quotient.mk'' x) ⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩).property
    have hτ_apply (O₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n))
        (y : Fin n) (hy : y ∈ O₀.orbit) : τ y = (eOrb O₀ ⟨y, hy⟩ : Fin n) := by
      have hmk : Quotient.mk'' y = O₀ := MulAction.orbitRel.Quotient.mem_orbit.mp hy
      subst hmk; rfl
    have hτ_comm (x : Fin n) : τ (π₁.right x) = π₂.right (τ x) := by
      set O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin n) := Quotient.mk'' x
      have hx : x ∈ O.orbit := MulAction.orbitRel.Quotient.mem_orbit.mpr rfl
      have hx' : π₁.right x ∈ O.orbit :=
        MulAction.orbitRel.Quotient.mapsTo_smul_orbit
          (⟨π₁.right, Subgroup.mem_zpowers π₁.right⟩ : Subgroup.zpowers π₁.right) O hx
      rw [hτ_apply O x hx, hτ_apply O (π₁.right x) hx']
      dsimp only [eOrb, Equiv.trans_apply]
      set j := (orbitPointEquiv π₁.right O).symm ⟨x, hx⟩
      have hj : (orbitPointEquiv π₁.right O j : Fin n) = x :=
        congrArg Subtype.val ((orbitPointEquiv π₁.right O).apply_symm_apply ⟨x, hx⟩)
      have hstep₁ : (orbitPointEquiv π₁.right O).symm ⟨π₁.right x, hx'⟩ =
          finRotate (Nat.card O.orbit) j := by
        apply (orbitPointEquiv π₁.right O).injective
        rw [(orbitPointEquiv π₁.right O).apply_symm_apply]
        apply Subtype.ext
        change π₁.right x = (orbitPointEquiv π₁.right O (finRotate (Nat.card O.orbit) j) : Fin n)
        rw [← hj, orbitPointEquiv_step]
      rw [hstep₁, finCongr_finRotate (hE_card O).symm j, orbitPointEquiv_step]
    set π₁' : TauCeti.WreathProduct G (Fin n) :=
      (SemidirectProduct.inr τ : TauCeti.WreathProduct G (Fin n)) * π₁ *
        (SemidirectProduct.inr τ : TauCeti.WreathProduct G (Fin n))⁻¹
    have hconj₁ : IsConj π₁ π₁' := isConj_iff.mpr ⟨SemidirectProduct.inr τ, rfl⟩
    have hright' : π₁'.right = π₂.right := Equiv.ext fun y ↦ by
      simp only [π₁', conj_right, SemidirectProduct.right_inr, Equiv.Perm.mul_apply]
      have hc := hτ_comm (τ⁻¹ y)
      rwa [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hc
    refine hconj₁.trans (isConj_of_right_eq_of_forall_isConj_cycleWord hright' fun y ↦ ?_)
    rw [← ConjClasses.mk_eq_mk_iff_isConj]
    have hy : y = (SemidirectProduct.inr τ : TauCeti.WreathProduct G (Fin n)).right (τ⁻¹ y) := by
      simp
    conv_lhs => rw [hy]
    rw [mk_cycleWord_conj_apply, ← cycleClass_mk, ← hE_class (Quotient.mk'' (τ⁻¹ y)),
      cycleClass_eq_of_mem_orbit π₂]
    simpa using hτ_orb (τ⁻¹ y)

/-! #### Surjectivity and bundled conjugacy-class equivalence -/

private lemma finRotate_pow_zero {m : ℕ} (hm : 0 < m) :
    ∀ (r : ℕ) (hr : r < m), (finRotate m ^ r) ⟨0, hm⟩ = ⟨r, hr⟩
  | 0, _ => rfl
  | r + 1, hr => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_pow_zero (Nat.succ_pos k) r (by omega)]
    have hne : (⟨r, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega
    ext; rw [coe_finRotate_of_ne_last hne]

private lemma compositionPerm_pow_embedding_zero {n : ℕ} (μ : Composition n) (i : Fin μ.length)
    (r : ℕ) (hr : r < μ.blocksFun i) :
    (compositionPerm μ ^ r) (μ.embedding i ⟨0, μ.one_le_blocksFun i⟩) = μ.embedding i ⟨r, hr⟩ := by
  have hhom : compositionPerm μ ^ r = μ.blocksFinEquiv.permCongr
      ((Equiv.Perm.sigmaCongrRight fun k ↦ finRotate (μ.blocksFun k)) ^ r) := by
    simpa [compositionPerm_def] using (map_pow μ.blocksFinEquiv.permCongrHom
      (Equiv.Perm.sigmaCongrRight fun k ↦ finRotate (μ.blocksFun k)) r).symm
  have hsigma (s : ℕ) (p : Σ k : Fin μ.length, Fin (μ.blocksFun k)) :
      ((Equiv.Perm.sigmaCongrRight fun k ↦ finRotate (μ.blocksFun k)) ^ s) p =
        ⟨p.1, (finRotate (μ.blocksFun p.1) ^ s) p.2⟩ := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.sigmaCongrRight_apply,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  change (compositionPerm μ ^ r) (μ.blocksFinEquiv ⟨i, ⟨0, μ.one_le_blocksFun i⟩⟩) = _
  rw [hhom, Equiv.permCongr_apply, Equiv.symm_apply_apply, hsigma,
    finRotate_pow_zero (μ.one_le_blocksFun i) r hr]; rfl

private lemma cycleWord_composition_single {n : ℕ} (μ : Composition n) (g : Fin μ.length → G)
    (i : Fin μ.length) :
    TauCeti.WreathProduct.cycleWord
        (⟨fun x ↦ if (μ.invEmbedding x : ℕ) = 0 then g (μ.index x) else 1,
          compositionPerm μ⟩ : TauCeti.WreathProduct G (Fin n))
      (μ.embedding i ⟨0, μ.one_le_blocksFun i⟩) = g i := by
  set f : Fin n → G := fun x ↦ if (μ.invEmbedding x : ℕ) = 0 then g (μ.index x) else 1
  set π : TauCeti.WreathProduct G (Fin n) := ⟨f, compositionPerm μ⟩
  set x₀ := μ.embedding i ⟨0, μ.one_le_blocksFun i⟩
  have hc := isCycleOrdering_compositionCycles μ π rfl
  have hx₀_mem : x₀ ∈ compositionCycles μ i :=
    (mem_compositionCycles μ i x₀).mpr ⟨⟨0, μ.one_le_blocksFun i⟩, rfl⟩
  have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers π.right) x₀) = μ.blocksFun i := by
    rw [← hc.coe_eq_orbit hx₀_mem, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      card_compositionCycles]
  have hm_ne : μ.blocksFun i ≠ 0 := by have := μ.one_le_blocksFun i; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  rw [TauCeti.WreathProduct.cycleWord_def, hcard, hk, List.range_succ_eq_map, List.reverse_cons,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  have h0 : π.left ((π.right ^ 0) x₀) = g i := by simp [π, f, x₀]
  have hrest : (((List.map Nat.succ (List.range k)).reverse.map
      fun r ↦ π.left ((π.right ^ r) x₀)).prod) = 1 := by
    apply List.prod_eq_one
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_reverse, List.mem_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    have hq_lt : q + 1 < μ.blocksFun i := by rw [List.mem_range] at hq; omega
    rw [compositionPerm_pow_embedding_zero μ i (q + 1) hq_lt]
    simp [π, f]
  rw [hrest, h0, one_mul]

private lemma list_filter_flatMap_rowLens {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (κ : α → YoungDiagram) {a : α} (ha : a ∈ l) :
    ((l.flatMap fun γ ↦ (κ γ).rowLens.map fun m ↦ (γ, m)).filter fun p ↦ p.1 = a).map
      Prod.snd = (κ a).rowLens := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.filter_append, List.map_append]
    rcases List.mem_cons.mp ha with rfl | hbs
    · have hhead : (((κ a).rowLens.map fun m ↦ (a, m)).filter fun p ↦ p.1 = a) =
          (κ a).rowLens.map fun m ↦ (a, m) :=
        List.filter_eq_self.mpr fun p hp ↦ by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp; simp
      have htail : ((bs.flatMap fun γ ↦ (κ γ).rowLens.map fun m ↦ (γ, m)).filter
          fun p ↦ p.1 = a) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp ↦ by
          obtain ⟨γ, hγ, hpγ⟩ := List.mem_flatMap.mp hp
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp hpγ
          simp only [decide_eq_true_eq]; exact fun h ↦ hl.1 (h ▸ hγ)
      rw [hhead, htail, List.map_nil, List.append_nil, List.map_map]; simp
    · have hhead : (((κ b).rowLens.map fun m ↦ (b, m)).filter fun p ↦ p.1 = a) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp ↦ by
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp
          simp only [decide_eq_true_eq]; exact fun h ↦ hl.1 (h ▸ hbs)
      rw [hhead, List.map_nil, List.nil_append]
      exact ih hl.2 hbs

private lemma sum_flatMap_rowLens {α : Type*} (l : List α) (κ : α → YoungDiagram) :
    (l.flatMap fun γ ↦ (κ γ).rowLens).sum = (l.map fun γ ↦ (κ γ).card).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.flatMap_cons, List.sum_append, YoungDiagram.sum_rowLens_eq_card, List.map_cons,
      List.sum_cons, ih]

/-- Every family `κ : ConjClasses G → YoungDiagram` satisfying
`∑ᶠ γ : ConjClasses G, (κ γ).card = n` is `cycleType π` for some
`π : TauCeti.WreathProduct G (Fin n)`. -/
theorem exists_cycleType_eq_of_finsum [Finite G] {n : ℕ} (κ : ConjClasses G → YoungDiagram)
    (hκ : ∑ᶠ γ : ConjClasses G, (κ γ).card = n) :
    ∃ π : TauCeti.WreathProduct G (Fin n), cycleType π = κ := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hκ
  set clsList : List (ConjClasses G) := (Finset.univ : Finset (ConjClasses G)).toList
  have hcls_nodup : clsList.Nodup := Finset.nodup_toList _
  have hcls_mem (γ : ConjClasses G) : γ ∈ clsList := Finset.mem_toList.mpr (Finset.mem_univ γ)
  set L : List (ConjClasses G × ℕ) :=
    clsList.flatMap fun γ ↦ (κ γ).rowLens.map fun m ↦ (γ, m)
  have hL_pos {m : ℕ} (hm : m ∈ L.map Prod.snd) : 0 < m := by
    obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨γ', -, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨m', hm', heq⟩ := List.mem_map.mp hp'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact (κ γ').pos_of_mem_rowLens m' hm'
  have hL_sum : (L.map Prod.snd).sum = n := by
    have hmap : L.map Prod.snd = clsList.flatMap fun γ ↦ (κ γ).rowLens := by
      simp [L, List.map_flatMap, List.map_map]
    rw [hmap, sum_flatMap_rowLens, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList,
      ← Finset.sum_eq_multiset_sum, hκ]
  let μ : Composition n := ⟨L.map Prod.snd, hL_pos, hL_sum⟩
  have hlen : μ.length = L.length := List.length_map _
  let clsAt : Fin μ.length → ConjClasses G := fun i ↦ (L[i.val]'(hlen ▸ i.isLt)).1
  let g : Fin μ.length → G := fun i ↦ (ConjClasses.exists_rep (clsAt i)).choose
  have hg (i) : ConjClasses.mk (g i) = clsAt i := (ConjClasses.exists_rep (clsAt i)).choose_spec
  set π : TauCeti.WreathProduct G (Fin n) :=
    ⟨fun x ↦ if (μ.invEmbedding x : ℕ) = 0 then g (μ.index x) else 1, compositionPerm μ⟩
  have hc : IsCycleOrdering π (compositionCycles μ) := isCycleOrdering_compositionCycles μ π rfl
  let e := cycleOrderingEquiv π ⟨compositionCycles μ, hc⟩
  have he_class (i : Fin μ.length) : cycleClass π (e i) = clsAt i := by
    rw [← orderedCycleClass_def,
      orderedCycleClass_eq_mk_cycleWord π hc
        ((mem_compositionCycles μ i _).mpr ⟨⟨0, μ.one_le_blocksFun i⟩, rfl⟩),
      cycleWord_composition_single μ g i, hg]
  have he_card (i : Fin μ.length) : Nat.card (e i).orbit = (L[i.val]'(hlen ▸ i.isLt)).2 := by
    have hsymm : (cycleOrderingEquiv π).symm e = ⟨compositionCycles μ, hc⟩ :=
      (cycleOrderingEquiv π).symm_apply_apply _
    have hc_eq := card_cycleOrderingEquiv_symm π e i
    rw [hsymm, card_compositionCycles] at hc_eq
    exact hc_eq.symm.trans (by simp [μ, Composition.blocksFun])
  refine ⟨π, funext fun γ₀ ↦ ?_⟩
  let _ : Fintype {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
      cycleClass π O = γ₀} := Fintype.ofFinite _
  apply YoungDiagram.equivListRowLens.injective; ext1
  simp only [YoungDiagram.equivListRowLens_apply_coe]
  rw [← YoungDiagram.sort_coe_rowLens (cycleType π γ₀), ← YoungDiagram.sort_coe_rowLens (κ γ₀)]
  apply congrArg (fun m : Multiset ℕ ↦ m.sort (· ≥ ·))
  rw [coe_rowLens_cycleType]
  let eSub : {i : Fin μ.length // clsAt i = γ₀} ≃
      {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
        cycleClass π O = γ₀} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨e i, (he_class i).trans hi⟩
      invFun := fun ⟨O, hO⟩ ↦ ⟨e.symm O, by rw [← he_class, e.apply_symm_apply, hO]⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i)
      right_inv := fun ⟨O, _⟩ ↦ Subtype.ext (e.apply_symm_apply O) }
  have hmap_sub :
      ((Finset.univ : Finset
          {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π.right) (Fin n) //
            cycleClass π O = γ₀}).val.map fun O ↦ Nat.card O.val.orbit) =
      ((Finset.univ : Finset {i : Fin μ.length // clsAt i = γ₀}).val.map
        fun i ↦ (L[i.val.val]'(hlen ▸ i.val.isLt)).2) := by
    rw [← Finset.map_univ_equiv eSub, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ ↦ he_card x.val
  let emb : {i : Fin μ.length // clsAt i = γ₀} ↪ Fin μ.length :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have himg : ((Finset.univ : Finset {i : Fin μ.length // clsAt i = γ₀}).map emb) =
      (Finset.univ : Finset (Fin μ.length)).filter (fun i ↦ clsAt i = γ₀) := by ext i; simp [emb]
  have huniv_sub :
      ((Finset.univ : Finset {i : Fin μ.length // clsAt i = γ₀}).val.map
        fun i ↦ (L[i.val.val]'(hlen ▸ i.val.isLt)).2) =
      (((Finset.univ : Finset (Fin μ.length)).filter fun i ↦ clsAt i = γ₀).val.map
        fun i ↦ (L[i.val]'(hlen ▸ i.isLt)).2) := by
    rw [← himg, Finset.map_val, Multiset.map_map]; rfl
  have huniv_eq : (Finset.univ : Finset (Fin μ.length)) = (List.finRange μ.length).toFinset := by
    ext i; simp
  have huniv_val : (Finset.univ : Finset (Fin μ.length)).val =
      (List.finRange μ.length : Multiset (Fin μ.length)) := by
    rw [huniv_eq, List.toFinset_val, (List.nodup_finRange _).dedup]
  have hofFn : (List.finRange μ.length).map (fun i ↦ L[i.val]'(hlen ▸ i.isLt)) = L :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
  have hfilt :
      (((List.finRange μ.length : Multiset (Fin μ.length)).filter fun i ↦ clsAt i = γ₀).map
        fun i ↦ (L[i.val]'(hlen ▸ i.isLt)).2) =
      (((L.filter fun p ↦ p.1 = γ₀).map Prod.snd) : Multiset ℕ) := by
    conv_rhs => rw [← hofFn]
    rw [List.filter_map, List.map_map, Multiset.filter_coe, Multiset.map_coe]; rfl
  rw [hmap_sub, huniv_sub, Finset.filter_val, huniv_val, hfilt,
    list_filter_flatMap_rowLens clsList hcls_nodup κ (hcls_mem γ₀)]

/-- Surjectivity of `RepresentationTheory.WreathProduct.cycleType` onto Young-diagram families of
total weight `n`. -/
theorem exists_cycleType_eq [Finite G] [Fintype (ConjClasses G)] {n : ℕ}
    (κ : ConjClasses G → YoungDiagram) (hκ : ∑ γ : ConjClasses G, (κ γ).card = n) :
    ∃ π : TauCeti.WreathProduct G (Fin n), cycleType π = κ :=
  exists_cycleType_eq_of_finsum κ (by rwa [finsum_eq_sum_of_fintype])

/-- Conjugacy-class level colored cycle-type map descending
`RepresentationTheory.WreathProduct.cycleType` to
`ConjClasses (TauCeti.WreathProduct G (Fin n))`. -/
noncomputable def conjClassCycleType {n : ℕ} :
    ConjClasses (TauCeti.WreathProduct G (Fin n)) → ConjClasses G → YoungDiagram :=
  Quotient.lift cycleType fun _ _ h ↦ isConj_iff_cycleType_eq.mp h

/-- Unfolding identity for `RepresentationTheory.WreathProduct.conjClassCycleType`. -/
theorem conjClassCycleType_def {n : ℕ} :
    (conjClassCycleType :
      ConjClasses (TauCeti.WreathProduct G (Fin n)) → ConjClasses G → YoungDiagram) =
      Quotient.lift cycleType (fun _ _ h ↦ isConj_iff_cycleType_eq.mp h) := (rfl)

/-- Evaluating `conjClassCycleType` on `ConjClasses.mk π` recovers `cycleType π`. -/
@[simp, grind =]
theorem conjClassCycleType_mk {n : ℕ} (π : TauCeti.WreathProduct G (Fin n)) :
    conjClassCycleType (ConjClasses.mk π) = cycleType π := (rfl)

end CycleType

section ConjClassesEquiv

/-- **Bundled conjugacy classification equivalence**: conjugacy classes of
`TauCeti.WreathProduct G (Fin n)` stand in canonical bijection with families
`κ : ConjClasses G → YoungDiagram` of total weight `∑ γ : ConjClasses G, (κ γ).card = n`. -/
noncomputable def conjClassesEquivCycleType (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] (n : ℕ) :
    ConjClasses (TauCeti.WreathProduct G (Fin n)) ≃
      {κ : ConjClasses G → YoungDiagram // ∑ γ : ConjClasses G, (κ γ).card = n} :=
  Equiv.ofBijective
    (fun C ↦ ⟨conjClassCycleType C, by
      obtain ⟨π, rfl⟩ := ConjClasses.exists_rep C; exact sum_card_cycleType π⟩)
    ⟨fun C₁ C₂ h ↦ by
      obtain ⟨π₁, rfl⟩ := ConjClasses.exists_rep C₁
      obtain ⟨π₂, rfl⟩ := ConjClasses.exists_rep C₂
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff_cycleType_eq.mpr (congrArg Subtype.val h)),
     fun ⟨κ, hκ⟩ ↦ by
      obtain ⟨π, rfl⟩ := exists_cycleType_eq κ hκ; exact ⟨ConjClasses.mk π, rfl⟩⟩

/-- Forward evaluation of `conjClassesEquivCycleType G n` on `ConjClasses.mk π`. -/
@[simp]
theorem conjClassesEquivCycleType_apply (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] (n : ℕ) (π : TauCeti.WreathProduct G (Fin n)) :
    conjClassesEquivCycleType G n (ConjClasses.mk π) =
      ⟨cycleType π, sum_card_cycleType π⟩ := (rfl)

/-- Applying `conjClassCycleType` to `(conjClassesEquivCycleType G n).symm κ` recovers `κ.1`. -/
@[simp]
theorem conjClassCycleType_conjClassesEquivCycleType_symm_apply (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] (n : ℕ)
    (κ : {κ : ConjClasses G → YoungDiagram // ∑ γ : ConjClasses G, (κ γ).card = n}) :
    conjClassCycleType ((conjClassesEquivCycleType G n).symm κ) = κ.val :=
  congrArg Subtype.val ((conjClassesEquivCycleType G n).apply_symm_apply κ)

/-- Inverse evaluation of `(conjClassesEquivCycleType G n).symm` on `⟨cycleType π, _⟩`. -/
@[simp]
theorem conjClassesEquivCycleType_symm_mk (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] (n : ℕ) (π : TauCeti.WreathProduct G (Fin n)) :
    (conjClassesEquivCycleType G n).symm ⟨cycleType π, sum_card_cycleType π⟩ =
      ConjClasses.mk π :=
  (conjClassesEquivCycleType G n).symm_apply_apply (ConjClasses.mk π)

end ConjClassesEquiv

/-! ### 2. Non-trivial positive and negative conjugacy witnesses on `S_2 ≀ S_2` -/

section Witnesses

private lemma swap_bool_orbit_fin_two (σ : Equiv.Perm (Fin 2)) (hσ : σ = Equiv.swap 0 1)
    (x : Fin 2) : MulAction.orbit (Subgroup.zpowers σ) x = Set.univ := by
  subst hσ; ext y; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
  fin_cases x <;> fin_cases y
  · exact ⟨1, rfl⟩
  · exact ⟨⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩, rfl⟩
  · exact ⟨⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩, rfl⟩
  · exact ⟨1, rfl⟩

private lemma cycleWord_swap_base_zero :
    let τ : Equiv.Perm Bool := Equiv.swap false true
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let π₁ : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2) :=
      ⟨fun i ↦ if i = 0 then τ else 1, σ⟩
    π₁.cycleWord 0 = τ := by
  intro τ σ π₁
  have hc : Nat.card (MulAction.orbit (Subgroup.zpowers π₁.right) (0 : Fin 2)) = 2 := by
    rw [swap_bool_orbit_fin_two π₁.right rfl 0, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  rw [TauCeti.WreathProduct.cycleWord_def, hc, show (List.range 2).reverse = [1, 0] from rfl,
    List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
    show π₁.left ((π₁.right ^ 1) 0) = 1 by decide, show π₁.left ((π₁.right ^ 0) 0) = τ by decide,
    one_mul]

/-- **Positive non-trivial conjugacy witness** on
`TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)`:
`((0 ↦ swap false true, 1 ↦ 1), swap 0 1)` and `((0 ↦ 1, 1 ↦ swap false true), swap 0 1)` are
distinct elements that are conjugate and have equal colored cycle types. -/
theorem isConj_swap_base_witness :
    let τ : Equiv.Perm Bool := Equiv.swap false true
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let π₁ : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2) :=
      ⟨fun i ↦ if i = 0 then τ else 1, σ⟩
    let π₂ : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2) :=
      ⟨fun i ↦ if i = 1 then τ else 1, σ⟩
    π₁ ≠ π₂ ∧ IsConj π₁ π₂ ∧ cycleType π₁ = cycleType π₂ := by
  intro τ σ π₁ π₂
  have hne : π₁ ≠ π₂ := fun h ↦ by
    have hf := Equiv.Perm.ext_iff.mp (congrFun (congrArg SemidirectProduct.left h) 0) false
    simp [π₁, π₂, τ] at hf
  have hconj : IsConj π₁ π₂ := isConj_iff.mpr ⟨SemidirectProduct.inr σ,
    SemidirectProduct.ext (funext fun i ↦ by fin_cases i <;> simp [π₁, π₂, σ, Equiv.Perm.smul_def])
      (by ext i; fin_cases i <;> simp [π₁, π₂, σ])⟩
  exact ⟨hne, hconj, isConj_iff_cycleType_eq.mp hconj⟩

/-- **Negative conjugacy separation witness (same top permutation, distinct cycle color)**:
in `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)`,
`((0 ↦ swap false true, 1 ↦ 1), swap 0 1)` and `SemidirectProduct.inr (swap 0 1)` share the top
permutation `swap 0 1` yet are not conjugate. -/
theorem not_isConj_same_right_witness :
    let τ : Equiv.Perm Bool := Equiv.swap false true
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let π₁ : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2) :=
      ⟨fun i ↦ if i = 0 then τ else 1, σ⟩
    let π₀ : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2) := SemidirectProduct.inr σ
    π₁.right = π₀.right ∧ ¬ IsConj π₁ π₀ := by
  intro τ σ π₁ π₀
  refine ⟨rfl, fun hconj ↦ ?_⟩
  have hct := congrFun (isConj_iff_cycleType_eq.mp hconj) (ConjClasses.mk τ)
  have hτ_ne : ConjClasses.mk τ ≠ ConjClasses.mk (1 : Equiv.Perm Bool) := fun h ↦ by
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
    rw [mul_one, mul_inv_cancel] at hc
    have hf := Equiv.Perm.ext_iff.mp hc false
    simp [τ] at hf
  rw [cycleType_inr_of_ne σ hτ_ne] at hct
  have hcard0 : (cycleType π₁ (ConjClasses.mk τ)).card = 0 := by rw [hct]; rfl
  rw [card_cycleType] at hcard0
  have : Nonempty {x : Fin 2 // ConjClasses.mk (π₁.cycleWord x) = ConjClasses.mk τ} :=
    ⟨⟨0, by rw [cycleWord_swap_base_zero]⟩⟩
  have hpos : 0 < Nat.card {x : Fin 2 // ConjClasses.mk (π₁.cycleWord x) = ConjClasses.mk τ} :=
    Nat.card_pos
  omega

/-- **Negative conjugacy separation witness (same nontrivial cycle color, distinct diagram shape)**:
in `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)`, `π₁ = ((0 ↦ τ, 1 ↦ 1), swap 0 1)` (single
colored `2`-cycle of shape `(2)`) and `π₂ = ((0 ↦ τ, 1 ↦ τ), 1)` (two colored `1`-cycles of shape
`(1, 1)`) both concentrate all `2` cells at `ConjClasses.mk τ`, yet have distinct Young diagrams at
`ConjClasses.mk τ` and are not conjugate. -/
theorem not_isConj_same_color_diff_shape_witness :
    let τ : Equiv.Perm Bool := Equiv.swap false true
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let π₁ : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2) :=
      ⟨fun i ↦ if i = 0 then τ else 1, σ⟩
    let π₂ : TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2) := ⟨fun _ ↦ τ, 1⟩
    (cycleType π₁ (ConjClasses.mk τ)).card = 2 ∧
    (cycleType π₂ (ConjClasses.mk τ)).card = 2 ∧
    cycleType π₁ (ConjClasses.mk τ) ≠ cycleType π₂ (ConjClasses.mk τ) ∧
    ¬ IsConj π₁ π₂ := by
  intro τ σ π₁ π₂
  have horb₁ := swap_bool_orbit_fin_two π₁.right rfl
  have hword₁ (x : Fin 2) : ConjClasses.mk (π₁.cycleWord x) = ConjClasses.mk τ := by
    rw [mk_cycleWord_eq_of_mem_orbit π₁ (by rw [horb₁ 0]; trivial : x ∈ _),
      cycleWord_swap_base_zero]
  have horb₂ (x : Fin 2) : MulAction.orbit (Subgroup.zpowers π₂.right) x = {x} :=
    Equiv.Perm.orbit_zpowers_eq_singleton 1 rfl
  have hword₂ (x : Fin 2) : π₂.cycleWord x = τ := by
    have hc : Nat.card (MulAction.orbit (Subgroup.zpowers π₂.right) x) = 1 := by
      rw [horb₂ x, Nat.card_coe_set_eq, Set.ncard_singleton]
    rw [TauCeti.WreathProduct.cycleWord_def, hc]; simp [π₂]
  have hcard₁ : (cycleType π₁ (ConjClasses.mk τ)).card = 2 := by
    rw [card_cycleType]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hword₁)).trans (Nat.card_fin 2)
  have hcard₂ : (cycleType π₂ (ConjClasses.mk τ)).card = 2 := by
    rw [card_cycleType]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ by rw [hword₂])).trans (Nat.card_fin 2)
  have hshape_ne : cycleType π₁ (ConjClasses.mk τ) ≠ cycleType π₂ (ConjClasses.mk τ) := by
    classical
    have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin 2)) :=
      Finite.of_surjective (Quotient.mk'' : Fin 2 → _) Quotient.mk''_surjective
    have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers π₂.right) (Fin 2)) :=
      Finite.of_surjective (Quotient.mk'' : Fin 2 → _) Quotient.mk''_surjective
    let _ := Fintype.ofFinite
      {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin 2) //
        cycleClass π₁ O = ConjClasses.mk τ}
    let _ := Fintype.ofFinite
      {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₂.right) (Fin 2) //
        cycleClass π₂ O = ConjClasses.mk τ}
    intro heq
    have hm := congrArg (fun μ : YoungDiagram ↦ (μ.rowLens : Multiset ℕ)) heq
    rw [coe_rowLens_cycleType, coe_rowLens_cycleType] at hm
    have hmem2 : (2 : ℕ) ∈
        (Finset.univ : Finset
          {O : MulAction.orbitRel.Quotient (Subgroup.zpowers π₁.right) (Fin 2) //
            cycleClass π₁ O = ConjClasses.mk τ}).val.map (fun O ↦ Nat.card O.val.orbit) :=
      Multiset.mem_map.mpr ⟨⟨Quotient.mk'' 0, by rw [cycleClass_mk, hword₁ 0]⟩, Finset.mem_univ _,
        by rw [MulAction.orbitRel.Quotient.orbit_mk, horb₁ 0, Nat.card_coe_set_eq, Set.ncard_univ,
          Nat.card_fin]⟩
    rw [hm, Multiset.mem_map] at hmem2
    rcases hmem2 with ⟨O, _, hO2⟩
    obtain ⟨x, hx⟩ := O.val.nonempty_orbit
    rw [← MulAction.orbitRel.Quotient.mem_orbit.mp hx, MulAction.orbitRel.Quotient.orbit_mk,
      horb₂ x, Nat.card_coe_set_eq, Set.ncard_singleton] at hO2
    omega
  exact ⟨hcard₁, hcard₂, hshape_ne,
    fun hconj ↦ hshape_ne (congrFun (isConj_iff_cycleType_eq.mp hconj) (ConjClasses.mk τ))⟩

end Witnesses

end RepresentationTheory.WreathProduct

/-! ### Backward-compatibility shims -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.WreathProduct

/-- Compat shim for `RepresentationTheory.WreathProduct.cyclePartsMultiset`. -/
noncomputable abbrev cyclePartsMultiset {G : Type*} [Group G] {n : ℕ}
    (π : TauCeti.WreathProduct G (Fin n)) (γ : ConjClasses G) : Multiset ℕ :=
  RepresentationTheory.WreathProduct.cyclePartsMultiset π γ

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleClassPartition`. -/
noncomputable abbrev cycleClassPartition {G : Type*} [Group G] {n : ℕ}
    (π : TauCeti.WreathProduct G (Fin n)) (γ : ConjClasses G) :
    (cyclePartsMultiset π γ).sum.Partition :=
  RepresentationTheory.WreathProduct.cycleClassPartition π γ

/-- Compat shim for `RepresentationTheory.WreathProduct.parts_cycleClassPartition`. -/
alias parts_cycleClassPartition :=
  RepresentationTheory.WreathProduct.parts_cycleClassPartition

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleType`. -/
noncomputable abbrev cycleType {G : Type*} [Group G] {n : ℕ}
    (π : TauCeti.WreathProduct G (Fin n)) : ConjClasses G → YoungDiagram :=
  RepresentationTheory.WreathProduct.cycleType π

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleType_def`. -/
alias cycleType_def := RepresentationTheory.WreathProduct.cycleType_def

/-- Compat shim for `RepresentationTheory.WreathProduct.coe_rowLens_cycleType`. -/
alias coe_rowLens_cycleType := RepresentationTheory.WreathProduct.coe_rowLens_cycleType

/-- Compat shim for `RepresentationTheory.WreathProduct.card_cycleType`. -/
alias card_cycleType := RepresentationTheory.WreathProduct.card_cycleType

/-- Compat shim for `RepresentationTheory.WreathProduct.finsum_card_cycleType`. -/
alias finsum_card_cycleType := RepresentationTheory.WreathProduct.finsum_card_cycleType

/-- Compat shim for `RepresentationTheory.WreathProduct.sum_card_cycleType`. -/
alias sum_card_cycleType := RepresentationTheory.WreathProduct.sum_card_cycleType

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleType_inr_mk_one`. -/
alias cycleType_inr_mk_one := RepresentationTheory.WreathProduct.cycleType_inr_mk_one

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleType_inr_of_ne`. -/
alias cycleType_inr_of_ne := RepresentationTheory.WreathProduct.cycleType_inr_of_ne

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleType_inr`. -/
alias cycleType_inr := RepresentationTheory.WreathProduct.cycleType_inr

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleType_one_mk_one`. -/
alias cycleType_one_mk_one := RepresentationTheory.WreathProduct.cycleType_one_mk_one

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleType_one_of_ne`. -/
alias cycleType_one_of_ne := RepresentationTheory.WreathProduct.cycleType_one_of_ne

/-- Compat shim for `RepresentationTheory.WreathProduct.cycleType_one`. -/
alias cycleType_one := RepresentationTheory.WreathProduct.cycleType_one

/-- Compat shim for `RepresentationTheory.WreathProduct.isConj_iff_cycleType_eq`. -/
alias isConj_iff_cycleType_eq :=
  RepresentationTheory.WreathProduct.isConj_iff_cycleType_eq

/-- Compat shim for `RepresentationTheory.WreathProduct.exists_cycleType_eq_of_finsum`. -/
alias exists_cycleType_eq_of_finsum :=
  RepresentationTheory.WreathProduct.exists_cycleType_eq_of_finsum

/-- Compat shim for `RepresentationTheory.WreathProduct.exists_cycleType_eq`. -/
alias exists_cycleType_eq := RepresentationTheory.WreathProduct.exists_cycleType_eq

/-- Compat shim for `RepresentationTheory.WreathProduct.conjClassCycleType`. -/
noncomputable abbrev conjClassCycleType {G : Type*} [Group G] {n : ℕ} :
    ConjClasses (TauCeti.WreathProduct G (Fin n)) → ConjClasses G → YoungDiagram :=
  RepresentationTheory.WreathProduct.conjClassCycleType (G := G) (n := n)

/-- Compat shim for `RepresentationTheory.WreathProduct.conjClassCycleType_def`. -/
alias conjClassCycleType_def := RepresentationTheory.WreathProduct.conjClassCycleType_def

/-- Compat shim for `RepresentationTheory.WreathProduct.conjClassCycleType_mk`. -/
alias conjClassCycleType_mk := RepresentationTheory.WreathProduct.conjClassCycleType_mk

/-- Compat shim for `RepresentationTheory.WreathProduct.conjClassesEquivCycleType`. -/
noncomputable abbrev conjClassesEquivCycleType (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] (n : ℕ) :
    ConjClasses (TauCeti.WreathProduct G (Fin n)) ≃
      {κ : ConjClasses G → YoungDiagram // ∑ γ : ConjClasses G, (κ γ).card = n} :=
  RepresentationTheory.WreathProduct.conjClassesEquivCycleType G n

/-- Compat shim for `RepresentationTheory.WreathProduct.conjClassesEquivCycleType_apply`. -/
alias conjClassesEquivCycleType_apply :=
  RepresentationTheory.WreathProduct.conjClassesEquivCycleType_apply

/-- Compat shim for
`RepresentationTheory.WreathProduct.conjClassCycleType_conjClassesEquivCycleType_symm_apply`. -/
alias conjClassCycleType_conjClassesEquivCycleType_symm_apply :=
  RepresentationTheory.WreathProduct.conjClassCycleType_conjClassesEquivCycleType_symm_apply

/-- Compat shim for `RepresentationTheory.WreathProduct.conjClassesEquivCycleType_symm_mk`. -/
alias conjClassesEquivCycleType_symm_mk :=
  RepresentationTheory.WreathProduct.conjClassesEquivCycleType_symm_mk

/-- Compat shim for `RepresentationTheory.WreathProduct.isConj_swap_base_witness`. -/
alias isConj_swap_base_witness :=
  RepresentationTheory.WreathProduct.isConj_swap_base_witness

/-- Compat shim for `RepresentationTheory.WreathProduct.not_isConj_same_right_witness`. -/
alias not_isConj_same_right_witness :=
  RepresentationTheory.WreathProduct.not_isConj_same_right_witness

/-- Compat shim for
`RepresentationTheory.WreathProduct.not_isConj_same_color_diff_shape_witness`. -/
alias not_isConj_same_color_diff_shape_witness :=
  RepresentationTheory.WreathProduct.not_isConj_same_color_diff_shape_witness

end TauCeti.WreathProduct
