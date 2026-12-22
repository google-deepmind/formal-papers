module

public import PaperLib.Order.Lattice.Orthoposet.ConcreteLogic
public import PaperLib.Order.Lattice.Orthoposet.Constructions
public import Mathlib.MeasureTheory.PiSystem

/-!
# Dynkin Systems, Direct Products, and Even-Cardinality Concrete Logics

Concrete logics sit inside a strict structural hierarchy ranging from countably disjoint-complete
Dynkin `λ`-systems and concrete Boolean set-algebras down to lattice-ordered non-Boolean concrete
logics and symmetric-difference-closed concrete orthomodular posets that fail to be lattices.

This module develops three structural families on `PaperLib.ConcreteLogic`:

1. **Dynkin `λ`-systems (`PaperLib.MeasurableSpace.DynkinSystem.toConcreteLogic`)**:
   - Equivalence of `MeasurableSpace.DynkinSystem P` with subset families containing `Set.univ`
     and closed under nested set differences `B \ A` (`A ⊆ B`) and countable monotone unions
     (`PaperLib.MeasurableSpace.DynkinSystem.ofUnivDiffMonotoneUnion`,
     `PaperLib.MeasurableSpace.DynkinSystem.exists_dynkinSystem_iff_univ_diff_monotone_iUnion`).
   - Induced concrete logic `d.toConcreteLogic`, countable pairwise-disjoint suprema
     `PaperLib.MeasurableSpace.DynkinSystem.isLUB_iUnion_toConcreteLogic`, and the equivalence
     between binary intersection closure and arising from a `MeasurableSpace P`
     (`PaperLib.MeasurableSpace.DynkinSystem.inter_closed_iff_exists_measurableSpace`).
2. **Direct products on disjoint unions (`PaperLib.ConcreteLogic.sumProd`,
   `PaperLib.ConcreteLogic.sigmaProd`)**:
   - Direct product concrete logic `L₁.sumProd L₂` on `P₁ ⊕ P₂`, bundled constructor
     `PaperLib.ConcreteLogic.sumPair`, coordinate projections `PaperLib.ConcreteLogic.sumInlProj`
     and `PaperLib.ConcreteLogic.sumInrProj`, orthoposet isomorphism
     `PaperLib.ConcreteLogic.sumProdIso` with `L₁ × L₂`, permanence `iff` theorems for
     `IsLatticeOrdered`, `IsSymmDiffClosed`, and `IsBooleanSetAlgebra`, and indexed direct
     products `PaperLib.ConcreteLogic.sigmaProd`.
3. **The even-cardinality hierarchy `E_{2n}`, `E_4`, and `E_6`
   (`PaperLib.ConcreteLogic.evenCard`)**:
   - Symmetric-difference-closed concrete logic `evenCard n` of even-cardinality subsets of
     `Fin (2 * n)` (`PaperLib.ConcreteLogic.isSymmDiffClosed_evenCard`), cardinality formula
     `PaperLib.ConcreteLogic.natCard_evenCard` (`2 ^ (2 * n - 1)` for `1 ≤ n`), and Boolean base
     cases `n = 0, 1`.
   - Structure of `E_4` (`evenCard 2`): cardinality `8`, orthoposet isomorphism
     `PaperLib.ConcreteLogic.evenCardTwoIsoMO3` with `ModularM (Fin 3 ⊕ Fin 3)`, lattice-orderedness
     `PaperLib.ConcreteLogic.isLatticeOrdered_evenCard_two`, failure of union closure and
     distributivity, and `PaperLib.ConcreteLogic.not_isBooleanSetAlgebra_evenCard_two`.
   - Structure of `E_6` (`evenCard 3`, cardinality `32`) and general `E_{2n}` for `3 ≤ n`:
     explicit pairs without least upper bounds
     (`PaperLib.ConcreteLogic.not_exists_isLUB_pair_evenCard`) or greatest lower bounds
     (`PaperLib.ConcreteLogic.not_exists_isGLB_compl_pair_evenCard`), yielding
     `PaperLib.ConcreteLogic.not_isLatticeOrdered_evenCard_of_three_le` and complete `iff`
     classifications across all `n`.

## Main definitions

- `PaperLib.MeasurableSpace.DynkinSystem.ofUnivDiffMonotoneUnion`,
  `PaperLib.MeasurableSpace.DynkinSystem.toConcreteLogic`: monotone-difference constructor for
  Dynkin `λ`-systems and canonical concrete logic induced by a Dynkin system.
- `PaperLib.ConcreteLogic.sumProd`, `PaperLib.ConcreteLogic.sumPair`,
  `PaperLib.ConcreteLogic.sumInlProj`, `PaperLib.ConcreteLogic.sumInrProj`,
  `PaperLib.ConcreteLogic.sumProdIso`, `PaperLib.ConcreteLogic.sigmaProd`,
  `PaperLib.ConcreteLogic.sigmaProj`: binary and indexed direct products of concrete logics on
  disjoint unions, coordinate projections, and product orthoposet isomorphism.
- `PaperLib.ConcreteLogic.evenCard`, `PaperLib.ConcreteLogic.mo3AtomSet`,
  `PaperLib.ConcreteLogic.mo3ToEvenCardTwo`, `PaperLib.ConcreteLogic.evenCardTwoIsoMO3`:
  even-cardinality concrete logics `E_{2n}` and explicit isomorphism `E_4 ≃ MO_3`.

## Main results

- `PaperLib.MeasurableSpace.DynkinSystem`: `has_iUnion_of_monotone`,
  `exists_dynkinSystem_iff_univ_diff_monotone_iUnion`, `isLUB_iUnion_toConcreteLogic`,
  `inter_closed_iff_exists_measurableSpace`, and
  `isBooleanSetAlgebra_toConcreteLogic_iff_exists_measurableSpace` — monotone-difference
  characterization of Dynkin `λ`-systems, countable disjoint suprema, and the `σ`-algebra
  intersection criterion.
- `PaperLib.ConcreteLogic.isLatticeOrdered_sumProd_iff`,
  `PaperLib.ConcreteLogic.isSymmDiffClosed_sumProd_iff`,
  `PaperLib.ConcreteLogic.isBooleanSetAlgebra_sumProd_iff`: permanence equivalences under direct
  products.
- `PaperLib.ConcreteLogic.isSymmDiffClosed_evenCard`, `PaperLib.ConcreteLogic.natCard_evenCard`,
  `PaperLib.ConcreteLogic.bijective_mo3ToEvenCardTwo`,
  `PaperLib.ConcreteLogic.isLatticeOrdered_evenCard_two`,
  `PaperLib.ConcreteLogic.not_distrib_evenCard_two`,
  `PaperLib.ConcreteLogic.not_isBooleanSetAlgebra_evenCard_two`,
  `PaperLib.ConcreteLogic.not_exists_isLUB_pair_evenCard`,
  `PaperLib.ConcreteLogic.not_exists_isGLB_compl_pair_evenCard`,
  `PaperLib.ConcreteLogic.not_isLatticeOrdered_evenCard_of_three_le`,
  `PaperLib.ConcreteLogic.isBooleanSetAlgebra_evenCard_iff`,
  `PaperLib.ConcreteLogic.isLatticeOrdered_evenCard_iff`: cardinality, non-distributivity of `E_4`,
  failure of lattice order in `E_{2n}` for `3 ≤ n`, and complete structural classifications.

## References

- P. Pták and S. Pulmannová, *Orthomodular Structures as Quantum Logics*,
  Kluwer Academic Publishers, 1991.
- P. Pták, "Concrete Quantum Logics", *International Journal of Theoretical Physics*, 2000,
  `doi:10.1023/a:1003626929648`.
- P. R. Halmos, *Measure Theory*, Springer-Verlag New York, 1950,
  `doi:10.1007/978-1-4684-9440-2`, ISBN `978-1-4684-9440-2`.
- G. Dorfer, A. Dvurečenskij, and H. Länger, "Symmetric difference in orthomodular lattices",
  *Mathematica Slovaca*, 1996, MR1451034, Zbl 0890.06006.
* Dominika Burešová, Pavel Pták, *On the Set-Representable Orthomodular Posets that are
  Point-Distinguishing*, arXiv:2401.13798 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace MeasurableSpace.DynkinSystem
section DynkinConcreteLogic
variable {P : Type*}

open Function in
/-- Construct a `MeasurableSpace.DynkinSystem P` from a subset family `D : Set (Set P)` containing
`Set.univ` and closed under nested set differences `B \ A` (`A ⊆ B`) and countable monotone
unions. -/
def ofUnivDiffMonotoneUnion (D : Set (Set P)) (huniv : Set.univ ∈ D)
    (hdiff : ∀ ⦃A B : Set P⦄, A ∈ D → B ∈ D → A ⊆ B → B \ A ∈ D)
    (hmono : ∀ ⦃B : ℕ → Set P⦄, Monotone B → (∀ k, B k ∈ D) → (⋃ k, B k) ∈ D) :
    _root_.MeasurableSpace.DynkinSystem P where
  Has A := A ∈ D
  has_empty := by simpa only [Set.sdiff_self] using hdiff huniv huniv (Set.Subset.refl Set.univ)
  has_compl {A} hA := Set.compl_eq_univ_sdiff A ▸ hdiff hA huniv (Set.subset_univ A)
  has_iUnion_nat {f} hd hf := by
    have hcompl : ∀ {X : Set P}, X ∈ D → Xᶜ ∈ D := fun {X} hX ↦
      Set.compl_eq_univ_sdiff X ▸ hdiff hX huniv (Set.subset_univ X)
    have hempty : (∅ : Set P) ∈ D := by
      simpa only [Set.sdiff_self] using hdiff huniv huniv (Set.Subset.refl Set.univ)
    have hunion : ∀ {X Y : Set P}, X ∈ D → Y ∈ D → Disjoint X Y → X ∪ Y ∈ D :=
      fun {X Y} hX hY hXY ↦ by
        have hsub : X ⊆ Yᶜ := Set.subset_compl_iff_disjoint_right.mpr hXY
        have heq : (Yᶜ \ X)ᶜ = X ∪ Y := by
          rw [Set.sdiff_eq, Set.compl_inter, compl_compl, compl_compl, Set.union_comm]
        exact heq ▸ hcompl (hdiff hX (hcompl hY) hsub)
    let B : ℕ → Set P := fun m ↦ ⋃ k ∈ Finset.range m, f k
    have hB_mem : ∀ m, B m ∈ D := fun m ↦ by
      induction m with
      | zero => simpa [B] using hempty
      | succ m ih =>
        have hstep : B (m + 1) = f m ∪ B m := by
          simp only [B, Finset.range_add_one, Finset.set_biUnion_insert]
        rw [hstep]
        exact hunion (hf m) ih (Set.disjoint_iUnion₂_right.mpr fun k hk ↦
          hd (Nat.ne_of_gt (Finset.mem_range.mp hk)))
    have hB_mono : Monotone B := fun _ _ hm ↦
      Set.biUnion_mono (Finset.range_mono hm) fun _ _ ↦ Set.Subset.rfl
    have hB_iUnion : (⋃ m, B m) = ⋃ k, f k := by
      ext x; simp only [B, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨_, k, _, hxk⟩ ↦ ⟨k, hxk⟩, fun ⟨k, hxk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hxk⟩⟩
    exact hB_iUnion ▸ hmono hB_mono hB_mem

/-- Membership in `ofUnivDiffMonotoneUnion` coincides with membership in `D`. -/
@[simp, grind =] theorem has_ofUnivDiffMonotoneUnion (D : Set (Set P)) (huniv : Set.univ ∈ D)
    (hdiff : ∀ ⦃A B : Set P⦄, A ∈ D → B ∈ D → A ⊆ B → B \ A ∈ D)
    (hmono : ∀ ⦃B : ℕ → Set P⦄, Monotone B → (∀ k, B k ∈ D) → (⋃ k, B k) ∈ D) {A : Set P} :
    (ofUnivDiffMonotoneUnion D huniv hdiff hmono).Has A ↔ A ∈ D := by rfl

/-- Every Dynkin `λ`-system is closed under countable unions of monotone sequences. -/
theorem has_iUnion_of_monotone (d : _root_.MeasurableSpace.DynkinSystem P) {B : ℕ → Set P}
    (hmono : Monotone B) (hB : ∀ k, d.Has (B k)) : d.Has (⋃ k, B k) := by
  let F : ℕ → Set P | 0 => B 0 | k + 1 => B (k + 1) \ B k
  have hF_sub : ∀ k, F k ⊆ B k := fun | 0 => Set.Subset.rfl | _ + 1 => Set.sdiff_subset
  have hF_has : ∀ k, d.Has (F k) := fun
    | 0 => hB 0
    | k + 1 => d.has_sdiff (hB (k + 1)) (hB k) (hmono (Nat.le_succ k))
  have hF_lt : ∀ {i j : ℕ}, i < j → Disjoint (F i) (F j) := by
    intro i j hij; cases j with
    | zero => omega
    | succ k =>
      exact Set.disjoint_of_subset_left ((hF_sub i).trans (hmono (Nat.lt_succ_iff.mp hij)))
        disjoint_sdiff_self_right
  have hF_disj : Pairwise (Function.onFun Disjoint F) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [hF_lt hlt, (hij rfl).elim, (hF_lt hgt).symm]
  have hF_union : (⋃ k, F k) = ⋃ k, B k := by
    apply Set.Subset.antisymm (Set.iUnion_mono hF_sub)
    refine Set.iUnion_subset fun k x hx ↦ ?_
    induction k with
    | zero => exact Set.mem_iUnion.mpr ⟨0, hx⟩
    | succ k ih =>
      by_cases hxk : x ∈ B k
      exacts [ih hxk, Set.mem_iUnion.mpr ⟨k + 1, hx, hxk⟩]
  exact hF_union ▸ d.has_iUnion_nat hF_disj hF_has

/-- Monotone-difference characterization of Dynkin `λ`-systems: a family `D : Set (Set P)` is the
`.Has` predicate of a `MeasurableSpace.DynkinSystem P` if and only if `Set.univ ∈ D`, `D` is
closed under nested set differences `B \ A` (`A ⊆ B`), and `D` is closed under countable unions of
monotone sequences. -/
theorem exists_dynkinSystem_iff_univ_diff_monotone_iUnion {D : Set (Set P)} :
    (∃ d : _root_.MeasurableSpace.DynkinSystem P, d.Has = (· ∈ D)) ↔
      Set.univ ∈ D ∧
        (∀ ⦃A B : Set P⦄, A ∈ D → B ∈ D → A ⊆ B → B \ A ∈ D) ∧
        (∀ ⦃B : ℕ → Set P⦄, Monotone B → (∀ k, B k ∈ D) → (⋃ k, B k) ∈ D) := by
  refine ⟨?_, fun ⟨huniv, hdiff, hmono⟩ ↦ ⟨ofUnivDiffMonotoneUnion D huniv hdiff hmono, rfl⟩⟩
  rintro ⟨d, hd⟩
  have hmem : ∀ {X : Set P}, X ∈ D ↔ d.Has X := fun {X} ↦ by simpa using (congrFun hd X).symm
  exact ⟨hmem.mpr d.has_univ,
    fun _ _ hA hB hAB ↦ hmem.mpr (d.has_sdiff (hmem.mp hB) (hmem.mp hA) hAB),
    fun _ hmono hB ↦ hmem.mpr (has_iUnion_of_monotone d hmono fun k ↦ hmem.mp (hB k))⟩

/-- Every `MeasurableSpace.DynkinSystem P` is canonically a `ConcreteLogic P`. -/
@[expose] def toConcreteLogic (d : _root_.MeasurableSpace.DynkinSystem P) : ConcreteLogic P :=
  ⟨{A : Set P | d.Has A}, d.has_univ, d.has_compl, d.has_union⟩

/-- Definitional carrier formula for `PaperLib.MeasurableSpace.DynkinSystem.toConcreteLogic`. -/
lemma toConcreteLogic_def (d : _root_.MeasurableSpace.DynkinSystem P) :
    (toConcreteLogic d).carrier = {A : Set P | d.Has A} := by rfl

/-- Membership in `toConcreteLogic d` coincides with `d.Has`. -/
@[simp, grind =] theorem mem_toConcreteLogic (d : _root_.MeasurableSpace.DynkinSystem P)
    {A : Set P} : A ∈ toConcreteLogic d ↔ d.Has A := by rfl

open Function in
/-- In the concrete logic `toConcreteLogic d` of a Dynkin `λ`-system, every countable pairwise
disjoint sequence `A : ℕ → toConcreteLogic d` admits `⋃ k, (A k : Set P)` as its least upper bound
in `(toConcreteLogic d, ⊆)`. -/
theorem isLUB_iUnion_toConcreteLogic (d : _root_.MeasurableSpace.DynkinSystem P)
    {A : ℕ → toConcreteLogic d} (hd : Pairwise (Disjoint on fun k ↦ (A k : Set P))) :
    IsLUB (Set.range A) ⟨⋃ k, (A k : Set P), d.has_iUnion_nat hd fun k ↦ (A k).property⟩ :=
  ⟨by rintro _ ⟨k, rfl⟩; exact Set.subset_iUnion (fun i ↦ (A i : Set P)) k,
    fun _ hU ↦ Set.iUnion_subset fun k ↦ hU ⟨k, rfl⟩⟩

/-- A Dynkin `λ`-system `d` on `P` is closed under binary intersections if and only if `d` arises
from a `σ`-algebra (`MeasurableSpace P`) via `MeasurableSpace.DynkinSystem.ofMeasurableSpace`. -/
theorem inter_closed_iff_exists_measurableSpace (d : _root_.MeasurableSpace.DynkinSystem P) :
    (∀ ⦃s₁ s₂ : Set P⦄, d.Has s₁ → d.Has s₂ → d.Has (s₁ ∩ s₂)) ↔
      ∃ m : _root_.MeasurableSpace P,
        _root_.MeasurableSpace.DynkinSystem.ofMeasurableSpace m = d :=
  ⟨fun h ↦ ⟨d.toMeasurableSpace fun s₁ s₂ h₁ h₂ ↦ h h₁ h₂, d.ofMeasurableSpace_toMeasurableSpace _⟩,
    by rintro ⟨m, rfl⟩ _ _ h₁ h₂; exact @MeasurableSet.inter P m _ _ h₁ h₂⟩

/-- The concrete logic `toConcreteLogic d` of a Dynkin `λ`-system is a concrete Boolean set-algebra
if and only if `d` arises from a `MeasurableSpace P`. -/
theorem isBooleanSetAlgebra_toConcreteLogic_iff_exists_measurableSpace
    (d : _root_.MeasurableSpace.DynkinSystem P) :
    (toConcreteLogic d).IsBooleanSetAlgebra ↔
      ∃ m : _root_.MeasurableSpace P,
        _root_.MeasurableSpace.DynkinSystem.ofMeasurableSpace m = d := by
  rw [ConcreteLogic.isBooleanSetAlgebra_iff_inter_mem,
    ← inter_closed_iff_exists_measurableSpace d]
  rfl

end DynkinConcreteLogic
end MeasurableSpace.DynkinSystem

namespace ConcreteLogic
section DirectProducts
variable {P₁ P₂ : Type*}

private lemma preimage_inl_union_image (A₁ : Set P₁) (A₂ : Set P₂) :
    Sum.inl ⁻¹' (Sum.inl '' A₁ ∪ Sum.inr '' A₂) = A₁ := by ext x; simp

private lemma preimage_inr_union_image (A₁ : Set P₁) (A₂ : Set P₂) :
    Sum.inr ⁻¹' (Sum.inl '' A₁ ∪ Sum.inr '' A₂) = A₂ := by ext y; simp

private lemma eq_union_image_preimage (C : Set (P₁ ⊕ P₂)) :
    C = Sum.inl '' (Sum.inl ⁻¹' C) ∪ Sum.inr '' (Sum.inr ⁻¹' C) := by ext (x | y) <;> simp

/-- Direct product `(P₁ ⊕ P₂, L₁.sumProd L₂)` of two concrete logics `(P₁, L₁)` and `(P₂, L₂)` on
the canonical disjoint union `P₁ ⊕ P₂`. -/
def sumProd (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂) : ConcreteLogic (P₁ ⊕ P₂) where
  carrier := {C : Set (P₁ ⊕ P₂) | Sum.inl ⁻¹' C ∈ L₁ ∧ Sum.inr ⁻¹' C ∈ L₂}
  univ_mem' := ⟨L₁.univ_mem, L₂.univ_mem⟩
  compl_mem' hC := ⟨L₁.compl_mem hC.1, L₂.compl_mem hC.2⟩
  union_mem_of_disjoint' hC hD h :=
    ⟨L₁.union_mem_of_disjoint hC.1 hD.1 (h.preimage Sum.inl),
      L₂.union_mem_of_disjoint hC.2 hD.2 (h.preimage Sum.inr)⟩

/-- Definitional carrier formula for `ConcreteLogic.sumProd`. -/
lemma sumProd_def (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂) :
    (L₁.sumProd L₂).carrier =
      {C : Set (P₁ ⊕ P₂) | Sum.inl ⁻¹' C ∈ L₁ ∧ Sum.inr ⁻¹' C ∈ L₂} := by rfl

/-- Preimage characterization of membership in `L₁.sumProd L₂`. -/
@[simp, grind =] theorem mem_sumProd_iff {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    {C : Set (P₁ ⊕ P₂)} :
    C ∈ L₁.sumProd L₂ ↔ Sum.inl ⁻¹' C ∈ L₁ ∧ Sum.inr ⁻¹' C ∈ L₂ := by rfl

/-- Disjoint-union decomposition of subsets in `L₁.sumProd L₂` as `Sum.inl '' A₁ ∪ Sum.inr '' A₂`
with `A₁ ∈ L₁` and `A₂ ∈ L₂`. -/
theorem mem_sumProd_iff_exists {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    {C : Set (P₁ ⊕ P₂)} :
    C ∈ L₁.sumProd L₂ ↔ ∃ A₁ ∈ L₁, ∃ A₂ ∈ L₂, C = Sum.inl '' A₁ ∪ Sum.inr '' A₂ := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨Sum.inl ⁻¹' C, h₁, Sum.inr ⁻¹' C, h₂, eq_union_image_preimage C⟩, ?_⟩
  rintro ⟨A₁, h₁, A₂, h₂, rfl⟩
  rw [mem_sumProd_iff, preimage_inl_union_image, preimage_inr_union_image]
  exact ⟨h₁, h₂⟩

/-- Disjoint-sum pairing `A₁ ⊔ A₂ = Sum.inl '' A₁ ∪ Sum.inr '' A₂` of elements `A₁ : L₁` and
`A₂ : L₂` inside `L₁.sumProd L₂`. -/
def sumPair {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂} (A₁ : L₁) (A₂ : L₂) : L₁.sumProd L₂ :=
  ⟨Sum.inl '' (A₁ : Set P₁) ∪ Sum.inr '' (A₂ : Set P₂), by
    rw [mem_sumProd_iff, preimage_inl_union_image, preimage_inr_union_image]; exact ⟨A₁.property,
        A₂.property⟩⟩

/-- Underlying set of `ConcreteLogic.sumPair A₁ A₂` in `Set (P₁ ⊕ P₂)`. -/
@[simp, norm_cast, grind =] theorem coe_sumPair {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    (A₁ : L₁) (A₂ : L₂) :
    ((sumPair A₁ A₂ : L₁.sumProd L₂) : Set (P₁ ⊕ P₂)) =
      Sum.inl '' (A₁ : Set P₁) ∪ Sum.inr '' (A₂ : Set P₂) := by rfl

/-- Coordinatewise inclusion characterization of `sumPair A₁ A₂ ≤ sumPair B₁ B₂`. -/
@[simp, grind =] theorem sumPair_le_sumPair {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    {A₁ B₁ : L₁} {A₂ B₂ : L₂} :
    sumPair A₁ A₂ ≤ sumPair B₁ B₂ ↔ A₁ ≤ B₁ ∧ A₂ ≤ B₂ := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ Set.union_subset_union (Set.image_mono h₁) (Set.image_mono h₂)⟩
  · have hmem : Sum.inl x ∈ (sumPair B₁ B₂ : Set (P₁ ⊕ P₂)) :=
      h (Set.mem_union_left _ ⟨x, hx, rfl⟩)
    simpa [coe_sumPair] using hmem
  · have hmem : Sum.inr y ∈ (sumPair B₁ B₂ : Set (P₁ ⊕ P₂)) :=
      h (Set.mem_union_right _ ⟨y, hy, rfl⟩)
    simpa [coe_sumPair] using hmem

/-- Coordinatewise injectivity of `ConcreteLogic.sumPair`. -/
@[simp, grind =] theorem sumPair_inj {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    {A₁ B₁ : L₁} {A₂ B₂ : L₂} :
    sumPair A₁ A₂ = sumPair B₁ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := by
  rw [le_antisymm_iff, sumPair_le_sumPair, sumPair_le_sumPair]
  exact ⟨fun ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ ↦ ⟨le_antisymm h₁ h₃, le_antisymm h₂ h₄⟩,
    by rintro ⟨rfl, rfl⟩; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩

/-- Pairing `⊥` and `⊥` produces `⊥` in `L₁.sumProd L₂`. -/
@[simp, grind =] theorem sumPair_bot_bot {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂} :
    sumPair (⊥ : L₁) (⊥ : L₂) = ⊥ := by ext (x | y) <;> simp

/-- Pairing `⊤` and `⊤` produces `⊤` in `L₁.sumProd L₂`. -/
@[simp, grind =] theorem sumPair_top_top {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂} :
    sumPair (⊤ : L₁) (⊤ : L₂) = ⊤ := by ext (x | y) <;> simp

/-- Complementation in `L₁.sumProd L₂` acts coordinatewise on `sumPair`. -/
@[simp, grind =] theorem compl_sumPair {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    (A₁ : L₁) (A₂ : L₂) : (sumPair A₁ A₂)ᶜ = sumPair A₁ᶜ A₂ᶜ := by ext (x | y) <;> simp

/-- Coordinatewise characterization of orthogonality on `sumPair`. -/
@[grind =] theorem orthogonal_sumPair_iff {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    {A₁ B₁ : L₁} {A₂ B₂ : L₂} :
    Orthoposet.Orthogonal (sumPair A₁ A₂) (sumPair B₁ B₂) ↔
      Orthoposet.Orthogonal A₁ B₁ ∧ Orthoposet.Orthogonal A₂ B₂ := by
  rw [Orthoposet.orthogonal_iff, compl_sumPair, sumPair_le_sumPair,
    ← Orthoposet.orthogonal_iff, ← Orthoposet.orthogonal_iff]

/-- First coordinate projection morphism `C ↦ Sum.inl ⁻¹' C` from `L₁.sumProd L₂` to `L₁`. -/
def sumInlProj (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂) :
    ConcreteLogicHom (L₁.sumProd L₂) L₁ :=
  ConcreteLogicHom.comap Sum.inl fun _ hC ↦ (mem_sumProd_iff.mp hC).1

/-- Second coordinate projection morphism `C ↦ Sum.inr ⁻¹' C` from `L₁.sumProd L₂` to `L₂`. -/
def sumInrProj (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂) :
    ConcreteLogicHom (L₁.sumProd L₂) L₂ :=
  ConcreteLogicHom.comap Sum.inr fun _ hC ↦ (mem_sumProd_iff.mp hC).2

/-- Set-level evaluation of `ConcreteLogic.sumInlProj`. -/
@[simp, norm_cast, grind =] theorem coe_sumInlProj_apply (L₁ : ConcreteLogic P₁)
    (L₂ : ConcreteLogic P₂) (C : L₁.sumProd L₂) :
    (L₁.sumInlProj L₂ C : Set P₁) = Sum.inl ⁻¹' (C : Set (P₁ ⊕ P₂)) := by
  exact ConcreteLogicHom.coe_comap_apply Sum.inl (fun _ hC ↦ (mem_sumProd_iff.mp hC).1) C

/-- Set-level evaluation of `ConcreteLogic.sumInrProj`. -/
@[simp, norm_cast, grind =] theorem coe_sumInrProj_apply (L₁ : ConcreteLogic P₁)
    (L₂ : ConcreteLogic P₂) (C : L₁.sumProd L₂) :
    (L₁.sumInrProj L₂ C : Set P₂) = Sum.inr ⁻¹' (C : Set (P₁ ⊕ P₂)) := by
  exact ConcreteLogicHom.coe_comap_apply Sum.inr (fun _ hC ↦ (mem_sumProd_iff.mp hC).2) C

/-- Projecting `sumPair A₁ A₂` onto the first coordinate recovers `A₁`. -/
@[simp, grind =] theorem sumInlProj_sumPair {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    (A₁ : L₁) (A₂ : L₂) : L₁.sumInlProj L₂ (sumPair A₁ A₂) = A₁ := by
  apply Subtype.ext
  rw [coe_sumInlProj_apply, coe_sumPair, preimage_inl_union_image]

/-- Projecting `sumPair A₁ A₂` onto the second coordinate recovers `A₂`. -/
@[simp, grind =] theorem sumInrProj_sumPair {L₁ : ConcreteLogic P₁} {L₂ : ConcreteLogic P₂}
    (A₁ : L₁) (A₂ : L₂) : L₁.sumInrProj L₂ (sumPair A₁ A₂) = A₂ := by
  apply Subtype.ext
  rw [coe_sumInrProj_apply, coe_sumPair, preimage_inr_union_image]

/-- Recombining the projections of `C : L₁.sumProd L₂` via `sumPair` recovers `C`. -/
@[simp, grind =] theorem sumPair_sumInlProj_sumInrProj {L₁ : ConcreteLogic P₁}
    {L₂ : ConcreteLogic P₂} (C : L₁.sumProd L₂) :
    sumPair (L₁.sumInlProj L₂ C) (L₁.sumInrProj L₂ C) = C := by
  apply Subtype.ext
  rw [coe_sumPair, coe_sumInlProj_apply, coe_sumInrProj_apply]
  exact (eq_union_image_preimage (C : Set (P₁ ⊕ P₂))).symm

/-- Canonical orthoposet isomorphism `(A₁, A₂) ↦ sumPair A₁ A₂` from the Cartesian product
orthomodular poset `L₁ × L₂` onto the direct product concrete logic `L₁.sumProd L₂`. -/
def sumProdIso (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂) :
    OrthoposetIso (L₁ × L₂) (L₁.sumProd L₂) :=
  OrthoposetIso.ofOrderIsoCompl
    { toFun := fun p ↦ sumPair p.1 p.2
      invFun := fun C ↦ (L₁.sumInlProj L₂ C, L₁.sumInrProj L₂ C)
      left_inv := fun ⟨A₁, A₂⟩ ↦ Prod.ext (sumInlProj_sumPair A₁ A₂) (sumInrProj_sumPair A₁ A₂)
      right_inv := sumPair_sumInlProj_sumInrProj
      map_rel_iff' := sumPair_le_sumPair }
    fun p ↦ (compl_sumPair p.1 p.2).symm

/-- Forward evaluation of `ConcreteLogic.sumProdIso`. -/
@[simp, grind =] theorem sumProdIso_apply (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂)
    (p : L₁ × L₂) : L₁.sumProdIso L₂ p = sumPair p.1 p.2 := by
  exact OrthoposetIso.ofOrderIsoCompl_apply _ _ p

/-- Inverse evaluation of `ConcreteLogic.sumProdIso`. -/
@[simp, grind =] theorem sumProdIso_symm_apply (L₁ : ConcreteLogic P₁) (L₂ : ConcreteLogic P₂)
    (C : L₁.sumProd L₂) :
    (L₁.sumProdIso L₂).symm C = (L₁.sumInlProj L₂ C, L₁.sumInrProj L₂ C) := by
  exact OrthoposetIso.ofOrderIsoCompl_symm_apply _ _ C

private lemma isLUB_pair_iff_le {α : Type*} [Preorder α] {a b s : α} :
    IsLUB {a, b} s ↔ (a ≤ s ∧ b ≤ s) ∧ ∀ u, a ≤ u → b ≤ u → s ≤ u := by
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun u hau hbu ↦ h₂ ⟨hau, hbu⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ ⟨hau, hbu⟩ ↦ h₂ _ hau hbu⟩⟩

/-- Permanence of lattice-orderedness under direct products: `(L₁.sumProd L₂).IsLatticeOrdered`
holds if and only if both `L₁.IsLatticeOrdered` and `L₂.IsLatticeOrdered` hold. -/
@[grind =] theorem isLatticeOrdered_sumProd_iff {L₁ : ConcreteLogic P₁}
    {L₂ : ConcreteLogic P₂} :
    (L₁.sumProd L₂).IsLatticeOrdered ↔ L₁.IsLatticeOrdered ∧ L₂.IsLatticeOrdered := by
  simp only [isLatticeOrdered_iff_exists_isLUB, isLUB_pair_iff_le]
  refine ⟨fun h ↦ ⟨fun A₁ B₁ ↦ ?_, fun A₂ B₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ C D ↦ ?_⟩
  · obtain ⟨S, ⟨hA, hB⟩, hmin⟩ := h (sumPair A₁ ⊥) (sumPair B₁ ⊥)
    refine ⟨L₁.sumInlProj L₂ S, ⟨by simpa using (L₁.sumInlProj L₂).mono hA,
      by simpa using (L₁.sumInlProj L₂).mono hB⟩, fun U₁ hAU hBU ↦ ?_⟩
    simpa using (L₁.sumInlProj L₂).mono
      (hmin (sumPair U₁ ⊥) (sumPair_le_sumPair.mpr ⟨hAU, le_rfl⟩)
        (sumPair_le_sumPair.mpr ⟨hBU, le_rfl⟩))
  · obtain ⟨S, ⟨hA, hB⟩, hmin⟩ := h (sumPair ⊥ A₂) (sumPair ⊥ B₂)
    refine ⟨L₁.sumInrProj L₂ S, ⟨by simpa using (L₁.sumInrProj L₂).mono hA,
      by simpa using (L₁.sumInrProj L₂).mono hB⟩, fun U₂ hAU hBU ↦ ?_⟩
    simpa using (L₁.sumInrProj L₂).mono
      (hmin (sumPair ⊥ U₂) (sumPair_le_sumPair.mpr ⟨le_rfl, hAU⟩)
        (sumPair_le_sumPair.mpr ⟨le_rfl, hBU⟩))
  · obtain ⟨S₁, ⟨hC₁, hD₁⟩, hmin₁⟩ := h₁ (L₁.sumInlProj L₂ C) (L₁.sumInlProj L₂ D)
    obtain ⟨S₂, ⟨hC₂, hD₂⟩, hmin₂⟩ := h₂ (L₁.sumInrProj L₂ C) (L₁.sumInrProj L₂ D)
    refine ⟨sumPair S₁ S₂, ⟨?_, ?_⟩, fun U hCU hDU ↦ ?_⟩
    · rw [← sumPair_sumInlProj_sumInrProj C, sumPair_le_sumPair]; exact ⟨hC₁, hC₂⟩
    · rw [← sumPair_sumInlProj_sumInrProj D, sumPair_le_sumPair]; exact ⟨hD₁, hD₂⟩
    · rw [← sumPair_sumInlProj_sumInrProj U, sumPair_le_sumPair]
      exact ⟨hmin₁ _ ((L₁.sumInlProj L₂).mono hCU) ((L₁.sumInlProj L₂).mono hDU),
        hmin₂ _ ((L₁.sumInrProj L₂).mono hCU) ((L₁.sumInrProj L₂).mono hDU)⟩

/-- Permanence of symmetric-difference closure under direct products:
`(L₁.sumProd L₂).IsSymmDiffClosed` holds if and only if both `L₁.IsSymmDiffClosed` and
`L₂.IsSymmDiffClosed` hold. -/
@[grind =] theorem isSymmDiffClosed_sumProd_iff {L₁ : ConcreteLogic P₁}
    {L₂ : ConcreteLogic P₂} :
    (L₁.sumProd L₂).IsSymmDiffClosed ↔ L₁.IsSymmDiffClosed ∧ L₂.IsSymmDiffClosed := by
  simp only [isSymmDiffClosed_iff]
  refine ⟨fun h ↦ ⟨fun A₁ B₁ hA₁ hB₁ ↦ ?_, fun A₂ B₂ hA₂ hB₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ C D hC hD ↦ ?_⟩
  · have hpre := (mem_sumProd_iff.mp (h (sumPair ⟨A₁, hA₁⟩ ⊥).property
      (sumPair ⟨B₁, hB₁⟩ ⊥).property)).1
    rwa [Set.preimage_symmDiff, coe_sumPair, coe_sumPair, preimage_inl_union_image,
      preimage_inl_union_image] at hpre
  · have hpre := (mem_sumProd_iff.mp (h (sumPair ⊥ ⟨A₂, hA₂⟩).property
      (sumPair ⊥ ⟨B₂, hB₂⟩).property)).2
    rwa [Set.preimage_symmDiff, coe_sumPair, coe_sumPair, preimage_inr_union_image,
      preimage_inr_union_image] at hpre
  · rw [mem_sumProd_iff, Set.preimage_symmDiff, Set.preimage_symmDiff]
    exact ⟨h₁ (mem_sumProd_iff.mp hC).1 (mem_sumProd_iff.mp hD).1,
      h₂ (mem_sumProd_iff.mp hC).2 (mem_sumProd_iff.mp hD).2⟩

/-- Permanence of concrete Boolean set-algebra structure under direct products:
`(L₁.sumProd L₂).IsBooleanSetAlgebra` holds if and only if both `L₁.IsBooleanSetAlgebra` and
`L₂.IsBooleanSetAlgebra` hold. -/
@[grind =] theorem isBooleanSetAlgebra_sumProd_iff {L₁ : ConcreteLogic P₁}
    {L₂ : ConcreteLogic P₂} :
    (L₁.sumProd L₂).IsBooleanSetAlgebra ↔ L₁.IsBooleanSetAlgebra ∧ L₂.IsBooleanSetAlgebra := by
  simp only [isBooleanSetAlgebra_iff_union_mem]
  refine ⟨fun h ↦ ⟨fun A₁ B₁ hA₁ hB₁ ↦ ?_, fun A₂ B₂ hA₂ hB₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ C D hC hD ↦ ?_⟩
  · have hpre := (mem_sumProd_iff.mp (h (sumPair ⟨A₁, hA₁⟩ ⊥).property
      (sumPair ⟨B₁, hB₁⟩ ⊥).property)).1
    rwa [Set.preimage_union, coe_sumPair, coe_sumPair, preimage_inl_union_image,
      preimage_inl_union_image] at hpre
  · have hpre := (mem_sumProd_iff.mp (h (sumPair ⊥ ⟨A₂, hA₂⟩).property
      (sumPair ⊥ ⟨B₂, hB₂⟩).property)).2
    rwa [Set.preimage_union, coe_sumPair, coe_sumPair, preimage_inr_union_image,
      preimage_inr_union_image] at hpre
  · rw [mem_sumProd_iff, Set.preimage_union, Set.preimage_union]
    exact ⟨h₁ (mem_sumProd_iff.mp hC).1 (mem_sumProd_iff.mp hD).1,
      h₂ (mem_sumProd_iff.mp hC).2 (mem_sumProd_iff.mp hD).2⟩

/-- Indexed direct product concrete logic `sigmaProd L` on the dependent disjoint union
`Σ i, P i` of an indexed family of concrete logics `L : ∀ i, ConcreteLogic (P i)`. -/
def sigmaProd {ι : Type*} {P : ι → Type*} (L : ∀ i, ConcreteLogic (P i)) :
    ConcreteLogic (Σ i, P i) where
  carrier := {C : Set (Σ i, P i) | ∀ i, Sigma.mk i ⁻¹' C ∈ L i}
  univ_mem' i := (L i).univ_mem
  compl_mem' hC i := (L i).compl_mem (hC i)
  union_mem_of_disjoint' hC hD h i :=
    (L i).union_mem_of_disjoint (hC i) (hD i) (h.preimage (Sigma.mk i))

/-- Definitional carrier formula for `ConcreteLogic.sigmaProd`. -/
lemma sigmaProd_def {ι : Type*} {P : ι → Type*} (L : ∀ i, ConcreteLogic (P i)) :
    (sigmaProd L).carrier = {C : Set (Σ i, P i) | ∀ i, Sigma.mk i ⁻¹' C ∈ L i} := by rfl

/-- Preimage characterization of membership in `ConcreteLogic.sigmaProd L`. -/
@[grind =] theorem mem_sigmaProd_iff {ι : Type*} {P : ι → Type*}
    {L : ∀ i, ConcreteLogic (P i)} {C : Set (Σ i, P i)} :
    C ∈ sigmaProd L ↔ ∀ i, Sigma.mk i ⁻¹' C ∈ L i := by rfl

/-- `i`-th coordinate projection morphism `C ↦ Sigma.mk i ⁻¹' C` from `sigmaProd L` to `L i`. -/
def sigmaProj {ι : Type*} {P : ι → Type*} (L : ∀ i, ConcreteLogic (P i)) (i : ι) :
    ConcreteLogicHom (sigmaProd L) (L i) :=
  ConcreteLogicHom.comap (Sigma.mk i) fun _ hC ↦ mem_sigmaProd_iff.mp hC i

/-- Set-level evaluation of `ConcreteLogic.sigmaProj`. -/
@[simp, norm_cast, grind =] theorem coe_sigmaProj_apply {ι : Type*} {P : ι → Type*}
    (L : ∀ i, ConcreteLogic (P i)) (i : ι) (C : sigmaProd L) :
    (sigmaProj L i C : Set (P i)) = Sigma.mk i ⁻¹' (C : Set (Σ i, P i)) := by
  exact ConcreteLogicHom.coe_comap_apply (Sigma.mk i)
    (fun _ hC ↦ mem_sigmaProd_iff.mp hC i) C

end DirectProducts

section EvenCardHierarchy

/-- The even-cardinality concrete logic `E_{2n}` on `Fin (2 * n)` consisting of all subsets of
`Fin (2 * n)` whose cardinality is even. -/
def evenCard (n : ℕ) : ConcreteLogic (Fin (2 * n)) where
  carrier := {A : Set (Fin (2 * n)) | Even A.ncard}
  univ_mem' := by rw [Set.mem_ofPred_eq, Set.ncard_univ, Nat.card_fin]; exact ⟨n, by omega⟩
  compl_mem' {A} hA := by
    rw [Set.mem_ofPred_eq, Set.compl_eq_univ_sdiff]
    have hsum : (Set.univ \ A).ncard + A.ncard = 2 * n := by
      simpa only [Set.ncard_univ, Nat.card_fin] using
        Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ A)
    obtain ⟨k, hk⟩ := hA
    exact ⟨n - k, by omega⟩
  union_mem_of_disjoint' {A B} hA hB h := by
    rw [Set.mem_ofPred_eq, Set.ncard_union_eq h]; exact hA.add hB

/-- Definitional carrier formula for `ConcreteLogic.evenCard`. -/
lemma evenCard_def (n : ℕ) :
    (evenCard n).carrier = {A : Set (Fin (2 * n)) | Even A.ncard} := by rfl

/-- Membership in `evenCard n` holds if and only if `Even A.ncard`. -/
@[simp, grind =] theorem mem_evenCard_iff {n : ℕ} {A : Set (Fin (2 * n))} :
    A ∈ evenCard n ↔ Even A.ncard := by rfl

/-- Every even-cardinality concrete logic `evenCard n` is closed under symmetric difference
`symmDiff`, witnessed by the finite partition `A = (A \ B) ∪ (A ∩ B)` and
`B = (B \ A) ∪ (A ∩ B)`. -/
theorem isSymmDiffClosed_evenCard (n : ℕ) : (evenCard n).IsSymmDiffClosed := by
  rw [isSymmDiffClosed_iff]
  intro A B hA hB
  rw [mem_evenCard_iff] at hA hB ⊢
  have hsd : (symmDiff A B).ncard = (A \ B).ncard + (B \ A).ncard := by
    rw [Set.symmDiff_def, Set.ncard_union_eq disjoint_sdiff_sdiff]
  have hA_split : (A ∩ B).ncard + (A \ B).ncard = A.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  have hB_split : (A ∩ B).ncard + (B \ A).ncard = B.ncard := by
    simpa only [Set.inter_comm B A] using Set.ncard_inter_add_ncard_sdiff_eq_ncard B A
  obtain ⟨k₁, hk₁⟩ := hA
  obtain ⟨k₂, hk₂⟩ := hB
  exact ⟨k₁ + k₂ - (A ∩ B).ncard, by omega⟩

private lemma symmDiff_singleton_eq_insert_of_notMem {α : Type*} {A : Set α} {p : α}
    (hp : p ∉ A) : symmDiff A {p} = insert p A := by
  ext x; simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  exact ⟨by rintro (⟨hxA, _⟩ | ⟨rfl, _⟩); exacts [Or.inr hxA, Or.inl rfl],
    by rintro (rfl | hxA); exacts [Or.inr ⟨rfl, hp⟩, Or.inl ⟨hxA, fun hxp ↦ hp (hxp ▸ hxA)⟩]⟩

private lemma symmDiff_singleton_eq_sdiff_of_mem {α : Type*} {A : Set α} {p : α}
    (hp : p ∈ A) : symmDiff A {p} = A \ {p} := by
  ext x; simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_sdiff]
  exact ⟨by rintro (⟨hxA, hxp⟩ | ⟨rfl, hxA⟩); exacts [⟨hxA, hxp⟩, (hxA hp).elim],
    fun ⟨hxA, hxp⟩ ↦ Or.inl ⟨hxA, hxp⟩⟩

private lemma even_ncard_symmDiff_singleton_iff {n : ℕ} (A : Set (Fin (2 * n)))
    (p : Fin (2 * n)) : Even (symmDiff A {p}).ncard ↔ ¬ Even A.ncard := by
  by_cases hp : p ∈ A
  · rw [symmDiff_singleton_eq_sdiff_of_mem hp]
    rw [← Set.ncard_sdiff_singleton_add_one hp, Nat.even_add_one, Decidable.not_not]
  · rw [symmDiff_singleton_eq_insert_of_notMem hp, Set.ncard_insert_of_notMem hp, Nat.even_add_one]

/-- For every `1 ≤ n`, `evenCard n` has cardinality `2 ^ (2 * n - 1)`, proved via the involution
`A ↦ symmDiff A {⟨0, _⟩}` exchanging even-cardinality and odd-cardinality subsets of
`Fin (2 * n)`. -/
theorem natCard_evenCard {n : ℕ} (hn : 1 ≤ n) : Nat.card (evenCard n) = 2 ^ (2 * n - 1) := by
  classical
  let p₀ : Fin (2 * n) := ⟨0, by omega⟩
  let eParity : evenCard n ≃ {B : Set (Fin (2 * n)) // B ∉ evenCard n} :=
    { toFun := fun A ↦ ⟨symmDiff (A : Set (Fin (2 * n))) {p₀}, fun hB ↦
        ((even_ncard_symmDiff_singleton_iff (A : Set (Fin (2 * n))) p₀).mp
          (mem_evenCard_iff.mp hB)) (mem_evenCard_iff.mp A.property)⟩
      invFun := fun B ↦ ⟨symmDiff B.val {p₀},
        mem_evenCard_iff.mpr ((even_ncard_symmDiff_singleton_iff B.val p₀).mpr
          (fun h ↦ B.property (mem_evenCard_iff.mpr h)))⟩
      left_inv := fun _ ↦ Subtype.ext (symmDiff_symmDiff_cancel_right _ _)
      right_inv := fun _ ↦ Subtype.ext (symmDiff_symmDiff_cancel_right _ _) }
  have hpowerset : Nat.card (Set (Fin (2 * n))) = 2 ^ (2 * n) := by
    have huniv : (Set.univ : Set (Set (Fin (2 * n)))) = 𝒫 (Set.univ : Set (Fin (2 * n))) := by
      ext A; simp
    rw [← Set.ncard_univ (Set (Fin (2 * n))), huniv, Set.ncard_powerset, Set.ncard_univ,
      Nat.card_fin]
  have hcard_sum : Nat.card (evenCard n) + Nat.card (evenCard n) = 2 ^ (2 * n) := by
    calc Nat.card (evenCard n) + Nat.card (evenCard n)
        = Nat.card (evenCard n) + Nat.card {B : Set (Fin (2 * n)) // B ∉ evenCard n} := by
            rw [Nat.card_congr eParity]
      _ = Nat.card (evenCard n ⊕ {B : Set (Fin (2 * n)) // B ∉ evenCard n}) := Nat.card_sum.symm
      _ = Nat.card (Set (Fin (2 * n))) := Nat.card_congr (Equiv.sumCompl (· ∈ evenCard n))
      _ = 2 ^ (2 * n) := hpowerset
  have hexp : 2 ^ (2 * n) = 2 ^ (2 * n - 1) * 2 := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ]
  omega

/-- For `n = 0`, `evenCard 0` on `Fin 0` is a concrete Boolean set-algebra. -/
theorem isBooleanSetAlgebra_evenCard_zero : (evenCard 0).IsBooleanSetAlgebra := by
  intro A B _ _
  have hA : A = ∅ := by ext ⟨_, hx⟩; omega
  have hB : B = ∅ := by ext ⟨_, hx⟩; omega
  subst hA; subst hB; simp [(evenCard 0).empty_mem]

/-- For `n = 0`, `evenCard 0` has cardinality `1` (`{∅}`). -/
theorem natCard_evenCard_zero : Nat.card (evenCard 0) = 1 := by
  have : Subsingleton (evenCard 0) := ⟨fun A B ↦ Subtype.ext (by ext ⟨_, hx⟩; omega)⟩
  exact Nat.card_of_subsingleton ⊥

/-- For `n = 1`, `evenCard 1` on `Fin 2` consists of `{∅, Set.univ}` and is a concrete Boolean
set-algebra. -/
theorem isBooleanSetAlgebra_evenCard_one : (evenCard 1).IsBooleanSetAlgebra := by
  have hcases : ∀ {X : Set (Fin 2)}, X ∈ evenCard 1 → X = ∅ ∨ X = Set.univ := fun {X} hX ↦ by
    have hle : X.ncard ≤ 2 := by simpa [Nat.card_fin] using Set.ncard_le_card X
    obtain ⟨k, hk⟩ := mem_evenCard_iff.mp hX
    rcases (show X.ncard = 0 ∨ X.ncard = 2 by omega) with h0 | h2
    exacts [Or.inl ((Set.ncard_eq_zero (s := X)).mp h0),
      Or.inr (Set.eq_of_subset_of_ncard_le (Set.subset_univ X) (by simp [h2]))]
  intro A B hA hB
  rcases hcases hA with rfl | rfl <;> rcases hcases hB with rfl | rfl <;>
    simp [(evenCard 1).empty_mem, (evenCard 1).univ_mem]

/-- For `n = 1`, `evenCard 1` has cardinality `2`. -/
theorem natCard_evenCard_one : Nat.card (evenCard 1) = 2 := by
  simpa using natCard_evenCard (n := 1) le_rfl

/-- For `n = 2`, `E_4` (`evenCard 2` on `Fin 4`) has cardinality `8`. -/
theorem natCard_evenCard_two : Nat.card (evenCard 2) = 8 := by
  simpa using natCard_evenCard (n := 2) (by omega)

/-- Atom assignment pairing the six atoms of `ModularM (Fin 3 ⊕ Fin 3)` (`MO_3`) with the three
complementary pairs `{0, 1} ↔ {2, 3}`, `{0, 2} ↔ {1, 3}`, and `{0, 3} ↔ {1, 2}` of `Fin 4`. -/
@[expose] def mo3AtomSet : Fin 3 ⊕ Fin 3 → Set (Fin 4)
  | .inl 0 => {0, 1} | .inr 0 => {2, 3}
  | .inl 1 => {0, 2} | .inr 1 => {1, 3}
  | .inl 2 => {0, 3} | .inr 2 => {1, 2}

private lemma ncard_mo3AtomSet (s : Fin 3 ⊕ Fin 3) : (mo3AtomSet s).ncard = 2 := by
  rcases s with i | i <;> fin_cases i <;> exact Set.ncard_pair (by decide)

/-- Every two-element atom subset `mo3AtomSet s` belongs to `evenCard 2`. -/
theorem mo3AtomSet_mem_evenCard_two (s : Fin 3 ⊕ Fin 3) : mo3AtomSet s ∈ evenCard 2 := by
  rw [mem_evenCard_iff, ncard_mo3AtomSet]; exact ⟨1, rfl⟩

private lemma compl_mo3AtomSet_inl (i : Fin 3) :
    (mo3AtomSet (.inl i))ᶜ = mo3AtomSet (.inr i) := by
  fin_cases i <;> (ext k; fin_cases k <;> simp [mo3AtomSet])

private lemma compl_mo3AtomSet_inr (i : Fin 3) :
    (mo3AtomSet (.inr i))ᶜ = mo3AtomSet (.inl i) := by
  rw [← compl_mo3AtomSet_inl i, compl_compl]

private lemma mo3AtomSet_injective : Function.Injective mo3AtomSet := by
  intro s t hst
  have hmem : ∀ k : Fin 4, k ∈ mo3AtomSet s ↔ k ∈ mo3AtomSet t := fun k ↦ by rw [hst]
  rcases s with i | i <;> rcases t with j | j <;> fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (exfalso; have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2;
        simp [mo3AtomSet] at h0 h1 h2)

/-- Explicit map from `MO_3` (`ModularM (Fin 3 ⊕ Fin 3)`) into `evenCard 2` sending `bot` to `∅`,
`top` to `Set.univ`, and atoms via `mo3AtomSet`. -/
def mo3ToEvenCardTwo : _root_.ModularM (Fin 3 ⊕ Fin 3) → evenCard 2
  | .bot => ⊥ | .atom s => ⟨mo3AtomSet s, mo3AtomSet_mem_evenCard_two s⟩ | .top => ⊤

/-- `mo3ToEvenCardTwo` reflects and preserves the partial order. -/
@[simp, grind =] theorem mo3ToEvenCardTwo_le_iff {x y : _root_.ModularM (Fin 3 ⊕ Fin 3)} :
    mo3ToEvenCardTwo x ≤ mo3ToEvenCardTwo y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases x with _ | s | _ <;> rcases y with _ | t | _
    · exact bot_le
    · exact bot_le
    · exact bot_le
    · exfalso
      have hcard : (mo3AtomSet s).ncard ≤ (∅ : Set (Fin 4)).ncard := Set.ncard_le_ncard h
      simp [ncard_mo3AtomSet] at hcard
    · have heq : mo3AtomSet s = mo3AtomSet t :=
        Set.eq_of_subset_of_ncard_le h (by rw [ncard_mo3AtomSet, ncard_mo3AtomSet])
      exact (congrArg _root_.ModularM.atom (mo3AtomSet_injective heq)).le
    · exact le_top
    · have hcard : (Set.univ : Set (Fin 4)).ncard ≤ (∅ : Set (Fin 4)).ncard := Set.ncard_le_ncard h
      simp at hcard
    · have hcard : (Set.univ : Set (Fin 4)).ncard ≤ (mo3AtomSet t).ncard := Set.ncard_le_ncard h
      simp [ncard_mo3AtomSet] at hcard
    · exact le_rfl
  · rcases _root_.ModularM.le_def.mp h with rfl | rfl | rfl
    exacts [bot_le, le_top, le_rfl]

/-- `mo3ToEvenCardTwo` commutes with orthocomplementation `ᶜ`. -/
@[simp, grind =] theorem mo3ToEvenCardTwo_compl (x : _root_.ModularM (Fin 3 ⊕ Fin 3)) :
    mo3ToEvenCardTwo xᶜ = (mo3ToEvenCardTwo x)ᶜ := by
  rcases x with _ | (i | i) | _
  exacts [Subtype.ext Set.compl_empty.symm, Subtype.ext (compl_mo3AtomSet_inl i).symm,
    Subtype.ext (compl_mo3AtomSet_inr i).symm, Subtype.ext Set.compl_univ.symm]

private lemma natCard_modularM_fin3_sum_fin3 : Nat.card (_root_.ModularM (Fin 3 ⊕ Fin 3)) = 8 := by
  let e : _root_.ModularM (Fin 3 ⊕ Fin 3) ≃ Unit ⊕ (Unit ⊕ (Fin 3 ⊕ Fin 3)) :=
    { toFun := fun | .bot => .inl () | .top => .inr (.inl ()) | .atom s => .inr (.inr s)
      invFun := fun | .inl () => .bot | .inr (.inl ()) => .top | .inr (.inr s) => .atom s
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨⟩ | (⟨⟩ | s) <;> rfl }
  rw [Nat.card_congr e]; simp

/-- The explicit map `mo3ToEvenCardTwo` is bijective onto `evenCard 2`. -/
theorem bijective_mo3ToEvenCardTwo : Function.Bijective mo3ToEvenCardTwo := by
  have hinj : Function.Injective mo3ToEvenCardTwo := fun _ _ h ↦
    le_antisymm (mo3ToEvenCardTwo_le_iff.mp h.le) (mo3ToEvenCardTwo_le_iff.mp h.ge)
  exact hinj.bijective_of_nat_card_le (by rw [natCard_evenCard_two, natCard_modularM_fin3_sum_fin3])

/-- Explicit orthoposet isomorphism between `E_4` (`evenCard 2` on `Fin 4`) and the horizontal sum
`MO_3` (`ModularM (Fin 3 ⊕ Fin 3)`), pairing the complementary two-element subsets
`{0, 1} ↔ {2, 3}`, `{0, 2} ↔ {1, 3}`, and `{0, 3} ↔ {1, 2}`. -/
noncomputable def evenCardTwoIsoMO3 :
    OrthoposetIso (evenCard 2) (_root_.ModularM (Fin 3 ⊕ Fin 3)) :=
  (OrthoposetIso.ofOrderIsoCompl
    { toEquiv := Equiv.ofBijective mo3ToEvenCardTwo bijective_mo3ToEvenCardTwo
      map_rel_iff' := mo3ToEvenCardTwo_le_iff }
    mo3ToEvenCardTwo_compl).symm

/-- Inverse evaluation of `evenCardTwoIsoMO3` agrees with `mo3ToEvenCardTwo`. -/
@[simp, grind =] theorem evenCardTwoIsoMO3_symm_apply (x : _root_.ModularM (Fin 3 ⊕ Fin 3)) :
    evenCardTwoIsoMO3.symm x = mo3ToEvenCardTwo x := by
  rw [evenCardTwoIsoMO3, OrthoposetIso.symm_symm, OrthoposetIso.ofOrderIsoCompl_apply]
  rfl

/-- Underlying set of `mo3ToEvenCardTwo (.atom s)` is `mo3AtomSet s`. -/
@[simp, norm_cast, grind =] theorem coe_mo3ToEvenCardTwo_atom (s : Fin 3 ⊕ Fin 3) :
    ((mo3ToEvenCardTwo (.atom s) : evenCard 2) : Set (Fin 4)) = mo3AtomSet s := by rfl

/-- `evenCardTwoIsoMO3.symm` sends `atom s` to the paired two-element subset `mo3AtomSet s`. -/
@[grind =] theorem coe_evenCardTwoIsoMO3_symm_atom (s : Fin 3 ⊕ Fin 3) :
    ((evenCardTwoIsoMO3.symm (.atom s) : evenCard 2) : Set (Fin 4)) = mo3AtomSet s := by
  rw [evenCardTwoIsoMO3_symm_apply, coe_mo3ToEvenCardTwo_atom]

/-- Forward evaluation of `evenCardTwoIsoMO3` on `mo3ToEvenCardTwo x`. -/
@[simp, grind =] theorem evenCardTwoIsoMO3_mo3ToEvenCardTwo (x : _root_.ModularM (Fin 3 ⊕ Fin 3)) :
    evenCardTwoIsoMO3 (mo3ToEvenCardTwo x) = x := by
  rw [← evenCardTwoIsoMO3_symm_apply]
  exact evenCardTwoIsoMO3.apply_symm_apply x

/-- `E_4` (`evenCard 2` on `Fin 4`) is a lattice-ordered concrete logic (hence a set-representable
orthomodular lattice). -/
theorem isLatticeOrdered_evenCard_two : (evenCard 2).IsLatticeOrdered := by
  simp only [isLatticeOrdered_iff_exists_isLUB, isLUB_pair_iff_le]
  intro A B
  let e : _root_.ModularM (Fin 3 ⊕ Fin 3) ≃o evenCard 2 := evenCardTwoIsoMO3.symm.toOrderIso
  exact ⟨e (e.symm A ⊔ e.symm B), ⟨e.symm_apply_le.mp le_sup_left, e.symm_apply_le.mp le_sup_right⟩,
    fun _ hAU hBU ↦ e.le_symm_apply.mp (sup_le (e.symm.monotone hAU) (e.symm.monotone hBU))⟩

/-- Set-theoretic binary union fails to preserve `evenCard 2`: `{0, 1}` and `{0, 2}` belong to
`evenCard 2`, whereas `{0, 1} ∪ {0, 2} = {0, 1, 2}` has cardinality `3` and lies outside
`evenCard 2`. -/
theorem union_pair_notMem_evenCard_two :
    ({0, 1} : Set (Fin 4)) ∈ evenCard 2 ∧
      ({0, 2} : Set (Fin 4)) ∈ evenCard 2 ∧
      (({0, 1} : Set (Fin 4)) ∪ {0, 2}) ∉ evenCard 2 := by
  refine ⟨mo3AtomSet_mem_evenCard_two (.inl 0), mo3AtomSet_mem_evenCard_two (.inl 1), ?_⟩
  rw [mem_evenCard_iff]
  have hunion : (({0, 1} : Set (Fin 4)) ∪ {0, 2}) = {0, 1, 2} := by
    ext k; fin_cases k <;> simp
  have hcard : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  rw [hunion, hcard]
  decide

/-- Explicit failure of the distributive law on `{0, 1}`, `{0, 2}`, and `{1, 2}` in the
orthomodular lattice `(evenCard 2, ⊆)`:
`{0, 1} ⊓ ({0, 2} ⊔ {1, 2}) = {0, 1} ≠ ∅ = ({0, 1} ⊓ {0, 2}) ⊔ ({0, 1} ⊓ {1, 2})`. -/
theorem not_distrib_evenCard_two :
    let inst : ComplOrthomodularLattice (evenCard 2) :=
      toComplOrthomodularLattice isLatticeOrdered_evenCard_two
    let A : evenCard 2 := ⟨{0, 1}, mo3AtomSet_mem_evenCard_two (.inl 0)⟩
    let B : evenCard 2 := ⟨{0, 2}, mo3AtomSet_mem_evenCard_two (.inl 1)⟩
    let C : evenCard 2 := ⟨{1, 2}, mo3AtomSet_mem_evenCard_two (.inr 2)⟩
    @Min.min _ inst.toMin A (@Max.max _ inst.toMax B C) ≠
      @Max.max _ inst.toMax (@Min.min _ inst.toMin A B) (@Min.min _ inst.toMin A C) := by
  let _ : ComplOrthomodularLattice (evenCard 2) :=
    toComplOrthomodularLattice isLatticeOrdered_evenCard_two
  let e : _root_.ModularM (Fin 3 ⊕ Fin 3) ≃o evenCard 2 := evenCardTwoIsoMO3.symm.toOrderIso
  have hA : (⟨{0, 1}, mo3AtomSet_mem_evenCard_two (.inl 0)⟩ : evenCard 2) = e (.atom (.inl 0)) := by
    apply Subtype.ext; exact (coe_evenCardTwoIsoMO3_symm_atom (.inl 0)).symm
  have hB : (⟨{0, 2}, mo3AtomSet_mem_evenCard_two (.inl 1)⟩ : evenCard 2) = e (.atom (.inl 1)) := by
    apply Subtype.ext; exact (coe_evenCardTwoIsoMO3_symm_atom (.inl 1)).symm
  have hC : (⟨{1, 2}, mo3AtomSet_mem_evenCard_two (.inr 2)⟩ : evenCard 2) = e (.atom (.inr 2)) := by
    apply Subtype.ext; exact (coe_evenCardTwoIsoMO3_symm_atom (.inr 2)).symm
  dsimp only
  rw [hA, hB, hC]
  rw [← e.map_sup, ← e.map_inf, ← e.map_inf, ← e.map_inf, ← e.map_sup, ne_eq, e.eq_iff_eq]
  rw [_root_.ModularM.atom_sup_atom_of_ne Sum.inl_ne_inr, _root_.ModularM.inf_top,
    _root_.ModularM.atom_inf_atom_of_ne (by decide),
    _root_.ModularM.atom_inf_atom_of_ne Sum.inl_ne_inr,
    _root_.ModularM.bot_sup]
  decide

/-- `E_4` (`evenCard 2` on `Fin 4`) is not a concrete Boolean set-algebra. -/
theorem not_isBooleanSetAlgebra_evenCard_two : ¬ (evenCard 2).IsBooleanSetAlgebra :=
  fun h ↦ union_pair_notMem_evenCard_two.2.2
    (h union_pair_notMem_evenCard_two.1 union_pair_notMem_evenCard_two.2.1).1

/-- For `n = 3`, `E_6` (`evenCard 3` on `Fin 6`) has cardinality `32`. -/
theorem natCard_evenCard_three : Nat.card (evenCard 3) = 32 := by
  simpa using natCard_evenCard (n := 3) (by omega)

/-- For `1 ≤ n`, the two-element subset `{0, 1}` belongs to `evenCard n`. -/
theorem pair_zero_one_mem_evenCard {n : ℕ} (hn : 1 ≤ n) :
    ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin (2 * n))) ∈ evenCard n := by
  rw [mem_evenCard_iff, Set.ncard_pair (by simp [Fin.ext_iff])]; exact ⟨1, rfl⟩

/-- For `2 ≤ n`, the two-element subset `{1, 2}` belongs to `evenCard n`. -/
theorem pair_one_two_mem_evenCard {n : ℕ} (hn : 2 ≤ n) :
    ({⟨1, by omega⟩, ⟨2, by omega⟩} : Set (Fin (2 * n))) ∈ evenCard n := by
  rw [mem_evenCard_iff, Set.ncard_pair (by simp [Fin.ext_iff])]; exact ⟨1, rfl⟩

/-- For every `3 ≤ n`, the overlapping two-element events `{0, 1}` and `{1, 2}` in `evenCard n`
possess no least upper bound in `(evenCard n, ⊆)`, since the four-element upper bounds
`{0, 1, 2, 3}` and `{0, 1, 2, 4}` intersect in `{0, 1, 2}` of odd cardinality `3`. -/
theorem not_exists_isLUB_pair_evenCard {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ S : evenCard n, IsLUB
      {⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, pair_zero_one_mem_evenCard (by omega)⟩,
       ⟨{⟨1, by omega⟩, ⟨2, by omega⟩}, pair_one_two_mem_evenCard (by omega)⟩} S := by
  rintro ⟨S, hS⟩
  let e₀ : Fin (2 * n) := ⟨0, by omega⟩
  let e₁ : Fin (2 * n) := ⟨1, by omega⟩
  let e₂ : Fin (2 * n) := ⟨2, by omega⟩
  let e₃ : Fin (2 * n) := ⟨3, by omega⟩
  let e₄ : Fin (2 * n) := ⟨4, by omega⟩
  let A : evenCard n := ⟨{e₀, e₁}, pair_zero_one_mem_evenCard (by omega)⟩
  let B : evenCard n := ⟨{e₁, e₂}, pair_one_two_mem_evenCard (by omega)⟩
  have hT_card : ({e₀, e₁, e₂} : Set (Fin (2 * n))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [e₀, e₁, e₂, Fin.ext_iff]),
      Set.ncard_pair (by simp [e₁, e₂, Fin.ext_iff])]
  have hU₃_mem : ({e₀, e₁, e₂, e₃} : Set (Fin (2 * n))) ∈ evenCard n := by
    rw [mem_evenCard_iff,
      Set.ncard_insert_of_notMem (by simp [e₀, e₁, e₂, e₃, Fin.ext_iff]),
      Set.ncard_insert_of_notMem (by simp [e₁, e₂, e₃, Fin.ext_iff]),
      Set.ncard_pair (by simp [e₂, e₃, Fin.ext_iff])]
    exact ⟨2, rfl⟩
  have hU₄_mem : ({e₀, e₁, e₂, e₄} : Set (Fin (2 * n))) ∈ evenCard n := by
    rw [mem_evenCard_iff,
      Set.ncard_insert_of_notMem (by simp [e₀, e₁, e₂, e₄, Fin.ext_iff]),
      Set.ncard_insert_of_notMem (by simp [e₁, e₂, e₄, Fin.ext_iff]),
      Set.ncard_pair (by simp [e₂, e₄, Fin.ext_iff])]
    exact ⟨2, rfl⟩
  let U₃ : evenCard n := ⟨{e₀, e₁, e₂, e₃}, hU₃_mem⟩
  let U₄ : evenCard n := ⟨{e₀, e₁, e₂, e₄}, hU₄_mem⟩
  have hAS : (A : Set (Fin (2 * n))) ⊆ S := hS.1 (Set.mem_insert A {B})
  have hBS : (B : Set (Fin (2 * n))) ⊆ S := hS.1 (Set.mem_insert_of_mem A rfl)
  have hT_sub_S : ({e₀, e₁, e₂} : Set (Fin (2 * n))) ⊆ S := by
    rintro x (rfl | rfl | rfl)
    exacts [hAS (Set.mem_insert e₀ {e₁}), hAS (Set.mem_insert_of_mem e₀ rfl),
      hBS (Set.mem_insert_of_mem e₁ rfl)]
  have hSU₃ : (S : Set (Fin (2 * n))) ⊆ U₃ := by
    refine hS.2 ?_
    rintro _ (rfl | rfl) <;> rintro x (rfl | rfl) <;> simp [U₃, e₀, e₁, e₂]
  have hSU₄ : (S : Set (Fin (2 * n))) ⊆ U₄ := by
    refine hS.2 ?_
    rintro _ (rfl | rfl) <;> rintro x (rfl | rfl) <;> simp [U₄, e₀, e₁, e₂]
  have hS_sub_T : (S : Set (Fin (2 * n))) ⊆ {e₀, e₁, e₂} := by
    intro x hx
    have hx₃ := hSU₃ hx
    have hx₄ := hSU₄ hx
    simp only [U₃, U₄, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₃ hx₄ ⊢
    rcases hx₃ with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exfalso; rcases hx₄ with h | h | h | h <;> simp [e₀, e₁, e₂, e₃, e₄, Fin.ext_iff] at h
  have hSeq : (S : Set (Fin (2 * n))) = {e₀, e₁, e₂} := Set.Subset.antisymm hS_sub_T hT_sub_S
  have heven : Even 3 := by
    have hS_even : Even (S : Set (Fin (2 * n))).ncard := mem_evenCard_iff.mp S.property
    rwa [hSeq, hT_card] at hS_even
  exact absurd heven (by decide)

/-- Dual non-existence of greatest lower bounds in `evenCard n` for `3 ≤ n`: the complements of
`{0, 1}` and `{1, 2}` possess no greatest lower bound in `(evenCard n, ⊆)`. -/
theorem not_exists_isGLB_compl_pair_evenCard {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ D : evenCard n, IsGLB
      {(⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, pair_zero_one_mem_evenCard (by omega)⟩ : evenCard n)ᶜ,
       (⟨{⟨1, by omega⟩, ⟨2, by omega⟩}, pair_one_two_mem_evenCard (by omega)⟩ : evenCard n)ᶜ} D :=
  fun ⟨D, hD⟩ ↦ not_exists_isLUB_pair_evenCard hn
    ⟨Dᶜ, Orthoposet.isGLB_pair_compl_iff_isLUB.mp hD⟩

/-- For every `3 ≤ n`, the even-cardinality concrete logic `E_{2n}` (`evenCard n`) is not
lattice-ordered. -/
theorem not_isLatticeOrdered_evenCard_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ (evenCard n).IsLatticeOrdered :=
  fun h ↦ not_exists_isLUB_pair_evenCard hn (h _ _).1

/-- `E_6` (`evenCard 3` on `Fin 6`) is a symmetric-difference-closed concrete orthomodular poset
that is not lattice-ordered. -/
theorem not_isLatticeOrdered_evenCard_three : ¬ (evenCard 3).IsLatticeOrdered :=
  not_isLatticeOrdered_evenCard_of_three_le le_rfl

/-- Complete Boolean classification of `evenCard n`: `(evenCard n).IsBooleanSetAlgebra` holds if
and only if `n ≤ 1`. -/
@[grind =] theorem isBooleanSetAlgebra_evenCard_iff {n : ℕ} :
    (evenCard n).IsBooleanSetAlgebra ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · by_contra! hgt
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hge3
    exacts [not_isBooleanSetAlgebra_evenCard_two h,
      not_isLatticeOrdered_evenCard_of_three_le hge3 h.isLatticeOrdered]
  · interval_cases n
    exacts [isBooleanSetAlgebra_evenCard_zero, isBooleanSetAlgebra_evenCard_one]

/-- Complete lattice-order classification of `evenCard n`: `(evenCard n).IsLatticeOrdered` holds if
and only if `n ≤ 2`. -/
@[grind =] theorem isLatticeOrdered_evenCard_iff {n : ℕ} :
    (evenCard n).IsLatticeOrdered ↔ n ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · by_contra! hgt
    exact not_isLatticeOrdered_evenCard_of_three_le hgt h
  · interval_cases n
    exacts [isBooleanSetAlgebra_evenCard_zero.isLatticeOrdered,
      isBooleanSetAlgebra_evenCard_one.isLatticeOrdered, isLatticeOrdered_evenCard_two]

end EvenCardHierarchy
end ConcreteLogic

end PaperLib
