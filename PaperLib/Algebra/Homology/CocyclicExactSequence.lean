module

public import PaperLib.Algebra.Homology.CocyclicBicomplex
public import TauCeti.Algebra.Homology.Embedding.UpAdd
public import TauCeti.Algebra.Homology.ModuleCat.Extend
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Periodicity and Connes' SBI Long Exact Sequence

For an abstract cocyclic cochain complex `C` over a commutative ring `R`, the horizontal and
vertical differentials of Connes' cyclic bicomplex depend only on the parity of the column index.
Consequently, shifting a total cochain of degree `m` two columns to the right defines the
periodicity cochain map `S : totalComplex.extend (ComplexShape.embeddingUpAdd 2) ⟶ totalComplex`
and the induced periodicity operator `totalHomologyPeriodicity : H^m(Tot) ⟶ H^(m+2)(Tot)`.
Projecting onto column zero gives `totalComplexToHochschild : C.totalComplex ⟶ C.hochschildComplex`
and `I : H^m(Tot) ⟶ HH^m(C)`, whose restriction along `C.cyclicComplexToTotal` is the canonical
comparison map `C.toHochschild m`.

When `C` is equipped with an extra degeneracy `s : C.ExtraDegeneracy`, the contracting homotopy of
the bar complex yields exactness at every junction of Connes' SBI long exact sequence on total
cohomology:
- `I : H^0(Tot) ⟶ HH^0(C)` is an isomorphism and `I : H^1(Tot) ⟶ HH^1(C)` is injective (already
  without an extra degeneracy);
- `H^m(Tot) →[S] H^(m+2)(Tot) →[I] HH^(m+2)(C)` is exact;
- `H^(m+1)(Tot) →[I] HH^(m+1)(C) →[B] H^m(Tot)` is exact;
- `HH^(m+1)(C) →[B] H^m(Tot) →[S] H^(m+2)(Tot)` is exact.

Whenever `q + 1` is a unit in `R` for every `q < m + 2` (and globally over any `ℚ`-algebra),
`C.cyclicComplexToTotal` is a quasi-isomorphism through degree `m + 2`. Transporting
`totalHomologyPeriodicity` across these isomorphisms defines Connes' periodicity operator
`periodicity : C.cyclicCohomology m ⟶ C.cyclicCohomology (m + 2)` (`periodicityRat` over a
`ℚ`-algebra) and yields all three exactness junctions of Connes' SBI sequence on
`C.cyclicCohomology` and `C.hochschildCohomology`.

## Main declarations
- `Homology.CocyclicCochainComplex.totalPeriodicity`, `totalToHochschild`,
  `totalComplexPeriodicity`, `totalHomologyPeriodicity`, `totalComplexToHochschild`: cochain and
  homology periodicity `S` and column-zero projection `I` on the total complex.
- `Homology.CocyclicCochainComplex.isIso_homologyMap_totalComplexToHochschild_zero`,
  `injective_homologyMap_totalComplexToHochschild_one`, `ExtraDegeneracy.totalHomologyConnesB`,
  `ExtraDegeneracy.exact_totalHomologyPeriodicity_homologyMap_totalComplexToHochschild`,
  `ExtraDegeneracy.exact_homologyMap_totalComplexToHochschild_totalHomologyConnesB`,
  `ExtraDegeneracy.exact_totalHomologyConnesB_totalHomologyPeriodicity`: exactness of the SBI
  sequence on total cohomology.
- `Homology.CocyclicCochainComplex.periodicity`, `periodicityRat`,
  `ExtraDegeneracy.exact_toHochschild_connesBMap`,
  `ExtraDegeneracy.exact_connesBMap_periodicity`,
  `ExtraDegeneracy.exact_periodicity_toHochschild`: periodicity `S` and the three SBI exactness
  junctions on cyclic and Hochschild cohomology.

## References

* Kylie Bennett, Elizabeth Heil, Jacob Laubacher, *Secondary Hochschild cohomology and
  derivations*, arXiv:2302.11620 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open CategoryTheory

universe u v

namespace Homology
namespace CocyclicCochainComplex

/-! ### 1. Cochain-level periodicity `S` and column-zero projection `I` -/

section Cochains

variable {R : Type u} [CommSemiring R] (C : CocyclicCochainComplex R)

/-- The periodicity map `Tot^m → Tot^(m+2)` on total cochains, shifting the component in row `q`
from column `m - q` to column `m + 2 - q`. -/
def totalPeriodicity (m : ℕ) : C.totalCochains m →ₗ[R] C.totalCochains (m + 2) :=
  Submodule.inclusion (C.totalCochains_mono (Nat.le_add_right m 2))

/-- The periodicity map does not change the underlying family of cochains. -/
@[simp]
theorem coe_totalPeriodicity_apply {m : ℕ} (x : C.totalCochains m) :
    (C.totalPeriodicity m x : ∀ q : ℕ, C.cochain q) = x := by rfl

/-- The periodicity map on total cochains is injective. -/
theorem totalPeriodicity_injective (m : ℕ) : Function.Injective (C.totalPeriodicity m) :=
  Submodule.inclusion_injective _

/-- A total cochain of degree `m + 2` lies in the range of `totalPeriodicity` exactly when its
components in columns zero and one (rows `m + 2` and `m + 1`) vanish. -/
theorem mem_range_totalPeriodicity_iff {m : ℕ} {x : C.totalCochains (m + 2)} :
    x ∈ LinearMap.range (C.totalPeriodicity m) ↔
      (x : ∀ q : ℕ, C.cochain q) (m + 1) = 0 ∧ (x : ∀ q : ℕ, C.cochain q) (m + 2) = 0 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ⟨⟨x.val, ?_⟩, rfl⟩⟩
  · rintro ⟨y, rfl⟩
    exact ⟨C.coe_totalCochains_apply_of_lt y (by omega),
      C.coe_totalCochains_apply_of_lt y (by omega)⟩
  · refine mem_totalCochains_iff.2 fun q hq ↦ ?_
    obtain rfl | rfl | hq : q = m + 1 ∨ q = m + 2 ∨ m + 2 < q := by omega
    exacts [h₁, h₂, C.coe_totalCochains_apply_of_lt x hq]

/-- The projection of a total cochain of degree `m` onto its component in column zero, row `m`. -/
def totalToHochschild (m : ℕ) : C.totalCochains m →ₗ[R] C.cochain m :=
  LinearMap.proj m ∘ₗ (C.totalCochains m).subtype

/-- The projection onto column zero returns the row-`m` component. -/
@[simp]
theorem totalToHochschild_apply {m : ℕ} (x : C.totalCochains m) :
    C.totalToHochschild m x = (x : ∀ q : ℕ, C.cochain q) m := by rfl

/-- The projection onto column zero vanishes on the image of `totalPeriodicity`. -/
theorem totalToHochschild_totalPeriodicity {m : ℕ} (x : C.totalCochains m) :
    C.totalToHochschild (m + 2) (C.totalPeriodicity m x) = 0 := by simp

/-- Projecting a cyclic cochain included into column zero back onto column zero yields the same
cochain. -/
theorem totalToHochschild_cyclicCochainsToTotal {m : ℕ} (φ : C.cyclicCochains m) :
    C.totalToHochschild m (C.cyclicCochainsToTotal m φ) = φ := by
  rw [totalToHochschild_apply, coe_cyclicCochainsToTotal_apply, Pi.single_eq_same]

private theorem bicomplexHorizontal_sub_apply {m : ℕ} (x : C.totalCochains m) (k : ℕ) :
    C.bicomplexHorizontal (m + 2 - k) k ((x : ∀ q : ℕ, C.cochain q) k) =
      C.bicomplexHorizontal (m - k) k ((x : ∀ q : ℕ, C.cochain q) k) := by
  by_cases hk : k ≤ m
  · rw [Nat.sub_add_comm hk, bicomplexHorizontal_add_two]
  · rw [C.coe_totalCochains_apply_of_lt x (by omega), map_zero, map_zero]

private theorem bicomplexVertical_sub_apply {m : ℕ} (x : C.totalCochains m) (k : ℕ) :
    C.bicomplexVertical (m + 2 - k) k ((x : ∀ q : ℕ, C.cochain q) k) =
      C.bicomplexVertical (m - k) k ((x : ∀ q : ℕ, C.cochain q) k) := by
  by_cases hk : k ≤ m
  · rw [Nat.sub_add_comm hk, bicomplexVertical_add_two]
  · rw [C.coe_totalCochains_apply_of_lt x (by omega), map_zero, map_zero]

/-- The periodicity map on total cochains commutes with the total differential. -/
@[simp]
theorem totalDifferential_totalPeriodicity {m : ℕ} (x : C.totalCochains m) :
    C.totalDifferential (m + 2) (C.totalPeriodicity m x) =
      C.totalPeriodicity (m + 1) (C.totalDifferential m x) := by
  apply Subtype.ext; funext q
  cases q with
  | zero =>
    simp only [totalDifferential_apply_zero, coe_totalPeriodicity_apply,
      bicomplexHorizontal_add_two]
  | succ q =>
    simp only [totalDifferential_apply_succ, coe_totalPeriodicity_apply]
    rw [C.bicomplexVertical_sub_apply x q, ← C.bicomplexHorizontal_sub_apply x (q + 1)]

/-- The projection onto column zero commutes with the differentials from `totalDifferential` to
`coboundary`. -/
theorem totalToHochschild_totalDifferential {m : ℕ} (x : C.totalCochains m) :
    C.totalToHochschild (m + 1) (C.totalDifferential m x) =
      C.coboundary m (C.totalToHochschild m x) := by
  rw [totalToHochschild_apply, totalDifferential_apply_succ, Nat.sub_self,
    C.bicomplexVertical_of_even Even.zero, C.coe_totalCochains_apply_of_lt x (Nat.lt_succ_self m),
    map_zero, add_zero, totalToHochschild_apply]

namespace ExtraDegeneracy

variable {C}

/-- **Killing column one.** Given a total cochain `y` of degree `m + 2` vanishing in column zero
whose column-one component is a `b'`-cocycle, adding `D(s(y_{m+1}))` in column one moves `y` into
the image of `totalPeriodicity`. -/
theorem exists_totalPeriodicity_eq_add_totalDifferential (s : C.ExtraDegeneracy) {m : ℕ}
    (y : C.totalCochains (m + 2)) (hy₂ : (y : ∀ q : ℕ, C.cochain q) (m + 2) = 0)
    (hy₁ : C.barCoboundary (m + 1) ((y : ∀ q : ℕ, C.cochain q) (m + 1)) = 0) :
    ∃ w z, C.totalPeriodicity m w = y + C.totalDifferential (m + 1) z := by
  let z : C.totalCochains (m + 1) :=
    ⟨Pi.single m (s.barContraction m ((y : ∀ q : ℕ, C.cochain q) (m + 1))),
      C.single_mem_totalCochains (Nat.le_succ m) _⟩
  have hz₁ : (C.totalDifferential (m + 1) z : ∀ q : ℕ, C.cochain q) (m + 1) =
      -(y : ∀ q : ℕ, C.cochain q) (m + 1) := by
    have h := s.barCoboundary_barContraction_add_barContraction_barCoboundary m
      ((y : ∀ q : ℕ, C.cochain q) (m + 1))
    rw [hy₁, map_zero, add_zero] at h; simp [z, h]
  have hz₂ : (C.totalDifferential (m + 1) z : ∀ q : ℕ, C.cochain q) (m + 2) = 0 := by
    simp [z, Pi.single_eq_of_ne (show m + 1 + 1 ≠ m by omega)]
  obtain ⟨w, hw⟩ := (C.mem_range_totalPeriodicity_iff
    (x := y + C.totalDifferential (m + 1) z)).2 ⟨by simp [hz₁], by simp [hz₂, hy₂]⟩
  exact ⟨w, z, hw⟩

end ExtraDegeneracy

end Cochains

/-! ### 2. Categorical cochain maps, homology maps, and initial exactness -/

section Complex

variable {R : Type u} [CommRing R] (C : CocyclicCochainComplex R)

/-- The periodicity cochain map `totalComplex.extend (embeddingUpAdd 2) ⟶ totalComplex`. -/
def totalComplexPeriodicity :
    C.totalComplex.extend (ComplexShape.embeddingUpAdd 2) ⟶ C.totalComplex where
  f
    | 0 => 0
    | 1 => 0
    | m + 2 =>
      (C.totalComplex.extendXIso _ (ComplexShape.embeddingUpAdd_f 2 m)).hom ≫
        (C.totalComplexXIso m).hom ≫ ModuleCat.ofHom (C.totalPeriodicity m) ≫
          (C.totalComplexXIso (m + 2)).inv
  comm' := by
    rintro i _ rfl
    match i with
    | 0 => exact (HomologicalComplex.isZero_extend_X _ _ 0 fun _ ↦ by simp).eq_of_src _ _
    | 1 => exact (HomologicalComplex.isZero_extend_X _ _ 1 fun _ ↦ by simp).eq_of_src _ _
    | m + 2 =>
      rw [Nat.add_right_comm m 2 1, HomologicalComplex.extend_d_eq _ _
        (ComplexShape.embeddingUpAdd_f 2 m) (ComplexShape.embeddingUpAdd_f 2 (m + 1))]
      dsimp only
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      apply (ModuleCat.mono_iff_injective (C.totalComplexXIso (m + 3)).hom).1 inferInstance
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, totalComplex_d_apply,
        Iso.inv_hom_id_apply, ModuleCat.hom_ofHom]
      exact C.totalDifferential_totalPeriodicity _

/-- Under the term identifications `totalComplexXIso`, `totalComplexPeriodicity` is
`totalPeriodicity` in degree `m + 2`. -/
@[reassoc, elementwise]
theorem totalComplexPeriodicity_f (m : ℕ) :
    C.totalComplexPeriodicity.f (m + 2) ≫ (C.totalComplexXIso (m + 2)).hom =
      (C.totalComplex.extendXIso _ (ComplexShape.embeddingUpAdd_f 2 m)).hom ≫
        (C.totalComplexXIso m).hom ≫ ModuleCat.ofHom (C.totalPeriodicity m) := by
  simp [totalComplexPeriodicity]

/-- The periodicity map `S : H^m(Tot) ⟶ H^(m+2)(Tot)` on the cohomology of the total complex. -/
def totalHomologyPeriodicity (m : ℕ) :
    C.totalComplex.homology m ⟶ C.totalComplex.homology (m + 2) :=
  (C.totalComplex.extendHomologyIso (ComplexShape.embeddingUpAdd 2)
      (ComplexShape.embeddingUpAdd_f 2 m)).inv ≫
    HomologicalComplex.homologyMap C.totalComplexPeriodicity (m + 2)

/-- The cochain map `totalComplex ⟶ hochschildComplex` projecting onto column zero. -/
def totalComplexToHochschild : C.totalComplex ⟶ C.hochschildComplex where
  f m := (C.totalComplexXIso m).hom ≫ ModuleCat.ofHom (C.totalToHochschild m) ≫
    (C.hochschildComplexXIso m).inv
  comm' := by
    rintro m _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    apply (ModuleCat.mono_iff_injective (C.hochschildComplexXIso (m + 1)).hom).1 inferInstance
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hochschildComplex_d_apply,
      totalComplex_d_apply, Iso.inv_hom_id_apply, ModuleCat.hom_ofHom]
    exact (C.totalToHochschild_totalDifferential _).symm

/-- Under the term identifications, `totalComplexToHochschild` is `totalToHochschild`. -/
@[reassoc, elementwise]
theorem totalComplexToHochschild_f (m : ℕ) :
    C.totalComplexToHochschild.f m ≫ (C.hochschildComplexXIso m).hom =
      (C.totalComplexXIso m).hom ≫ ModuleCat.ofHom (C.totalToHochschild m) := by
  simp [totalComplexToHochschild]

/-- Including cyclic cochains into column zero and projecting back onto column zero yields the
inclusion `cyclicComplexι`. -/
@[reassoc (attr := simp)]
theorem cyclicComplexToTotal_comp_totalComplexToHochschild :
    C.cyclicComplexToTotal ≫ C.totalComplexToHochschild = C.cyclicComplexι := by
  refine HomologicalComplex.hom_ext _ _ fun m ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  apply (ModuleCat.mono_iff_injective (C.hochschildComplexXIso m).hom).1 inferInstance
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    totalComplexToHochschild_f_apply, cyclicComplexToTotal_f_apply, cyclicComplexι_f_apply]
  exact C.totalToHochschild_cyclicCochainsToTotal _

/-- The projection onto column zero vanishes on the image of `totalComplexPeriodicity`. -/
@[reassoc (attr := simp)]
theorem totalComplexPeriodicity_comp_totalComplexToHochschild :
    C.totalComplexPeriodicity ≫ C.totalComplexToHochschild = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  match i with
  | 0 => exact (HomologicalComplex.isZero_extend_X _ _ 0 fun _ ↦ by simp).eq_of_src _ _
  | 1 => exact (HomologicalComplex.isZero_extend_X _ _ 1 fun _ ↦ by simp).eq_of_src _ _
  | m + 2 =>
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    apply (ModuleCat.mono_iff_injective (C.hochschildComplexXIso (m + 2)).hom).1 inferInstance
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      totalComplexToHochschild_f_apply, totalComplexPeriodicity_f_apply,
      HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
    exact C.totalToHochschild_totalPeriodicity _

/-- The periodicity map sends the homology class of a cycle `x` of degree `m` to the class of `x`
shifted into degree `m + 2`. -/
theorem totalHomologyPeriodicity_homologyπ (m : ℕ) (x : C.totalComplex.X m)
    (hx : C.totalComplex.d m (m + 1) x = 0) :
    C.totalHomologyPeriodicity m (C.totalComplex.homologyπ m
        (C.totalComplex.moduleCatCyclesMk x (m + 1) (CochainComplex.next ℕ m) hx)) =
      C.totalComplex.homologyπ (m + 2) (C.totalComplex.moduleCatCyclesMk
        ((C.totalComplexXIso (m + 2)).inv
          (C.totalPeriodicity m ((C.totalComplexXIso m).hom x)))
        (m + 3) (CochainComplex.next ℕ (m + 2)) (by
          apply (ModuleCat.mono_iff_injective (C.totalComplexXIso (m + 3)).hom).1 inferInstance
          rw [totalComplex_d_apply, Iso.inv_hom_id_apply, totalDifferential_totalPeriodicity,
            ← totalComplex_d_apply, hx, map_zero, map_zero, map_zero])) := by
  rw [totalHomologyPeriodicity, ModuleCat.comp_apply,
    HomologicalComplex.extendHomologyIso_inv_homologyπ_moduleCatCyclesMk _ _ _ _ _ _ hx (m + 3)
      (CochainComplex.next ℕ (m + 2)) (by
        rw [HomologicalComplex.extend_d_eq _ _ (ComplexShape.embeddingUpAdd_f 2 m)
          (ComplexShape.embeddingUpAdd_f 2 (m + 1)), ModuleCat.comp_apply,
          ModuleCat.comp_apply, Iso.inv_hom_id_apply, hx, map_zero]),
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  congr 2; apply (ModuleCat.mono_iff_injective (C.totalComplexXIso (m + 2)).hom).1 inferInstance
  rw [totalComplexPeriodicity_f_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

/-- The projection onto column zero sends the class of a total cocycle to the Hochschild class of
its column-zero component. -/
@[simp]
theorem homologyMap_totalComplexToHochschild_totalHomologyMk {m : ℕ}
    (x : LinearMap.ker (C.totalDifferential m)) :
    HomologicalComplex.homologyMap C.totalComplexToHochschild m (C.totalHomologyMk m x) =
      hochschildCohomology.mk C m ⟨(x.val : ∀ q : ℕ, C.cochain q) m,
        mem_hochschildCocycles_iff.2 (by
          rw [← C.totalToHochschild_apply, ← C.totalToHochschild_totalDifferential,
            LinearMap.mem_ker.1 x.property, map_zero])⟩ := by
  have hx := (C.mem_ker_totalDifferential_iff m x.val).1 x.property
  rw [C.totalHomologyMk_eq_homologyπ x
      (C.totalComplex.moduleCatCyclesMk _ (m + 1) (CochainComplex.next ℕ m) hx) (by simp),
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  exact (hochschildCohomology.mk_eq_homologyπ _ _
    (by simp [C.totalComplexToHochschild_f_apply])).symm

/-- The periodicity map sends the class of a total cocycle `x` to the class of
`totalPeriodicity m x`. -/
@[simp]
theorem totalHomologyPeriodicity_totalHomologyMk {m : ℕ}
    (x : LinearMap.ker (C.totalDifferential m)) :
    C.totalHomologyPeriodicity m (C.totalHomologyMk m x) =
      C.totalHomologyMk (m + 2) ⟨C.totalPeriodicity m x.val, by
        rw [LinearMap.mem_ker, C.totalDifferential_totalPeriodicity,
          LinearMap.mem_ker.1 x.property, map_zero]⟩ := by
  have hx := (C.mem_ker_totalDifferential_iff m x.val).1 x.property
  rw [C.totalHomologyMk_eq_homologyπ x
      (C.totalComplex.moduleCatCyclesMk _ (m + 1) (CochainComplex.next ℕ m) hx) (by simp),
    C.totalHomologyPeriodicity_homologyπ]
  exact (C.totalHomologyMk_eq_homologyπ _ _ (by simp)).symm

/-- The composite `I ∘ S : H^m(Tot) ⟶ HH^(m+2)(C)` vanishes. -/
@[reassoc (attr := simp)]
theorem totalHomologyPeriodicity_comp_homologyMap_totalComplexToHochschild (m : ℕ) :
    C.totalHomologyPeriodicity m ≫
        HomologicalComplex.homologyMap C.totalComplexToHochschild (m + 2) = 0 := by
  rw [totalHomologyPeriodicity, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    totalComplexPeriodicity_comp_totalComplexToHochschild,
    HomologicalComplex.homologyMap_zero, Limits.comp_zero]

/-- The comparison map `I : HCⁿ(C) ⟶ HHⁿ(C)` factors through `Hⁿ(Tot)`. -/
@[reassoc (attr := simp)]
theorem homologyMap_cyclicComplexToTotal_comp_homologyMap_totalComplexToHochschild (n : ℕ) :
    HomologicalComplex.homologyMap C.cyclicComplexToTotal n ≫
        HomologicalComplex.homologyMap C.totalComplexToHochschild n = C.toHochschild n := by
  rw [← HomologicalComplex.homologyMap_comp,
    cyclicComplexToTotal_comp_totalComplexToHochschild, toHochschild_def]

/-- In degree zero, `I : H^0(Tot) ⟶ HH^0(C)` is an isomorphism. -/
instance isIso_homologyMap_totalComplexToHochschild_zero :
    IsIso (HomologicalComplex.homologyMap C.totalComplexToHochschild 0) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := C.totalHomologyMk_surjective 0 c
    rw [homologyMap_totalComplexToHochschild_totalHomologyMk,
      hochschildCohomology.mk_eq_zero_iff, hochschildCoboundaries_zero, Submodule.mem_bot] at hc
    rw [totalHomologyMk_zero_eq_zero_iff]
    exact Subtype.ext (Subtype.ext (funext fun q ↦
      q.casesOn hc fun q ↦ C.coe_totalCochains_apply_of_lt x.val q.succ_pos))
  · obtain ⟨φ, rfl⟩ := hochschildCohomology.mk_surjective C 0 c
    have hφ : φ.val ∈ C.cyclicCochains 0 := by simp
    refine ⟨C.totalHomologyMk 0 ⟨_, C.cyclicCochainsToTotal_mem_ker
      ⟨⟨φ, hφ⟩, mem_cyclicCocycles_iff.2 (mem_hochschildCocycles_iff.1 φ.property)⟩⟩, ?_⟩
    rw [homologyMap_totalComplexToHochschild_totalHomologyMk]; congr 1; exact Subtype.ext (by simp)

/-- In degree one, `I : H^1(Tot) ⟶ HH^1(C)` is injective. -/
theorem injective_homologyMap_totalComplexToHochschild_one :
    Function.Injective (HomologicalComplex.homologyMap C.totalComplexToHochschild 1) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨x, rfl⟩ := C.totalHomologyMk_surjective 1 c
  rw [homologyMap_totalComplexToHochschild_totalHomologyMk,
    hochschildCohomology.mk_eq_zero_iff, mem_hochschildCoboundaries_succ_iff] at hc
  obtain ⟨χ, hχ⟩ := hc
  let w : C.totalCochains 0 := ⟨Pi.single 0 χ, C.single_mem_totalCochains le_rfl χ⟩
  rw [totalHomologyMk_succ_eq_zero_iff]
  refine ⟨w, Subtype.ext (funext fun q ↦ ?_)⟩
  have hD := congrArg (fun z : C.totalCochains 2 ↦ (z : ∀ q : ℕ, C.cochain q) 0)
    (LinearMap.mem_ker.1 x.property)
  simp only [totalDifferential_apply_zero, C.bicomplexHorizontal_of_odd odd_one,
    cyclicNorm_zero_eq_one, one_apply_eq_self] at hD
  obtain rfl | rfl | hq : q = 0 ∨ q = 1 ∨ 1 < q := by omega
  exacts [by simp [w, C.cyclicOp_zero_eq_one, hD], by simp [w, hχ],
    by simp [C.coe_totalCochains_apply_of_lt _ hq]]

end Complex

/-! ### 3. Exactness of the SBI sequence on the total complex -/

section TotalExactness

variable {R : Type u} [CommRing R] {C : CocyclicCochainComplex R}

namespace ExtraDegeneracy

/-- **Killing the first two columns.** Let `x` be a total cocycle of degree `m + 2` whose
column-zero component is the Hochschild coboundary of `χ`. Then `x` is the sum of the image under
`totalPeriodicity` of a total cochain of degree `m` and a total coboundary. -/
private theorem exists_eq_totalPeriodicity_add_totalDifferential (s : C.ExtraDegeneracy) {m : ℕ}
    (x : C.totalCochains (m + 2)) (hx : C.totalDifferential (m + 2) x = 0)
    (χ : C.cochain (m + 1))
    (hχ : C.coboundary (m + 1) χ = (x : ∀ q : ℕ, C.cochain q) (m + 2)) :
    ∃ w b, (x : ∀ q : ℕ, C.cochain q) =
      (C.totalPeriodicity m w : ∀ q : ℕ, C.cochain q) +
        (C.totalDifferential (m + 1) b : ∀ q : ℕ, C.cochain q) := by
  let c : C.totalCochains (m + 1) :=
    ⟨Pi.single (m + 1) χ, C.single_mem_totalCochains le_rfl χ⟩
  let y : C.totalCochains (m + 2) := x - C.totalDifferential (m + 1) c
  have hc₂ : (C.totalDifferential (m + 1) c : ∀ q : ℕ, C.cochain q) (m + 2) =
      (x : ∀ q : ℕ, C.cochain q) (m + 2) := by simp [c, hχ]
  have hy₂ : (y : ∀ q : ℕ, C.cochain q) (m + 2) = 0 := by
    simp only [y, Submodule.coe_sub, Pi.sub_apply, hc₂, sub_self]
  have hy₁ : C.barCoboundary (m + 1) ((y : ∀ q : ℕ, C.cochain q) (m + 1)) = 0 := by
    have hx' := congrArg (fun z : C.totalCochains (m + 3) ↦ (z : ∀ q : ℕ, C.cochain q) (m + 2)) hx
    have hc₁ : (C.totalDifferential (m + 1) c : ∀ q : ℕ, C.cochain q) (m + 1) =
        χ - C.cyclicOp (m + 1) χ := by simp [c]
    have hb := LinearMap.congr_fun (C.one_sub_cyclicOp_comp_coboundary (m + 1)) χ
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self, hχ] at hb
    simp only [totalDifferential_apply_succ, Submodule.coe_zero, Pi.zero_apply] at hx'
    rw [show m + 2 - (m + 1) = 1 by omega, Nat.sub_self, C.bicomplexVertical_of_odd odd_one,
      C.bicomplexHorizontal_of_even Even.zero] at hx'
    simp only [LinearMap.neg_apply, LinearMap.sub_apply, one_apply_eq_self] at hx'
    simp only [y, Submodule.coe_sub, Pi.sub_apply, map_sub, hc₁, ← hb]
    exact sub_eq_zero.2 (neg_add_eq_zero.1 hx')
  obtain ⟨w, z, hw⟩ := s.exists_totalPeriodicity_eq_add_totalDifferential y hy₂ hy₁
  refine ⟨w, c - z, ?_⟩
  rw [hw, map_sub]; simp only [y, Submodule.coe_sub, Submodule.coe_add]; abel

/-- The lift `φ + s (1 - λ) φ` of a Hochschild `(m + 1)`-cochain `φ` to a total cochain of
degree `m + 1`. -/
private def totalLift (s : C.ExtraDegeneracy) {m : ℕ} (φ : C.cochain (m + 1)) :
    C.totalCochains (m + 1) :=
  ⟨Pi.single (m + 1) φ +
      Pi.single m (s.barContraction m ((1 - C.cyclicOp (m + 1)) φ)),
    add_mem (C.single_mem_totalCochains le_rfl φ) (C.single_mem_totalCochains (Nat.le_succ m) _)⟩

private theorem totalLift_apply_column_zero (s : C.ExtraDegeneracy) {m : ℕ}
    (φ : C.cochain (m + 1)) :
    (s.totalLift φ : ∀ q : ℕ, C.cochain q) (m + 1) = φ := by simp [totalLift]

private theorem totalLift_apply_column_one (s : C.ExtraDegeneracy) {m : ℕ}
    (φ : C.cochain (m + 1)) :
    (s.totalLift φ : ∀ q : ℕ, C.cochain q) m =
      s.barContraction m ((1 - C.cyclicOp (m + 1)) φ) := by simp [totalLift]

private theorem coe_totalDifferential_totalLift (s : C.ExtraDegeneracy) {m : ℕ}
    {φ : C.cochain (m + 1)} (hφ : C.coboundary (m + 1) φ = 0) :
    (C.totalDifferential (m + 1) (s.totalLift φ) : ∀ q : ℕ, C.cochain q) =
      Pi.single m (s.connesB m φ) := by
  have hψ : C.barCoboundary m (s.barContraction m ((1 - C.cyclicOp (m + 1)) φ)) =
      (1 - C.cyclicOp (m + 1)) φ := by
    have hb := LinearMap.congr_fun (C.one_sub_cyclicOp_comp_coboundary (m + 1)) φ
    simp only [LinearMap.comp_apply, hφ, map_zero] at hb
    have h := s.barCoboundary_barContraction_add_barContraction_barCoboundary m
      ((1 - C.cyclicOp (m + 1)) φ)
    rwa [← hb, map_zero, add_zero] at h
  funext q
  obtain hq | hq | hq | hq | hq :
      q < m ∨ q = m ∨ q = m + 1 ∨ q = m + 2 ∨ m + 2 < q := by omega
  · rw [Pi.single_eq_of_ne hq.ne]
    cases q with
    | zero => simp [totalLift, Pi.single_eq_of_ne (show 0 ≠ m by omega)]
    | succ q =>
      simp [totalLift, Pi.single_eq_of_ne (show q ≠ m by omega),
        Pi.single_eq_of_ne (show q + 1 ≠ m by omega), Pi.single_eq_of_ne (show q ≠ m + 1 by omega),
        Pi.single_eq_of_ne (show q + 1 ≠ m + 1 by omega)]
  · subst q; rw [Pi.single_eq_same]
    cases m with
    | zero => simp [totalLift, connesB_apply]
    | succ m =>
      simp [totalLift, show m + 1 + 1 - (m + 1) = 1 by omega, show m + 1 + 1 - m = 2 by omega,
        connesB_apply, Pi.single_eq_of_ne (show m ≠ m + 1 + 1 by omega)]
  · subst q; rw [Pi.single_eq_of_ne (show m + 1 ≠ m by omega), totalDifferential_apply_succ,
      show m + 1 - m = 1 by omega, Nat.sub_self, s.totalLift_apply_column_zero,
      s.totalLift_apply_column_one, C.bicomplexVertical_of_odd odd_one,
      C.bicomplexHorizontal_of_even Even.zero, LinearMap.neg_apply, hψ, neg_add_cancel]
  · subst q; rw [Pi.single_eq_of_ne (show m + 2 ≠ m by omega), totalDifferential_apply_succ]
    simp [totalLift, hφ]
  · rw [Pi.single_eq_of_ne (show q ≠ m by omega)]; exact C.coe_totalCochains_apply_of_lt _ hq

private theorem barCoboundary_eq_zero_of_totalDifferential_apply_eq_zero {k : ℕ}
    (y : C.totalCochains (k + 1)) (hy : (y : ∀ q : ℕ, C.cochain q) (k + 1) = 0)
    (h : (C.totalDifferential (k + 1) y : ∀ q : ℕ, C.cochain q) (k + 1) = 0) :
    C.barCoboundary k ((y : ∀ q : ℕ, C.cochain q) k) = 0 := by
  rwa [totalDifferential_apply_succ, show k + 1 - k = 1 by omega, Nat.sub_self, hy, map_zero,
    add_zero, C.bicomplexVertical_of_odd odd_one, LinearMap.neg_apply, neg_eq_zero] at h

private theorem eq_zero_of_totalDifferential_apply_one_eq_zero (s : C.ExtraDegeneracy)
    (y : C.totalCochains 1) (hy : (y : ∀ q : ℕ, C.cochain q) 1 = 0)
    (h : (C.totalDifferential 1 y : ∀ q : ℕ, C.cochain q) 1 = 0) : y = 0 := by
  have hy₀ : (y : ∀ q : ℕ, C.cochain q) 0 = 0 := by
    rw [← s.barContraction_barCoboundary_zero ((y : ∀ q : ℕ, C.cochain q) 0),
      barCoboundary_eq_zero_of_totalDifferential_apply_eq_zero y hy h, map_zero]
  refine Subtype.ext (funext fun q ↦ ?_)
  obtain rfl | rfl | hq : q = 0 ∨ q = 1 ∨ 1 < q := by omega
  exacts [hy₀, hy, C.coe_totalCochains_apply_of_lt y hq]

private theorem eq_zero_of_coe_eq_coe_totalDifferential (s : C.ExtraDegeneracy)
    (v : C.totalCochains 0) (y : C.totalCochains 1) (hy : (y : ∀ q : ℕ, C.cochain q) 1 = 0)
    (h : (v : ∀ q : ℕ, C.cochain q) =
      (C.totalDifferential 1 y : ∀ q : ℕ, C.cochain q)) : v = 0 := by
  rw [s.eq_zero_of_totalDifferential_apply_one_eq_zero y hy
    (by rw [← h]; exact C.coe_totalCochains_apply_of_lt v one_pos), map_zero] at h
  exact Subtype.ext h

private theorem exists_totalDifferential_eq_of_coe_eq_coe_totalDifferential (s : C.ExtraDegeneracy)
    {n : ℕ} (v : C.totalCochains (n + 1)) (y : C.totalCochains (n + 2))
    (hy : (y : ∀ q : ℕ, C.cochain q) (n + 2) = 0)
    (h : (v : ∀ q : ℕ, C.cochain q) =
      (C.totalDifferential (n + 2) y : ∀ q : ℕ, C.cochain q)) :
    ∃ w, C.totalDifferential n w = v := by
  obtain ⟨w, z, hw⟩ := s.exists_totalPeriodicity_eq_add_totalDifferential y hy
    (barCoboundary_eq_zero_of_totalDifferential_apply_eq_zero y hy
      (by rw [← h]; exact C.coe_totalCochains_apply_of_lt v (by omega)))
  refine ⟨w, C.totalPeriodicity_injective (n + 1) (Subtype.ext ?_)⟩
  rw [← totalDifferential_totalPeriodicity, hw, map_add,
    totalDifferential_totalDifferential, add_zero, ← h, coe_totalPeriodicity_apply]

/-- **Exactness of `H^m(Tot) → H^(m+2)(Tot) → HH^(m+2)(C)`.** -/
theorem exact_totalHomologyPeriodicity_homologyMap_totalComplexToHochschild
    (s : C.ExtraDegeneracy) (m : ℕ) :
    Function.Exact (C.totalHomologyPeriodicity m)
      (HomologicalComplex.homologyMap C.totalComplexToHochschild (m + 2)) := by
  refine fun c ↦ ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := C.totalHomologyMk_surjective (m + 2) c
    rw [homologyMap_totalComplexToHochschild_totalHomologyMk,
      hochschildCohomology.mk_eq_zero_iff, mem_hochschildCoboundaries_succ_iff] at hc
    obtain ⟨χ, hχ⟩ := hc
    have hx : C.totalDifferential (m + 2) x.val = 0 := LinearMap.mem_ker.1 x.property
    obtain ⟨w, b, hwb⟩ := s.exists_eq_totalPeriodicity_add_totalDifferential x.val hx χ hχ
    have hSw : C.totalPeriodicity m w = x.val - C.totalDifferential (m + 1) b :=
      Subtype.ext (by rw [Submodule.coe_sub, hwb, add_sub_cancel_right])
    have hw : C.totalDifferential m w = 0 := by
      apply C.totalPeriodicity_injective (m + 1)
      rw [← totalDifferential_totalPeriodicity, hSw, map_sub, hx, map_zero, zero_sub, neg_eq_zero]
      exact C.totalDifferential_totalDifferential b
    refine ⟨C.totalHomologyMk m ⟨w, hw⟩, ?_⟩
    rw [totalHomologyPeriodicity_totalHomologyMk, ← sub_eq_zero, ← map_sub]
    exact (C.totalHomologyMk_succ_eq_zero_iff _).2 ⟨-b, Subtype.ext (by simp [hSw])⟩
  · rintro ⟨c, rfl⟩; simp [← ModuleCat.comp_apply]

/-- A total cocycle of degree `m` represents zero in `H^m(Tot)` exactly when its image under
`totalPeriodicity` is the total differential of a cochain vanishing in column zero. -/
theorem totalHomologyMk_eq_zero_iff (s : C.ExtraDegeneracy) {m : ℕ}
    (x : LinearMap.ker (C.totalDifferential m)) :
    C.totalHomologyMk m x = 0 ↔ ∃ u : C.totalCochains (m + 1),
      (u : ∀ q : ℕ, C.cochain q) (m + 1) = 0 ∧
        (C.totalDifferential (m + 1) u : ∀ q : ℕ, C.cochain q) =
          (x.val : ∀ q : ℕ, C.cochain q) := by
  cases m with
  | zero =>
    rw [totalHomologyMk_zero_eq_zero_iff]
    refine ⟨fun hx ↦ ⟨0, by simp, by simp [hx]⟩, fun ⟨u, hu, hux⟩ ↦ ?_⟩
    exact Subtype.ext (s.eq_zero_of_coe_eq_coe_totalDifferential x.val u hu hux.symm)
  | succ n =>
    rw [totalHomologyMk_succ_eq_zero_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨C.totalPeriodicity n w, ?_, ?_⟩, fun ⟨u, hu, hux⟩ ↦
      s.exists_totalDifferential_eq_of_coe_eq_coe_totalDifferential x.val u hu hux.symm⟩
    · rw [coe_totalPeriodicity_apply]; exact C.coe_totalCochains_apply_of_lt w (by omega)
    · rw [totalDifferential_totalPeriodicity, coe_totalPeriodicity_apply, hw]

/-- The periodicity map `S : H^m(Tot) ⟶ H^(m+2)(Tot)` is surjective whenever `HH^(m+2)(C)`
vanishes. -/
theorem surjective_totalHomologyPeriodicity_of_isZero (s : C.ExtraDegeneracy) {m : ℕ}
    (h : Limits.IsZero (C.hochschildCohomology (m + 2))) :
    Function.Surjective (C.totalHomologyPeriodicity m) := by
  have := ModuleCat.isZero_iff_subsingleton.1 h
  exact fun c ↦ (s.exact_totalHomologyPeriodicity_homologyMap_totalComplexToHochschild m c).1
    (Subsingleton.elim _ 0)

/-- The connecting map `B : HH^(m+1)(C) ⟶ H^m(Tot)` of the total-complex SBI sequence. -/
def totalHomologyConnesB (s : C.ExtraDegeneracy) (m : ℕ) :
    C.hochschildCohomology (m + 1) ⟶ C.totalComplex.homology m :=
  s.connesBMap m ≫ HomologicalComplex.homologyMap C.cyclicComplexToTotal m

/-- `totalHomologyConnesB` is Connes' `connesBMap` followed by the comparison map to `H^m(Tot)`. -/
theorem totalHomologyConnesB_def (s : C.ExtraDegeneracy) (m : ℕ) :
    s.totalHomologyConnesB m =
      s.connesBMap m ≫ HomologicalComplex.homologyMap C.cyclicComplexToTotal m := by rfl

/-- `totalHomologyConnesB` sends the class of a Hochschild cocycle `φ` to the total cohomology
class of `s.connesB m φ` included into column zero. -/
@[simp]
theorem totalHomologyConnesB_mk (s : C.ExtraDegeneracy) {m : ℕ}
    (φ : C.hochschildCocycles (m + 1)) :
    s.totalHomologyConnesB m (hochschildCohomology.mk C (m + 1) φ) =
      C.totalHomologyMk m ⟨_, C.cyclicCochainsToTotal_mem_ker
        ⟨⟨s.connesB m φ, s.connesB_mem_cyclicCochains _⟩,
          s.connesB_mem_cyclicCocycles φ.property⟩⟩ := by
  rw [totalHomologyConnesB_def, ModuleCat.comp_apply, connesBMap_mk,
    homologyMap_cyclicComplexToTotal_mk]

/-- **Exactness of `H^(m+1)(Tot) → HH^(m+1)(C) → H^m(Tot)`.** -/
theorem exact_homologyMap_totalComplexToHochschild_totalHomologyConnesB
    (s : C.ExtraDegeneracy) (m : ℕ) :
    Function.Exact (HomologicalComplex.homologyMap C.totalComplexToHochschild (m + 1))
      (s.totalHomologyConnesB m) := by
  refine fun c ↦ ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨φ, rfl⟩ := hochschildCohomology.mk_surjective C (m + 1) c
    rw [totalHomologyConnesB_mk, s.totalHomologyMk_eq_zero_iff] at hc
    obtain ⟨u, hu, hDu⟩ := hc
    have hx : s.totalLift φ.val - u ∈ LinearMap.ker (C.totalDifferential (m + 1)) := by
      refine LinearMap.mem_ker.2 (Subtype.ext ?_)
      rw [map_sub, Submodule.coe_sub,
        s.coe_totalDifferential_totalLift (mem_hochschildCocycles_iff.1 φ.property), hDu]
      simp
    refine ⟨C.totalHomologyMk (m + 1) ⟨_, hx⟩, ?_⟩
    rw [homologyMap_totalComplexToHochschild_totalHomologyMk]
    congr 1; exact Subtype.ext (by simp [s.totalLift_apply_column_zero, hu])
  · rintro ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := C.totalHomologyMk_surjective (m + 1) c
    rw [homologyMap_totalComplexToHochschild_totalHomologyMk, totalHomologyConnesB_mk,
      s.totalHomologyMk_eq_zero_iff]
    have hD : C.totalDifferential (m + 1) x.val = 0 := LinearMap.mem_ker.1 x.property
    have hφ : C.coboundary (m + 1) ((x.val : ∀ q : ℕ, C.cochain q) (m + 1)) = 0 := by
      rw [← C.totalToHochschild_apply, ← C.totalToHochschild_totalDifferential, hD, map_zero]
    refine ⟨s.totalLift ((x.val : ∀ q : ℕ, C.cochain q) (m + 1)) - x.val, ?_, ?_⟩
    · rw [Submodule.coe_sub, Pi.sub_apply, s.totalLift_apply_column_zero, sub_self]
    · simp only [map_sub, hD, sub_zero, s.coe_totalDifferential_totalLift hφ]; simp

/-- The composite `B ∘ I : H^(m+1)(Tot) ⟶ H^m(Tot)` vanishes. -/
@[reassoc (attr := simp)]
theorem homologyMap_totalComplexToHochschild_comp_totalHomologyConnesB
    (s : C.ExtraDegeneracy) (m : ℕ) :
    HomologicalComplex.homologyMap C.totalComplexToHochschild (m + 1) ≫
      s.totalHomologyConnesB m = 0 :=
  ModuleCat.hom_ext (LinearMap.ext
    (s.exact_homologyMap_totalComplexToHochschild_totalHomologyConnesB m).apply_apply_eq_zero)

/-- **Exactness of `HH^(m+1)(C) → H^m(Tot) → H^(m+2)(Tot)`.** -/
theorem exact_totalHomologyConnesB_totalHomologyPeriodicity (s : C.ExtraDegeneracy) (m : ℕ) :
    Function.Exact (s.totalHomologyConnesB m) (C.totalHomologyPeriodicity m) := by
  refine fun c ↦ ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := C.totalHomologyMk_surjective m c
    rw [totalHomologyPeriodicity_totalHomologyMk, totalHomologyMk_succ_eq_zero_iff] at hc
    obtain ⟨y, hy⟩ := hc
    have hφ : C.coboundary (m + 1) ((y : ∀ q : ℕ, C.cochain q) (m + 1)) = 0 := by
      rw [← C.totalToHochschild_apply, ← C.totalToHochschild_totalDifferential,
        totalToHochschild_apply, hy, coe_totalPeriodicity_apply]
      exact C.coe_totalCochains_apply_of_lt x.val (by omega)
    refine ⟨hochschildCohomology.mk C (m + 1) ⟨_, mem_hochschildCocycles_iff.2 hφ⟩, ?_⟩
    rw [← sub_eq_zero, totalHomologyConnesB_mk, ← map_sub, s.totalHomologyMk_eq_zero_iff]
    refine ⟨s.totalLift ((y : ∀ q : ℕ, C.cochain q) (m + 1)) - y,
      by simp [s.totalLift_apply_column_zero], ?_⟩
    rw [map_sub, Submodule.coe_sub, s.coe_totalDifferential_totalLift hφ, hy]; simp
  · rintro ⟨c, rfl⟩
    obtain ⟨φ, rfl⟩ := hochschildCohomology.mk_surjective C (m + 1) c
    rw [totalHomologyConnesB_mk, totalHomologyPeriodicity_totalHomologyMk,
      totalHomologyMk_succ_eq_zero_iff]
    refine ⟨s.totalLift φ.val, Subtype.ext ?_⟩
    rw [s.coe_totalDifferential_totalLift (mem_hochschildCocycles_iff.1 φ.property)]; simp

/-- The composite `S ∘ B : HH^(m+1)(C) ⟶ H^(m+2)(Tot)` vanishes. -/
@[reassoc (attr := simp)]
theorem totalHomologyConnesB_comp_totalHomologyPeriodicity (s : C.ExtraDegeneracy) (m : ℕ) :
    s.totalHomologyConnesB m ≫ C.totalHomologyPeriodicity m = 0 :=
  ModuleCat.hom_ext (LinearMap.ext
    (s.exact_totalHomologyConnesB_totalHomologyPeriodicity m).apply_apply_eq_zero)

/-- The periodicity map `S : H^m(Tot) ⟶ H^(m+2)(Tot)` is injective whenever `HH^(m+1)(C)`
vanishes. -/
theorem injective_totalHomologyPeriodicity_of_isZero (s : C.ExtraDegeneracy) {m : ℕ}
    (h : Limits.IsZero (C.hochschildCohomology (m + 1))) :
    Function.Injective (C.totalHomologyPeriodicity m) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨b, rfl⟩ := (s.exact_totalHomologyConnesB_totalHomologyPeriodicity m c).1 hc
  have := ModuleCat.isZero_iff_subsingleton.1 h; rw [Subsingleton.elim b 0, map_zero]

end ExtraDegeneracy

end TotalExactness

/-! ### 4. Periodicity and Connes' SBI sequence on cyclic and Hochschild cohomology -/

section CyclicCohomology

variable {R : Type u} [CommRing R] (C : CocyclicCochainComplex R)

/-- Connes' periodicity operator `S : HC^m(C) ⟶ HC^(m+2)(C)` on cyclic cohomology, defined when
`1, 2, …, m + 2` are invertible in `R` by transporting `totalHomologyPeriodicity` across the
comparison quasi-isomorphisms `cyclicComplexToTotal`. -/
def periodicity (m : ℕ) (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    C.cyclicCohomology m ⟶ C.cyclicCohomology (m + 2) :=
  have : IsIso (HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 2)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (C.quasiIsoAt_cyclicComplexToTotal (m + 2) hR)
  HomologicalComplex.homologyMap C.cyclicComplexToTotal m ≫ C.totalHomologyPeriodicity m ≫
    inv (HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 2))

/-- The comparison maps `cyclicComplexToTotal` intertwine `periodicity` on cyclic cohomology with
`totalHomologyPeriodicity` on total cohomology. -/
@[reassoc (attr := simp)]
theorem homologyMap_cyclicComplexToTotal_periodicity (m : ℕ)
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    C.periodicity m hR ≫ HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 2) =
      HomologicalComplex.homologyMap C.cyclicComplexToTotal m ≫ C.totalHomologyPeriodicity m := by
  have : IsIso (HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 2)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (C.quasiIsoAt_cyclicComplexToTotal (m + 2) hR)
  simp [periodicity]

/-- The composite `I ∘ S : HC^m(C) ⟶ HH^(m+2)(C)` vanishes whenever `1, 2, …, m + 2` are units
in `R`. -/
@[reassoc (attr := simp)]
theorem periodicity_comp_toHochschild (m : ℕ) (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    C.periodicity m hR ≫ C.toHochschild (m + 2) = 0 := by
  rw [← C.homologyMap_cyclicComplexToTotal_comp_homologyMap_totalComplexToHochschild (m + 2),
    ← Category.assoc, C.homologyMap_cyclicComplexToTotal_periodicity, Category.assoc,
    C.totalHomologyPeriodicity_comp_homologyMap_totalComplexToHochschild, Limits.comp_zero]

private theorem bijective_homologyMap_cyclicComplexToTotal_of_lt (n : ℕ)
    (hR : ∀ q < n, IsUnit ((q : R) + 1)) :
    Function.Bijective (HomologicalComplex.homologyMap C.cyclicComplexToTotal n) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    ((quasiIsoAt_iff_isIso_homologyMap _ _).1 (C.quasiIsoAt_cyclicComplexToTotal n hR))

private theorem isUnit_natCast_add_one [Algebra ℚ R] (q : ℕ) : IsUnit ((q : R) + 1) := by
  simpa using (Nat.cast_add_one_ne_zero (R := ℚ) q).isUnit.map (algebraMap ℚ R)

/-- Over a `ℚ`-algebra, Connes' periodicity operator `S : HC^m(C) ⟶ HC^(m+2)(C)` on cyclic
cohomology. -/
def periodicityRat (m : ℕ) [Algebra ℚ R] : C.cyclicCohomology m ⟶ C.cyclicCohomology (m + 2) :=
  C.periodicity m fun q _ ↦ isUnit_natCast_add_one q

/-- Over a `ℚ`-algebra, `periodicityRat` coincides with `periodicity`. -/
theorem periodicityRat_eq_periodicity (m : ℕ) [Algebra ℚ R]
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    C.periodicityRat m = C.periodicity m hR := by rfl

/-- Over a `ℚ`-algebra, the composite `I ∘ S : HC^m(C) ⟶ HH^(m+2)(C)` vanishes. -/
@[reassoc (attr := simp)]
theorem periodicityRat_comp_toHochschild (m : ℕ) [Algebra ℚ R] :
    C.periodicityRat m ≫ C.toHochschild (m + 2) = 0 :=
  C.periodicity_comp_toHochschild m _

namespace ExtraDegeneracy

variable {C}

/-- The composite `S ∘ B : HH^(m+1)(C) ⟶ HC^(m+2)(C)` vanishes whenever `1, 2, …, m + 2` are
units in `R`. -/
@[reassoc (attr := simp)]
theorem connesBMap_comp_periodicity (s : C.ExtraDegeneracy) (m : ℕ)
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    s.connesBMap m ≫ C.periodicity m hR = 0 := by
  have : IsIso (HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 2)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (C.quasiIsoAt_cyclicComplexToTotal (m + 2) hR)
  rw [← cancel_mono (HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 2)),
    Category.assoc, C.homologyMap_cyclicComplexToTotal_periodicity, ← Category.assoc,
    ← s.totalHomologyConnesB_def, s.totalHomologyConnesB_comp_totalHomologyPeriodicity,
    Limits.zero_comp]

/-- Over a `ℚ`-algebra, the composite `S ∘ B : HH^(m+1)(C) ⟶ HC^(m+2)(C)` vanishes. -/
@[reassoc (attr := simp)]
theorem connesBMap_comp_periodicityRat (s : C.ExtraDegeneracy) (m : ℕ) [Algebra ℚ R] :
    s.connesBMap m ≫ C.periodicityRat m = 0 :=
  s.connesBMap_comp_periodicity m _

/-- **Exactness of `HC^(m+1)(C) →[I] HH^(m+1)(C) →[B] HC^m(C)`.** -/
theorem exact_toHochschild_connesBMap (s : C.ExtraDegeneracy) (m : ℕ)
    (hR : ∀ q ≤ m, IsUnit ((q : R) + 1)) :
    Function.Exact (C.toHochschild (m + 1)) (s.connesBMap m) := by
  have h₁ := C.bijective_homologyMap_cyclicComplexToTotal_of_lt (m + 1) fun _ hq ↦ hR _ (by omega)
  have h₀ := C.bijective_homologyMap_cyclicComplexToTotal_of_lt m fun _ hq ↦ hR _ (by omega)
  refine (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    (HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 1)).hom LinearMap.id
    (HomologicalComplex.homologyMap C.cyclicComplexToTotal m).hom ?_ ?_
    h₁.2 Function.bijective_id h₀.1).2
    (s.exact_homologyMap_totalComplexToHochschild_totalHomologyConnesB m)
  · rw [LinearMap.id_comp,
      ← C.homologyMap_cyclicComplexToTotal_comp_homologyMap_totalComplexToHochschild]
    exact (ModuleCat.hom_comp _ _).symm
  · rw [LinearMap.comp_id, s.totalHomologyConnesB_def]; exact ModuleCat.hom_comp _ _

/-- **Exactness of `HH^(m+1)(C) →[B] HC^m(C) →[S] HC^(m+2)(C)`.** -/
theorem exact_connesBMap_periodicity (s : C.ExtraDegeneracy) (m : ℕ)
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    Function.Exact (s.connesBMap m) (C.periodicity m hR) := by
  have h₀ := C.bijective_homologyMap_cyclicComplexToTotal_of_lt m fun _ hq ↦ hR _ (by omega)
  have h₂ := C.bijective_homologyMap_cyclicComplexToTotal_of_lt (m + 2) hR
  refine (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    LinearMap.id (HomologicalComplex.homologyMap C.cyclicComplexToTotal m).hom
    (HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 2)).hom ?_ ?_
    Function.bijective_id.surjective h₀ h₂.1).2
    (s.exact_totalHomologyConnesB_totalHomologyPeriodicity m)
  · rw [LinearMap.comp_id, s.totalHomologyConnesB_def]; exact (ModuleCat.hom_comp _ _).symm
  · rw [← ModuleCat.hom_comp, ← C.homologyMap_cyclicComplexToTotal_periodicity m hR,
      ModuleCat.hom_comp]

/-- **Exactness of `HC^m(C) →[S] HC^(m+2)(C) →[I] HH^(m+2)(C)`.** -/
theorem exact_periodicity_toHochschild (s : C.ExtraDegeneracy) (m : ℕ)
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1)) :
    Function.Exact (C.periodicity m hR) (C.toHochschild (m + 2)) := by
  have h₀ := C.bijective_homologyMap_cyclicComplexToTotal_of_lt m fun _ hq ↦ hR _ (by omega)
  have h₂ := C.bijective_homologyMap_cyclicComplexToTotal_of_lt (m + 2) hR
  refine (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    (HomologicalComplex.homologyMap C.cyclicComplexToTotal m).hom
    (HomologicalComplex.homologyMap C.cyclicComplexToTotal (m + 2)).hom LinearMap.id ?_ ?_
    h₀.2 h₂ Function.bijective_id.injective).2
    (s.exact_totalHomologyPeriodicity_homologyMap_totalComplexToHochschild m)
  · rw [← ModuleCat.hom_comp, ← C.homologyMap_cyclicComplexToTotal_periodicity m hR,
      ModuleCat.hom_comp]
  · rw [LinearMap.id_comp,
      ← C.homologyMap_cyclicComplexToTotal_comp_homologyMap_totalComplexToHochschild]
    exact (ModuleCat.hom_comp _ _).symm

/-- The periodicity map `S : HC^m(C) ⟶ HC^(m+2)(C)` is injective whenever `1, 2, …, m + 2` are
units in `R` and `HH^(m+1)(C)` vanishes. -/
theorem injective_periodicity_of_isZero (s : C.ExtraDegeneracy) {m : ℕ}
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1))
    (h : Limits.IsZero (C.hochschildCohomology (m + 1))) :
    Function.Injective (C.periodicity m hR) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨b, rfl⟩ := (s.exact_connesBMap_periodicity m hR c).1 hc
  have := ModuleCat.isZero_iff_subsingleton.1 h; rw [Subsingleton.elim b 0, map_zero]

/-- The periodicity map `S : HC^m(C) ⟶ HC^(m+2)(C)` is surjective whenever `1, 2, …, m + 2` are
units in `R` and `HH^(m+2)(C)` vanishes. -/
theorem surjective_periodicity_of_isZero (s : C.ExtraDegeneracy) {m : ℕ}
    (hR : ∀ q < m + 2, IsUnit ((q : R) + 1))
    (h : Limits.IsZero (C.hochschildCohomology (m + 2))) :
    Function.Surjective (C.periodicity m hR) := by
  have := ModuleCat.isZero_iff_subsingleton.1 h
  exact fun c ↦ (s.exact_periodicity_toHochschild m hR c).1 (Subsingleton.elim _ 0)

/-- Over a `ℚ`-algebra, `HC^(m+1)(C) →[I] HH^(m+1)(C) →[B] HC^m(C)` is exact. -/
theorem exact_toHochschild_connesBMap_rat (s : C.ExtraDegeneracy) (m : ℕ) [Algebra ℚ R] :
    Function.Exact (C.toHochschild (m + 1)) (s.connesBMap m) :=
  s.exact_toHochschild_connesBMap m fun q _ ↦ isUnit_natCast_add_one q

/-- Over a `ℚ`-algebra, `HH^(m+1)(C) →[B] HC^m(C) →[S] HC^(m+2)(C)` is exact. -/
theorem exact_connesBMap_periodicity_rat (s : C.ExtraDegeneracy) (m : ℕ) [Algebra ℚ R] :
    Function.Exact (s.connesBMap m) (C.periodicityRat m) := s.exact_connesBMap_periodicity m _

/-- Over a `ℚ`-algebra, `HC^m(C) →[S] HC^(m+2)(C) →[I] HH^(m+2)(C)` is exact. -/
theorem exact_periodicity_toHochschild_rat (s : C.ExtraDegeneracy) (m : ℕ) [Algebra ℚ R] :
    Function.Exact (C.periodicityRat m) (C.toHochschild (m + 2)) :=
  s.exact_periodicity_toHochschild m _

end ExtraDegeneracy

end CyclicCohomology

end CocyclicCochainComplex
end Homology
