module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.IndexPeriod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.BrauerGroup.Real
import TauCeti.Algebra.CentralSimple.Centralizer.Simple
import TauCeti.Algebra.CrossedProduct.Splitting.Class
import TauCeti.Algebra.Quaternion.ComplexSubfield
import TauCeti.FieldTheory.Galois.Complex

/-!
# Brauer-Admissible Galois Extensions and Admissible Groups over General Fields

Following M. Schacher (*Subfields of division rings, I*, Journal of Algebra **9** (1968), 451–477),
this module formulates Brauer-admissible Galois extensions and $K$-admissible groups over arbitrary
fields and proves their equivalent characterizations, permanence laws, and classical base-field
classifications:

1. **Brauer-admissible extensions and $K$-admissible groups** (`TauCeti.Algebra`):
   `IsBrauerAdmissibleExtension K L` (finite Galois extensions $L/K$ embedding over $K$ into a
   finite-dimensional central division $K$-algebra $D$ with $[L : K] = \mathrm{deg}_K(D)$) and
   `IsBrauerAdmissibleGroup K G` (groups isomorphic to $\mathrm{Gal}(L/K)$ for a Brauer-admissible
   extension $L/K$).
2. **Four-way characterization of Brauer admissibility** (`tfae_isBrauerAdmissibleExtension`):
   equivalence of (1) Brauer admissibility, (2) embedding as a self-centralizing subfield
   $C_D(f(L)) = f(L)$ of a central division $K$-algebra $D$, (3) existence of a division
   crossed-product $K$-algebra $(L/K, c)$, and (4) existence of $x \in \mathrm{Br}(K)$ split by $L$
   with $\mathrm{ind}_K(x) = [L : K]$.
3. **Inheritance, coprime products, and classical base fields**:
   finiteness, invariance under field and group isomorphisms, triviality of $1$, intermediate-field
   and fixed-field subgroup inheritance (`IsBrauerAdmissibleExtension.tower_top`,
   `IsBrauerAdmissibleExtension.isBrauerAdmissibleGroup_fixedField`), coprime compositum and direct
   product closure (`IsBrauerAdmissibleExtension.sup_of_coprime`,
   `IsBrauerAdmissibleGroup.prod_of_coprime`), collapse to $|G| = 1$ over separably closed,
   algebraically closed, and finite fields, and the classification $|G| \mid 2$ over $\mathbb{R}$
   with active nontrivial positive and negative witnesses.

## Main declarations

* `TauCeti.Algebra.IsBrauerAdmissibleExtension`, `TauCeti.Algebra.IsBrauerAdmissibleGroup`:
  Brauer-admissible Galois extensions and $K$-admissible groups.
* `TauCeti.Algebra.tfae_isBrauerAdmissibleExtension`,
  `TauCeti.Algebra.isBrauerAdmissibleExtension_iff_exists_centralizer_eq_range`,
  `TauCeti.Algebra.isBrauerAdmissibleExtension_iff_exists_twoCocycle_isUnit`,
  `TauCeti.Algebra.isBrauerAdmissibleExtension_iff_exists_brauerGroup`: four-way equivalence.
* `TauCeti.Algebra.IsBrauerAdmissibleGroup.finite`,
  `TauCeti.Algebra.RingEquiv.isBrauerAdmissibleGroup_iff`,
  `TauCeti.Algebra.IsBrauerAdmissibleExtension.tower_top`,
  `TauCeti.Algebra.IsBrauerAdmissibleExtension.isBrauerAdmissibleGroup_fixedField`,
  `TauCeti.Algebra.IsBrauerAdmissibleExtension.sup_of_coprime`,
  `TauCeti.Algebra.IsBrauerAdmissibleGroup.prod_of_coprime`: permanence, fixed-field subgroup
  inheritance, and coprime product closure.
* `TauCeti.Algebra.isBrauerAdmissibleGroup_iff_natCard_eq_one_of_isSepClosed`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_iff_natCard_eq_one_of_finite`,
  `TauCeti.Algebra.isBrauerAdmissibleExtension_iff_finrank_eq_one_of_finite`,
  `TauCeti.Algebra.not_isBrauerAdmissibleExtension_of_finite_of_one_lt_finrank`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_real_iff_dvd_two`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_real_iff`: classical base-field classifications and
  nontrivial witnesses (`TauCeti.Algebra.isBrauerAdmissibleExtension_real_complex`,
  `TauCeti.Algebra.not_isBrauerAdmissibleExtension_zmod_two_galoisField`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_real_zmod_two`,
  `TauCeti.Algebra.not_isBrauerAdmissibleGroup_real_zmod_three`).
-/

public section

open Module
open scoped TensorProduct IsMulCommutative _root_.Quaternion

namespace TauCeti.Algebra

universe u u' v v' v₁ v₂

/-! ### Definitions of Brauer-admissible extensions and $K$-admissible groups -/

/-- A field extension `L/K` is **Brauer-admissible** if `L/K` is a finite Galois extension and `L`
embeds over `K` into a finite-dimensional central division `K`-algebra `D` satisfying
`finrank K L = deg K D`. -/
class IsBrauerAdmissibleExtension (K L : Type u) [Field K] [Field L] [_root_.Algebra K L] :
    Prop where
  /-- Witness that `L/K` is finite Galois and embeds as a maximal-degree subfield of a central
  division `K`-algebra. -/
  out :
    FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
        (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D) (_ : L →ₐ[K] D),
        finrank K L = deg K D

/-- Unfolded existential characterization of `IsBrauerAdmissibleExtension K L`. -/
@[simp, grind =]
theorem isBrauerAdmissibleExtension_iff (K L : Type u) [Field K] [Field L] [_root_.Algebra K L] :
    IsBrauerAdmissibleExtension K L ↔
      FiniteDimensional K L ∧ IsGalois K L ∧
        ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
          (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D) (_ : L →ₐ[K] D),
          finrank K L = deg K D :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

namespace IsBrauerAdmissibleExtension

section Projections

variable (K L : Type u) [Field K] [Field L] [_root_.Algebra K L]

/-- Every Brauer-admissible extension `L/K` is finite-dimensional over `K`. -/
theorem finiteDimensional [h : IsBrauerAdmissibleExtension K L] : FiniteDimensional K L :=
  h.out.1

/-- Every Brauer-admissible extension `L/K` is Galois over `K`. -/
theorem isGalois [h : IsBrauerAdmissibleExtension K L] : IsGalois K L :=
  h.out.2.1

/-- Every Brauer-admissible extension `L/K` embeds over `K` into a finite-dimensional central
division `K`-algebra `D` of degree `finrank K L`. -/
theorem exists_centralDivisionRing [h : IsBrauerAdmissibleExtension K L] :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
      (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D) (_ : L →ₐ[K] D),
      finrank K L = deg K D :=
  h.out.2.2

end Projections

/-- Construct `IsBrauerAdmissibleExtension K L` from a `K`-algebra homomorphism `f : L →ₐ[K] D` into
a finite-dimensional central division `K`-algebra `D` satisfying `finrank K L = deg K D`. -/
theorem of_algHom_centralDivisionRing {K L D : Type u} [Field K] [Field L] [_root_.Algebra K L]
    [IsGalois K L] [DivisionRing D] [_root_.Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] (f : L →ₐ[K] D) (hdeg : finrank K L = deg K D) :
    IsBrauerAdmissibleExtension K L :=
  ⟨⟨FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective, inferInstance,
    D, inferInstance, inferInstance, inferInstance, inferInstance, f, hdeg⟩⟩

end IsBrauerAdmissibleExtension

/-- A group `G` is **$K$-admissible** (or **Brauer-admissible over `K`**) if there exists a
Brauer-admissible Galois extension `L/K` whose Galois group `L ≃ₐ[K] L` is multiplicatively
isomorphic to `G`. -/
class IsBrauerAdmissibleGroup (K : Type u) [Field K] (G : Type v) [Group G] : Prop where
  /-- Existence of a Brauer-admissible extension `L/K` with `(L ≃ₐ[K] L) ≃* G`. -/
  exists_extension :
    ∃ (L : Type u) (_ : Field L) (_ : _root_.Algebra K L),
      IsBrauerAdmissibleExtension K L ∧ Nonempty ((L ≃ₐ[K] L) ≃* G)

/-- Unfolded existential characterization of `IsBrauerAdmissibleGroup K G`. -/
@[simp, grind =]
theorem isBrauerAdmissibleGroup_iff (K : Type u) [Field K] (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔
      ∃ (L : Type u) (_ : Field L) (_ : _root_.Algebra K L),
        IsBrauerAdmissibleExtension K L ∧ Nonempty ((L ≃ₐ[K] L) ≃* G) :=
  ⟨fun h ↦ h.exists_extension, fun h ↦ ⟨h⟩⟩

/-- Any group `G` isomorphic to `L ≃ₐ[K] L` for a Brauer-admissible extension `L/K` is
`K`-admissible. -/
theorem IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension {K L : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [hL : IsBrauerAdmissibleExtension K L] {G : Type v} [Group G]
    (e : (L ≃ₐ[K] L) ≃* G) : IsBrauerAdmissibleGroup K G :=
  ⟨⟨L, inferInstance, inferInstance, hL, ⟨e⟩⟩⟩

/-- The Galois group `L ≃ₐ[K] L` of a Brauer-admissible extension `L/K` is `K`-admissible. -/
theorem IsBrauerAdmissibleExtension.isBrauerAdmissibleGroup (K L : Type u) [Field K] [Field L]
    [_root_.Algebra K L] [IsBrauerAdmissibleExtension K L] :
    IsBrauerAdmissibleGroup K (L ≃ₐ[K] L) :=
  IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension (MulEquiv.refl (L ≃ₐ[K] L))

/-! ### Four-way characterization of Brauer admissibility -/

section Equivalences

private lemma centralizer_eq_range_of_finrank_eq_deg {K L D : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [DivisionRing D] [_root_.Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] (f : L →ₐ[K] D) (hdeg : finrank K L = deg K D) :
    Subalgebra.centralizer K (f.range : Set D) = f.range := by
  have hf : Function.Injective f := f.toRingHom.injective
  have _ : FiniteDimensional K L := FiniteDimensional.of_injective f.toLinearMap hf
  let eLS : L ≃ₐ[K] f.range := AlgEquiv.ofInjective f hf
  have hdim := finrank_mul_finrank_centralizer_of_isField f.range
    (eLS.symm.toMulEquiv.isField (Field.toIsField L))
  have hS : finrank K f.range = deg K D := eLS.symm.toLinearEquiv.finrank_eq.trans hdeg
  rw [hS, ← deg_sq K D, sq] at hdim
  have hC : finrank K (Subalgebra.centralizer K (f.range : Set D)) = finrank K f.range := by
    rw [hS]
    exact Nat.eq_of_mul_eq_mul_left (deg_pos K D) hdim
  refine (Subalgebra.eq_of_le_of_finrank_eq ?_ hC.symm).symm
  intro x hx
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, rfl⟩ := hx
  rw [← map_mul, mul_comm, map_mul]

private lemma finrank_eq_deg_of_centralizer_eq_range {K L D : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [DivisionRing D] [_root_.Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] (f : L →ₐ[K] D)
    (hcent : Subalgebra.centralizer K (f.range : Set D) = f.range) :
    finrank K L = deg K D := by
  let eLS : L ≃ₐ[K] f.range := AlgEquiv.ofInjective f f.toRingHom.injective
  have hdim := finrank_mul_finrank_centralizer_of_isField f.range
    (eLS.symm.toMulEquiv.isField (Field.toIsField L))
  rw [hcent, eLS.symm.toLinearEquiv.finrank_eq, ← sq, ← deg_sq K D] at hdim
  exact Nat.pow_left_injective two_ne_zero hdim

private lemma exists_brauerGroup_of_admissible {K L D : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [DivisionRing D] [_root_.Algebra K D] [_root_.Algebra.IsCentral K D]
    [FiniteDimensional K D] (f : L →ₐ[K] D) (hdeg : finrank K L = deg K D) :
    ∃ x : BrauerGroup.{u, u} K,
      BrauerGroup.baseChange K L x = 1 ∧ PaperLib.BrauerGroup.index x = finrank K L := by
  refine ⟨BrauerGroup.mk (CSA.of K D), ?_, ?_⟩
  · rw [← MonoidHom.mem_ker, BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField]
    exact isSplittingField_of_finrank_eq_deg f hdeg
  · rw [PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing, hdeg]

private lemma exists_twoCocycle_isUnit_of_brauerGroup {K L : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [FiniteDimensional K L] [IsGalois K L] {x : BrauerGroup.{u, u} K}
    (hsplit : BrauerGroup.baseChange K L x = 1)
    (hidx : PaperLib.BrauerGroup.index x = finrank K L) :
    ∃ c : TwoCocycle K L, ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z := by
  obtain ⟨A, rfl⟩ : ∃ A : CSA.{u, u} K, BrauerGroup.mk A = x := by
    induction x using BrauerGroup.inductionOn with
    | h A => exact ⟨A, rfl⟩
  have hA_split : IsSplittingField K A L :=
    (BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField K L).mp (MonoidHom.mem_ker.mpr hsplit)
  obtain ⟨c, hc⟩ := BrauerGroup.exists_crossedProductClass_eq_of_isSplittingField hA_split
  exact ⟨c, (PaperLib.CrossedProduct.forall_isUnit_of_ne_zero_iff_index_eq_finrank c).mpr
    ((congrArg PaperLib.BrauerGroup.index hc).trans hidx)⟩

private lemma exists_centralDivisionRing_of_twoCocycle_isUnit {K L : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [FiniteDimensional K L] [IsGalois K L] (c : TwoCocycle K L)
    (hunit : ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
      (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D) (_ : L →ₐ[K] D),
      finrank K L = deg K D := by
  have hdeg : deg K (CrossedProduct c) = finrank K L :=
    deg_eq_of_finrank_eq_sq (CrossedProduct.finrank_eq_finrank_sq c)
  have hidx : index K (CrossedProduct c) = deg K (CrossedProduct c) :=
    (PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg K (CrossedProduct c)).mp hunit
  obtain ⟨n, hn, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K (CrossedProduct c)
  let _ := hn; let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  have hn1 : n = 1 := by
    have h1 := deg_eq_mul_index_of_algEquiv_matrix e
    rw [← hidx] at h1
    exact (Nat.eq_of_mul_eq_mul_right (index_pos K (CrossedProduct c))
      ((one_mul _).trans h1)).symm
  subst hn1
  let eCD : CrossedProduct c ≃ₐ[K] D :=
    (e.trans (Matrix.reindexAlgEquiv K D finOneEquiv)).trans Matrix.uniqueAlgEquiv
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance,
    eCD.toAlgHom.comp (CrossedProduct.inc c), ?_⟩
  rw [← hdeg, deg_eq_of_algEquiv eCD]

/-- **Four-way characterization of Brauer-admissible field extensions**: for any field extension
`L/K`, the following four conditions are equivalent:
1. `L/K` is Brauer-admissible (`IsBrauerAdmissibleExtension K L`);
2. `L/K` is finite Galois and `L` embeds over `K` as a self-centralizing subfield
   `Subalgebra.centralizer K (f.range : Set D) = f.range` of a finite-dimensional central division
   `K`-algebra `D`;
3. `L/K` is finite Galois and there exists a `2`-cocycle `c : TwoCocycle K L` whose crossed-product
   `K`-algebra `CrossedProduct c` has every nonzero element invertible;
4. `L/K` is finite Galois and there exists a Brauer class `x : BrauerGroup K` split by `L`
   (`BrauerGroup.baseChange K L x = 1`) with Schur index `BrauerGroup.index x = finrank K L`. -/
theorem tfae_isBrauerAdmissibleExtension (K L : Type u) [Field K] [Field L] [_root_.Algebra K L] :
    List.TFAE
      [IsBrauerAdmissibleExtension K L,
       FiniteDimensional K L ∧ IsGalois K L ∧
         ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
           (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D) (f : L →ₐ[K] D),
           Subalgebra.centralizer K (f.range : Set D) = f.range,
       FiniteDimensional K L ∧ IsGalois K L ∧
         ∃ (_ : FiniteDimensional K L) (_ : IsGalois K L) (c : TwoCocycle K L),
           ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z,
       FiniteDimensional K L ∧ IsGalois K L ∧
         ∃ x : BrauerGroup.{u, u} K,
           BrauerGroup.baseChange K L x = 1 ∧
             PaperLib.BrauerGroup.index x = finrank K L] := by
  tfae_have 1 → 2 := by
    rintro ⟨hfin, hgal, D, hDdiv, hDalg, hDcent, hDfin, f, hdeg⟩
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    exact ⟨hfin, hgal, D, inferInstance, inferInstance, inferInstance, inferInstance, f,
      centralizer_eq_range_of_finrank_eq_deg f hdeg⟩
  tfae_have 2 → 1 := by
    rintro ⟨hfin, hgal, D, hDdiv, hDalg, hDcent, hDfin, f, hcent⟩
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    exact ⟨hfin, hgal, D, inferInstance, inferInstance, inferInstance, inferInstance, f,
      finrank_eq_deg_of_centralizer_eq_range f hcent⟩
  tfae_have 1 → 4 := by
    rintro ⟨hfin, hgal, D, hDdiv, hDalg, hDcent, hDfin, f, hdeg⟩
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    exact ⟨hfin, hgal, exists_brauerGroup_of_admissible f hdeg⟩
  tfae_have 4 → 3 := by
    rintro ⟨hfin, hgal, x, hsplit, hidx⟩
    let _ := hfin; let _ := hgal
    obtain ⟨c, hc⟩ := exists_twoCocycle_isUnit_of_brauerGroup hsplit hidx
    exact ⟨hfin, hgal, hfin, hgal, c, hc⟩
  tfae_have 3 → 1 := by
    rintro ⟨-, -, hfin, hgal, c, hunit⟩
    let _ := hfin; let _ := hgal
    exact ⟨hfin, hgal, exists_centralDivisionRing_of_twoCocycle_isUnit c hunit⟩
  tfae_finish

/-- Self-centralizing subfield characterization of `IsBrauerAdmissibleExtension K L` over arbitrary
field extensions `L/K`. -/
theorem isBrauerAdmissibleExtension_iff_exists_centralizer_eq_range
    {K L : Type u} [Field K] [Field L] [_root_.Algebra K L] :
    IsBrauerAdmissibleExtension K L ↔
      FiniteDimensional K L ∧ IsGalois K L ∧
        ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
          (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D) (f : L →ₐ[K] D),
          Subalgebra.centralizer K (f.range : Set D) = f.range :=
  (tfae_isBrauerAdmissibleExtension K L).out 1 2

/-- Self-centralizing subfield characterization of `IsBrauerAdmissibleExtension K L` for a finite
Galois extension `L/K`. -/
theorem isBrauerAdmissibleExtension_iff_exists_centralizer_eq_range_of_isGalois
    {K L : Type u} [Field K] [Field L] [_root_.Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    IsBrauerAdmissibleExtension K L ↔
      ∃ (D : Type u) (_ : DivisionRing D) (_ : _root_.Algebra K D)
        (_ : _root_.Algebra.IsCentral K D) (_ : FiniteDimensional K D) (f : L →ₐ[K] D),
        Subalgebra.centralizer K (f.range : Set D) = f.range := by
  rw [isBrauerAdmissibleExtension_iff_exists_centralizer_eq_range]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- Division crossed-product characterization of `IsBrauerAdmissibleExtension K L` over arbitrary
field extensions `L/K`. -/
theorem isBrauerAdmissibleExtension_iff_exists_twoCocycle_isUnit_unguarded
    {K L : Type u} [Field K] [Field L] [_root_.Algebra K L] :
    IsBrauerAdmissibleExtension K L ↔
      FiniteDimensional K L ∧ IsGalois K L ∧
        ∃ (_ : FiniteDimensional K L) (_ : IsGalois K L) (c : TwoCocycle K L),
          ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z :=
  (tfae_isBrauerAdmissibleExtension K L).out 1 3

/-- Division crossed-product characterization of `IsBrauerAdmissibleExtension K L` for a finite
Galois extension `L/K`: `L/K` is Brauer-admissible if and only if some `2`-cocycle
`c : TwoCocycle K L` yields a division crossed-product algebra `CrossedProduct c`. -/
theorem isBrauerAdmissibleExtension_iff_exists_twoCocycle_isUnit
    {K L : Type u} [Field K] [Field L] [_root_.Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    IsBrauerAdmissibleExtension K L ↔
      ∃ c : TwoCocycle K L, ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z := by
  rw [isBrauerAdmissibleExtension_iff_exists_twoCocycle_isUnit_unguarded]
  exact ⟨fun ⟨_, _, _, _, c, hc⟩ ↦ ⟨c, hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨inferInstance, inferInstance, inferInstance, inferInstance, c, hc⟩⟩

/-- Index-realizing split Brauer class characterization of `IsBrauerAdmissibleExtension K L` over
arbitrary field extensions `L/K`. -/
theorem isBrauerAdmissibleExtension_iff_exists_brauerGroup_unguarded
    {K L : Type u} [Field K] [Field L] [_root_.Algebra K L] :
    IsBrauerAdmissibleExtension K L ↔
      FiniteDimensional K L ∧ IsGalois K L ∧
        ∃ x : BrauerGroup.{u, u} K,
          BrauerGroup.baseChange K L x = 1 ∧ PaperLib.BrauerGroup.index x = finrank K L :=
  (tfae_isBrauerAdmissibleExtension K L).out 1 4

/-- Index-realizing split Brauer class characterization of `IsBrauerAdmissibleExtension K L` for a
finite Galois extension `L/K`: `L/K` is Brauer-admissible if and only if there exists a Brauer
class `x : BrauerGroup K` split by `L` (`BrauerGroup.baseChange K L x = 1`) whose Schur index
satisfies `BrauerGroup.index x = finrank K L`. -/
theorem isBrauerAdmissibleExtension_iff_exists_brauerGroup
    {K L : Type u} [Field K] [Field L] [_root_.Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    IsBrauerAdmissibleExtension K L ↔
      ∃ x : BrauerGroup.{u, u} K,
        BrauerGroup.baseChange K L x = 1 ∧ PaperLib.BrauerGroup.index x = finrank K L := by
  rw [isBrauerAdmissibleExtension_iff_exists_brauerGroup_unguarded]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

end Equivalences

/-! ### Finiteness, isomorphism invariance, and trivial extensions/groups -/

section Permanence

/-- Every `K`-admissible group `G` is finite. -/
theorem IsBrauerAdmissibleGroup.finite (K : Type u) [Field K] (G : Type v) [Group G]
    [hG : IsBrauerAdmissibleGroup K G] : Finite G := by
  obtain ⟨L, hLf, hLa, hL, ⟨e⟩⟩ := hG.exists_extension
  let _ := hLf; let _ := hLa
  have _ : FiniteDimensional K L := hL.finiteDimensional
  exact Finite.of_equiv (L ≃ₐ[K] L) e.toEquiv

/-- Transport `IsBrauerAdmissibleExtension` along a `K`-algebra equivalence `e : L ≃ₐ[K] L'`. -/
theorem IsBrauerAdmissibleExtension.of_algEquiv {K L L' : Type u} [Field K] [Field L] [Field L']
    [_root_.Algebra K L] [_root_.Algebra K L'] [hL : IsBrauerAdmissibleExtension K L]
    (e : L ≃ₐ[K] L') : IsBrauerAdmissibleExtension K L' := by
  have _ : FiniteDimensional K L := hL.finiteDimensional
  have _ : IsGalois K L := hL.isGalois
  have _ : IsGalois K L' := IsGalois.of_algEquiv e
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, f, hdeg⟩ := hL.exists_centralDivisionRing
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  exact of_algHom_centralDivisionRing (f.comp e.symm.toAlgHom)
    (e.symm.toLinearEquiv.finrank_eq.trans hdeg)

/-- Transport `IsBrauerAdmissibleExtension` along a field isomorphism `σ : K ≃+* K'` and a
compatible ring isomorphism `τ : L ≃+* L'` intertwining `algebraMap`. -/
theorem IsBrauerAdmissibleExtension.of_ringEquiv_of_algEquiv
    {K L : Type u} {K' L' : Type u'} [Field K] [Field L] [_root_.Algebra K L]
    [Field K'] [Field L'] [_root_.Algebra K' L'] [hL : IsBrauerAdmissibleExtension K L]
    (σ : K ≃+* K') (τ : L ≃+* L')
    (hcomm : ∀ k : K, τ (algebraMap K L k) = algebraMap K' L' (σ k)) :
    IsBrauerAdmissibleExtension K' L' := by
  have _ : FiniteDimensional K L := hL.finiteDimensional
  have _ : IsGalois K L := hL.isGalois
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, f, hdeg⟩ := hL.exists_centralDivisionRing
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  let _ : _root_.Algebra K K' := σ.toRingHom.toAlgebra
  let _ : _root_.Algebra K' D :=
    RingHom.toAlgebra' ((algebraMap K D).comp σ.symm.toRingHom) fun c x ↦
      _root_.Algebra.commutes (σ.symm c) x
  have hK'D (k' : K') : algebraMap K' D k' = algebraMap K D (σ.symm k') := rfl
  have _ : IsScalarTower K K' D := IsScalarTower.of_algebraMap_eq fun k ↦ by
    change algebraMap K D k = algebraMap K D (σ.symm (σ k))
    rw [σ.symm_apply_apply]
  have hrankKK' : finrank K K' = 1 := Module.finrank_of_bijective_algebraMap σ.bijective
  have _ : FiniteDimensional K' D := Module.Finite.of_restrictScalars_finite K K' D
  have hfinD : finrank K' D = finrank K D := by
    have := finrank_mul_finrank K K' D
    rwa [hrankKK', one_mul] at this
  have _ : _root_.Algebra.IsCentral K' D :=
    ⟨fun z hz ↦ by
      have hzK : z ∈ Subalgebra.center K D := by
        rw [Subalgebra.mem_center_iff] at hz ⊢
        exact hz
      obtain ⟨k, hk⟩ := _root_.Algebra.mem_bot.mp (_root_.Algebra.IsCentral.out hzK)
      refine _root_.Algebra.mem_bot.mpr ⟨σ k, ?_⟩
      change algebraMap K' D (σ k) = z
      rw [hK'D, σ.symm_apply_apply, hk]⟩
  let _ : _root_.Algebra K L' := RingHom.toAlgebra ((algebraMap K' L').comp σ.toRingHom)
  have _ : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eLL' : L ≃ₐ[K] L' := AlgEquiv.ofCommutes τ hcomm
  have _ : FiniteDimensional K L' := Module.Finite.equiv eLL'.toLinearEquiv
  have _ : FiniteDimensional K' L' := Module.Finite.of_restrictScalars_finite K K' L'
  have hfinL' : finrank K' L' = finrank K L := by
    have h1 := finrank_mul_finrank K K' L'
    rw [hrankKK', one_mul] at h1
    exact h1.trans eLL'.symm.toLinearEquiv.finrank_eq
  let autEquiv : (L' ≃ₐ[K'] L') ≃* (L' ≃ₐ[K] L') :=
    { toFun := fun φ ↦ φ.restrictScalars K
      invFun := fun ψ ↦
        AlgEquiv.ofCommutes ψ.toRingEquiv fun k' ↦ by
          have := ψ.commutes (σ.symm k')
          change ψ (algebraMap K' L' (σ (σ.symm k'))) = algebraMap K' L' (σ (σ.symm k')) at this
          rwa [σ.apply_symm_apply] at this
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  have hcardL' : Nat.card (L' ≃ₐ[K'] L') = finrank K' L' := by
    rw [Nat.card_congr (autEquiv.trans eLL'.symm.autCongr).toEquiv,
      IsGalois.card_aut_eq_finrank K L, hfinL']
  have _ : IsGalois K' L' := IsGalois.of_card_aut_eq_finrank K' L' hcardL'
  have _ : Small.{u'} D := Module.Finite.small K' D
  let D' := Shrink.{u'} D
  let eD' : D' ≃ₐ[K'] D := Shrink.algEquiv K' D
  have _ : FiniteDimensional K' D' := Module.Finite.equiv eD'.symm.toLinearEquiv
  have _ : _root_.Algebra.IsCentral K' D' := _root_.Algebra.IsCentral.of_algEquiv' K' eD'.symm
  let f' : L' →ₐ[K'] D :=
    { (f.toRingHom.comp τ.symm.toRingHom) with
      commutes' := fun k' ↦ by
        change f (τ.symm (algebraMap K' L' k')) = algebraMap K' D k'
        have hτ : τ.symm (algebraMap K' L' k') = algebraMap K L (σ.symm k') :=
          τ.injective (by rw [τ.apply_symm_apply, hcomm, σ.apply_symm_apply])
        rw [hτ, hK'D, f.commutes] }
  have hdeg' : finrank K' L' = deg K' D' := by
    rw [hfinL', hdeg]
    exact deg_eq_of_finrank_eq (eD'.toLinearEquiv.finrank_eq.trans hfinD).symm
  exact of_algHom_centralDivisionRing (eD'.symm.toAlgHom.comp f') hdeg'

/-- Transport `IsBrauerAdmissibleGroup` along a field isomorphism `K ≃+* K'` and a group
isomorphism `G ≃* G'`. -/
theorem IsBrauerAdmissibleGroup.of_ringEquiv_of_mulEquiv
    {K : Type u} {K' : Type u'} [Field K] [Field K']
    {G : Type v} {G' : Type v'} [Group G] [Group G']
    [hG : IsBrauerAdmissibleGroup K G] (σ : K ≃+* K') (ψ : G ≃* G') :
    IsBrauerAdmissibleGroup K' G' := by
  obtain ⟨L, hLf, hLa, hL, ⟨eG⟩⟩ := hG.exists_extension
  let _ := hLf; let _ := hLa
  have _ : FiniteDimensional K L := hL.finiteDimensional
  let _ : _root_.Algebra K' L := RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  have hK'L (k' : K') : algebraMap K' L k' = algebraMap K L (σ.symm k') := rfl
  let _ : _root_.Algebra K K' := σ.toRingHom.toAlgebra
  have _ : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq fun k ↦ by
    change algebraMap K L k = algebraMap K L (σ.symm (σ k))
    rw [σ.symm_apply_apply]
  have _ : FiniteDimensional K' L := Module.Finite.of_restrictScalars_finite K K' L
  have _ : Small.{u'} L := Module.Finite.small K' L
  let L' := Shrink.{u'} L
  let eL' : L' ≃ₐ[K'] L := Shrink.algEquiv K' L
  have hcomm (k : K) : eL'.symm (algebraMap K L k) = algebraMap K' L' (σ k) := by
    apply eL'.injective
    rw [eL'.apply_symm_apply, eL'.commutes, hK'L, σ.symm_apply_apply]
  have hL' : IsBrauerAdmissibleExtension K' L' :=
    IsBrauerAdmissibleExtension.of_ringEquiv_of_algEquiv (hL := hL) σ eL'.symm.toRingEquiv hcomm
  let autEquiv : (L ≃ₐ[K'] L) ≃* (L ≃ₐ[K] L) :=
    { toFun := fun φ ↦ φ.restrictScalars K
      invFun := fun ρ ↦
        AlgEquiv.ofCommutes ρ.toRingEquiv fun k' ↦ by rw [hK'L]; exact ρ.commutes (σ.symm k')
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  exact of_isBrauerAdmissibleExtension (hL := hL')
    (((eL'.autCongr.trans autEquiv).trans eG).trans ψ)

/-- Field and group isomorphisms preserve Brauer admissibility of groups. -/
theorem RingEquiv.isBrauerAdmissibleGroup_iff
    {K : Type u} {K' : Type u'} [Field K] [Field K']
    {G : Type v} {G' : Type v'} [Group G] [Group G']
    (σ : K ≃+* K') (ψ : G ≃* G') :
    IsBrauerAdmissibleGroup K G ↔ IsBrauerAdmissibleGroup K' G' :=
  ⟨fun h ↦ @IsBrauerAdmissibleGroup.of_ringEquiv_of_mulEquiv K K' _ _ G G' _ _ h σ ψ,
    fun h ↦ @IsBrauerAdmissibleGroup.of_ringEquiv_of_mulEquiv K' K _ _ G' G _ _ h σ.symm ψ.symm⟩

/-- Every field `K` is Brauer-admissible as a trivial extension of itself. -/
instance IsBrauerAdmissibleExtension.self (K : Type u) [Field K] :
    IsBrauerAdmissibleExtension K K :=
  of_algHom_centralDivisionRing (AlgHom.id K K) (by rw [Module.finrank_self, deg_self])

/-- Any degree-`1` field extension `L/K` is Brauer-admissible. -/
theorem IsBrauerAdmissibleExtension.of_finrank_eq_one {K L : Type u} [Field K] [Field L]
    [_root_.Algebra K L] (h : finrank K L = 1) :
    IsBrauerAdmissibleExtension K L :=
  of_algEquiv (hL := self K)
    (AlgEquiv.ofBijective (_root_.Algebra.ofId K L)
      (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h))

/-- Every subsingleton (trivial) group is `K`-admissible over any field `K`. -/
instance IsBrauerAdmissibleGroup.of_subsingleton (K : Type u) [Field K] (G : Type v) [Group G]
    [Subsingleton G] : IsBrauerAdmissibleGroup K G := by
  have _ : Subsingleton (K ≃ₐ[K] K) :=
    ⟨fun φ ψ ↦ AlgEquiv.ext fun k ↦ (φ.commutes k).trans (ψ.commutes k).symm⟩
  exact of_isBrauerAdmissibleExtension (hL := IsBrauerAdmissibleExtension.self K)
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ AlgEquiv.refl
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Any group `G` with `Nat.card G = 1` is `K`-admissible over any field `K`. -/
theorem IsBrauerAdmissibleGroup.of_natCard_eq_one {K : Type u} [Field K] {G : Type v} [Group G]
    (h : Nat.card G = 1) : IsBrauerAdmissibleGroup K G := by
  have _ : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
  infer_instance

end Permanence

/-! ### Intermediate field and fixed-field subgroup inheritance -/

section Inheritance

/-- **Intermediate-field inheritance of Brauer admissibility**: if `L/K` is a Brauer-admissible
Galois extension and `F` is any intermediate field in a scalar tower `K → F → L`, then `L/F` is
also a Brauer-admissible Galois extension. -/
theorem IsBrauerAdmissibleExtension.tower_top (K F L : Type u) [Field K] [Field F] [Field L]
    [_root_.Algebra K F] [_root_.Algebra K L] [_root_.Algebra F L] [IsScalarTower K F L]
    [hKL : IsBrauerAdmissibleExtension K L] :
    IsBrauerAdmissibleExtension F L := by
  have _ : FiniteDimensional K L := hKL.finiteDimensional
  have _ : IsGalois K L := hKL.isGalois
  have _ : FiniteDimensional F L := FiniteDimensional.right K F L
  have _ : FiniteDimensional K F := Module.Finite.left K F L
  have _ : IsGalois F L := IsGalois.tower_top_of_isGalois K F L
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, f, hdeg⟩ := hKL.exists_centralDivisionRing
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  let fF : F →ₐ[K] D := f.comp (IsScalarTower.toAlgHom K F L)
  let S : Subalgebra K D := fF.range
  let eFS : F ≃ₐ[K] S := AlgEquiv.ofInjective fF fF.toRingHom.injective
  have hS_comm : IsMulCommutative S :=
    ⟨⟨fun a b ↦ Subtype.ext <| by
      obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
      change (a : D) * (b : D) = (b : D) * (a : D)
      rw [← hx, ← hy, ← map_mul, mul_comm, map_mul]⟩⟩
  let _ := hS_comm
  have hS_field : IsField S := eFS.symm.toMulEquiv.isField (Field.toIsField F)
  let _ : Field S := hS_field.toField
  let E := Subalgebra.centralizer K (S : Set D)
  let _ : DivisionRing E := divisionRingOfFiniteDimensional K E
  have hcentS : _root_.Algebra.IsCentral S E := S.isCentral_centralizer
  let _ : _root_.Algebra F E := _root_.Algebra.compHom E (eFS : F →+* S)
  have _ : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun k ↦ by
    change algebraMap K E k = algebraMap S E (eFS (algebraMap K F k))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply K S E]
  have _ : _root_.Algebra.IsCentral F E :=
    { out := fun c hc ↦ by
        have hcS : c ∈ Subalgebra.center S E := by
          rw [Subalgebra.mem_center_iff] at hc ⊢
          exact hc
        obtain ⟨s, hs⟩ := _root_.Algebra.mem_bot.mp (hcentS.out hcS)
        refine _root_.Algebra.mem_bot.mpr ⟨eFS.symm s, ?_⟩
        rw [← hs]
        change algebraMap S E (eFS (eFS.symm s)) = algebraMap S E s
        rw [AlgEquiv.apply_symm_apply] }
  have _ : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite K F E
  have hfL_mem (x : L) : f x ∈ E := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨y, rfl⟩
    change f (algebraMap F L y) * f x = f x * f (algebraMap F L y)
    rw [← map_mul, mul_comm, map_mul]
  let fLE : L →ₐ[F] E :=
    { toFun := fun x ↦ ⟨f x, hfL_mem x⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x y)
      commutes' := fun _ ↦ Subtype.ext rfl }
  have hdim := finrank_mul_finrank_centralizer_of_isField S hS_field
  have hfinS : finrank K S = finrank K F := eFS.symm.toLinearEquiv.finrank_eq
  have hfinE : finrank K E = finrank K F * finrank F E := (finrank_mul_finrank K F E).symm
  have hfinL : finrank K L = finrank K F * finrank F L := (finrank_mul_finrank K F L).symm
  have hFE_sq : finrank F E = finrank F L ^ 2 := by
    have hpos : 0 < finrank K F := finrank_pos
    apply Nat.eq_of_mul_eq_mul_left (mul_pos hpos hpos)
    calc (finrank K F * finrank K F) * finrank F E
        = finrank K S * finrank K E := by rw [hfinS, hfinE]; ring
      _ = finrank K D := hdim
      _ = deg K D ^ 2 := (deg_sq K D).symm
      _ = finrank K L ^ 2 := by rw [← hdeg]
      _ = (finrank K F * finrank K F) * finrank F L ^ 2 := by rw [hfinL]; ring
  exact of_algHom_centralDivisionRing fLE (deg_eq_of_finrank_eq_sq hFE_sq).symm

/-- For any intermediate field `F : IntermediateField K L` of a Brauer-admissible extension `L/K`,
`L` is Brauer-admissible over `F`. -/
instance IsBrauerAdmissibleExtension.intermediateField_top {K L : Type u} [Field K] [Field L]
    [_root_.Algebra K L] [IsBrauerAdmissibleExtension K L] (F : IntermediateField K L) :
    IsBrauerAdmissibleExtension F L :=
  tower_top K F L

/-- **Subgroup fixed-field inheritance**: if `L/K` is a Brauer-admissible Galois extension, then
every subgroup `H : Subgroup (L ≃ₐ[K] L)` is `IntermediateField.fixedField H`-admissible. -/
theorem IsBrauerAdmissibleExtension.isBrauerAdmissibleGroup_fixedField
    {K L : Type u} [Field K] [Field L] [_root_.Algebra K L]
    [hKL : IsBrauerAdmissibleExtension K L] (H : Subgroup (L ≃ₐ[K] L)) :
    IsBrauerAdmissibleGroup (IntermediateField.fixedField H) H := by
  have _ : FiniteDimensional K L := hKL.finiteDimensional
  exact IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension
    (hL := intermediateField_top (IntermediateField.fixedField H))
    (IntermediateField.subgroupEquivAlgEquiv H).symm

end Inheritance

/-! ### Coprime composita and coprime direct products -/

section Coprime

/-- If `L₁` and `L₂` are Brauer-admissible Galois intermediate fields of `Ω/K` of coprime degrees
over `K`, restriction induces a multiplicative isomorphism
`(↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)) ≃* (L₁ ≃ₐ[K] L₁) × (L₂ ≃ₐ[K] L₂)`. -/
theorem IsBrauerAdmissibleExtension.nonempty_aut_sup_mulEquiv_prod_of_coprime
    {K Ω : Type u} [Field K] [Field Ω] [_root_.Algebra K Ω]
    (L₁ L₂ : IntermediateField K Ω)
    [h₁ : IsBrauerAdmissibleExtension K L₁] [h₂ : IsBrauerAdmissibleExtension K L₂]
    (hcop : Nat.Coprime (finrank K L₁) (finrank K L₂)) :
    Nonempty ((↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)) ≃* (L₁ ≃ₐ[K] L₁) × (L₂ ≃ₐ[K] L₂)) := by
  have _ : FiniteDimensional K L₁ := h₁.finiteDimensional
  have _ : IsGalois K L₁ := h₁.isGalois
  have _ : FiniteDimensional K L₂ := h₂.finiteDimensional
  have _ : IsGalois K L₂ := h₂.isGalois
  have hrank : finrank K ↥(L₁ ⊔ L₂) = finrank K L₁ * finrank K L₂ :=
    (IntermediateField.LinearDisjoint.of_finrank_coprime hcop).finrank_sup
  have _ : IsGalois K ↥(L₁ ⊔ L₂) := IsGalois.mk
  have hinj := IntermediateField.restrictNormalHomSupProd_injective L₁ L₂
  have hcard : Nat.card ((L₁ ≃ₐ[K] L₁) × (L₂ ≃ₐ[K] L₂)) ≤
      Nat.card (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)) := by
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank K ↥(L₁ ⊔ L₂),
      IsGalois.card_aut_eq_finrank K L₁, IsGalois.card_aut_eq_finrank K L₂, hrank]
  exact ⟨MulEquiv.ofBijective _ (hinj.bijective_of_nat_card_le hcard)⟩

/-- **Coprime compositum closure**: if `L₁` and `L₂` are Brauer-admissible Galois intermediate
fields of a common overfield `Ω/K` with coprime degrees over `K`, then their compositum
`↥(L₁ ⊔ L₂)` is Brauer-admissible over `K`. -/
theorem IsBrauerAdmissibleExtension.sup_of_coprime
    {K Ω : Type u} [Field K] [Field Ω] [_root_.Algebra K Ω]
    (L₁ L₂ : IntermediateField K Ω)
    [h₁ : IsBrauerAdmissibleExtension K L₁] [h₂ : IsBrauerAdmissibleExtension K L₂]
    (hcop : Nat.Coprime (finrank K L₁) (finrank K L₂)) :
    IsBrauerAdmissibleExtension K ↥(L₁ ⊔ L₂) := by
  have _ : FiniteDimensional K L₁ := h₁.finiteDimensional
  have _ : IsGalois K L₁ := h₁.isGalois
  have _ : FiniteDimensional K L₂ := h₂.finiteDimensional
  have _ : IsGalois K L₂ := h₂.isGalois
  have hrank : finrank K ↥(L₁ ⊔ L₂) = finrank K L₁ * finrank K L₂ :=
    (IntermediateField.LinearDisjoint.of_finrank_coprime hcop).finrank_sup
  have _ : IsGalois K ↥(L₁ ⊔ L₂) := IsGalois.mk
  obtain ⟨x₁, hx₁_split, hx₁_idx⟩ :=
    (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := K) (L := L₁)).mp h₁
  obtain ⟨x₂, hx₂_split, hx₂_idx⟩ :=
    (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := K) (L := L₂)).mp h₂
  refine (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := K) (L := ↥(L₁ ⊔ L₂))).mpr
    ⟨x₁ * x₂, ?_, ?_⟩
  · rw [map_mul]
    let _ : _root_.Algebra L₁ ↥(L₁ ⊔ L₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
    let _ : _root_.Algebra L₂ ↥(L₁ ⊔ L₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
    have _ : IsScalarTower K L₁ ↥(L₁ ⊔ L₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower K L₂ ↥(L₁ ⊔ L₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h1 : BrauerGroup.baseChange K ↥(L₁ ⊔ L₂) x₁ = 1 := by
      rw [← BrauerGroup.baseChange_comp K L₁ ↥(L₁ ⊔ L₂), MonoidHom.comp_apply, hx₁_split, map_one]
    have h2 : BrauerGroup.baseChange K ↥(L₁ ⊔ L₂) x₂ = 1 := by
      rw [← BrauerGroup.baseChange_comp K L₂ ↥(L₁ ⊔ L₂), MonoidHom.comp_apply, hx₂_split, map_one]
    rw [h1, h2, mul_one]
  · rw [BrauerGroup.index_mul_of_coprime (by rwa [hx₁_idx, hx₂_idx]), hx₁_idx, hx₂_idx, hrank]

/-- **Coprime direct-product closure for $K$-admissible groups**: if `G₁` and `G₂` are
`K`-admissible groups of coprime orders `Nat.Coprime (Nat.card G₁) (Nat.card G₂)`, then `G₁ × G₂`
is `K`-admissible. -/
theorem IsBrauerAdmissibleGroup.prod_of_coprime
    {K : Type u} [Field K] {G₁ : Type v₁} {G₂ : Type v₂} [Group G₁] [Group G₂]
    [hG₁ : IsBrauerAdmissibleGroup K G₁] [hG₂ : IsBrauerAdmissibleGroup K G₂]
    (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    IsBrauerAdmissibleGroup K (G₁ × G₂) := by
  obtain ⟨E₁, hE₁f, hE₁a, hE₁, ⟨eG₁⟩⟩ := hG₁.exists_extension
  obtain ⟨E₂, hE₂f, hE₂a, hE₂, ⟨eG₂⟩⟩ := hG₂.exists_extension
  let _ := hE₁f; let _ := hE₁a; let _ := hE₂f; let _ := hE₂a
  have _ : FiniteDimensional K E₁ := hE₁.finiteDimensional
  have _ : IsGalois K E₁ := hE₁.isGalois
  have _ : FiniteDimensional K E₂ := hE₂.finiteDimensional
  have _ : IsGalois K E₂ := hE₂.isGalois
  let ι₁ : E₁ →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let ι₂ : E₂ →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let L₁ : IntermediateField K (SeparableClosure K) := ι₁.fieldRange
  let L₂ : IntermediateField K (SeparableClosure K) := ι₂.fieldRange
  let eq₁ : E₁ ≃ₐ[K] L₁ := AlgEquiv.ofInjectiveField ι₁
  let eq₂ : E₂ ≃ₐ[K] L₂ := AlgEquiv.ofInjectiveField ι₂
  have _ : IsBrauerAdmissibleExtension K L₁ := IsBrauerAdmissibleExtension.of_algEquiv eq₁
  have _ : IsBrauerAdmissibleExtension K L₂ := IsBrauerAdmissibleExtension.of_algEquiv eq₂
  have hdeg₁ : finrank K L₁ = Nat.card G₁ := by
    rw [← eq₁.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank K E₁,
      Nat.card_congr eG₁.toEquiv]
  have hdeg₂ : finrank K L₂ = Nat.card G₂ := by
    rw [← eq₂.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank K E₂,
      Nat.card_congr eG₂.toEquiv]
  have hcopL : Nat.Coprime (finrank K L₁) (finrank K L₂) := by rwa [hdeg₁, hdeg₂]
  have hsup : IsBrauerAdmissibleExtension K ↥(L₁ ⊔ L₂) :=
    IsBrauerAdmissibleExtension.sup_of_coprime L₁ L₂ hcopL
  obtain ⟨eSup⟩ :=
    IsBrauerAdmissibleExtension.nonempty_aut_sup_mulEquiv_prod_of_coprime L₁ L₂ hcopL
  exact of_isBrauerAdmissibleExtension (hL := hsup)
    (eSup.trans ((eq₁.symm.autCongr.trans eG₁).prodCongr (eq₂.symm.autCongr.trans eG₂)))

end Coprime

/-! ### Classical base fields and nontrivial positive/negative witnesses -/

section ClassicalFields

private lemma natCard_eq_one_of_subsingleton_brauerGroup
    {K : Type u} [Field K] (hBr : Subsingleton (BrauerGroup.{u, u} K))
    {G : Type v} [Group G] [hG : IsBrauerAdmissibleGroup K G] :
    Nat.card G = 1 := by
  obtain ⟨L, hLf, hLa, hL, ⟨eG⟩⟩ := hG.exists_extension
  let _ := hLf; let _ := hLa
  have _ : FiniteDimensional K L := hL.finiteDimensional
  have _ : IsGalois K L := hL.isGalois
  obtain ⟨x, -, hidx⟩ :=
    (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := K) (L := L)).mp hL
  rw [← Nat.card_congr eG.toEquiv, IsGalois.card_aut_eq_finrank K L, ← hidx, hBr.elim x 1,
    PaperLib.BrauerGroup.index_one]

/-- Over a separably closed field `K`, a group `G` is `K`-admissible if and only if
`Nat.card G = 1`. -/
theorem isBrauerAdmissibleGroup_iff_natCard_eq_one_of_isSepClosed
    (K : Type u) [Field K] [IsSepClosed K] (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔ Nat.card G = 1 := by
  refine ⟨fun hG ↦ ?_, IsBrauerAdmissibleGroup.of_natCard_eq_one⟩
  have hBr : Subsingleton (BrauerGroup.{u, u} K) :=
    subsingleton_brauerGroup_of_forall_isSplittingField K fun A ↦
      isSplittingField_of_isSepClosed K A K
  exact @natCard_eq_one_of_subsingleton_brauerGroup K _ hBr G _ hG

/-- Over a separably closed field `K`, a group `G` is `K`-admissible if and only if `G` is a
subsingleton. -/
theorem isBrauerAdmissibleGroup_iff_subsingleton_of_isSepClosed
    (K : Type u) [Field K] [IsSepClosed K] (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔ Subsingleton G := by
  rw [isBrauerAdmissibleGroup_iff_natCard_eq_one_of_isSepClosed]
  exact ⟨fun h ↦ (Nat.card_eq_one_iff_unique.mp h).1,
    fun _ ↦ Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩⟩

/-- Over an algebraically closed field `K`, a group `G` is `K`-admissible if and only if
`Nat.card G = 1`. -/
theorem isBrauerAdmissibleGroup_iff_natCard_eq_one_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔ Nat.card G = 1 :=
  isBrauerAdmissibleGroup_iff_natCard_eq_one_of_isSepClosed K G

/-- Over an algebraically closed field `K`, a group `G` is `K`-admissible if and only if `G` is a
subsingleton. -/
theorem isBrauerAdmissibleGroup_iff_subsingleton_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔ Subsingleton G :=
  isBrauerAdmissibleGroup_iff_subsingleton_of_isSepClosed K G

/-- Over a finite field `K`, a field extension `L/K` is Brauer-admissible if and only if
`finrank K L = 1` (by Wedderburn's little theorem). -/
theorem isBrauerAdmissibleExtension_iff_finrank_eq_one_of_finite
    (K L : Type u) [Field K] [Finite K] [Field L] [_root_.Algebra K L] :
    IsBrauerAdmissibleExtension K L ↔ finrank K L = 1 := by
  refine ⟨fun hL ↦ ?_, IsBrauerAdmissibleExtension.of_finrank_eq_one⟩
  have _ : FiniteDimensional K L := hL.finiteDimensional
  have _ : IsGalois K L := hL.isGalois
  obtain ⟨x, -, hidx⟩ :=
    (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := K) (L := L)).mp hL
  rw [← hidx, (subsingleton_brauerGroup_of_finite K).elim x 1, PaperLib.BrauerGroup.index_one]

/-- Over a finite field `K`, no field extension `L/K` with `1 < finrank K L` is
Brauer-admissible. -/
theorem not_isBrauerAdmissibleExtension_of_finite_of_one_lt_finrank
    {K L : Type u} [Field K] [Finite K] [Field L] [_root_.Algebra K L]
    (hdeg : 1 < finrank K L) : ¬ IsBrauerAdmissibleExtension K L := by
  rw [isBrauerAdmissibleExtension_iff_finrank_eq_one_of_finite]
  omega

/-- **Active nontrivial negative extension witness over `ZMod 2`**: the quadratic Galois extension
`GaloisField 2 2 / ZMod 2` (of degree `2`) is not Brauer-admissible. -/
theorem not_isBrauerAdmissibleExtension_zmod_two_galoisField :
    ¬ IsBrauerAdmissibleExtension (ZMod 2) (GaloisField 2 2) :=
  not_isBrauerAdmissibleExtension_of_finite_of_one_lt_finrank
    (by rw [GaloisField.finrank 2 (by norm_num)]; norm_num)

/-- Over a finite field `K`, a group `G` is `K`-admissible if and only if `Nat.card G = 1`
(by Wedderburn's little theorem). -/
theorem isBrauerAdmissibleGroup_iff_natCard_eq_one_of_finite
    (K : Type u) [Field K] [Finite K] (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔ Nat.card G = 1 :=
  ⟨fun hG ↦ @natCard_eq_one_of_subsingleton_brauerGroup K _ (subsingleton_brauerGroup_of_finite K)
      G _ hG,
    IsBrauerAdmissibleGroup.of_natCard_eq_one⟩

/-- Over a finite field `K`, a group `G` is `K`-admissible if and only if `G` is a subsingleton. -/
theorem isBrauerAdmissibleGroup_iff_subsingleton_of_finite
    (K : Type u) [Field K] [Finite K] (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔ Subsingleton G := by
  rw [isBrauerAdmissibleGroup_iff_natCard_eq_one_of_finite]
  exact ⟨fun h ↦ (Nat.card_eq_one_iff_unique.mp h).1,
    fun _ ↦ Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩⟩

/-- **Active nontrivial extension witness over `ℝ`**: `ℂ/ℝ` is a Brauer-admissible Galois extension,
realized as a maximal subfield of Hamilton's real quaternion division algebra `ℍ[ℝ]`. -/
theorem isBrauerAdmissibleExtension_real_complex : IsBrauerAdmissibleExtension ℝ ℂ := by
  refine IsBrauerAdmissibleExtension.of_algHom_centralDivisionRing _root_.Quaternion.ofComplex ?_
  rw [Complex.finrank_real_complex]
  exact (deg_eq_of_finrank_eq_sq (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)).symm

/-- **Active `[Nontrivial]` positive witness over `ℝ`**: the cyclic group of order `2`,
`Multiplicative (ZMod 2)`, is `ℝ`-admissible. -/
theorem isBrauerAdmissibleGroup_real_zmod_two :
    IsBrauerAdmissibleGroup ℝ (Multiplicative (ZMod 2)) := by
  have hcard : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank ℝ ℂ, Complex.finrank_real_complex]
  exact IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension
    (hL := isBrauerAdmissibleExtension_real_complex)
    (zmodMulEquivOfGenerator
      (fun σ ↦ TauCeti.zpowers_conjAe_eq_top ▸ Subgroup.mem_top σ) hcard).symm

/-- **Classification of `ℝ`-admissible groups (divisibility form)**: a group `G` is `ℝ`-admissible
if and only if `G` is finite and `Nat.card G ∣ 2`. -/
theorem isBrauerAdmissibleGroup_real_iff_dvd_two (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup ℝ G ↔ Finite G ∧ Nat.card G ∣ 2 := by
  constructor
  · intro hG
    have _ : Finite G := IsBrauerAdmissibleGroup.finite ℝ G
    obtain ⟨L, hLf, hLa, hL, ⟨eG⟩⟩ := hG.exists_extension
    let _ := hLf; let _ := hLa
    have _ : FiniteDimensional ℝ L := hL.finiteDimensional
    have _ : IsGalois ℝ L := hL.isGalois
    obtain ⟨x, -, hidx⟩ :=
      (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := ℝ) (L := L)).mp hL
    refine ⟨inferInstance, ?_⟩
    rw [← Nat.card_congr eG.toEquiv, IsGalois.card_aut_eq_finrank ℝ L, ← hidx]
    rcases TauCeti.Quaternion.eq_one_or_eq_mk x with rfl | rfl
    · rw [PaperLib.BrauerGroup.index_one]; exact one_dvd 2
    · rw [PaperLib.BrauerGroup.index_mk_real_quaternion]
  · rintro ⟨hfin, hdvd⟩
    let _ := hfin
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hle : Nat.card G ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hcard : Nat.card G
    · exact IsBrauerAdmissibleGroup.of_natCard_eq_one hcard
    · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact @IsBrauerAdmissibleGroup.of_ringEquiv_of_mulEquiv ℝ ℝ _ _ _ G _ _
        isBrauerAdmissibleGroup_real_zmod_two (RingEquiv.refl ℝ)
        (mulEquivOfPrimeCardEq (by simp) hcard)

/-- **Classification of `ℝ`-admissible groups (structural form)**: a group `G` is `ℝ`-admissible if
and only if either `G` is trivial (`Subsingleton G`) or `G ≃* Multiplicative (ZMod 2)`. -/
theorem isBrauerAdmissibleGroup_real_iff (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup ℝ G ↔ Subsingleton G ∨ Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  rw [isBrauerAdmissibleGroup_real_iff_dvd_two]
  constructor
  · rintro ⟨hfin, hdvd⟩
    let _ := hfin
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hle : Nat.card G ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hcard : Nat.card G
    · exact Or.inl (Nat.card_eq_one_iff_unique.mp hcard).1
    · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact Or.inr ⟨mulEquivOfPrimeCardEq hcard (by simp)⟩
  · rintro (hsub | hne)
    · let _ := hsub
      exact ⟨inferInstance, by
        rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩]; exact one_dvd 2⟩
    · obtain ⟨e⟩ := hne
      have _ : Finite G := Finite.of_equiv (Multiplicative (ZMod 2)) e.symm.toEquiv
      exact ⟨inferInstance, by rw [Nat.card_congr e.toEquiv]; simp⟩

/-- **Active `[Nontrivial]` negative witness over `ℝ`**: the cyclic group of order `3`,
`Multiplicative (ZMod 3)`, is not `ℝ`-admissible. -/
theorem not_isBrauerAdmissibleGroup_real_zmod_three :
    ¬ IsBrauerAdmissibleGroup ℝ (Multiplicative (ZMod 3)) := by
  rw [isBrauerAdmissibleGroup_real_iff_dvd_two]
  rintro ⟨-, hdvd⟩
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
  rw [hcard] at hdvd
  norm_num at hdvd

end ClassicalFields

end TauCeti.Algebra
