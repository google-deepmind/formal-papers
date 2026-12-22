/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.WeilReciprocity
public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldZeta
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Divisor Class Group Norms and Prime-to-Degree Class-Number Divisibility

For a finite extension $F / E$ of algebraic function fields over a constant field $k$, this module
defines the induced conorm homomorphism `PaperLib.FunctionField.conormDegreeZeroClassGroup` on
degree-zero divisor class groups $\mathrm{Cl}^0(E/k) \to \mathrm{Cl}^0(F/k)$, verifies that
composing with `TauCeti.Divisor.normDegreeZeroClassGroup` multiplies by $[F : E]$, and deduces
that for every prime $\ell \nmid [F : E]$ over a finite constant field $k$, the $\ell$-adic
valuation of the class number satisfies $v_\ell(h_E) \le v_\ell(h_F)$.

It also packages the existence of finite constant-field extensions $(k', E', F')$ of any positive
degree $n = [k' : k]$ inside an algebraic closure of $F$, with $E' = E \cdot k'$, $F' = F \cdot k'$,
$[F' : E'] \le [F : E]$, and the resulting class-number factorization inequality for primes
$\ell > [F : E]$. All theorems use standard Lean axioms.

## Main declarations

* `PaperLib.FunctionField.conormDegreeZeroClassGroup`: conorm on degree-zero divisor class
  groups.
* `PaperLib.FunctionField.normDegreeZeroClassGroup_comp_conormDegreeZeroClassGroup`: norm-conorm
  identity on $\mathrm{Cl}^0(E/k)$.
* `PaperLib.FunctionField.factorization_classNumber_le_of_finiteDimensional`:
  $v_\ell(h_E) \le v_\ell(h_F)$ for primes $\ell \nmid [F : E]$.
* `PaperLib.FunctionField.exists_constantExtension_pair_of_pos`: construction of constant
  extensions $(k', E', F')$ of prescribed degree $n > 0$ with $[F' : E'] \le [F : E]$.
* `PaperLib.FunctionField.exists_constantExtension_classNumber_factorization_le`: combined
  constant extension existence and prime-to-degree class-number valuation bound.

## References

* Xubin Hu, Liming Ma, *The automorphism groups of a maximal function field with the second
  largest genus and its algebraic geometry codes*, arXiv:2511.21292 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.FunctionField

universe u v w

section ConormDegreeZero

variable {k : Type u} {E : Type v} {F : Type w} [Field k] [Field E] [Field F]
  [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F] [FiniteDimensional E F]

/-- Induced conorm homomorphism $\mathrm{Cl}^0(E/k) \to \mathrm{Cl}^0(F/k)$ on degree-zero
divisor class groups for a finite extension $F / E$ sharing the constant field $k$. -/
noncomputable def conormDegreeZeroClassGroup
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F) :
    (TauCeti.Divisor.degreeClass hE).ker →+ (TauCeti.Divisor.degreeClass hF).ker where
  toFun c :=
    ⟨TauCeti.Divisor.conormClassGroup k F hE hF c.val, by
      obtain ⟨D, hD⟩ := (TauCeti.Place.orderSystem hE).divisorClass_surjective c.val
      have hc0 : TauCeti.Divisor.degreeClass hE c.val = 0 := c.property
      rw [← hD, TauCeti.Divisor.degreeClass_divisorClass] at hc0
      rw [AddMonoidHom.mem_ker, ← hD, TauCeti.Divisor.conormClassGroup_divisorClass,
        TauCeti.Divisor.degreeClass_divisorClass,
        TauCeti.Divisor.degree_conorm_of_finrank_eq_one k F hE (Module.finrank_self k) D,
        hc0, mul_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

/-- `conormDegreeZeroClassGroup` agrees with `conormClassGroup` on underlying divisor classes. -/
@[simp]
theorem coe_conormDegreeZeroClassGroup_apply
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F)
    (c : (TauCeti.Divisor.degreeClass hE).ker) :
    (conormDegreeZeroClassGroup hE hF c : (TauCeti.Place.orderSystem hF).ClassGroup) =
      TauCeti.Divisor.conormClassGroup k F hE hF
        (c : (TauCeti.Place.orderSystem hE).ClassGroup) := by
  rw [conormDegreeZeroClassGroup]; rfl

/-- Composing `normDegreeZeroClassGroup` with `conormDegreeZeroClassGroup` multiplies degree-zero
classes by $[F : E]$. -/
@[simp]
theorem normDegreeZeroClassGroup_conormDegreeZeroClassGroup
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F)
    (c : (TauCeti.Divisor.degreeClass hE).ker) :
    TauCeti.Divisor.normDegreeZeroClassGroup E hE hF (conormDegreeZeroClassGroup hE hF c) =
      Module.finrank E F • c := by
  ext
  simp [TauCeti.Divisor.coe_normDegreeZeroClassGroup_apply,
    coe_conormDegreeZeroClassGroup_apply, TauCeti.Divisor.normClassGroup_conormClassGroup]

/-- Bundled identity `normDegreeZeroClassGroup ∘ conormDegreeZeroClassGroup = [F : E] • id`. -/
theorem normDegreeZeroClassGroup_comp_conormDegreeZeroClassGroup
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F) :
    (TauCeti.Divisor.normDegreeZeroClassGroup E hE hF).comp (conormDegreeZeroClassGroup hE hF) =
      Module.finrank E F • AddMonoidHom.id (TauCeti.Divisor.degreeClass hE).ker := by
  ext c; simp

/-- For a finite extension $F / E$ of algebraic function fields over a finite constant field $k$
and any prime $\ell \nmid [F : E]$, we have $v_\ell(h_E) \le v_\ell(h_F)$. -/
theorem factorization_classNumber_le_of_finiteDimensional [Finite k]
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ Module.finrank E F) :
    (TauCeti.Divisor.classNumber hE).factorization ℓ ≤
      (TauCeti.Divisor.classNumber hF).factorization ℓ := by
  have _ := TauCeti.Divisor.finite_ker_degreeClass hE
  have _ := TauCeti.Divisor.finite_ker_degreeClass hF
  let φ := conormDegreeZeroClassGroup hE hF
  have hcardG : Nat.card φ.ker * Nat.card φ.range = TauCeti.Divisor.classNumber hE := by
    rw [TauCeti.Divisor.classNumber_def]; exact AddSubgroup.card_ker_mul_card_range φ
  have hrange_dvd : Nat.card φ.range ∣ TauCeti.Divisor.classNumber hF := by
    rw [TauCeti.Divisor.classNumber_def]; exact AddSubgroup.card_addSubgroup_dvd_card φ.range
  have hnot_dvd_ker : ¬ ℓ ∣ Nat.card φ.ker := by
    intro hdvd
    have _ : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := φ.ker) ℓ hdvd
    have hsmul : Module.finrank E F • x = 0 := by
      apply Subtype.ext
      have hφx : φ x.val = 0 := x.property
      calc
        ((Module.finrank E F • x : φ.ker) : (TauCeti.Divisor.degreeClass hE).ker)
            = Module.finrank E F • (x : (TauCeti.Divisor.degreeClass hE).ker) := rfl
        _ = TauCeti.Divisor.normDegreeZeroClassGroup E hE hF (φ x.val) :=
          (normDegreeZeroClassGroup_conormDegreeZeroClassGroup hE hF x.val).symm
        _ = 0 := by rw [hφx, map_zero]
    have hdvd_ord : addOrderOf x ∣ Module.finrank E F := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmul
    rw [hx] at hdvd_ord
    exact hndvd hdvd_ord
  have hfac_ker := Nat.factorization_eq_zero_of_not_dvd hnot_dvd_ker
  have hfac_range :
      (Nat.card φ.range).factorization ℓ ≤ (TauCeti.Divisor.classNumber hF).factorization ℓ :=
    (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (TauCeti.Divisor.classNumber_pos hF).ne').mpr
      hrange_dvd ℓ
  rw [← hcardG, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', add_apply,
    hfac_ker, zero_add]
  exact hfac_range

end ConormDegreeZero

section ConstantExtension

private noncomputable def constantCompositumSubfield
    (E F k' F' : Type*) [Field E] [Field F] [Field k'] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra k' F'] : Subfield F' :=
  let _ : Algebra E F' := ((algebraMap F F').comp (algebraMap E F)).toAlgebra
  (TauCeti.constantCompositum E k' F').toSubfield

private theorem mem_constantCompositumSubfield_of_base
    (E F k' F' : Type*) [Field E] [Field F] [Field k'] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra k' F'] (e : E) :
    algebraMap F F' (algebraMap E F e) ∈ constantCompositumSubfield E F k' F' := by
  let _ : Algebra E F' := ((algebraMap F F').comp (algebraMap E F)).toAlgebra
  change algebraMap E F' e ∈ TauCeti.constantCompositum E k' F'
  exact (TauCeti.constantCompositum E k' F').algebraMap_mem e

private theorem mem_constantCompositumSubfield_of_const
    (E F k' F' : Type*) [Field E] [Field F] [Field k'] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra k' F'] (c : k') :
    algebraMap k' F' c ∈ constantCompositumSubfield E F k' F' := by
  let _ : Algebra E F' := ((algebraMap F F').comp (algebraMap E F)).toAlgebra
  exact TauCeti.algebraMap_mem_constantCompositum E k' F' c

private theorem constantCompositum_subfield_eq_top
    (E F k' F' : Type*) [Field E] [Field F] [Field k'] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra k' F'] :
    let S := constantCompositumSubfield E F k' F'
    let _ : Algebra E ↥S :=
      (((algebraMap F F').comp (algebraMap E F)).codRestrict S
        (mem_constantCompositumSubfield_of_base E F k' F')).toAlgebra
    let _ : Algebra k' ↥S :=
      ((algebraMap k' F').codRestrict S
        (mem_constantCompositumSubfield_of_const E F k' F')).toAlgebra
    TauCeti.constantCompositum E k' ↥S = ⊤ := by
  intro S _ _
  let _ : Algebra E F' := ((algebraMap F F').comp (algebraMap E F)).toAlgebra
  have _ : IsScalarTower E ↥S F' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k' ↥S F' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φ : ↥S →ₐ[E] F' := IsScalarTower.toAlgHom E ↥S F'
  have hmap : (TauCeti.constantCompositum E k' ↥S).map φ = TauCeti.constantCompositum E k' F' := by
    rw [TauCeti.constantCompositum_def, IntermediateField.adjoin_map, ← Set.range_comp,
      TauCeti.constantCompositum_def]
    refine congrArg (IntermediateField.adjoin E) ?_
    ext y
    simp only [Set.mem_range, Function.comp_apply, φ, IsScalarTower.coe_toAlgHom']
    rfl
  have hrange : φ.fieldRange = TauCeti.constantCompositum E k' F' := by
    ext x
    simp only [AlgHom.mem_fieldRange, φ, IsScalarTower.coe_toAlgHom']
    change (∃ y : ↥S, y.val = x) ↔ x ∈ S
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [← (IntermediateField.map_injective φ).eq_iff, hmap,
    ← AlgHom.fieldRange_eq_map, hrange]

private theorem finiteDimensional_and_finrank_le_of_constantCompositum_eq_top
    {k k' E F E' F' : Type*} [Field k] [Field k'] [Field E] [Field F] [Field E'] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra E F] [Algebra k' E'] [Algebra k' F']
    [Algebra E E'] [Algebra F F'] [Algebra E F'] [Algebra E' F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [IsScalarTower E E' F']
    [IsScalarTower E F F'] [IsScalarTower k' E' F'] [FiniteDimensional k k']
    [FiniteDimensional E F] (hcompF : TauCeti.constantCompositum F k' F' = ⊤) :
    FiniteDimensional E' F' ∧ Module.finrank E' F' ≤ Module.finrank E F := by
  let b := Module.finBasis E F
  let v : Fin (Module.finrank E F) → F' := fun i ↦ algebraMap F F' (b i)
  let M : Submodule E' F' := Submodule.span E' (Set.range v)
  have hmem_F (y : F) : algebraMap F F' y ∈ M := by
    have hy : y = ∑ i : Fin (Module.finrank E F), b.repr y i • b i := (b.sum_repr y).symm
    rw [hy, map_sum]
    refine Submodule.sum_mem M fun i _ ↦ ?_
    have hterm : algebraMap F F' (b.repr y i • b i) = algebraMap E E' (b.repr y i) • v i := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E F F',
        IsScalarTower.algebraMap_apply E E' F', ← Algebra.smul_def]
    rw [hterm]
    exact Submodule.smul_mem M _ (Submodule.subset_span ⟨i, rfl⟩)
  have halg_F : ∀ c : k', IsAlgebraic F (algebraMap k' F' c) := fun c ↦
    ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algHom
      (IsScalarTower.toAlgHom k k' F')).tower_top F
  have hspan_top : Submodule.span F (Set.range (algebraMap k' F')) = (⊤ : Submodule F F') := by
    have hadj : (IntermediateField.adjoin F (Set.range (algebraMap k' F'))).toSubalgebra =
        Algebra.adjoin F (Set.range (algebraMap k' F')) :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun _ ⟨c, hc⟩ ↦ hc ▸ halg_F c
    have hsub : (Submonoid.closure (Set.range (algebraMap k' F')) : Set F') ⊆
        (Submodule.span F (Set.range (algebraMap k' F')) : Set F') := by
      intro x hx
      refine Submodule.subset_span ?_
      induction hx using Submonoid.closure_induction with
      | mem _ hy => exact hy
      | one => exact ⟨1, map_one _⟩
      | mul _ _ _ _ ha hb =>
        obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; exact ⟨a * b, map_mul _ a b⟩
    rw [← Algebra.adjoin_eq_span_of_subset (R := F) hsub, ← hadj,
      ← TauCeti.constantCompositum_def, hcompF]
    rfl
  have hmul_mem : ∀ x : F', x ∈ Submodule.span F (Set.range (algebraMap k' F')) →
      ∀ f : F, algebraMap F F' f * x ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro f; obtain ⟨c, rfl⟩ := hy
      have hprod : algebraMap F F' f * algebraMap k' F' c =
          algebraMap k' E' c • algebraMap F F' f := by
        rw [mul_comm, IsScalarTower.algebraMap_apply k' E' F', ← Algebra.smul_def]
      rw [hprod]; exact Submodule.smul_mem M _ (hmem_F f)
    | zero => intro f; rw [mul_zero]; exact M.zero_mem
    | add x y _ _ ihx ihy => intro f; rw [mul_add]; exact M.add_mem (ihx f) (ihy f)
    | smul g x _ ih => intro f; rw [Algebra.smul_def, ← mul_assoc, ← map_mul]; exact ih (f * g)
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span F (Set.range (algebraMap k' F')) := by
      rw [hspan_top]; exact Submodule.mem_top
    simpa only [map_one, one_mul] using hmul_mem x hx 1
  have _ : FiniteDimensional E' (⊤ : Submodule E' F') :=
    Module.Finite.iff_fg.mpr (hM_top ▸ Submodule.fg_span (Set.finite_range v))
  refine ⟨(Submodule.topEquiv (R := E') (M := F')).finiteDimensional, ?_⟩
  calc
    Module.finrank E' F' = Module.finrank E' (⊤ : Submodule E' F') := (finrank_top E' F').symm
    _ = Module.finrank E' M := by rw [hM_top]
    _ ≤ Fintype.card (Fin (Module.finrank E F)) := finrank_range_le_card v
    _ = Module.finrank E F := Fintype.card_fin _

private noncomputable def constExtUpper (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    {n : ℕ} (hn : 0 < n) : IntermediateField F (AlgebraicClosure F) :=
  (TauCeti.exists_constantExtension_finrank_eq (k := k) F n hn).choose

private noncomputable def constExtBase (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    {n : ℕ} (hn : 0 < n) : IntermediateField k ↥(constExtUpper k F hn) :=
  (TauCeti.exists_constantExtension_finrank_eq (k := k) F n hn).choose_spec.choose

private theorem constExtBase_finiteDimensional (k F : Type*) [Field k] [Finite k] [Field F]
    [Algebra k F] {n : ℕ} (hn : 0 < n) : FiniteDimensional k ↥(constExtBase k F hn) :=
  (TauCeti.exists_constantExtension_finrank_eq (k := k) F n hn).choose_spec.choose_spec.1

private theorem constExtBase_finrank (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    {n : ℕ} (hn : 0 < n) : Module.finrank k ↥(constExtBase k F hn) = n :=
  (TauCeti.exists_constantExtension_finrank_eq (k := k) F n hn).choose_spec.choose_spec.2.2.2.1

private theorem constExtUpper_constantCompositum (k F : Type*) [Field k] [Finite k] [Field F]
    [Algebra k F] {n : ℕ} (hn : 0 < n) :
    TauCeti.constantCompositum F ↥(constExtBase k F hn) ↥(constExtUpper k F hn) = ⊤ :=
  (TauCeti.exists_constantExtension_finrank_eq (k := k) F n hn).choose_spec.choose_spec.2.2.2.2.2

private noncomputable def constExtMid (k E F : Type*) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) : Subfield ↥(constExtUpper k F hn) :=
  constantCompositumSubfield E F ↥(constExtBase k F hn) ↥(constExtUpper k F hn)

private noncomputable abbrev constExtAlgEF' (k E F : Type*) [Field k] [Finite k] [Field E]
    [Field F] [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    Algebra E ↥(constExtUpper k F hn) :=
  ((algebraMap F ↥(constExtUpper k F hn)).comp (algebraMap E F)).toAlgebra

private noncomputable abbrev constExtAlgEE' (k E F : Type*) [Field k] [Finite k] [Field E]
    [Field F] [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    Algebra E ↥(constExtMid k E F hn) :=
  (((algebraMap F ↥(constExtUpper k F hn)).comp (algebraMap E F)).codRestrict
    (constExtMid k E F hn)
    (mem_constantCompositumSubfield_of_base E F ↥(constExtBase k F hn)
      ↥(constExtUpper k F hn))).toAlgebra

private noncomputable abbrev constExtAlgK'E' (k E F : Type*) [Field k] [Finite k] [Field E]
    [Field F] [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    Algebra ↥(constExtBase k F hn) ↥(constExtMid k E F hn) :=
  ((algebraMap ↥(constExtBase k F hn) ↥(constExtUpper k F hn)).codRestrict
    (constExtMid k E F hn)
    (mem_constantCompositumSubfield_of_const E F ↥(constExtBase k F hn)
      ↥(constExtUpper k F hn))).toAlgebra

private noncomputable abbrev constExtAlgKE' (k E F : Type*) [Field k] [Finite k] [Field E]
    [Field F] [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    Algebra k ↥(constExtMid k E F hn) :=
  ((@algebraMap ↥(constExtBase k F hn) ↥(constExtMid k E F hn) _ _
    (constExtAlgK'E' k E F hn)).comp (algebraMap k ↥(constExtBase k F hn))).toAlgebra

private theorem constExt_tower_k_k'_E' (k E F : Type*) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgK'E' k E F hn; let _ := constExtAlgKE' k E F hn
    IsScalarTower k ↥(constExtBase k F hn) ↥(constExtMid k E F hn) :=
  let _ := constExtAlgK'E' k E F hn; let _ := constExtAlgKE' k E F hn
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem constExt_tower_k'_E'_F' (k E F : Type*) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgK'E' k E F hn
    IsScalarTower ↥(constExtBase k F hn) ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) :=
  let _ := constExtAlgK'E' k E F hn; IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem constExt_tower_E_E'_F' (k E F : Type*) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgEE' k E F hn; let _ := constExtAlgEF' k E F hn
    IsScalarTower E ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) :=
  let _ := constExtAlgEE' k E F hn; let _ := constExtAlgEF' k E F hn
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem constExt_tower_k_E_E' (k E F : Type*) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F] {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgEE' k E F hn; let _ := constExtAlgKE' k E F hn
    IsScalarTower k E ↥(constExtMid k E F hn) := by
  intro _ _
  let _ := constExtAlgEF' k E F hn; let _ := constExtAlgK'E' k E F hn
  have _ : IsScalarTower k ↥(constExtBase k F hn) ↥(constExtMid k E F hn) :=
    constExt_tower_k_k'_E' k E F hn
  have _ : IsScalarTower ↥(constExtBase k F hn) ↥(constExtMid k E F hn)
      ↥(constExtUpper k F hn) := constExt_tower_k'_E'_F' k E F hn
  have _ : IsScalarTower E ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) :=
    constExt_tower_E_E'_F' k E F hn
  have _ : IsScalarTower E F ↥(constExtUpper k F hn) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext ?_
  change algebraMap ↥(constExtMid k E F hn) ↥(constExtUpper k F hn)
      (algebraMap k ↥(constExtMid k E F hn) c) =
    algebraMap ↥(constExtMid k E F hn) ↥(constExtUpper k F hn)
      (algebraMap E ↥(constExtMid k E F hn) (algebraMap k E c))
  rw [IsScalarTower.algebraMap_apply k ↥(constExtBase k F hn) ↥(constExtMid k E F hn),
    ← IsScalarTower.algebraMap_apply ↥(constExtBase k F hn)
      ↥(constExtMid k E F hn) ↥(constExtUpper k F hn),
    ← IsScalarTower.algebraMap_apply k ↥(constExtBase k F hn) ↥(constExtUpper k F hn),
    ← IsScalarTower.algebraMap_apply E ↥(constExtMid k E F hn) ↥(constExtUpper k F hn),
    IsScalarTower.algebraMap_apply E F ↥(constExtUpper k F hn),
    ← IsScalarTower.algebraMap_apply k E F,
    ← IsScalarTower.algebraMap_apply k F ↥(constExtUpper k F hn)]

private theorem constExtMid_constantCompositum (k E F : Type*) [Field k] [Finite k]
    [Field E] [Field F] [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgEE' k E F hn; let _ := constExtAlgK'E' k E F hn
    TauCeti.constantCompositum E ↥(constExtBase k F hn) ↥(constExtMid k E F hn) = ⊤ :=
  constantCompositum_subfield_eq_top E F ↥(constExtBase k F hn) ↥(constExtUpper k F hn)

private theorem constExtMid_finiteDimensional (k E F : Type*) [Field k] [Finite k]
    [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgEE' k E F hn; FiniteDimensional E ↥(constExtMid k E F hn) := by
  intro _
  let _ := constExtAlgK'E' k E F hn; let _ := constExtAlgKE' k E F hn
  have _ : IsScalarTower k ↥(constExtBase k F hn) ↥(constExtMid k E F hn) :=
    constExt_tower_k_k'_E' k E F hn
  have _ : IsScalarTower k E ↥(constExtMid k E F hn) := constExt_tower_k_E_E' k E F hn
  have _ : FiniteDimensional k ↥(constExtBase k F hn) := constExtBase_finiteDimensional k F hn
  exact TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := k)
    (constExtMid_constantCompositum k E F hn)

private theorem constExtUpper_finiteDimensional (k F : Type*) [Field k] [Finite k] [Field F]
    [Algebra k F] {n : ℕ} (hn : 0 < n) : FiniteDimensional F ↥(constExtUpper k F hn) :=
  have _ : FiniteDimensional k ↥(constExtBase k F hn) := constExtBase_finiteDimensional k F hn
  TauCeti.finiteDimensional_of_constantCompositum_eq_top (k := k)
    (constExtUpper_constantCompositum k F hn)

private theorem constExt_tower_E_F_F' (k E F : Type*) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgEF' k E F hn
    IsScalarTower E F ↥(constExtUpper k F hn) :=
  let _ := constExtAlgEF' k E F hn
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem constExt_tower_k_E_F' (k E F : Type*) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F] {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgEF' k E F hn
    IsScalarTower k E ↥(constExtUpper k F hn) := by
  intro _
  have _ : IsScalarTower E F ↥(constExtUpper k F hn) := constExt_tower_E_F_F' k E F hn
  exact IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k F ↥(constExtUpper k F hn),
      IsScalarTower.algebraMap_apply k E F,
      ← IsScalarTower.algebraMap_apply E F ↥(constExtUpper k F hn)]

private theorem constExt_tower_k_E'_F' (k E F : Type*) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k F] [Algebra E F] {n : ℕ} (hn : 0 < n) :
    let _ := constExtAlgKE' k E F hn
    IsScalarTower k ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) := by
  intro _
  let _ := constExtAlgK'E' k E F hn
  have _ : IsScalarTower k ↥(constExtBase k F hn) ↥(constExtMid k E F hn) :=
    constExt_tower_k_k'_E' k E F hn
  have _ : IsScalarTower ↥(constExtBase k F hn) ↥(constExtMid k E F hn)
      ↥(constExtUpper k F hn) := constExt_tower_k'_E'_F' k E F hn
  exact IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k ↥(constExtBase k F hn) ↥(constExtUpper k F hn),
      IsScalarTower.algebraMap_apply ↥(constExtBase k F hn) ↥(constExtMid k E F hn)
        ↥(constExtUpper k F hn),
      ← IsScalarTower.algebraMap_apply k ↥(constExtBase k F hn) ↥(constExtMid k E F hn)]

private theorem constExt_finite_and_finrank_le (k E F : Type*) [Field k] [Finite k]
    [Field E] [Field F] [Algebra k F] [Algebra E F] [FiniteDimensional E F] {n : ℕ}
    (hn : 0 < n) :
    FiniteDimensional ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) ∧
      Module.finrank ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) ≤ Module.finrank E F :=
  @finiteDimensional_and_finrank_le_of_constantCompositum_eq_top k ↥(constExtBase k F hn) E F
    ↥(constExtMid k E F hn) ↥(constExtUpper k F hn)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (constExtAlgK'E' k E F hn) inferInstance
    (constExtAlgEE' k E F hn) inferInstance (constExtAlgEF' k E F hn) inferInstance
    inferInstance inferInstance (constExt_tower_E_E'_F' k E F hn)
    (constExt_tower_E_F_F' k E F hn) (constExt_tower_k'_E'_F' k E F hn)
    (constExtBase_finiteDimensional k F hn) inferInstance
    (constExtUpper_constantCompositum k F hn)

private theorem constExt_classNumber_factorization_le (k E F : Type*) [Field k] [Finite k]
    [Field E] [Field F] [Algebra k F] [Algebra E F] [FiniteDimensional E F] {n : ℕ}
    (hn : 0 < n) :
    let _ := constExtAlgK'E' k E F hn
    ∀ (hfnE' : TauCeti.IsFunctionField ↥(constExtBase k F hn) ↥(constExtMid k E F hn))
      (hfnF' : TauCeti.IsFunctionField ↥(constExtBase k F hn) ↥(constExtUpper k F hn))
      {ℓ : ℕ}, ℓ.Prime → Module.finrank E F < ℓ →
      (TauCeti.Divisor.classNumber hfnE').factorization ℓ ≤
        (TauCeti.Divisor.classNumber hfnF').factorization ℓ := by
  intro _ hfnE' hfnF' ℓ hℓ hlt
  have _ : IsScalarTower ↥(constExtBase k F hn) ↥(constExtMid k E F hn)
      ↥(constExtUpper k F hn) := constExt_tower_k'_E'_F' k E F hn
  have _ : FiniteDimensional k ↥(constExtBase k F hn) := constExtBase_finiteDimensional k F hn
  have _ : FiniteDimensional ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) :=
    (constExt_finite_and_finrank_le k E F hn).1
  have _ : Finite ↥(constExtBase k F hn) := Module.finite_of_finite k
  have hle := (constExt_finite_and_finrank_le k E F hn).2
  have hndvd : ¬ ℓ ∣ Module.finrank ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) := fun hdvd ↦ by
    have hpos : 0 < Module.finrank ↥(constExtMid k E F hn) ↥(constExtUpper k F hn) :=
      Module.finrank_pos
    have hle_dvd := Nat.le_of_dvd hpos hdvd
    omega
  exact factorization_classNumber_le_of_finiteDimensional hfnE' hfnF' hℓ hndvd

/-- Given a finite extension $F / E$ of fields over a finite base field $k$ and any $n > 0$,
there exist a degree-$n$ constant extension $k' / k$ and composita $E' = E \cdot k'$ and
$F' = F \cdot k'$ inside an algebraic closure of $F$ satisfying $[F' : E'] \le [F : E]$. -/
theorem exists_constantExtension_pair_of_pos
    (k : Type u) (E : Type v) (F : Type w) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F] [FiniteDimensional E F]
    {n : ℕ} (hn : 0 < n) :
    ∃ (k' E' F' : Type w) (_ : Field k') (_ : Field E') (_ : Field F')
      (_ : Algebra k k') (_ : Algebra k E') (_ : Algebra k F')
      (_ : Algebra k' E') (_ : Algebra k' F')
      (_ : Algebra E E') (_ : Algebra F F') (_ : Algebra E F') (_ : Algebra E' F')
      (_ : IsScalarTower k k' E') (_ : IsScalarTower k k' F')
      (_ : IsScalarTower k E E') (_ : IsScalarTower k F F')
      (_ : IsScalarTower k' E' F') (_ : IsScalarTower E E' F')
      (_ : IsScalarTower E F F') (_ : IsScalarTower k E F') (_ : IsScalarTower k E' F')
      (_ : FiniteDimensional k k') (_ : FiniteDimensional E E')
      (_ : FiniteDimensional F F') (_ : FiniteDimensional E' F'),
      Module.finrank k k' = n ∧ TauCeti.constantCompositum E k' E' = ⊤ ∧
      TauCeti.constantCompositum F k' F' = ⊤ ∧ Module.finrank E' F' ≤ Module.finrank E F := by
  let _ := constExtAlgEF' k E F hn; let _ := constExtAlgEE' k E F hn
  let _ := constExtAlgK'E' k E F hn; let _ := constExtAlgKE' k E F hn
  refine ⟨↥(constExtBase k F hn), ↥(constExtMid k E F hn), ↥(constExtUpper k F hn), ?_⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, constExtAlgKE' k E F hn,
    inferInstance, constExtAlgK'E' k E F hn, inferInstance, constExtAlgEE' k E F hn,
    inferInstance, constExtAlgEF' k E F hn, inferInstance, ?_⟩
  refine ⟨constExt_tower_k_k'_E' k E F hn, inferInstance, constExt_tower_k_E_E' k E F hn,
    inferInstance, constExt_tower_k'_E'_F' k E F hn, constExt_tower_E_E'_F' k E F hn,
    constExt_tower_E_F_F' k E F hn, constExt_tower_k_E_F' k E F hn,
    constExt_tower_k_E'_F' k E F hn, ?_⟩
  refine ⟨constExtBase_finiteDimensional k F hn, constExtMid_finiteDimensional k E F hn,
    constExtUpper_finiteDimensional k F hn, (constExt_finite_and_finrank_le k E F hn).1, ?_⟩
  exact ⟨constExtBase_finrank k F hn, constExtMid_constantCompositum k E F hn,
    constExtUpper_constantCompositum k F hn, (constExt_finite_and_finrank_le k E F hn).2⟩

/-- For a finite extension $F / E$ of fields over a finite base field $k$ and any $n > 0$, there
exists a degree-$n$ constant extension $(k', E', F')$ with $E' = E \cdot k'$, $F' = F \cdot k'$,
$[F' : E'] \le [F : E]$, and $v_\ell(h_{E'}) \le v_\ell(h_{F'})$ for every prime
$\ell > [F : E]$. -/
theorem exists_constantExtension_classNumber_factorization_le
    (k : Type u) (E : Type v) (F : Type w) [Field k] [Finite k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F] [FiniteDimensional E F]
    {n : ℕ} (hn : 0 < n) :
    ∃ (k' E' F' : Type w) (_ : Field k') (_ : Field E') (_ : Field F')
      (_ : Algebra k k') (_ : Algebra k E') (_ : Algebra k F')
      (_ : Algebra k' E') (_ : Algebra k' F')
      (_ : Algebra E E') (_ : Algebra F F') (_ : Algebra E F') (_ : Algebra E' F')
      (_ : IsScalarTower k k' E') (_ : IsScalarTower k k' F')
      (_ : IsScalarTower k E E') (_ : IsScalarTower k F F')
      (_ : IsScalarTower k' E' F') (_ : IsScalarTower E E' F')
      (_ : IsScalarTower E F F') (_ : IsScalarTower k E F') (_ : IsScalarTower k E' F')
      (_ : FiniteDimensional k k') (_ : FiniteDimensional E E')
      (_ : FiniteDimensional F F') (_ : FiniteDimensional E' F'),
      Module.finrank k k' = n ∧ TauCeti.constantCompositum E k' E' = ⊤ ∧
      TauCeti.constantCompositum F k' F' = ⊤ ∧ Module.finrank E' F' ≤ Module.finrank E F ∧
      ∀ (hfnE' : TauCeti.IsFunctionField k' E') (hfnF' : TauCeti.IsFunctionField k' F')
        {ℓ : ℕ}, ℓ.Prime → Module.finrank E F < ℓ →
        (TauCeti.Divisor.classNumber hfnE').factorization ℓ ≤
          (TauCeti.Divisor.classNumber hfnF').factorization ℓ := by
  let _ := constExtAlgEF' k E F hn; let _ := constExtAlgEE' k E F hn
  let _ := constExtAlgK'E' k E F hn; let _ := constExtAlgKE' k E F hn
  refine ⟨↥(constExtBase k F hn), ↥(constExtMid k E F hn), ↥(constExtUpper k F hn), ?_⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, constExtAlgKE' k E F hn,
    inferInstance, constExtAlgK'E' k E F hn, inferInstance, constExtAlgEE' k E F hn,
    inferInstance, constExtAlgEF' k E F hn, inferInstance, ?_⟩
  refine ⟨constExt_tower_k_k'_E' k E F hn, inferInstance, constExt_tower_k_E_E' k E F hn,
    inferInstance, constExt_tower_k'_E'_F' k E F hn, constExt_tower_E_E'_F' k E F hn,
    constExt_tower_E_F_F' k E F hn, constExt_tower_k_E_F' k E F hn,
    constExt_tower_k_E'_F' k E F hn, ?_⟩
  refine ⟨constExtBase_finiteDimensional k F hn, constExtMid_finiteDimensional k E F hn,
    constExtUpper_finiteDimensional k F hn, (constExt_finite_and_finrank_le k E F hn).1, ?_⟩
  exact ⟨constExtBase_finrank k F hn, constExtMid_constantCompositum k E F hn,
    constExtUpper_constantCompositum k F hn, (constExt_finite_and_finrank_le k E F hn).2,
    constExt_classNumber_factorization_le k E F hn⟩

end ConstantExtension

end PaperLib.FunctionField
