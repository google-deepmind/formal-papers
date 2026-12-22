/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.AlgebraicClosure

/-!
# Finitely Generated Field Extensions, Trace Fields, Bounded Degree, and Real Radicals

This module develops four reusable field-theoretic pillars around finitely generated extensions
(`Algebra.EssFiniteType` and `Field.FG`):

1. **Subextension finite generation**:
   every intermediate field of a finitely generated field extension is finitely generated over the
   base field (`Algebra.essFiniteType_of_isScalarTower`, `IntermediateField.fg_of_le`), every
   subfield of a finitely generated field is finitely generated (`Field.fg_of_le_subfield`), a
   finitely generated extension of a finitely generated field is finitely generated
   (`Field.fg_of_essFiniteType_of_fg`), and over `ℚ` field finite generation coincides with
   `Algebra.EssFiniteType ℚ K` (`Field.fg_iff_essFiniteType_rat`), illustrated by concrete
   positive (`ℚ⟮Real.sqrt 2⟯`) and negative (`(⊤ : Subfield ℝ)`) witnesses.
2. **Trace fields of matrix groups**:
   `Matrix.GeneralLinearGroup.traceField` defines the subfield generated over the ground field by
   traces of elements of a subgroup `Γ : Subgroup (GL n F)`, together with its monotonicity,
   conjugation invariance, trivial-subgroup evaluation, finite generation for finitely generated
   groups (`Matrix.GeneralLinearGroup.field_fg_traceField_of_fg`,
   `Matrix.GeneralLinearGroup.essFiniteType_rat_traceField_of_fg`), and positive/negative
   witnesses in `GL (Fin 2) ℝ`.
3. **Extensions of bounded algebraic degree**:
   `Algebra.HasDegreeLe` captures algebraic extensions `L / K` in which every element has minimal
   polynomial degree at most `n`, together with `_def`/`_iff` API, polynomial-root equivalence,
   monotonicity, tower stability, equivalence invariance, degree-`0`/degree-`1` characterizations,
   finite-dimensional degree bounds, and witnesses over `ℚ` and `ℝ`.
4. **Real radical power membership**:
   `Real.pow_mem_of_finrank_adjoin_eq` proves that if `K : Subfield ℝ`, `α : ℝ`, `0 < m`,
   `α ^ m ∈ K`, and `Module.finrank K K⟮α⟯ = n`, then `α ^ n ∈ K`, accompanied by positive
   (`Real.sqrt 2`, `Real.sqrt (Real.sqrt 2)`) witnesses and a negative `m = 0` sharpness
   counterexample (`1 + Real.sqrt 2`).

## Main declarations

- `Algebra.essFiniteType_of_isScalarTower`, `IntermediateField.fg_of_le`,
  `Field.fg_of_essFiniteType_of_fg`, `Field.fg_of_le_subfield`, `Field.fg_iff_essFiniteType_rat`
- `IntermediateField.field_fg_adjoin_sqrt_two_rat`, `Field.fg_closure_sqrt_two_real`,
  `Field.not_fg_top_subfield_real`, `Field.not_fg_real`, `Algebra.not_essFiniteType_rat_real`
- `Matrix.GeneralLinearGroup.traceField`, `Matrix.GeneralLinearGroup.traceField_def`,
  `Matrix.GeneralLinearGroup.trace_mem_traceField`, `Matrix.GeneralLinearGroup.traceField_mono`,
  `Matrix.GeneralLinearGroup.traceField_conj`, `Matrix.GeneralLinearGroup.traceField_bot`,
  `Matrix.GeneralLinearGroup.field_fg_traceField_of_fg`,
  `Matrix.GeneralLinearGroup.essFiniteType_rat_traceField_of_fg`,
  `Matrix.GeneralLinearGroup.exists_fg_traceField_ne_bot`,
  `Matrix.GeneralLinearGroup.traceField_top_gl_two_real`,
  `Matrix.GeneralLinearGroup.not_group_fg_top_gl_two_real`
- `Algebra.HasDegreeLe`, `Algebra.hasDegreeLe_def`, `Algebra.hasDegreeLe_iff`,
  `Algebra.hasDegreeLe_iff_forall_exists_aeval_eq_zero`, `Algebra.HasDegreeLe.isAlgebraic`,
  `Algebra.HasDegreeLe.natDegree_minpoly_le`, `Algebra.HasDegreeLe.finrank_adjoin_simple_le`,
  `Algebra.HasDegreeLe.mono`, `Algebra.not_hasDegreeLe_zero`, `Algebra.hasDegreeLe_one_iff`,
  `Algebra.hasDegreeLe_self`, `Algebra.HasDegreeLe.of_finrank_le`, `Algebra.hasDegreeLe_finrank`,
  `Algebra.HasDegreeLe.of_isScalarTower_left`, `Algebra.HasDegreeLe.tower_top`,
  `Algebra.hasDegreeLe_iff_of_algEquiv`, `Algebra.hasDegreeLe_sqrt_two_rat`,
  `Algebra.hasDegreeLe_complex_real`, `Algebra.not_hasDegreeLe_one_sqrt_two_rat`,
  `Algebra.not_hasDegreeLe_rat_real`
- `Real.pow_mem_of_finrank_adjoin_eq`, `Real.sq_mem_of_finrank_adjoin_sqrt_two`,
  `Real.pow_four_mem_of_finrank_adjoin_fourth_root_two`,
  `Real.not_pow_mem_of_finrank_adjoin_eq_untyped_zero`

## References

* George Peterzil, Guy Sapire, *Irrationality of the Length Spectrum*, arXiv:2503.03461 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IntermediateField

/-! ### 1. Subextensions of finitely generated field extensions -/

section SubextensionFiniteness

private lemma field_fg_rat : Field.FG ℚ :=
  ⟨∅, eq_top_iff.mpr fun q _ ↦ by
    simpa using SubfieldClass.ratCast_mem (⊥ : Subfield ℚ) q⟩

private lemma field_fg_bot_subfield (F : Type*) [Field F] : Field.FG (⊥ : Subfield F) := by
  refine (Field.fg_iff (⊥ : Subfield F)).mpr ⟨∅, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : (x : F) ∈ (⊥ : Subfield (⊥ : Subfield F)).map (⊥ : Subfield F).subtype := by
    rw [Subfield.map_bot]
    exact x.property
  obtain ⟨y, hy, hyx⟩ := hx
  rw [Subtype.ext hyx.symm]
  simpa using hy

private lemma field_fg_closure_finset {F : Type*} [Field F] (s : Finset F) :
    Field.FG (Subfield.closure (s : Set F)) := by
  classical
  let K₀ := Subfield.closure (s : Set F)
  refine (Field.fg_iff K₀).mpr
    ⟨s.attach.image (fun x ↦ (⟨x.val, Subfield.subset_closure x.property⟩ : K₀)), ?_⟩
  refine eq_top_iff.mpr fun y _ ↦ ?_
  let L₀ : Subfield K₀ :=
    Subfield.closure ((s.attach.image (fun x ↦ (⟨x.val, Subfield.subset_closure x.property⟩ : K₀)) :
      Finset K₀) : Set K₀)
  have hle : K₀ ≤ L₀.map K₀.subtype := by
    refine Subfield.closure_le.mpr fun x hx ↦ ?_
    refine ⟨⟨x, Subfield.subset_closure hx⟩, Subfield.subset_closure ?_, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists]
    exact ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle y.property
  exact Subtype.ext hzy ▸ hz

private lemma countable_of_field_fg {F : Type*} [DivisionRing F] (h : Field.FG F) :
    Countable F := by
  obtain ⟨S, hS⟩ := (Field.fg_iff F).mp h
  rw [← Cardinal.mk_le_aleph0_iff]
  have htop : Cardinal.mk (⊤ : Subfield F) = Cardinal.mk F :=
    Cardinal.mk_congr (Equiv.Set.univ F)
  have hle := Subfield.cardinalMk_closure_le_max (S : Set F)
  rw [hS] at hle
  have hS_le : Cardinal.mk (S : Set F) ≤ Cardinal.aleph0 :=
    (Cardinal.mk_lt_aleph0_iff.mpr S.finite_toSet).le
  exact htop.symm.trans_le (hle.trans (max_le hS_le le_rfl))

/-- Every intermediate field `E` of a finitely generated field extension `K / F` is itself
essentially of finite type over `F`. -/
theorem Algebra.essFiniteType_of_isScalarTower (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Algebra.EssFiniteType F K] : Algebra.EssFiniteType F E := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  have hind : AlgebraicIndependent F (algebraMap E K ∘ ((↑) : s → E)) :=
    hs.1.map' (f := IsScalarTower.toAlgHom F E K) (FaithfulSMul.algebraMap_injective E K)
  have hfin_s : Finite s := finite_of_algebraicIndependent hind
  let B : IntermediateField F E := IntermediateField.adjoin F (Set.range ((↑) : s → E))
  have hfin_range : Finite (Set.range ((↑) : s → E)) := Set.finite_range _
  have heftFB : Algebra.EssFiniteType F B := inferInstance
  have halgBE : Algebra.IsAlgebraic B E := hs.isAlgebraic_field
  let algBK : Algebra B K :=
    { algebraMap := (algebraMap E K).comp (algebraMap B E)
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun b x ↦ by
        change (b : E) • x = algebraMap E K (b : E) * x
        exact Algebra.smul_def (b : E) x }
  have htowerFBK : IsScalarTower F B K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap F K x = algebraMap E K (algebraMap B E (algebraMap F B x))
      rw [← IsScalarTower.algebraMap_apply F B E x, ← IsScalarTower.algebraMap_apply F E K x]
  have htowerBEK : IsScalarTower B E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have heftBK : Algebra.EssFiniteType B K := Algebra.EssFiniteType.of_comp F B K
  have hfd : FiniteDimensional B (algebraicClosure B K) :=
    TauCeti.finiteDimensional_algebraicClosure
  let fBK : E →ₐ[B] K := IsScalarTower.toAlgHom B E K
  let φ : E →ₗ[B] algebraicClosure B K :=
    { toFun := fun e ↦ ⟨algebraMap E K e, mem_algebraicClosure_iff.mpr
        ((halgBE.isAlgebraic e).algHom fBK)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (algebraMap E K) x y)
      map_smul' := fun b x ↦ Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply B E K b]) }
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    (FaithfulSMul.algebraMap_injective E K) (congrArg Subtype.val hab)
  have hfinBE : Module.Finite B E := Module.Finite.of_injective φ hφ_inj
  have heftBE : Algebra.EssFiniteType B E := inferInstance
  exact Algebra.EssFiniteType.comp F B E

/-- Every intermediate field `K₁` contained in a finitely generated intermediate field `K₂` of
`E / F` is itself finitely generated over `F`. -/
theorem IntermediateField.fg_of_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K₁ K₂ : IntermediateField F E} (hle : K₁ ≤ K₂) (hK₂ : K₂.FG) : K₁.FG := by
  have heft : Algebra.EssFiniteType F K₂ := IntermediateField.essFiniteType_iff.mpr hK₂
  let algK₁K₂ : Algebra K₁ K₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have htower : IsScalarTower F K₁ K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact IntermediateField.essFiniteType_iff.mp (Algebra.essFiniteType_of_isScalarTower F K₁ K₂)

/-- If `F` is a finitely generated field and `E / F` is essentially of finite type, then `E` is
a finitely generated field. -/
theorem Field.fg_of_essFiniteType_of_fg (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Field.FG F] [Algebra.EssFiniteType F E] : Field.FG E := by
  classical
  obtain ⟨s, hs⟩ := (Field.fg_iff F).mp ‹Field.FG F›
  obtain ⟨t, ht⟩ := IntermediateField.fg_top F E
  refine (Field.fg_iff E).mpr ⟨s.image (algebraMap F E) ∪ t, ?_⟩
  let L : Subfield E := Subfield.closure ((s.image (algebraMap F E) ∪ t : Finset E) : Set E)
  have halg_mem : ∀ a : F, algebraMap F E a ∈ L := by
    have hle : (⊤ : Subfield F) ≤ L.comap (algebraMap F E) := by
      rw [← hs, Subfield.closure_le]
      intro x hx
      exact Subfield.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    intro a
    exact hle trivial
  let M : IntermediateField F E :=
    { L with algebraMap_mem' := halg_mem }
  have htop_le : (⊤ : IntermediateField F E) ≤ M := by
    rw [← ht, IntermediateField.adjoin_le_iff]
    intro y hy
    exact Subfield.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ hy))
  exact eq_top_iff.mpr fun x _ ↦ htop_le trivial

/-- Every subfield `K₁` contained in a finitely generated subfield `K₂` of `F` is itself finitely
generated. -/
theorem Field.fg_of_le_subfield {F : Type*} [Field F] {K₁ K₂ : Subfield F}
    (hle : K₁ ≤ K₂) [Field.FG K₂] : Field.FG K₁ := by
  let P := (⊥ : Subfield F)
  let algPK₁ : Algebra P K₁ := (Subfield.inclusion (bot_le : P ≤ K₁)).toAlgebra
  let algPK₂ : Algebra P K₂ := (Subfield.inclusion (bot_le : P ≤ K₂)).toAlgebra
  let algK₁K₂ : Algebra K₁ K₂ := (Subfield.inclusion hle).toAlgebra
  have htower : IsScalarTower P K₁ K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨s, hs⟩ := (Field.fg_iff K₂).mp ‹Field.FG K₂›
  have htop_fg : (⊤ : IntermediateField P K₂).FG := by
    refine ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hle_sub : (⊤ : Subfield K₂) ≤ (IntermediateField.adjoin P (s : Set K₂)).toSubfield := by
      rw [← hs, Subfield.closure_le]
      exact IntermediateField.subset_adjoin P (s : Set K₂)
    exact hle_sub trivial
  have heftPK₂ : Algebra.EssFiniteType P K₂ := IntermediateField.fg_top_iff.mp htop_fg
  have heftPK₁ : Algebra.EssFiniteType P K₁ := Algebra.essFiniteType_of_isScalarTower P K₁ K₂
  have hfgP : Field.FG P := field_fg_bot_subfield F
  exact Field.fg_of_essFiniteType_of_fg P K₁

/-- A `ℚ`-algebra field `K` is finitely generated (`Field.FG K`) if and only if it is
essentially of finite type over `ℚ`. -/
theorem Field.fg_iff_essFiniteType_rat (K : Type*) [Field K] [Algebra ℚ K] :
    Field.FG K ↔ Algebra.EssFiniteType ℚ K := by
  constructor
  · intro h
    rw [Field.fg_iff_essFiniteType] at h
    obtain ⟨s, hs⟩ := IntermediateField.fg_top (⊥ : Subfield K) K
    refine IntermediateField.fg_top_iff.mp ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
    let M : IntermediateField (⊥ : Subfield K) K :=
      { (IntermediateField.adjoin ℚ (s : Set K)).toSubfield with
        algebraMap_mem' := fun q ↦
          (bot_le : (⊥ : Subfield K) ≤
            (IntermediateField.adjoin ℚ (s : Set K)).toSubfield) q.property }
    have hle : (⊤ : IntermediateField (⊥ : Subfield K) K) ≤ M := by
      rw [← hs, IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin ℚ (s : Set K)
    exact hle trivial
  · intro _
    have hrat : Field.FG ℚ := field_fg_rat
    exact Field.fg_of_essFiniteType_of_fg ℚ K

/-- Positive witness: `ℚ⟮Real.sqrt 2⟯` is a finitely generated field. -/
theorem IntermediateField.field_fg_adjoin_sqrt_two_rat :
    Field.FG (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) :=
  (Field.fg_iff_essFiniteType_rat _).mpr inferInstance

/-- Positive witness: the subfield `Subfield.closure {Real.sqrt 2}` of `ℝ` is finitely
generated. -/
theorem Field.fg_closure_sqrt_two_real :
    Field.FG (Subfield.closure ({Real.sqrt 2} : Set ℝ)) := by
  have h := field_fg_closure_finset ({Real.sqrt 2} : Finset ℝ)
  rw [Finset.coe_singleton] at h
  exact h

/-- Negative witness: the top subfield `(⊤ : Subfield ℝ)` is not finitely generated. -/
theorem Field.not_fg_top_subfield_real : ¬ Field.FG (⊤ : Subfield ℝ) := by
  intro h
  have hcount : Countable (⊤ : Subfield ℝ) := countable_of_field_fg h
  have hsurj : Function.Surjective (Subtype.val : (⊤ : Subfield ℝ) → ℝ) :=
    fun x ↦ ⟨⟨x, trivial⟩, rfl⟩
  exact not_countable (α := ℝ) hsurj.countable

/-- Negative witness: `ℝ` itself is not a finitely generated field. -/
theorem Field.not_fg_real : ¬ Field.FG ℝ :=
  fun h ↦ not_countable (α := ℝ) (countable_of_field_fg h)

/-- Negative witness: `ℝ` is not essentially of finite type over `ℚ`. -/
theorem Algebra.not_essFiniteType_rat_real : ¬ Algebra.EssFiniteType ℚ ℝ :=
  fun h ↦ Field.not_fg_real ((Field.fg_iff_essFiniteType_rat ℝ).mpr h)

end SubextensionFiniteness

/-! ### 2. Trace fields of matrix groups -/

namespace Matrix.GeneralLinearGroup

section TraceField

variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]

/-- The trace field `ℚ(tr γ : γ ∈ Γ)` (over the prime subfield of `F`) of a subgroup
`Γ ≤ GL n F`. -/
noncomputable def traceField (Γ : Subgroup (GL n F)) : Subfield F :=
  Subfield.closure (Set.range fun γ : Γ ↦ Matrix.trace (γ.val : Matrix n n F))

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.traceField`. -/
lemma traceField_def (Γ : Subgroup (GL n F)) :
    traceField Γ =
      Subfield.closure (Set.range fun γ : Γ ↦ Matrix.trace (γ.val : Matrix n n F)) := rfl

/-- The trace of every element `γ ∈ Γ` lies in `traceField Γ`. -/
@[simp]
lemma trace_mem_traceField {Γ : Subgroup (GL n F)} {γ : GL n F} (hγ : γ ∈ Γ) :
    Matrix.trace (γ : Matrix n n F) ∈ traceField Γ :=
  Subfield.subset_closure ⟨⟨γ, hγ⟩, rfl⟩

/-- Monotonicity of `traceField` under subgroup inclusion. -/
theorem traceField_mono {Γ₁ Γ₂ : Subgroup (GL n F)} (h : Γ₁ ≤ Γ₂) :
    traceField Γ₁ ≤ traceField Γ₂ :=
  Subfield.closure_le.mpr (by rintro _ ⟨⟨γ, hγ⟩, rfl⟩; exact trace_mem_traceField (h hγ))

private lemma trace_conj_gl (h g : GL n F) :
    Matrix.trace ((h * g * h⁻¹ : GL n F) : Matrix n n F) = Matrix.trace (g : Matrix n n F) := by
  simp only [Units.val_mul]
  rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- Conjugation in `GL n F` preserves `traceField`. -/
@[simp]
theorem traceField_conj (Γ : Subgroup (GL n F)) (h : GL n F) :
    traceField (Γ.map (↑(MulAut.conj h) : GL n F →* GL n F)) = traceField Γ := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)
  · rintro _ ⟨⟨_, g, hg, rfl⟩, rfl⟩
    change Matrix.trace ((h * g * h⁻¹ : GL n F) : Matrix n n F) ∈ traceField Γ
    rw [trace_conj_gl]
    exact trace_mem_traceField hg
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    dsimp only
    rw [← trace_conj_gl h g]
    exact trace_mem_traceField (show h * g * h⁻¹ ∈ Γ.map (↑(MulAut.conj h) : GL n F →* GL n F)
      from ⟨g, hg, rfl⟩)

/-- The trivial subgroup of `GL n F` has trace field equal to the prime subfield `⊥`. -/
@[simp]
theorem traceField_bot : traceField (⊥ : Subgroup (GL n F)) = ⊥ := by
  refine le_antisymm (Subfield.closure_le.mpr ?_) bot_le
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  rcases Subgroup.mem_bot.mp hγ with rfl
  simp only [Units.val_one, Matrix.trace_one]
  exact natCast_mem (⊥ : Subfield F) (Fintype.card n)

/-- The trace field of any finitely generated subgroup `Γ ≤ GL n F` is a finitely generated
field (`Field.FG`). -/
theorem field_fg_traceField_of_fg (Γ : Subgroup (GL n F)) [Group.FG Γ] :
    Field.FG (traceField Γ) := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp ((Group.fg_iff_subgroup_fg Γ).mp ‹Group.FG Γ›)
  let E : Finset F :=
    S.biUnion fun γ ↦ Finset.univ.biUnion fun p : n × n ↦
      {(γ : Matrix n n F) p.1 p.2, ((γ⁻¹ : GL n F) : Matrix n n F) p.1 p.2}
  let K₀ : Subfield F := Subfield.closure (E : Set F)
  let H : Subgroup (GL n F) :=
    { carrier := { g : GL n F |
        (∀ i j, (g : Matrix n n F) i j ∈ K₀) ∧
          (∀ i j, ((g⁻¹ : GL n F) : Matrix n n F) i j ∈ K₀) }
      one_mem' := by
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
        · by_cases hij : i = j <;> simp [hij, K₀.zero_mem, K₀.one_mem]
        · rw [inv_one]
          by_cases hij : i = j <;> simp [hij, K₀.zero_mem, K₀.one_mem]
      mul_mem' := by
        intro a b ha hb
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
        · rw [Units.val_mul, Matrix.mul_apply]
          exact sum_mem fun k _ ↦ K₀.mul_mem (ha.1 i k) (hb.1 k j)
        · have hinv : (((a * b)⁻¹ : GL n F) : Matrix n n F) =
              ((b⁻¹ : GL n F) : Matrix n n F) * ((a⁻¹ : GL n F) : Matrix n n F) := by
            simp
          rw [hinv, Matrix.mul_apply]
          exact sum_mem fun k _ ↦ K₀.mul_mem (hb.2 i k) (ha.2 k j)
      inv_mem' := fun hg ↦ ⟨hg.2, by simpa using hg.1⟩ }
  have hS_le : (S : Set (GL n F)) ⊆ H := fun γ hγ ↦ by
    refine ⟨fun i j ↦ Subfield.subset_closure ?_, fun i j ↦ Subfield.subset_closure ?_⟩
    · simp only [Finset.mem_coe, E, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.exists]
      exact ⟨γ, hγ, i, j, Or.inl rfl⟩
    · simp only [Finset.mem_coe, E, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.exists]
      exact ⟨γ, hγ, i, j, Or.inr rfl⟩
  have hΓ_le : Γ ≤ H := by
    rw [← hS, Subgroup.closure_le]
    exact hS_le
  have htr_le : traceField Γ ≤ K₀ := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨⟨γ, hγ⟩, rfl⟩
    simp only [Matrix.trace, Matrix.diag]
    exact sum_mem fun i _ ↦ (hΓ_le hγ).1 i i
  have hK₀_fg : Field.FG K₀ := field_fg_closure_finset E
  exact Field.fg_of_le_subfield htr_le

/-- Over a field of characteristic zero, the trace field of any finitely generated subgroup
`Γ ≤ GL n F` is essentially of finite type over `ℚ`. -/
theorem essFiniteType_rat_traceField_of_fg [CharZero F] (Γ : Subgroup (GL n F)) [Group.FG Γ] :
    Algebra.EssFiniteType ℚ (traceField Γ) := by
  have hfg := field_fg_traceField_of_fg Γ
  exact (Field.fg_iff_essFiniteType_rat (traceField Γ)).mp hfg

end TraceField

section TraceFieldWitnesses

private lemma mem_bot_subfield_real_iff {x : ℝ} :
    x ∈ (⊥ : Subfield ℝ) ↔ ∃ q : ℚ, (q : ℝ) = x := by
  constructor
  · intro hx
    exact (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) hx
  · rintro ⟨q, rfl⟩
    exact SubfieldClass.ratCast_mem (⊥ : Subfield ℝ) q

private noncomputable def sqrtTwoWitnessMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => Real.sqrt 2
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 0

private lemma det_sqrtTwoWitnessMat_ne_zero : sqrtTwoWitnessMat.det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [sqrtTwoWitnessMat]

private noncomputable def sqrtTwoWitnessGL : GL (Fin 2) ℝ :=
  mkOfDetNeZero sqrtTwoWitnessMat det_sqrtTwoWitnessMat_ne_zero

/-- Positive witness: there exists a finitely generated subgroup of `GL (Fin 2) ℝ` whose trace
field is finitely generated and strictly larger than `⊥`. -/
theorem exists_fg_traceField_ne_bot :
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), Group.FG Γ ∧ Field.FG (traceField Γ) ∧ traceField Γ ≠ ⊥ := by
  let Γ := Subgroup.zpowers sqrtTwoWitnessGL
  have hfg_grp : Group.FG Γ := by
    rw [show Γ = Subgroup.closure {sqrtTwoWitnessGL} from Subgroup.zpowers_eq_closure _]
    infer_instance
  refine ⟨Γ, hfg_grp, field_fg_traceField_of_fg Γ, fun hbot ↦ ?_⟩
  have hmem : Matrix.trace (sqrtTwoWitnessGL : Matrix (Fin 2) (Fin 2) ℝ) ∈ traceField Γ :=
    trace_mem_traceField (Subgroup.mem_zpowers sqrtTwoWitnessGL)
  rw [hbot] at hmem
  have htr : Matrix.trace (sqrtTwoWitnessGL : Matrix (Fin 2) (Fin 2) ℝ) = Real.sqrt 2 := by
    rw [Matrix.trace_fin_two]
    simp [sqrtTwoWitnessGL, sqrtTwoWitnessMat]
  rw [htr] at hmem
  obtain ⟨q, hq⟩ := mem_bot_subfield_real_iff.mp hmem
  exact irrational_sqrt_two ⟨q, hq⟩

/-- The trace field of the full group `GL (Fin 2) ℝ` is `⊤ : Subfield ℝ`. -/
theorem traceField_top_gl_two_real : traceField (⊤ : Subgroup (GL (Fin 2) ℝ)) = ⊤ := by
  refine eq_top_iff.mpr fun r _ ↦ ?_
  by_cases hr : r = 1
  · subst hr
    exact (traceField (⊤ : Subgroup (GL (Fin 2) ℝ))).one_mem
  · let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => r - 1
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => 1
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simpa [M] using sub_ne_zero.mpr hr
    let g : GL (Fin 2) ℝ := mkOfDetNeZero M hdet
    have htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ) = r := by
      rw [Matrix.trace_fin_two]
      simp [g, M]
    exact htr ▸ trace_mem_traceField (Γ := (⊤ : Subgroup (GL (Fin 2) ℝ))) trivial

/-- Negative witness: `⊤ : Subgroup (GL (Fin 2) ℝ)` is not finitely generated, since its trace
field is `⊤ : Subfield ℝ` which is not finitely generated. -/
theorem not_group_fg_top_gl_two_real : ¬ Group.FG (⊤ : Subgroup (GL (Fin 2) ℝ)) := by
  intro h
  have hfg : Field.FG (traceField (⊤ : Subgroup (GL (Fin 2) ℝ))) :=
    field_fg_traceField_of_fg (⊤ : Subgroup (GL (Fin 2) ℝ))
  rw [traceField_top_gl_two_real] at hfg
  exact Field.not_fg_top_subfield_real hfg

end TraceFieldWitnesses

end Matrix.GeneralLinearGroup

/-! ### 3. Algebraic extensions of bounded degree -/

namespace Algebra

section HasDegreeLe

open Polynomial

/-- A field extension `L / K` has degree bounded by `n` (`Algebra.HasDegreeLe K L n`) if `L / K`
is algebraic and every element `α : L` has minimal polynomial over `K` of degree at most `n`. -/
def HasDegreeLe (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) : Prop :=
  Algebra.IsAlgebraic K L ∧ ∀ α : L, (minpoly K α).natDegree ≤ n

/-- Definitional unfolding of `Algebra.HasDegreeLe`. -/
lemma hasDegreeLe_def (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    HasDegreeLe K L n = (Algebra.IsAlgebraic K L ∧ ∀ α : L, (minpoly K α).natDegree ≤ n) := rfl

/-- Characterization of `Algebra.HasDegreeLe`. -/
@[simp, grind =]
lemma hasDegreeLe_iff (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    HasDegreeLe K L n ↔ Algebra.IsAlgebraic K L ∧ ∀ α : L, (minpoly K α).natDegree ≤ n :=
  Iff.rfl

/-- An extension `L / K` has degree bounded by `n` if and only if every `α : L` is a root of
some nonzero polynomial over `K` of degree at most `n`. -/
theorem hasDegreeLe_iff_forall_exists_aeval_eq_zero (K L : Type*) [Field K] [Field L]
    [Algebra K L] (n : ℕ) :
    HasDegreeLe K L n ↔
      ∀ α : L, ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ Polynomial.aeval α p = 0 := by
  constructor
  · intro h α
    have hint : IsIntegral K α := (h.1.isAlgebraic α).isIntegral
    exact ⟨minpoly K α, minpoly.ne_zero hint, h.2 α, minpoly.aeval K α⟩
  · intro h
    refine ⟨⟨fun α ↦ ?_⟩, fun α ↦ ?_⟩
    · obtain ⟨p, hp0, -, hpa⟩ := h α
      exact ⟨p, hp0, hpa⟩
    · obtain ⟨p, hp0, hpdeg, hpa⟩ := h α
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K α hpa) hp0).trans hpdeg

/-- Every extension satisfying `Algebra.HasDegreeLe K L n` is algebraic. -/
theorem HasDegreeLe.isAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (h : HasDegreeLe K L n) : Algebra.IsAlgebraic K L := h.1

/-- Every element in an extension satisfying `Algebra.HasDegreeLe K L n` has minimal polynomial
of degree at most `n`. -/
theorem HasDegreeLe.natDegree_minpoly_le {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (h : HasDegreeLe K L n) (α : L) : (minpoly K α).natDegree ≤ n := h.2 α

/-- Every simple subextension `K⟮α⟯` in an extension satisfying `Algebra.HasDegreeLe K L n` has
degree at most `n`. -/
theorem HasDegreeLe.finrank_adjoin_simple_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (h : HasDegreeLe K L n) (α : L) : Module.finrank K K⟮α⟯ ≤ n := by
  have hint : IsIntegral K α := (h.1.isAlgebraic α).isIntegral
  rw [IntermediateField.adjoin.finrank hint]
  exact h.2 α

/-- Monotonicity of `Algebra.HasDegreeLe` in the degree bound. -/
theorem HasDegreeLe.mono {K L : Type*} [Field K] [Field L] [Algebra K L] {m n : ℕ}
    (hmn : m ≤ n) (h : HasDegreeLe K L m) : HasDegreeLe K L n :=
  ⟨h.1, fun α ↦ (h.2 α).trans hmn⟩

/-- No field extension satisfies `Algebra.HasDegreeLe K L 0`. -/
theorem not_hasDegreeLe_zero (K L : Type*) [Field K] [Field L] [Algebra K L] :
    ¬ HasDegreeLe K L 0 := by
  intro h
  have hdeg : (minpoly K (0 : L)).natDegree ≤ 0 := h.2 0
  rw [minpoly.zero, Polynomial.natDegree_X] at hdeg
  omega

/-- An extension satisfies `Algebra.HasDegreeLe K L 1` if and only if `algebraMap K L` is
surjective. -/
theorem hasDegreeLe_one_iff (K L : Type*) [Field K] [Field L] [Algebra K L] :
    HasDegreeLe K L 1 ↔ Function.Surjective (algebraMap K L) := by
  constructor
  · intro h α
    have hint : IsIntegral K α := (h.1.isAlgebraic α).isIntegral
    have hpos : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hint
    have heq : (minpoly K α).natDegree = 1 := Nat.le_antisymm (h.2 α) hpos
    exact minpoly.natDegree_eq_one_iff.mp heq
  · intro hsurj
    refine (hasDegreeLe_iff_forall_exists_aeval_eq_zero K L 1).mpr fun α ↦ ?_
    obtain ⟨c, rfl⟩ := hsurj α
    exact ⟨X - C c, Polynomial.X_sub_C_ne_zero c, (Polynomial.natDegree_X_sub_C c).le, by simp⟩

/-- Every field has degree at most `1` over itself. -/
theorem hasDegreeLe_self (K : Type*) [Field K] : HasDegreeLe K K 1 :=
  (hasDegreeLe_one_iff K K).mpr Function.surjective_id

/-- Any finite extension `L / K` satisfies `Algebra.HasDegreeLe K L n` whenever
`Module.finrank K L ≤ n`. -/
theorem HasDegreeLe.of_finrank_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {n : ℕ} (hn : Module.finrank K L ≤ n) : HasDegreeLe K L n :=
  ⟨Algebra.IsAlgebraic.of_finite K L, fun α ↦ (minpoly.natDegree_le α).trans hn⟩

/-- Any finite extension `L / K` satisfies `Algebra.HasDegreeLe K L (Module.finrank K L)`. -/
theorem hasDegreeLe_finrank (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : HasDegreeLe K L (Module.finrank K L) :=
  HasDegreeLe.of_finrank_le le_rfl

/-- `Algebra.HasDegreeLe` descends to subextensions in a tower `K → E → L`. -/
theorem HasDegreeLe.of_isScalarTower_left (K E L : Type*) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L] {n : ℕ}
    (h : HasDegreeLe K L n) : HasDegreeLe K E n := by
  refine ⟨⟨fun α ↦ ?_⟩, fun α ↦ ?_⟩
  · have halg : IsAlgebraic K (algebraMap E L α) := h.1.isAlgebraic _
    rwa [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K E L)
      (FaithfulSMul.algebraMap_injective E L)]
  · rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom K E L)
      (FaithfulSMul.algebraMap_injective E L)]
    exact h.2 _

/-- `Algebra.HasDegreeLe` persists under scalar extension to the top of a tower `K → E → L`. -/
theorem HasDegreeLe.tower_top (K E L : Type*) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L] {n : ℕ}
    (h : HasDegreeLe K L n) : HasDegreeLe E L n := by
  have halgKL : Algebra.IsAlgebraic K L := h.1
  refine ⟨Algebra.IsAlgebraic.tower_top (K := K) E, fun α ↦ ?_⟩
  have hintK : IsIntegral K α := (halgKL.isAlgebraic α).isIntegral
  have hdvd : minpoly E α ∣ (minpoly K α).map (algebraMap K E) :=
    minpoly.dvd_map_of_isScalarTower K E α
  have hne : (minpoly K α).map (algebraMap K E) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hintK)
  have hle : (minpoly E α).natDegree ≤ ((minpoly K α).map (algebraMap K E)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne
  rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective K E)] at hle
  exact hle.trans (h.2 α)

private lemma hasDegreeLe_of_algEquiv {K A B : Type*} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B] (f : A ≃ₐ[K] B) {n : ℕ} (hA : HasDegreeLe K A n) :
    HasDegreeLe K B n := by
  refine ⟨⟨fun b ↦ ?_⟩, fun β ↦ ?_⟩
  · rw [← f.apply_symm_apply b]
    exact (hA.1.isAlgebraic (f.symm b)).algHom f.toAlgHom
  · have heq : β = f (f.symm β) := (f.apply_symm_apply β).symm
    rw [heq, minpoly.algEquiv_eq]
    exact hA.2 (f.symm β)

/-- `Algebra.HasDegreeLe` is invariant under `K`-algebra isomorphism. -/
theorem hasDegreeLe_iff_of_algEquiv {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] (e : L₁ ≃ₐ[K] L₂) (n : ℕ) :
    HasDegreeLe K L₁ n ↔ HasDegreeLe K L₂ n :=
  ⟨hasDegreeLe_of_algEquiv e, hasDegreeLe_of_algEquiv e.symm⟩

end HasDegreeLe

section HasDegreeLeWitnesses

private lemma irreducible_X_pow_sub_two_int {n : ℕ} (hn : 0 < n) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (2 : ℤ)) := by
  let f : Polynomial ℤ := Polynomial.X ^ n - Polynomial.C 2
  have hmon : f.Monic := Polynomial.monic_X_pow_sub_C 2 hn.ne'
  have hdeg_eq : f.natDegree = n := by
    dsimp only [f]
    exact Polynomial.natDegree_X_pow_sub_C (2 : ℤ)
  have hP : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_two
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmon.isPrimitive
  · rw [hmon.leadingCoeff]
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    omega
  · intro k hk
    have hk' : k < n := by
      rw [← hdeg_eq, ← Nat.cast_lt (α := WithBot ℕ), ← Polynomial.degree_eq_natDegree hmon.ne_zero]
      exact hk
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk'.ne)]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, zero_sub, Ideal.mem_span_singleton, dvd_neg, dvd_refl]
    · simp [hk0]
  · rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_eq]
    exact_mod_cast hn
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne), zero_sub]
    omega

private lemma irreducible_X_pow_sub_two_rat {n : ℕ} (hn : 0 < n) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (2 : ℚ)) := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hmap : (Polynomial.X ^ n - Polynomial.C (2 : ℤ)).map (algebraMap ℤ ℚ) =
      Polynomial.X ^ n - Polynomial.C (2 : ℚ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  rw [← hmap]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    (Polynomial.monic_X_pow_sub_C (2 : ℤ) hn.ne')).mp (irreducible_X_pow_sub_two_int hn)

private lemma minpoly_sqrt_two_rat :
    minpoly ℚ (Real.sqrt 2) = Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) := by
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) :=
    irreducible_X_pow_sub_two_rat (by norm_num)
  have hroot : Polynomial.aeval (Real.sqrt 2) (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0 := by
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot
    (Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide))).symm

/-- Positive witness: `ℚ⟮Real.sqrt 2⟯ / ℚ` satisfies `Algebra.HasDegreeLe ℚ _ 2`. -/
theorem hasDegreeLe_sqrt_two_rat : HasDegreeLe ℚ ℚ⟮Real.sqrt 2⟯ 2 := by
  have hint : IsIntegral ℚ (Real.sqrt 2) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ),
      Polynomial.monic_X_pow_sub_C (2 : ℚ) (by decide),
      by simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩
  have hfin : FiniteDimensional ℚ ℚ⟮Real.sqrt 2⟯ := IntermediateField.adjoin.finiteDimensional hint
  refine HasDegreeLe.of_finrank_le ?_
  rw [IntermediateField.adjoin.finrank hint, minpoly_sqrt_two_rat, Polynomial.natDegree_X_pow_sub_C]

/-- Positive witness: `ℂ / ℝ` satisfies `Algebra.HasDegreeLe ℝ ℂ 2`. -/
theorem hasDegreeLe_complex_real : HasDegreeLe ℝ ℂ 2 :=
  HasDegreeLe.of_finrank_le Complex.finrank_real_complex.le

/-- Negative witness: `ℚ⟮Real.sqrt 2⟯ / ℚ` does not satisfy `Algebra.HasDegreeLe` with
bound `1`. -/
theorem not_hasDegreeLe_one_sqrt_two_rat : ¬ HasDegreeLe ℚ ℚ⟮Real.sqrt 2⟯ 1 := by
  intro h
  have hmem : Real.sqrt 2 ∈ ℚ⟮Real.sqrt 2⟯ := IntermediateField.mem_adjoin_simple_self ℚ _
  have hdeg := h.2 ⟨Real.sqrt 2, hmem⟩
  have hmin : minpoly ℚ (⟨Real.sqrt 2, hmem⟩ : ℚ⟮Real.sqrt 2⟯) = minpoly ℚ (Real.sqrt 2) :=
    (minpoly.algHom_eq (ℚ⟮Real.sqrt 2⟯).val Subtype.val_injective ⟨Real.sqrt 2, hmem⟩).symm
  rw [hmin, minpoly_sqrt_two_rat, Polynomial.natDegree_X_pow_sub_C] at hdeg
  omega

/-- Negative witness: `ℝ / ℚ` does not satisfy `Algebra.HasDegreeLe ℚ ℝ n` for any `n : ℕ`. -/
theorem not_hasDegreeLe_rat_real (n : ℕ) : ¬ HasDegreeLe ℚ ℝ n := by
  intro h
  have hpos : 0 < n + 1 := Nat.succ_pos n
  have hirr : Irreducible (Polynomial.X ^ (n + 1) - Polynomial.C (2 : ℚ)) :=
    irreducible_X_pow_sub_two_rat hpos
  have hroot : ∃ α : ℝ, α ^ (n + 1) = 2 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (n + 1)) (Set.Icc 0 2) :=
      (continuous_pow (n + 1)).continuousOn
    have h0 : (0 : ℝ) ^ (n + 1) ≤ 2 := by
      rw [zero_pow hpos.ne']
      norm_num
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n + 1))
    obtain ⟨α, -, hα⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hcont ⟨h0, h2⟩
    exact ⟨α, hα⟩
  obtain ⟨α, hα⟩ := hroot
  have haeval : Polynomial.aeval α (Polynomial.X ^ (n + 1) - Polynomial.C (2 : ℚ)) = 0 := by
    simp [hα]
  have hmin : minpoly ℚ α = Polynomial.X ^ (n + 1) - Polynomial.C (2 : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval
      (Polynomial.monic_X_pow_sub_C (2 : ℚ) hpos.ne')).symm
  have hdeg := h.2 α
  rw [hmin, Polynomial.natDegree_X_pow_sub_C] at hdeg
  omega

end HasDegreeLeWitnesses

end Algebra

/-! ### 4. Real radical power membership -/

namespace Real

/-- If `K : Subfield ℝ`, `α : ℝ`, `0 < m`, `α ^ m ∈ K`, and `Module.finrank K K⟮α⟯ = n`, then
`α ^ n ∈ K`. -/
theorem pow_mem_of_finrank_adjoin_eq {K : Subfield ℝ} {α : ℝ} {m n : ℕ}
    (hm : 0 < m) (hpow : α ^ m ∈ K) (hdeg : Module.finrank K K⟮α⟯ = n) :
    α ^ n ∈ K := by
  let c : K := ⟨α ^ m, hpow⟩
  let f : Polynomial K := Polynomial.X ^ m - Polynomial.C c
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C c hm.ne'
  have hf_root : Polynomial.aeval α f = 0 := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
    rfl
  have hα_int : IsIntegral K α := ⟨f, hf_mon, hf_root⟩
  have hmin_dvd : minpoly K α ∣ f := minpoly.dvd K α hf_root
  have hmin_deg : (minpoly K α).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank hα_int, hdeg]
  let φ : K →+* ℂ := (algebraMap ℝ ℂ).comp K.subtype
  let P : Polynomial ℂ := (minpoly K α).map φ
  have hP_mon : P.Monic := (minpoly.monic hα_int).map φ
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hP_deg : P.natDegree = n := by
    rw [← hmin_deg]
    exact (minpoly.monic hα_int).natDegree_map φ
  have hcard : P.roots.card = n := by
    rw [← hP_deg, hP_splits.natDegree_eq_card_roots]
  have hnorm_root : ∀ z ∈ P.roots, ‖z‖ = |α| := by
    intro z hz
    have hP0 : P ≠ 0 := hP_mon.ne_zero
    have hz_eval : P.eval z = 0 := (Polynomial.mem_roots hP0).mp hz
    have hdvdC : P ∣ f.map φ := Polynomial.map_dvd φ hmin_dvd
    have hfC_eval : (f.map φ).eval z = 0 :=
      (Polynomial.dvd_iff_isRoot.mp (dvd_trans (Polynomial.dvd_iff_isRoot.mpr hz_eval) hdvdC))
    have hzm : z ^ m = ((α : ℂ) ^ m) := by
      have hfmap : f.map φ = Polynomial.X ^ m - Polynomial.C (((α : ℂ) ^ m)) := by
        simp [f, φ, c]
      rw [hfmap, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hfC_eval
      exact hfC_eval
    have hnorm_pow : ‖z‖ ^ m = |α| ^ m := by
      calc ‖z‖ ^ m = ‖z ^ m‖ := (norm_pow z m).symm
        _ = ‖(α : ℂ) ^ m‖ := by rw [hzm]
        _ = ‖(α : ℂ)‖ ^ m := norm_pow (α : ℂ) m
        _ = |α| ^ m := by rw [Complex.norm_real, Real.norm_eq_abs]
    exact (pow_left_inj₀ (norm_nonneg z) (abs_nonneg α) hm.ne').mp hnorm_pow
  have hcoeff0 : P.coeff 0 = (-1) ^ P.natDegree * P.roots.prod :=
    hP_splits.coeff_zero_eq_prod_roots_of_monic hP_mon
  have hnorm_coeff0 : ‖P.coeff 0‖ = |α ^ n| := by
    rw [hcoeff0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Multiset.norm_prod]
    have hmap_norm : P.roots.map (‖·‖ : ℂ → ℝ) = Multiset.replicate n |α| := by
      refine Multiset.eq_replicate.mpr ⟨by simp [hcard], fun r hr ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
      exact hnorm_root z hz
    rw [hmap_norm, Multiset.prod_replicate, ← abs_pow]
  have hcoeff0_real : P.coeff 0 = (((((minpoly K α).coeff 0 : K) : ℝ)) : ℂ) := by
    simp [P, φ]
  have habs_eq : |α ^ n| = |(((minpoly K α).coeff 0 : K) : ℝ)| := by
    have h1 := hnorm_coeff0
    rw [hcoeff0_real, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.symm
  rcases abs_eq_abs.mp habs_eq with hpos | hneg
  · exact hpos ▸ ((minpoly K α).coeff 0).property
  · exact hneg ▸ K.neg_mem ((minpoly K α).coeff 0).property

private noncomputable def botSubfieldRealEquivRat : ℚ ≃+* (⊥ : Subfield ℝ) :=
  RingEquiv.ofBijective (algebraMap ℚ (⊥ : Subfield ℝ))
    ⟨(algebraMap ℚ (⊥ : Subfield ℝ)).injective, fun x ↦ by
      obtain ⟨q, hq⟩ := (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) x.property
      exact ⟨q, Subtype.ext hq⟩⟩

/-- Positive witness: `√2` satisfies `(√2) ^ 4 ∈ (⊥ : Subfield ℝ)` and
`Module.finrank (⊥ : Subfield ℝ) (⊥ : Subfield ℝ)⟮√2⟯ = 2`, hence `(√2) ^ 2 ∈ (⊥ : Subfield ℝ)`. -/
theorem sq_mem_of_finrank_adjoin_sqrt_two :
    (Real.sqrt 2) ^ 2 ∈ (⊥ : Subfield ℝ) := by
  have h4 : (Real.sqrt 2) ^ 4 ∈ (⊥ : Subfield ℝ) := by
    have hpow : (Real.sqrt 2) ^ 4 = ((4 : ℕ) : ℝ) := by
      calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = ((4 : ℕ) : ℝ) := by norm_num
    rw [hpow]
    exact natCast_mem (⊥ : Subfield ℝ) 4
  have hdeg : Module.finrank (⊥ : Subfield ℝ) ((⊥ : Subfield ℝ)⟮Real.sqrt 2⟯) = 2 := by
    have hirr_rat : Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) :=
      Algebra.irreducible_X_pow_sub_two_rat (by norm_num)
    have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : (⊥ : Subfield ℝ))) := by
      have hmap : Polynomial.mapEquiv botSubfieldRealEquivRat
          (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) =
          Polynomial.X ^ 2 - Polynomial.C (2 : (⊥ : Subfield ℝ)) := by
        simp [Polynomial.mapEquiv_apply]
      rw [← hmap]
      exact hirr_rat.map (Polynomial.mapEquiv botSubfieldRealEquivRat).toMulEquiv
    have hroot : Polynomial.aeval (Real.sqrt 2)
        (Polynomial.X ^ 2 - Polynomial.C (2 : (⊥ : Subfield ℝ))) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sub_self]
    have hpoly : minpoly (⊥ : Subfield ℝ) (Real.sqrt 2) =
        Polynomial.X ^ 2 - Polynomial.C (2 : (⊥ : Subfield ℝ)) :=
      (minpoly.eq_of_irreducible_of_monic hirr hroot
        (Polynomial.monic_X_pow_sub_C (2 : (⊥ : Subfield ℝ)) (by decide))).symm
    have hint : IsIntegral (⊥ : Subfield ℝ) (Real.sqrt 2) :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (2 : (⊥ : Subfield ℝ)),
        Polynomial.monic_X_pow_sub_C (2 : (⊥ : Subfield ℝ)) (by decide), hroot⟩
    rw [IntermediateField.adjoin.finrank hint, hpoly, Polynomial.natDegree_X_pow_sub_C]
  exact Real.pow_mem_of_finrank_adjoin_eq (by norm_num : 0 < 4) h4 hdeg

/-- Positive witness: `√(√2)` satisfies `(√(√2)) ^ 8 ∈ (⊥ : Subfield ℝ)` and has degree `4`
over `⊥ : Subfield ℝ`, hence `(√(√2)) ^ 4 ∈ (⊥ : Subfield ℝ)`. -/
theorem pow_four_mem_of_finrank_adjoin_fourth_root_two :
    (Real.sqrt (Real.sqrt 2)) ^ 4 ∈ (⊥ : Subfield ℝ) := by
  have h8 : (Real.sqrt (Real.sqrt 2)) ^ 8 ∈ (⊥ : Subfield ℝ) := by
    have hpow : (Real.sqrt (Real.sqrt 2)) ^ 8 = ((4 : ℕ) : ℝ) := by
      calc (Real.sqrt (Real.sqrt 2)) ^ 8
          = (((Real.sqrt (Real.sqrt 2)) ^ 2) ^ 2) ^ 2 := by ring
        _ = ((Real.sqrt 2) ^ 2) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg 2)]
        _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = ((4 : ℕ) : ℝ) := by norm_num
    rw [hpow]
    exact natCast_mem (⊥ : Subfield ℝ) 4
  have hdeg : Module.finrank (⊥ : Subfield ℝ)
      ((⊥ : Subfield ℝ)⟮Real.sqrt (Real.sqrt 2)⟯) = 4 := by
    have hirr_rat : Irreducible (Polynomial.X ^ 4 - Polynomial.C (2 : ℚ)) :=
      Algebra.irreducible_X_pow_sub_two_rat (by norm_num)
    have hirr : Irreducible (Polynomial.X ^ 4 - Polynomial.C (2 : (⊥ : Subfield ℝ))) := by
      have hmap : Polynomial.mapEquiv botSubfieldRealEquivRat
          (Polynomial.X ^ 4 - Polynomial.C (2 : ℚ)) =
          Polynomial.X ^ 4 - Polynomial.C (2 : (⊥ : Subfield ℝ)) := by
        simp [Polynomial.mapEquiv_apply]
      rw [← hmap]
      exact hirr_rat.map (Polynomial.mapEquiv botSubfieldRealEquivRat).toMulEquiv
    have hpow4 : (Real.sqrt (Real.sqrt 2)) ^ 4 = 2 := by
      calc (Real.sqrt (Real.sqrt 2)) ^ 4
          = ((Real.sqrt (Real.sqrt 2)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg 2)]
        _ = 2 := Real.sq_sqrt (by norm_num)
    have hroot : Polynomial.aeval (Real.sqrt (Real.sqrt 2))
        (Polynomial.X ^ 4 - Polynomial.C (2 : (⊥ : Subfield ℝ))) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat, hpow4,
        sub_self]
    have hpoly : minpoly (⊥ : Subfield ℝ) (Real.sqrt (Real.sqrt 2)) =
        Polynomial.X ^ 4 - Polynomial.C (2 : (⊥ : Subfield ℝ)) :=
      (minpoly.eq_of_irreducible_of_monic hirr hroot
        (Polynomial.monic_X_pow_sub_C (2 : (⊥ : Subfield ℝ)) (by decide))).symm
    have hint : IsIntegral (⊥ : Subfield ℝ) (Real.sqrt (Real.sqrt 2)) :=
      ⟨Polynomial.X ^ 4 - Polynomial.C (2 : (⊥ : Subfield ℝ)),
        Polynomial.monic_X_pow_sub_C (2 : (⊥ : Subfield ℝ)) (by decide), hroot⟩
    rw [IntermediateField.adjoin.finrank hint, hpoly, Polynomial.natDegree_X_pow_sub_C]
  exact Real.pow_mem_of_finrank_adjoin_eq (by norm_num : 0 < 8) h8 hdeg

/-- Sharpness witness for `0 < m`: without `0 < m`, `α ^ 0 = 1 ∈ K` always holds, so for
`K = ⊥`, `t = 2`, `m = 0`, and `α = 1 + √2 ∈ ℝˣ`, we have `α ^ 0 ∈ ⊥` and `[⊥(α) : ⊥] = 2`,
yet `α ^ 2 = 3 + 2√2 ∉ ⊥`. -/
theorem not_pow_mem_of_finrank_adjoin_eq_untyped_zero :
    ¬ ∀ (K : Subfield ℝ) (t m : ℕ) (α : ℝˣ),
      (α : ℝ) ^ m ∈ K → Module.finrank K K⟮(α : ℝ)⟯ = t → (α : ℝ) ^ t ∈ K := by
  intro h
  have hne : (1 + Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  let α : ℝˣ := Units.mk0 (1 + Real.sqrt 2) hne
  have hpow0 : (α : ℝ) ^ 0 ∈ (⊥ : Subfield ℝ) := by
    simp
  have hdeg : Module.finrank (⊥ : Subfield ℝ) ((⊥ : Subfield ℝ)⟮(α : ℝ)⟯) = 2 := by
    let p : Polynomial (⊥ : Subfield ℝ) :=
      Polynomial.X ^ 2 - Polynomial.C (2 : (⊥ : Subfield ℝ)) * Polynomial.X -
        Polynomial.C (1 : (⊥ : Subfield ℝ))
    have hmon : p.Monic := by
      dsimp only [p]
      monicity!
    have hroot : Polynomial.aeval (α : ℝ) p = 0 := by
      simp only [p, α, Units.val_mk0, map_sub, map_pow, map_mul, Polynomial.aeval_X,
        map_ofNat, map_one]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith [show (1 + Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 by ring]
    have hirr : Irreducible p := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
      · have hd : p.natDegree = 2 := by
          dsimp only [p]
          compute_degree!
        simp [hd]
      · have hr' : (r : ℝ) ^ 2 - 2 * (r : ℝ) - 1 = 0 := by
          rw [Polynomial.IsRoot.def] at hr
          dsimp only [p] at hr
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_C] at hr
          have hval := congrArg (Subtype.val : (⊥ : Subfield ℝ) → ℝ) hr
          push_cast at hval
          exact hval
        have hsq : ((r : ℝ) - 1) ^ 2 = 2 := by linarith
        have habs : |(r : ℝ) - 1| = Real.sqrt 2 := by
          rw [← Real.sqrt_sq_eq_abs, hsq]
        obtain ⟨q, hq⟩ := (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) r.property
        have hqr : (q : ℝ) = (r : ℝ) := by simpa using hq
        rcases abs_cases ((r : ℝ) - 1) with ⟨hval, _⟩ | ⟨hval, _⟩
        · exact irrational_sqrt_two ⟨q - 1, by push_cast; linarith⟩
        · exact irrational_sqrt_two ⟨-(q - 1), by push_cast; linarith⟩
    have hmin : minpoly (⊥ : Subfield ℝ) (α : ℝ) = p :=
      (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
    have hint : IsIntegral (⊥ : Subfield ℝ) (α : ℝ) := ⟨p, hmon, hroot⟩
    rw [IntermediateField.adjoin.finrank hint, hmin]
    dsimp only [p]
    compute_degree!
  have hmem2 := h (⊥ : Subfield ℝ) 2 0 α hpow0 hdeg
  have hsqrt : Real.sqrt 2 ∈ (⊥ : Subfield ℝ) := by
    have hcalc : Real.sqrt 2 = ((α : ℝ) ^ 2 - 3) / 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [α, Units.val_mk0]
      linarith [show (1 + Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 by ring]
    rw [hcalc]
    exact (⊥ : Subfield ℝ).div_mem
      ((⊥ : Subfield ℝ).sub_mem hmem2 (natCast_mem (⊥ : Subfield ℝ) 3))
      (natCast_mem (⊥ : Subfield ℝ) 2)
  obtain ⟨q, hq⟩ := (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) hsqrt
  exact irrational_sqrt_two ⟨q, hq⟩

end Real
