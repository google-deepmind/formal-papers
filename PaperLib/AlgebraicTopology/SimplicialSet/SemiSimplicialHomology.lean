module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Semi-Simplicial Homology, Graded Chain Subcomplexes, and Triple Exactness

This module develops the homology of semi-simplicial sets (`Δ`-complexes) together with the general
relative homology and triple long exact sequence for graded subcomplexes of chain complexes of
modules over a unital ring `R`:

1. **Graded chain subcomplexes and relative homology (`ChainSubcomplex`)**:
   - `ChainSubcomplex C` is the complete lattice of graded `R`-submodules `A.level n ⊆ C.X n`
     closed under the differentials of `C : ChainComplex (ModuleCat.{w} R) ℕ`.
   - `ChainSubcomplex.toChainComplex` and `ChainSubcomplex.relChainComplex` construct the subcomplex
     and relative quotient chain complex `(A / B)_n`, yielding `ChainSubcomplex.relHomology` and
     functorial `ChainSubcomplex.relHomologyMap`.
   - `ChainSubcomplex.IsRelCycle` and `ChainSubcomplex.relHomologyClass` characterize zero classes
     (`relHomologyClass_eq_zero_iff`) and images of pair inclusions
     (`relHomologyClass_mem_range_map_iff`) explicitly at the chain level.
   - For nested subcomplexes `A ≤ B ≤ X`, `ChainSubcomplex.tripleShortComplex` and
     `ChainSubcomplex.tripleShortExact` realize `0 ⟶ B/A ⟶ X/A ⟶ X/B ⟶ 0`, giving exactness of
     the triple (`range_relHomologyMap_eq_ker_tripleConnecting`,
     `range_relHomologyMap_eq_ker_relHomologyMap`, `range_tripleConnecting_eq_ker_relHomologyMap`)
     and the explicit connecting formula `tripleConnecting_relHomologyClass` (Hatcher 2002,
     *Algebraic Topology*, p. 118).
2. **Semi-simplicial sets and their chain complexes (`SemiSimplicialSet`)**:
   - `SemiSimplicialSet` (`SemiSimplexCategoryᵒᵖ ⥤ Type u`), face maps `SemiSimplicialSet.face`,
     simplicial face identities `SemiSimplicialSet.face_face`, free `R`-chains
     `SemiSimplicialSet.Chain`, alternating-sign boundary `SemiSimplicialSet.boundary` with
     `boundary_comp_boundary`, `SemiSimplicialSet.chainComplex`, and `SemiSimplicialSet.homology`
     (Hatcher 2002, *Algebraic Topology*, p. 103).
   - `SemiSimplicialSet.Subcomplex` forms a complete lattice of face-closed simplex families,
     mapping via `Subcomplex.chainSubcomplex` into `ChainSubcomplex (chainComplex X R)`.
3. **Concrete nontrivial witness (`SemiSimplicialSet.twoEdgeCircle`)**:
   - A finite two-vertex, two-parallel-edge `Δ`-complex model of `S¹` together with its fundamental
     `1`-cycle `e₀ - e₁`, proving `Nontrivial (homology twoEdgeCircle R 1)` whenever `Nontrivial R`,
     plus a relative subcomplex witness.

All results are proved under standard Lean axioms.

## Main declarations

- `AlgebraicTopology.ChainSubcomplex`, `AlgebraicTopology.ChainSubcomplex.instCompleteLattice`,
  `AlgebraicTopology.ChainSubcomplex.toChainComplex`,
  `AlgebraicTopology.ChainSubcomplex.relChainComplex`,
  `AlgebraicTopology.ChainSubcomplex.relHomology`,
  `AlgebraicTopology.ChainSubcomplex.relHomologyMap`.
- `AlgebraicTopology.ChainSubcomplex.IsRelCycle`,
  `AlgebraicTopology.ChainSubcomplex.relHomologyClass`,
  `AlgebraicTopology.ChainSubcomplex.relHomologyClass_eq_zero_iff`,
  `AlgebraicTopology.ChainSubcomplex.relHomologyClass_mem_range_map_iff`.
- `AlgebraicTopology.ChainSubcomplex.tripleShortComplex`,
  `AlgebraicTopology.ChainSubcomplex.tripleShortExact`,
  `AlgebraicTopology.ChainSubcomplex.tripleConnecting`,
  `AlgebraicTopology.ChainSubcomplex.tripleConnecting_relHomologyClass`,
  `AlgebraicTopology.ChainSubcomplex.range_relHomologyMap_eq_ker_tripleConnecting`,
  `AlgebraicTopology.ChainSubcomplex.range_relHomologyMap_eq_ker_relHomologyMap`,
  `AlgebraicTopology.ChainSubcomplex.range_tripleConnecting_eq_ker_relHomologyMap`.
- `AlgebraicTopology.SemiSimplicialSet`, `AlgebraicTopology.SemiSimplicialSet.face`,
  `AlgebraicTopology.SemiSimplicialSet.face_face`, `AlgebraicTopology.SemiSimplicialSet.Chain`,
  `AlgebraicTopology.SemiSimplicialSet.boundary`,
  `AlgebraicTopology.SemiSimplicialSet.boundary_comp_boundary`,
  `AlgebraicTopology.SemiSimplicialSet.chainComplex`,
  `AlgebraicTopology.SemiSimplicialSet.homology`,
  `AlgebraicTopology.SemiSimplicialSet.Subcomplex`,
  `AlgebraicTopology.SemiSimplicialSet.Subcomplex.chainSubcomplex`.
- `AlgebraicTopology.SemiSimplicialSet.twoEdgeCircle`,
  `AlgebraicTopology.SemiSimplicialSet.twoEdgeCircleFundamentalCycle`,
  `AlgebraicTopology.SemiSimplicialSet.homologyClass_twoEdgeCircleFundamentalCycle_ne_zero`,
  `AlgebraicTopology.SemiSimplicialSet.nontrivial_homology_one_twoEdgeCircle`.

## Literature

- A. Hatcher (2002), *Algebraic Topology*, Cambridge University Press, pp. 103, 118.

## References

* Tamal K. Dey, Tao Hou, Dmitriy Morozov, *Apex Representatives*, arXiv:2502.17704 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

open scoped Simplicial

universe w v u

namespace AlgebraicTopology

/-! ### 1. Graded Chain Subcomplexes, Relative Homology, and Triple Exactness -/

/-- A graded chain subcomplex of a chain complex `C : ChainComplex (ModuleCat.{w} R) ℕ`: a family
of `R`-submodules `level n ≤ C.X n` preserved by every differential `C.d (n + 1) n`. -/
structure ChainSubcomplex {R : Type v} [Ring R] (C : ChainComplex (ModuleCat.{w} R) ℕ) :
    Type w where
  /-- The degree-`n` submodule `A_n ⊆ C_n`. -/
  level : ∀ n : ℕ, Submodule R (C.X n)
  /-- Closure under differentials `C.d (n + 1) n`. -/
  d_mem : ∀ (n : ℕ) {x : C.X (n + 1)}, x ∈ level (n + 1) → (C.d (n + 1) n).hom x ∈ level n

namespace ChainSubcomplex

section Lattice

variable {R : Type v} [Ring R] {C : ChainComplex (ModuleCat.{w} R) ℕ}

/-- Extensionality for `ChainSubcomplex C` by degreewise equality of `level`. -/
@[ext]
theorem ext {A B : ChainSubcomplex C} (h : ∀ n, A.level n = B.level n) : A = B := by
  cases A
  cases B
  congr 1
  funext n
  exact h n

/-- Every differential `C.d p q` of a chain complex maps `A.level p` into `A.level q`. -/
theorem d_mem_any (A : ChainSubcomplex C) (p q : ℕ) {x : C.X p} (hx : x ∈ A.level p) :
    (C.d p q).hom x ∈ A.level q := by
  by_cases h : (ComplexShape.down ℕ).Rel p q
  · simp only [ComplexShape.down_Rel] at h
    subst h
    exact A.d_mem q hx
  · simp [C.shape p q h]

/-- `CompleteLattice` structure on graded chain subcomplexes of `C`. -/
instance instCompleteLattice : CompleteLattice (ChainSubcomplex C) where
  le A B := ∀ n, A.level n ≤ B.level n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  le_antisymm _ _ h₁ h₂ := ext fun n ↦ le_antisymm (h₁ n) (h₂ n)
  sup A B :=
    { level n := A.level n ⊔ B.level n
      d_mem n {x} hx := by
        rcases Submodule.mem_sup.1 hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        exact add_mem (Submodule.mem_sup_left (A.d_mem n ha))
          (Submodule.mem_sup_right (B.d_mem n hb)) }
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ n := sup_le (h₁ n) (h₂ n)
  inf A B :=
    { level n := A.level n ⊓ B.level n
      d_mem n {x} hx := ⟨A.d_mem n hx.1, B.d_mem n hx.2⟩ }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ n := le_inf (h₁ n) (h₂ n)
  top :=
    { level _ := ⊤
      d_mem _ {_} _ := Submodule.mem_top }
  le_top _ _ := le_top
  bot :=
    { level _ := ⊥
      d_mem n {x} hx := by
        rw [Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero] }
  bot_le _ _ := bot_le
  sSup S :=
    { level n := ⨆ A ∈ S, A.level n
      d_mem n {x} hx := by
        have hle : (⨆ A ∈ S, A.level (n + 1)).map (C.d (n + 1) n).hom ≤ ⨆ A ∈ S, A.level n := by
          simp only [Submodule.map_iSup, iSup_le_iff]
          intro A hA
          exact le_iSup₂_of_le A hA (fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ A.d_mem n hy)
        exact hle ⟨x, hx, rfl⟩ }
  isLUB_sSup S :=
    ⟨fun A hA n ↦ le_iSup_of_le A (le_iSup_of_le hA le_rfl),
      fun _ hU n ↦ iSup₂_le fun A hA ↦ hU hA n⟩
  sInf S :=
    { level n := ⨅ A ∈ S, A.level n
      d_mem n {x} hx := by
        simp only [Submodule.mem_iInf] at hx ⊢
        exact fun A hA ↦ A.d_mem n (hx A hA) }
  isGLB_sInf S :=
    ⟨fun A hA n ↦ iInf₂_le_of_le A hA le_rfl,
      fun _ hL n ↦ le_iInf₂ fun A hA ↦ hL hA n⟩

/-- Characterization of the partial order `A ≤ B` on chain subcomplexes. -/
theorem le_iff (A B : ChainSubcomplex C) : A ≤ B ↔ ∀ n, A.level n ≤ B.level n := Iff.rfl

/-- Degree-`n` level of the top subcomplex `⊤`. -/
@[simp]
theorem level_top (n : ℕ) : (⊤ : ChainSubcomplex C).level n = ⊤ := rfl

/-- Degree-`n` level of the bottom subcomplex `⊥`. -/
@[simp]
theorem level_bot (n : ℕ) : (⊥ : ChainSubcomplex C).level n = ⊥ := rfl

/-- Degree-`n` level of the infimum `A ⊓ B`. -/
@[simp]
theorem level_inf (A B : ChainSubcomplex C) (n : ℕ) :
    (A ⊓ B).level n = A.level n ⊓ B.level n := rfl

/-- Degree-`n` level of the supremum `A ⊔ B`. -/
@[simp]
theorem level_sup (A B : ChainSubcomplex C) (n : ℕ) :
    (A ⊔ B).level n = A.level n ⊔ B.level n := rfl

/-- Degree-`n` level of `sInf S`. -/
@[simp]
theorem level_sInf (S : Set (ChainSubcomplex C)) (n : ℕ) :
    (sInf S).level n = ⨅ A ∈ S, A.level n := rfl

/-- Degree-`n` level of `sSup S`. -/
@[simp]
theorem level_sSup (S : Set (ChainSubcomplex C)) (n : ℕ) :
    (sSup S).level n = ⨆ A ∈ S, A.level n := rfl

/-- Degree-`n` level of an indexed infimum `⨅ i, A i`. -/
@[simp]
theorem level_iInf {ι : Sort*} (A : ι → ChainSubcomplex C) (n : ℕ) :
    (⨅ i, A i).level n = ⨅ i, (A i).level n := by
  ext x
  simp [iInf]

/-- Degree-`n` level of an indexed supremum `⨆ i, A i`. -/
@[simp]
theorem level_iSup {ι : Sort*} (A : ι → ChainSubcomplex C) (n : ℕ) :
    (⨆ i, A i).level n = ⨆ i, (A i).level n := by
  rw [iSup, level_sSup, iSup_range]

end Lattice

section ComplexesAndHomology

variable {R : Type v} [Ring R] {C : ChainComplex (ModuleCat.{w} R) ℕ}

/-- The chain complex associated to a graded chain subcomplex `A : ChainSubcomplex C`. -/
@[expose, simps X]
def toChainComplex (A : ChainSubcomplex C) : ChainComplex (ModuleCat.{w} R) ℕ where
  X n := ModuleCat.of R (A.level n)
  d p q := ModuleCat.ofHom <|
    ((C.d p q).hom.comp (A.level p).subtype).codRestrict _ fun x ↦ A.d_mem_any p q x.property
  shape _ _ h := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext (by simp [C.shape _ _ h])
  d_comp_d' p q r _ _ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    change (C.d q r).hom ((C.d p q).hom x.val) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.d_comp_d]
    rfl

/-- Action of the differential on `toChainComplex A`. -/
@[simp]
theorem toChainComplex_d (A : ChainSubcomplex C) (p q : ℕ) (x : A.level p) :
    ((A.toChainComplex.d p q).hom x).val = (C.d p q).hom x.val := rfl

/-- Canonical monic chain inclusion `A.toChainComplex ⟶ C`. -/
@[expose, simps f]
def toChainComplexι (A : ChainSubcomplex C) : A.toChainComplex ⟶ C where
  f n := ModuleCat.ofHom (A.level n).subtype
  comm' _ _ _ := by ext; rfl

/-- The inclusion `A.toChainComplex ⟶ C` is a monomorphism. -/
instance instMonoToChainComplexι (A : ChainSubcomplex C) : Mono A.toChainComplexι :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    (ModuleCat.mono_iff_injective _).2 (A.level n).injective_subtype

/-- Relative quotient chain complex `A / B` for a pair `B ≤ A` of graded chain subcomplexes. -/
@[expose, simps X]
def relChainComplex (A B : ChainSubcomplex C) (_hBA : B ≤ A) :
    ChainComplex (ModuleCat.{w} R) ℕ where
  X n := ModuleCat.of R (↥(A.level n) ⧸ (B.level n).comap (A.level n).subtype)
  d p q := ModuleCat.ofHom <| Submodule.mapQ _ _
    (((C.d p q).hom.comp (A.level p).subtype).codRestrict _ fun x ↦ A.d_mem_any p q x.property)
    fun x hx ↦ B.d_mem_any p q hx
  shape _ _ h := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp [C.shape _ _ h]
  d_comp_d' p q r _ _ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).2 (by
      change (C.d q r).hom ((C.d p q).hom x) ∈ B.level r
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.d_comp_d]
      exact zero_mem _)

/-- Action of the differential on quotient representatives in `relChainComplex A B hBA`. -/
@[simp]
theorem relChainComplex_d_mk {A B : ChainSubcomplex C} (hBA : B ≤ A) (p q : ℕ)
    {x : C.X p} (hx : x ∈ A.level p) :
    ((relChainComplex A B hBA).d p q).hom (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨(C.d p q).hom x, A.d_mem_any p q hx⟩ := rfl

/-- Chain map `A₁ / B₁ ⟶ A₂ / B₂` induced by inclusions `A₁ ≤ A₂` and `B₁ ≤ B₂`. -/
@[expose, simps f]
def relChainMap {A₁ B₁ A₂ B₂ : ChainSubcomplex C} (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    relChainComplex A₁ B₁ h₁ ⟶ relChainComplex A₂ B₂ h₂ where
  f n := ModuleCat.ofHom <| Submodule.mapQ _ _ (Submodule.inclusion (hA n)) fun _ hx ↦ hB n hx
  comm' p q _ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl

/-- Action of `relChainMap` on quotient representatives. -/
@[simp]
theorem relChainMap_f_mk {A₁ B₁ A₂ B₂ : ChainSubcomplex C} (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (n : ℕ) {x : C.X n} (hx : x ∈ A₁.level n) :
    ((relChainMap h₁ h₂ hA hB).f n).hom (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨x, hA n hx⟩ := rfl

/-- Identity law for `relChainMap`. -/
@[simp]
theorem relChainMap_id {A B : ChainSubcomplex C} (hBA : B ≤ A) :
    relChainMap hBA hBA le_rfl le_rfl = 𝟙 (relChainComplex A B hBA) := by
  ext n z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- Composition law for `relChainMap`. -/
@[simp]
theorem relChainMap_comp {A₁ B₁ A₂ B₂ A₃ B₃ : ChainSubcomplex C}
    (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂) (h₃ : B₃ ≤ A₃)
    (hA₁₂ : A₁ ≤ A₂) (hB₁₂ : B₁ ≤ B₂) (hA₂₃ : A₂ ≤ A₃) (hB₂₃ : B₂ ≤ B₃) :
    relChainMap h₁ h₂ hA₁₂ hB₁₂ ≫ relChainMap h₂ h₃ hA₂₃ hB₂₃ =
      relChainMap h₁ h₃ (hA₁₂.trans hA₂₃) (hB₁₂.trans hB₂₃) := by
  ext n z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- Degree-`p` relative homology `H_p(A, B)` of a subcomplex pair `B ≤ A`. -/
abbrev relHomology (A B : ChainSubcomplex C) (hBA : B ≤ A) (p : ℕ) : ModuleCat.{w} R :=
  (relChainComplex A B hBA).homology p

/-- Definitional unfolding of `relHomology`. -/
theorem relHomology_def (A B : ChainSubcomplex C) (hBA : B ≤ A) (p : ℕ) :
    relHomology A B hBA p = (relChainComplex A B hBA).homology p := rfl

/-- Functorial map `H_p(A₁, B₁) ⟶ H_p(A₂, B₂)` induced by `A₁ ≤ A₂` and `B₁ ≤ B₂`. -/
def relHomologyMap {A₁ B₁ A₂ B₂ : ChainSubcomplex C} (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (p : ℕ) :
    relHomology A₁ B₁ h₁ p ⟶ relHomology A₂ B₂ h₂ p :=
  HomologicalComplex.homologyMap (relChainMap h₁ h₂ hA hB) p

/-- Definitional unfolding of `relHomologyMap`. -/
theorem relHomologyMap_def {A₁ B₁ A₂ B₂ : ChainSubcomplex C} (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (p : ℕ) :
    relHomologyMap h₁ h₂ hA hB p =
      HomologicalComplex.homologyMap (relChainMap h₁ h₂ hA hB) p := by
  rw [relHomologyMap]

/-- Identity law for `relHomologyMap`. -/
@[simp]
theorem relHomologyMap_id {A B : ChainSubcomplex C} (hBA : B ≤ A) (p : ℕ) :
    relHomologyMap hBA hBA le_rfl le_rfl p = 𝟙 (relHomology A B hBA p) := by
  rw [relHomologyMap_def, relChainMap_id, HomologicalComplex.homologyMap_id]

/-- Composition law for `relHomologyMap`. -/
@[simp]
theorem relHomologyMap_comp {A₁ B₁ A₂ B₂ A₃ B₃ : ChainSubcomplex C}
    (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂) (h₃ : B₃ ≤ A₃)
    (hA₁₂ : A₁ ≤ A₂) (hB₁₂ : B₁ ≤ B₂) (hA₂₃ : A₂ ≤ A₃) (hB₂₃ : B₂ ≤ B₃) (p : ℕ) :
    relHomologyMap h₁ h₂ hA₁₂ hB₁₂ p ≫ relHomologyMap h₂ h₃ hA₂₃ hB₂₃ p =
      relHomologyMap h₁ h₃ (hA₁₂.trans hA₂₃) (hB₁₂.trans hB₂₃) p := by
  rw [relHomologyMap_def, relHomologyMap_def, relHomologyMap_def,
    ← HomologicalComplex.homologyMap_comp, relChainMap_comp]

/-- Canonical chain isomorphism `A.toChainComplex ≅ relChainComplex A ⊥ bot_le`. -/
def toChainComplexIsoRelChainComplexBot (A : ChainSubcomplex C) :
    A.toChainComplex ≅ relChainComplex A ⊥ bot_le :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Submodule.quotEquivOfEqBot _ (by
      ext x
      simp only [Submodule.mem_comap, Submodule.coe_subtype, level_bot, Submodule.mem_bot,
        ZeroMemClass.coe_eq_zero])).symm.toModuleIso)
    fun p q _ ↦ by
      ext x
      rfl

/-- Canonical chain isomorphism `relChainComplex ⊤ ⊥ bot_le ≅ C`. -/
def relChainComplexTopBotIso (C : ChainComplex (ModuleCat.{w} R) ℕ) :
    relChainComplex (⊤ : ChainSubcomplex C) ⊥ bot_le ≅ C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ((Submodule.quotEquivOfEqBot _ (by
      ext x
      simp only [Submodule.mem_comap, Submodule.coe_subtype, level_bot, Submodule.mem_bot,
        ZeroMemClass.coe_eq_zero])).trans Submodule.topEquiv).toModuleIso)
    fun p q _ ↦ by
      ext z
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rfl

end ComplexesAndHomology

section RelCyclesAndClasses

variable {R : Type v} [Ring R] {C : ChainComplex (ModuleCat.{w} R) ℕ}

/-- A relative `p`-cycle for `(A, B)` is an element `z ∈ A.level p` whose differential maps into
`B.level q` for every `q : ℕ`. -/
def IsRelCycle (A B : ChainSubcomplex C) (p : ℕ) (z : C.X p) : Prop :=
  z ∈ A.level p ∧ ∀ q, (C.d p q).hom z ∈ B.level q

/-- Definitional characterization of `IsRelCycle`. -/
theorem isRelCycle_iff (A B : ChainSubcomplex C) (p : ℕ) (z : C.X p) :
    IsRelCycle A B p z ↔ z ∈ A.level p ∧ ∀ q, (C.d p q).hom z ∈ B.level q := by
  rw [IsRelCycle]

/-- Characterization of relative `(q + 1)`-cycles via the single outgoing differential
`q + 1 → q`. -/
theorem isRelCycle_iff_succ (A B : ChainSubcomplex C) (q : ℕ) (z : C.X (q + 1)) :
    IsRelCycle A B (q + 1) z ↔ z ∈ A.level (q + 1) ∧ (C.d (q + 1) q).hom z ∈ B.level q := by
  rw [isRelCycle_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2 q⟩, fun ⟨hzA, hdz⟩ ↦ ⟨hzA, fun r ↦ ?_⟩⟩
  by_cases hr : (ComplexShape.down ℕ).Rel (q + 1) r
  · simp only [ComplexShape.down_Rel] at hr
    obtain rfl : r = q := Nat.succ.inj hr
    exact hdz
  · simp [C.shape (q + 1) r hr]

/-- Every element of `A.level 0` is a relative `0`-cycle for `(A, B)`. -/
theorem isRelCycle_zero_iff (A B : ChainSubcomplex C) (z : C.X 0) :
    IsRelCycle A B 0 z ↔ z ∈ A.level 0 := by
  rw [isRelCycle_iff]
  refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun q ↦ ?_⟩⟩
  rw [C.shape 0 q (by simp)]
  simp

/-- Membership of a relative cycle in `A.level p`. -/
theorem IsRelCycle.mem {A B : ChainSubcomplex C} {p : ℕ} {z : C.X p}
    (hz : IsRelCycle A B p z) : z ∈ A.level p := hz.1

/-- Differential of a relative cycle lands in `B.level q`. -/
theorem IsRelCycle.d_mem {A B : ChainSubcomplex C} {p : ℕ} {z : C.X p}
    (hz : IsRelCycle A B p z) (q : ℕ) : (C.d p q).hom z ∈ B.level q := hz.2 q

/-- Zero is a relative cycle. -/
theorem IsRelCycle.zero (A B : ChainSubcomplex C) (p : ℕ) : IsRelCycle A B p 0 :=
  (isRelCycle_iff _ _ _ _).2 ⟨zero_mem _, fun q ↦ by simp⟩

/-- Sum of relative cycles is a relative cycle. -/
theorem IsRelCycle.add {A B : ChainSubcomplex C} {p : ℕ} {z₁ z₂ : C.X p}
    (h₁ : IsRelCycle A B p z₁) (h₂ : IsRelCycle A B p z₂) : IsRelCycle A B p (z₁ + z₂) :=
  (isRelCycle_iff _ _ _ _).2
    ⟨add_mem h₁.mem h₂.mem, fun q ↦ by rw [map_add]; exact add_mem (h₁.d_mem q) (h₂.d_mem q)⟩

/-- Negation of a relative cycle is a relative cycle. -/
theorem IsRelCycle.neg {A B : ChainSubcomplex C} {p : ℕ} {z : C.X p}
    (h : IsRelCycle A B p z) : IsRelCycle A B p (-z) :=
  (isRelCycle_iff _ _ _ _).2 ⟨neg_mem h.mem, fun q ↦ by rw [map_neg]; exact neg_mem (h.d_mem q)⟩

/-- Difference of relative cycles is a relative cycle. -/
theorem IsRelCycle.sub {A B : ChainSubcomplex C} {p : ℕ} {z₁ z₂ : C.X p}
    (h₁ : IsRelCycle A B p z₁) (h₂ : IsRelCycle A B p z₂) : IsRelCycle A B p (z₁ - z₂) :=
  (isRelCycle_iff _ _ _ _).2
    ⟨sub_mem h₁.mem h₂.mem, fun q ↦ by rw [map_sub]; exact sub_mem (h₁.d_mem q) (h₂.d_mem q)⟩

/-- Scalar multiple of a relative cycle is a relative cycle. -/
theorem IsRelCycle.smul {A B : ChainSubcomplex C} {p : ℕ} (r : R) {z : C.X p}
    (h : IsRelCycle A B p z) : IsRelCycle A B p (r • z) :=
  (isRelCycle_iff _ _ _ _).2 ⟨Submodule.smul_mem _ r h.mem,
    fun q ↦ by rw [map_smul]; exact Submodule.smul_mem _ r (h.d_mem q)⟩

/-- Relative homology class `[z] ∈ relHomology A B hBA p` represented by a relative `p`-cycle
`z`. -/
def relHomologyClass {A B : ChainSubcomplex C} (hBA : B ≤ A) {p : ℕ} {z : C.X p}
    (hz : IsRelCycle A B p z) : relHomology A B hBA p :=
  ((relChainComplex A B hBA).homologyπ p).hom
    ((relChainComplex A B hBA).moduleCatCyclesMk
      (Submodule.Quotient.mk ⟨z, hz.mem⟩) ((ComplexShape.down ℕ).next p) rfl
      (by rw [relChainComplex_d_mk]
          exact (Submodule.Quotient.mk_eq_zero _).2 (hz.d_mem _)))

/-- Definitional unfolding of `relHomologyClass`. -/
theorem relHomologyClass_def {A B : ChainSubcomplex C} (hBA : B ≤ A) {p : ℕ} {z : C.X p}
    (hz : IsRelCycle A B p z) :
    relHomologyClass hBA hz =
      ((relChainComplex A B hBA).homologyπ p).hom
        ((relChainComplex A B hBA).moduleCatCyclesMk
          (Submodule.Quotient.mk ⟨z, hz.mem⟩) ((ComplexShape.down ℕ).next p) rfl
          (by rw [relChainComplex_d_mk]
              exact (Submodule.Quotient.mk_eq_zero _).2 (hz.d_mem _))) := by
  rw [relHomologyClass]

/-- The relative homology class of `0` is `0`. -/
@[simp]
theorem relHomologyClass_zero {A B : ChainSubcomplex C} (hBA : B ≤ A) (p : ℕ) :
    relHomologyClass hBA (IsRelCycle.zero A B p) = 0 := by
  rw [relHomologyClass_def, ← map_zero ((relChainComplex A B hBA).homologyπ p).hom]
  congr 1
  apply (relChainComplex A B hBA).moduleCat_iCycles_injective p
  have hic := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨(0 : C.X p), (IsRelCycle.zero A B p).mem⟩)
    ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 ((IsRelCycle.zero A B p).d_mem _))
  rw [hic, map_zero]
  exact Submodule.Quotient.mk_zero ((B.level p).comap (A.level p).subtype)

/-- Additivity of `relHomologyClass`. -/
theorem relHomologyClass_add {A B : ChainSubcomplex C} (hBA : B ≤ A) {p : ℕ} {z₁ z₂ : C.X p}
    (h₁ : IsRelCycle A B p z₁) (h₂ : IsRelCycle A B p z₂) :
    relHomologyClass hBA (h₁.add h₂) = relHomologyClass hBA h₁ + relHomologyClass hBA h₂ := by
  simp only [relHomologyClass_def, ← map_add]
  congr 1
  apply (relChainComplex A B hBA).moduleCat_iCycles_injective p
  have h12 := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z₁ + z₂, (h₁.add h₂).mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 ((h₁.add h₂).d_mem _))
  have h1' := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z₁, h₁.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (h₁.d_mem _))
  have h2' := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z₂, h₂.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (h₂.d_mem _))
  rw [map_add, h12, h1', h2']
  rfl

/-- Negation of `relHomologyClass`. -/
theorem relHomologyClass_neg {A B : ChainSubcomplex C} (hBA : B ≤ A) {p : ℕ} {z : C.X p}
    (h : IsRelCycle A B p z) :
    relHomologyClass hBA h.neg = -relHomologyClass hBA h := by
  simp only [relHomologyClass_def, ← map_neg]
  congr 1
  apply (relChainComplex A B hBA).moduleCat_iCycles_injective p
  have hn := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨-z, h.neg.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (h.neg.d_mem _))
  have h' := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z, h.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (h.d_mem _))
  rw [map_neg, hn, h']
  rfl

/-- Subtraction of `relHomologyClass`. -/
theorem relHomologyClass_sub {A B : ChainSubcomplex C} (hBA : B ≤ A) {p : ℕ} {z₁ z₂ : C.X p}
    (h₁ : IsRelCycle A B p z₁) (h₂ : IsRelCycle A B p z₂) :
    relHomologyClass hBA (h₁.sub h₂) = relHomologyClass hBA h₁ - relHomologyClass hBA h₂ := by
  simp only [relHomologyClass_def, ← map_sub]
  congr 1
  apply (relChainComplex A B hBA).moduleCat_iCycles_injective p
  have h12 := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z₁ - z₂, (h₁.sub h₂).mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 ((h₁.sub h₂).d_mem _))
  have h1' := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z₁, h₁.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (h₁.d_mem _))
  have h2' := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z₂, h₂.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (h₂.d_mem _))
  rw [map_sub, h12, h1', h2']
  rfl

/-- Scalar multiplication of `relHomologyClass`. -/
theorem relHomologyClass_smul {A B : ChainSubcomplex C} (hBA : B ≤ A) {p : ℕ} (r : R)
    {z : C.X p} (h : IsRelCycle A B p z) :
    relHomologyClass hBA (h.smul r) = r • relHomologyClass hBA h := by
  simp only [relHomologyClass_def, ← map_smul]
  congr 1
  apply (relChainComplex A B hBA).moduleCat_iCycles_injective p
  have hs := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨r • z, (h.smul r).mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 ((h.smul r).d_mem _))
  have h' := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z, h.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (h.d_mem _))
  rw [map_smul, hs, h']
  rfl

/-- Every relative homology class is represented by a relative cycle. -/
theorem exists_relHomologyClass_eq {A B : ChainSubcomplex C} (hBA : B ≤ A) (p : ℕ)
    (x : relHomology A B hBA p) :
    ∃ (z : C.X p) (hz : IsRelCycle A B p z), relHomologyClass hBA hz = x := by
  obtain ⟨c, rfl⟩ := (relChainComplex A B hBA).moduleCat_homologyπ_surjective p x
  obtain ⟨⟨z, hzA⟩, hcz⟩ := Submodule.Quotient.mk_surjective _
    ((relChainComplex A B hBA).iCycles p c)
  have hdz_next : ((relChainComplex A B hBA).d p ((ComplexShape.down ℕ).next p)).hom
      (Submodule.Quotient.mk ⟨z, hzA⟩) = 0 := by
    rw [hcz]
    exact (relChainComplex A B hBA).moduleCat_d_iCycles_apply p _ c
  rw [relChainComplex_d_mk] at hdz_next
  have hzB : ∀ q, (C.d p q).hom z ∈ B.level q := by
    intro q
    by_cases hq : (ComplexShape.down ℕ).Rel p q
    · have hqn : (ComplexShape.down ℕ).next p = q := (ComplexShape.down ℕ).next_eq' hq
      subst hqn
      exact (Submodule.Quotient.mk_eq_zero
        ((B.level ((ComplexShape.down ℕ).next p)).comap (A.level _).subtype)).1 hdz_next
    · simp [C.shape p q hq]
  have hz : IsRelCycle A B p z := (isRelCycle_iff _ _ _ _).2 ⟨hzA, hzB⟩
  refine ⟨z, hz, ?_⟩
  rw [relHomologyClass_def]
  congr 1
  apply (relChainComplex A B hBA).moduleCat_iCycles_injective p
  have hic := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z, hz.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (hz.d_mem _))
  rw [hic, hcz]

/-- Action of `relHomologyMap` on `relHomologyClass`. -/
@[simp]
theorem relHomologyMap_relHomologyClass {A₁ B₁ A₂ B₂ : ChainSubcomplex C}
    (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) {p : ℕ}
    {z : C.X p} (hz : IsRelCycle A₁ B₁ p z) :
    (relHomologyMap h₁ h₂ hA hB p).hom (relHomologyClass h₁ hz) =
      relHomologyClass h₂
        ((isRelCycle_iff _ _ _ _).2 ⟨hA p hz.mem, fun q ↦ hB q (hz.d_mem q)⟩) := by
  rw [relHomologyMap_def, relHomologyClass_def, relHomologyClass_def]
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (relChainMap h₁ h₂ hA hB) (Submodule.Quotient.mk ⟨z, hz.mem⟩) _ rfl _

/-- A relative `p`-cycle `z` represents `0` in `H_p(A, B)` if and only if `z` is homologous modulo
`B_p` to the boundary of some `β ∈ A_{p+1}`. -/
theorem relHomologyClass_eq_zero_iff {A B : ChainSubcomplex C} (hBA : B ≤ A) {p : ℕ}
    {z : C.X p} (hz : IsRelCycle A B p z) :
    relHomologyClass hBA hz = 0 ↔
      ∃ β ∈ A.level (p + 1), z - (C.d (p + 1) p).hom β ∈ B.level p := by
  have hic := (relChainComplex A B hBA).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨z, hz.mem⟩) ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (hz.d_mem _))
  rw [relHomologyClass_def, ← map_zero ((relChainComplex A B hBA).homologyπ p).hom,
    (relChainComplex A B hBA).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ p),
    map_zero, sub_zero, hic]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine ⟨β, hβ, ?_⟩
    have hq : Submodule.Quotient.mk
        (p := (B.level p).comap (A.level p).subtype) ⟨(C.d (p + 1) p).hom β, A.d_mem p hβ⟩ =
        Submodule.Quotient.mk ⟨z, hz.mem⟩ := hw
    have hdiff := (Submodule.Quotient.eq ((B.level p).comap (A.level p).subtype)).1 hq
    simpa [neg_sub] using neg_mem hdiff
  · rintro ⟨β, hβ, hdiff⟩
    refine ⟨Submodule.Quotient.mk ⟨β, hβ⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change (C.d (p + 1) p).hom β - z ∈ B.level p
    simpa [neg_sub] using neg_mem hdiff

/-- Equality criterion for two relative homology classes. -/
theorem relHomologyClass_eq_iff {A B : ChainSubcomplex C} (hBA : B ≤ A) {p : ℕ}
    {z₁ z₂ : C.X p} (h₁ : IsRelCycle A B p z₁) (h₂ : IsRelCycle A B p z₂) :
    relHomologyClass hBA h₁ = relHomologyClass hBA h₂ ↔
      ∃ β ∈ A.level (p + 1), (z₁ - z₂) - (C.d (p + 1) p).hom β ∈ B.level p := by
  rw [← sub_eq_zero, ← relHomologyClass_sub hBA h₁ h₂, relHomologyClass_eq_zero_iff]

/-- Elementwise characterization of the image of `H_p(X, A) ⟶ H_p(X, B)` for `A ≤ B ≤ X`. -/
theorem relHomologyClass_mem_range_map_iff {A B X : ChainSubcomplex C}
    (hAB : A ≤ B) (hAX : A ≤ X) (hBX : B ≤ X) {p : ℕ} {z : C.X p} (hz : IsRelCycle X B p z) :
    relHomologyClass hBX hz ∈ LinearMap.range (relHomologyMap hAX hBX le_rfl hAB p).hom ↔
      ∃ α ∈ X.level p, (∀ q, (C.d p q).hom α ∈ A.level q) ∧
        ∃ β ∈ X.level (p + 1), z - α - (C.d (p + 1) p).hom β ∈ B.level p := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨α, hα, rfl⟩ := exists_relHomologyClass_eq hAX p y
    rw [relHomologyMap_relHomologyClass] at hy
    obtain ⟨β, hβ, hdiff⟩ := (relHomologyClass_eq_iff hBX _ hz).1 hy
    refine ⟨α, hα.mem, hα.d_mem, -β, neg_mem hβ, ?_⟩
    have hdiff' : -((α - z) - (C.d (p + 1) p).hom β) ∈ B.level p := neg_mem hdiff
    simpa [map_neg, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hdiff'
  · rintro ⟨α, hαX, hαA, β, hβ, hdiff⟩
    refine ⟨relHomologyClass hAX ((isRelCycle_iff _ _ _ _).2 ⟨hαX, hαA⟩), ?_⟩
    rw [relHomologyMap_relHomologyClass, relHomologyClass_eq_iff hBX]
    refine ⟨-β, neg_mem hβ, ?_⟩
    have hdiff' : -(z - α - (C.d (p + 1) p).hom β) ∈ B.level p := neg_mem hdiff
    simpa [map_neg, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hdiff'

end RelCyclesAndClasses

section TripleExactSequence

variable {R : Type v} [Ring R] {C : ChainComplex (ModuleCat.{w} R) ℕ}

/-- The short complex `0 ⟶ B/A ⟶ X/A ⟶ X/B ⟶ 0` of relative chain complexes associated to a
nested triple `A ≤ B ≤ X` of chain subcomplexes. -/
@[expose]
def tripleShortComplex (A B X : ChainSubcomplex C) (hAB : A ≤ B) (hBX : B ≤ X) :
    ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ) where
  X₁ := relChainComplex B A hAB
  X₂ := relChainComplex X A (hAB.trans hBX)
  X₃ := relChainComplex X B hBX
  f := relChainMap hAB (hAB.trans hBX) hBX le_rfl
  g := relChainMap (hAB.trans hBX) hBX le_rfl hAB
  zero := by
    ext n z
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).2 hb

/-- Object `X₁` of `tripleShortComplex A B X` is `relChainComplex B A hAB`. -/
@[simp]
theorem tripleShortComplex_X₁ (A B X : ChainSubcomplex C) (hAB : A ≤ B) (hBX : B ≤ X) :
    (tripleShortComplex A B X hAB hBX).X₁ = relChainComplex B A hAB := rfl

/-- Object `X₂` of `tripleShortComplex A B X` is `relChainComplex X A (hAB.trans hBX)`. -/
@[simp]
theorem tripleShortComplex_X₂ (A B X : ChainSubcomplex C) (hAB : A ≤ B) (hBX : B ≤ X) :
    (tripleShortComplex A B X hAB hBX).X₂ = relChainComplex X A (hAB.trans hBX) := rfl

/-- Object `X₃` of `tripleShortComplex A B X` is `relChainComplex X B hBX`. -/
@[simp]
theorem tripleShortComplex_X₃ (A B X : ChainSubcomplex C) (hAB : A ≤ B) (hBX : B ≤ X) :
    (tripleShortComplex A B X hAB hBX).X₃ = relChainComplex X B hBX := rfl

/-- First map of `tripleShortComplex A B X`. -/
@[simp]
theorem tripleShortComplex_f (A B X : ChainSubcomplex C) (hAB : A ≤ B) (hBX : B ≤ X) :
    (tripleShortComplex A B X hAB hBX).f = relChainMap hAB (hAB.trans hBX) hBX le_rfl := rfl

/-- Second map of `tripleShortComplex A B X`. -/
@[simp]
theorem tripleShortComplex_g (A B X : ChainSubcomplex C) (hAB : A ≤ B) (hBX : B ≤ X) :
    (tripleShortComplex A B X hAB hBX).g = relChainMap (hAB.trans hBX) hBX le_rfl hAB := rfl

/-- Short exactness of `0 ⟶ B/A ⟶ X/A ⟶ X/B ⟶ 0` for any triple `A ≤ B ≤ X`. -/
theorem tripleShortExact {A B X : ChainSubcomplex C} (hAB : A ≤ B) (hBX : B ≤ X) :
    (tripleShortComplex A B X hAB hBX).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  refine ModuleCat.shortComplex_shortExact _ (fun z ↦ ?_) (fun z₁ z₂ hz ↦ ?_) fun z ↦ ?_
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hz' : Submodule.Quotient.mk
          (p := (B.level n).comap (X.level n).subtype) ⟨x, hx⟩ = 0 := hz
      exact ⟨Submodule.Quotient.mk
        ⟨x, (Submodule.Quotient.mk_eq_zero ((B.level n).comap (X.level n).subtype)).1 hz'⟩, rfl⟩
    · obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero _).2 hb
  · obtain ⟨⟨b₁, hb₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
    obtain ⟨⟨b₂, hb₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
    have hz' : Submodule.Quotient.mk
        (p := (A.level n).comap (X.level n).subtype) ⟨b₁, hBX n hb₁⟩ =
        Submodule.Quotient.mk ⟨b₂, hBX n hb₂⟩ := hz
    exact (Submodule.Quotient.eq _).2
      ((Submodule.Quotient.eq ((A.level n).comap (X.level n).subtype)).1 hz')
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩

/-- Connecting homomorphism `∂ : H_{p+1}(X, B) ⟶ H_p(B, A)` of a triple `A ≤ B ≤ X`. -/
def tripleConnecting {A B X : ChainSubcomplex C} (hAB : A ≤ B) (hBX : B ≤ X) (p : ℕ) :
    relHomology X B hBX (p + 1) ⟶ relHomology B A hAB p :=
  (tripleShortExact hAB hBX).δ (p + 1) p rfl

/-- Definitional unfolding of `tripleConnecting`. -/
theorem tripleConnecting_def {A B X : ChainSubcomplex C} (hAB : A ≤ B) (hBX : B ≤ X) (p : ℕ) :
    tripleConnecting hAB hBX p = (tripleShortExact hAB hBX).δ (p + 1) p rfl := by
  rw [tripleConnecting]

/-- Action of the connecting homomorphism `tripleConnecting` on a relative `(p + 1)`-cycle. -/
theorem tripleConnecting_relHomologyClass {A B X : ChainSubcomplex C}
    (hAB : A ≤ B) (hBX : B ≤ X) {p : ℕ} {z : C.X (p + 1)} (hz : IsRelCycle X B (p + 1) z) :
    (tripleConnecting hAB hBX p).hom (relHomologyClass hBX hz) =
      relHomologyClass hAB (A := B) (B := A) (p := p) (z := (C.d (p + 1) p).hom z)
        ((isRelCycle_iff _ _ _ _).2
          ⟨hz.d_mem p, fun q ↦ by rw [C.d_comp_d_apply]; exact zero_mem _⟩) := by
  have hz' : IsRelCycle B A p ((C.d (p + 1) p).hom z) :=
    (isRelCycle_iff _ _ _ _).2 ⟨hz.d_mem p, fun q ↦ by rw [C.d_comp_d_apply]; exact zero_mem _⟩
  have h3 := (relChainComplex X B hBX).iCycles_moduleCatCyclesMk (p + 1)
    (Submodule.Quotient.mk ⟨z, hz.mem⟩) ((ComplexShape.down ℕ).next (p + 1)) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (hz.d_mem _))
  have h1 := (relChainComplex B A hAB).iCycles_moduleCatCyclesMk p
    (Submodule.Quotient.mk ⟨(C.d (p + 1) p).hom z, hz.d_mem p⟩)
    ((ComplexShape.down ℕ).next p) rfl
    (by rw [relChainComplex_d_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 (hz'.d_mem _))
  rw [tripleConnecting_def, relHomologyClass_def, relHomologyClass_def]
  refine (tripleShortExact hAB hBX).moduleCat_δ_homologyπ (p + 1) p rfl
    ((relChainComplex X B hBX).moduleCatCyclesMk (Submodule.Quotient.mk ⟨z, hz.mem⟩)
      ((ComplexShape.down ℕ).next (p + 1)) rfl _)
    (Submodule.Quotient.mk ⟨z, hz.mem⟩) h3.symm
    ((relChainComplex B A hAB).moduleCatCyclesMk
      (Submodule.Quotient.mk ⟨(C.d (p + 1) p).hom z, hz.d_mem p⟩)
      ((ComplexShape.down ℕ).next p) rfl _) ?_
  change ((tripleShortComplex A B X hAB hBX).f.f p).hom
    (((relChainComplex B A hAB).iCycles p).hom _) = _
  rw [h1]
  rfl

/-- Exactness of `H_{p+1}(X, A) ⟶ H_{p+1}(X, B) ⟶ H_p(B, A)` in the long exact sequence of a
triple `A ≤ B ≤ X` (Hatcher 2002, p. 118). -/
theorem range_relHomologyMap_eq_ker_tripleConnecting {A B X : ChainSubcomplex C}
    (hAB : A ≤ B) (hBX : B ≤ X) (hAX : A ≤ X := hAB.trans hBX) (p : ℕ) :
    LinearMap.range (relHomologyMap hAX hBX le_rfl hAB (p + 1)).hom =
      LinearMap.ker (tripleConnecting hAB hBX p).hom := by
  rw [relHomologyMap_def, tripleConnecting_def]
  exact ((tripleShortExact hAB hBX).homology_exact₃ (p + 1) p rfl).moduleCat_range_eq_ker

/-- Exactness of `H_p(B, A) ⟶ H_p(X, A) ⟶ H_p(X, B)` in the long exact sequence of a triple
`A ≤ B ≤ X` (Hatcher 2002, p. 118). -/
theorem range_relHomologyMap_eq_ker_relHomologyMap {A B X : ChainSubcomplex C}
    (hAB : A ≤ B) (hBX : B ≤ X) (hAX : A ≤ X := hAB.trans hBX) (p : ℕ) :
    LinearMap.range (relHomologyMap hAB hAX hBX le_rfl p).hom =
      LinearMap.ker (relHomologyMap hAX hBX le_rfl hAB p).hom := by
  rw [relHomologyMap_def, relHomologyMap_def]
  exact ((tripleShortExact hAB hBX).homology_exact₂ p).moduleCat_range_eq_ker

/-- Exactness of `H_{p+1}(X, B) ⟶ H_p(B, A) ⟶ H_p(X, A)` in the long exact sequence of a triple
`A ≤ B ≤ X` (Hatcher 2002, p. 118). -/
theorem range_tripleConnecting_eq_ker_relHomologyMap {A B X : ChainSubcomplex C}
    (hAB : A ≤ B) (hBX : B ≤ X) (hAX : A ≤ X := hAB.trans hBX) (p : ℕ) :
    LinearMap.range (tripleConnecting hAB hBX p).hom =
      LinearMap.ker (relHomologyMap hAB hAX hBX le_rfl p).hom := by
  rw [tripleConnecting_def, relHomologyMap_def]
  exact ((tripleShortExact hAB hBX).homology_exact₁ (p + 1) p rfl).moduleCat_range_eq_ker

/-- Surjectivity of `H_0(X, A) ⟶ H_0(X, B)` at the bottom of the triple long exact sequence. -/
theorem surjective_relHomologyMap_zero {A B X : ChainSubcomplex C}
    (hAB : A ≤ B) (hBX : B ≤ X) (hAX : A ≤ X := hAB.trans hBX) :
    Function.Surjective (relHomologyMap hAX hBX le_rfl hAB 0).hom := by
  intro y
  obtain ⟨z, hz, rfl⟩ := exists_relHomologyClass_eq hBX 0 y
  refine ⟨relHomologyClass hAX ((isRelCycle_zero_iff X A z).2 hz.1), ?_⟩
  rw [relHomologyMap_relHomologyClass]

end TripleExactSequence

end ChainSubcomplex

/-! ### 2. Semi-Simplicial Sets (`Δ`-Complexes) and Their Chain Complexes -/

/-- A semi-simplicial set (`Δ`-complex), modeled as a presheaf of types on
`SemiSimplexCategory`. -/
abbrev SemiSimplicialSet : Type (u + 1) :=
  SemiSimplexCategoryᵒᵖ ⥤ Type u

namespace SemiSimplicialSet

section ChainComplex

/-- The `i`-th face map `∂_i : X_{n+1} → X_n` of a semi-simplicial set `X`. -/
def face (X : SemiSimplicialSet.{u}) {n : ℕ} (i : Fin (n + 2))
    (σ : X.obj (op ⦋n + 1⦌ₛ)) : X.obj (op ⦋n⦌ₛ) :=
  X.map (@SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i)
    SimplexCategory.instMonoδ).op σ

/-- Definitional formula for `SemiSimplicialSet.face`. -/
theorem face_def (X : SemiSimplicialSet.{u}) {n : ℕ} (i : Fin (n + 2)) :
    face X i = X.map (@SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i)
      SimplexCategory.instMonoδ).op := by
  funext σ
  rw [face]

/-- Evaluation of `SemiSimplicialSet.face`. -/
theorem face_apply (X : SemiSimplicialSet.{u}) {n : ℕ} (i : Fin (n + 2))
    (σ : X.obj (op ⦋n + 1⦌ₛ)) :
    face X i σ = X.map (@SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i)
      SimplexCategory.instMonoδ).op σ := by
  rw [face]

/-- Semi-simplicial face identity: for `i ≤ j`, `∂_i ∘ ∂_{j+1} = ∂_j ∘ ∂_i`. -/
theorem face_face (X : SemiSimplicialSet.{u}) {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j)
    (σ : X.obj (op ⦋n + 2⦌ₛ)) :
    face X i (face X j.succ σ) = face X j (face X i.castSucc σ) := by
  have hhom :
      (@SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i)
        SimplexCategory.instMonoδ) ≫
          (@SemiSimplexCategory.homOfMono ⦋n + 1⦌ₛ ⦋n + 2⦌ₛ (SimplexCategory.δ j.succ)
            SimplexCategory.instMonoδ) =
        (@SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ j)
          SimplexCategory.instMonoδ) ≫
            (@SemiSimplexCategory.homOfMono ⦋n + 1⦌ₛ ⦋n + 2⦌ₛ (SimplexCategory.δ i.castSucc)
              SimplexCategory.instMonoδ) := by
    apply SemiSimplexCategory.toSimplexCategory.map_injective
    simp only [Functor.map_comp]
    exact SimplexCategory.δ_comp_δ h
  have hop := congrArg (fun f ↦ X.map f.op σ) hhom
  simp only [op_comp, Functor.map_comp, types_comp_apply, face_apply] at hop ⊢
  exact hop

/-- Semi-simplicial face identity in the `i.castSucc < j` form. -/
theorem face_face_lt (X : SemiSimplicialSet.{u}) {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 3)}
    (h : i.castSucc < j) (σ : X.obj (op ⦋n + 2⦌ₛ)) :
    face X i (face X j σ) = face X (j.pred h.ne_zero) (face X i.castSucc σ) := by
  have hj : (j.pred h.ne_zero).succ = j := Fin.succ_pred j h.ne_zero
  have hij : i ≤ j.pred h.ne_zero := by
    rw [Fin.le_iff_val_le_val, Fin.val_pred]
    exact Nat.le_sub_one_of_lt h
  simpa only [hj] using face_face X hij σ

/-- Semi-simplicial face identity in the `i ≤ j.castSucc` form matching double-sum
cancellation. -/
theorem face_face_le_castSucc (X : SemiSimplicialSet.{u}) {n : ℕ} {i : Fin (n + 3)}
    {j : Fin (n + 2)} (h : i ≤ j.castSucc) (σ : X.obj (op ⦋n + 2⦌ₛ)) :
    face X (i.castLT (Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp h) j.is_lt))
        (face X j.succ σ) =
      face X j (face X i σ) := by
  have h' : i.castLT (Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp h) j.is_lt) ≤ j := h
  simpa only [Fin.castSucc_castLT] using face_face X h' σ

/-- Degree-`n` `R`-chains of a semi-simplicial set `X`: the free `R`-module on `X_n`. -/
abbrev Chain (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ) : Type (max u v) :=
  X.obj (op ⦋n⦌ₛ) →₀ R

/-- Alternating-sign boundary operator `∂_n : C_{n+1}(X; R) →ₗ[R] C_n(X; R)` (Hatcher 2002,
p. 103). -/
def boundary (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    Chain X R (n + 1) →ₗ[R] Chain X R n :=
  Finsupp.linearCombination R fun σ ↦
    ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (face X i σ) 1

/-- Definitional formula for `SemiSimplicialSet.boundary`. -/
theorem boundary_def (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    boundary X R n = Finsupp.linearCombination R fun σ ↦
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (face X i σ) 1 := by
  rw [boundary]

/-- Action of `boundary` on a scaled basis chain `Finsupp.single σ r`. -/
@[simp, grind =]
theorem boundary_single (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ)
    (σ : X.obj (op ⦋n + 1⦌ₛ)) (r : R) :
    boundary X R n (Finsupp.single σ r) =
      r • ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (face X i σ) 1 := by
  rw [boundary_def, Finsupp.linearCombination_single]

/-- Action of `boundary` on a generator `Finsupp.single σ 1`. -/
theorem boundary_single_one (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ)
    (σ : X.obj (op ⦋n + 1⦌ₛ)) :
    boundary X R n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (face X i σ) 1 := by
  simp only [boundary_single, one_smul]

/-- Vanishing of consecutive boundary maps `∂_n ∘ ∂_{n+1} = 0` (Hatcher 2002, Lemma 2.1,
p. 103). -/
@[simp]
theorem boundary_comp_boundary (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    (boundary X R n).comp (boundary X R (n + 1)) = 0 := by
  refine Finsupp.lhom_ext fun σ r ↦ ?_
  have hsingle : Finsupp.single σ r = r • Finsupp.single σ (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, map_smul, LinearMap.zero_apply, smul_zero,
    LinearMap.comp_apply, boundary_single_one, map_sum]
  simp only [map_smul, boundary_single_one, Finset.smul_sum, smul_smul, ← Finset.sum_product']
  let P := Fin (n + 3) × Fin (n + 2)
  let S : Finset P := {ij : P | (ij.1 : ℕ) ≤ (ij.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij ↦
    (ij.2.succ, Fin.castLT ij.1 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right ij.2.is_lt))
  refine Finset.sum_bij φ ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [S, φ, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT, not_le] at hij ⊢
    lia
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ, Fin.castSucc_castLT] using congrArg (Fin.castSucc ·) (Prod.mk.inj h).2,
      by simpa [φ] using (Prod.mk.inj h).1⟩
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hij'
    refine ⟨(Fin.castSucc j', i'.pred (by rintro rfl; exact Nat.not_lt_zero _ hij')), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred]
      exact Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.succ_pred, Fin.castLT_castSucc]
  · rintro ⟨i, j⟩ hij
    have hij' : i ≤ Fin.castSucc j := (Finset.mem_filter.mp hij).right
    simp only [φ, Fin.val_succ, Fin.val_castLT, ← neg_smul]
    congr 1
    · rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, mul_neg, neg_neg]
      congr 1
      rw [← pow_add, add_comm (i : ℕ) (j : ℕ), pow_add]
    · rw [face_face_le_castSucc X hij' σ]

/-- Elementwise form of `boundary_comp_boundary`. -/
@[simp]
theorem boundary_boundary_apply (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ)
    (c : Chain X R (n + 2)) :
    boundary X R n (boundary X R (n + 1) c) = 0 := by
  change ((boundary X R n).comp (boundary X R (n + 1))) c = 0
  rw [boundary_comp_boundary]
  rfl

/-- The simplicial chain complex `C_•(X; R)` of a semi-simplicial set `X` with coefficients in
`R` (Hatcher 2002, p. 103). -/
@[reducible, expose]
def chainComplex (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (Chain X R n))
    (fun n ↦ ModuleCat.ofHom (boundary X R n))
    (fun n ↦ ModuleCat.hom_ext (boundary_comp_boundary X R n))

/-- Degree-`n` module of `chainComplex X R`. -/
theorem chainComplex_X (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    (chainComplex X R).X n = ModuleCat.of R (Chain X R n) := rfl

/-- Outgoing differential `(n + 1) ⟶ n` of `chainComplex X R`. -/
theorem chainComplex_d (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    (chainComplex X R).d (n + 1) n = ModuleCat.ofHom (boundary X R n) :=
  ChainComplex.of_d (fun k ↦ ModuleCat.of R (Chain X R k))
    (fun k ↦ ModuleCat.ofHom (boundary X R k)) n

/-- Degree-`n` homology `H_n(X; R)` of a semi-simplicial set `X` with coefficients in `R`. -/
abbrev homology (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    ModuleCat.{max u v} R :=
  (chainComplex X R).homology n

/-- Definitional unfolding of `SemiSimplicialSet.homology`. -/
theorem homology_def (X : SemiSimplicialSet.{u}) (R : Type v) [Ring R] (n : ℕ) :
    homology X R n = (chainComplex X R).homology n := rfl

/-- Homology class in `H_{n+1}(X; R)` of a `(n + 1)`-cycle `z : Chain X R (n + 1)`. -/
def cycleClass {X : SemiSimplicialSet.{u}} {R : Type v} [Ring R] {n : ℕ}
    (z : Chain X R (n + 1)) (hz : boundary X R n z = 0) : homology X R (n + 1) :=
  ((chainComplex X R).homologyπ (n + 1)).hom
    ((chainComplex X R).moduleCatCyclesMk z n (ChainComplex.next_nat_succ n)
      (by rw [chainComplex_d]; change boundary X R n z = 0; exact hz))

/-- Definitional unfolding of `SemiSimplicialSet.cycleClass`. -/
theorem cycleClass_def {X : SemiSimplicialSet.{u}} {R : Type v} [Ring R] {n : ℕ}
    (z : Chain X R (n + 1)) (hz : boundary X R n z = 0) :
    cycleClass z hz = ((chainComplex X R).homologyπ (n + 1)).hom
      ((chainComplex X R).moduleCatCyclesMk z n (ChainComplex.next_nat_succ n)
        (by rw [chainComplex_d]; change boundary X R n z = 0; exact hz)) := by
  rw [cycleClass]

/-- A `(n + 1)`-cycle represents `0` in `H_{n+1}(X; R)` iff it is a boundary `∂_{n+1} β`. -/
theorem cycleClass_eq_zero_iff {X : SemiSimplicialSet.{u}} {R : Type v} [Ring R] {n : ℕ}
    (z : Chain X R (n + 1)) (hz : boundary X R n z = 0) :
    cycleClass z hz = 0 ↔ ∃ β : Chain X R (n + 2), boundary X R (n + 1) β = z := by
  rw [cycleClass_def, ← map_zero ((chainComplex X R).homologyπ (n + 1)).hom,
    (chainComplex X R).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ (n + 1)),
    HomologicalComplex.iCycles_moduleCatCyclesMk, map_zero, sub_zero, chainComplex_d]
  rfl

end ChainComplex

section Subcomplex

/-- A semi-simplicial subcomplex of `X : SemiSimplicialSet.{u}`: a graded family of subsets
`simplices n ⊆ X_n` closed under all face maps `face X i`. -/
structure Subcomplex (X : SemiSimplicialSet.{u}) : Type u where
  /-- The set of `n`-simplices belonging to the subcomplex. -/
  simplices : ∀ n : ℕ, Set (X.obj (op ⦋n⦌ₛ))
  /-- Closure under every face map `∂_i`. -/
  face_mem : ∀ {n : ℕ} (i : Fin (n + 2)) {σ : X.obj (op ⦋n + 1⦌ₛ)},
    σ ∈ simplices (n + 1) → face X i σ ∈ simplices n

namespace Subcomplex

variable {X : SemiSimplicialSet.{u}}

/-- Extensionality for `Subcomplex X` by degreewise equality of `simplices`. -/
@[ext]
theorem ext {A B : Subcomplex X} (h : ∀ n, A.simplices n = B.simplices n) : A = B := by
  cases A
  cases B
  congr 1
  funext n
  exact h n

/-- `CompleteLattice` structure on semi-simplicial subcomplexes of `X`. -/
instance instCompleteLattice : CompleteLattice (Subcomplex X) where
  le A B := ∀ n, A.simplices n ⊆ B.simplices n
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  le_antisymm _ _ h₁ h₂ := ext fun n ↦ Set.Subset.antisymm (h₁ n) (h₂ n)
  sup A B :=
    { simplices n := A.simplices n ∪ B.simplices n
      face_mem {_} i {_} h :=
        h.elim (fun hA ↦ Or.inl (A.face_mem i hA)) fun hB ↦ Or.inr (B.face_mem i hB) }
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ n := Set.union_subset (h₁ n) (h₂ n)
  inf A B :=
    { simplices n := A.simplices n ∩ B.simplices n
      face_mem {_} i {_} h := ⟨A.face_mem i h.1, B.face_mem i h.2⟩ }
  inf_le_left _ _ _ := Set.inter_subset_left
  inf_le_right _ _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ n := Set.subset_inter (h₁ n) (h₂ n)
  top :=
    { simplices _ := Set.univ
      face_mem {_} _ {_} _ := Set.mem_univ _ }
  le_top _ _ := Set.subset_univ _
  bot :=
    { simplices _ := ∅
      face_mem {_} _ {_} h := False.elim h }
  bot_le _ _ := Set.empty_subset _
  sSup S :=
    { simplices n := ⋃ A ∈ S, A.simplices n
      face_mem {_} i {_} h := by
        simp only [Set.mem_iUnion, exists_prop] at h ⊢
        rcases h with ⟨A, hA, hσ⟩
        exact ⟨A, hA, A.face_mem i hσ⟩ }
  isLUB_sSup S := ⟨fun A hA n ↦ Set.subset_biUnion_of_mem (u := fun B ↦ B.simplices n) hA,
    fun _ hU n ↦ Set.iUnion₂_subset fun A hA ↦ hU hA n⟩
  sInf S :=
    { simplices n := ⋂ A ∈ S, A.simplices n
      face_mem {_} i {_} h := by
        simp only [Set.mem_iInter] at h ⊢
        exact fun A hA ↦ A.face_mem i (h A hA) }
  isGLB_sInf S := ⟨fun A hA n ↦ Set.biInter_subset_of_mem hA,
    fun _ hL n ↦ Set.subset_iInter₂ fun A hA ↦ hL hA n⟩

/-- Characterization of the partial order `A ≤ B` on semi-simplicial subcomplexes. -/
theorem le_iff (A B : Subcomplex X) : A ≤ B ↔ ∀ n, A.simplices n ⊆ B.simplices n := Iff.rfl

/-- Simplices of `⊤`. -/
@[simp]
theorem simplices_top (n : ℕ) : (⊤ : Subcomplex X).simplices n = Set.univ := rfl

/-- Simplices of `⊥`. -/
@[simp]
theorem simplices_bot (n : ℕ) : (⊥ : Subcomplex X).simplices n = ∅ := rfl

/-- Simplices of `A ⊓ B`. -/
@[simp]
theorem simplices_inf (A B : Subcomplex X) (n : ℕ) :
    (A ⊓ B).simplices n = A.simplices n ∩ B.simplices n := rfl

/-- Simplices of `A ⊔ B`. -/
@[simp]
theorem simplices_sup (A B : Subcomplex X) (n : ℕ) :
    (A ⊔ B).simplices n = A.simplices n ∪ B.simplices n := rfl

/-- Simplices of `sInf S`. -/
@[simp]
theorem simplices_sInf (S : Set (Subcomplex X)) (n : ℕ) :
    (sInf S).simplices n = ⋂ A ∈ S, A.simplices n := rfl

/-- Simplices of `sSup S`. -/
@[simp]
theorem simplices_sSup (S : Set (Subcomplex X)) (n : ℕ) :
    (sSup S).simplices n = ⋃ A ∈ S, A.simplices n := rfl

/-- Simplices of `⨅ i, A i`. -/
@[simp]
theorem simplices_iInf {ι : Sort*} (A : ι → Subcomplex X) (n : ℕ) :
    (⨅ i, A i).simplices n = ⋂ i, (A i).simplices n := by
  ext σ
  simp [iInf]

/-- Simplices of `⨆ i, A i`. -/
@[simp]
theorem simplices_iSup {ι : Sort*} (A : ι → Subcomplex X) (n : ℕ) :
    (⨆ i, A i).simplices n = ⋃ i, (A i).simplices n := by
  ext σ
  simp [iSup]

/-- The graded chain subcomplex of `chainComplex X R` spanned by the simplices of `A`. -/
def chainSubcomplex (A : Subcomplex X) (R : Type v) [Ring R] :
    ChainSubcomplex (chainComplex X R) where
  level n := Finsupp.supported R R (A.simplices n)
  d_mem n {x} hx := by
    rw [chainComplex_d]
    change (X.boundary R n) x ∈ Finsupp.supported R R (A.simplices n)
    rw [boundary_def, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun σ hσ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Finsupp.single_mem_supported R 1 (A.face_mem i (hx hσ))

/-- Degree-`n` level of `A.chainSubcomplex R`. -/
@[simp]
theorem chainSubcomplex_level (A : Subcomplex X) (R : Type v) [Ring R] (n : ℕ) :
    (A.chainSubcomplex R).level n = Finsupp.supported R R (A.simplices n) := by
  rw [chainSubcomplex]

/-- `Subcomplex.chainSubcomplex` is monotone. -/
theorem chainSubcomplex_mono {A B : Subcomplex X} (h : A ≤ B) (R : Type v) [Ring R] :
    A.chainSubcomplex R ≤ B.chainSubcomplex R :=
  fun n ↦ Finsupp.supported_mono (h n)

/-- Over a nontrivial ring, `A.chainSubcomplex R ≤ B.chainSubcomplex R` iff `A ≤ B`. -/
theorem chainSubcomplex_le_iff {A B : Subcomplex X} (R : Type v) [Ring R] [Nontrivial R] :
    A.chainSubcomplex R ≤ B.chainSubcomplex R ↔ A ≤ B := by
  refine ⟨fun h n σ hσ ↦ ?_, fun h ↦ chainSubcomplex_mono h R⟩
  have hmem := h n (Finsupp.single_mem_supported R (1 : R) hσ)
  rw [chainSubcomplex_level, Finsupp.mem_supported, Finsupp.support_single σ one_ne_zero,
    Finset.coe_singleton, Set.singleton_subset_iff] at hmem
  exact hmem

/-- `chainSubcomplex` sends `⊤` to `⊤`. -/
@[simp]
theorem chainSubcomplex_top (R : Type v) [Ring R] :
    (⊤ : Subcomplex X).chainSubcomplex R = ⊤ := by
  ext n x
  simp

/-- `chainSubcomplex` sends `⊥` to `⊥`. -/
@[simp]
theorem chainSubcomplex_bot (R : Type v) [Ring R] :
    (⊥ : Subcomplex X).chainSubcomplex R = ⊥ := by
  ext n x
  simp

/-- `chainSubcomplex` preserves binary infima. -/
@[simp]
theorem chainSubcomplex_inf (A B : Subcomplex X) (R : Type v) [Ring R] :
    (A ⊓ B).chainSubcomplex R = A.chainSubcomplex R ⊓ B.chainSubcomplex R := by
  ext n x
  simp [Finsupp.supported_inter]

/-- `chainSubcomplex` preserves binary suprema. -/
@[simp]
theorem chainSubcomplex_sup (A B : Subcomplex X) (R : Type v) [Ring R] :
    (A ⊔ B).chainSubcomplex R = A.chainSubcomplex R ⊔ B.chainSubcomplex R := by
  ext n x
  simp [Finsupp.supported_union]

end Subcomplex

end Subcomplex

/-! ### 3. Concrete Nontrivial Witness: Two-Edge Circle `Δ`-Complex -/

section TwoEdgeCircle

private def twoEdgeCircleObj : ℕ → Type u
  | 0 => ULift.{u} (Fin 2)
  | 1 => ULift.{u} (Fin 2)
  | _ + 2 => PEmpty

private lemma len_le_of_semiHom {a b : ℕ} (f : (⦋a⦌ₛ : SemiSimplexCategory) ⟶ ⦋b⦌ₛ) :
    a ≤ b := by
  have hcard := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f).injective
  change Fintype.card (Fin (a + 1)) ≤ Fintype.card (Fin (b + 1)) at hcard
  simp only [Fintype.card_fin] at hcard
  lia

private def twoEdgeCircleMap :
    ∀ {a b : ℕ}, ((⦋b⦌ₛ : SemiSimplexCategory) ⟶ ⦋a⦌ₛ) → twoEdgeCircleObj.{u} a →
      twoEdgeCircleObj.{u} b
  | 0, 0, _ => id
  | 0, b + 1, f => False.elim (by have := len_le_of_semiHom f; lia)
  | 1, 0, f => fun _ ↦ ULift.up (SemiSimplexCategory.homEquiv f 0)
  | 1, 1, _ => id
  | 1, b + 2, f => False.elim (by have := len_le_of_semiHom f; lia)
  | _ + 2, _, _ => PEmpty.elim

private lemma twoEdgeCircleMap_id (a : ℕ) :
    twoEdgeCircleMap.{u} (𝟙 (⦋a⦌ₛ : SemiSimplexCategory)) = id := by
  rcases a with _ | _ | a
  · rfl
  · rfl
  · funext x
    exact PEmpty.elim x

private lemma twoEdgeCircleMap_comp {a b c : ℕ}
    (g : (⦋c⦌ₛ : SemiSimplexCategory) ⟶ ⦋b⦌ₛ)
    (f : (⦋b⦌ₛ : SemiSimplexCategory) ⟶ ⦋a⦌ₛ) :
    twoEdgeCircleMap.{u} (g ≫ f) = twoEdgeCircleMap.{u} g ∘ twoEdgeCircleMap.{u} f := by
  funext x
  rcases a with _ | _ | a
  · rcases b with _ | b
    · rcases c with _ | c
      · rfl
      · exfalso; have := len_le_of_semiHom g; lia
    · exfalso; have := len_le_of_semiHom f; lia
  · rcases b with _ | _ | b
    · rcases c with _ | c
      · have hg : SemiSimplexCategory.homEquiv g 0 = 0 := Fin.eq_zero _
        simp [twoEdgeCircleMap, hg]
        rfl
      · exfalso; have := len_le_of_semiHom g; lia
    · rcases c with _ | _ | c
      · have hf : f = 𝟙 ⦋1⦌ₛ := SemiSimplexCategory.toSimplexCategory.map_injective
          (SimplexCategory.eq_id_of_mono _)
        subst hf
        simp [twoEdgeCircleMap]
        rfl
      · rfl
      · exfalso; have := len_le_of_semiHom g; lia
    · exfalso; have := len_le_of_semiHom f; lia
  · exact PEmpty.elim x

/-- Finite `Δ`-complex model of the circle `S¹` with two vertices (`0`-simplices) and two parallel
oriented edges (`1`-simplices) both running from vertex `0` to vertex `1`. -/
def twoEdgeCircle : SemiSimplicialSet.{u} where
  obj n := twoEdgeCircleObj.{u} n.unop.len
  map f := TypeCat.ofHom (twoEdgeCircleMap.{u} f.unop)
  map_id n := by ext x; exact congrFun (twoEdgeCircleMap_id n.unop.len) x
  map_comp _ _ := by ext x; exact congrFun (twoEdgeCircleMap_comp _ _) x

/-- The `0`-simplices of `twoEdgeCircle` are `ULift.{u} (Fin 2)`. -/
@[simp]
theorem twoEdgeCircle_zero : twoEdgeCircle.{u}.obj (op ⦋0⦌ₛ) = ULift.{u} (Fin 2) := by
  rw [twoEdgeCircle]
  rfl

/-- The `1`-simplices of `twoEdgeCircle` are `ULift.{u} (Fin 2)`. -/
@[simp]
theorem twoEdgeCircle_one : twoEdgeCircle.{u}.obj (op ⦋1⦌ₛ) = ULift.{u} (Fin 2) := by
  rw [twoEdgeCircle]
  rfl

/-- Higher simplices (`n + 2`) of `twoEdgeCircle` are empty (`PEmpty`). -/
@[simp]
theorem twoEdgeCircle_add_two (n : ℕ) :
    twoEdgeCircle.{u}.obj (op ⦋n + 2⦌ₛ) = PEmpty := by
  rw [twoEdgeCircle]
  rfl

/-- Vertex `k : Fin 2` in `twoEdgeCircle`. -/
def twoEdgeCircleVertex (k : Fin 2) : twoEdgeCircle.{u}.obj (op ⦋0⦌ₛ) :=
  twoEdgeCircle_zero.{u} ▸ ULift.up k

/-- Edge `k : Fin 2` in `twoEdgeCircle`. -/
def twoEdgeCircleEdge (k : Fin 2) : twoEdgeCircle.{u}.obj (op ⦋1⦌ₛ) :=
  twoEdgeCircle_one.{u} ▸ ULift.up k

/-- The `0`-th face of every edge in `twoEdgeCircle` is vertex `1`. -/
@[simp]
theorem face_twoEdgeCircle_zero (e : twoEdgeCircle.{u}.obj (op ⦋1⦌ₛ)) :
    face twoEdgeCircle 0 e = twoEdgeCircleVertex 1 := by
  rw [face_apply]
  rfl

/-- The `1`-st face of every edge in `twoEdgeCircle` is vertex `0`. -/
@[simp]
theorem face_twoEdgeCircle_one (e : twoEdgeCircle.{u}.obj (op ⦋1⦌ₛ)) :
    face twoEdgeCircle 1 e = twoEdgeCircleVertex 0 := by
  rw [face_apply]
  rfl

/-- The fundamental `1`-cycle `e₀ - e₁` on `twoEdgeCircle`. -/
def twoEdgeCircleFundamentalCycle (R : Type v) [Ring R] : Chain twoEdgeCircle.{u} R 1 :=
  Finsupp.single (twoEdgeCircleEdge 0) 1 - Finsupp.single (twoEdgeCircleEdge 1) 1

/-- Definitional unfolding of `twoEdgeCircleFundamentalCycle`. -/
theorem twoEdgeCircleFundamentalCycle_def (R : Type v) [Ring R] :
    twoEdgeCircleFundamentalCycle.{v, u} R =
      Finsupp.single (twoEdgeCircleEdge 0) 1 - Finsupp.single (twoEdgeCircleEdge 1) 1 := by
  rw [twoEdgeCircleFundamentalCycle]

/-- The fundamental `1`-chain `e₀ - e₁` has zero boundary. -/
@[simp]
theorem boundary_twoEdgeCircleFundamentalCycle (R : Type v) [Ring R] :
    boundary twoEdgeCircle.{u} R 0 (twoEdgeCircleFundamentalCycle.{v, u} R) = 0 := by
  rw [twoEdgeCircleFundamentalCycle_def, map_sub, boundary_single_one, boundary_single_one,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp

private lemma twoEdgeCircleEdge_one_ne_zero :
    twoEdgeCircleEdge.{u} 1 ≠ twoEdgeCircleEdge 0 := by
  intro h
  simp only [twoEdgeCircleEdge] at h
  exact absurd (congrArg ULift.down h) (by decide)

/-- Over a nontrivial ring `R`, `e₀ - e₁` is a nonzero `1`-chain. -/
theorem twoEdgeCircleFundamentalCycle_ne_zero (R : Type v) [Ring R] [Nontrivial R] :
    twoEdgeCircleFundamentalCycle.{v, u} R ≠ 0 := by
  intro h
  have hval := congrArg (fun c ↦ c (twoEdgeCircleEdge 0)) h
  simp [twoEdgeCircleFundamentalCycle_def, twoEdgeCircleEdge_one_ne_zero] at hval

/-- Over a nontrivial ring `R`, the homology class of `e₀ - e₁` in `H₁(twoEdgeCircle; R)` is
nonzero. -/
theorem homologyClass_twoEdgeCircleFundamentalCycle_ne_zero (R : Type v) [Ring R] [Nontrivial R] :
    cycleClass (twoEdgeCircleFundamentalCycle.{v, u} R)
      (boundary_twoEdgeCircleFundamentalCycle.{v, u} R) ≠ 0 := by
  rw [ne_eq, cycleClass_eq_zero_iff]
  rintro ⟨β, hβ⟩
  have hβ0 : β = 0 := by
    ext x
    rw [twoEdgeCircle_add_two] at x
    exact PEmpty.elim x
  rw [hβ0, map_zero] at hβ
  exact twoEdgeCircleFundamentalCycle_ne_zero.{v, u} R hβ.symm

/-- Nontriviality of `H₁(twoEdgeCircle; R)` over any nontrivial ring `R`. -/
theorem nontrivial_homology_one_twoEdgeCircle (R : Type v) [Ring R] [Nontrivial R] :
    Nontrivial (homology twoEdgeCircle.{u} R 1) :=
  ⟨⟨cycleClass (twoEdgeCircleFundamentalCycle.{v, u} R)
      (boundary_twoEdgeCircleFundamentalCycle.{v, u} R),
    0, homologyClass_twoEdgeCircleFundamentalCycle_ne_zero.{v, u} R⟩⟩

/-- Subcomplex of `twoEdgeCircle` consisting of its two vertices and no higher simplices. -/
def twoEdgeCircleVertices : Subcomplex twoEdgeCircle.{u} where
  simplices
    | 0 => Set.univ
    | _ + 1 => ∅
  face_mem {n} i {σ} hσ := by
    cases n with
    | zero => exact Set.mem_univ _
    | succ m => exact False.elim hσ

/-- Subcomplex of `twoEdgeCircle` spanned by its two vertices and the single edge `e₀`. -/
def twoEdgeCircleOneEdge : Subcomplex twoEdgeCircle.{u} where
  simplices
    | 0 => Set.univ
    | 1 => {twoEdgeCircleEdge 0}
    | _ + 2 => ∅
  face_mem {n} i {σ} hσ := by
    rcases n with _ | _ | m
    · exact Set.mem_univ _
    · exact False.elim hσ
    · exact False.elim hσ

/-- Inclusion `twoEdgeCircleVertices ≤ twoEdgeCircleOneEdge`. -/
theorem twoEdgeCircleVertices_le_twoEdgeCircleOneEdge :
    (twoEdgeCircleVertices : Subcomplex twoEdgeCircle.{u}) ≤ twoEdgeCircleOneEdge := by
  intro n σ hσ
  cases n with
  | zero => exact Set.mem_univ _
  | succ m => exact False.elim hσ

/-- In the relative homology `H₁(twoEdgeCircle, twoEdgeCircleOneEdge; R)` over any nontrivial ring
`R`, the second edge `e₁` represents a nonzero relative cycle class. -/
theorem nontrivial_relHomology_one_twoEdgeCircleOneEdge (R : Type v) [Ring R] [Nontrivial R] :
    Nontrivial (ChainSubcomplex.relHomology
      ((⊤ : Subcomplex twoEdgeCircle.{u}).chainSubcomplex R)
      (twoEdgeCircleOneEdge.chainSubcomplex R)
      (Subcomplex.chainSubcomplex_mono (X := twoEdgeCircle.{u}) le_top R) 1) := by
  let Xc := (⊤ : Subcomplex twoEdgeCircle.{u}).chainSubcomplex R
  let Bc := twoEdgeCircleOneEdge.chainSubcomplex R
  have hBX : Bc ≤ Xc := Subcomplex.chainSubcomplex_mono (X := twoEdgeCircle.{u}) le_top R
  have hz : ChainSubcomplex.IsRelCycle Xc Bc 1 (Finsupp.single (twoEdgeCircleEdge 1) (1 : R)) := by
    rw [ChainSubcomplex.isRelCycle_iff_succ]
    refine ⟨by simp [Xc], ?_⟩
    rw [Subcomplex.chainSubcomplex_level, Finsupp.mem_supported]
    intro v _
    exact Set.mem_univ _
  refine ⟨⟨ChainSubcomplex.relHomologyClass hBX hz, 0, fun hzero ↦ ?_⟩⟩
  obtain ⟨β, -, hdiff⟩ := (ChainSubcomplex.relHomologyClass_eq_zero_iff hBX hz).1 hzero
  have : IsEmpty (twoEdgeCircle.{u}.obj (op ⦋2⦌ₛ)) := by
    rw [twoEdgeCircle_add_two]
    infer_instance
  have hβ0 : β = 0 := Finsupp.ext fun x ↦ (IsEmpty.false x).elim
  rw [hβ0, map_zero, sub_zero] at hdiff
  have hmem : twoEdgeCircleEdge.{u} 1 ∈
      (Finsupp.single (twoEdgeCircleEdge 1) (1 : R)).support := by
    simp
  have hcontra := hdiff hmem
  change twoEdgeCircleEdge 1 ∈ ({twoEdgeCircleEdge 0} : Set _) at hcontra
  exact twoEdgeCircleEdge_one_ne_zero hcontra

end TwoEdgeCircle

end SemiSimplicialSet

end AlgebraicTopology

end
