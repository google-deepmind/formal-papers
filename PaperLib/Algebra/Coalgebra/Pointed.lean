module

public import PaperLib.Algebra.Coalgebra.Basic
public import PaperLib.Algebra.Coalgebra.CoradicalFiltration
public import PaperLib.Algebra.Coalgebra.Takeuchi
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Cosimple, Cosemisimple, and Pointed Coalgebras; Heyneman–Radford Injectivity

This module develops the structural theory of cosimple, cosemisimple, and pointed coalgebras over a
field `K` under standard Lean axioms, building on Sweedler's wedge product and the coradical
filtration:

1. **Cosimple and cosemisimple coalgebras (`Coalgebra.IsCosimple`, `Coalgebra.IsCosemisimple`)**:
   equivalence with `IsAtom (⊤ : TauCeti.Subcoalgebra K C)`, automatic finite-dimensionality,
   cosimplicity of subcoalgebras, cosimplicity of `MatrixCoalgebra n K` for `[Nonempty n]`,
   pointedness criterion `IsPointed K (MatrixCoalgebra n K) ↔ Fintype.card n ≤ 1`, and
   cosemisimplicity and pointedness of group-like coalgebras `G →₀ K`.
2. **Tensor kernels, wedge preimages, and Heyneman–Radford injectivity**:
   the field-level tensor kernel formula `Coalgebra.ker_tensorProduct_map`, preimage formula
   `Coalgebra.wedge_eq_comap_comul`, wedge-exhaustion bound
   `Coalgebra.coradical_le_of_iSup_wedge_eq_top`, coideal image stability
   `CoalgHom.isCoideal_map`, wedge pushforward `CoalgHom.map_wedge_le`, and the Heyneman–Radford
   coalgebra injectivity theorem `CoalgHom.injective_iff_injOn_coradicalFiltration_one`.
3. **Closure properties of pointed coalgebras and `Coalgebra.pointedPart`**:
   characterization `isPointed_iff_coradical_eq_groupLikeSetSpan`, stability under subcoalgebras,
   surjections (`coradical_le_map_of_surjective`, `IsPointed.of_surjective`), nonnegatively graded
   coalgebras with group-like degree-`0` part (`IsPointed.of_graded`), cocommutative coalgebras
   over algebraically closed fields (`IsPointed.of_isCocomm_isAlgClosed`), the largest pointed
   subcoalgebra `Coalgebra.pointedPart`, and directed exhaustion by finite-dimensional pointed
   subcoalgebras.

## Main declarations

- `Coalgebra.IsCosimple`, `Coalgebra.isCosimple_def`, `Coalgebra.isCosimple_iff`,
  `Coalgebra.IsCosimple.finiteDimensional`, `Coalgebra.isCosimple_subcoalgebra_iff_isAtom`,
  `Coalgebra.isCosimple_matrixCoalgebra`, `Coalgebra.isPointed_matrixCoalgebra_iff`,
  `Coalgebra.isPointed_matrixCoalgebra_iff_card_eq_one`, `Coalgebra.IsCosemisimple`,
  `Coalgebra.isCosemisimple_def`, `Coalgebra.isCosemisimple_iff`,
  `Coalgebra.isCosemisimple_finsupp`, `Coalgebra.isPointed_iff_coradical_eq_groupLikeSetSpan`,
  `Coalgebra.isPointed_finsupp`.
- `Coalgebra.ker_tensorProduct_map`, `Coalgebra.wedge_eq_comap_comul`,
  `Coalgebra.coradical_le_of_iSup_wedge_eq_top`, `CoalgHom.isCoideal_map`,
  `CoalgHom.map_wedge_le`, `CoalgHom.injective_iff_injOn_coradicalFiltration_one`.
- `Coalgebra.coradical_le_map_of_surjective`, `Coalgebra.IsPointed.subcoalgebra`,
  `Coalgebra.IsPointed.of_surjective`, `Coalgebra.coradical_eq_map_of_surjective_of_isPointed`,
  `Coalgebra.IsPointed.of_graded`, `Coalgebra.IsPointed.of_isCocomm_isAlgClosed`,
  `Coalgebra.pointedPart`, `Coalgebra.pointedPart_def`, `Coalgebra.isPointed_pointedPart`,
  `Coalgebra.le_pointedPart_iff`, `Coalgebra.pointedPart_eq_top_iff`,
  `Coalgebra.sSup_finiteDimensional_pointedSubcoalgebras_eq_top`,
  `Coalgebra.directedOn_finiteDimensional_pointedSubcoalgebras`.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

universe u v w

namespace Coalgebra

/-! ### 1. Cosimple and cosemisimple coalgebras -/

section CosimpleCosemisimple

variable (K : Type u) (C : Type v) [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- A `K`-coalgebra `C` is **cosimple** (or simple as a coalgebra) if it is nontrivial and its
only subcoalgebras are `⊥` and `⊤`. -/
def IsCosimple : Prop :=
  Nontrivial C ∧ ∀ D : TauCeti.Subcoalgebra K C, D = ⊥ ∨ D = ⊤

/-- Definitional unfolding of `Coalgebra.IsCosimple`. -/
theorem isCosimple_def :
    IsCosimple K C ↔ Nontrivial C ∧ ∀ D : TauCeti.Subcoalgebra K C, D = ⊥ ∨ D = ⊤ :=
  Iff.rfl

/-- A `K`-coalgebra `C` is cosimple if and only if `⊤` is an atom in `TauCeti.Subcoalgebra K C`. -/
@[simp, grind =] theorem isCosimple_iff :
    IsCosimple K C ↔ IsAtom (⊤ : TauCeti.Subcoalgebra K C) := by
  constructor
  · rintro ⟨hnt, hsub⟩
    refine ⟨fun htop ↦ ?_, fun D hD ↦ (hsub D).resolve_right hD.ne⟩
    obtain ⟨x, hx0⟩ := exists_ne (0 : C)
    exact hx0 (TauCeti.Subcoalgebra.mem_bot.mp (htop ▸ TauCeti.Subcoalgebra.mem_top x))
  · intro hatom
    refine ⟨?_, fun D ↦ ?_⟩
    · by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      exact hatom.1 (by
        ext c
        simp only [TauCeti.Subcoalgebra.mem_top, TauCeti.Subcoalgebra.mem_bot, true_iff]
        exact Subsingleton.elim c 0)
    · by_cases hD : D = ⊤
      · exact Or.inr hD
      · exact Or.inl (hatom.2 D (lt_top_iff_ne_top.mpr hD))

variable {K C}

/-- Every cosimple coalgebra over a field `K` is finite-dimensional. -/
theorem IsCosimple.finiteDimensional (h : IsCosimple K C) : FiniteDimensional K C := by
  have hatom : IsAtom (⊤ : TauCeti.Subcoalgebra K C) := (isCosimple_iff K C).mp h
  have _ : FiniteDimensional K (⊤ : TauCeti.Subcoalgebra K C) := finiteDimensional_of_isAtom hatom
  let e : (⊤ : TauCeti.Subcoalgebra K C) ≃ₗ[K] C :=
    (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (⊤ : TauCeti.Subcoalgebra K C)).symm.trans
      (LinearEquiv.ofEq _ _ TauCeti.Subcoalgebra.top_toSubmodule |>.trans Submodule.topEquiv)
  exact Module.Finite.equiv e

/-- Pullback of a subcoalgebra `E ≤ D` along `PaperLib.Subcoalgebra.subtypeCoalgHom D`. -/
private noncomputable def subcoalgebraComapOfLe (D E : TauCeti.Subcoalgebra K C) (hED : E ≤ D) :
    TauCeti.Subcoalgebra K D where
  carrier := E.toSubmodule.comap (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
  comul_mem' {d} hd := by
    obtain ⟨t, ht⟩ := E.comul_mem (by
      rw [Submodule.mem_comap, CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hd
      exact hd)
    let ι' : E.carrier →ₗ[K]
        E.toSubmodule.comap (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap :=
      { toFun := fun x ↦ ⟨⟨x.val, hED x.property⟩, by
          rw [Submodule.mem_comap, CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
          exact x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨_root_.TensorProduct.map ι' ι' t, ?_⟩
    apply _root_.TensorProduct.map_injective_of_flat_flat
      (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
      (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
      (PaperLib.Subcoalgebra.subtypeCoalgHom_injective D)
      (PaperLib.Subcoalgebra.subtypeCoalgHom_injective D)
    rw [_root_.TensorProduct.map_map, _root_.TensorProduct.map_map]
    have hcomp : (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap ∘ₗ
        (E.toSubmodule.comap
          (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap).subtype ∘ₗ ι' =
        E.carrier.subtype := by
      ext x
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, CoalgHom.toLinearMap_eq_ofClass,
        CoalgHom.coe_linearMapOfClass, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
      rfl
    rw [LinearMap.comp_assoc, hcomp, ht, ← PaperLib.Subcoalgebra.subtypeCoalgHom_apply D d]
    exact (CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom D) d).symm

/-- A subcoalgebra `D` of `C` is cosimple as a coalgebra if and only if `D` is an atom in
`TauCeti.Subcoalgebra K C`. -/
theorem isCosimple_subcoalgebra_iff_isAtom (D : TauCeti.Subcoalgebra K C) :
    IsCosimple K D ↔ IsAtom D := by
  constructor
  · intro hD
    obtain ⟨hnt, hsub⟩ := (isCosimple_def K D).mp hD
    refine ⟨fun hbot ↦ ?_, fun E hED ↦ ?_⟩
    · obtain ⟨⟨x, hxD⟩, hx0⟩ := exists_ne (0 : D)
      have hx' : x = 0 := TauCeti.Subcoalgebra.mem_bot.mp (hbot ▸ hxD)
      exact hx0 (Subtype.ext hx')
    · let E' : TauCeti.Subcoalgebra K D := subcoalgebraComapOfLe D E hED.le
      rcases hsub E' with hbot | htop
      · ext x; rw [TauCeti.Subcoalgebra.mem_bot]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem E⟩
        have hmem : (⟨x, hED.le hx⟩ : D) ∈ E' := by
          change PaperLib.Subcoalgebra.subtypeCoalgHom D ⟨x, hED.le hx⟩ ∈ E.toSubmodule
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, TauCeti.Subcoalgebra.mem_toSubmodule]
          exact hx
        exact congrArg (Subtype.val : D → C) (TauCeti.Subcoalgebra.mem_bot.mp (hbot ▸ hmem))
      · exfalso; apply hED.ne; refine le_antisymm hED.le fun x hxD ↦ ?_
        have hmem : (⟨x, hxD⟩ : D) ∈ E' := htop.symm ▸ TauCeti.Subcoalgebra.mem_top _
        change PaperLib.Subcoalgebra.subtypeCoalgHom D ⟨x, hxD⟩ ∈ E.toSubmodule at hmem
        rwa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, TauCeti.Subcoalgebra.mem_toSubmodule]
          at hmem
  · intro hatom
    refine ⟨?_, fun E ↦ ?_⟩
    · have hne : D.toSubmodule ≠ ⊥ := fun h ↦ hatom.1 (by
        ext x; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, h, Submodule.mem_bot,
          TauCeti.Subcoalgebra.mem_bot])
      obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨⟨⟨x, hxD⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    · have hle : E.map (PaperLib.Subcoalgebra.subtypeCoalgHom D) ≤ D :=
        TauCeti.Subcoalgebra.map_le_iff.mpr fun x _ ↦ by
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact x.property
      rcases hatom.le_iff.mp hle with hbot | heq
      · left; ext x; rw [TauCeti.Subcoalgebra.mem_bot]
        refine ⟨fun hxE ↦ Subtype.ext ?_, fun hx0 ↦ hx0 ▸ zero_mem E⟩
        have hm := TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom D) hxE
        rw [hbot, TauCeti.Subcoalgebra.mem_bot, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hm
        exact hm
      · right; ext x; simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
        have hm : (x : C) ∈ E.map (PaperLib.Subcoalgebra.subtypeCoalgHom D) := heq.symm ▸ x.property
        obtain ⟨y, hyE, hyx⟩ := TauCeti.Subcoalgebra.mem_map.mp hm
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hyx
        exact (Subtype.ext hyx) ▸ hyE

variable (K)

/-- Every matrix coalgebra `MatrixCoalgebra n K` over a field `K` with finite nonempty index type
`n` is cosimple. -/
theorem isCosimple_matrixCoalgebra (n : Type*) [Fintype n] [Nonempty n] [DecidableEq n] :
    IsCosimple K (MatrixCoalgebra n K) := by
  refine ⟨inferInstance, fun D ↦ ?_⟩
  have hsimple : IsSimpleRing (TauCeti.ConvolutionDual K (MatrixCoalgebra n K)) :=
    IsSimpleRing.of_ringEquiv (MatrixCoalgebra.convDualAlgEquiv n K).symm.toRingEquiv inferInstance
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hsimple).2 D.convAnnihilatorIdeal inferInstance with
    hbot | htop
  · right
    ext x
    simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
    rw [← TauCeti.Subcoalgebra.mem_toSubmodule,
      ← convCoannihilator_convAnnihilator_eq D.toSubmodule, mem_convCoannihilator]
    intro f hf
    have hfI : f ∈ D.convAnnihilatorIdeal :=
      TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mpr (mem_convAnnihilator.mp hf)
    have hf0 : f = 0 := (Submodule.mem_bot _).mp (hbot ▸ hfI)
    rw [hf0]; rfl
  · left
    ext x
    rw [TauCeti.Subcoalgebra.mem_bot]
    refine ⟨fun hxD ↦ ?_, fun hx0 ↦ hx0 ▸ zero_mem D⟩
    have hx : x ∈ convCoannihilator (Set.univ : Set (TauCeti.ConvolutionDual K _)) :=
      mem_convCoannihilator.mpr fun f _ ↦
        TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mp
          (htop.symm ▸ Submodule.mem_top : f ∈ D.convAnnihilatorIdeal) x hxD
    rwa [convCoannihilator_univ, Submodule.mem_bot] at hx

/-- A matrix coalgebra `MatrixCoalgebra n K` over a field `K` is pointed if and only if
`Fintype.card n ≤ 1`. -/
theorem isPointed_matrixCoalgebra_iff (n : Type*) [Fintype n] [DecidableEq n] :
    IsPointed K (MatrixCoalgebra n K) ↔ Fintype.card n ≤ 1 := by
  rw [isPointed_def]
  by_cases hne : Nonempty n
  · have hcos : IsCosimple K (MatrixCoalgebra n K) := isCosimple_matrixCoalgebra K n
    have hatomTop : IsAtom (⊤ : TauCeti.Subcoalgebra K (MatrixCoalgebra n K)) :=
      (isCosimple_iff K _).mp hcos
    have hfinTop : Module.finrank K (⊤ : TauCeti.Subcoalgebra K (MatrixCoalgebra n K)) =
        Fintype.card n ^ 2 := by
      let e : (⊤ : TauCeti.Subcoalgebra K (MatrixCoalgebra n K)) ≃ₗ[K] MatrixCoalgebra n K :=
        (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (⊤ : TauCeti.Subcoalgebra K _)).symm.trans
          (LinearEquiv.ofEq _ _ TauCeti.Subcoalgebra.top_toSubmodule |>.trans Submodule.topEquiv)
      rw [e.finrank_eq, MatrixCoalgebra.finrank_matrixCoalgebra]
    constructor
    · intro hpt
      have h1 : Fintype.card n ^ 2 = 1 := by
        rw [← hfinTop]
        exact hpt ⟨⊤, hatomTop⟩
      nlinarith [Fintype.card_pos (α := n)]
    · intro hcard S
      have hStop : S.val = ⊤ := ((isCosimple_def K _).mp hcos).2 S.val |>.resolve_left S.property.1
      have hcard1 : Fintype.card n = 1 := le_antisymm hcard Fintype.card_pos
      rw [hStop, hfinTop, hcard1, one_pow]
  · rw [not_nonempty_iff] at hne
    have hcard0 : Fintype.card n = 0 := Fintype.card_eq_zero
    have hsub : Subsingleton (MatrixCoalgebra n K) :=
      ⟨fun A B ↦ MatrixCoalgebra.ext (Matrix.ext fun i _ ↦ isEmptyElim i)⟩
    refine ⟨fun _ ↦ by omega, fun _ S ↦ ?_⟩
    exfalso
    exact S.property.1 (by
      ext x; simp only [TauCeti.Subcoalgebra.mem_bot, Subsingleton.elim x 0, iff_true]
      exact zero_mem S.val)

/-- For nonempty finite `n`, `MatrixCoalgebra n K` is pointed if and only if
`Fintype.card n = 1`. -/
theorem isPointed_matrixCoalgebra_iff_card_eq_one (n : Type*) [Fintype n] [Nonempty n]
    [DecidableEq n] : IsPointed K (MatrixCoalgebra n K) ↔ Fintype.card n = 1 := by
  rw [isPointed_matrixCoalgebra_iff]
  exact ⟨fun h ↦ le_antisymm h Fintype.card_pos, le_of_eq⟩

variable (C)

/-- A `K`-coalgebra `C` is **cosemisimple** if it equals its coradical (`coradical K C = ⊤`). -/
def IsCosemisimple : Prop :=
  coradical K C = ⊤

/-- Definitional unfolding of `Coalgebra.IsCosemisimple`. -/
theorem isCosemisimple_def : IsCosemisimple K C ↔ coradical K C = ⊤ :=
  Iff.rfl

/-- Characterization of `Coalgebra.IsCosemisimple` via `coradical K C = ⊤`. -/
@[simp, grind =] theorem isCosemisimple_iff : IsCosemisimple K C ↔ coradical K C = ⊤ :=
  Iff.rfl

/-- Every group-like coalgebra `G →₀ K` over a field `K` is cosemisimple. -/
theorem isCosemisimple_finsupp (G : Type*) : IsCosemisimple K (G →₀ K) := by
  rw [isCosemisimple_iff, eq_top_iff]
  refine le_trans ?_ groupLikeSetSpan_univ_le_coradical
  intro f _
  rw [TauCeti.Subcoalgebra.mem_groupLikeSetSpan]
  refine Finsupp.induction_linear f (zero_mem _) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂) fun g r ↦ ?_
  have hg : Finsupp.single g (1 : K) ∈
      Submodule.span K (Set.range (GroupLike.val (R := K) (A := G →₀ K))) :=
    Submodule.subset_span ⟨Finsupp.singleGroupLike K g, Finsupp.val_singleGroupLike K g⟩
  simpa [Finsupp.smul_single] using Submodule.smul_mem _ r hg

variable {K C} in
private lemma isAtom_groupLikeSpan_local (g : GroupLike K C) :
    IsAtom (TauCeti.Subcoalgebra.groupLikeSpan g) := by
  refine ⟨fun hbot ↦ g.isGroupLikeElem_val.ne_zero ?_, fun D hD ↦ ?_⟩
  · exact TauCeti.Subcoalgebra.mem_bot.mp
      (hbot ▸ TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan g)
  · ext x; rw [TauCeti.Subcoalgebra.mem_bot]
    refine ⟨fun hxD ↦ ?_, fun hx0 ↦ hx0 ▸ zero_mem D⟩
    by_contra hx0
    obtain ⟨r, rfl⟩ := TauCeti.Subcoalgebra.mem_groupLikeSpan.mp (hD.le hxD)
    have hr0 : r ≠ 0 := fun hr ↦ hx0 (by simp [hr])
    have hgD : (g : C) ∈ D := by
      simpa [smul_smul, inv_mul_cancel₀ hr0] using SMulMemClass.smul_mem r⁻¹ hxD
    exact hD.ne (le_antisymm hD.le (TauCeti.Subcoalgebra.groupLikeSpan_le.mpr hgD))

/-- A `K`-coalgebra `C` is pointed if and only if its coradical equals the subcoalgebra spanned by
all group-like elements of `C`. -/
theorem isPointed_iff_coradical_eq_groupLikeSetSpan :
    IsPointed K C ↔
      coradical K C = TauCeti.Subcoalgebra.groupLikeSetSpan (Set.univ : Set (GroupLike K C)) := by
  constructor
  · exact coradical_eq_groupLikeSetSpan_of_isPointed
  · intro hcor
    rw [isPointed_def]
    intro S
    by_cases hex : ∃ g : GroupLike K C, S.val = TauCeti.Subcoalgebra.groupLikeSpan g
    · obtain ⟨g, hg⟩ := hex
      rw [hg,
        ← (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv
          (TauCeti.Subcoalgebra.groupLikeSpan g)).finrank_eq,
        TauCeti.Subcoalgebra.groupLikeSpan_toSubmodule]
      exact finrank_span_singleton g.isGroupLikeElem_val.ne_zero
    · exfalso
      push Not at hex
      have hdisj : Disjoint S.val.toSubmodule
          (⨆ T ∈ {T : SimpleSubcoalgebra K C | T ≠ S}, T.val.toSubmodule) :=
        (iSupIndep_simpleSubcoalgebra (K := K) (C := C)).disjoint_biSup fun h ↦ h rfl
      have hle_iSup : (coradical K C).toSubmodule ≤
          ⨆ T ∈ {T : SimpleSubcoalgebra K C | T ≠ S}, T.val.toSubmodule := by
        rw [hcor, TauCeti.Subcoalgebra.groupLikeSetSpan_toSubmodule, Submodule.span_le]
        rintro _ ⟨g, _, rfl⟩
        let Tg : SimpleSubcoalgebra K C :=
          ⟨TauCeti.Subcoalgebra.groupLikeSpan g, isAtom_groupLikeSpan_local g⟩
        have hTg_ne : Tg ≠ S := fun h ↦ hex g (congrArg Subtype.val h).symm
        refine le_iSup₂ (f := fun (T : SimpleSubcoalgebra K C)
            (_ : T ∈ {T : SimpleSubcoalgebra K C | T ≠ S}) ↦ T.val.toSubmodule)
          Tg hTg_ne ?_
        exact TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan g
      have hS_le : S.val.toSubmodule ≤ (coradical K C).toSubmodule :=
        TauCeti.Subcoalgebra.toSubmodule_le_toSubmodule.mpr S.le_coradical
      have hSbot : S.val.toSubmodule = ⊥ :=
        disjoint_self.mp (hdisj.mono_right (hS_le.trans hle_iSup))
      exact S.property.1 (by
        ext c; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, hSbot, Submodule.mem_bot,
          TauCeti.Subcoalgebra.mem_bot])

/-- Every group-like coalgebra `G →₀ K` over a field `K` is pointed. -/
theorem isPointed_finsupp (G : Type*) : IsPointed K (G →₀ K) := by
  rw [isPointed_iff_coradical_eq_groupLikeSetSpan]
  refine le_antisymm ?_ groupLikeSetSpan_univ_le_coradical
  intro f _
  rw [TauCeti.Subcoalgebra.mem_groupLikeSetSpan]
  refine Finsupp.induction_linear f (zero_mem _) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂) fun g r ↦ ?_
  have hg : Finsupp.single g (1 : K) ∈
      Submodule.span K (Set.range (GroupLike.val (R := K) (A := G →₀ K))) :=
    Submodule.subset_span ⟨Finsupp.singleGroupLike K g, Finsupp.val_singleGroupLike K g⟩
  simpa [Finsupp.smul_single] using Submodule.smul_mem _ r hg

end CosimpleCosemisimple

/-! ### 2. Tensor kernels, wedge preimages, and wedge-exhaustion coradical bound -/

section TensorKernelAndWedge

variable {K : Type u} [Field K]

/-- Over a field `K`, the kernel of a tensor product of two linear maps `f ⊗ g` equals
`ker(f) ⊗ V₂ + V₁ ⊗ ker(g)` inside `V₁ ⊗[K] V₂`. -/
theorem ker_tensorProduct_map {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (f : V₁ →ₗ[K] W₁) (g : V₂ →ₗ[K] W₂) :
    LinearMap.ker (_root_.TensorProduct.map f g) =
      LinearMap.range ((LinearMap.ker f).subtype.rTensor V₂) ⊔
        LinearMap.range ((LinearMap.ker g).subtype.lTensor V₁) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro t ht
    rw [LinearMap.mem_ker] at ht
    obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl (LinearMap.ker f)
    obtain ⟨U₂, hU₂⟩ := Submodule.exists_isCompl (LinearMap.ker g)
    let πK₁ : V₁ →ₗ[K] LinearMap.ker f := (LinearMap.ker f).projectionOnto U₁ hU₁
    let πU₁ : V₁ →ₗ[K] U₁ := U₁.projectionOnto (LinearMap.ker f) hU₁.symm
    let πK₂ : V₂ →ₗ[K] LinearMap.ker g := (LinearMap.ker g).projectionOnto U₂ hU₂
    let πU₂ : V₂ →ₗ[K] U₂ := U₂.projectionOnto (LinearMap.ker g) hU₂.symm
    let k₁ : V₁ →ₗ[K] V₁ := (LinearMap.ker f).projection U₁ hU₁
    let p₁ : V₁ →ₗ[K] V₁ := U₁.projection (LinearMap.ker f) hU₁.symm
    let k₂ : V₂ →ₗ[K] V₂ := (LinearMap.ker g).projection U₂ hU₂
    let p₂ : V₂ →ₗ[K] V₂ := U₂.projection (LinearMap.ker g) hU₂.symm
    have hsum₁ : k₁ + p₁ = LinearMap.id :=
      Submodule.projection_add_projection_eq_id hU₁
    have hsum₂ : k₂ + p₂ = LinearMap.id :=
      Submodule.projection_add_projection_eq_id hU₂
    have hfk₁ : f ∘ₗ k₁ = 0 := by ext x; exact LinearMap.mem_ker.mp (πK₁ x).property
    have hgk₂ : g ∘ₗ k₂ = 0 := by ext y; exact LinearMap.mem_ker.mp (πK₂ y).property
    have hdecomp : t = k₁.rTensor V₂ t + _root_.TensorProduct.map p₁ k₂ t +
        _root_.TensorProduct.map p₁ p₂ t := by
      have h1 : _root_.TensorProduct.map (k₁ + p₁) (k₂ + p₂) t = t := by
        rw [hsum₁, hsum₂, _root_.TensorProduct.map_id, LinearMap.id_apply]
      have h2 : _root_.TensorProduct.map (k₁ + p₁) (k₂ + p₂) =
          k₁.rTensor V₂ + _root_.TensorProduct.map p₁ k₂ + _root_.TensorProduct.map p₁ p₂ := by
        refine _root_.TensorProduct.ext' fun x y ↦ ?_
        have hy : k₂ y + p₂ y = y := LinearMap.congr_fun hsum₂ y
        simp only [LinearMap.add_apply, _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
          _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add]
        have hkt : k₁ x ⊗ₜ[K] y = k₁ x ⊗ₜ[K] k₂ y + k₁ x ⊗ₜ[K] p₂ y := by
          rw [← _root_.TensorProduct.tmul_add, hy]
        rw [hkt]
        abel
      conv_lhs => rw [← h1, h2]
      rfl
    have hpp0 : _root_.TensorProduct.map p₁ p₂ t = 0 := by
      have hfg : _root_.TensorProduct.map f g (_root_.TensorProduct.map p₁ p₂ t) = 0 := by
        have hm1 : _root_.TensorProduct.map f g (k₁.rTensor V₂ t) = 0 := by
          rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
            hfk₁, _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
        have hm2 : _root_.TensorProduct.map f g (_root_.TensorProduct.map p₁ k₂ t) = 0 := by
          rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
            hgk₂, _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]
        have happly := congrArg (_root_.TensorProduct.map f g) hdecomp
        rw [ht, map_add, map_add, hm1, hm2, zero_add, zero_add] at happly
        exact happly.symm
      have hfU₁ : Function.Injective (f ∘ₗ U₁.subtype) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨x, hxU₁⟩ hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at hx
        have hmem : x ∈ LinearMap.ker f ⊓ U₁ := ⟨hx, hxU₁⟩
        rw [hU₁.inf_eq_bot, Submodule.mem_bot] at hmem
        exact (Submodule.mem_bot _).mpr (Subtype.ext hmem)
      have hgU₂ : Function.Injective (g ∘ₗ U₂.subtype) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨y, hyU₂⟩ hy
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at hy
        have hmem : y ∈ LinearMap.ker g ⊓ U₂ := ⟨hy, hyU₂⟩
        rw [hU₂.inf_eq_bot, Submodule.mem_bot] at hmem
        exact (Submodule.mem_bot _).mpr (Subtype.ext hmem)
      have hmap_eq : _root_.TensorProduct.map (f ∘ₗ U₁.subtype) (g ∘ₗ U₂.subtype)
          (_root_.TensorProduct.map πU₁ πU₂ t) = 0 := by
        rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
        have hp1 : f ∘ₗ p₁ = (f ∘ₗ U₁.subtype) ∘ₗ πU₁ := rfl
        have hp2 : g ∘ₗ p₂ = (g ∘ₗ U₂.subtype) ∘ₗ πU₂ := rfl
        rw [← hp1, ← hp2, _root_.TensorProduct.map_comp, LinearMap.comp_apply]
        exact hfg
      have hπ0 : _root_.TensorProduct.map πU₁ πU₂ t = 0 :=
        _root_.TensorProduct.map_injective_of_flat_flat _ _ hfU₁ hgU₂
          (hmap_eq.trans (map_zero _).symm)
      have hfac : _root_.TensorProduct.map p₁ p₂ t =
          _root_.TensorProduct.map U₁.subtype U₂.subtype
            (_root_.TensorProduct.map πU₁ πU₂ t) := by
        rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
        rfl
      rw [hfac, hπ0, map_zero]
    rw [hdecomp, hpp0, add_zero]
    refine Submodule.add_mem_sup ?_ ?_
    · refine ⟨πK₁.rTensor V₂ t, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl
    · refine ⟨_root_.TensorProduct.map p₁ πK₂ t, ?_⟩
      rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
        LinearMap.id_comp]; rfl
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.rTensor_def, ← LinearMap.comp_apply,
      ← _root_.TensorProduct.map_comp]
    have h0 : f ∘ₗ (LinearMap.ker f).subtype = 0 := by ext x; exact x.property
    rw [h0, _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.lTensor_def, ← LinearMap.comp_apply,
      ← _root_.TensorProduct.map_comp]
    have h0 : g ∘ₗ (LinearMap.ker g).subtype = 0 := by ext y; exact y.property
    rw [h0, _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]

variable {C : Type v} [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Preimage characterization of Sweedler's wedge product over a field `K`:
`U ∧ V = Δ⁻¹(U ⊗ C + C ⊗ V)`. -/
theorem wedge_eq_comap_comul (U V : Submodule K C) :
    wedge U V =
      (LinearMap.range (U.subtype.rTensor C) ⊔
        LinearMap.range (V.subtype.lTensor C)).comap (Coalgebra.comul (R := K)) := by
  rw [wedge_def, LinearMap.ker_comp, ker_tensorProduct_map]
  rw [Submodule.ker_mkQ, Submodule.ker_mkQ]

/-- If `D` is a subcoalgebra of `C` and `F : ℕ → Submodule K C` satisfies `F 0 ≤ D`,
`F (n + 1) ≤ F n ∧ D`, and `⨆ n, F n = ⊤`, then `coradical K C ≤ D`. -/
theorem coradical_le_of_iSup_wedge_eq_top (D : TauCeti.Subcoalgebra K C)
    (F : ℕ → Submodule K C) (hF0 : F 0 ≤ D.toSubmodule)
    (hFsucc : ∀ n, F (n + 1) ≤ wedge (F n) D.toSubmodule)
    (hFtop : ⨆ n, F n = ⊤) :
    coradical K C ≤ D := by
  classical
  let E : ℕ → TauCeti.Subcoalgebra K C := Nat.rec D fun _ prev ↦ prev.wedge D
  have hE0 : E 0 = D := rfl
  have hEsucc : ∀ n, E (n + 1) = (E n).wedge D := fun _ ↦ rfl
  have hEmono : Monotone E := monotone_nat_of_le_succ fun n ↦ (E n).le_wedge_left D
  have hFleE : ∀ n, F n ≤ (E n).toSubmodule := fun n ↦ by
    induction n with
    | zero => exact hF0
    | succ n ih =>
      rw [hEsucc, TauCeti.Subcoalgebra.wedge_toSubmodule]
      exact (hFsucc n).trans (wedge_mono ih le_rfl)
  have hEtop : ⨆ n, (E n).toSubmodule = ⊤ :=
    eq_top_iff.mpr (hFtop ▸ iSup_mono hFleE)
  rw [coradical_eq_iSup_simpleSubcoalgebra]
  refine iSup_le fun S ↦ ?_
  have _ : FiniteDimensional K S.val.toSubmodule :=
    Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S.val).symm
  have hex : ∃ n : ℕ, S.val ≤ E n := by
    let b := Module.Basis.ofVectorSpace K S.val.toSubmodule
    have hfin : ∀ i : Module.Basis.ofVectorSpaceIndex K S.val.toSubmodule,
        ∃ n : ℕ, (b i : C) ∈ (E n).toSubmodule := fun i ↦ by
      have hmem : (b i : C) ∈ ⨆ n, (E n).toSubmodule := hEtop.symm ▸ trivial
      exact (Submodule.mem_iSup_of_directed (fun n ↦ (E n).toSubmodule)
        (fun m n ↦ ⟨max m n, hEmono (le_max_left m n), hEmono (le_max_right m n)⟩)).mp hmem
    choose idx hidx using hfin
    have : Fintype (Module.Basis.ofVectorSpaceIndex K S.val.toSubmodule) := Fintype.ofFinite _
    let N : ℕ := Finset.univ.sup idx
    refine ⟨N, fun x hx ↦ ?_⟩
    have hx_eq : (⟨x, hx⟩ : S.val.toSubmodule) =
        ∑ i, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr ⟨x, hx⟩).symm
    have hxC : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : C) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg S.val.toSubmodule.subtype hx_eq
    rw [hxC]
    refine sum_mem fun i _ ↦ SMulMemClass.smul_mem _ ?_
    exact hEmono (Finset.le_sup (f := idx) (Finset.mem_univ i)) (hidx i)
  obtain ⟨n₀, hn₀⟩ := hex
  induction n₀ with
  | zero => exact hE0 ▸ hn₀
  | succ m ih =>
    rcases Classical.em (S.val ≤ E m) with hSm | hSm
    · exact ih hSm
    · exfalso
      have hnot_D : ¬ S.val ≤ D := fun hSD ↦ hSm (hSD.trans (hE0 ▸ hEmono (Nat.zero_le m)))
      have hinf_m : S.val ⊓ E m = ⊥ :=
        (S.property.le_iff.mp inf_le_left).resolve_right fun heq ↦ hSm (heq ▸ inf_le_right)
      have hinf_D : S.val ⊓ D = ⊥ :=
        (S.property.le_iff.mp inf_le_left).resolve_right fun heq ↦ hnot_D (heq ▸ inf_le_right)
      have hinj_m : Function.Injective ((E m).toSubmodule.mkQ ∘ₗ S.val.toSubmodule.subtype) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨x, hxS⟩ hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        have hm : x ∈ S.val ⊓ E m := ⟨hxS, hx⟩
        exact (Submodule.mem_bot _).mpr
          (Subtype.ext (TauCeti.Subcoalgebra.mem_bot.mp (hinf_m ▸ hm)))
      have hinj_D : Function.Injective (D.toSubmodule.mkQ ∘ₗ S.val.toSubmodule.subtype) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨x, hxS⟩ hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        have hm : x ∈ S.val ⊓ D := ⟨hxS, hx⟩
        exact (Submodule.mem_bot _).mpr
          (Subtype.ext (TauCeti.Subcoalgebra.mem_bot.mp (hinf_D ▸ hm)))
      obtain ⟨⟨x, hxS⟩, hx0⟩ := exists_ne (0 : S.val)
      obtain ⟨t, ht⟩ := S.val.comul_mem hxS
      have hx_wedge : x ∈ wedge (E m).toSubmodule D.toSubmodule := by
        have hm : x ∈ E (m + 1) := hn₀ hxS
        rwa [hEsucc, ← TauCeti.Subcoalgebra.mem_toSubmodule,
          TauCeti.Subcoalgebra.wedge_toSubmodule] at hm
      rw [wedge_def, LinearMap.mem_ker, LinearMap.comp_apply, ← ht, ← LinearMap.comp_apply,
        ← _root_.TensorProduct.map_comp] at hx_wedge
      have ht0 : t = 0 :=
        _root_.TensorProduct.map_injective_of_flat_flat _ _ hinj_m hinj_D
          (hx_wedge.trans (map_zero _).symm)
      have hcomul0 : Coalgebra.comul (R := K) x = 0 := by rw [← ht, ht0, map_zero]
      have hxC0 : x = 0 := by
        have h1 := congrArg (_root_.TensorProduct.lid K C)
          (Coalgebra.rTensor_counit_comul (R := K) x)
        rw [hcomul0, map_zero, map_zero] at h1
        simpa using h1.symm
      exact hx0 (Subtype.ext hxC0)

end TensorKernelAndWedge

end Coalgebra

/-! ### 3. Coideal pushforward, wedge pushforward, and Heyneman–Radford injectivity -/

namespace CoalgHom

/-- The image of a coideal under any coalgebra homomorphism over a commutative ring is a coideal. -/
theorem isCoideal_map {R : Type u} {C : Type v} {D : Type w} [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C] [AddCommGroup D] [Module R D] [Coalgebra R D]
    (f : C →ₗc[R] D) (I : Submodule R C) [I.IsCoideal] : (I.map f.toLinearMap).IsCoideal where
  counit_eq_zero := by
    rintro _ ⟨x, hxI, rfl⟩
    change Coalgebra.counit (R := R) (f x) = 0
    rw [CoalgHomClass.counit_comp_apply f x]
    exact Submodule.IsCoideal.counit_eq_zero hxI
  map_mkQ_comul_eq_zero := by
    rintro _ ⟨x, hxI, rfl⟩
    let J : Submodule R D := I.map f.toLinearMap
    have hker : I ≤ LinearMap.ker (J.mkQ ∘ₗ f.toLinearMap) := fun u hu ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem hu
    let g : (C ⧸ I) →ₗ[R] (D ⧸ J) := I.liftQ (J.mkQ ∘ₗ f.toLinearMap) hker
    have hfac : J.mkQ ∘ₗ f.toLinearMap = g ∘ₗ I.mkQ := (I.liftQ_mkQ _ hker).symm
    change _root_.TensorProduct.map J.mkQ J.mkQ (Coalgebra.comul (R := R) (f x)) = 0
    rw [← CoalgHomClass.map_comp_comul_apply f x, ← LinearMap.comp_apply,
      ← _root_.TensorProduct.map_comp]
    change (_root_.TensorProduct.map (J.mkQ ∘ₗ f.toLinearMap) (J.mkQ ∘ₗ f.toLinearMap))
      (Coalgebra.comul (R := R) x) = 0
    rw [hfac, _root_.TensorProduct.map_comp, LinearMap.comp_apply,
      Submodule.IsCoideal.map_mkQ_comul_eq_zero hxI, map_zero]

/-- For any coalgebra homomorphism `f : C →ₗc[K] D` over a field `K`,
`f(U ∧ V) ≤ f(U) ∧ f(V)`. -/
theorem map_wedge_le {K : Type u} {C : Type v} {D : Type w} [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] [AddCommGroup D] [Module K D] [Coalgebra K D]
    (f : C →ₗc[K] D) (U V : Submodule K C) :
    (Coalgebra.wedge U V).map f.toLinearMap ≤
      Coalgebra.wedge (U.map f.toLinearMap) (V.map f.toLinearMap) := by
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, Coalgebra.mem_wedge_iff_forall_convMul_eq_zero] at hc
  change f c ∈ Coalgebra.wedge (U.map f.toLinearMap) (V.map f.toLinearMap)
  rw [Coalgebra.mem_wedge_iff_forall_convMul_eq_zero]
  intro α hα β hβ
  have hα' : f.convPrecomp α ∈ Coalgebra.convAnnihilator (R := K) (U : Set C) :=
    Coalgebra.mem_convAnnihilator.mpr fun u hu ↦
      Coalgebra.mem_convAnnihilator.mp hα (f u) (Submodule.mem_map_of_mem hu)
  have hβ' : f.convPrecomp β ∈ Coalgebra.convAnnihilator (R := K) (V : Set C) :=
    Coalgebra.mem_convAnnihilator.mpr fun v hv ↦
      Coalgebra.mem_convAnnihilator.mp hβ (f v) (Submodule.mem_map_of_mem hv)
  have hmul : (f.convPrecomp α * f.convPrecomp β).ofConv c = (α * β).ofConv (f c) := by
    rw [← map_mul]; rfl
  rw [← hmul]
  exact hc _ hα' _ hβ'

private lemma coradicalFiltration_succ_eq_wedge_left {K : Type u} {C : Type v} [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] (n : ℕ) :
    Coalgebra.coradicalFiltration K C (n + 1) =
      (Coalgebra.coradical K C).wedge (Coalgebra.coradicalFiltration K C n) := by
  induction n with
  | zero => rw [Coalgebra.coradicalFiltration_succ, Coalgebra.coradicalFiltration_zero]
  | succ n ih =>
    conv_lhs =>
      rw [Coalgebra.coradicalFiltration_succ, ih, TauCeti.Subcoalgebra.wedge_assoc,
        ← Coalgebra.coradicalFiltration_succ]

private lemma mem_range_map_subtype_of_mem_rTensor_and_lTensor {K : Type u} {Q : Type*} [Field K]
    [AddCommGroup Q] [Module K Q] (N : Submodule K Q) {z : Q ⊗[K] Q}
    (hL : z ∈ LinearMap.range (N.subtype.rTensor Q))
    (hR : z ∈ LinearMap.range (N.subtype.lTensor Q)) :
    z ∈ LinearMap.range (_root_.TensorProduct.map N.subtype N.subtype) := by
  obtain ⟨R, hRcompl⟩ := Submodule.exists_isCompl N
  let πN : Q →ₗ[K] N := N.projectionOnto R hRcompl
  let pN : Q →ₗ[K] Q := N.projection R hRcompl
  let pR : Q →ₗ[K] Q := R.projection N hRcompl.symm
  have hsum : pN + pR = LinearMap.id :=
    Submodule.projection_add_projection_eq_id hRcompl
  have hpR_N : pR ∘ₗ N.subtype = 0 := by
    ext x; exact Submodule.projection_apply_right hRcompl.symm x
  have hz1 : pR.rTensor Q z = 0 := by
    obtain ⟨w, rfl⟩ := hL
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hpR_N, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  have hz2 : pR.lTensor Q z = 0 := by
    obtain ⟨w, rfl⟩ := hR
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hpR_N, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  have heq : _root_.TensorProduct.map pN pN z = z := by
    have hid : _root_.TensorProduct.map (pN + pR) (pN + pR) z = z := by
      rw [hsum, _root_.TensorProduct.map_id, LinearMap.id_apply]
    have hsplit : _root_.TensorProduct.map (pN + pR) (pN + pR) =
        _root_.TensorProduct.map pN pN + pR.rTensor Q + _root_.TensorProduct.map pN pR := by
      refine _root_.TensorProduct.ext' fun x y ↦ ?_
      have hy : pN y + pR y = y := LinearMap.congr_fun hsum y
      simp only [LinearMap.add_apply, _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add]
      have hpt : pR x ⊗ₜ[K] y = pR x ⊗ₜ[K] pN y + pR x ⊗ₜ[K] pR y := by
        rw [← _root_.TensorProduct.tmul_add, hy]
      rw [hpt]
      abel
    have hz3 : _root_.TensorProduct.map pN pR z = 0 := by
      have hfac : _root_.TensorProduct.map pN pR = pN.rTensor Q ∘ₗ pR.lTensor Q := by
        rw [LinearMap.rTensor_def, LinearMap.lTensor_def, ← _root_.TensorProduct.map_comp,
          LinearMap.comp_id, LinearMap.id_comp]
      rw [hfac, LinearMap.comp_apply, hz2, map_zero]
    rw [hsplit, LinearMap.add_apply, LinearMap.add_apply, hz1, hz3, add_zero, add_zero] at hid
    exact hid
  refine ⟨_root_.TensorProduct.map πN πN z, ?_⟩
  rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
  have hpN_eq : N.subtype ∘ₗ πN = pN := rfl
  rw [hpN_eq]
  exact heq

/-- **Heyneman–Radford coalgebra injectivity theorem**: a coalgebra homomorphism `F : C →ₗc[K] D`
over a field `K` is injective if and only if it is injective on `coradicalFiltration K C 1`. -/
theorem injective_iff_injOn_coradicalFiltration_one {K : Type u} {C : Type v} {D : Type w}
    [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
    [AddCommGroup D] [Module K D] [Coalgebra K D] (F : C →ₗc[K] D) :
    Function.Injective F ↔
      Set.InjOn F ((Coalgebra.coradicalFiltration K C 1 : TauCeti.Subcoalgebra K C) : Set C) := by
  constructor
  · exact fun h ↦ h.injOn
  · intro hinj1
    let KF : Submodule K C := LinearMap.ker F.toLinearMap
    have hK1 : KF ⊓ (Coalgebra.coradicalFiltration K C 1).toSubmodule = ⊥ := by
      refine eq_bot_iff.mpr fun x ⟨hxK, hx1⟩ ↦ (Submodule.mem_bot K).mpr ?_
      have hFx : F x = F 0 := by rw [map_zero]; exact LinearMap.mem_ker.mp hxK
      exact hinj1 hx1 (zero_mem _) hFx
    have hKn : ∀ n : ℕ,
        KF ⊓ (Coalgebra.coradicalFiltration K C (n + 1)).toSubmodule = ⊥ := fun n ↦ by
      induction n with
      | zero => exact hK1
      | succ n ih =>
        refine eq_bot_iff.mpr fun x ⟨hxK, hx2⟩ ↦ (Submodule.mem_bot K).mpr ?_
        let C₀ := (Coalgebra.coradical K C).toSubmodule
        let Cn := (Coalgebra.coradicalFiltration K C (n + 1)).toSubmodule
        have hC0Cn : C₀ ≤ Cn := by
          have h := Coalgebra.coradicalFiltration_mono K C (Nat.zero_le (n + 1))
          rwa [Coalgebra.coradicalFiltration_zero] at h
        let t := Coalgebra.comul (R := K) x
        have ht1 : t ∈ LinearMap.range (Cn.subtype.rTensor C) ⊔
            LinearMap.range (C₀.subtype.lTensor C) := by
          have hx' : x ∈ Coalgebra.wedge Cn C₀ := by
            rwa [Coalgebra.coradicalFiltration_succ, TauCeti.Subcoalgebra.wedge_toSubmodule] at hx2
          rwa [Coalgebra.wedge_eq_comap_comul, Submodule.mem_comap] at hx'
        have ht2 : t ∈ LinearMap.range (C₀.subtype.rTensor C) ⊔
            LinearMap.range (Cn.subtype.lTensor C) := by
          have hx' : x ∈ Coalgebra.wedge C₀ Cn := by
            rw [coradicalFiltration_succ_eq_wedge_left, TauCeti.Subcoalgebra.wedge_toSubmodule]
              at hx2
            exact hx2
          rwa [Coalgebra.wedge_eq_comap_comul, Submodule.mem_comap] at hx'
        have ht3 : t ∈ LinearMap.range (KF.subtype.rTensor C) ⊔
            LinearMap.range (KF.subtype.lTensor C) := by
          rw [← Coalgebra.ker_tensorProduct_map F.toLinearMap F.toLinearMap, LinearMap.mem_ker]
          change _root_.TensorProduct.map F.toLinearMap F.toLinearMap
            (Coalgebra.comul (R := K) x) = 0
          have hFx0 : F x = 0 := LinearMap.mem_ker.mp hxK
          rw [CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply F x,
            hFx0, map_zero]
        let Q := C ⧸ C₀
        let q : C →ₗ[K] Q := C₀.mkQ
        let N : Submodule K Q := Cn.map q
        let L : Submodule K Q := KF.map q
        let z : Q ⊗[K] Q := _root_.TensorProduct.map q q t
        have hzL : z ∈ LinearMap.range (N.subtype.rTensor Q) := by
          obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ht1
          have hv0 : _root_.TensorProduct.map q q v = 0 := by
            obtain ⟨w, rfl⟩ := hv
            rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
            have h0 : q ∘ₗ C₀.subtype = 0 := by
              ext y
              exact (Submodule.Quotient.mk_eq_zero C₀).mpr y.property
            rw [h0, _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]
          have huN : _root_.TensorProduct.map q q u ∈ LinearMap.range (N.subtype.rTensor Q) := by
            obtain ⟨w, rfl⟩ := hu
            let qN : Cn →ₗ[K] N :=
              { toFun := fun y ↦ ⟨q y.val, Submodule.mem_map_of_mem y.property⟩
                map_add' := fun _ _ ↦ Subtype.ext (map_add q _ _)
                map_smul' := fun _ _ ↦ Subtype.ext (map_smul q _ _) }
            refine ⟨_root_.TensorProduct.map qN q w, ?_⟩
            rw [LinearMap.rTensor_def, LinearMap.rTensor_def, ← LinearMap.comp_apply,
              ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
              ← _root_.TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
            rfl
          simpa [z, ← huv, map_add, hv0] using huN
        have hzR : z ∈ LinearMap.range (N.subtype.lTensor Q) := by
          obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ht2
          have hu0 : _root_.TensorProduct.map q q u = 0 := by
            obtain ⟨w, rfl⟩ := hu
            rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
            have h0 : q ∘ₗ C₀.subtype = 0 := by
              ext y
              exact (Submodule.Quotient.mk_eq_zero C₀).mpr y.property
            rw [h0, _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
          have hvN : _root_.TensorProduct.map q q v ∈ LinearMap.range (N.subtype.lTensor Q) := by
            obtain ⟨w, rfl⟩ := hv
            let qN : Cn →ₗ[K] N :=
              { toFun := fun y ↦ ⟨q y.val, Submodule.mem_map_of_mem y.property⟩
                map_add' := fun _ _ ↦ Subtype.ext (map_add q _ _)
                map_smul' := fun _ _ ↦ Subtype.ext (map_smul q _ _) }
            refine ⟨_root_.TensorProduct.map q qN w, ?_⟩
            rw [LinearMap.lTensor_def, LinearMap.lTensor_def, ← LinearMap.comp_apply,
              ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
              ← _root_.TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
            rfl
          simpa [z, ← huv, map_add, hu0] using hvN
        have hzKill : _root_.TensorProduct.map L.mkQ L.mkQ z = 0 := by
          obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ht3
          have hLqK : (L.mkQ ∘ₗ q) ∘ₗ KF.subtype = 0 := by
            ext y
            simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
              LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.mem_map_of_mem y.property
          have hcomp : _root_.TensorProduct.map L.mkQ L.mkQ ∘ₗ _root_.TensorProduct.map q q =
              _root_.TensorProduct.map (L.mkQ ∘ₗ q) (L.mkQ ∘ₗ q) :=
            (_root_.TensorProduct.map_comp _ _ _ _).symm
          have hu0 : _root_.TensorProduct.map (L.mkQ ∘ₗ q) (L.mkQ ∘ₗ q) u = 0 := by
            obtain ⟨w, rfl⟩ := hu
            rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
              hLqK, _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
          have hv0 : _root_.TensorProduct.map (L.mkQ ∘ₗ q) (L.mkQ ∘ₗ q) v = 0 := by
            obtain ⟨w, rfl⟩ := hv
            rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
              hLqK, _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]
          change (_root_.TensorProduct.map L.mkQ L.mkQ ∘ₗ _root_.TensorProduct.map q q) t = 0
          rw [hcomp, ← huv, map_add, hu0, hv0, add_zero]
        obtain ⟨w, hw⟩ := mem_range_map_subtype_of_mem_rTensor_and_lTensor N hzL hzR
        have hinjNL : Function.Injective (L.mkQ ∘ₗ N.subtype) := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          rintro ⟨y, hyN⟩ hy
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
          obtain ⟨a, haCn, rfl⟩ := hyN
          obtain ⟨b, hbKF, hba⟩ := hy
          have hsub : b - a ∈ C₀ :=
            (Submodule.Quotient.eq C₀).mp hba
          have hbCn : b ∈ Cn := by
            have := Cn.add_mem (hC0Cn hsub) haCn
            simpa using this
          have hb0 : b = 0 := (Submodule.mem_bot K).mp (ih ▸ ⟨hbKF, hbCn⟩)
          have hq0 : q b = 0 := by rw [hb0, map_zero]
          have hqa : q a = 0 := hba.symm.trans hq0
          exact (Submodule.mem_bot _).mpr (Subtype.ext hqa)
        have hw0 : w = 0 := by
          have h0 :
              _root_.TensorProduct.map (L.mkQ ∘ₗ N.subtype) (L.mkQ ∘ₗ N.subtype) w = 0 := by
            rw [_root_.TensorProduct.map_comp, LinearMap.comp_apply, hw, hzKill]
          exact _root_.TensorProduct.map_injective_of_flat_flat _ _ hinjNL hinjNL
            (h0.trans (map_zero _).symm)
        have hz0 : z = 0 := by rw [← hw, hw0, map_zero]
        have hx1 : x ∈ (Coalgebra.coradicalFiltration K C 1).toSubmodule := by
          rw [Coalgebra.coradicalFiltration_succ, Coalgebra.coradicalFiltration_zero,
            TauCeti.Subcoalgebra.wedge_toSubmodule, Coalgebra.wedge_def, LinearMap.mem_ker,
            LinearMap.comp_apply]
          exact hz0
        exact (Submodule.mem_bot K).mp (hK1 ▸ ⟨hxK, hx1⟩)
    change Function.Injective F.toLinearMap
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun x hxK ↦ (Submodule.mem_bot K).mpr ?_
    have hmem : x ∈ ⨆ n : ℕ, Coalgebra.coradicalFiltration K C n :=
      (Coalgebra.iSup_coradicalFiltration_eq_top K C).symm ▸ trivial
    obtain ⟨n, hn⟩ := (TauCeti.Subcoalgebra.mem_iSup_of_directed
      (fun m k ↦ ⟨max m k, Coalgebra.coradicalFiltration_mono K C (le_max_left m k),
        Coalgebra.coradicalFiltration_mono K C (le_max_right m k)⟩)).mp hmem
    have hn1 : x ∈ (Coalgebra.coradicalFiltration K C (n + 1)).toSubmodule :=
      Coalgebra.coradicalFiltration_mono K C (Nat.le_succ n) hn
    exact (Submodule.mem_bot K).mp ((hKn n) ▸ ⟨hxK, hn1⟩)

end CoalgHom

/-! ### 4. Closure properties of pointed coalgebras and `Coalgebra.pointedPart` -/

namespace Coalgebra

section PointedClosure

variable {K : Type u} {C : Type v} {D : Type w} [Field K]
  [AddCommGroup C] [Module K C] [Coalgebra K C]
  [AddCommGroup D] [Module K D] [Coalgebra K D]

/-- For every surjective coalgebra homomorphism `f : C →ₗc[K] D` over a field `K`,
`coradical K D ≤ (coradical K C).map f`. -/
theorem coradical_le_map_of_surjective {f : C →ₗc[K] D} (hf : Function.Surjective f) :
    coradical K D ≤ (coradical K C).map f := by
  let D₀ := (coradical K C).map f
  let F : ℕ → Submodule K D := fun n ↦ ((coradicalFiltration K C n).map f).toSubmodule
  refine coradical_le_of_iSup_wedge_eq_top D₀ F
    (by simp [D₀, F, coradicalFiltration_zero]) (fun n ↦ ?_) ?_
  · dsimp only [F, D₀]
    rw [coradicalFiltration_succ, TauCeti.Subcoalgebra.map_toSubmodule,
      TauCeti.Subcoalgebra.wedge_toSubmodule]
    exact CoalgHom.map_wedge_le f _ _
  · refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    have hmem : x ∈ ⨆ n : ℕ, coradicalFiltration K C n :=
      (iSup_coradicalFiltration_eq_top K C).symm ▸ trivial
    obtain ⟨n, hn⟩ := (TauCeti.Subcoalgebra.mem_iSup_of_directed
      (fun m k ↦ ⟨max m k, coradicalFiltration_mono K C (le_max_left m k),
        coradicalFiltration_mono K C (le_max_right m k)⟩)).mp hmem
    exact Submodule.mem_iSup_of_mem n (TauCeti.Subcoalgebra.mem_map_of_mem f hn)

/-- Every subcoalgebra of a pointed coalgebra over a field `K` is pointed. -/
theorem IsPointed.subcoalgebra (hC : IsPointed K C) (E : TauCeti.Subcoalgebra K C) :
    IsPointed K E := by
  rw [isPointed_def]
  intro S
  have hatom : IsAtom (S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E)) := by
    have hcos : IsCosimple K S.val := (isCosimple_subcoalgebra_iff_isAtom S.val).mpr S.property
    let φ : S.val →ₗc[K] (S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E)) :=
      PaperLib.CoalgHom.codRestrict
        ((PaperLib.Subcoalgebra.subtypeCoalgHom E).comp
          (PaperLib.Subcoalgebra.subtypeCoalgHom S.val))
        (S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E))
        fun x ↦ by
          rw [CoalgHom.comp_apply]
          exact TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom E)
            ((PaperLib.Subcoalgebra.subtypeCoalgHom_apply S.val x).symm ▸ x.property)
    let e : S.val ≃ₗc[K] (S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E)) :=
      CoalgEquiv.ofBijective (f := φ)
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext (by
          have := congrArg Subtype.val h
          simpa [φ, PaperLib.CoalgHom.coe_codRestrict_apply,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using this)),
         fun ⟨c, hc⟩ ↦ by
          obtain ⟨y, hyS, rfl⟩ := TauCeti.Subcoalgebra.mem_map.mp hc
          exact ⟨⟨y, hyS⟩, Subtype.ext (by
            simp [φ, PaperLib.CoalgHom.coe_codRestrict_apply,
              PaperLib.Subcoalgebra.subtypeCoalgHom_apply])⟩⟩
    rw [← isCosimple_subcoalgebra_iff_isAtom]
    have _ : Nontrivial S.val := ((isCosimple_def K S.val).mp hcos).1
    have _ : Nontrivial (S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E)) :=
      e.symm.toEquiv.nontrivial
    refine ⟨inferInstance, fun T ↦ ?_⟩
    have hpre : T.map e.symm.toCoalgHom = ⊥ ∨ T.map e.symm.toCoalgHom = ⊤ :=
      ((isCosimple_def K S.val).mp hcos).2 _
    rcases hpre with hbot | htop
    · left; ext x; rw [TauCeti.Subcoalgebra.mem_bot]
      refine ⟨fun hxT ↦ ?_, fun hx0 ↦ hx0 ▸ zero_mem T⟩
      have hm := TauCeti.Subcoalgebra.mem_map_of_mem e.symm.toCoalgHom hxT
      rw [hbot, TauCeti.Subcoalgebra.mem_bot] at hm
      exact e.symm.injective (hm.trans (map_zero e.symm).symm)
    · right; ext x; simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
      have hm : e.symm x ∈ T.map e.symm.toCoalgHom := htop.symm ▸ TauCeti.Subcoalgebra.mem_top _
      obtain ⟨y, hyT, hyx⟩ := TauCeti.Subcoalgebra.mem_map.mp hm
      exact (e.symm.injective hyx) ▸ hyT
  have heq : Module.finrank K S.val =
      Module.finrank K (S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E)) := by
    let eL : S.val.toSubmodule ≃ₗ[K]
        (S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E)).toSubmodule :=
      (LinearEquiv.ofInjective
        ((PaperLib.Subcoalgebra.subtypeCoalgHom E).toLinearMap ∘ₗ S.val.toSubmodule.subtype)
        ((PaperLib.Subcoalgebra.subtypeCoalgHom_injective E).comp Subtype.val_injective)).trans
        (LinearEquiv.ofEq _ _ (by
          ext c
          simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.subtype_apply,
            CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
            TauCeti.Subcoalgebra.mem_toSubmodule, TauCeti.Subcoalgebra.mem_map]
          exact ⟨fun ⟨⟨y, hy⟩, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩⟩))
    rw [← (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S.val).finrank_eq,
      ← (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv
        (S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E))).finrank_eq,
      eL.finrank_eq]
  rw [heq]
  exact (isPointed_def K C).mp hC ⟨S.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom E), hatom⟩

/-- If `C` is pointed and `f : C →ₗc[K] D` is surjective, then
`coradical K D = (coradical K C).map f` and `D` is pointed. -/
theorem coradical_eq_map_of_surjective_of_isPointed (hC : IsPointed K C) {f : C →ₗc[K] D}
    (hf : Function.Surjective f) :
    coradical K D = (coradical K C).map f := by
  refine le_antisymm (coradical_le_map_of_surjective hf) ?_
  rw [coradical_eq_groupLikeSetSpan_of_isPointed hC]
  refine TauCeti.Subcoalgebra.map_le_iff.mpr fun c hc ↦ ?_
  rw [TauCeti.Subcoalgebra.mem_groupLikeSetSpan] at hc
  have hle : Submodule.span K (GroupLike.val '' (Set.univ : Set (GroupLike K C))) ≤
      (coradical K D).toSubmodule.comap f.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨g, _, rfl⟩
    change f (g : C) ∈ coradical K D
    exact groupLikeSetSpan_univ_le_coradical
      (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan (g := ⟨f g, g.isGroupLikeElem_val.map f⟩)
        trivial)
  exact hle hc

/-- Every surjective coalgebra image of a pointed coalgebra over a field `K` is pointed. -/
theorem IsPointed.of_surjective (hC : IsPointed K C) {f : C →ₗc[K] D}
    (hf : Function.Surjective f) : IsPointed K D := by
  rw [isPointed_iff_coradical_eq_groupLikeSetSpan]
  refine le_antisymm ?_ groupLikeSetSpan_univ_le_coradical
  rw [coradical_eq_map_of_surjective_of_isPointed hC hf,
    coradical_eq_groupLikeSetSpan_of_isPointed hC]
  refine TauCeti.Subcoalgebra.map_le_iff.mpr fun c hc ↦ ?_
  rw [TauCeti.Subcoalgebra.mem_groupLikeSetSpan] at hc
  have hle : Submodule.span K (GroupLike.val '' (Set.univ : Set (GroupLike K C))) ≤
      (TauCeti.Subcoalgebra.groupLikeSetSpan (Set.univ : Set (GroupLike K D))).toSubmodule.comap
        f.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨g, _, rfl⟩
    exact TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan
      (g := ⟨f g, g.isGroupLikeElem_val.map f⟩) trivial
  exact hle hc

/-- If `C` admits an exhaustive `ℕ`-grading `G : ℕ → Submodule K C` whose degree-`0` piece is
contained in the span of group-likes and whose comultiplication is graded, then `C` is pointed and
`(coradical K C).toSubmodule ≤ G 0` whenever `G 0` is a subcoalgebra. -/
theorem IsPointed.of_graded (G : ℕ → Submodule K C)
    (hGtop : ⨆ n : ℕ, G n = ⊤)
    (hG0 : G 0 ≤
      (TauCeti.Subcoalgebra.groupLikeSetSpan (Set.univ : Set (GroupLike K C))).toSubmodule)
    (hGcomul : ∀ (n : ℕ) {c : C}, c ∈ G n →
      Coalgebra.comul (R := K) c ∈
        ∑ ij ∈ Finset.antidiagonal n,
          LinearMap.range (_root_.TensorProduct.mapIncl (G ij.1) (G ij.2))) :
    IsPointed K C := by
  rw [isPointed_iff_coradical_eq_groupLikeSetSpan]
  refine le_antisymm ?_ groupLikeSetSpan_univ_le_coradical
  let D₀ := TauCeti.Subcoalgebra.groupLikeSetSpan (Set.univ : Set (GroupLike K C))
  let F : ℕ → Submodule K C := fun n ↦ ⨆ (k : ℕ) (_ : k ≤ n), G k
  have hF0 : F 0 ≤ D₀.toSubmodule := by
    refine iSup₂_le fun k hk ↦ ?_
    rw [Nat.le_zero.mp hk]
    exact hG0
  have hFtop : ⨆ n, F n = ⊤ := eq_top_iff.mpr <| hGtop ▸ iSup_le fun k ↦
    (le_iSup₂ (f := fun (j : ℕ) (_ : j ≤ k) ↦ G j) k le_rfl).trans (le_iSup F k)
  refine coradical_le_of_iSup_wedge_eq_top D₀ F hF0 (fun n ↦ iSup₂_le fun k hk c hc ↦ ?_) hFtop
  rw [wedge_def, LinearMap.mem_ker, LinearMap.comp_apply]
  have hmem := hGcomul k hc
  have hle_ker : ∀ ij ∈ Finset.antidiagonal k,
      LinearMap.range (_root_.TensorProduct.mapIncl (G ij.1) (G ij.2)) ≤
      LinearMap.ker (_root_.TensorProduct.map (F n).mkQ D₀.toSubmodule.mkQ) := by
    rintro ⟨i, j⟩ hij
    have hsum : i + j = k := Finset.mem_antidiagonal.mp hij
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker, _root_.TensorProduct.mapIncl, ← LinearMap.comp_apply,
      ← _root_.TensorProduct.map_comp]
    cases j with
    | zero =>
      have hkill : D₀.toSubmodule.mkQ ∘ₗ (G 0).subtype = 0 := by
        ext x
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
          LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
        exact hG0 x.property
      rw [hkill, _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]
    | succ m =>
      have h1 : i ≤ n := by omega
      have hkill : (F n).mkQ ∘ₗ (G i).subtype = 0 := by
        ext x
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
          LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
        exact le_iSup₂ (f := fun (j : ℕ) (_ : j ≤ n) ↦ G j) i h1 x.property
      rw [hkill, _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
  have hsum_le : ∀ s : Finset (ℕ × ℕ),
      (∀ ij ∈ s, LinearMap.range (_root_.TensorProduct.mapIncl (G ij.1) (G ij.2)) ≤
        LinearMap.ker (_root_.TensorProduct.map (F n).mkQ D₀.toSubmodule.mkQ)) →
      (∑ ij ∈ s, LinearMap.range (_root_.TensorProduct.mapIncl (G ij.1) (G ij.2))) ≤
        LinearMap.ker (_root_.TensorProduct.map (F n).mkQ D₀.toSubmodule.mkQ) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      rw [Finset.sum_empty, Submodule.zero_eq_bot]
      exact bot_le
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, Submodule.add_eq_sup]
      exact sup_le (hs a (Finset.mem_insert_self a s))
        (ih fun ij hij ↦ hs ij (Finset.mem_insert_of_mem hij))
  exact LinearMap.mem_ker.mp (hsum_le (Finset.antidiagonal k) hle_ker hmem)

variable (K C) in
/-- Every cocommutative coalgebra over an algebraically closed field `K` is pointed. -/
theorem IsPointed.of_isCocomm_isAlgClosed [IsAlgClosed K] [Coalgebra.IsCocomm K C] :
    IsPointed K C := by
  rw [isPointed_def]
  intro S
  have hcomm_S : ∀ x : S.val,
      _root_.TensorProduct.comm K S.val S.val (Coalgebra.comul (R := K) x) =
        Coalgebra.comul (R := K) x := fun x ↦ by
    apply _root_.TensorProduct.map_injective_of_flat_flat
      (PaperLib.Subcoalgebra.subtypeCoalgHom S.val).toLinearMap
      (PaperLib.Subcoalgebra.subtypeCoalgHom S.val).toLinearMap
      (PaperLib.Subcoalgebra.subtypeCoalgHom_injective S.val)
      (PaperLib.Subcoalgebra.subtypeCoalgHom_injective S.val)
    have hnat : _root_.TensorProduct.map (PaperLib.Subcoalgebra.subtypeCoalgHom S.val).toLinearMap
        (PaperLib.Subcoalgebra.subtypeCoalgHom S.val).toLinearMap ∘ₗ
          (_root_.TensorProduct.comm K S.val S.val).toLinearMap =
        (_root_.TensorProduct.comm K C C).toLinearMap ∘ₗ
          _root_.TensorProduct.map (PaperLib.Subcoalgebra.subtypeCoalgHom S.val).toLinearMap
            (PaperLib.Subcoalgebra.subtypeCoalgHom S.val).toLinearMap := by
      ext a b; rfl
    have h1 := LinearMap.congr_fun hnat (Coalgebra.comul (R := K) x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
    rw [h1, CoalgHom.toLinearMap_eq_ofClass,
      CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom S.val) x,
      Coalgebra.comm_comul K]
  let A := TauCeti.ConvolutionDual K S.val
  have hmul_comm : ∀ f g : A, f * g = g * f := fun f g ↦ by
    apply WithConv.ext; ext x
    have hc : LinearMap.mul' K K (_root_.TensorProduct.map f.ofConv g.ofConv
          (Coalgebra.comul (R := K) x)) =
        LinearMap.mul' K K (_root_.TensorProduct.map g.ofConv f.ofConv
          (_root_.TensorProduct.comm K S.val S.val (Coalgebra.comul (R := K) x))) := by
      have hlin : LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map f.ofConv g.ofConv =
          LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map g.ofConv f.ofConv ∘ₗ
            (_root_.TensorProduct.comm K S.val S.val).toLinearMap := by
        ext a b; simp [mul_comm]
      exact LinearMap.congr_fun hlin (Coalgebra.comul (R := K) x)
    rw [hcomm_S] at hc
    exact hc
  let instCommRingA : CommRing A := { (inferInstance : Ring A) with mul_comm := hmul_comm }
  have hfieldA : IsField A := by
    refine ⟨exists_pair_ne A, hmul_comm, fun {a} ha ↦ ?_⟩
    have hspan_ne : Ideal.span ({a} : Set A) ≠ ⊥ := fun hbot ↦
      ha ((Submodule.mem_bot A).mp (hbot ▸ Ideal.subset_span (Set.mem_singleton a)))
    have h2 : (Ideal.span ({a} : Set A)).IsTwoSided :=
      ⟨fun {x} r hx ↦ by rw [hmul_comm]; exact Ideal.mul_mem_left _ r hx⟩
    have htop : Ideal.span ({a} : Set A) = ⊤ :=
      ((isSimpleRing_iff_isTwoSided_imp.mp (inferInstance : IsSimpleRing A)).2 _ h2).resolve_left
        hspan_ne
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (htop.symm ▸ Submodule.mem_top : (1 : A) ∈ _)
    exact ⟨b, (hmul_comm b a).symm.trans hb⟩
  let _ : Field A := hfieldA.toField
  let instAlgKA : Algebra K A := inferInstance
  have hfinA : FiniteDimensional K A :=
    Module.Finite.equiv (WithConv.linearEquiv K (Module.Dual K S.val)).symm
  have hsurj : Function.Surjective (algebraMap K A) := fun a ↦ by
    have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
    have hirr : Irreducible (minpoly K a) := minpoly.irreducible hint
    have hdeg : (minpoly K a).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible K hirr
    have hmon := minpoly.monic hint
    have hnat : (minpoly K a).natDegree = 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some hdeg
    have hc1 : (minpoly K a).coeff 1 = 1 := by
      rw [← hnat]; exact hmon.leadingCoeff
    have hlin : minpoly K a = Polynomial.X + Polynomial.C ((minpoly K a).coeff 0) := by
      have heq := Polynomial.eq_X_add_C_of_degree_le_one hdeg.le
      rwa [hc1, map_one, one_mul] at heq
    refine ⟨-((minpoly K a).coeff 0), ?_⟩
    have h0 : Polynomial.aeval a (minpoly K a) = 0 := minpoly.aeval K a
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_right (add_comm a _ ▸ h0)).symm
  have hfin1 : Module.finrank K A = 1 := by
    let e : K ≃ₗ[K] A :=
      LinearEquiv.ofBijective (Algebra.linearMap K A)
        ⟨(algebraMap K A).injective, hsurj⟩
    rw [← e.finrank_eq, Module.finrank_self]
  have hdual : Module.finrank K S.val = Module.finrank K A := by
    rw [← Subspace.dual_finrank_eq (K := K) (V := S.val),
      ← (WithConv.linearEquiv K (Module.Dual K S.val)).finrank_eq]
  rw [hdual, hfin1]

variable (K C)

/-- The **pointed part** `pointedPart K C` of a `K`-coalgebra `C`: the supremum of all pointed
subcoalgebras of `C`. -/
noncomputable def pointedPart : TauCeti.Subcoalgebra K C :=
  sSup {E : TauCeti.Subcoalgebra K C | IsPointed K E}

/-- Definitional unfolding of `Coalgebra.pointedPart`. -/
theorem pointedPart_def :
    pointedPart K C = sSup {E : TauCeti.Subcoalgebra K C | IsPointed K E} := (rfl)

/-- The pointed part `pointedPart K C` of any `K`-coalgebra `C` is itself pointed. -/
theorem isPointed_pointedPart : IsPointed K (pointedPart K C) := by
  let S : Set (TauCeti.Subcoalgebra K C) := {E : TauCeti.Subcoalgebra K C | IsPointed K E}
  let P := pointedPart K C
  let hincl : ∀ E : S, E.val →ₗc[K] P := fun E ↦
    PaperLib.CoalgHom.codRestrict (PaperLib.Subcoalgebra.subtypeCoalgHom E.val) P fun x ↦ by
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
      exact le_sSup E.property x.property
  rw [isPointed_iff_coradical_eq_groupLikeSetSpan]
  refine le_antisymm ?_ groupLikeSetSpan_univ_le_coradical
  let D₀ := TauCeti.Subcoalgebra.groupLikeSetSpan (Set.univ : Set (GroupLike K P))
  let F : ℕ → Submodule K P := fun n ↦
    ⨆ E : S, ((coradicalFiltration K E.val n).map (hincl E)).toSubmodule
  have hF0 : F 0 ≤ D₀.toSubmodule := by
    refine iSup_le fun E ↦ ?_
    rw [coradicalFiltration_zero, coradical_eq_groupLikeSetSpan_of_isPointed E.property,
      TauCeti.Subcoalgebra.map_toSubmodule]
    refine Submodule.map_le_iff_le_comap.mpr ?_
    rw [TauCeti.Subcoalgebra.groupLikeSetSpan_toSubmodule, Submodule.span_le]
    rintro _ ⟨g, _, rfl⟩
    exact TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan
      (g := ⟨hincl E g, g.isGroupLikeElem_val.map (hincl E)⟩) trivial
  have hFsucc : ∀ n, F (n + 1) ≤ wedge (F n) D₀.toSubmodule := fun n ↦ by
    refine iSup_le fun E ↦ ?_
    rw [coradicalFiltration_succ, TauCeti.Subcoalgebra.map_toSubmodule,
      TauCeti.Subcoalgebra.wedge_toSubmodule]
    have h1 := CoalgHom.map_wedge_le (hincl E)
      (coradicalFiltration K E.val n).toSubmodule (coradical K E.val).toSubmodule
    have hleft : (coradicalFiltration K E.val n).toSubmodule.map (hincl E).toLinearMap ≤ F n :=
      le_iSup (fun E' : S ↦ ((coradicalFiltration K E'.val n).map (hincl E')).toSubmodule) E
    have hright : (coradical K E.val).toSubmodule.map (hincl E).toLinearMap ≤ D₀.toSubmodule := by
      have hle : ((coradicalFiltration K E.val 0).map (hincl E)).toSubmodule ≤ D₀.toSubmodule :=
        (le_iSup (fun E' : S ↦
          ((coradicalFiltration K E'.val 0).map (hincl E')).toSubmodule) E).trans hF0
      rwa [coradicalFiltration_zero, TauCeti.Subcoalgebra.map_toSubmodule] at hle
    exact h1.trans (wedge_mono hleft hright)
  have hFtop : ⨆ n, F n = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hxP : (x : C) ∈ sSup S := x.property
    rw [TauCeti.Subcoalgebra.mem_sSup] at hxP
    obtain ⟨f, hf, hfsum⟩ := hxP
    have hx_eq : x = ∑ E ∈ f.support, (⟨f E, le_sSup E.property (hf E)⟩ : P) := by
      apply Subtype.ext
      rw [← hfsum, Finsupp.sum]
      simp
    rw [hx_eq]
    refine Submodule.sum_mem _ fun E _ ↦ ?_
    have hmemE : (⟨f E, hf E⟩ : E.val) ∈ ⨆ n, coradicalFiltration K E.val n :=
      (iSup_coradicalFiltration_eq_top K E.val).symm ▸ trivial
    obtain ⟨n, hn⟩ := (TauCeti.Subcoalgebra.mem_iSup_of_directed
      (fun m k ↦ ⟨max m k, coradicalFiltration_mono K E.val (le_max_left m k),
        coradicalFiltration_mono K E.val (le_max_right m k)⟩)).mp hmemE
    refine Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem E ?_)
    have hmap := TauCeti.Subcoalgebra.mem_map_of_mem (hincl E) hn
    have heq : hincl E ⟨f E, hf E⟩ = ⟨f E, le_sSup E.property (hf E)⟩ := Subtype.ext (by
      simp [hincl, PaperLib.CoalgHom.coe_codRestrict_apply,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply])
    rwa [heq] at hmap
  exact coradical_le_of_iSup_wedge_eq_top D₀ F hF0 hFsucc hFtop

variable {K C}

/-- A subcoalgebra `E` of `C` is contained in `pointedPart K C` if and only if `E` is pointed. -/
@[simp, grind =] theorem le_pointedPart_iff {E : TauCeti.Subcoalgebra K C} :
    E ≤ pointedPart K C ↔ IsPointed K E := by
  constructor
  · intro hle
    let E' : TauCeti.Subcoalgebra K (pointedPart K C) :=
      subcoalgebraComapOfLe (pointedPart K C) E hle
    have hE' : IsPointed K E' := (isPointed_pointedPart K C).subcoalgebra E'
    let φ : E →ₗc[K] E' :=
      PaperLib.CoalgHom.codRestrict
        (PaperLib.CoalgHom.codRestrict (PaperLib.Subcoalgebra.subtypeCoalgHom E) (pointedPart K C)
          fun x ↦ by
            rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact hle x.property)
        E' fun x ↦ by
          change PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K C) _ ∈ E.toSubmodule
          simp [PaperLib.CoalgHom.coe_codRestrict_apply,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply, x.property]
    let e : E ≃ₗc[K] E' :=
      CoalgEquiv.ofBijective (f := φ)
        ⟨fun x y h ↦ Subtype.ext (by
          have := congrArg (fun z : E' ↦ (z.val : C)) h
          simpa [φ, PaperLib.CoalgHom.coe_codRestrict_apply,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using this),
         fun ⟨⟨c, hcP⟩, hcE⟩ ↦ by
          change PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K C) ⟨c, hcP⟩ ∈
            E.toSubmodule at hcE
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, TauCeti.Subcoalgebra.mem_toSubmodule]
            at hcE
          exact ⟨⟨c, hcE⟩, Subtype.ext (Subtype.ext (by
            simp [φ, PaperLib.CoalgHom.coe_codRestrict_apply,
              PaperLib.Subcoalgebra.subtypeCoalgHom_apply]))⟩⟩
    rw [isPointed_iff_coradical_eq_groupLikeSetSpan] at hE' ⊢
    refine le_antisymm ?_ groupLikeSetSpan_univ_le_coradical
    have hmap : coradical K E ≤ (coradical K E').map e.symm.toCoalgHom :=
      coradical_le_map_of_surjective e.symm.surjective
    rw [hE'] at hmap
    refine hmap.trans (TauCeti.Subcoalgebra.map_le_iff.mpr fun x hx ↦ ?_)
    rw [TauCeti.Subcoalgebra.mem_groupLikeSetSpan] at hx
    have hspan : Submodule.span K (GroupLike.val '' (Set.univ : Set (GroupLike K E'))) ≤
        (TauCeti.Subcoalgebra.groupLikeSetSpan (Set.univ : Set (GroupLike K E))).toSubmodule.comap
          e.symm.toCoalgHom.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨g, _, rfl⟩
      exact TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan
        (g := ⟨e.symm g, g.isGroupLikeElem_val.map e.symm.toCoalgHom⟩) trivial
    exact hspan hx
  · exact fun hE ↦ le_sSup hE

/-- `pointedPart K C = ⊤` if and only if `C` is pointed. -/
theorem pointedPart_eq_top_iff : pointedPart K C = ⊤ ↔ IsPointed K C := by
  rw [← top_le_iff, le_pointedPart_iff]
  let e : (⊤ : TauCeti.Subcoalgebra K C) ≃ₗc[K] C :=
    CoalgEquiv.ofBijective
      (f := PaperLib.Subcoalgebra.subtypeCoalgHom (⊤ : TauCeti.Subcoalgebra K C))
      ⟨PaperLib.Subcoalgebra.subtypeCoalgHom_injective (⊤ : TauCeti.Subcoalgebra K C),
        fun c ↦ ⟨⟨c, trivial⟩, PaperLib.Subcoalgebra.subtypeCoalgHom_apply _ _⟩⟩
  exact ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ h.subcoalgebra ⊤⟩

/-- Every pointed coalgebra over a field `K` is the directed supremum of its finite-dimensional
pointed subcoalgebras. -/
theorem sSup_finiteDimensional_pointedSubcoalgebras_eq_top (hC : IsPointed K C) :
    sSup {E : TauCeti.Subcoalgebra K C | FiniteDimensional K E.toSubmodule ∧ IsPointed K E} =
      ⊤ := by
  have heq : {E : TauCeti.Subcoalgebra K C | FiniteDimensional K E.toSubmodule ∧ IsPointed K E} =
      {E : TauCeti.Subcoalgebra K C | FiniteDimensional K E.toSubmodule} := by
    ext E
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hC.subcoalgebra E⟩⟩
  rw [heq]
  exact TauCeti.Subcoalgebra.sSup_finiteDimensional_subcoalgebras_eq_top

/-- The finite-dimensional pointed subcoalgebras of a pointed coalgebra form a directed family. -/
theorem directedOn_finiteDimensional_pointedSubcoalgebras (hC : IsPointed K C) :
    DirectedOn (· ≤ ·)
      {E : TauCeti.Subcoalgebra K C | FiniteDimensional K E.toSubmodule ∧ IsPointed K E} := by
  rintro E₁ ⟨hfin₁, _⟩ E₂ ⟨hfin₂, _⟩
  exact ⟨E₁ ⊔ E₂, ⟨TauCeti.Subcoalgebra.sup_finite E₁ E₂, hC.subcoalgebra (E₁ ⊔ E₂)⟩,
    le_sup_left, le_sup_right⟩

end PointedClosure

end Coalgebra
