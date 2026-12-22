module

public import PaperLib.Algebra.Coalgebra.Wedge
public import Mathlib.RingTheory.Artinian.Ring

import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.LinearAlgebra.Dual.Annihilator
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Simple Subcoalgebras, the Coradical, and Jacobson–Coradical Duality

This module develops simple subcoalgebras and the coradical of a coalgebra `C` over a field `K`,
together with unconditional duality with the Jacobson radical `Ring.jacobson` of the convolution
dual `TauCeti.ConvolutionDual K C`, building on Sweedler's wedge product in
`PaperLib.Algebra.Coalgebra.Wedge`:

1. **Simple subcoalgebras (`Coalgebra.SimpleSubcoalgebra`)**:
   automatic finite-dimensionality (`finiteDimensional_of_isAtom`), existence below every nonzero
   subcoalgebra (`exists_simpleSubcoalgebra_le`), linear independence of all simple subcoalgebras
   (`iSupIndep_simpleSubcoalgebra`), and simplicity, Artinianity, and semisimplicity of each dual
   algebra `TauCeti.ConvolutionDual K S.1`.
2. **Coradical and Jacobson duality (`Coalgebra.coradical`)**:
   internal direct sum decomposition `directSumSimpleSubcoalgebraLinearEquivCoradical`,
   `coradical_eq_bot_iff_subsingleton`, `coradical_inf_eq`, unconditional identification
   `jacobson_convDual_eq_convAnnihilator_coradical : J(C*) = Corad(C)^⊥` and
   `convCoannihilator_jacobson_convDual : J(C*)^⊤ = Corad(C)` for all (including
   infinite-dimensional) coalgebras, product algebra isomorphisms `coradicalDualAlgEquivPi` and
   `quotientJacobsonDualAlgEquivPi`, and indicator-counit lifting `exists_convDual_restrict_ite`.

The coradical filtration, almost connected coalgebras, colocal coalgebras, and base-field
non-vacuity witnesses are developed in `PaperLib.Algebra.Coalgebra.CoradicalFiltration`.

## Main declarations

- `Coalgebra.SimpleSubcoalgebra`, `Coalgebra.finiteDimensional_of_isAtom`,
  `Coalgebra.exists_simpleSubcoalgebra_le`, `Coalgebra.iSupIndep_simpleSubcoalgebra`,
  `Coalgebra.SimpleSubcoalgebra.instIsSimpleRingConvDual`,
  `Coalgebra.SimpleSubcoalgebra.instIsArtinianRingConvDual`,
  `Coalgebra.SimpleSubcoalgebra.instIsSemisimpleRingConvDual`.
- `Coalgebra.coradical`, `Coalgebra.coradical_eq_iSup_simpleSubcoalgebra`,
  `Coalgebra.coradical_eq_bot_iff_subsingleton`, `Coalgebra.coradical_inf_eq`,
  `Coalgebra.directSumSimpleSubcoalgebraLinearEquivCoradical`,
  `Coalgebra.jacobson_convDual_eq_convAnnihilator_coradical`,
  `Coalgebra.convCoannihilator_jacobson_convDual`, `Coalgebra.coradicalDualAlgEquivPi`,
  `Coalgebra.quotientJacobsonDualAlgEquivPi`, `Coalgebra.exists_convDual_restrict_ite`.
-/

public section

open scoped TensorProduct DirectSum

/-! ### 1. Simple subcoalgebras and their simple Artinian convolution duals -/

namespace Coalgebra

universe u v

section SimpleSubcoalgebra

variable (K : Type u) (C : Type v) [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- The type of simple subcoalgebras of a `K`-coalgebra `C`, i.e., atoms in the complete lattice
`TauCeti.Subcoalgebra K C`. -/
abbrev SimpleSubcoalgebra := {S : TauCeti.Subcoalgebra K C // IsAtom S}

variable {K C}

/-- Every simple subcoalgebra of a `K`-coalgebra is finite-dimensional over `K`. -/
theorem finiteDimensional_of_isAtom {S : TauCeti.Subcoalgebra K C} (hS : IsAtom S) :
    FiniteDimensional K S := by
  have hne : S.toSubmodule ≠ ⊥ := fun h ↦ hS.1 (by
    ext x; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, h, Submodule.mem_bot,
      TauCeti.Subcoalgebra.mem_bot])
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨D, hDfin, hxD⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) x
  have hinf_ne : S ⊓ D ≠ ⊥ := fun h ↦ by
    have hxinf : x ∈ S ⊓ D := ⟨hxS, hxD⟩
    exact hx0 (TauCeti.Subcoalgebra.mem_bot.mp (h ▸ hxinf))
  have hle : S.toSubmodule ≤ D.toSubmodule := by
    have heq : S ⊓ D = S := (hS.le_iff_eq hinf_ne).mp inf_le_left
    exact heq ▸ inf_le_right
  have : FiniteDimensional K S.toSubmodule := Submodule.finiteDimensional_of_le hle
  exact Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S)

/-- Every simple subcoalgebra is finite-dimensional as a `K`-vector space. -/
instance SimpleSubcoalgebra.instFiniteDimensional (S : SimpleSubcoalgebra K C) :
    FiniteDimensional K S.val :=
  finiteDimensional_of_isAtom S.property

/-- Every simple subcoalgebra is nontrivial. -/
instance SimpleSubcoalgebra.instNontrivial (S : SimpleSubcoalgebra K C) : Nontrivial S.val := by
  have hne : S.val.toSubmodule ≠ ⊥ := fun h ↦ S.property.1 (by
    ext x; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, h, Submodule.mem_bot,
      TauCeti.Subcoalgebra.mem_bot])
  obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨⟨⟨x, hxS⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩

/-- Every nonzero subcoalgebra `D` contains a simple subcoalgebra `S ≤ D`. -/
theorem exists_simpleSubcoalgebra_le {D : TauCeti.Subcoalgebra K C} (hD : D ≠ ⊥) :
    ∃ S : SimpleSubcoalgebra K C, S.val ≤ D := by
  classical
  have hDsub : D.toSubmodule ≠ ⊥ := fun h ↦ hD (by
    ext x; rw [← TauCeti.Subcoalgebra.mem_toSubmodule, h, Submodule.mem_bot,
      TauCeti.Subcoalgebra.mem_bot])
  obtain ⟨d, hdD, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDsub
  obtain ⟨E, hEfin, hdE⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) d
  let F : TauCeti.Subcoalgebra K C := D ⊓ E
  have hFne : F ≠ ⊥ := fun h ↦ by
    have hdF : d ∈ F := ⟨hdD, hdE⟩
    exact hd0 (TauCeti.Subcoalgebra.mem_bot.mp (h ▸ hdF))
  have _ : FiniteDimensional K F.toSubmodule :=
    Submodule.finiteDimensional_of_le (show F.toSubmodule ≤ E.toSubmodule from inf_le_right)
  have hex : ∃ n : ℕ, ∃ S : TauCeti.Subcoalgebra K C,
      S ≤ F ∧ S ≠ ⊥ ∧ Module.finrank K S.toSubmodule = n :=
    ⟨Module.finrank K F.toSubmodule, F, le_rfl, hFne, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨S, hSF, hSne, hSdim⟩ := Nat.find_spec hex
  have _ : FiniteDimensional K S.toSubmodule :=
    Submodule.finiteDimensional_of_le (show S.toSubmodule ≤ F.toSubmodule from hSF)
  have hSatom : IsAtom S := ⟨hSne, fun T hTS ↦ by
    by_contra hTne
    have hTlt : T.toSubmodule < S.toSubmodule := hTS
    have hdim_lt : Module.finrank K T.toSubmodule < n₀ := by
      rw [show n₀ = Module.finrank K S.toSubmodule from hSdim.symm]
      exact Submodule.finrank_lt_finrank_of_lt hTlt
    exact Nat.find_min hex hdim_lt ⟨T, hTS.le.trans hSF, hTne, rfl⟩⟩
  exact ⟨⟨S, hSatom⟩, hSF.trans inf_le_left⟩

private lemma rightComodEndOfDual_mem_subcoalgebra (h : TauCeti.ConvolutionDual K C)
    (D : TauCeti.Subcoalgebra K C) {x : C} (hx : x ∈ D) : rightComodEndOfDual h x ∈ D := by
  obtain ⟨t, ht⟩ := D.comul_mem hx
  rw [rightComodEndOfDual_apply, ← ht]
  clear ht
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    simpa [_root_.TensorProduct.map_tmul] using SMulMemClass.smul_mem (h.ofConv a.val) b.property
  | add _ _ h₁ h₂ => simpa only [map_add] using add_mem h₁ h₂

private lemma rightComodEndOfDual_eq_zero_of_vanish_subcoalgebra (h : TauCeti.ConvolutionDual K C)
    (D : TauCeti.Subcoalgebra K C) (hvan : ∀ y ∈ D, h.ofConv y = 0) {x : C} (hx : x ∈ D) :
    rightComodEndOfDual h x = 0 := by
  obtain ⟨t, ht⟩ := D.comul_mem hx
  rw [rightComodEndOfDual_apply, ← ht]
  clear ht
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a b => simp [hvan a.val a.property]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]

/-- The family of all simple subcoalgebras of a `K`-coalgebra `C` is linearly independent
(`iSupIndep`). -/
theorem iSupIndep_simpleSubcoalgebra :
    iSupIndep (fun S : SimpleSubcoalgebra K C ↦ S.val.toSubmodule) := by
  classical
  rw [iSupIndep_iff_supIndep]
  by_contra hnot
  have hex : ∃ n : ℕ, ∃ (S₀ : SimpleSubcoalgebra K C) (F : Finset (SimpleSubcoalgebra K C)),
      F.card = n ∧ S₀ ∉ F ∧
        S₀.val.toSubmodule ⊓ F.sup (fun S ↦ S.val.toSubmodule) ≠ ⊥ := by
    push Not at hnot
    obtain ⟨s, hs⟩ := hnot
    rw [Finset.supIndep_iff_disjoint_erase] at hs
    push Not at hs
    obtain ⟨S₀, hS₀, hnd⟩ := hs
    refine ⟨(s.erase S₀).card, S₀, s.erase S₀, rfl, Finset.notMem_erase S₀ s, ?_⟩
    intro hbot
    exact hnd (disjoint_iff.mpr hbot)
  let n₀ := Nat.find hex
  obtain ⟨S₀, F, hFcard, hS₀F, hne⟩ := Nat.find_spec hex
  have hFne : F.Nonempty := by
    by_contra hne'
    rw [Finset.not_nonempty_iff_eq_empty] at hne'
    simp [hne'] at hne
  obtain ⟨S₁, hS₁F⟩ := hFne
  let F' : Finset (SimpleSubcoalgebra K C) := F.erase S₁
  have hF'card : F'.card < n₀ := by
    rw [show n₀ = F.card from hFcard.symm]; exact Finset.card_erase_lt_of_mem hS₁F
  have hS₀_disj : S₀.val.toSubmodule ⊓ F'.sup (fun S ↦ S.val.toSubmodule) = ⊥ := by
    by_contra h
    exact Nat.find_min hex hF'card ⟨S₀, F', rfl, fun hmem ↦ hS₀F (Finset.mem_of_mem_erase hmem), h⟩
  have hS₁_disj : S₁.val.toSubmodule ⊓ F'.sup (fun S ↦ S.val.toSubmodule) = ⊥ := by
    by_contra h
    exact Nat.find_min hex hF'card ⟨S₁, F', rfl, Finset.notMem_erase S₁ F, h⟩
  obtain ⟨x, ⟨hxS₀, hxF⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hFsup : F.sup (fun S ↦ S.val.toSubmodule) =
      S₁.val.toSubmodule ⊔ F'.sup (fun S ↦ S.val.toSubmodule) := by
    rw [← Finset.insert_erase hS₁F, Finset.sup_insert]
  rw [SetLike.mem_coe, hFsup, Submodule.mem_sup] at hxF
  obtain ⟨x₁, hx₁S₁, y, hyF', hxy⟩ := hxF
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ hx0 <| by
    have hxF' : x ∈ F'.sup (fun S ↦ S.val.toSubmodule) := by rwa [← hxy, h0, zero_add]
    have hmem : x ∈ S₀.val.toSubmodule ⊓ F'.sup (fun S ↦ S.val.toSubmodule) := ⟨hxS₀, hxF'⟩
    exact (Submodule.mem_bot K).mp (hS₀_disj ▸ hmem)
  have hx₁nmem : x₁ ∉ F'.sup (fun S ↦ S.val.toSubmodule) := fun hm ↦ by
    have hmem : x₁ ∈ S₁.val.toSubmodule ⊓ F'.sup (fun S ↦ S.val.toSubmodule) := ⟨hx₁S₁, hm⟩
    exact hx₁0 ((Submodule.mem_bot K).mp (hS₁_disj ▸ hmem))
  let W : Submodule K C := F'.sup (fun S ↦ S.val.toSubmodule)
  have hqne : W.mkQ x₁ ≠ 0 := fun h0 ↦ hx₁nmem ((Submodule.Quotient.mk_eq_zero W).mp h0)
  have hφex : ∃ φ : Module.Dual K (C ⧸ W), φ (W.mkQ x₁) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hqne ((Module.forall_dual_apply_eq_zero_iff K (W.mkQ x₁)).mp hall)
  obtain ⟨φ, hφ⟩ := hφex
  let f : TauCeti.ConvolutionDual K C := WithConv.toConv (φ ∘ₗ W.mkQ)
  have hfW : ∀ z ∈ W, f.ofConv z = 0 := fun z hz ↦ by
    change φ (W.mkQ z) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hz, map_zero]
  let D' : TauCeti.Subcoalgebra K C := F'.sup (fun S ↦ S.val)
  have hD'sub : D'.toSubmodule = W := TauCeti.Subcoalgebra.finset_sup_toSubmodule F' (fun S ↦ S.val)
  have hyD' : y ∈ D' := by rwa [← TauCeti.Subcoalgebra.mem_toSubmodule, hD'sub]
  have hfy : rightComodEndOfDual f y = 0 :=
    rightComodEndOfDual_eq_zero_of_vanish_subcoalgebra f D'
      (fun z hz ↦ hfW z (hD'sub ▸ hz)) hyD'
  have hfx_eq : rightComodEndOfDual f x = rightComodEndOfDual f x₁ := by
    rw [← hxy, map_add, hfy, add_zero]
  have hfx_S₀ : rightComodEndOfDual f x₁ ∈ S₀.val := hfx_eq ▸
    rightComodEndOfDual_mem_subcoalgebra f S₀.val hxS₀
  have hfx_S₁ : rightComodEndOfDual f x₁ ∈ S₁.val :=
    rightComodEndOfDual_mem_subcoalgebra f S₁.val hx₁S₁
  have hfx_ne : rightComodEndOfDual f x₁ ≠ 0 := fun h0 ↦ by
    have hc : Coalgebra.counit (R := K) (rightComodEndOfDual f x₁) = 0 := by rw [h0, map_zero]
    rw [counit_rightComodEndOfDual] at hc
    exact hφ hc
  have hS₀_ne_S₁ : S₀ ≠ S₁ := fun h ↦ hS₀F (h ▸ hS₁F)
  have hinf_bot : S₀.val ⊓ S₁.val = ⊥ :=
    (S₀.property.disjoint_of_ne S₁.property (fun h ↦ hS₀_ne_S₁ (Subtype.ext h))).eq_bot
  have hfx_inf : rightComodEndOfDual f x₁ ∈ S₀.val ⊓ S₁.val := ⟨hfx_S₀, hfx_S₁⟩
  exact hfx_ne (TauCeti.Subcoalgebra.mem_bot.mp (hinf_bot ▸ hfx_inf))

/-- The convolution dual `TauCeti.ConvolutionDual K S.1` of any simple subcoalgebra `S` is a
simple ring. -/
instance SimpleSubcoalgebra.instIsSimpleRingConvDual (S : SimpleSubcoalgebra K C) :
    IsSimpleRing (TauCeti.ConvolutionDual K S.val) := by
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨?_, fun I hI ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : S.val)
    have hex : ∃ φ : Module.Dual K S.val, φ x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx ((Module.forall_dual_apply_eq_zero_iff K x).mp hall)
    obtain ⟨φ, hφ⟩ := hex
    exact ⟨⟨WithConv.toConv φ, 0, fun h ↦ hφ (DFunLike.congr_fun (congrArg WithConv.ofConv h) x)⟩⟩
  · let D : TauCeti.Subcoalgebra K S.val := subcoalgebraOfTwoSidedIdeal I
    have hle : D.map (PaperLib.Subcoalgebra.subtypeCoalgHom S.val) ≤ S.val :=
      TauCeti.Subcoalgebra.map_le_iff.mpr fun x _ ↦ by
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact x.property
    have hD : D = ⊥ ∨ D = ⊤ := by
      rcases S.property.le_iff.mp hle with hbot | htop
      · left; ext x
        rw [TauCeti.Subcoalgebra.mem_bot]
        refine ⟨fun hx ↦ Subtype.ext ?_, fun hx ↦ hx ▸ zero_mem D⟩
        have hmem :=
          TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom S.val) hx
        rw [hbot, TauCeti.Subcoalgebra.mem_bot,
          PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hmem
        exact hmem
      · right; ext x
        simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
        have hxmap : (x : C) ∈ D.map (PaperLib.Subcoalgebra.subtypeCoalgHom S.val) :=
          htop.symm ▸ x.property
        obtain ⟨y, hyD, hyx⟩ := TauCeti.Subcoalgebra.mem_map.mp hxmap
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hyx
        exact (Subtype.ext hyx) ▸ hyD
    have hIeq : I.restrictScalars K = convAnnihilator (R := K) (D : Set S.val) := by
      rw [← convAnnihilator_convCoannihilator_eq (I.restrictScalars K)]
      congr 1; ext x
      simp only [SetLike.mem_coe, mem_subcoalgebraOfTwoSidedIdeal, mem_convCoannihilator,
        Submodule.restrictScalars_mem, D]
    rcases hD with hbot | htop
    · right
      refine eq_top_iff.mpr fun f _ ↦ ?_
      change f ∈ I.restrictScalars K
      rw [hIeq, mem_convAnnihilator]
      intro x hx
      rw [SetLike.mem_coe, hbot, TauCeti.Subcoalgebra.mem_bot] at hx
      rw [hx, map_zero]
    · left
      refine eq_bot_iff.mpr fun f hf ↦ (Submodule.mem_bot _).mpr ?_
      have hf' : f ∈ I.restrictScalars K := hf
      rw [hIeq, mem_convAnnihilator] at hf'
      exact WithConv.ext <| LinearMap.ext fun x ↦ hf' x (htop.symm ▸ trivial)

/-- The convolution dual `TauCeti.ConvolutionDual K S.1` of any simple subcoalgebra `S` is a
finite-dimensional Artinian ring. -/
instance SimpleSubcoalgebra.instIsArtinianRingConvDual (S : SimpleSubcoalgebra K C) :
    IsArtinianRing (TauCeti.ConvolutionDual K S.val) :=
  IsArtinianRing.of_finite K (TauCeti.ConvolutionDual K S.val)

/-- The convolution dual `TauCeti.ConvolutionDual K S.1` of any simple subcoalgebra `S` is a
semisimple ring. -/
instance SimpleSubcoalgebra.instIsSemisimpleRingConvDual (S : SimpleSubcoalgebra K C) :
    IsSemisimpleRing (TauCeti.ConvolutionDual K S.val) :=
  (IsSimpleRing.isSemisimpleRing_iff_isArtinianRing).mpr inferInstance

end SimpleSubcoalgebra

/-! ### 3. The coradical, Jacobson radical duality, and product decomposition of `C* ⧸ J(C*)` -/

section Coradical

variable (K : Type u) (C : Type v) [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- The **coradical** `Corad(C)` of a `K`-coalgebra `C`: the supremum of all simple subcoalgebras
of `C`. -/
noncomputable def coradical : TauCeti.Subcoalgebra K C :=
  sSup {S : TauCeti.Subcoalgebra K C | IsAtom S}

/-- Definitional unfolding of `Coalgebra.coradical`. -/
theorem coradical_def : coradical K C = sSup {S : TauCeti.Subcoalgebra K C | IsAtom S} := (rfl)

/-- The coradical equals the indexed supremum over `SimpleSubcoalgebra K C`. -/
theorem coradical_eq_iSup_simpleSubcoalgebra :
    coradical K C = ⨆ S : SimpleSubcoalgebra K C, S.val := by
  rw [coradical_def, sSup_eq_iSup']
  rfl

variable {K C} in
/-- Every simple subcoalgebra is contained in the coradical. -/
theorem SimpleSubcoalgebra.le_coradical (S : SimpleSubcoalgebra K C) : S.val ≤ coradical K C :=
  le_sSup S.property

/-- The coradical vanishes if and only if `C` is a subsingleton. -/
theorem coradical_eq_bot_iff_subsingleton : coradical K C = ⊥ ↔ Subsingleton C := by
  constructor
  · intro hbot
    refine subsingleton_iff_forall_eq 0 |>.mpr fun c ↦ ?_
    by_contra hc0
    have htop_ne : (⊤ : TauCeti.Subcoalgebra K C) ≠ ⊥ := fun h ↦
      hc0 (TauCeti.Subcoalgebra.mem_bot.mp (h ▸ TauCeti.Subcoalgebra.mem_top c))
    obtain ⟨S, _⟩ := exists_simpleSubcoalgebra_le htop_ne
    exact S.property.1 (le_bot_iff.mp (hbot ▸ S.le_coradical))
  · intro hsub
    ext c
    simp only [TauCeti.Subcoalgebra.mem_bot, Subsingleton.elim c 0, iff_true]
    exact zero_mem _

/-- Canonical `K`-linear isomorphism `(⨁ S : SimpleSubcoalgebra K C, S.1) ≃ₗ[K] (coradical K C)`
realizing the coradical as the internal direct sum of all simple subcoalgebras of `C`. -/
noncomputable def directSumSimpleSubcoalgebraLinearEquivCoradical :
    (⨁ S : SimpleSubcoalgebra K C, S.val) ≃ₗ[K] (coradical K C) := by
  classical
  let e₁ : (⨁ S : SimpleSubcoalgebra K C, S.val) ≃ₗ[K]
      (⨁ S : SimpleSubcoalgebra K C, S.val.toSubmodule) :=
    DFinsupp.mapRange.linearEquiv fun S ↦ (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S.val).symm
  let f : (⨁ S : SimpleSubcoalgebra K C, S.val.toSubmodule) →ₗ[K] C :=
    DirectSum.coeLinearMap (fun S : SimpleSubcoalgebra K C ↦ S.val.toSubmodule)
  have hrange : LinearMap.range f = (coradical K C).toSubmodule := by
    rw [DirectSum.range_coeLinearMap, coradical_eq_iSup_simpleSubcoalgebra,
      TauCeti.Subcoalgebra.iSup_toSubmodule]
  have hinj : Function.Injective f := iSupIndep_simpleSubcoalgebra.dfinsupp_lsum_injective
  let e₂ : (⨁ S : SimpleSubcoalgebra K C, S.val.toSubmodule) ≃ₗ[K] (coradical K C).toSubmodule :=
    (LinearEquiv.ofInjective f hinj).trans (LinearEquiv.ofEq _ _ hrange)
  exact (e₁.trans e₂).trans (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical K C))

@[simp, grind =] theorem coe_directSumSimpleSubcoalgebraLinearEquivCoradical_of
    [DecidableEq (SimpleSubcoalgebra K C)] (S : SimpleSubcoalgebra K C) (x : S.val) :
    (directSumSimpleSubcoalgebraLinearEquivCoradical K C
      (DirectSum.of (fun T : SimpleSubcoalgebra K C ↦ T.val) S x) : C) = x.val := by
  have hof : DFinsupp.mapRange.linearEquiv (fun T : SimpleSubcoalgebra K C ↦
      (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv T.val).symm)
      (DirectSum.of (fun T : SimpleSubcoalgebra K C ↦ T.val) S x) =
      DirectSum.of (fun T : SimpleSubcoalgebra K C ↦ T.val.toSubmodule) S
        ((PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S.val).symm x) := by
    ext T
    by_cases h : T = S
    · subst h; simp [DirectSum.of_eq_same]
    · simp [DirectSum.of_eq_of_ne _ _ _ h]
  have hcoe : ∀ z : ⨁ T : SimpleSubcoalgebra K C, T.val,
      (directSumSimpleSubcoalgebraLinearEquivCoradical K C z : C) =
        DirectSum.coeLinearMap (fun T : SimpleSubcoalgebra K C ↦ T.val.toSubmodule)
          (DFinsupp.mapRange.linearEquiv (fun T : SimpleSubcoalgebra K C ↦
            (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv T.val).symm) z) := fun z ↦ by
    unfold directSumSimpleSubcoalgebraLinearEquivCoradical
    simp only [LinearEquiv.trans_apply, PaperLib.Subcoalgebra.toSubmoduleLinearEquiv_def,
      LinearEquiv.coe_ofEq_apply]
    change (@DirectSum.coeLinearMap K _ (SimpleSubcoalgebra K C)
        (fun a b ↦ @Subtype.instDecidableEq _ _ (Classical.decEq _) a b) C _ _
        (fun T : SimpleSubcoalgebra K C ↦ T.val.toSubmodule)) _ = _
    congr 2
    exact Subsingleton.elim _ _
  rw [hcoe, hof, DirectSum.coeLinearMap_of]
  exact (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv_def S.val
      ((PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S.val).symm x)).symm.trans
    (congrArg Subtype.val ((PaperLib.Subcoalgebra.toSubmoduleLinearEquiv S.val).apply_symm_apply x))

variable {K C} in
/-- Canonical coalgebra inclusion of a simple subcoalgebra `S` into `coradical K C`. -/
noncomputable def SimpleSubcoalgebra.toCoradicalCoalgHom (S : SimpleSubcoalgebra K C) :
    S.val →ₗc[K] coradical K C :=
  PaperLib.CoalgHom.codRestrict (PaperLib.Subcoalgebra.subtypeCoalgHom S.val) (coradical K C)
    fun x ↦ by
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
      exact S.le_coradical x.property

variable {K C} in
@[simp, grind =] theorem SimpleSubcoalgebra.coe_toCoradicalCoalgHom_apply
    (S : SimpleSubcoalgebra K C) (x : S.val) :
    (S.toCoradicalCoalgHom x : C) = (x : C) := by
  rw [toCoradicalCoalgHom, PaperLib.CoalgHom.coe_codRestrict_apply,
    PaperLib.Subcoalgebra.subtypeCoalgHom_apply]

/-- Canonical `K`-algebra isomorphism
`TauCeti.ConvolutionDual K (coradical K C) ≃ₐ[K] (∀ S : SimpleSubcoalgebra K C, S.1*)`
restricting a linear functional on `Corad(C)` to each simple subcoalgebra `S`. -/
noncomputable def coradicalDualAlgEquivPi :
    TauCeti.ConvolutionDual K (coradical K C) ≃ₐ[K]
      (∀ S : SimpleSubcoalgebra K C, TauCeti.ConvolutionDual K S.val) := by
  classical
  let φ : TauCeti.ConvolutionDual K (coradical K C) →ₐ[K]
      (∀ S : SimpleSubcoalgebra K C, TauCeti.ConvolutionDual K S.val) :=
    AlgHom.pi fun S ↦ S.toCoradicalCoalgHom.convPrecomp
  have hbij : Function.Bijective φ := by
    constructor
    · intro f₁ f₂ h
      apply WithConv.ext
      apply LinearMap.ext; intro y
      let z := (directSumSimpleSubcoalgebraLinearEquivCoradical K C).symm y
      have hy : y = directSumSimpleSubcoalgebraLinearEquivCoradical K C z :=
        ((directSumSimpleSubcoalgebraLinearEquivCoradical K C).apply_symm_apply y).symm
      rw [hy]
      induction z using DirectSum.induction_on with
      | zero => simp
      | of S x =>
        have hS := DFunLike.congr_fun (congrArg WithConv.ofConv (congrFun h S)) x
        have heq : S.toCoradicalCoalgHom x =
            directSumSimpleSubcoalgebraLinearEquivCoradical K C (DirectSum.of _ S x) :=
          Subtype.ext <| (S.coe_toCoradicalCoalgHom_apply x).trans
            (coe_directSumSimpleSubcoalgebraLinearEquivCoradical_of K C S x).symm
        simpa [φ, heq] using hS
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    · intro g
      let f : TauCeti.ConvolutionDual K (coradical K C) := WithConv.toConv
        (DirectSum.toModule K (SimpleSubcoalgebra K C) K (fun S ↦ (g S).ofConv) ∘ₗ
          (directSumSimpleSubcoalgebraLinearEquivCoradical K C).symm.toLinearMap)
      refine ⟨f, funext fun S ↦ WithConv.ext <| LinearMap.ext fun x ↦ ?_⟩
      change DirectSum.toModule K (SimpleSubcoalgebra K C) K (fun T ↦ (g T).ofConv)
        ((directSumSimpleSubcoalgebraLinearEquivCoradical K C).symm (S.toCoradicalCoalgHom x)) =
        (g S).ofConv x
      have heq : S.toCoradicalCoalgHom x =
          directSumSimpleSubcoalgebraLinearEquivCoradical K C (DirectSum.of _ S x) :=
        Subtype.ext <| (S.coe_toCoradicalCoalgHom_apply x).trans
          (coe_directSumSimpleSubcoalgebraLinearEquivCoradical_of K C S x).symm
      rw [heq, LinearEquiv.symm_apply_apply]
      exact DirectSum.toModule_lof K S (M := fun T : SimpleSubcoalgebra K C ↦ T.val) x
  exact AlgEquiv.ofBijective φ hbij

@[simp, grind =] theorem coradicalDualAlgEquivPi_apply
    (f : TauCeti.ConvolutionDual K (coradical K C)) (S : SimpleSubcoalgebra K C) (x : S.val) :
    (coradicalDualAlgEquivPi K C f S).ofConv x = f.ofConv (S.toCoradicalCoalgHom x) := (rfl)

/-- For any predicate `P : SimpleSubcoalgebra K C → Prop`, there exists a functional
`e : TauCeti.ConvolutionDual K C` acting as the counit on simple subcoalgebras satisfying `P` and
as `0` on all other simple subcoalgebras. -/
theorem exists_convDual_restrict_ite (P : SimpleSubcoalgebra K C → Prop) [DecidablePred P] :
    ∃ e : TauCeti.ConvolutionDual K C,
      ∀ (S : SimpleSubcoalgebra K C) (x : S.val),
        e.ofConv x.val = if P S then Coalgebra.counit (R := K) x.val else 0 := by
  let g : ∀ S : SimpleSubcoalgebra K C, TauCeti.ConvolutionDual K S.val :=
    fun S ↦ if P S then 1 else 0
  let f₀ : TauCeti.ConvolutionDual K (coradical K C) := (coradicalDualAlgEquivPi K C).symm g
  obtain ⟨e, he⟩ := (coradical K C).dualRestrictAlgHom_surjective f₀
  refine ⟨e, fun S x ↦ ?_⟩
  have h1 : e.ofConv x.val = f₀.ofConv (S.toCoradicalCoalgHom x) := by
    rw [← S.coe_toCoradicalCoalgHom_apply x,
      ← TauCeti.Subcoalgebra.dualRestrictAlgHom_apply (coradical K C) e (S.toCoradicalCoalgHom x),
      he]
  rw [h1, ← coradicalDualAlgEquivPi_apply K C f₀ S x, AlgEquiv.apply_symm_apply]
  change (g S).ofConv x = _
  by_cases hP : P S <;> simp [g, hP, LinearMap.ofConv_one_eq_counit]

/-- Pullback of a subcoalgebra `E ≤ D` along `PaperLib.Subcoalgebra.subtypeCoalgHom D` into
`TauCeti.Subcoalgebra K D`. -/
private noncomputable def subcoalgebraComapSubtype (D E : TauCeti.Subcoalgebra K C) (hED : E ≤ D) :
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

/-- For every subcoalgebra `D` of `C`, the image of `Corad(D)` in `C` equals `D ⊓ Corad(C)`. -/
theorem coradical_inf_eq (D : TauCeti.Subcoalgebra K C) :
    (coradical K D).map (PaperLib.Subcoalgebra.subtypeCoalgHom D) = D ⊓ coradical K C := by
  classical
  have hatom_map : ∀ T : SimpleSubcoalgebra K D,
      IsAtom (T.val.map (PaperLib.Subcoalgebra.subtypeCoalgHom D)) := fun T ↦ by
    refine ⟨fun hbot ↦ T.property.1 ?_, fun E hET ↦ ?_⟩
    · ext x; rw [TauCeti.Subcoalgebra.mem_bot]
      refine ⟨fun hx ↦ Subtype.ext ?_, fun hx ↦ hx ▸ zero_mem T.val⟩
      have hmem :=
        TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom D) hx
      rw [hbot, TauCeti.Subcoalgebra.mem_bot, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hmem
      exact hmem
    · have hED : E ≤ D := hET.le.trans (TauCeti.Subcoalgebra.map_le_iff.mpr fun x _ ↦ by
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact x.property)
      let E' := subcoalgebraComapSubtype K C D E hED
      have hE'mem : ∀ x : D, x ∈ E' ↔ (x : C) ∈ E := fun x ↦ by
        change PaperLib.Subcoalgebra.subtypeCoalgHom D x ∈ E.toSubmodule ↔ _
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, TauCeti.Subcoalgebra.mem_toSubmodule]
      have hE'T : E' < T.val := by
        refine lt_of_le_of_ne (fun x hx ↦ ?_) (fun hEq ↦ hET.ne ?_)
        · obtain ⟨y, hyT, hyx⟩ := TauCeti.Subcoalgebra.mem_map.mp (hET.le ((hE'mem x).mp hx))
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hyx
          exact (Subtype.ext hyx) ▸ hyT
        · ext c; constructor
          · exact fun hc ↦ hET.le hc
          · intro hc; obtain ⟨y, hyT, rfl⟩ := TauCeti.Subcoalgebra.mem_map.mp hc
            rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
            exact (hE'mem y).mp (hEq.symm ▸ hyT)
      have hE'bot : E' = ⊥ := T.property.2 E' hE'T
      ext c; rw [TauCeti.Subcoalgebra.mem_bot]
      refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ zero_mem E⟩
      have hmem : (⟨c, hED hc⟩ : D) ∈ E' := (hE'mem ⟨c, hED hc⟩).mpr hc
      rw [hE'bot, TauCeti.Subcoalgebra.mem_bot] at hmem
      exact congrArg Subtype.val hmem
  refine le_antisymm ?_ ?_
  · rw [coradical_eq_iSup_simpleSubcoalgebra, TauCeti.Subcoalgebra.map_iSup]
    refine iSup_le fun T ↦ le_inf (TauCeti.Subcoalgebra.map_le_iff.mpr fun x _ ↦ by
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact x.property) (le_sSup (hatom_map T))
  · intro c ⟨hcD, hcCorad⟩
    have hcD' : c ∈ D := hcD
    have hcCorad' : c ∈ ⨆ S : SimpleSubcoalgebra K C, S.val := by
      rw [← coradical_eq_iSup_simpleSubcoalgebra]; exact hcCorad
    rw [TauCeti.Subcoalgebra.mem_iSup] at hcCorad'
    obtain ⟨f, hfS, hfsum⟩ := hcCorad'
    rw [← hfsum, Finsupp.sum]
    refine sum_mem fun S hS ↦ ?_
    have hfx0 : f S ≠ 0 := Finsupp.mem_support_iff.mp hS
    obtain ⟨e, he⟩ := exists_convDual_restrict_ite K C (· = S)
    have hact : ∀ T : SimpleSubcoalgebra K C, ∀ x ∈ T.val,
        rightComodEndOfDual e x = if T = S then x else 0 := fun T x hx ↦ by
      by_cases hTS : T = S
      · obtain ⟨t, ht⟩ := T.val.comul_mem hx
        have hcomp : e.ofConv ∘ₗ T.val.carrier.subtype =
            Coalgebra.counit (R := K) (A := C) ∘ₗ T.val.carrier.subtype :=
          LinearMap.ext fun y ↦ by simpa [hTS] using he T ⟨y.val, y.property⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hTS), rightComodEndOfDual_apply, ← ht]
        have h1 : e.ofConv.rTensor C
              (_root_.TensorProduct.map T.val.carrier.subtype T.val.carrier.subtype t) =
            (Coalgebra.counit (R := K) (A := C)).rTensor C
              (_root_.TensorProduct.map T.val.carrier.subtype T.val.carrier.subtype t) := by
          rw [LinearMap.rTensor_def, LinearMap.rTensor_def, _root_.TensorProduct.map_map,
            _root_.TensorProduct.map_map, hcomp]
        rw [h1, ht, Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hTS)]
        exact rightComodEndOfDual_eq_zero_of_vanish_subcoalgebra e T.val
          (fun y hy ↦ by simpa [hTS] using he T ⟨y, hy⟩) hx
    have hfS_mem_D : f S ∈ D := by
      have hc' : rightComodEndOfDual e c ∈ D := rightComodEndOfDual_mem_subcoalgebra e D hcD'
      rw [← hfsum, Finsupp.sum, map_sum] at hc'
      have hsum : ∑ T ∈ f.support, rightComodEndOfDual e (f T) = f S := by
        rw [Finset.sum_eq_single S]
        · simpa using hact S (f S) (hfS S)
        · intro T _ hTS; simpa [hTS] using hact T (f T) (hfS T)
        · intro hnot; exact absurd hS hnot
      rwa [hsum] at hc'
    have hSleD : S.val ≤ D := by
      have hinf_ne : S.val ⊓ D ≠ ⊥ := fun h ↦ by
        have hmem : f S ∈ S.val ⊓ D := ⟨hfS S, hfS_mem_D⟩
        exact hfx0 (TauCeti.Subcoalgebra.mem_bot.mp (h ▸ hmem))
      exact ((S.property.le_iff_eq hinf_ne).mp inf_le_left) ▸ inf_le_right
    let S' := subcoalgebraComapSubtype K C D S.val hSleD
    have hS'mem : ∀ x : D, x ∈ S' ↔ (x : C) ∈ S.val := fun x ↦ by
      change PaperLib.Subcoalgebra.subtypeCoalgHom D x ∈ S.val.toSubmodule ↔ _
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, TauCeti.Subcoalgebra.mem_toSubmodule]
    have hS'atom : IsAtom S' := ⟨fun hbot ↦ S.property.1 <| by
        ext x; rw [TauCeti.Subcoalgebra.mem_bot]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem S.val⟩
        have hmem : (⟨x, hSleD hx⟩ : D) ∈ S' := (hS'mem ⟨x, hSleD hx⟩).mpr hx
        rw [hbot, TauCeti.Subcoalgebra.mem_bot] at hmem
        exact congrArg Subtype.val hmem,
      fun T hTS' ↦ by
        have hTmap : T.map (PaperLib.Subcoalgebra.subtypeCoalgHom D) < S.val := by
          refine lt_of_le_of_ne (TauCeti.Subcoalgebra.map_le_iff.mpr fun x hx ↦ by
            rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact (hS'mem x).mp (hTS'.le hx))
            fun hEq ↦ hTS'.ne <| by
              ext x; constructor
              · exact fun hx ↦ hTS'.le hx
              · intro hx
                obtain ⟨y, hyT, hyx⟩ :=
                  TauCeti.Subcoalgebra.mem_map.mp (hEq.symm ▸ (hS'mem x).mp hx)
                rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hyx
                exact (Subtype.ext hyx) ▸ hyT
        have hTbot : T.map (PaperLib.Subcoalgebra.subtypeCoalgHom D) = ⊥ := S.property.2 _ hTmap
        ext x; rw [TauCeti.Subcoalgebra.mem_bot]
        refine ⟨fun hx ↦ Subtype.ext ?_, fun hx ↦ hx ▸ zero_mem T⟩
        have hmem :=
          TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom D) hx
        rw [hTbot, TauCeti.Subcoalgebra.mem_bot,
          PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hmem
        exact hmem⟩
    have hS'le : S' ≤ coradical K D := le_sSup hS'atom
    exact TauCeti.Subcoalgebra.mem_map.mpr
      ⟨⟨f S, hfS_mem_D⟩, hS'le ((hS'mem ⟨f S, hfS_mem_D⟩).mpr (hfS S)),
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply D ⟨f S, hfS_mem_D⟩⟩

private lemma jacobson_le_convAnnihilator_coradical :
    Ring.jacobson (TauCeti.ConvolutionDual K C) ≤ (coradical K C).convAnnihilatorIdeal := by
  intro f hf
  rw [TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal]
  intro c hc
  rw [coradical_eq_iSup_simpleSubcoalgebra, TauCeti.Subcoalgebra.mem_iSup] at hc
  obtain ⟨g, hgS, rfl⟩ := hc
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have _ : RingHomSurjective S.val.dualRestrictAlgHom.toRingHom :=
    ⟨S.val.dualRestrictAlgHom_surjective⟩
  have hmem := Ring.le_comap_jacobson S.val.dualRestrictAlgHom.toRingHom hf
  rw [IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_comap, Submodule.mem_bot] at hmem
  have h0 : (S.val.dualRestrictAlgHom f).ofConv ⟨g S, hgS S⟩ = 0 := by
    rw [show S.val.dualRestrictAlgHom f = 0 from hmem]; rfl
  rwa [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply] at h0

private lemma convAnnihilator_coradical_le_jacobson_of_finiteDimensional [FiniteDimensional K C] :
    (coradical K C).convAnnihilatorIdeal ≤ Ring.jacobson (TauCeti.ConvolutionDual K C) := by
  have _ : IsArtinianRing (TauCeti.ConvolutionDual K C) := IsArtinianRing.of_finite K _
  let J := Ring.jacobson (TauCeti.ConvolutionDual K C)
  have _ : IsSemisimpleRing (TauCeti.ConvolutionDual K C ⧸ J) := inferInstance
  obtain ⟨n, D, d, _, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing K (TauCeti.ConvolutionDual K C ⧸ J)
  intro f hf
  have hmk : e (Ideal.Quotient.mk J f) = 0 := by
    funext i
    let π : TauCeti.ConvolutionDual K C →ₐ[K] Matrix (Fin (d i)) (Fin (d i)) (D i) :=
      (Pi.evalAlgHom K _ i).comp (e.toAlgHom.comp (Ideal.Quotient.mkₐ K J))
    have hπ_surj : Function.Surjective π := fun M ↦ by
      classical
      let v : ∀ j : Fin n, Matrix (Fin (d j)) (Fin (d j)) (D j) :=
        fun j ↦ if h : j = i then h ▸ M else 0
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (e.symm v)
      refine ⟨q, ?_⟩
      change (e (Ideal.Quotient.mk J q)) i = M
      rw [hq, AlgEquiv.apply_symm_apply]
      simp [v]
    let M : Ideal (TauCeti.ConvolutionDual K C) := RingHom.ker π.toRingHom
    have _ : M.IsTwoSided := inferInstance
    let S : TauCeti.Subcoalgebra K C := subcoalgebraOfTwoSidedIdeal M
    have hS_ann : S.convAnnihilatorIdeal = M := by
      ext g
      rw [← Submodule.restrictScalars_mem K S.convAnnihilatorIdeal,
        ← Submodule.restrictScalars_mem K M,
        TauCeti.Subcoalgebra.restrictScalars_convAnnihilatorIdeal]
      have hSc : (S : Set C) =
          (convCoannihilator
            (M.restrictScalars K : Set (TauCeti.ConvolutionDual K C)) : Set C) := by
        ext x
        simp only [SetLike.mem_coe, mem_subcoalgebraOfTwoSidedIdeal, mem_convCoannihilator,
          Submodule.restrictScalars_mem, S]
      rw [hSc, convAnnihilator_convCoannihilator_eq]
    have hS_simple : IsAtom S := by
      have _ : NeZero (d i) := hd i
      have hsimpleQ : IsSimpleRing (TauCeti.ConvolutionDual K C ⧸ M) := by
        let eqv := Ideal.quotientKerAlgEquivOfSurjective hπ_surj
        exact IsSimpleRing.of_ringEquiv eqv.symm.toRingEquiv inferInstance
      refine ⟨fun hbot ↦ ?_, fun T hTS ↦ ?_⟩
      · have hMtop : M = ⊤ := by
          rw [← hS_ann, hbot]
          ext g; simp [TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal]
        have hnt : Nontrivial (TauCeti.ConvolutionDual K C ⧸ M) := inferInstance
        exact (Ideal.Quotient.nontrivial_iff.mp hnt) hMtop
      · have hMT : M ≤ T.convAnnihilatorIdeal := by
          rw [← hS_ann]
          exact fun g hg ↦ TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mpr fun c hc ↦
            TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mp hg c (hTS.le hc)
        let K' : Ideal (TauCeti.ConvolutionDual K C ⧸ M) :=
          Ideal.map (Ideal.Quotient.mk M) T.convAnnihilatorIdeal
        have hK'2 : K'.IsTwoSided :=
          ⟨fun {q} r hq ↦ by
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
            refine Submodule.span_induction (p := fun z _ ↦ z * Ideal.Quotient.mk M b ∈ K')
              (fun z hz ↦ ?_) (by simp)
              (fun u v _ _ hu hv ↦ by rw [add_mul]; exact K'.add_mem hu hv)
              (fun a u _ hu ↦ by rw [smul_eq_mul, mul_assoc]; exact K'.mul_mem_left a hu) hq
            obtain ⟨x, hxT, rfl⟩ := hz
            rw [← map_mul]
            exact Ideal.mem_map_of_mem _ (T.convAnnihilatorIdeal.mul_mem_right b hxT)⟩
        rcases (isSimpleRing_iff_isTwoSided_imp.mp hsimpleQ).2 K' hK'2 with hbot | htop
        · exfalso
          have hTle : T.convAnnihilatorIdeal ≤ M := fun g hg ↦ by
            have hmem : Ideal.Quotient.mk M g ∈ K' := Ideal.mem_map_of_mem _ hg
            rw [hbot, Submodule.mem_bot] at hmem
            exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
          have heq_ann : T.convAnnihilatorIdeal = S.convAnnihilatorIdeal :=
            le_antisymm (hS_ann.symm ▸ hTle) (hS_ann ▸ hMT)
          have hTS_eq : T = S := by
            ext c
            rw [← TauCeti.Subcoalgebra.mem_toSubmodule, ← TauCeti.Subcoalgebra.mem_toSubmodule,
              ← convCoannihilator_convAnnihilator_eq T.toSubmodule,
              ← convCoannihilator_convAnnihilator_eq S.toSubmodule]
            have hset : (convAnnihilator (R := K) (T.toSubmodule : Set C) :
                  Set (TauCeti.ConvolutionDual K C)) =
                (convAnnihilator (R := K) (S.toSubmodule : Set C) :
                  Set (TauCeti.ConvolutionDual K C)) := by
              ext g
              simp only [SetLike.mem_coe, mem_convAnnihilator, TauCeti.Subcoalgebra.mem_toSubmodule,
                ← TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal, heq_ann]
            rw [hset]
          exact hTS.ne hTS_eq
        · have h1 : (1 : TauCeti.ConvolutionDual K C ⧸ M) ∈ K' := htop ▸ Submodule.mem_top
          have hTtop : T.convAnnihilatorIdeal = ⊤ := by
            rw [Ideal.eq_top_iff_one]
            have hcomap : (Ideal.map (Ideal.Quotient.mk M) T.convAnnihilatorIdeal).comap
                (Ideal.Quotient.mk M) = T.convAnnihilatorIdeal := by
              rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
              refine sup_eq_left.mpr fun x hx ↦ hMT ?_
              rw [Ideal.mem_comap, Submodule.mem_bot] at hx
              exact Ideal.Quotient.eq_zero_iff_mem.mp hx
            have : (1 : TauCeti.ConvolutionDual K C) ∈ K'.comap (Ideal.Quotient.mk M) := by
              change Ideal.Quotient.mk M 1 ∈ K'; rwa [map_one]
            rwa [hcomap] at this
          ext c; rw [TauCeti.Subcoalgebra.mem_bot]
          refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ zero_mem T⟩
          have hc' : c ∈ convCoannihilator (Set.univ : Set (TauCeti.ConvolutionDual K C)) :=
            mem_convCoannihilator.mpr fun g _ ↦
              TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mp
                (hTtop.symm ▸ Submodule.mem_top : g ∈ T.convAnnihilatorIdeal) c hc
          rw [convCoannihilator_univ, Submodule.mem_bot] at hc'
          exact hc'
    have hfM : f ∈ M := by
      rw [← hS_ann, TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal]
      have hSle : S ≤ coradical K C := le_sSup hS_simple
      exact fun c hc ↦ TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mp hf c (hSle hc)
    exact RingHom.mem_ker.mp hfM
  have hq0 : Ideal.Quotient.mk J f = 0 := e.injective (hmk.trans (map_zero e).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq0

/-- **Jacobson–coradical duality**: unconditionally for every `K`-coalgebra `C` (without assuming
finite-dimensionality), the Jacobson radical `Ring.jacobson (TauCeti.ConvolutionDual K C)` equals
the orthogonal annihilator `(coradical K C).convAnnihilatorIdeal` of the coradical. -/
theorem jacobson_convDual_eq_convAnnihilator_coradical :
    Ring.jacobson (TauCeti.ConvolutionDual K C) = (coradical K C).convAnnihilatorIdeal := by
  refine le_antisymm (jacobson_le_convAnnihilator_coradical K C) fun f hf ↦ ?_
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro g
  let h : TauCeti.ConvolutionDual K C := g * f
  have hh : h ∈ (coradical K C).convAnnihilatorIdeal :=
    (coradical K C).convAnnihilatorIdeal.mul_mem_left g hf
  let u : TauCeti.ConvolutionDual K C := 1 + h
  have hunit_fin : ∀ (D : TauCeti.Subcoalgebra K C), FiniteDimensional K D.toSubmodule →
      IsUnit (D.dualRestrictAlgHom u) := fun D hDfin ↦ by
    have _ : FiniteDimensional K D :=
      Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv D)
    have hhD : D.dualRestrictAlgHom h ∈ (coradical K D).convAnnihilatorIdeal := by
      rw [TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal]
      intro d hd
      rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
      have hdC : (d : C) ∈ (coradical K D).map (PaperLib.Subcoalgebra.subtypeCoalgHom D) := by
        simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using
          TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom D) hd
      rw [coradical_inf_eq] at hdC
      exact TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mp hh d.val hdC.2
    have hJ : D.dualRestrictAlgHom h ∈ Ring.jacobson (TauCeti.ConvolutionDual K D) :=
      convAnnihilator_coradical_le_jacobson_of_finiteDimensional K D hhD
    simpa [u, map_add, map_one] using
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ) 1
  have hinv_compat : ∀ {D₁ D₂ : TauCeti.Subcoalgebra K C} (h₁ : FiniteDimensional K D₁.toSubmodule)
      (h₂ : FiniteDimensional K D₂.toSubmodule) (hle : D₁ ≤ D₂) (c : C) (hc : c ∈ D₁),
      ((↑((hunit_fin D₁ h₁).unit⁻¹) : TauCeti.ConvolutionDual K D₁)).ofConv ⟨c, hc⟩ =
        ((↑((hunit_fin D₂ h₂).unit⁻¹) : TauCeti.ConvolutionDual K D₂)).ofConv ⟨c, hle hc⟩ := by
    intro D₁ D₂ h₁ h₂ hle c hc
    let ι : D₁ →ₗc[K] D₂ :=
      PaperLib.CoalgHom.codRestrict (PaperLib.Subcoalgebra.subtypeCoalgHom D₁) D₂ fun x ↦ by
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact hle x.property
    let r : TauCeti.ConvolutionDual K D₂ →ₐ[K] TauCeti.ConvolutionDual K D₁ := ι.convPrecomp
    have hr_u : r (D₂.dualRestrictAlgHom u) = D₁.dualRestrictAlgHom u :=
      WithConv.ext <| LinearMap.ext fun x ↦ by
        change (D₂.dualRestrictAlgHom u).ofConv (ι x) = (D₁.dualRestrictAlgHom u).ofConv x
        rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply,
          TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
        dsimp only [ι]
        rw [PaperLib.CoalgHom.coe_codRestrict_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
    have hmul : r (↑((hunit_fin D₂ h₂).unit⁻¹) : TauCeti.ConvolutionDual K D₂) *
        D₁.dualRestrictAlgHom u = 1 := by
      have h2 : (↑((hunit_fin D₂ h₂).unit⁻¹) : TauCeti.ConvolutionDual K D₂) *
          D₂.dualRestrictAlgHom u = 1 := by
        simpa only [IsUnit.unit_spec] using Units.inv_mul (hunit_fin D₂ h₂).unit
      rw [← hr_u, ← map_mul, h2, map_one]
    have heq : (↑((hunit_fin D₁ h₁).unit⁻¹) : TauCeti.ConvolutionDual K D₁) =
        r (↑((hunit_fin D₂ h₂).unit⁻¹) : TauCeti.ConvolutionDual K D₂) := by
      have h1 : D₁.dualRestrictAlgHom u *
          (↑((hunit_fin D₁ h₁).unit⁻¹) : TauCeti.ConvolutionDual K D₁) = 1 := by
        simpa only [IsUnit.unit_spec] using Units.mul_inv (hunit_fin D₁ h₁).unit
      calc (↑((hunit_fin D₁ h₁).unit⁻¹) : TauCeti.ConvolutionDual K D₁)
          = 1 * (↑((hunit_fin D₁ h₁).unit⁻¹) : TauCeti.ConvolutionDual K D₁) := (one_mul _).symm
        _ = (r (↑((hunit_fin D₂ h₂).unit⁻¹) : TauCeti.ConvolutionDual K D₂) *
              D₁.dualRestrictAlgHom u) *
              (↑((hunit_fin D₁ h₁).unit⁻¹) : TauCeti.ConvolutionDual K D₁) := by rw [hmul]
        _ = r (↑((hunit_fin D₂ h₂).unit⁻¹) : TauCeti.ConvolutionDual K D₂) *
              (D₁.dualRestrictAlgHom u *
                (↑((hunit_fin D₁ h₁).unit⁻¹) : TauCeti.ConvolutionDual K D₁)) := mul_assoc _ _ _
        _ = r (↑((hunit_fin D₂ h₂).unit⁻¹) : TauCeti.ConvolutionDual K D₂) := by
              rw [h1, mul_one]
    have hιc : ι ⟨c, hc⟩ = ⟨c, hle hc⟩ := Subtype.ext <| by
      dsimp only [ι]
      rw [PaperLib.CoalgHom.coe_codRestrict_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
    simpa [r, hιc] using DFunLike.congr_fun (congrArg WithConv.ofConv heq) ⟨c, hc⟩
  let vFun : C → K := fun c ↦
    let D := (TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) c).choose
    let hD :=
      (TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) c).choose_spec
    ((↑((hunit_fin D hD.1).unit⁻¹) : TauCeti.ConvolutionDual K D)).ofConv ⟨c, hD.2⟩
  have hv_eq : ∀ (D : TauCeti.Subcoalgebra K C) (hD : FiniteDimensional K D.toSubmodule)
      (c : C) (hc : c ∈ D),
      vFun c = ((↑((hunit_fin D hD).unit⁻¹) : TauCeti.ConvolutionDual K D)).ofConv ⟨c, hc⟩ := by
    intro D hD c hc
    let D₀ := (TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) c).choose
    let hD₀ :=
      (TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) c).choose_spec
    have hsup_fin : FiniteDimensional K (D₀ ⊔ D).toSubmodule := by
      have _ : Module.Finite K D₀.toSubmodule := hD₀.1
      have _ : Module.Finite K D.toSubmodule := hD
      exact TauCeti.Subcoalgebra.sup_finite D₀ D
    exact (hinv_compat hD₀.1 hsup_fin le_sup_left c hD₀.2).trans
      (hinv_compat hD hsup_fin le_sup_right c hc).symm
  let vLin : Module.Dual K C :=
    { toFun := vFun
      map_add' := fun x y ↦ by
        obtain ⟨D₁, hD₁, hx⟩ :=
          TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) x
        obtain ⟨D₂, hD₂, hy⟩ :=
          TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) y
        have hsup : FiniteDimensional K (D₁ ⊔ D₂).toSubmodule :=
          TauCeti.Subcoalgebra.sup_finite D₁ D₂
        have hx' : x ∈ D₁ ⊔ D₂ := (le_sup_left : D₁ ≤ D₁ ⊔ D₂) hx
        have hy' : y ∈ D₁ ⊔ D₂ := (le_sup_right : D₂ ≤ D₁ ⊔ D₂) hy
        rw [hv_eq (D₁ ⊔ D₂) hsup (x + y) (add_mem hx' hy'), hv_eq (D₁ ⊔ D₂) hsup x hx',
          hv_eq (D₁ ⊔ D₂) hsup y hy', ← map_add]
        rfl
      map_smul' := fun r x ↦ by
        obtain ⟨D, hD, hx⟩ :=
          TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) x
        rw [hv_eq D hD (r • x) (SMulMemClass.smul_mem r hx), hv_eq D hD x hx, RingHom.id_apply,
          ← map_smul]
        rfl }
  let v : TauCeti.ConvolutionDual K C := WithConv.toConv vLin
  have hv_res : ∀ (D : TauCeti.Subcoalgebra K C) (hD : FiniteDimensional K D.toSubmodule),
      D.dualRestrictAlgHom v = (↑((hunit_fin D hD).unit⁻¹) : TauCeti.ConvolutionDual K D) :=
    fun D hD ↦ WithConv.ext <| LinearMap.ext fun x ↦ by
      rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply]
      exact hv_eq D hD x.val x.property
  have hvu : v * u = 1 := WithConv.ext <| LinearMap.ext fun c ↦ by
    obtain ⟨D, hD, hc⟩ := TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) c
    have hmul : D.dualRestrictAlgHom (v * u) = 1 := by
      rw [map_mul, hv_res D hD]
      simpa only [IsUnit.unit_spec] using Units.inv_mul (hunit_fin D hD).unit
    have h1 := DFunLike.congr_fun (congrArg WithConv.ofConv hmul) ⟨c, hc⟩
    rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply] at h1
    simpa [LinearMap.ofConv_one_eq_counit] using h1
  have huv : u * v = 1 := WithConv.ext <| LinearMap.ext fun c ↦ by
    obtain ⟨D, hD, hc⟩ := TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) c
    have hmul : D.dualRestrictAlgHom (u * v) = 1 := by
      rw [map_mul, hv_res D hD]
      simpa only [IsUnit.unit_spec] using Units.mul_inv (hunit_fin D hD).unit
    have h1 := DFunLike.congr_fun (congrArg WithConv.ofConv hmul) ⟨c, hc⟩
    rw [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply] at h1
    simpa [LinearMap.ofConv_one_eq_counit] using h1
  exact ⟨⟨u, v, huv, hvu⟩, rfl⟩

/-- Unconditionally for every `K`-coalgebra `C`, `J(C*)^⊤ = Corad(C)`. -/
theorem convCoannihilator_jacobson_convDual :
    convCoannihilator (Ring.jacobson (TauCeti.ConvolutionDual K C) :
        Set (TauCeti.ConvolutionDual K C)) = (coradical K C).toSubmodule := by
  rw [jacobson_convDual_eq_convAnnihilator_coradical]
  have hset : ((coradical K C).convAnnihilatorIdeal : Set (TauCeti.ConvolutionDual K C)) =
      (convAnnihilator (R := K) ((coradical K C).toSubmodule : Set C) :
        Set (TauCeti.ConvolutionDual K C)) := by
    ext f; simp [TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal]
  rw [hset]
  exact convCoannihilator_convAnnihilator_eq (coradical K C).toSubmodule

/-- Canonical `K`-algebra isomorphism
`(C* ⧸ J(C*)) ≃ₐ[K] (∀ S : SimpleSubcoalgebra K C, S.1*)` decomposing the radical quotient of
`TauCeti.ConvolutionDual K C` as the direct product of the simple Artinian duals `S*`. -/
noncomputable def quotientJacobsonDualAlgEquivPi :
    (TauCeti.ConvolutionDual K C ⧸ Ring.jacobson (TauCeti.ConvolutionDual K C)) ≃ₐ[K]
      (∀ S : SimpleSubcoalgebra K C, TauCeti.ConvolutionDual K S.val) :=
  (Ideal.quotientEquivAlgOfEq K (jacobson_convDual_eq_convAnnihilator_coradical K C)).trans
    ((coradical K C).quotientConvAnnihilatorAlgEquiv.trans (coradicalDualAlgEquivPi K C))

@[simp, grind =] theorem quotientJacobsonDualAlgEquivPi_apply
    (f : TauCeti.ConvolutionDual K C) (S : SimpleSubcoalgebra K C) (x : S.val) :
    (quotientJacobsonDualAlgEquivPi K C
      (Ideal.Quotient.mk (Ring.jacobson (TauCeti.ConvolutionDual K C)) f) S).ofConv x =
      f.ofConv x.val := by
  simp only [quotientJacobsonDualAlgEquivPi, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, coradicalDualAlgEquivPi_apply,
    TauCeti.Subcoalgebra.quotientConvAnnihilatorAlgEquiv_mk,
    SimpleSubcoalgebra.coe_toCoradicalCoalgHom_apply]

end Coradical

end Coalgebra
