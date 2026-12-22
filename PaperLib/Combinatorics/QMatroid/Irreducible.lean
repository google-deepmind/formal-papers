module

public import PaperLib.Combinatorics.QMatroid.DirectSum
public import Mathlib.LinearAlgebra.Projection

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Irreducible and Full Q-Matroids and Direct-Sum Decompositions

Irreducibility, reducibility, fullness, cyclic-flat restriction, trivial/free factor splitting,
and the cyclic-flat irreducibility criterion for $q$-matroids over a division ring or field `F`.

## Main declarations

- **Fullness, reducibility, and irreducibility**: `QMatroid.IsFull`, `QMatroid.isFull_def`,
  `QMatroid.isFull_iff_closure_bot_and_cyc_top`, `QMatroid.IsFull.closure_bot`,
  `QMatroid.IsFull.cyc_top`, `QMatroid.IsFull.isCyclicFlat_bot`, `QMatroid.IsFull.isCyclicFlat_top`,
  `QMatroid.isFull_iff_isCyclicFlat_bot_and_top`, `QMatroid.IsFull.rk_eq_zero_iff`,
  `QMatroid.Equiv.map_closure`, `QMatroid.Equiv.map_isFull_iff`, `QMatroid.IsEquiv.isFull_iff`,
  `QMatroid.directSum_isFull_iff`, `QMatroid.isFull_dual_iff`, `QMatroid.IsReducible`,
  `QMatroid.isReducible_def`, `QMatroid.Equiv.map_isReducible_iff`,
  `QMatroid.IsEquiv.isReducible_iff`, `QMatroid.IsIrreducible`, `QMatroid.isIrreducible_def`,
  `QMatroid.IsIrreducible.nontrivial`, `QMatroid.IsIrreducible.not_isReducible`,
  `QMatroid.isIrreducible_of_finrank_eq_one`, `QMatroid.IsEquiv.isIrreducible_iff`,
  `QMatroid.isReducible_dual_iff`, `QMatroid.isIrreducible_dual_iff`.
- **Equivalence transport and cyclic-flat restriction**:
  `QMatroid.IsEquiv.exists_isCompl_restrict_directSum`, `QMatroid.IsReducible.of_directSum_isEquiv`,
  `QMatroid.isReducible_iff_exists_directSum`, `QMatroid.restrict_isCyclicFlat_iff`,
  `QMatroid.restrict_isCyclicFlat_comap_iff`.
- **Splitting off free and trivial factors**: `QMatroid.restrict_compl_cyc_top_eq_free`,
  `QMatroid.restrict_cyc_top_isCyclicFlat_iff`, `QMatroid.restrictCycTopDirectSumEquiv`,
  `QMatroid.restrict_cyc_top_directSum_isEquiv`, `QMatroid.mem_closure_bot_iff_rk_span_singleton`,
  `QMatroid.restrict_closure_bot_eq_trivial`, `QMatroid.rk_eq_restrict_compl_closure_bot`,
  `QMatroid.restrictClosureBotDirectSumEquiv`,
  `QMatroid.restrict_closure_bot_directSum_isEquiv`, `QMatroid.exists_splitOff_full`,
  `QMatroid.splitOff_full_unique`, `QMatroid.single_cyclicFlat_iff_closure_bot_eq_cyc_top`,
  `QMatroid.single_cyclicFlat_props`,
  `QMatroid.closure_bot_eq_cyc_top_iff_isEquiv_trivial_directSum_free`.
- **Sum of flats and irreducibility criterion**: `QMatroid.isBasis_sup_of_isFlat_inf_eq_bot`,
  `QMatroid.rk_sup_eq_add_of_le_isFlat`, `QMatroid.IsFull.isCyclicFlat_of_isCompl`,
  `QMatroid.IsFull.isFull_of_directSum`,
  `QMatroid.isIrreducible_iff_isFull_and_not_exists_splitting`,
  `QMatroid.trivial_isIrreducible_iff`, `QMatroid.free_isIrreducible_iff`,
  `QMatroid.uniform_isIrreducible`, `QMatroid.eq_uniform_of_cyclicFlat_eq_bot_top`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Submodule

namespace QMatroid

/-! ### Private Helpers -/

section PrivateHelpers

variable {F E E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_symm_map_eq (e : E₁ ≃ₗ[F] E₂) (V : Submodule F E₁) :
    (V.map e.toLinearMap).map e.symm.toLinearMap = V := by
  rw [← Submodule.map_comp]; ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_map_symm_eq (e : E₁ ≃ₗ[F] E₂) (W : Submodule F E₂) :
    (W.map e.symm.toLinearMap).map e.toLinearMap = W := by
  rw [← Submodule.map_comp]; ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma mem_map_iff_equiv (e : E₁ ≃ₗ[F] E₂) (V : Submodule F E₁) (x : E₁) :
    e x ∈ V.map e.toLinearMap ↔ x ∈ V :=
  ⟨fun ⟨_, hz, hzx⟩ ↦ e.injective hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_sSup_linearMap_divRing (f : E₁ →ₗ[F] E₂) (S : Set (Submodule F E₁)) :
    (sSup S).map f = sSup ((fun C : Submodule F E₁ ↦ C.map f) '' S) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨C, hC, hEq⟩ ↦ hEq ▸ Submodule.map_mono (le_sSup hC))
  rw [Submodule.map_le_iff_le_comap]
  exact sSup_le fun C hC ↦ (Submodule.map_le_iff_le_comap).mp (le_sSup ⟨C, hC, rfl⟩)

omit [FiniteDimensional F E] in
private lemma exists_isCompl_within_divRing {A B : Submodule F E} (hAB : A ≤ B) :
    ∃ C : Submodule F E, C ≤ B ∧ A ⊓ C = ⊥ ∧ A ⊔ C = B := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  refine ⟨C'.map B.subtype, map_subtype_le B C', eq_bot_iff.mpr fun x ⟨hxA, hxC⟩ ↦ ?_,
    le_antisymm (sup_le hAB (map_subtype_le B C')) fun x hxB ↦ ?_⟩
  · rcases mem_map.mp hxC with ⟨⟨y, hyB⟩, hyC', rfl⟩
    have hm : (⟨y, hyB⟩ : B) ∈ A.comap B.subtype ⊓ C' := ⟨hxA, hyC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm
  · rcases mem_sup.mp (hC'.sup_eq_top ▸ Submodule.mem_top :
      (⟨x, hxB⟩ : B) ∈ A.comap B.subtype ⊔ C') with ⟨⟨a, _⟩, ha, ⟨c, _⟩, hc, hsum⟩
    have hsum' : a + c = x := congrArg Subtype.val hsum; rw [← hsum']
    exact add_mem (mem_sup_left ha) (mem_sup_right (mem_map_of_mem hc))

private lemma isCircuit_le_cyc_divRing (M : QMatroid F E) {C V : Submodule F E}
    (hC : M.IsCircuit C) (hCV : C ≤ V) : C ≤ M.cyc V := by
  intro x hxC; refine ⟨hCV hxC, fun W hWV hsup ↦ ?_⟩
  by_cases hxW : x ∈ W
  · rw [sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hxW))] at hsup; rw [hsup]
  · have hdimV : Module.finrank F V = Module.finrank F W + 1 := by
      rw [← hsup, Submodule.finrank_sup_span_singleton hxW]
    have hCW_indep : M.IsIndep (C ⊓ W) :=
      hC.2 (C ⊓ W) (lt_of_le_of_ne inf_le_left fun heq ↦ hxW ((heq ▸ hxC).2))
    have hC_dep := (M.isDep_iff_rk_lt_finrank C).mp hC.1
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq C W
    have hdim_sup : Module.finrank F ↥(C ⊔ W) ≤ Module.finrank F V :=
      Submodule.finrank_mono (sup_le hCV hWV)
    have hrk_CW : M.rk (C ⊓ W) = M.rk C := by
      have hle := M.rk_mono (inf_le_left : C ⊓ W ≤ C); have hd := hCW_indep.rk_eq_finrank; omega
    have hCW_sup : C ⊔ W = V := le_antisymm (sup_le hCV hWV)
      (hsup ▸ sup_le le_sup_right (span_le.mpr (Set.singleton_subset_iff.mpr (mem_sup_left hxC))))
    have hsub := M.rk_submodular C W; rw [hCW_sup, hrk_CW] at hsub
    have hW_le := M.rk_mono hWV; omega

private lemma le_cyc_of_isOpen_divRing {M : QMatroid F E} {U V : Submodule F E}
    (hU : M.IsOpen U) (hUV : U ≤ V) : U ≤ M.cyc V := by
  rcases hU with ⟨S, hS, rfl⟩
  exact sSup_le fun C hCS ↦ isCircuit_le_cyc_divRing M (hS C hCS) ((le_sSup hCS).trans hUV)

private lemma cyc_eq_sSup_isCircuit_divRing (M : QMatroid F E) (V : Submodule F E) :
    M.cyc V = sSup {C | M.IsCircuit C ∧ C ≤ V} := by
  set O : Submodule F E := sSup {C | M.IsCircuit C ∧ C ≤ V}
  have hOV : O ≤ V := sSup_le fun _ h ↦ h.2
  refine le_antisymm (fun x hx ↦ ?_) (sSup_le fun C ⟨hC, hCV⟩ ↦ isCircuit_le_cyc_divRing M hC hCV)
  by_contra hxO
  obtain ⟨K, hKV, hinf, hsup⟩ := exists_isCompl_within_divRing
    (sup_le hOV (span_le.mpr (Set.singleton_subset_iff.mpr hx.1)))
  let W : Submodule F E := O ⊔ K
  have hxW : x ∉ W := fun hmem ↦ by
    rcases mem_sup.mp hmem with ⟨o, ho, k, hk, hsum⟩
    have hkmem : k ∈ (O ⊔ F ∙ x) ⊓ K := ⟨by
      rw [← sub_eq_of_eq_add' hsum.symm]
      exact sub_mem (mem_sup_right (mem_span_singleton_self x)) (mem_sup_left ho), hk⟩
    rw [hinf, Submodule.mem_bot] at hkmem; rw [hkmem, add_zero] at hsum; exact hxO (hsum ▸ ho)
  have hrkW : M.rk W = M.rk V :=
    hx.2 W (sup_le hOV hKV) (by rw [← hsup, sup_assoc, sup_comm K (F ∙ x), ← sup_assoc])
  obtain ⟨I, hIW, hI, _⟩ := M.exists_isBasis W
  have hxI : x ∉ I := fun hxI ↦ hxW (hIW hxI)
  have hIxV : I ⊔ F ∙ x ≤ V := sup_le (hIW.trans (sup_le hOV hKV))
    (span_le.mpr (Set.singleton_subset_iff.mpr hx.1))
  have hdep : M.IsDep (I ⊔ F ∙ x) := by
    rw [M.isDep_iff_rk_lt_finrank, Submodule.finrank_sup_span_singleton hxI, ← hI.rk_eq_finrank]
    have hle := M.rk_mono hIxV; omega
  obtain ⟨C, hCIx, hC⟩ := hdep.exists_isCircuit_le
  have hCO : C ≤ O := le_sSup (⟨hC, hCIx.trans hIxV⟩ : C ∈ {C | M.IsCircuit C ∧ C ≤ V})
  refine hC.1 (hI.mono fun y hy ↦ ?_)
  rcases mem_sup.mp (hCIx hy) with ⟨u, huI, z, hz, rfl⟩
  rcases mem_span_singleton.mp hz with ⟨c, rfl⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using huI
  · exfalso; apply hxW
    have hcx : c • x ∈ W := by simpa using W.sub_mem ((le_sup_left : O ≤ W) (hCO hy)) (hIW huI)
    simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ hcx

private lemma isOpen_cyc_divRing (M : QMatroid F E) (V : Submodule F E) : M.IsOpen (M.cyc V) :=
  ⟨{C | M.IsCircuit C ∧ C ≤ V}, fun _ h ↦ h.1, cyc_eq_sSup_isCircuit_divRing M V⟩

private lemma directSum_cyc_top_divRing (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (M₁.directSum M₂).cyc ⊤ = (M₁.cyc ⊤).prod (M₂.cyc ⊤) := by
  refine le_antisymm ?_ ?_
  · rintro ⟨x₁, x₂⟩ hx
    refine ⟨⟨Submodule.mem_top, fun W₁ _ hW₁ ↦ ?_⟩, ⟨Submodule.mem_top, fun W₂ _ hW₂ ↦ ?_⟩⟩
    · have hsup : W₁.prod (⊤ : Submodule F E₂) ⊔ F ∙ (x₁, x₂) = ⊤ :=
        eq_top_iff.mpr fun ⟨a₁, a₂⟩ _ ↦ by
          have hx10 : (x₁, (0 : E₂)) ∈ W₁.prod (⊤ : Submodule F E₂) ⊔ F ∙ (x₁, x₂) := by
            have hsub : (x₁, x₂) - ((0 : E₁), x₂) = (x₁, (0 : E₂)) := by simp
            rw [← hsub]; exact sub_mem (mem_sup_right (mem_span_singleton_self _))
              (mem_sup_left ⟨W₁.zero_mem, Submodule.mem_top⟩)
          rcases mem_sup.mp (hW₁ ▸ Submodule.mem_top : a₁ ∈ W₁ ⊔ F ∙ x₁) with
            ⟨w₁, hw₁, z₁, hz₁, rfl⟩
          rcases mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
          have hsum : (w₁, a₂) + c • (x₁, (0 : E₂)) = (w₁ + c • x₁, a₂) := by simp
          rw [← hsum]; exact add_mem (mem_sup_left ⟨hw₁, Submodule.mem_top⟩) (smul_mem _ c hx10)
      have hrk := hx.2 (W₁.prod ⊤) le_top hsup
      rw [directSum_rk_prod, ← Submodule.prod_top, directSum_rk_prod] at hrk; omega
    · have hsup : (⊤ : Submodule F E₁).prod W₂ ⊔ F ∙ (x₁, x₂) = ⊤ :=
        eq_top_iff.mpr fun ⟨a₁, a₂⟩ _ ↦ by
          have h0x2 : ((0 : E₁), x₂) ∈ (⊤ : Submodule F E₁).prod W₂ ⊔ F ∙ (x₁, x₂) := by
            have hsub : (x₁, x₂) - (x₁, (0 : E₂)) = ((0 : E₁), x₂) := by simp
            rw [← hsub]; exact sub_mem (mem_sup_right (mem_span_singleton_self _))
              (mem_sup_left ⟨Submodule.mem_top, W₂.zero_mem⟩)
          rcases mem_sup.mp (hW₂ ▸ Submodule.mem_top : a₂ ∈ W₂ ⊔ F ∙ x₂) with
            ⟨w₂, hw₂, z₂, hz₂, rfl⟩
          rcases mem_span_singleton.mp hz₂ with ⟨c, rfl⟩
          have hsum : (a₁, w₂) + c • ((0 : E₁), x₂) = (a₁, w₂ + c • x₂) := by simp
          rw [← hsum]; exact add_mem (mem_sup_left ⟨Submodule.mem_top, hw₂⟩) (smul_mem _ c h0x2)
      have hrk := hx.2 ((⊤ : Submodule F E₁).prod W₂) le_top hsup
      rw [directSum_rk_prod, ← Submodule.prod_top, directSum_rk_prod] at hrk; omega
  · rw [LinearMap.prod_eq_sup_map]; refine sup_le ?_ ?_
    · rcases isOpen_cyc_divRing M₁ ⊤ with ⟨S₁, hS₁, hEq₁⟩; rw [hEq₁, map_sSup_linearMap_divRing]
      exact sSup_le fun _ ⟨C₁, hC₁, hCeq⟩ ↦
        hCeq ▸ isCircuit_le_cyc_divRing _ (M₁.directSum_isCircuit_map_inl M₂ (hS₁ C₁ hC₁)) le_top
    · rcases isOpen_cyc_divRing M₂ ⊤ with ⟨S₂, hS₂, hEq₂⟩; rw [hEq₂, map_sSup_linearMap_divRing]
      exact sSup_le fun _ ⟨C₂, hC₂, hCeq⟩ ↦
        hCeq ▸ isCircuit_le_cyc_divRing _ (M₁.directSum_isCircuit_map_inr M₂ (hS₂ C₂ hC₂)) le_top

private lemma finrank_submodule_prod_divRing (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    Module.finrank F ↥(V₁.prod V₂) = Module.finrank F V₁ + Module.finrank F V₂ :=
  (V₁.prodEquiv V₂).finrank_eq.trans (Module.finrank_prod (R := F))

private noncomputable def equivRestrict {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (X : Submodule F E₁) :
    (M₁.restrict X).Equiv (M₂.restrict (X.map e.toLinearEquiv.toLinearMap)) where
  toLinearEquiv := Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
    e.toLinearEquiv.injective X
  map_rk' V := by
    have hmap : (V.map (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
        e.toLinearEquiv.injective X).toLinearMap).map
        (X.map e.toLinearEquiv.toLinearMap).subtype =
        (V.map X.subtype).map e.toLinearEquiv.toLinearMap := by
      ext y; simp only [Submodule.mem_map, Submodule.coe_subtype]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, ⟨u, huV, hwu⟩, hy⟩; subst hwu; exact ⟨u.val, ⟨u, huV, rfl⟩, hy⟩
      · rintro ⟨x, ⟨u, huV, rfl⟩, rfl⟩
        exact ⟨⟨e.toLinearEquiv u.val, ⟨u.val, u.property, rfl⟩⟩, ⟨u, huV, rfl⟩, rfl⟩
    rw [restrict_rk_apply, restrict_rk_apply, hmap, e.map_rk]

private def equivContract {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (X : Submodule F E₁) :
    (M₁.contract X).Equiv (M₂.contract (X.map e.toLinearEquiv.toLinearMap)) :=
  let Y := X.map e.toLinearEquiv.toLinearMap
  have h1 : X ≤ Y.comap e.toLinearEquiv.toLinearMap := fun x hx ↦ ⟨x, hx, rfl⟩
  have h2 : Y ≤ X.comap e.toLinearEquiv.symm.toLinearMap := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  let eQ : (E₁ ⧸ X) ≃ₗ[F] (E₂ ⧸ Y) :=
    LinearEquiv.ofLinearMap (X.mapQ Y e.toLinearEquiv.toLinearMap h1)
      (Y.mapQ X e.toLinearEquiv.symm.toLinearMap h2) (by ext q; simp) (by ext q; simp)
  { toLinearEquiv := eQ
    map_rk' := fun U ↦ by
      have hcomap : (U.map eQ.toLinearMap).comap Y.mkQ =
          (U.comap X.mkQ).map e.toLinearEquiv.toLinearMap := by
        ext y; obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
        simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
          mem_map_iff_equiv e.toLinearEquiv (U.comap X.mkQ)]
        refine ⟨?_, fun hx ↦ ⟨X.mkQ x, hx, rfl⟩⟩
        rintro ⟨q, hqU, hqeq⟩; have hq : q = X.mkQ x := eQ.injective hqeq; rwa [← hq]
      rw [contract_rk_apply, contract_rk_apply, hcomap, e.map_rk, e.map_rk X] }

omit [FiniteDimensional F E] in
private lemma map_prodEquivOfIsCompl_prod {A B : Submodule F E} (hcompl : IsCompl A B)
    (U₁ : Submodule F A) (U₂ : Submodule F B) :
    (U₁.prod U₂).map (Submodule.prodEquivOfIsCompl A B hcompl).toLinearMap =
      U₁.map A.subtype ⊔ U₂.map B.subtype := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, Submodule.coe_prodEquivOfIsCompl']
    exact add_mem (mem_sup_left ⟨u₁, hu₁, rfl⟩) (mem_sup_right ⟨u₂, hu₂, rfl⟩)
  · rintro _ ⟨u₁, hu₁, rfl⟩; exact ⟨(u₁, 0), ⟨hu₁, U₂.zero_mem⟩, by simp⟩
  · rintro _ ⟨u₂, hu₂, rfl⟩; exact ⟨(0, u₂), ⟨U₁.zero_mem, hu₂⟩, by simp⟩

omit [FiniteDimensional F E] in
private lemma map_prodEquivOfIsCompl_top_bot {A B : Submodule F E} (hcompl : IsCompl A B) :
    ((⊤ : Submodule F A).prod (⊥ : Submodule F B)).map
      (Submodule.prodEquivOfIsCompl A B hcompl).toLinearMap = A := by
  rw [map_prodEquivOfIsCompl_prod, Submodule.map_top, Submodule.range_subtype,
    Submodule.map_bot, sup_bot_eq]

omit [FiniteDimensional F E] in
private lemma map_prodEquivOfIsCompl_bot_top {A B : Submodule F E} (hcompl : IsCompl A B) :
    ((⊥ : Submodule F A).prod (⊤ : Submodule F B)).map
      (Submodule.prodEquivOfIsCompl A B hcompl).toLinearMap = B := by
  rw [map_prodEquivOfIsCompl_prod, Submodule.map_bot, Submodule.map_top,
    Submodule.range_subtype, bot_sup_eq]

end PrivateHelpers

private lemma nontrivial_of_linearEquiv {F A B : Type*} [DivisionRing F] [AddCommGroup A]
    [Module F A] [AddCommGroup B] [Module F B] (e : A ≃ₗ[F] B) [h : Nontrivial A] : Nontrivial B :=
  let ⟨⟨x, y, hxy⟩⟩ := h; ⟨⟨e x, e y, e.injective.ne hxy⟩⟩

private lemma nontrivial_iff_finrank_pos (F E : Type*) [DivisionRing F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] : Nontrivial E ↔ 0 < Module.finrank F E := by
  refine ⟨fun ⟨⟨x, y, hxy⟩⟩ ↦ Nat.pos_of_ne_zero fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · have htop : (⊤ : Submodule F E) = ⊥ := Submodule.finrank_eq_zero.mp (by rwa [finrank_top])
    exact hxy (((Submodule.mem_bot F).mp (htop ▸ Submodule.mem_top : x ∈ ⊥)).trans
      ((Submodule.mem_bot F).mp (htop ▸ Submodule.mem_top : y ∈ ⊥)).symm)
  · have hne : (⊤ : Submodule F E) ≠ ⊥ := fun htop ↦ by
      have := congrArg (fun S : Submodule F E ↦ Module.finrank F S) htop
      rw [finrank_top, finrank_bot] at this; omega
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne; exact ⟨⟨x, 0, hx0⟩⟩

private lemma nontrivial_iff_ne_bot {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
    (U : Submodule F E) : Nontrivial U ↔ U ≠ ⊥ := by
  refine ⟨fun hU hbot ↦ ?_, fun hne ↦ ?_⟩
  · subst hbot; obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hU
    exact hxy (Subtype.ext (((Submodule.mem_bot F).mp hx).trans ((Submodule.mem_bot F).mp hy).symm))
  · obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨⟨⟨x, hxU⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩

/-! ### 1. Full, Reducible, and Irreducible Q-Matroids -/

section FullAndIrreducibleDivRing

variable {F E E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- A $q$-matroid `M` is *full* if its loop space `M.closure ⊥` is `⊥` and its top cyclic core
`M.cyc ⊤` is `⊤`. -/
def IsFull (M : QMatroid F E) : Prop := M.closure ⊥ = ⊥ ∧ M.cyc ⊤ = ⊤

/-- Unfolded characterization of `QMatroid.IsFull`. -/
@[simp] theorem isFull_def (M : QMatroid F E) : M.IsFull ↔ M.closure ⊥ = ⊥ ∧ M.cyc ⊤ = ⊤ :=
  Iff.rfl

/-- `M` is full iff `M.closure ⊥ = ⊥` and `M.cyc ⊤ = ⊤`. -/
theorem isFull_iff_closure_bot_and_cyc_top (M : QMatroid F E) :
    M.IsFull ↔ M.closure ⊥ = ⊥ ∧ M.cyc ⊤ = ⊤ := Iff.rfl

/-- In a full $q$-matroid `M`, the loop space `M.closure ⊥` equals `⊥`. -/
theorem IsFull.closure_bot {M : QMatroid F E} (h : M.IsFull) : M.closure ⊥ = ⊥ := h.1

/-- In a full $q$-matroid `M`, the top cyclic core `M.cyc ⊤` equals `⊤`. -/
theorem IsFull.cyc_top {M : QMatroid F E} (h : M.IsFull) : M.cyc ⊤ = ⊤ := h.2

/-- In a full $q$-matroid `M`, the zero subspace `⊥` is a cyclic flat. -/
theorem IsFull.isCyclicFlat_bot {M : QMatroid F E} (h : M.IsFull) : M.IsCyclicFlat ⊥ :=
  ⟨h.closure_bot ▸ M.isFlat_closure ⊥, M.isOpen_bot⟩

/-- In a full $q$-matroid `M`, the ambient space `⊤` is a cyclic flat. -/
theorem IsFull.isCyclicFlat_top {M : QMatroid F E} (h : M.IsFull) : M.IsCyclicFlat ⊤ :=
  ⟨M.isFlat_top, h.cyc_top ▸ isOpen_cyc_divRing M ⊤⟩

/-- A $q$-matroid `M` is full iff `⊥` and `⊤` are both cyclic flats of `M`. -/
theorem isFull_iff_isCyclicFlat_bot_and_top (M : QMatroid F E) :
    M.IsFull ↔ M.IsCyclicFlat ⊥ ∧ M.IsCyclicFlat ⊤ :=
  ⟨fun h ↦ ⟨h.isCyclicFlat_bot, h.isCyclicFlat_top⟩,
   fun ⟨hbot, htop⟩ ↦ ⟨(M.isFlat_iff_closure_eq ⊥).mp hbot.isFlat,
     le_antisymm (M.cyc_le ⊤) (le_cyc_of_isOpen_divRing htop.isOpen le_rfl)⟩⟩

/-- In a full $q$-matroid `M`, a subspace has rank `0` iff it is `⊥`. -/
theorem IsFull.rk_eq_zero_iff {M : QMatroid F E} (h : M.IsFull) (V : Submodule F E) :
    M.rk V = 0 ↔ V = ⊥ := by
  refine ⟨fun hrk ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun hV ↦ hV ▸ M.rk_bot⟩
  have hle : M.rk (F ∙ x) ≤ M.rk V := M.rk_mono (span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have hx0 : M.rk (F ∙ x) = 0 := by omega
  have hmem : x ∈ M.closure ⊥ := (M.mem_closure_bot_iff x).mpr hx0
  rwa [h.closure_bot, Submodule.mem_bot] at hmem

/-- Linear equivalence of $q$-matroids intertwines the closure operator. -/
theorem Equiv.map_closure {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (V : Submodule F E₁) :
    M₂.closure (V.map e.toLinearEquiv.toLinearMap) =
      (M₁.closure V).map e.toLinearEquiv.toLinearMap := by
  ext y; obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
  rw [mem_closure_iff, mem_map_iff_equiv e.toLinearEquiv (M₁.closure V), mem_closure_iff]
  have hsup : V.map e.toLinearEquiv.toLinearMap ⊔ F ∙ e.toLinearEquiv x =
      (V ⊔ F ∙ x).map e.toLinearEquiv.toLinearMap := by
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]; rfl
  rw [hsup, e.map_rk, e.map_rk]

/-- Linear equivalence preserves fullness of $q$-matroids. -/
theorem Equiv.map_isFull_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) :
    M₂.IsFull ↔ M₁.IsFull := by
  rw [isFull_def, isFull_def]
  have hcl : M₂.closure ⊥ = (M₁.closure ⊥).map e.toLinearEquiv.toLinearMap := by
    simpa only [Submodule.map_bot] using e.map_closure ⊥
  have hcyc : M₂.cyc ⊤ = (M₁.cyc ⊤).map e.toLinearEquiv.toLinearMap := by
    simpa only [Submodule.map_top, LinearEquiv.range] using e.map_cyc ⊤
  rw [hcl, hcyc]
  refine and_congr ?_ ?_
  · rw [← Submodule.map_bot (f := e.toLinearEquiv.toLinearMap)]
    exact (Submodule.map_injective_of_injective e.toLinearEquiv.injective).eq_iff
  · conv_lhs => rhs; rw [← LinearEquiv.range e.toLinearEquiv, ← Submodule.map_top]
    exact (Submodule.map_injective_of_injective e.toLinearEquiv.injective).eq_iff

/-- Linearly equivalent $q$-matroids are simultaneously full or non-full. -/
theorem IsEquiv.isFull_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂) :
    M₁.IsFull ↔ M₂.IsFull :=
  let ⟨e⟩ := h; e.map_isFull_iff.symm

/-- `M₁.directSum M₂` is full iff both `M₁` and `M₂` are full. -/
theorem directSum_isFull_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (M₁.directSum M₂).IsFull ↔ M₁.IsFull ∧ M₂.IsFull := by
  rw [isFull_def, isFull_def, isFull_def, directSum_closure_bot, directSum_cyc_top_divRing]
  have hbot : (M₁.closure ⊥).prod (M₂.closure ⊥) = ⊥ ↔
      M₁.closure ⊥ = ⊥ ∧ M₂.closure ⊥ = ⊥ := by
    refine ⟨fun h ↦ ⟨eq_bot_iff.mpr fun x₁ hx₁ ↦ ?_, eq_bot_iff.mpr fun x₂ hx₂ ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2, Submodule.prod_bot]⟩
    · have hm : (x₁, (0 : E₂)) ∈ (⊥ : Submodule F (E₁ × E₂)) := h ▸ ⟨hx₁, Submodule.zero_mem _⟩
      exact (Submodule.mem_bot F).mpr (congrArg Prod.fst ((Submodule.mem_bot F).mp hm))
    · have hm : ((0 : E₁), x₂) ∈ (⊥ : Submodule F (E₁ × E₂)) := h ▸ ⟨Submodule.zero_mem _, hx₂⟩
      exact (Submodule.mem_bot F).mpr (congrArg Prod.snd ((Submodule.mem_bot F).mp hm))
  have htop : (M₁.cyc ⊤).prod (M₂.cyc ⊤) = ⊤ ↔ M₁.cyc ⊤ = ⊤ ∧ M₂.cyc ⊤ = ⊤ := by
    refine ⟨fun h ↦ ⟨eq_top_iff.mpr fun x₁ _ ↦ ?_, eq_top_iff.mpr fun x₂ _ ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2, Submodule.prod_top]⟩
    · have hm : (x₁, (0 : E₂)) ∈ (M₁.cyc ⊤).prod (M₂.cyc ⊤) := by rw [h]; exact Submodule.mem_top
      exact hm.1
    · have hm : ((0 : E₁), x₂) ∈ (M₁.cyc ⊤).prod (M₂.cyc ⊤) := by rw [h]; exact Submodule.mem_top
      exact hm.2
  rw [hbot, htop]; tauto

/-- A $q$-matroid `M` on `E` is *reducible* if `E` splits into nontrivial complementary subspaces
`E₁, E₂` such that `M` is linearly equivalent to `(M.restrict E₁).directSum (M.restrict E₂)`. -/
def IsReducible (M : QMatroid F E) : Prop :=
  ∃ (E₁ E₂ : Submodule F E), Nontrivial E₁ ∧ Nontrivial E₂ ∧ IsCompl E₁ E₂ ∧
    M.IsEquiv ((M.restrict E₁).directSum (M.restrict E₂))

/-- Unfolded characterization of `QMatroid.IsReducible`. -/
@[simp] theorem isReducible_def (M : QMatroid F E) :
    M.IsReducible ↔ ∃ (E₁ E₂ : Submodule F E), Nontrivial E₁ ∧ Nontrivial E₂ ∧ IsCompl E₁ E₂ ∧
      M.IsEquiv ((M.restrict E₁).directSum (M.restrict E₂)) := Iff.rfl

private lemma isReducible_of_equiv {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (h : M₁.IsReducible) : M₂.IsReducible := by
  rcases h with ⟨A₁, A₂, hA₁, hA₂, hcompl, hEq⟩
  let φ := e.toLinearEquiv
  exact ⟨A₁.map φ.toLinearMap, A₂.map φ.toLinearMap,
    nontrivial_of_linearEquiv (Submodule.equivMapOfInjective φ.toLinearMap φ.injective A₁),
    nontrivial_of_linearEquiv (Submodule.equivMapOfInjective φ.toLinearMap φ.injective A₂),
    IsCompl.of_eq
      (by rw [← Submodule.map_inf _ φ.injective, hcompl.inf_eq_bot, Submodule.map_bot])
      (by rw [← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_top, LinearEquiv.range]),
    (IsEquiv.symm ⟨e⟩).trans (hEq.trans (IsEquiv.directSum ⟨equivRestrict e A₁⟩
      ⟨equivRestrict e A₂⟩))⟩

/-- Linear equivalence preserves reducibility of $q$-matroids. -/
theorem Equiv.map_isReducible_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) :
    M₂.IsReducible ↔ M₁.IsReducible :=
  ⟨isReducible_of_equiv e.symm, isReducible_of_equiv e⟩

/-- Linearly equivalent $q$-matroids are simultaneously reducible or non-reducible. -/
theorem IsEquiv.isReducible_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂) :
    M₁.IsReducible ↔ M₂.IsReducible :=
  let ⟨e⟩ := h; e.map_isReducible_iff.symm

/-- A $q$-matroid `M` on `E` is *irreducible* if `E` is nontrivial and `M` is not reducible. -/
def IsIrreducible (M : QMatroid F E) : Prop := Nontrivial E ∧ ¬ M.IsReducible

/-- Unfolded characterization of `QMatroid.IsIrreducible`. -/
@[simp] theorem isIrreducible_def (M : QMatroid F E) :
    M.IsIrreducible ↔ Nontrivial E ∧ ¬ M.IsReducible := Iff.rfl

/-- The ground space of an irreducible $q$-matroid is nontrivial. -/
theorem IsIrreducible.nontrivial {M : QMatroid F E} (h : M.IsIrreducible) : Nontrivial E := h.1

/-- An irreducible $q$-matroid is not reducible. -/
theorem IsIrreducible.not_isReducible {M : QMatroid F E} (h : M.IsIrreducible) : ¬ M.IsReducible :=
  h.2

/-- Every $q$-matroid on a `1`-dimensional ground space is irreducible. -/
theorem isIrreducible_of_finrank_eq_one {M : QMatroid F E} (hdim : Module.finrank F E = 1) :
    M.IsIrreducible := by
  refine ⟨(nontrivial_iff_finrank_pos F E).mpr (by omega), ?_⟩
  rintro ⟨E₁, E₂, h1, h2, hcompl, _⟩
  have h1pos := (nontrivial_iff_finrank_pos F E₁).mp h1
  have h2pos := (nontrivial_iff_finrank_pos F E₂).mp h2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq E₁ E₂
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum; omega

/-- Linearly equivalent $q$-matroids are simultaneously irreducible or non-irreducible. -/
theorem IsEquiv.isIrreducible_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂) :
    M₁.IsIrreducible ↔ M₂.IsIrreducible := by
  let ⟨e⟩ := h; rw [isIrreducible_def, isIrreducible_def, h.isReducible_iff]
  exact and_congr_left' ⟨fun _ ↦ nontrivial_of_linearEquiv e.toLinearEquiv,
    fun _ ↦ nontrivial_of_linearEquiv e.symm.toLinearEquiv⟩

end FullAndIrreducibleDivRing

/-! ### 2. Equivalence Transport and Restriction to Cyclic Flats -/

section EquivalenceTransport

variable {F E A B : Type*} [DivisionRing F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup A] [Module F A] [FiniteDimensional F A]
  [AddCommGroup B] [Module F B] [FiniteDimensional F B]

/-- If `M` is linearly equivalent to `N₁.directSum N₂`, then `E` splits into complementary
subspaces `E₁, E₂` such that `(M.restrict E₁).IsEquiv N₁`, `(M.restrict E₂).IsEquiv N₂`, and
`M = ((M.restrict E₁).directSum (M.restrict E₂)).mapEquiv (Submodule.prodEquivOfIsCompl ...)`. -/
theorem IsEquiv.exists_isCompl_restrict_directSum {M : QMatroid F E}
    {N₁ : QMatroid F A} {N₂ : QMatroid F B} (h : M.IsEquiv (N₁.directSum N₂)) :
    ∃ (E₁ E₂ : Submodule F E) (hcompl : IsCompl E₁ E₂),
      (M.restrict E₁).IsEquiv N₁ ∧ (M.restrict E₂).IsEquiv N₂ ∧
      M = ((M.restrict E₁).directSum (M.restrict E₂)).mapEquiv
        (Submodule.prodEquivOfIsCompl E₁ E₂ hcompl) := by
  obtain ⟨e⟩ := h
  let φ : (A × B) ≃ₗ[F] E := e.toLinearEquiv.symm
  let E₁ : Submodule F E := (Submodule.fst F A B).map φ.toLinearMap
  let E₂ : Submodule F E := (Submodule.snd F A B).map φ.toLinearMap
  have hcompl : IsCompl E₁ E₂ := IsCompl.of_eq
    (by rw [← Submodule.map_inf _ φ.injective, Submodule.fst_inf_snd, Submodule.map_bot])
    (by rw [← Submodule.map_sup, Submodule.fst_sup_snd, Submodule.map_top, LinearEquiv.range])
  let e₁ : E₁ ≃ₗ[F] A :=
    (Submodule.equivMapOfInjective φ.toLinearMap φ.injective (Submodule.fst F A B)).symm.trans
      (Submodule.fstEquiv F A B)
  let e₂ : E₂ ≃ₗ[F] B :=
    (Submodule.equivMapOfInjective φ.toLinearMap φ.injective (Submodule.snd F A B)).symm.trans
      (Submodule.sndEquiv F A B)
  have he₁_val : ∀ x₁ : E₁, (x₁ : E) = φ (e₁ x₁, 0) := by
    rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩⟩; obtain rfl := Submodule.mem_fst_iff.mp hab
    have hinv : (Submodule.equivMapOfInjective φ.toLinearMap φ.injective
        (Submodule.fst F A B)).symm ⟨φ (a, 0), ⟨(a, 0), hab, rfl⟩⟩ = ⟨(a, 0), hab⟩ :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    simp [e₁, hinv]
  have he₂_val : ∀ x₂ : E₂, (x₂ : E) = φ (0, e₂ x₂) := by
    rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩⟩; obtain rfl := Submodule.mem_snd_iff.mp hab
    have hinv : (Submodule.equivMapOfInjective φ.toLinearMap φ.injective
        (Submodule.snd F A B)).symm ⟨φ (0, b), ⟨(0, b), hab, rfl⟩⟩ = ⟨(0, b), hab⟩ :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    simp [e₂, hinv]
  let eqv₁ : (M.restrict E₁).Equiv N₁ :=
    { toLinearEquiv := e₁, map_rk' := fun V ↦ by
        have hmap : V.map E₁.subtype =
            ((V.map e₁.toLinearMap).map (LinearMap.inl F A B)).map
              e.symm.toLinearEquiv.toLinearMap := by
          ext y; simp only [Submodule.mem_map, Submodule.coe_subtype, LinearMap.inl_apply]
          refine ⟨fun ⟨x₁, hx₁, hy⟩ ↦ ⟨(e₁ x₁, 0), ⟨e₁ x₁, ⟨x₁, hx₁, rfl⟩, rfl⟩,
              (he₁_val x₁).symm.trans hy⟩, ?_⟩
          rintro ⟨_, ⟨a, ⟨x₁, hx₁, hax⟩, rfl⟩, hy⟩
          have hax' : e₁ x₁ = a := hax; subst hax'; exact ⟨x₁, hx₁, (he₁_val x₁).trans hy⟩
        rw [restrict_rk_apply, hmap, e.symm.map_rk, directSum_rk_map_inl] }
  let eqv₂ : (M.restrict E₂).Equiv N₂ :=
    { toLinearEquiv := e₂, map_rk' := fun V ↦ by
        have hmap : V.map E₂.subtype =
            ((V.map e₂.toLinearMap).map (LinearMap.inr F A B)).map
              e.symm.toLinearEquiv.toLinearMap := by
          ext y; simp only [Submodule.mem_map, Submodule.coe_subtype, LinearMap.inr_apply]
          refine ⟨fun ⟨x₂, hx₂, hy⟩ ↦ ⟨(0, e₂ x₂), ⟨e₂ x₂, ⟨x₂, hx₂, rfl⟩, rfl⟩,
              (he₂_val x₂).symm.trans hy⟩, ?_⟩
          rintro ⟨_, ⟨b, ⟨x₂, hx₂, hbx⟩, rfl⟩, hy⟩
          have hbx' : e₂ x₂ = b := hbx; subst hbx'; exact ⟨x₂, hx₂, (he₂_val x₂).trans hy⟩
        rw [restrict_rk_apply, hmap, e.symm.map_rk, directSum_rk_map_inr] }
  have heqv_apply : ∀ p : E₁ × E₂,
      ((eqv₁.directSum eqv₂).trans e.symm).toLinearEquiv p = φ (e₁ p.1, e₂ p.2) := fun _ ↦ rfl
  have hcomp : ((eqv₁.directSum eqv₂).trans e.symm).toLinearEquiv =
      Submodule.prodEquivOfIsCompl E₁ E₂ hcompl := by
    ext ⟨x₁, x₂⟩
    rw [heqv_apply, Submodule.coe_prodEquivOfIsCompl']
    change φ (e₁ x₁, e₂ x₂) = (x₁ : E) + (x₂ : E)
    rw [he₁_val x₁, he₂_val x₂, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hEq : ((M.restrict E₁).directSum (M.restrict E₂)).mapEquiv
      (Submodule.prodEquivOfIsCompl E₁ E₂ hcompl) = M := by
    rw [← hcomp]; exact ((eqv₁.directSum eqv₂).trans e.symm).mapEquiv_eq
  exact ⟨E₁, E₂, hcompl, ⟨eqv₁⟩, ⟨eqv₂⟩, hEq.symm⟩

/-- If `M` is linearly equivalent to `M₁.directSum M₂` for nontrivial ground spaces `E₁, E₂` in
arbitrary universes, then `M` is reducible. -/
theorem IsReducible.of_directSum_isEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module F E₁]
    [FiniteDimensional F E₁] [Nontrivial E₁] [AddCommGroup E₂] [Module F E₂]
    [FiniteDimensional F E₂] [Nontrivial E₂] {M : QMatroid F E} {M₁ : QMatroid F E₁}
    {M₂ : QMatroid F E₂} (h : M.IsEquiv (M₁.directSum M₂)) : M.IsReducible := by
  obtain ⟨F₁, F₂, hcompl, ⟨e₁⟩, ⟨e₂⟩, _⟩ := h.exists_isCompl_restrict_directSum
  exact ⟨F₁, F₂, nontrivial_of_linearEquiv e₁.toLinearEquiv.symm,
    nontrivial_of_linearEquiv e₂.toLinearEquiv.symm, hcompl, h.trans ⟨(e₁.directSum e₂).symm⟩⟩

end EquivalenceTransport

universe u in
/-- A $q$-matroid `M` on `E : Type u` is reducible iff it is linearly equivalent to
`M₁.directSum M₂` for some $q$-matroids `M₁, M₂` on nontrivial finite-dimensional `F`-vector
spaces in `Type u`. -/
theorem isReducible_iff_exists_directSum {F : Type*} [DivisionRing F] {E : Type u}
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] (M : QMatroid F E) :
    M.IsReducible ↔
      ∃ (E₁ E₂ : Type u) (_ : AddCommGroup E₁) (_ : Module F E₁) (_ : FiniteDimensional F E₁)
        (_ : Nontrivial E₁) (_ : AddCommGroup E₂) (_ : Module F E₂) (_ : FiniteDimensional F E₂)
        (_ : Nontrivial E₂) (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂),
        M.IsEquiv (M₁.directSum M₂) :=
  ⟨fun ⟨E₁, E₂, h1, h2, _, hEq⟩ ↦ ⟨↥E₁, ↥E₂, inferInstance, inferInstance, inferInstance, h1,
    inferInstance, inferInstance, inferInstance, h2, M.restrict E₁, M.restrict E₂, hEq⟩,
   fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ ↦ IsReducible.of_directSum_isEquiv hEq⟩

section DualityIrreducibility

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- `M.dual B hB hBsymm` is full iff `M` is full. -/
theorem isFull_dual_iff (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (M.dual B hB hBsymm).IsFull ↔ M.IsFull := by
  have hbot : B.orthogonal ⊥ = ⊤ := eq_top_iff.mpr fun x _ y hy ↦ by
    rw [(Submodule.mem_bot F).mp hy, map_zero, LinearMap.zero_apply]
  rw [isFull_iff_isCyclicFlat_bot_and_top, isFull_iff_isCyclicFlat_bot_and_top,
    M.dual_isCyclicFlat_iff B hB hBsymm ⊥, M.dual_isCyclicFlat_iff B hB hBsymm ⊤,
    hbot, B.orthogonal_top_eq_bot hB, and_comm]

/-- `M.dual B hB hBsymm` is reducible iff `M` is reducible. -/
theorem isReducible_dual_iff (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (M.dual B hB hBsymm).IsReducible ↔ M.IsReducible := by
  have hmp : ∀ (N : QMatroid F E) (BN : LinearMap.BilinForm F E)
      (hBN : BN.Nondegenerate) (hBNsymm : BN.IsSymm),
      N.IsReducible → (N.dual BN hBN hBNsymm).IsReducible := by
    rintro N BN hBN hBNsymm ⟨E₁, E₂, h1, h2, _, hEq⟩
    obtain ⟨B₁, hB₁, hB₁symm⟩ := exists_nondegenerate_isSymm_bilinForm F E₁
    obtain ⟨B₂, hB₂, hB₂symm⟩ := exists_nondegenerate_isSymm_bilinForm F E₂
    have hB12 := directSumBilinForm_nondegenerate hB₁ hB₂
    have hB12symm := directSumBilinForm_isSymm hB₁symm hB₂symm
    have hdual := hEq.dual BN hBN hBNsymm (directSumBilinForm B₁ B₂) hB12 hB12symm
    rw [directSum_dual _ _ B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm hB12 hB12symm] at hdual
    exact IsReducible.of_directSum_isEquiv hdual
  refine ⟨fun h ↦ ?_, hmp M B hB hBsymm⟩
  simpa only [M.dual_dual B hB hBsymm] using hmp _ B hB hBsymm h

/-- `M.dual B hB hBsymm` is irreducible iff `M` is irreducible. -/
theorem isIrreducible_dual_iff (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (M.dual B hB hBsymm).IsIrreducible ↔ M.IsIrreducible := by
  rw [isIrreducible_def, isIrreducible_def, isReducible_dual_iff]

private lemma restrict_isOpen_iff_aux (M : QMatroid F E) (X : Submodule F E)
    (U : Submodule F X) : (M.restrict X).IsOpen U ↔ M.IsOpen (U.map X.subtype) := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(·.map X.subtype) '' S, ?_, map_sSup_linearMap_divRing X.subtype S⟩
    rintro _ ⟨C, hCS, rfl⟩; exact (M.restrict_isCircuit_iff X C).mp (hS C hCS)
  · rintro ⟨S, hS, hEq⟩
    have hmap : ∀ C ∈ S, (C.comap X.subtype).map X.subtype = C := fun C hCS ↦ by
      rw [Submodule.map_comap_subtype,
        inf_eq_right.mpr ((hEq ▸ le_sSup hCS).trans (Submodule.map_subtype_le X U))]
    refine ⟨(·.comap X.subtype) '' S, ?_, ?_⟩
    · rintro _ ⟨C, hCS, rfl⟩; rw [M.restrict_isCircuit_iff X, hmap C hCS]; exact hS C hCS
    · refine Submodule.map_injective_of_injective X.injective_subtype ?_
      rw [hEq, map_sSup_linearMap_divRing]
      refine le_antisymm (sSup_le fun C hCS ↦ hmap C hCS ▸ le_sSup ⟨C.comap X.subtype,
        ⟨C, hCS, rfl⟩, rfl⟩) (sSup_le ?_)
      rintro _ ⟨_, ⟨C, hCS, rfl⟩, rfl⟩
      exact (Submodule.map_comap_subtype X C ▸ inf_le_right).trans (le_sSup hCS)

/-- Restriction of a $q$-matroid `M` to a cyclic flat `Z₀` preserves and reflects cyclic flats:
`U ≤ Z₀` is a cyclic flat of `M.restrict Z₀` iff `U.map Z₀.subtype` is a cyclic flat of `M`. -/
theorem restrict_isCyclicFlat_iff {M : QMatroid F E} {Z₀ : Submodule F E}
    (hZ₀ : M.IsCyclicFlat Z₀) (U : Submodule F Z₀) :
    (M.restrict Z₀).IsCyclicFlat U ↔ M.IsCyclicFlat (U.map Z₀.subtype) := by
  have hcl : M.closure (U.map Z₀.subtype) ⊓ Z₀ = M.closure (U.map Z₀.subtype) :=
    inf_eq_left.mpr ((M.closure_le_iff hZ₀.isFlat).mpr (Submodule.map_subtype_le Z₀ U))
  rw [isCyclicFlat_def, isCyclicFlat_def, M.restrict_isFlat_iff Z₀ U, hcl,
    ← M.isFlat_iff_closure_eq (U.map Z₀.subtype), restrict_isOpen_iff_aux]

/-- Comap form of cyclic-flat restriction: for a cyclic flat `Z₀` of `M` and `Z ≤ Z₀`,
`Z.comap Z₀.subtype` is a cyclic flat of `M.restrict Z₀` iff `Z` is a cyclic flat of `M`. -/
theorem restrict_isCyclicFlat_comap_iff {M : QMatroid F E} {Z₀ Z : Submodule F E}
    (hZ₀ : M.IsCyclicFlat Z₀) (hZZ₀ : Z ≤ Z₀) :
    (M.restrict Z₀).IsCyclicFlat (Z.comap Z₀.subtype) ↔ M.IsCyclicFlat Z := by
  have hmap : (Z.comap Z₀.subtype).map Z₀.subtype = Z := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hZZ₀]
  rw [restrict_isCyclicFlat_iff hZ₀, hmap]

end DualityIrreducibility

/-! ### 3. Splitting Off Free and Trivial Factors -/

section TrivialFactor

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A vector `x` lies in the loop space `M.closure ⊥` iff `M.rk (F ∙ x) = 0`. -/
theorem mem_closure_bot_iff_rk_span_singleton (M : QMatroid F E) (x : E) :
    x ∈ M.closure ⊥ ↔ M.rk (F ∙ x) = 0 := M.mem_closure_bot_iff x

/-- The restriction of `M` to its loop space `M.closure ⊥` is the trivial $q$-matroid. -/
theorem restrict_closure_bot_eq_trivial (M : QMatroid F E) :
    M.restrict (M.closure ⊥) = trivial F (M.closure ⊥) :=
  ext_rk fun V ↦ by
    rw [restrict_rk_apply, trivial_rk_apply]
    have hle := M.rk_mono (Submodule.map_subtype_le (M.closure ⊥) V)
    rw [M.rk_closure_bot] at hle; omega

/-- For any complement `E₂` of `M.closure ⊥`, the rank of `V ≤ E` equals the rank of its
projection onto `E₂` in `M.restrict E₂`. -/
theorem rk_eq_restrict_compl_closure_bot (M : QMatroid F E) {E₂ : Submodule F E}
    (hcompl : IsCompl (M.closure ⊥) E₂) (V : Submodule F E) :
    M.rk V = (M.restrict E₂).rk (V.map ((LinearMap.snd F (M.closure ⊥) E₂).comp
      (Submodule.prodEquivOfIsCompl (M.closure ⊥) E₂ hcompl).symm.toLinearMap)) := by
  let e := Submodule.prodEquivOfIsCompl (M.closure ⊥) E₂ hcompl
  let π₂ : E →ₗ[F] E₂ := (LinearMap.snd F (M.closure ⊥) E₂).comp e.symm.toLinearMap
  let W : Submodule F E := (V.map π₂).map E₂.subtype
  have hv_eq : ∀ v : E, ((e.symm v).1 : E) + ((e.symm v).2 : E) = v := fun v ↦ by
    have h := e.apply_symm_apply v; rwa [Submodule.coe_prodEquivOfIsCompl'] at h
  have hV_le : V ≤ M.closure ⊥ ⊔ W := fun v hv ↦ by
    rw [← hv_eq v]
    exact add_mem (mem_sup_left (e.symm v).1.property)
      (mem_sup_right ⟨π₂ v, ⟨v, hv, rfl⟩, rfl⟩)
  have hW_le : W ≤ V ⊔ M.closure ⊥ := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hsub : v - ((e.symm v).1 : E) = ((e.symm v).2 : E) := sub_eq_of_eq_add' (hv_eq v).symm
    change ((e.symm v).2 : E) ∈ V ⊔ M.closure ⊥
    rw [← hsub]; exact sub_mem (mem_sup_left hv) (mem_sup_right (e.symm v).1.property)
  have h1 := M.rk_mono hV_le; have h2 := M.rk_sup_le_add (M.closure ⊥) W
  have h3 := M.rk_mono hW_le; have h4 := M.rk_sup_le_add V (M.closure ⊥)
  rw [M.rk_closure_bot, zero_add] at h2; rw [M.rk_closure_bot, add_zero] at h4
  rw [restrict_rk_apply]; change M.rk V = M.rk W; omega

/-- Splitting off the trivial factor on the loop space `M.closure ⊥`:
`((M.restrict (M.closure ⊥)).directSum (M.restrict E₂)).Equiv M`. -/
noncomputable def restrictClosureBotDirectSumEquiv (M : QMatroid F E) {E₂ : Submodule F E}
    (hcompl : IsCompl (M.closure ⊥) E₂) :
    ((M.restrict (M.closure ⊥)).directSum (M.restrict E₂)).Equiv M :=
  let e := Submodule.prodEquivOfIsCompl (M.closure ⊥) E₂ hcompl
  { toLinearEquiv := e
    map_rk' := fun V ↦ by
      have hlift : (M.restrict (M.closure ⊥)).liftFst E₂ =
          trivial F (↥(M.closure ⊥) × ↥E₂) := ext_rk fun X ↦ by
        rw [liftFst_rk_apply, restrict_closure_bot_eq_trivial, trivial_rk_apply, trivial_rk_apply]
      have hproj : (V.map e.toLinearMap).map ((LinearMap.snd F (M.closure ⊥) E₂).comp
          e.symm.toLinearMap) = V.map (LinearMap.snd F (M.closure ⊥) E₂) := by
        rw [← Submodule.map_comp]; congr 1
        apply LinearMap.ext; intro p; exact congrArg Prod.snd (e.symm_apply_apply p)
      rw [directSum_def, hlift, union_trivial_left, liftSnd_rk_apply,
        rk_eq_restrict_compl_closure_bot M hcompl, hproj] }

/-- `((M.restrict (M.closure ⊥)).directSum (M.restrict E₂)).IsEquiv M` for any complement `E₂` of
`M.closure ⊥`. -/
theorem restrict_closure_bot_directSum_isEquiv (M : QMatroid F E) {E₂ : Submodule F E}
    (hcompl : IsCompl (M.closure ⊥) E₂) :
    ((M.restrict (M.closure ⊥)).directSum (M.restrict E₂)).IsEquiv M :=
  ⟨M.restrictClosureBotDirectSumEquiv hcompl⟩

end TrivialFactor

private lemma trivial_closure_bot_eq_top (F A : Type*) [DivisionRing F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] : (trivial F A).closure ⊥ = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ by simp [mem_closure_iff]

private lemma free_closure_bot_eq_bot (F A : Type*) [DivisionRing F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] : (free F A).closure ⊥ = ⊥ :=
  ((free F A).isFlat_iff_closure_eq ⊥).mp (free_isFlat ⊥)

private lemma trivial_cyc_top_eq_top (F A : Type*) [DivisionRing F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] : (trivial F A).cyc ⊤ = ⊤ :=
  le_antisymm (cyc_le _ ⊤) (le_cyc_of_isOpen_divRing (trivial_isOpen ⊤) le_rfl)

private lemma free_cyc_top_eq_bot (F A : Type*) [Field F] [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] : (free F A).cyc ⊤ = ⊥ :=
  ((free F A).isIndep_iff_cyc_eq_bot ⊤).mp (free_isIndep ⊤)

private noncomputable def trivialEquivFin (F : Type*) [DivisionRing F] {A : Type*} [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] {n : ℕ} (hn : Module.finrank F A = n) :
    (trivial F A).Equiv (trivial F (Fin n → F)) where
  toLinearEquiv :=
    (Module.finBasis F A).equivFun.trans (LinearEquiv.funCongrLeft F F (finCongr hn.symm))
  map_rk' _ := by simp

private noncomputable def freeEquivFin (F : Type*) [DivisionRing F] {A : Type*} [AddCommGroup A]
    [Module F A] [FiniteDimensional F A] {n : ℕ} (hn : Module.finrank F A = n) :
    (free F A).Equiv (free F (Fin n → F)) :=
  let e := (Module.finBasis F A).equivFun.trans (LinearEquiv.funCongrLeft F F (finCongr hn.symm))
  { toLinearEquiv := e, map_rk' := fun V ↦ by
      rw [free_rk_apply, free_rk_apply,
        (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq] }

section FreeAndSplitOff

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- For any complement `E₂` of `M.cyc ⊤`, the restriction `M.restrict E₂` is the free
$q$-matroid on `E₂`. -/
theorem restrict_compl_cyc_top_eq_free (M : QMatroid F E) {E₂ : Submodule F E}
    (hcompl : IsCompl (M.cyc ⊤) E₂) : M.restrict E₂ = free F E₂ := by
  have hE₂ : M.IsIndep E₂ := M.isIndep_of_compl_cyc hcompl.inf_eq_bot hcompl.sup_eq_top
  refine ext_rk fun V ↦ ?_
  rw [free_rk_apply, ← (restrict_isIndep_iff M E₂ V).mpr
    (hE₂.mono (Submodule.map_subtype_le E₂ V))]

/-- Cyclic flats of `M.restrict (M.cyc ⊤)` correspond bijectively via `Submodule.map` to the
cyclic flats of `M`. -/
theorem restrict_cyc_top_isCyclicFlat_iff (M : QMatroid F E)
    (U : Submodule F (M.cyc ⊤)) :
    (M.restrict (M.cyc ⊤)).IsCyclicFlat U ↔ M.IsCyclicFlat (U.map (M.cyc ⊤).subtype) :=
  restrict_isCyclicFlat_iff ⟨M.isFlat_top.isFlat_cyc, M.isOpen_cyc ⊤⟩ U

/-- Splitting off the free factor on a complement `E₂` of `M.cyc ⊤`:
`((M.restrict (M.cyc ⊤)).directSum (M.restrict E₂)).Equiv M`. -/
noncomputable def restrictCycTopDirectSumEquiv (M : QMatroid F E) {E₂ : Submodule F E}
    (hcompl : IsCompl (M.cyc ⊤) E₂) :
    ((M.restrict (M.cyc ⊤)).directSum (M.restrict E₂)).Equiv M :=
  let e := Submodule.prodEquivOfIsCompl (M.cyc ⊤) E₂ hcompl
  let Mds := (M.restrict (M.cyc ⊤)).directSum (M.restrict E₂)
  have hM₂ : M.restrict E₂ = free F E₂ := M.restrict_compl_cyc_top_eq_free hcompl
  have hcf_e : ∀ W : Submodule F (↥(M.cyc ⊤) × ↥E₂),
      (Mds.mapEquiv e).IsCyclicFlat (W.map e.toLinearMap) ↔ Mds.IsCyclicFlat W :=
    (mapEquivEquiv Mds e).map_isCyclicFlat_iff
  have hEq : Mds.mapEquiv e = M := by
    refine ext_of_isCyclicFlat (fun Z ↦ ?_) (fun Z hZ ↦ ?_)
    · rw [← map_map_symm_eq e Z, hcf_e, map_map_symm_eq, directSum_isCyclicFlat_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨U₁, U₂, hU₁, hU₂, hZeq⟩
        rw [hM₂, free_isCyclicFlat_iff] at hU₂; subst hU₂
        have hm := congrArg (Submodule.map e.toLinearMap) hZeq
        rw [map_map_symm_eq, map_prodEquivOfIsCompl_prod, Submodule.map_bot, sup_bot_eq] at hm
        rw [hm]; exact (M.restrict_cyc_top_isCyclicFlat_iff U₁).mp hU₁
      · intro hZ
        let U₁ := Z.comap (M.cyc ⊤).subtype
        have hU₁map : U₁.map (M.cyc ⊤).subtype = Z := by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hZ.isOpen.le_cyc le_top)]
        refine ⟨U₁, ⊥, (M.restrict_cyc_top_isCyclicFlat_iff U₁).mpr (hU₁map ▸ hZ),
          hM₂ ▸ (free_isCyclicFlat_iff ⊥).mpr rfl,
          Submodule.map_injective_of_injective e.injective ?_⟩
        rw [map_map_symm_eq, map_prodEquivOfIsCompl_prod, Submodule.map_bot, sup_bot_eq, hU₁map]
    · have hZ' : Mds.IsCyclicFlat (Z.map e.symm.toLinearMap) :=
        (hcf_e (Z.map e.symm.toLinearMap)).mp ((map_map_symm_eq e Z).symm ▸ hZ)
      rw [directSum_isCyclicFlat_iff] at hZ'
      rcases hZ' with ⟨U₁, U₂, _, hU₂, hZeq⟩
      rw [hM₂, free_isCyclicFlat_iff] at hU₂; subst hU₂
      have hm := congrArg (Submodule.map e.toLinearMap) hZeq
      rw [map_map_symm_eq, map_prodEquivOfIsCompl_prod, Submodule.map_bot, sup_bot_eq] at hm
      rw [mapEquiv_rk_apply, hZeq, directSum_rk_prod, (M.restrict E₂).rk_bot, add_zero, hm,
        restrict_rk_apply]
  { toLinearEquiv := e, map_rk' := fun V ↦ by
      calc M.rk (V.map e.toLinearMap)
        _ = (Mds.mapEquiv e).rk (V.map e.toLinearMap) := congrFun (congrArg QMatroid.rk hEq.symm) _
        _ = Mds.rk V := mapEquiv_rk_map Mds e V }

/-- `((M.restrict (M.cyc ⊤)).directSum (M.restrict E₂)).IsEquiv M` for any complement `E₂` of
`M.cyc ⊤`. -/
theorem restrict_cyc_top_directSum_isEquiv (M : QMatroid F E) {E₂ : Submodule F E}
    (hcompl : IsCompl (M.cyc ⊤) E₂) :
    ((M.restrict (M.cyc ⊤)).directSum (M.restrict E₂)).IsEquiv M :=
  ⟨M.restrictCycTopDirectSumEquiv hcompl⟩

private lemma restrict_cyc_top_closure_bot (M : QMatroid F E) :
    (M.restrict (M.cyc ⊤)).closure ⊥ = (M.closure ⊥).comap (M.cyc ⊤).subtype := by
  ext ⟨x, hx⟩
  simp only [mem_closure_iff, restrict_rk_apply, Submodule.map_bot, bot_sup_eq,
    Submodule.map_span, Set.image_singleton, Submodule.coe_subtype, Submodule.mem_comap,
    M.mem_closure_bot_iff x, M.rk_bot]

private noncomputable def restrictRestrictEquiv (M : QMatroid F E) {X Y : Submodule F E}
    (hYX : Y ≤ X) : ((M.restrict X).restrict (Y.comap X.subtype)).Equiv (M.restrict Y) where
  toLinearEquiv := Submodule.comapSubtypeEquivOfLe hYX
  map_rk' V := by
    rw [restrict_rk_apply, restrict_rk_apply, restrict_rk_apply]
    congr 1; ext y; simp only [Submodule.mem_map, Submodule.coe_subtype]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨u, huV, hwu⟩, hy⟩; subst hwu; exact ⟨u.val, ⟨u, huV, rfl⟩, hy⟩
    · rintro ⟨z, ⟨u, huV, huz⟩, hy⟩; subst huz
      exact ⟨Submodule.comapSubtypeEquivOfLe hYX u, ⟨u, huV, rfl⟩, hy⟩

private lemma isCompl_comap_cyc_top (M : QMatroid F E) {Γ : Submodule F E}
    (hΓ : Γ ≤ M.cyc ⊤) (hinf : M.closure ⊥ ⊓ Γ = ⊥) (hsup : M.closure ⊥ ⊔ Γ = M.cyc ⊤) :
    IsCompl ((M.restrict (M.cyc ⊤)).closure ⊥) (Γ.comap (M.cyc ⊤).subtype) := by
  rw [restrict_cyc_top_closure_bot M]
  refine IsCompl.of_eq ?_ ?_
  · rw [← Submodule.comap_inf, hinf, Submodule.comap_bot, Submodule.ker_subtype]
  · ext ⟨x, hx⟩; simp only [Submodule.mem_sup, Submodule.mem_comap, Submodule.coe_subtype,
      Subtype.exists, Submodule.mem_top, iff_true]
    rcases mem_sup.mp (hsup.symm ▸ hx) with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, (M.isOpen_bot.isOpen_closure.le_cyc le_top) ha, ha, b, hΓ hb, hb, rfl⟩

private lemma restrict_full_component_isFull (M : QMatroid F E) {Γ : Submodule F E}
    (hΓ : Γ ≤ M.cyc ⊤) (hinf : M.closure ⊥ ⊓ Γ = ⊥) (hsup : M.closure ⊥ ⊔ Γ = M.cyc ⊤) :
    (M.restrict Γ).IsFull := by
  have hcl : (M.restrict Γ).closure ⊥ = ⊥ := eq_bot_iff.mpr fun ⟨x, hxΓ⟩ hx ↦ by
    rw [mem_closure_iff, bot_sup_eq, restrict_rk_apply, restrict_rk_apply, Submodule.map_bot,
      M.rk_bot, Submodule.map_span, Set.image_singleton, Submodule.coe_subtype,
      ← M.mem_closure_bot_iff x] at hx
    exact Subtype.ext ((Submodule.mem_bot F).mp (hinf ▸ (⟨hx, hxΓ⟩ : x ∈ M.closure ⊥ ⊓ Γ)))
  let M_cyc := M.restrict (M.cyc ⊤); let Γ' : Submodule F (M.cyc ⊤) := Γ.comap (M.cyc ⊤).subtype
  have hopen : M_cyc.IsOpen ⊤ := by
    rw [restrict_isOpen_iff_aux, Submodule.map_top, Submodule.range_subtype]; exact M.isOpen_cyc ⊤
  have hcyc_top : M_cyc.cyc ⊤ = ⊤ := le_antisymm (M_cyc.cyc_le ⊤) (hopen.le_cyc le_top)
  obtain ⟨e⟩ := M_cyc.restrict_closure_bot_directSum_isEquiv (isCompl_comap_cyc_top M hΓ hinf hsup)
  have hds_cyc : ((M_cyc.restrict (M_cyc.closure ⊥)).directSum (M_cyc.restrict Γ')).cyc ⊤ = ⊤ := by
    apply Submodule.map_injective_of_injective e.toLinearEquiv.injective
    rw [← e.map_cyc ⊤, Submodule.map_top, LinearEquiv.range, hcyc_top]
  rw [directSum_cyc_top] at hds_cyc
  have hΓ'_cyc : (M_cyc.restrict Γ').cyc ⊤ = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hmem : ((0 : M_cyc.closure ⊥), y) ∈
        ((M_cyc.restrict (M_cyc.closure ⊥)).cyc ⊤).prod ((M_cyc.restrict Γ').cyc ⊤) := by
      rw [hds_cyc]; exact Submodule.mem_top
    exact hmem.2
  have hM'_cyc : (M.restrict Γ).cyc ⊤ = ⊤ := by
    have hm := (restrictRestrictEquiv M hΓ).map_cyc ⊤
    rwa [hΓ'_cyc, Submodule.map_top, LinearEquiv.range] at hm
  exact ⟨hcl, hM'_cyc⟩

private lemma restrict_full_component_isEquiv_contract (M : QMatroid F E) {Γ : Submodule F E}
    (hΓ : Γ ≤ M.cyc ⊤) (hinf : M.closure ⊥ ⊓ Γ = ⊥) (hsup : M.closure ⊥ ⊔ Γ = M.cyc ⊤) :
    (M.restrict Γ).IsEquiv
      ((M.restrict (M.cyc ⊤)).contract ((M.closure ⊥).comap (M.cyc ⊤).subtype)) := by
  let M_cyc := M.restrict (M.cyc ⊤); let L := M_cyc.closure ⊥
  let Γ' : Submodule F (M.cyc ⊤) := Γ.comap (M.cyc ⊤).subtype
  have hL : L = (M.closure ⊥).comap (M.cyc ⊤).subtype := restrict_cyc_top_closure_bot M
  have hcompl' : IsCompl L Γ' := isCompl_comap_cyc_top M hΓ hinf hsup
  let e_ds := M_cyc.restrictClosureBotDirectSumEquiv hcompl'
  have hfst : (Submodule.fst F L Γ').map e_ds.toLinearEquiv.toLinearMap = L := by
    have hfst_eq : Submodule.fst F L Γ' = (⊤ : Submodule F L).prod (⊥ : Submodule F Γ') := by
      ext ⟨_, _⟩; simp [Submodule.mem_fst_iff]
    rw [hfst_eq]; exact map_prodEquivOfIsCompl_top_bot hcompl'
  have heq_contr : (((M_cyc.restrict L).directSum (M_cyc.restrict Γ')).contract
      (Submodule.fst F L Γ')).Equiv (M_cyc.contract L) := by
    have hc := equivContract e_ds (Submodule.fst F L Γ'); rwa [hfst] at hc
  rw [← hL]
  exact ⟨(restrictRestrictEquiv M hΓ).symm.trans
    ((directSumContractFstEquiv _ _).symm.trans heq_contr)⟩

end FreeAndSplitOff

universe u in
/-- Splitting off trivial and free factors: every $q$-matroid `M` over a field `F` is linearly
equivalent to `((trivial F (Fin l → F)).directSum (free F (Fin f → F))).directSum M'` for some
full $q$-matroid `M'`, where `l = finrank F (M.closure ⊥)` and
`f = finrank F E - finrank F (M.cyc ⊤)`. -/
theorem exists_splitOff_full {F : Type*} [Field F] {E : Type u} [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (M : QMatroid F E) :
    ∃ (E' : Type u) (_ : AddCommGroup E') (_ : Module F E') (_ : FiniteDimensional F E')
      (M' : QMatroid F E'), M'.IsFull ∧
      M.IsEquiv (((trivial F (Fin (Module.finrank F (M.closure ⊥)) → F)).directSum
        (free F (Fin (Module.finrank F E - Module.finrank F (M.cyc ⊤)) → F))).directSum M') := by
  obtain ⟨Δ, hΔ⟩ := Submodule.exists_isCompl (M.cyc ⊤)
  let M_cyc := M.restrict (M.cyc ⊤)
  obtain ⟨Γ', hΓ'⟩ := Submodule.exists_isCompl (M_cyc.closure ⊥)
  let Γ : Submodule F E := Γ'.map (M.cyc ⊤).subtype
  have hΓ_le : Γ ≤ M.cyc ⊤ := Submodule.map_subtype_le (M.cyc ⊤) Γ'
  have hL : M_cyc.closure ⊥ = (M.closure ⊥).comap (M.cyc ⊤).subtype :=
    restrict_cyc_top_closure_bot M
  have hcl_le : M.closure ⊥ ≤ M.cyc ⊤ := M.isOpen_bot.isOpen_closure.le_cyc le_top
  have hinf : M.closure ⊥ ⊓ Γ = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
    rcases mem_map.mp hx2 with ⟨⟨y, hy⟩, hyΓ', rfl⟩
    have hm : (⟨y, hy⟩ : M.cyc ⊤) ∈ M_cyc.closure ⊥ ⊓ Γ' := ⟨hL.symm ▸ hx1, hyΓ'⟩
    rw [hΓ'.inf_eq_bot, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm
  have hsup : M.closure ⊥ ⊔ Γ = M.cyc ⊤ := le_antisymm (sup_le hcl_le hΓ_le) fun x hx ↦ by
    rcases mem_sup.mp (hΓ'.sup_eq_top ▸ Submodule.mem_top :
      (⟨x, hx⟩ : M.cyc ⊤) ∈ M_cyc.closure ⊥ ⊔ Γ') with ⟨⟨a, ha_cyc⟩, ha, ⟨b, hb⟩, hb', hsum⟩
    have ha' : (⟨a, ha_cyc⟩ : M.cyc ⊤) ∈ (M.closure ⊥).comap (M.cyc ⊤).subtype := hL ▸ ha
    have hsum' : a + b = x := congrArg Subtype.val hsum; rw [← hsum']
    exact add_mem (mem_sup_left ha') (mem_sup_right ⟨⟨b, hb⟩, hb', rfl⟩)
  let M' := M.restrict Γ
  have hdim_L : Module.finrank F (M_cyc.closure ⊥) = Module.finrank F (M.closure ⊥) := by
    rw [hL]; exact (Submodule.comapSubtypeEquivOfLe hcl_le).finrank_eq
  have hdim_Δ : Module.finrank F Δ = Module.finrank F E - Module.finrank F (M.cyc ⊤) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (M.cyc ⊤) Δ
    rw [hΔ.sup_eq_top, hΔ.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    have hle := Submodule.finrank_le (M.cyc ⊤); omega
  have heq_triv : (M_cyc.restrict (M_cyc.closure ⊥)).IsEquiv
      (trivial F (Fin (Module.finrank F (M.closure ⊥)) → F)) := by
    rw [M_cyc.restrict_closure_bot_eq_trivial]; exact ⟨trivialEquivFin F hdim_L⟩
  have heq_free : (M.restrict Δ).IsEquiv
      (free F (Fin (Module.finrank F E - Module.finrank F (M.cyc ⊤)) → F)) := by
    rw [M.restrict_compl_cyc_top_eq_free hΔ]; exact ⟨freeEquivFin F hdim_Δ⟩
  have heq_Γ : (M_cyc.restrict Γ').IsEquiv M' := by
    have hr := restrictRestrictEquiv M hΓ_le
    rw [Submodule.comap_map_eq_of_injective (M.cyc ⊤).injective_subtype Γ'] at hr; exact ⟨hr⟩
  let T := trivial F (Fin (Module.finrank F (M.closure ⊥)) → F)
  let Fr := free F (Fin (Module.finrank F E - Module.finrank F (M.cyc ⊤)) → F)
  exact ⟨↥Γ, inferInstance, inferInstance, inferInstance, M',
    restrict_full_component_isFull M hΓ_le hinf hsup,
    (M.restrict_cyc_top_directSum_isEquiv hΔ).symm.trans <|
      (((M_cyc.restrict_closure_bot_directSum_isEquiv hΓ').symm.trans
        (heq_triv.directSum heq_Γ)).directSum heq_free).trans <|
      (directSum_assoc_isEquiv T M' Fr).trans
        (((isEquiv_refl T).directSum (directSum_comm_isEquiv M' Fr)).trans
          (directSum_assoc_isEquiv T Fr M').symm)⟩

section SplitOffUnique

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Uniqueness of the trivial–free–full decomposition: whenever
`M.IsEquiv (((trivial F A).directSum (free F B)).directSum N)` with `N.IsFull`, the dimensions
of `A` and `B` equal `finrank F (M.closure ⊥)` and `finrank F E - finrank F (M.cyc ⊤)`, and `N`
is linearly equivalent to the canonical full component
`(M.restrict (M.cyc ⊤)).contract ((M.closure ⊥).comap (M.cyc ⊤).subtype)`. -/
theorem splitOff_full_unique {A B C : Type*}
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    [AddCommGroup C] [Module F C] [FiniteDimensional F C]
    {M : QMatroid F E} {N : QMatroid F C}
    (h : M.IsEquiv (((trivial F A).directSum (free F B)).directSum N)) (hN : N.IsFull) :
    Module.finrank F A = Module.finrank F (M.closure ⊥) ∧
      Module.finrank F B = Module.finrank F E - Module.finrank F (M.cyc ⊤) ∧
      N.IsEquiv ((M.restrict (M.cyc ⊤)).contract ((M.closure ⊥).comap (M.cyc ⊤).subtype)) := by
  let M₁₂ := (trivial F A).directSum (free F B); let M₀ := M₁₂.directSum N; obtain ⟨e⟩ := h
  let K : Submodule F (A × B) := (⊤ : Submodule F A).prod (⊥ : Submodule F B)
  have hM₀_cl : M₀.closure ⊥ = K.prod (⊥ : Submodule F C) := by
    rw [directSum_closure_bot, directSum_closure_bot, trivial_closure_bot_eq_top,
      free_closure_bot_eq_bot, hN.closure_bot]
  have hM₀_cyc : M₀.cyc ⊤ = K.prod (⊤ : Submodule F C) := by
    rw [directSum_cyc_top, directSum_cyc_top, trivial_cyc_top_eq_top,
      free_cyc_top_eq_bot, hN.cyc_top]
  have hcl_map : M₀.closure ⊥ = (M.closure ⊥).map e.toLinearEquiv.toLinearMap := by
    simpa only [Submodule.map_bot] using e.map_closure ⊥
  have hcyc_map : M₀.cyc ⊤ = (M.cyc ⊤).map e.toLinearEquiv.toLinearMap := by
    simpa only [Submodule.map_top, LinearEquiv.range] using e.map_cyc ⊤
  have hdim_K : Module.finrank F K = Module.finrank F A := by
    rw [finrank_submodule_prod_divRing, finrank_top, finrank_bot, add_zero]
  have hdim_A : Module.finrank F A = Module.finrank F (M.closure ⊥) := by
    have h1 := (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
      e.toLinearEquiv.injective (M.closure ⊥)).finrank_eq
    rwa [← hcl_map, hM₀_cl, finrank_submodule_prod_divRing, hdim_K, finrank_bot, add_zero,
      eq_comm] at h1
  have hdim_cyc : Module.finrank F (M.cyc ⊤) = Module.finrank F A + Module.finrank F C := by
    have h1 := (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
      e.toLinearEquiv.injective (M.cyc ⊤)).finrank_eq
    rwa [← hcyc_map, hM₀_cyc, finrank_submodule_prod_divRing, hdim_K, finrank_top] at h1
  have hdim_E : Module.finrank F E =
      Module.finrank F A + Module.finrank F B + Module.finrank F C := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod]
  let E₂ : Submodule F E := (Submodule.snd F (A × B) C).map e.toLinearEquiv.symm.toLinearMap
  have hcl_symm : (K.prod (⊥ : Submodule F C)).map e.toLinearEquiv.symm.toLinearMap =
      M.closure ⊥ := by rw [← hM₀_cl, hcl_map, map_symm_map_eq]
  have hcyc_symm : (K.prod (⊤ : Submodule F C)).map e.toLinearEquiv.symm.toLinearMap =
      M.cyc ⊤ := by rw [← hM₀_cyc, hcyc_map, map_symm_map_eq]
  have hsnd_eq :
      Submodule.snd F (A × B) C = (⊥ : Submodule F (A × B)).prod (⊤ : Submodule F C) := by
    ext ⟨_, _⟩; simp [Submodule.mem_snd_iff]
  have hE₂_le : E₂ ≤ M.cyc ⊤ := by
    rw [← hcyc_symm]; exact Submodule.map_mono (hsnd_eq ▸ Submodule.prod_mono bot_le le_rfl)
  have hE₂_inf : M.closure ⊥ ⊓ E₂ = ⊥ := by
    rw [← hcl_symm, ← Submodule.map_inf _ e.toLinearEquiv.symm.injective, hsnd_eq,
      Submodule.prod_inf_prod, inf_bot_eq, bot_inf_eq, Submodule.prod_bot, Submodule.map_bot]
  have hE₂_sup : M.closure ⊥ ⊔ E₂ = M.cyc ⊤ := by
    rw [← hcl_symm, ← hcyc_symm, ← Submodule.map_sup, hsnd_eq]
    congr 1; ext ⟨p, c⟩; simp [Submodule.mem_prod]
  exact ⟨hdim_A, by omega,
    (IsEquiv.symm ⟨(equivRestrict e.symm (Submodule.snd F (A × B) C)).symm.trans
      (directSumRestrictSndEquiv M₁₂ N)⟩).trans
      (restrict_full_component_isEquiv_contract M hE₂_le hE₂_inf hE₂_sup)⟩

/-- A $q$-matroid `M` has a unique cyclic flat iff `M.closure ⊥ = M.cyc ⊤`. -/
theorem single_cyclicFlat_iff_closure_bot_eq_cyc_top (M : QMatroid F E) :
    (∃! Z : Submodule F E, M.IsCyclicFlat Z) ↔ M.closure ⊥ = M.cyc ⊤ := by
  refine ⟨?_, fun hEq ↦ ⟨M.closure ⊥,
    ⟨M.isFlat_closure ⊥, M.isOpen_bot.isOpen_closure⟩, fun Z hZ ↦ ?_⟩⟩
  · rintro ⟨Z, _, huniq⟩
    exact (huniq (M.closure ⊥) ⟨M.isFlat_closure ⊥, M.isOpen_bot.isOpen_closure⟩).trans
      (huniq (M.cyc ⊤) ⟨M.isFlat_top.isFlat_cyc, M.isOpen_cyc ⊤⟩).symm
  · exact le_antisymm ((hZ.isOpen.le_cyc le_top).trans hEq.symm.le)
      ((M.closure_le_iff hZ.isFlat).mpr bot_le)

/-- Properties of a $q$-matroid `M` with a single cyclic flat:
`M.closure ⊥ = M.cyc ⊤`, `M.rk (M.closure ⊥) = 0`, `M.IsFlat V ↔ M.closure ⊥ ≤ V`,
`M.IsOpen V ↔ V ≤ M.closure ⊥`, `M.closure ⊥ = ⊤ ↔ M = trivial F E`, and
`M.cyc ⊤ = ⊥ ↔ M = free F E`. -/
theorem single_cyclicFlat_props {M : QMatroid F E}
    (h : ∃! Z : Submodule F E, M.IsCyclicFlat Z) (V : Submodule F E) :
    M.closure ⊥ = M.cyc ⊤ ∧ M.rk (M.closure ⊥) = 0 ∧
      (M.IsFlat V ↔ M.closure ⊥ ≤ V) ∧ (M.IsOpen V ↔ V ≤ M.closure ⊥) ∧
      (M.closure ⊥ = ⊤ ↔ M = trivial F E) ∧ (M.cyc ⊤ = ⊥ ↔ M = free F E) := by
  have hEq : M.closure ⊥ = M.cyc ⊤ := (M.single_cyclicFlat_iff_closure_bot_eq_cyc_top).mp h
  have hcyc_of_le : ∀ W : Submodule F E, M.closure ⊥ ≤ W → M.cyc W = M.closure ⊥ := fun W hW ↦ by
    have h1 : M.closure ⊥ ≤ M.closure (M.cyc W) :=
      (M.closure_le_iff (M.isFlat_closure _)).mpr bot_le
    have h2 : M.closure (M.cyc W) ≤ M.closure ⊥ :=
      hEq ▸ (M.isOpen_cyc W).isOpen_closure.le_cyc le_top
    rw [← M.inf_closure_cyc_eq_cyc W, le_antisymm h2 h1, inf_eq_right.mpr hW]
  refine ⟨hEq, M.rk_closure_bot, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun hF ↦ (M.closure_le_iff hF).mpr bot_le, fun hle x hx ↦ ?_⟩
    have hn1 := M.rk_add_finrank_cyc V; have hn2 := M.rk_add_finrank_cyc (V ⊔ F ∙ x)
    rw [hcyc_of_le V hle] at hn1
    rw [hcyc_of_le (V ⊔ F ∙ x) (hle.trans le_sup_left),
      Submodule.finrank_sup_span_singleton hx] at hn2
    omega
  · refine ⟨fun hO ↦ hEq ▸ hO.le_cyc le_top, fun hle ↦ ?_⟩
    rw [M.isOpen_iff_forall_codim_one]; intro W hWV _
    have hrkV : M.rk V = 0 := Nat.eq_zero_of_le_zero ((M.rk_mono hle).trans_eq M.rk_closure_bot)
    rw [Nat.eq_zero_of_le_zero ((M.rk_mono hWV).trans_eq hrkV), hrkV]
  · refine ⟨fun htop ↦ ext_rk fun U ↦ ?_, fun htriv ↦ htriv ▸ trivial_closure_bot_eq_top F E⟩
    rw [trivial_rk_apply]; have hle := M.rk_mono (le_top : U ≤ ⊤)
    rw [← htop, M.rk_closure_bot] at hle; omega
  · refine ⟨fun hbot ↦ ext_rk fun U ↦ ?_, fun hfree ↦ hfree ▸ free_cyc_top_eq_bot F E⟩
    rw [free_rk_apply]
    exact (((M.isIndep_iff_cyc_eq_bot ⊤).mpr hbot).mono (le_top : U ≤ ⊤)).rk_eq_finrank

/-- `M.closure ⊥ = M.cyc ⊤` iff `M` is linearly equivalent to the direct sum of a trivial and a
free $q$-matroid. -/
theorem closure_bot_eq_cyc_top_iff_isEquiv_trivial_directSum_free (M : QMatroid F E) :
    M.closure ⊥ = M.cyc ⊤ ↔
      M.IsEquiv ((trivial F (Fin (Module.finrank F (M.closure ⊥)) → F)).directSum
        (free F (Fin (Module.finrank F E - Module.finrank F (M.closure ⊥)) → F))) := by
  refine ⟨fun hEq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨E₂, hcompl⟩ := Submodule.exists_isCompl (M.closure ⊥)
    have hdim_E₂ :
        Module.finrank F E₂ = Module.finrank F E - Module.finrank F (M.closure ⊥) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (M.closure ⊥) E₂
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
      have hle := Submodule.finrank_le (M.closure ⊥); omega
    have heq₁ : (M.restrict (M.closure ⊥)).IsEquiv
        (trivial F (Fin (Module.finrank F (M.closure ⊥)) → F)) := by
      rw [M.restrict_closure_bot_eq_trivial]; exact ⟨trivialEquivFin F rfl⟩
    have heq₂ : (M.restrict E₂).IsEquiv
        (free F (Fin (Module.finrank F E - Module.finrank F (M.closure ⊥)) → F)) := by
      rw [M.restrict_compl_cyc_top_eq_free (hEq ▸ hcompl)]; exact ⟨freeEquivFin F hdim_E₂⟩
    exact (M.restrict_closure_bot_directSum_isEquiv hcompl).symm.trans (heq₁.directSum heq₂)
  · have hcl_map : (M.closure ⊥).map e.toLinearEquiv.toLinearMap =
        (⊤ : Submodule F _).prod (⊥ : Submodule F _) := by
      have hm := e.map_closure ⊥
      rwa [Submodule.map_bot, directSum_closure_bot, trivial_closure_bot_eq_top,
        free_closure_bot_eq_bot, eq_comm] at hm
    have hcyc_map : (M.cyc ⊤).map e.toLinearEquiv.toLinearMap =
        (⊤ : Submodule F _).prod (⊥ : Submodule F _) := by
      have hm := e.map_cyc ⊤
      rwa [Submodule.map_top, LinearEquiv.range, directSum_cyc_top, trivial_cyc_top_eq_top,
        free_cyc_top_eq_bot, eq_comm] at hm
    exact Submodule.map_injective_of_injective
      e.toLinearEquiv.injective (hcl_map.trans hcyc_map.symm)

end SplitOffUnique

/-! ### 4. Sum of Flats, Full Factors, Irreducibility Criterion, and Uniform Q-Matroids -/

section SumOfFlatsDivRing

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- If `F₁, F₂` are flats of `M` with `F₁ ⊓ F₂ = ⊥` and `M.rk (F₁ ⊔ F₂) = M.rk F₁ + M.rk F₂`,
then the join `B₁ ⊔ B₂` of bases `B₁` of `F₁` and `B₂` of `F₂` is a basis of `F₁ ⊔ F₂`. -/
theorem isBasis_sup_of_isFlat_inf_eq_bot {M : QMatroid F E} {F₁ F₂ B₁ B₂ : Submodule F E}
    (hF₁ : M.IsFlat F₁) (hF₂ : M.IsFlat F₂) (hinf : F₁ ⊓ F₂ = ⊥)
    (hrk : M.rk (F₁ ⊔ F₂) = M.rk F₁ + M.rk F₂)
    (hB₁ : M.IsBasis B₁ F₁) (hB₂ : M.IsBasis B₂ F₂) :
    M.IsBasis (B₁ ⊔ B₂) (F₁ ⊔ F₂) := by
  have hcl : ∀ {B F₀ : Submodule F E}, M.IsFlat F₀ → M.IsBasis B F₀ → M.closure B = F₀ :=
    fun {B F₀} hF hB ↦ le_antisymm ((M.closure_le_iff hF).mpr hB.1) fun x hx ↦ by
      rw [mem_closure_iff]
      have h1 := M.rk_mono (le_sup_left : B ≤ B ⊔ F ∙ x)
      have h2 := M.rk_mono (sup_le hB.1 (span_le.mpr (Set.singleton_subset_iff.mpr hx)))
      have h3 : M.rk B = M.rk F₀ := hB.2.2; omega
  have hF_le : F₁ ⊔ F₂ ≤ M.closure (B₁ ⊔ B₂) := by
    rw [← hcl hF₁ hB₁, ← hcl hF₂ hB₂]
    exact sup_le (M.closure_mono le_sup_left) (M.closure_mono le_sup_right)
  have hrk_B : M.rk (B₁ ⊔ B₂) = M.rk (F₁ ⊔ F₂) := by
    have h1 := M.rk_mono (sup_le_sup hB₁.1 hB₂.1)
    have h2 := M.rk_mono hF_le; rw [M.rk_closure] at h2; omega
  have hB_inf : B₁ ⊓ B₂ = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦
    hinf ▸ (⟨hB₁.1 hx1, hB₂.1 hx2⟩ : x ∈ F₁ ⊓ F₂)
  have hdim_B : Module.finrank F ↥(B₁ ⊔ B₂) = Module.finrank F B₁ + Module.finrank F B₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq B₁ B₂
    rw [hB_inf, finrank_bot, add_zero] at h; exact h
  have hindep : M.IsIndep (B₁ ⊔ B₂) := by
    rw [isIndep_def, hrk_B, hrk, ← hB₁.2.2, ← hB₂.2.2,
      hB₁.2.1.rk_eq_finrank, hB₂.2.1.rk_eq_finrank, hdim_B]
  exact ⟨sup_le_sup hB₁.1 hB₂.1, hindep, hrk_B⟩

/-- Under the hypotheses of `isBasis_sup_of_isFlat_inf_eq_bot`, `M.rk (V₁ ⊔ V₂) = M.rk V₁ + M.rk V₂`
for all subspaces `V₁ ≤ F₁` and `V₂ ≤ F₂`. -/
theorem rk_sup_eq_add_of_le_isFlat {M : QMatroid F E} {F₁ F₂ V₁ V₂ : Submodule F E}
    (hF₁ : M.IsFlat F₁) (hF₂ : M.IsFlat F₂) (hinf : F₁ ⊓ F₂ = ⊥)
    (hrk : M.rk (F₁ ⊔ F₂) = M.rk F₁ + M.rk F₂)
    (hV₁ : V₁ ≤ F₁) (hV₂ : V₂ ≤ F₂) :
    M.rk (V₁ ⊔ V₂) = M.rk V₁ + M.rk V₂ := by
  obtain ⟨B₁, hB₁⟩ := M.exists_isBasis V₁; obtain ⟨B₂, hB₂⟩ := M.exists_isBasis V₂
  obtain ⟨B₁', hB₁le, hB₁'⟩ := hB₁.2.1.exists_le_isBasis (hB₁.1.trans hV₁)
  obtain ⟨B₂', hB₂le, hB₂'⟩ := hB₂.2.1.exists_le_isBasis (hB₂.1.trans hV₂)
  have hB' := isBasis_sup_of_isFlat_inf_eq_bot hF₁ hF₂ hinf hrk hB₁' hB₂'
  have hindep : M.IsIndep (B₁ ⊔ B₂) := hB'.2.1.mono (sup_le_sup hB₁le hB₂le)
  have hB_inf : B₁ ⊓ B₂ = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦
    hinf ▸ (⟨(hB₁.1.trans hV₁) hx1, (hB₂.1.trans hV₂) hx2⟩ : x ∈ F₁ ⊓ F₂)
  have hdim_B : Module.finrank F ↥(B₁ ⊔ B₂) = Module.finrank F B₁ + Module.finrank F B₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq B₁ B₂
    rw [hB_inf, finrank_bot, add_zero] at h; exact h
  have hrk_B : M.rk (B₁ ⊔ B₂) = M.rk V₁ + M.rk V₂ := by
    rw [hindep.rk_eq_finrank, hdim_B, ← hB₁.2.1.rk_eq_finrank, ← hB₂.2.1.rk_eq_finrank,
      hB₁.2.2, hB₂.2.2]
  have hle1 := M.rk_mono (sup_le_sup hB₁.1 hB₂.1); have hle2 := M.rk_sup_le_add V₁ V₂; omega

private lemma exists_nontrivial_isCompl_of_one_lt_finrank (hdim : 1 < Module.finrank F E) :
    ∃ (E₁ E₂ : Submodule F E), Nontrivial E₁ ∧ Nontrivial E₂ ∧ IsCompl E₁ E₂ := by
  obtain ⟨E₁, _, hdim1⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F E) (h := 1)
    (by rw [finrank_top]; omega)
  obtain ⟨E₂, hcompl⟩ := Submodule.exists_isCompl E₁
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq E₁ E₂
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim1] at hdim_sum
  exact ⟨E₁, E₂, (nontrivial_iff_finrank_pos F E₁).mpr (by omega),
    (nontrivial_iff_finrank_pos F E₂).mpr (by omega), hcompl⟩

/-- The trivial $q$-matroid `trivial F E` is irreducible iff `Module.finrank F E = 1`. -/
theorem trivial_isIrreducible_iff : (trivial F E).IsIrreducible ↔ Module.finrank F E = 1 := by
  refine ⟨fun ⟨hnt, hnot⟩ ↦ ?_, isIrreducible_of_finrank_eq_one⟩
  have hpos := (nontrivial_iff_finrank_pos F E).mp hnt; by_contra hne
  obtain ⟨E₁, E₂, h1, h2, hcompl⟩ :=
    exists_nontrivial_isCompl_of_one_lt_finrank (F := F) (E := E) (by omega)
  have hr : ∀ A : Submodule F E, (trivial F E).restrict A = trivial F A := fun A ↦
    ext_rk fun V ↦ by rw [restrict_rk_apply, trivial_rk_apply, trivial_rk_apply]
  apply hnot; refine ⟨E₁, E₂, h1, h2, hcompl, ?_⟩
  rw [hr E₁, hr E₂, trivial_directSum_trivial]
  exact ⟨{ toLinearEquiv := (Submodule.prodEquivOfIsCompl E₁ E₂ hcompl).symm
           map_rk' := fun _ ↦ by simp }⟩

/-- The free $q$-matroid `free F E` is irreducible iff `Module.finrank F E = 1`. -/
theorem free_isIrreducible_iff : (free F E).IsIrreducible ↔ Module.finrank F E = 1 := by
  refine ⟨fun ⟨hnt, hnot⟩ ↦ ?_, isIrreducible_of_finrank_eq_one⟩
  have hpos := (nontrivial_iff_finrank_pos F E).mp hnt; by_contra hne
  obtain ⟨E₁, E₂, h1, h2, hcompl⟩ :=
    exists_nontrivial_isCompl_of_one_lt_finrank (F := F) (E := E) (by omega)
  have hr : ∀ A : Submodule F E, (free F E).restrict A = free F A := fun A ↦ ext_rk fun V ↦ by
    rw [restrict_rk_apply, free_rk_apply, free_rk_apply,
      (Submodule.equivMapOfInjective A.subtype A.injective_subtype V).finrank_eq]
  apply hnot; refine ⟨E₁, E₂, h1, h2, hcompl, ?_⟩
  rw [hr E₁, hr E₂, free_directSum_free]
  let e := (Submodule.prodEquivOfIsCompl E₁ E₂ hcompl).symm
  exact ⟨{ toLinearEquiv := e
           map_rk' := fun V ↦ by
             rw [free_rk_apply, free_rk_apply,
               (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq] }⟩

/-- For `0 < k < Module.finrank F E`, the uniform $q$-matroid `uniform F E k` is irreducible. -/
theorem uniform_isIrreducible (k : ℕ) (hk0 : 0 < k) (hk : k < Module.finrank F E) :
    (uniform F E k).IsIrreducible := by
  refine ⟨(nontrivial_iff_finrank_pos F E).mpr (by omega), ?_⟩
  rintro ⟨E₁, E₂, h1, h2, _, ⟨e⟩⟩
  let M := uniform F E k; let M₁ := M.restrict E₁; let M₂ := M.restrict E₂
  have hfull : M.IsFull := (isFull_iff_isCyclicFlat_bot_and_top M).mpr
    ⟨(uniform_isCyclicFlat_iff k hk0 hk ⊥).mpr (Or.inl rfl),
     (uniform_isCyclicFlat_iff k hk0 hk ⊤).mpr (Or.inr rfl)⟩
  have hfull12 := (directSum_isFull_iff M₁ M₂).mp ((e.map_isFull_iff).mpr hfull)
  have hcf_M : M.IsCyclicFlat
      (((⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂)).map e.toLinearEquiv.symm.toLinearMap) :=
    (e.symm.map_isCyclicFlat_iff _).mpr (M₁.directSum_isCyclicFlat_prod M₂
      hfull12.1.isCyclicFlat_top hfull12.2.isCyclicFlat_bot)
  have h_inv := map_map_symm_eq e.toLinearEquiv
  rcases (uniform_isCyclicFlat_iff k hk0 hk _).mp hcf_M with hbot | htop
  · have hprod_bot : (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) = ⊥ := by
      have hm := congrArg (Submodule.map e.toLinearEquiv.toLinearMap) hbot
      rwa [h_inv, Submodule.map_bot] at hm
    obtain ⟨x₁, y₁, hxy⟩ := h1
    have hx₁ : (x₁, (0 : E₂)) ∈ (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) :=
      ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have hy₁ : (y₁, (0 : E₂)) ∈ (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) :=
      ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    rw [hprod_bot, Submodule.mem_bot] at hx₁ hy₁
    exact hxy ((congrArg Prod.fst hx₁).trans (congrArg Prod.fst hy₁).symm)
  · have hprod_top : (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) = ⊤ := by
      have hm := congrArg (Submodule.map e.toLinearEquiv.toLinearMap) htop
      rwa [h_inv, Submodule.map_top, LinearEquiv.range] at hm
    obtain ⟨x₂, y₂, hxy⟩ := h2
    have hx₂ : ((0 : E₁), x₂) ∈ (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) :=
      hprod_top ▸ Submodule.mem_top
    have hy₂ : ((0 : E₁), y₂) ∈ (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) :=
      hprod_top ▸ Submodule.mem_top
    exact hxy (((Submodule.mem_bot F).mp hx₂.2).trans ((Submodule.mem_bot F).mp hy₂.2).symm)

end SumOfFlatsDivRing

section IrredCriterionField

variable {F E E₁ E₂ : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- If `(M₁.directSum M₂).IsFull`, then both `M₁` and `M₂` are full. -/
theorem IsFull.isFull_of_directSum {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (h : (M₁.directSum M₂).IsFull) : M₁.IsFull ∧ M₂.IsFull :=
  (directSum_isFull_iff M₁ M₂).mp h

/-- If `M` is full and `M = ((M.restrict E₁).directSum (M.restrict E₂)).mapEquiv ...` for
complementary subspaces `E₁, E₂`, then `E₁` and `E₂` are cyclic flats of `M`. -/
theorem IsFull.isCyclicFlat_of_isCompl {M : QMatroid F E} (hfull : M.IsFull)
    {E₁ E₂ : Submodule F E} (hcompl : IsCompl E₁ E₂)
    (hEq : M = ((M.restrict E₁).directSum (M.restrict E₂)).mapEquiv
      (Submodule.prodEquivOfIsCompl E₁ E₂ hcompl)) :
    M.IsCyclicFlat E₁ ∧ M.IsCyclicFlat E₂ := by
  let e := Submodule.prodEquivOfIsCompl E₁ E₂ hcompl
  let Mds := (M.restrict E₁).directSum (M.restrict E₂)
  let heqv : Mds.Equiv M :=
    { toLinearEquiv := e, map_rk' := fun V ↦ by rw [hEq]; exact mapEquiv_rk_map _ e V }
  have hfull12 := ((heqv.map_isFull_iff).mp hfull).isFull_of_directSum
  have h1 := (heqv.map_isCyclicFlat_iff _).mpr ((M.restrict E₁).directSum_isCyclicFlat_prod
    (M.restrict E₂) hfull12.1.isCyclicFlat_top hfull12.2.isCyclicFlat_bot)
  have h2 := (heqv.map_isCyclicFlat_iff _).mpr ((M.restrict E₁).directSum_isCyclicFlat_prod
    (M.restrict E₂) hfull12.1.isCyclicFlat_bot hfull12.2.isCyclicFlat_top)
  change M.IsCyclicFlat (((⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂)).map e.toLinearMap) at h1
  change M.IsCyclicFlat (((⊥ : Submodule F E₁).prod (⊤ : Submodule F E₂)).map e.toLinearMap) at h2
  rw [map_prodEquivOfIsCompl_top_bot hcompl] at h1
  rw [map_prodEquivOfIsCompl_bot_top hcompl] at h2
  exact ⟨h1, h2⟩

private lemma directSum_restrict_isCyclicFlat_iff {M : QMatroid F E} {Z₁ Z₂ : Submodule F E}
    (hZ₁ : M.IsCyclicFlat Z₁) (hZ₂ : M.IsCyclicFlat Z₂) (hcompl : IsCompl Z₁ Z₂)
    (W : Submodule F (↥Z₁ × ↥Z₂)) :
    ((M.restrict Z₁).directSum (M.restrict Z₂)).IsCyclicFlat W ↔
      ∃ Y₁ Y₂ : Submodule F E, Y₁ ≤ Z₁ ∧ M.IsCyclicFlat Y₁ ∧ Y₂ ≤ Z₂ ∧ M.IsCyclicFlat Y₂ ∧
        W.map (Submodule.prodEquivOfIsCompl Z₁ Z₂ hcompl).toLinearMap = Y₁ ⊔ Y₂ := by
  let e := Submodule.prodEquivOfIsCompl Z₁ Z₂ hcompl
  rw [directSum_isCyclicFlat_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨U₁, U₂, hU₁, hU₂, rfl⟩
    exact ⟨U₁.map Z₁.subtype, U₂.map Z₂.subtype, Submodule.map_subtype_le Z₁ U₁,
      (restrict_isCyclicFlat_iff hZ₁ U₁).mp hU₁, Submodule.map_subtype_le Z₂ U₂,
      (restrict_isCyclicFlat_iff hZ₂ U₂).mp hU₂, map_prodEquivOfIsCompl_prod hcompl U₁ U₂⟩
  · rintro ⟨Y₁, Y₂, hY₁le, hY₁, hY₂le, hY₂, hW⟩
    let U₁ := Y₁.comap Z₁.subtype; let U₂ := Y₂.comap Z₂.subtype
    have hU₁map : U₁.map Z₁.subtype = Y₁ := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hY₁le]
    have hU₂map : U₂.map Z₂.subtype = Y₂ := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hY₂le]
    refine ⟨U₁, U₂, (restrict_isCyclicFlat_comap_iff hZ₁ hY₁le).mpr hY₁,
      (restrict_isCyclicFlat_comap_iff hZ₂ hY₂le).mpr hY₂,
      Submodule.map_injective_of_injective e.injective ?_⟩
    rw [hW, map_prodEquivOfIsCompl_prod, hU₁map, hU₂map]

private lemma cyclicFlat_iff_of_directSum_equiv {M : QMatroid F E} {Z₁ Z₂ : Submodule F E}
    (hZ₁ : M.IsCyclicFlat Z₁) (hZ₂ : M.IsCyclicFlat Z₂) (hcompl : IsCompl Z₁ Z₂)
    (hEq : M = ((M.restrict Z₁).directSum (M.restrict Z₂)).mapEquiv
      (Submodule.prodEquivOfIsCompl Z₁ Z₂ hcompl))
    (Z : Submodule F E) :
    M.IsCyclicFlat Z ↔ ∃ Y₁ Y₂ : Submodule F E,
      Y₁ ≤ Z₁ ∧ M.IsCyclicFlat Y₁ ∧ Y₂ ≤ Z₂ ∧ M.IsCyclicFlat Y₂ ∧ Z = Y₁ ⊔ Y₂ := by
  let e := Submodule.prodEquivOfIsCompl Z₁ Z₂ hcompl
  let Mds := (M.restrict Z₁).directSum (M.restrict Z₂)
  let heqv : Mds.Equiv M :=
    { toLinearEquiv := e, map_rk' := fun V ↦ by rw [hEq]; exact mapEquiv_rk_map _ e V }
  rw [← heqv.symm.map_isCyclicFlat_iff Z, directSum_restrict_isCyclicFlat_iff hZ₁ hZ₂ hcompl]
  change (∃ Y₁ Y₂, Y₁ ≤ Z₁ ∧ M.IsCyclicFlat Y₁ ∧ Y₂ ≤ Z₂ ∧ M.IsCyclicFlat Y₂ ∧
    (Z.map e.symm.toLinearMap).map e.toLinearMap = Y₁ ⊔ Y₂) ↔ _
  rw [map_map_symm_eq]

private lemma mapEquiv_prodEquivOfIsCompl_eq {M : QMatroid F E} {Z₁ Z₂ : Submodule F E}
    (hZ₁ : M.IsCyclicFlat Z₁) (hZ₂ : M.IsCyclicFlat Z₂) (hcompl : IsCompl Z₁ Z₂)
    (hrk : M.rk Z₁ + M.rk Z₂ = M.rank)
    (hcf_iff : ∀ Z : Submodule F E, M.IsCyclicFlat Z ↔
      ∃ Y₁ Y₂ : Submodule F E,
        Y₁ ≤ Z₁ ∧ M.IsCyclicFlat Y₁ ∧ Y₂ ≤ Z₂ ∧ M.IsCyclicFlat Y₂ ∧ Z = Y₁ ⊔ Y₂) :
    ((M.restrict Z₁).directSum (M.restrict Z₂)).mapEquiv
      (Submodule.prodEquivOfIsCompl Z₁ Z₂ hcompl) = M := by
  let e := Submodule.prodEquivOfIsCompl Z₁ Z₂ hcompl
  let Mds := (M.restrict Z₁).directSum (M.restrict Z₂)
  have hcf_e : ∀ W : Submodule F (↥Z₁ × ↥Z₂),
      (Mds.mapEquiv e).IsCyclicFlat (W.map e.toLinearMap) ↔ Mds.IsCyclicFlat W :=
    (mapEquivEquiv Mds e).map_isCyclicFlat_iff
  have hrk_sup : M.rk (Z₁ ⊔ Z₂) = M.rk Z₁ + M.rk Z₂ := by rw [hcompl.sup_eq_top, rk_top, hrk]
  refine ext_of_isCyclicFlat (fun Z ↦ ?_) (fun Z hZ ↦ ?_)
  · rw [← map_map_symm_eq e Z, hcf_e, directSum_restrict_isCyclicFlat_iff hZ₁ hZ₂ hcompl,
      map_map_symm_eq, hcf_iff]
  · have hZ' : Mds.IsCyclicFlat (Z.map e.symm.toLinearMap) :=
      (hcf_e (Z.map e.symm.toLinearMap)).mp ((map_map_symm_eq e Z).symm ▸ hZ)
    rw [directSum_isCyclicFlat_iff] at hZ'
    rcases hZ' with ⟨U₁, U₂, _, _, hZeq⟩
    have hZ_join : Z = U₁.map Z₁.subtype ⊔ U₂.map Z₂.subtype := by
      have hm := congrArg (Submodule.map e.toLinearMap) hZeq
      rwa [map_map_symm_eq, map_prodEquivOfIsCompl_prod] at hm
    rw [mapEquiv_rk_apply, hZeq, directSum_rk_prod, restrict_rk_apply, restrict_rk_apply,
      hZ_join, rk_sup_eq_add_of_le_isFlat hZ₁.isFlat hZ₂.isFlat hcompl.inf_eq_bot hrk_sup
        (Submodule.map_subtype_le Z₁ U₁) (Submodule.map_subtype_le Z₂ U₂)]

/-- Cyclic-flat criterion for irreducibility: for `1 < Module.finrank F E`, `M` is irreducible iff
`M` is full and admits no nontrivial complementary cyclic-flat splitting `Z₁, Z₂` with
`M.rk Z₁ + M.rk Z₂ = M.rank` and `Z(M) = Z(M|_{Z₁}) ⊕ Z(M|_{Z₂})`. -/
theorem isIrreducible_iff_isFull_and_not_exists_splitting {M : QMatroid F E}
    (hdim : 1 < Module.finrank F E) :
    M.IsIrreducible ↔ M.IsFull ∧ ¬ ∃ (Z₁ Z₂ : Submodule F E),
      Z₁ ≠ ⊥ ∧ Z₂ ≠ ⊥ ∧ M.IsCyclicFlat Z₁ ∧ M.IsCyclicFlat Z₂ ∧ IsCompl Z₁ Z₂ ∧
      M.rk Z₁ + M.rk Z₂ = M.rank ∧
      ∀ Z : Submodule F E, M.IsCyclicFlat Z ↔
        ∃ Y₁ Y₂ : Submodule F E,
          Y₁ ≤ Z₁ ∧ M.IsCyclicFlat Y₁ ∧ Y₂ ≤ Z₂ ∧ M.IsCyclicFlat Y₂ ∧ Z = Y₁ ⊔ Y₂ := by
  have hnt : Nontrivial E := (nontrivial_iff_finrank_pos F E).mpr (by omega)
  refine ⟨fun ⟨_, hnot_red⟩ ↦ ⟨?_, ?_⟩, fun ⟨hfull, hno_split⟩ ↦ ⟨hnt, ?_⟩⟩
  · by_contra hnot_full
    rw [isFull_def, not_and_or] at hnot_full
    rcases hnot_full with hcl | hcyc
    · by_cases htop : M.closure ⊥ = ⊤
      · have htriv : M = trivial F E := ext_rk fun U ↦ by
          rw [trivial_rk_apply]; have hle := M.rk_mono (le_top : U ≤ ⊤)
          rw [← htop, M.rk_closure_bot] at hle; omega
        exact hnot_red (by_contra fun hnot ↦
          (by have := trivial_isIrreducible_iff.mp ⟨hnt, htriv ▸ hnot⟩; omega))
      · obtain ⟨E₂, hcompl⟩ := Submodule.exists_isCompl (M.closure ⊥)
        exact hnot_red ⟨M.closure ⊥, E₂, (nontrivial_iff_ne_bot _).mpr hcl,
          (nontrivial_iff_ne_bot _).mpr fun hbot ↦ htop (by simpa [hbot] using hcompl.sup_eq_top),
          hcompl, (M.restrict_closure_bot_directSum_isEquiv hcompl).symm⟩
    · by_cases hbot : M.cyc ⊤ = ⊥
      · have hfree : M = free F E := ext_rk fun U ↦ by
          rw [free_rk_apply]
          exact (((M.isIndep_iff_cyc_eq_bot ⊤).mpr hbot).mono (le_top : U ≤ ⊤)).rk_eq_finrank
        exact hnot_red (by_contra fun hnot ↦
          (by have := free_isIrreducible_iff.mp ⟨hnt, hfree ▸ hnot⟩; omega))
      · obtain ⟨E₂, hcompl⟩ := Submodule.exists_isCompl (M.cyc ⊤)
        exact hnot_red ⟨M.cyc ⊤, E₂, (nontrivial_iff_ne_bot _).mpr hbot,
          (nontrivial_iff_ne_bot _).mpr fun hbot' ↦ hcyc (by simpa [hbot'] using hcompl.sup_eq_top),
          hcompl, (M.restrict_cyc_top_directSum_isEquiv hcompl).symm⟩
  · rintro ⟨Z₁, Z₂, hZ₁_ne, hZ₂_ne, hZ₁, hZ₂, hcompl, hrk, hcf_iff⟩
    have hEq := mapEquiv_prodEquivOfIsCompl_eq hZ₁ hZ₂ hcompl hrk hcf_iff
    let e := Submodule.prodEquivOfIsCompl Z₁ Z₂ hcompl
    let Mds := (M.restrict Z₁).directSum (M.restrict Z₂)
    exact hnot_red ⟨Z₁, Z₂, (nontrivial_iff_ne_bot _).mpr hZ₁_ne,
      (nontrivial_iff_ne_bot _).mpr hZ₂_ne, hcompl,
      ⟨{ toLinearEquiv := e.symm, map_rk' := fun W ↦
           (mapEquiv_rk_apply Mds e W).symm.trans (congrFun (congrArg QMatroid.rk hEq) W) }⟩⟩
  · rintro ⟨E₁, E₂, h1, h2, _, hred⟩
    obtain ⟨Z₁, Z₂, hcompl, hZ₁_eqv, hZ₂_eqv, hEq⟩ := hred.exists_isCompl_restrict_directSum
    have hZ₁_ne : Z₁ ≠ ⊥ := (nontrivial_iff_ne_bot _).mp <| by
      let ⟨e₁⟩ := hZ₁_eqv; exact nontrivial_of_linearEquiv e₁.toLinearEquiv.symm
    have hZ₂_ne : Z₂ ≠ ⊥ := (nontrivial_iff_ne_bot _).mp <| by
      let ⟨e₂⟩ := hZ₂_eqv; exact nontrivial_of_linearEquiv e₂.toLinearEquiv.symm
    obtain ⟨hZ₁, hZ₂⟩ := hfull.isCyclicFlat_of_isCompl hcompl hEq
    let e := Submodule.prodEquivOfIsCompl Z₁ Z₂ hcompl
    let Mds := (M.restrict Z₁).directSum (M.restrict Z₂)
    let heqv : Mds.Equiv M :=
      { toLinearEquiv := e, map_rk' := fun V ↦ by rw [hEq]; exact mapEquiv_rk_map _ e V }
    have hrk : M.rk Z₁ + M.rk Z₂ = M.rank := by
      have hr := heqv.rank_eq; rwa [directSum_rank, restrict_rank, restrict_rank] at hr
    exact hno_split ⟨Z₁, Z₂, hZ₁_ne, hZ₂_ne, hZ₁, hZ₂, hcompl, hrk,
      cyclicFlat_iff_of_directSum_equiv hZ₁ hZ₂ hcompl hEq⟩

/-- If `0 < M.rank`, `M.rank < Module.finrank F E`, and the only cyclic flats of `M` are `⊥` and
`⊤`, then `M = uniform F E M.rank`. -/
theorem eq_uniform_of_cyclicFlat_eq_bot_top {M : QMatroid F E}
    (hrk0 : 0 < M.rank) (hrk : M.rank < Module.finrank F E)
    (hZ : ∀ Z : Submodule F E, M.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = ⊤) :
    M = uniform F E M.rank := by
  refine ext_rk fun V ↦ ?_
  by_cases hV0 : V = ⊥
  · subst hV0; rw [rk_bot, uniform_rk_apply, finrank_bot, min_eq_right hrk0.le]
  · by_cases hVtop : V = ⊤
    · subst hVtop; rw [rk_top, uniform_rk_apply, finrank_top, min_eq_left hrk.le]
    · obtain ⟨Z, hZc, hEq⟩ := M.exists_isCyclicFlat_rk_eq V; rw [uniform_rk_apply]
      rcases (hZ Z).mp hZc with rfl | rfl
      · have hq : Module.finrank F ↥((V ⊔ (⊥ : Submodule F E)).map (⊥ : Submodule F E).mkQ) =
            Module.finrank F V := by
          rw [sup_bot_eq]
          exact (Submodule.equivMapOfInjective (⊥ : Submodule F E).mkQ
            (LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥)) V).finrank_eq.symm
        have hr := M.rk_le_rank V; rw [hEq, M.rk_bot, zero_add, hq] at hr
        rw [hEq, M.rk_bot, zero_add, hq, min_eq_right hr]
      · have hq : Module.finrank F ↥((V ⊔ (⊤ : Submodule F E)).map (⊤ : Submodule F E).mkQ) =
            0 := by
          rw [Submodule.finrank_eq_zero, eq_bot_iff]; rintro _ ⟨x, _, rfl⟩
          exact (Submodule.mem_bot F).mpr ((Submodule.Quotient.mk_eq_zero ⊤).mpr Submodule.mem_top)
        have hr := M.rk_le_finrank V; rw [hEq, M.rk_top, hq, add_zero] at hr
        rw [hEq, M.rk_top, hq, add_zero, min_eq_left hr]

end IrredCriterionField

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses over `ZMod 2` -/

section Witnesses

/-- Concrete witness over `ZMod 2`: `uniform (ZMod 2) (Fin 3 → ZMod 2) 1` is both full and
irreducible. -/
theorem uniform_one_zmod_two_isFull_and_isIrreducible :
    (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsFull ∧
      (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsIrreducible := by
  have hdim : 1 < Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [Module.finrank_fin_fun]; decide
  have hiff := uniform_isCyclicFlat_iff (F := ZMod 2) (E := Fin 3 → ZMod 2) 1 (by decide) hdim
  exact ⟨(isFull_iff_isCyclicFlat_bot_and_top _).mpr ⟨(hiff ⊥).mpr (Or.inl rfl),
      (hiff ⊤).mpr (Or.inr rfl)⟩, uniform_isIrreducible 1 (by decide) hdim⟩

/-- Concrete witness over `ZMod 2`: `(uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum
(uniform (ZMod 2) (Fin 2 → ZMod 2) 1)` is both full and reducible. -/
theorem directSum_uniform_one_zmod_two_isFull_and_isReducible :
    let U := uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    (U.directSum U).IsFull ∧ (U.directSum U).IsReducible := by
  intro U
  have hiff := uniform_isCyclicFlat_iff (F := ZMod 2) (E := Fin 2 → ZMod 2) 1
    (by decide) (by rw [Module.finrank_fin_fun]; decide)
  have hU : U.IsFull := (isFull_iff_isCyclicFlat_bot_and_top U).mpr
    ⟨(hiff ⊥).mpr (Or.inl rfl), (hiff ⊤).mpr (Or.inr rfl)⟩
  exact ⟨(directSum_isFull_iff U U).mpr ⟨hU, hU⟩, IsReducible.of_directSum_isEquiv (isEquiv_refl _)⟩

/-- Concrete witness over `ZMod 2`: `trivial (ZMod 2) (Fin 2 → ZMod 2)` and
`free (ZMod 2) (Fin 2 → ZMod 2)` are reducible and not irreducible. -/
theorem trivial_and_free_fin_two_zmod_two_not_isIrreducible :
    ¬ (trivial (ZMod 2) (Fin 2 → ZMod 2)).IsIrreducible ∧
      ¬ (free (ZMod 2) (Fin 2 → ZMod 2)).IsIrreducible :=
  ⟨fun h ↦ by have := trivial_isIrreducible_iff.mp h; rw [Module.finrank_fin_fun] at this; omega,
   fun h ↦ by have := free_isIrreducible_iff.mp h; rw [Module.finrank_fin_fun] at this; omega⟩

/-- Concrete witness over `ZMod 2`: `trivial (ZMod 2) (Fin 1 → ZMod 2)` is irreducible yet not
full (illustrating that `1`-dimensional $q$-matroids need not be full). -/
theorem trivial_fin_one_zmod_two_isIrreducible_and_not_isFull :
    (trivial (ZMod 2) (Fin 1 → ZMod 2)).IsIrreducible ∧
      ¬ (trivial (ZMod 2) (Fin 1 → ZMod 2)).IsFull := by
  refine ⟨trivial_isIrreducible_iff.mpr (by rw [Module.finrank_fin_fun]), fun hfull ↦ ?_⟩
  have hbot := hfull.closure_bot; rw [trivial_closure_bot_eq_top] at hbot
  have h1 : (1 : Fin 1 → ZMod 2) ∈ (⊤ : Submodule (ZMod 2) _) := Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at h1; exact one_ne_zero (congrFun h1 0)

end Witnesses
end QMatroid
