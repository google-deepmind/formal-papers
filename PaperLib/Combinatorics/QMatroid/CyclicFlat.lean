module

public import PaperLib.Combinatorics.QMatroid.Duality

/-!
# Cyclic Core, Cyclic Spaces, and Cyclic-Flat Lattice of Q-Matroids

This module develops the cyclic core operator `QMatroid.cyc`, cyclic subspaces `QMatroid.IsCyclic`,
cyclic flats `QMatroid.IsCyclicFlat`, the complete lattice `QMatroid.CyclicFlat`, duality with the
closure operator of the dual $q$-matroid, and reconstruction of a $q$-matroid from its cyclic flats
and their rank values.

## Main declarations

- `QMatroid.cyc`, `QMatroid.IsCyclic`, `QMatroid.IsCyclicFlat`, `QMatroid.CyclicFlat`,
  `QMatroid.CyclicFlat.instCompleteLattice`, `QMatroid.CyclicFlat.dualOrderIso`.
- `QMatroid.cyc_eq_sSup_isCircuit`, `QMatroid.orthogonal_cyc_eq_dual_closure`,
  `QMatroid.isOpen_iff_isCyclic`, `QMatroid.rk_add_finrank_cyc`,
  `QMatroid.IsFlat.isFlat_cyc`, `QMatroid.IsOpen.isOpen_closure`.
- `QMatroid.isIndep_iff_forall_isCyclicFlat`, `QMatroid.rk_eq_sInf_isCyclicFlat`,
  `QMatroid.ext_of_isCyclicFlat`, `QMatroid.uniform_isCyclicFlat_iff`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QMatroid

open Submodule

/-! ### 1. Cyclic Core, Cyclic Spaces, and Cyclic Flats -/

section CyclicCore

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The cyclic core `M.cyc V` of a subspace `V` in `M`: all `x ∈ V` such that every subspace
`W ≤ V` with `W ⊔ F ∙ x = V` satisfies `M.rk W = M.rk V`. -/
def cyc (M : QMatroid F E) (V : Submodule F E) : Submodule F E where
  carrier := {x : E | x ∈ V ∧ ∀ W : Submodule F E, W ≤ V → W ⊔ F ∙ x = V → M.rk W = M.rk V}
  zero_mem' := ⟨V.zero_mem, fun W _ hsup ↦ by
    rw [span_zero_singleton, sup_bot_eq] at hsup; rw [hsup]⟩
  add_mem' {x y} hx hy := ⟨V.add_mem hx.1 hy.1, fun W hWV hsup ↦ by
    by_cases hxy : x + y ∈ W
    · rw [sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hxy))] at hsup; rw [hsup]
    · have hdimV : Module.finrank F V = Module.finrank F W + 1 := by
        rw [← hsup, Submodule.finrank_sup_span_singleton hxy]
      have finish {z : E} (hz : z ∈ V ∧ ∀ U ≤ V, U ⊔ F ∙ z = V → M.rk U = M.rk V)
          (hzW : z ∉ W) : M.rk W = M.rk V :=
        hz.2 W hWV (Submodule.eq_of_le_of_finrank_eq
          (sup_le hWV (span_le.mpr (Set.singleton_subset_iff.mpr hz.1)))
          (by rw [Submodule.finrank_sup_span_singleton hzW, hdimV]))
      by_cases hxW : x ∈ W
      · exact finish hy fun hyW ↦ hxy (W.add_mem hxW hyW)
      · exact finish hx hxW⟩
  smul_mem' c {x} hx := ⟨V.smul_mem c hx.1, fun W hWV hsup ↦ by
    by_cases hc : c = 0
    · subst hc; rw [zero_smul, span_zero_singleton, sup_bot_eq] at hsup; rw [hsup]
    · have hspan : F ∙ (c • x) = F ∙ x := le_antisymm
        (span_le.mpr (Set.singleton_subset_iff.mpr (smul_mem _ c (mem_span_singleton_self x))))
        (span_le.mpr (Set.singleton_subset_iff.mpr (by
          have h := smul_mem (F ∙ (c • x)) c⁻¹ (mem_span_singleton_self (c • x))
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h)))
      rw [hspan] at hsup; exact hx.2 W hWV hsup⟩

/-- Membership characterization for the cyclic core `M.cyc V`. -/
@[simp, grind =] theorem mem_cyc_iff (M : QMatroid F E) (V : Submodule F E) (x : E) :
    x ∈ M.cyc V ↔ x ∈ V ∧ ∀ W : Submodule F E, W ≤ V → W ⊔ F ∙ x = V → M.rk W = M.rk V :=
  Iff.rfl

/-- The cyclic core of `V` is contained in `V`. -/
theorem cyc_le (M : QMatroid F E) (V : Submodule F E) : M.cyc V ≤ V := fun _ hx ↦ hx.1

/-- The cyclic core of the zero subspace is `⊥`. -/
@[simp] theorem cyc_bot (M : QMatroid F E) : M.cyc ⊥ = ⊥ := eq_bot_iff.mpr (M.cyc_le ⊥)

/-- The cyclic core operator `M.cyc` is monotone. -/
theorem cyc_mono (M : QMatroid F E) : Monotone M.cyc := fun V W hVW x hx ↦
  ⟨hVW hx.1, fun U hUW hsup ↦ by
    have hU_sup : (U ⊓ V) ⊔ F ∙ x = V := le_antisymm
      (sup_le inf_le_right (span_le.mpr (Set.singleton_subset_iff.mpr hx.1))) fun v hv ↦ by
        rcases mem_sup.mp (hsup ▸ hVW hv) with ⟨u, hu, z, hz, rfl⟩
        have hzV : z ∈ V := span_le.mpr (Set.singleton_subset_iff.mpr hx.1) hz
        have huV : u ∈ V := by simpa only [add_sub_cancel_right] using V.sub_mem hv hzV
        exact mem_sup.mpr ⟨u, ⟨hu, huV⟩, z, hz, rfl⟩
    have hUV : U ⊔ V = W := le_antisymm (sup_le hUW hVW)
      (hsup ▸ sup_le le_sup_left (span_le.mpr (Set.singleton_subset_iff.mpr (mem_sup_right hx.1))))
    have hsub := M.rk_submodular U V
    rw [hUV, hx.2 (U ⊓ V) inf_le_right hU_sup] at hsub
    have hle := M.rk_mono hUW; omega⟩

/-- A subspace `V` is cyclic in `M` if it equals its own cyclic core `M.cyc V`. -/
def IsCyclic (M : QMatroid F E) (V : Submodule F E) : Prop := M.cyc V = V

/-- Unfolded characterization of `QMatroid.IsCyclic`. -/
theorem isCyclic_def (M : QMatroid F E) (V : Submodule F E) : M.IsCyclic V ↔ M.cyc V = V := Iff.rfl

/-- The zero subspace is cyclic in every $q$-matroid. -/
@[simp] theorem isCyclic_bot (M : QMatroid F E) : M.IsCyclic ⊥ := M.cyc_bot

/-- A subspace `V` is cyclic iff every codimension-`1` subspace `W ≤ V` has the same rank as `V`. -/
theorem isCyclic_iff_forall_codim_one (M : QMatroid F E) (V : Submodule F E) :
    M.IsCyclic V ↔ ∀ W ≤ V, Module.finrank F W + 1 = Module.finrank F V → M.rk W = M.rk V := by
  rw [isCyclic_def]
  refine ⟨fun hcyc W hWV hdim ↦ ?_, fun hcodim ↦ le_antisymm (M.cyc_le V) fun x hxV ↦ ?_⟩
  · have hnotle : ¬ V ≤ W := fun hVW ↦ by have := Submodule.finrank_mono hVW; omega
    obtain ⟨x, hxV, hxW⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    exact (M.mem_cyc_iff V x).mp (hcyc.symm ▸ hxV) |>.2 W hWV (Submodule.eq_of_le_of_finrank_eq
      (sup_le hWV (span_le.mpr (Set.singleton_subset_iff.mpr hxV)))
      (by rw [Submodule.finrank_sup_span_singleton hxW, hdim]))
  · refine ⟨hxV, fun W hWV hsup ↦ ?_⟩
    by_cases hxW : x ∈ W
    · rw [sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hxW))] at hsup; rw [hsup]
    · exact hcodim W hWV (by rw [← hsup, Submodule.finrank_sup_span_singleton hxW])

/-- A subspace `Z` is a cyclic flat of `M` if it is both a flat and open in `M`. -/
def IsCyclicFlat (M : QMatroid F E) (Z : Submodule F E) : Prop := M.IsFlat Z ∧ M.IsOpen Z

/-- Unfolded characterization of `QMatroid.IsCyclicFlat`. -/
theorem isCyclicFlat_def (M : QMatroid F E) (Z : Submodule F E) :
    M.IsCyclicFlat Z ↔ M.IsFlat Z ∧ M.IsOpen Z := Iff.rfl

/-- Every cyclic flat of `M` is a flat of `M`. -/
theorem IsCyclicFlat.isFlat {M : QMatroid F E} {Z : Submodule F E} (hZ : M.IsCyclicFlat Z) :
    M.IsFlat Z := hZ.1

/-- Every cyclic flat of `M` is open in `M`. -/
theorem IsCyclicFlat.isOpen {M : QMatroid F E} {Z : Submodule F E} (hZ : M.IsCyclicFlat Z) :
    M.IsOpen Z := hZ.2

/-- The cyclic core of a flat of `M` is again a flat of `M`. -/
theorem IsFlat.isFlat_cyc {M : QMatroid F E} {U : Submodule F E} (hU : M.IsFlat U) :
    M.IsFlat (M.cyc U) := fun x hx ↦ by
  have hlo := M.rk_mono (le_sup_left : M.cyc U ≤ M.cyc U ⊔ F ∙ x)
  by_cases hxU : x ∈ U
  · by_contra hle
    have heq : M.rk (M.cyc U ⊔ F ∙ x) = M.rk (M.cyc U) := by omega
    have hex : ∃ W ≤ U, W ⊔ F ∙ x = U ∧ M.rk W ≠ M.rk U := by
      by_contra hnone; push Not at hnone; exact hx ⟨hxU, hnone⟩
    obtain ⟨W, hWU, hsup, hrkne⟩ := hex
    have hnotle : ¬ M.cyc U ≤ W := fun hCW ↦
      hrkne (by simpa only [hsup] using (M.rk_sup_span_singleton_of_le hCW heq).symm)
    obtain ⟨y, hyC, hyW⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    have hxW : x ∉ W := fun hxW ↦ hrkne (congrArg M.rk
      (by rwa [sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hxW))] at hsup))
    exact hrkne (hyC.2 W hWU (Submodule.eq_of_le_of_finrank_eq
      (sup_le hWU (span_le.mpr (Set.singleton_subset_iff.mpr (M.cyc_le U hyC))))
      (by rw [Submodule.finrank_sup_span_singleton hyW, ← hsup,
        Submodule.finrank_sup_span_singleton hxW])))
  · have hlt := hU x hxU
    have hne : M.rk (M.cyc U ⊔ F ∙ x) ≠ M.rk (M.cyc U) := fun heq ↦ by
      have := M.rk_sup_span_singleton_of_le (M.cyc_le U) heq; omega
    omega

end CyclicCore

namespace Equiv

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_symm_map_eq (e : E₁ ≃ₗ[F] E₂) (V : Submodule F E₁) :
    (V.map e.toLinearMap).map e.symm.toLinearMap = V := by rw [← Submodule.map_comp]; ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_map_symm_eq (e : E₁ ≃ₗ[F] E₂) (W : Submodule F E₂) :
    (W.map e.symm.toLinearMap).map e.toLinearMap = W := by rw [← Submodule.map_comp]; ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma mem_map_iff_of_equiv (e : E₁ ≃ₗ[F] E₂) (V : Submodule F E₁) (x : E₁) :
    e x ∈ V.map e.toLinearMap ↔ x ∈ V :=
  ⟨fun ⟨_, hz, hzx⟩ ↦ e.injective hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Linear equivalence of $q$-matroids intertwines the cyclic core operator. -/
theorem map_cyc {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) (V : Submodule F E₁) :
    M₂.cyc (V.map e.toLinearEquiv.toLinearMap) = (M₁.cyc V).map e.toLinearEquiv.toLinearMap := by
  ext y; obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
  rw [mem_cyc_iff, mem_map_iff_of_equiv e.toLinearEquiv V,
    mem_map_iff_of_equiv e.toLinearEquiv (M₁.cyc V), mem_cyc_iff]
  refine and_congr_right fun _ ↦ ⟨fun h W hWV hsup ↦ ?_, fun h W' hW'V hsup ↦ ?_⟩
  · have hsup' : W.map e.toLinearEquiv.toLinearMap ⊔ F ∙ e.toLinearEquiv x =
        V.map e.toLinearEquiv.toLinearMap := by
      rw [← hsup, Submodule.map_sup, Submodule.map_span, Set.image_singleton]; rfl
    have hrk := h (W.map e.toLinearEquiv.toLinearMap) (Submodule.map_mono hWV) hsup'
    rwa [e.map_rk, e.map_rk] at hrk
  · let W := W'.map e.toLinearEquiv.symm.toLinearMap
    have hWmap : W.map e.toLinearEquiv.toLinearMap = W' := map_map_symm_eq e.toLinearEquiv W'
    have hWV : W ≤ V := map_symm_map_eq e.toLinearEquiv V ▸ Submodule.map_mono hW'V
    have hsup' : (W ⊔ F ∙ x).map e.toLinearEquiv.toLinearMap =
        V.map e.toLinearEquiv.toLinearMap := by
      rw [Submodule.map_sup, hWmap, Submodule.map_span, Set.image_singleton]; exact hsup
    have hrk := h W hWV (Submodule.map_injective_of_injective e.toLinearEquiv.injective hsup')
    rwa [← e.map_rk W, hWmap, ← e.map_rk V] at hrk

/-- Equivalence preserves cyclic subspaces. -/
theorem map_isCyclic_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (V : Submodule F E₁) :
    M₂.IsCyclic (V.map e.toLinearEquiv.toLinearMap) ↔ M₁.IsCyclic V := by
  rw [isCyclic_def, isCyclic_def, e.map_cyc]
  exact (Submodule.map_injective_of_injective e.toLinearEquiv.injective).eq_iff

/-- Equivalence preserves cyclic flats. -/
theorem map_isCyclicFlat_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (Z : Submodule F E₁) :
    M₂.IsCyclicFlat (Z.map e.toLinearEquiv.toLinearMap) ↔ M₁.IsCyclicFlat Z := by
  rw [isCyclicFlat_def, isCyclicFlat_def, e.map_isFlat_iff, e.map_isOpen_iff]

end Equiv

/-! ### 2. Cyclic Core, Open Spaces, and Dual Closure -/

section CyclicOpen

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
private lemma exists_isCompl_within_cyc {A B : Submodule F E} (hAB : A ≤ B) :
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

private lemma cyc_eq_sSup_isCircuit_of_bilin (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (V : Submodule F E) : M.cyc V = sSup {C | M.IsCircuit C ∧ C ≤ V} := by
  set O : Submodule F E := sSup {C | M.IsCircuit C ∧ C ≤ V}
  have hOV : O ≤ V := sSup_le fun _ h ↦ h.2
  have hrkO : (M.dual B hB hBsymm).rk (B.orthogonal V) =
      (M.dual B hB hBsymm).rk (B.orthogonal O) := by
    rw [← M.dual_closure_orthogonal_eq_orthogonal_sSup B hB hBsymm V,
      (M.dual B hB hBsymm).rk_closure]
  refine le_antisymm (fun x hx ↦ ?_)
    (sSup_le fun C ⟨hC, hCV⟩ x hxC ↦ ⟨hCV hxC, fun W hWV hsup ↦ ?_⟩)
  · by_contra hxO
    obtain ⟨K, hKV, hinf, hsup⟩ := exists_isCompl_within_cyc
      (sup_le hOV (span_le.mpr (Set.singleton_subset_iff.mpr hx.1)))
    let W : Submodule F E := O ⊔ K
    have hxW : x ∉ W := fun hmem ↦ by
      rcases mem_sup.mp hmem with ⟨o, ho, k, hk, hsum⟩
      have hkU : k ∈ O ⊔ F ∙ x := by
        rw [← sub_eq_of_eq_add' hsum.symm]
        exact sub_mem (mem_sup_right (mem_span_singleton_self x)) (mem_sup_left ho)
      have hkmem : k ∈ (O ⊔ F ∙ x) ⊓ K := ⟨hkU, hk⟩
      rw [hinf, Submodule.mem_bot] at hkmem; rw [hkmem, add_zero] at hsum; exact hxO (hsum ▸ ho)
    have hWsup : W ⊔ F ∙ x = V := by rw [← hsup, sup_assoc, sup_comm K (F ∙ x), ← sup_assoc]
    have hdimV : Module.finrank F V = Module.finrank F W + 1 := by
      rw [← hWsup, Submodule.finrank_sup_span_singleton hxW]
    have hrkW := hx.2 W (sup_le hOV hKV) hWsup
    have hdW := M.dual_rk_add_rank B hB hBsymm (B.orthogonal W)
    have hdV := M.dual_rk_add_rank B hB hBsymm (B.orthogonal V)
    rw [B.orthogonal_orthogonal hB hBsymm.isRefl] at hdW hdV
    have hoW := B.finrank_orthogonal hB W; have hoV := B.finrank_orthogonal hB V
    have hmono : (M.dual B hB hBsymm).rk (B.orthogonal W) ≤
        (M.dual B hB hBsymm).rk (B.orthogonal O) :=
      (M.dual B hB hBsymm).rk_mono (B.orthogonal_le (le_sup_left : O ≤ W))
    have hleV := Submodule.finrank_le V; omega
  · by_cases hxW : x ∈ W
    · rw [sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hxW))] at hsup; rw [hsup]
    · have hdimV : Module.finrank F V = Module.finrank F W + 1 := by
        rw [← hsup, Submodule.finrank_sup_span_singleton hxW]
      have hH := (M.isCircuit_iff_dual_isHyperplane B hB hBsymm C).mp hC
      have hclV := ((M.dual B hB hBsymm).closure_le_iff hH.1).mpr (B.orthogonal_le hCV)
      have hnotclW : ¬ (M.dual B hB hBsymm).closure (B.orthogonal W) ≤ B.orthogonal C := fun h ↦
        hxW (((B.orthogonal_le_orthogonal_iff hB hBsymm).mp
          (((M.dual B hB hBsymm).le_closure _).trans h)) hxC)
      obtain ⟨y, hyW, hyV⟩ := not_le_iff_exists_mem_notMem.mp
        (lt_of_le_of_ne ((M.dual B hB hBsymm).closure_mono (B.orthogonal_le hWV))
          fun heq ↦ hnotclW (heq ▸ hclV)).not_ge
      have hflat := ((M.dual B hB hBsymm).isFlat_closure (B.orthogonal V)) y hyV
      have hle := (M.dual B hB hBsymm).rk_mono (sup_le ((M.dual B hB hBsymm).closure_mono
        (B.orthogonal_le hWV)) (span_le.mpr (Set.singleton_subset_iff.mpr hyW)))
      rw [(M.dual B hB hBsymm).rk_closure] at hflat hle
      have hnull := (M.dual B hB hBsymm).rk_sub_le_rk_sup_add_finrank (B.orthogonal_le hWV)
      have hoW := B.finrank_orthogonal hB W; have hoV := B.finrank_orthogonal hB V
      have hdW := M.dual_rk_add_rank B hB hBsymm (B.orthogonal W)
      have hdV := M.dual_rk_add_rank B hB hBsymm (B.orthogonal V)
      rw [B.orthogonal_orthogonal hB hBsymm.isRefl] at hdW hdV
      have hleV := Submodule.finrank_le V; omega

/-- The cyclic core of `V` equals the join (`sSup`) of all circuits of `M` contained in `V`. -/
theorem cyc_eq_sSup_isCircuit (M : QMatroid F E) (V : Submodule F E) :
    M.cyc V = sSup {C | M.IsCircuit C ∧ C ≤ V} := by
  obtain ⟨B, hB, hBsymm⟩ := exists_nondegenerate_isSymm_bilinForm F E
  exact M.cyc_eq_sSup_isCircuit_of_bilin B hB hBsymm V

/-- The cyclic core `M.cyc V` is always an open subspace of `M`. -/
@[simp] theorem isOpen_cyc (M : QMatroid F E) (V : Submodule F E) : M.IsOpen (M.cyc V) :=
  ⟨{C | M.IsCircuit C ∧ C ≤ V}, fun _ h ↦ h.1, M.cyc_eq_sSup_isCircuit V⟩

/-- Maximality: every open subspace `U ≤ V` is contained in `M.cyc V`. -/
theorem IsOpen.le_cyc {M : QMatroid F E} {U V : Submodule F E}
    (hU : M.IsOpen U) (hUV : U ≤ V) : U ≤ M.cyc V := by
  rw [M.isOpen_iff_sSup_circuits] at hU; rw [hU, M.cyc_eq_sSup_isCircuit]
  exact sSup_le fun C ⟨hC, hCU⟩ ↦ le_sSup ⟨hC, hCU.trans hUV⟩

/-- Duality between cyclic core and dual closure:
`B.orthogonal (M.cyc V) = (M.dual B hB hBsymm).closure (B.orthogonal V)`. -/
theorem orthogonal_cyc_eq_dual_closure (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (V : Submodule F E) :
    B.orthogonal (M.cyc V) = (M.dual B hB hBsymm).closure (B.orthogonal V) := by
  rw [M.cyc_eq_sSup_isCircuit V, M.dual_closure_orthogonal_eq_orthogonal_sSup B hB hBsymm V]

/-- Duality between closure and dual cyclic core:
`B.orthogonal (M.closure V) = (M.dual B hB hBsymm).cyc (B.orthogonal V)`. -/
theorem orthogonal_closure_eq_dual_cyc (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (V : Submodule F E) :
    B.orthogonal (M.closure V) = (M.dual B hB hBsymm).cyc (B.orthogonal V) := by
  have h := (M.dual B hB hBsymm).orthogonal_cyc_eq_dual_closure B hB hBsymm (B.orthogonal V)
  rw [M.dual_dual B hB hBsymm, B.orthogonal_orthogonal hB hBsymm.isRefl] at h
  rw [← h, B.orthogonal_orthogonal hB hBsymm.isRefl]

/-- A subspace `V` is open in `M` iff it is cyclic in `M`. -/
theorem isOpen_iff_isCyclic (M : QMatroid F E) (V : Submodule F E) : M.IsOpen V ↔ M.IsCyclic V := by
  rw [M.isOpen_iff_sSup_circuits, isCyclic_def, M.cyc_eq_sSup_isCircuit, eq_comm]

/-- A subspace `V` is open iff every codimension-`1` subspace `W ≤ V` has the same rank as `V`. -/
theorem isOpen_iff_forall_codim_one (M : QMatroid F E) (V : Submodule F E) :
    M.IsOpen V ↔ ∀ W ≤ V, Module.finrank F W + 1 = Module.finrank F V → M.rk W = M.rk V :=
  (M.isOpen_iff_isCyclic V).trans (M.isCyclic_iff_forall_codim_one V)

/-- A subspace `V` is independent in `M` iff its cyclic core is `⊥`. -/
theorem isIndep_iff_cyc_eq_bot (M : QMatroid F E) (V : Submodule F E) :
    M.IsIndep V ↔ M.cyc V = ⊥ := by
  rw [M.cyc_eq_sSup_isCircuit]
  refine ⟨fun hI ↦ eq_bot_iff.mpr (sSup_le fun C ⟨hC, hCV⟩ ↦ absurd (hI.mono hCV) hC.1),
    fun hbot ↦ ?_⟩
  by_contra hdep
  obtain ⟨C, hCV, hC⟩ := ((M.isDep_def V).mpr hdep).exists_isCircuit_le
  have hCle : C ≤ ⊥ := hbot ▸ le_sSup (⟨hC, hCV⟩ : C ∈ {C | M.IsCircuit C ∧ C ≤ V})
  exact M.not_isCircuit_bot (le_bot_iff.mp hCle ▸ hC)

/-- The cyclic core operator is idempotent. -/
@[simp] theorem cyc_idem (M : QMatroid F E) (V : Submodule F E) : M.cyc (M.cyc V) = M.cyc V :=
  le_antisymm (M.cyc_le _) ((M.isOpen_cyc V).le_cyc le_rfl)

/-- A subspace `Z` is a cyclic flat of `M` iff it is both a flat and cyclic in `M`. -/
theorem isCyclicFlat_iff_isFlat_and_isCyclic (M : QMatroid F E) (Z : Submodule F E) :
    M.IsCyclicFlat Z ↔ M.IsFlat Z ∧ M.IsCyclic Z := by rw [isCyclicFlat_def, M.isOpen_iff_isCyclic]

/-- Every cyclic flat of `M` is cyclic in `M`. -/
theorem IsCyclicFlat.isCyclic {M : QMatroid F E} {Z : Submodule F E} (hZ : M.IsCyclicFlat Z) :
    M.IsCyclic Z := (M.isCyclicFlat_iff_isFlat_and_isCyclic Z).mp hZ |>.2

end CyclicOpen

/-! ### 3. Cyclic-Core Nullity and Decomposition -/

section NullityFormula

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private lemma finrank_map_mkQ_add_finrank_inf (A B : Submodule F E) :
    Module.finrank F ↥(A.map B.mkQ) + Module.finrank F ↥(A ⊓ B) = Module.finrank F A := by
  let f : A →ₗ[F] E ⧸ B := B.mkQ.comp A.subtype
  have hrange : LinearMap.range f = A.map B.mkQ := by
    ext q; simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map, Subtype.exists]
    exact exists_congr fun a ↦ ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h⟩, fun ⟨ha, h⟩ ↦ ⟨ha, h⟩⟩
  have hker : (LinearMap.ker f).map A.subtype = A ⊓ B := by
    ext x; simp only [f, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_inf, Subtype.exists]
    exact ⟨fun ⟨a, ha, haB, hax⟩ ↦ hax ▸ ⟨ha, haB⟩, fun ⟨hxA, hxB⟩ ↦ ⟨x, hxA, hxB, rfl⟩⟩
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F ↥(A ⊓ B) :=
    (Submodule.equivMapOfInjective A.subtype A.injective_subtype (LinearMap.ker f)).finrank_eq.trans
      (congrArg (fun S : Submodule F E ↦ Module.finrank F S) hker)
  have hdim := LinearMap.finrank_range_add_finrank_ker f; rwa [hrange, hker_dim] at hdim

/-- Truncation-free nullity equality between `V` and its cyclic core `M.cyc V`. -/
theorem rk_add_finrank_cyc (M : QMatroid F E) (V : Submodule F E) :
    M.rk V + Module.finrank F (M.cyc V) = M.rk (M.cyc V) + Module.finrank F V := by
  obtain ⟨B, hB, hBsymm⟩ := exists_nondegenerate_isSymm_bilinForm F E
  have hdV := M.dual_rk_add_rank B hB hBsymm (B.orthogonal V)
  have hdC := M.dual_rk_add_rank B hB hBsymm (B.orthogonal (M.cyc V))
  rw [B.orthogonal_orthogonal hB hBsymm.isRefl] at hdV hdC
  have hcl : (M.dual B hB hBsymm).rk (B.orthogonal (M.cyc V)) =
      (M.dual B hB hBsymm).rk (B.orthogonal V) := by
    rw [M.orthogonal_cyc_eq_dual_closure B hB hBsymm V, (M.dual B hB hBsymm).rk_closure]
  have hoV := B.finrank_orthogonal hB V; have hoC := B.finrank_orthogonal hB (M.cyc V)
  have hleV := Submodule.finrank_le V; have hleC := Submodule.finrank_le (M.cyc V); omega

/-- The nullity `finrank F V - M.rk V` of `V` equals the nullity of its cyclic core `M.cyc V`. -/
theorem finrank_sub_rk_eq_cyc (M : QMatroid F E) (V : Submodule F E) :
    Module.finrank F V - M.rk V = Module.finrank F (M.cyc V) - M.rk (M.cyc V) := by
  have h1 := M.rk_add_finrank_cyc V; have h2 := M.rk_le_finrank V
  have h3 := M.rk_le_finrank (M.cyc V); omega

/-- Rank decomposition over the cyclic core quotient:
`M.rk V = M.rk (M.cyc V) + Module.finrank F ↥(V.map (M.cyc V).mkQ)`. -/
theorem rk_eq_rk_cyc_add_finrank_quot (M : QMatroid F E) (V : Submodule F E) :
    M.rk V = M.rk (M.cyc V) + Module.finrank F ↥(V.map (M.cyc V).mkQ) := by
  have hquot := finrank_map_mkQ_add_finrank_inf V (M.cyc V)
  rw [inf_eq_right.mpr (M.cyc_le V)] at hquot
  have hrk := M.rk_add_finrank_cyc V; omega

/-- For any complement `W` of `M.cyc V` inside `V`, `M.rk V = M.rk (M.cyc V) + finrank F W`. -/
theorem rk_eq_rk_cyc_add_finrank_of_compl (M : QMatroid F E) {V W : Submodule F E}
    (hinf : M.cyc V ⊓ W = ⊥) (hsup : M.cyc V ⊔ W = V) :
    M.rk V = M.rk (M.cyc V) + Module.finrank F W := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (M.cyc V) W
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  have hrk := M.rk_add_finrank_cyc V; omega

/-- Every complement `W` of `M.cyc V` inside `V` is independent in `M`. -/
theorem isIndep_of_compl_cyc (M : QMatroid F E) {V W : Submodule F E}
    (hinf : M.cyc V ⊓ W = ⊥) (hsup : M.cyc V ⊔ W = V) : M.IsIndep W := by
  have hsub := M.rk_submodular (M.cyc V) W
  rw [hsup, hinf, M.rk_bot, add_zero, M.rk_eq_rk_cyc_add_finrank_of_compl hinf hsup] at hsub
  have hle := M.rk_le_finrank W; rw [isIndep_def]; omega

end NullityFormula

/-! ### 4. Cyclic-Flat Lattice and Duality -/

section FlatCyclicPermanence

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The closure of an open subspace of `M` is again open in `M`. -/
theorem IsOpen.isOpen_closure {M : QMatroid F E} {O : Submodule F E} (hO : M.IsOpen O) :
    M.IsOpen (M.closure O) := by
  obtain ⟨B, hB, hBsymm⟩ := exists_nondegenerate_isSymm_bilinForm F E
  rw [M.isOpen_iff_dual_isFlat B hB hBsymm] at hO ⊢
  rw [M.orthogonal_closure_eq_dual_cyc B hB hBsymm O]; exact hO.isFlat_cyc

/-- For every subspace `V`, `M.closure (M.cyc V)` is a cyclic flat of `M`. -/
theorem isCyclicFlat_closure_cyc (M : QMatroid F E) (V : Submodule F E) :
    M.IsCyclicFlat (M.closure (M.cyc V)) := ⟨M.isFlat_closure _, (M.isOpen_cyc V).isOpen_closure⟩

/-- For every subspace `V`, `M.cyc (M.closure V)` is a cyclic flat of `M`. -/
theorem isCyclicFlat_cyc_closure (M : QMatroid F E) (V : Submodule F E) :
    M.IsCyclicFlat (M.cyc (M.closure V)) := ⟨(M.isFlat_closure V).isFlat_cyc, M.isOpen_cyc _⟩

/-- `M.closure (M.cyc V) ≤ M.cyc (M.closure V)` for every subspace `V`. -/
theorem closure_cyc_le_cyc_closure (M : QMatroid F E) (V : Submodule F E) :
    M.closure (M.cyc V) ≤ M.cyc (M.closure V) :=
  (M.closure_le_iff (M.isFlat_closure V).isFlat_cyc).mpr (M.cyc_mono (M.le_closure V))

end FlatCyclicPermanence

/-- A bundled cyclic flat of a $q$-matroid `M`: a subspace `carrier` satisfying
`M.IsCyclicFlat carrier`. -/
structure CyclicFlat {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) where
  /-- The underlying `F`-subspace of `E`. -/
  carrier : Submodule F E
  /-- Proof that `carrier` is a cyclic flat of `M`. -/
  isCyclicFlat : M.IsCyclicFlat carrier

namespace CyclicFlat

section Basic

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {M : QMatroid F E}

/-- `SetLike` instance on `M.CyclicFlat`. -/
instance instSetLike : SetLike M.CyclicFlat E where
  coe Z := Z.carrier
  coe_injective Z₁ Z₂ h := by cases Z₁; cases Z₂; congr; exact SetLike.coe_injective h

/-- Partial order on `M.CyclicFlat` induced by vector inclusion. -/
instance instPartialOrder : PartialOrder M.CyclicFlat := .ofSetLike M.CyclicFlat

/-- Extensionality for bundled cyclic flats of `M`. -/
@[ext] theorem ext {Z₁ Z₂ : M.CyclicFlat} (h : ∀ x, x ∈ Z₁ ↔ x ∈ Z₂) : Z₁ = Z₂ := SetLike.ext h

/-- Injectivity of `CyclicFlat.carrier : M.CyclicFlat → Submodule F E`. -/
theorem carrier_injective :
    Function.Injective (CyclicFlat.carrier : M.CyclicFlat → Submodule F E) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/-- Membership in `Z.carrier` agrees with `SetLike` membership in `Z`. -/
@[simp, grind =] theorem mem_carrier {Z : M.CyclicFlat} {x : E} : x ∈ Z.carrier ↔ x ∈ Z := Iff.rfl

/-- Membership in `⟨Z, hZ⟩ : M.CyclicFlat` reduces to membership in `Z`. -/
@[simp, grind =] theorem mem_mk {Z : Submodule F E} {hZ : M.IsCyclicFlat Z} {x : E} :
    x ∈ (⟨Z, hZ⟩ : M.CyclicFlat) ↔ x ∈ Z := Iff.rfl

end Basic

section Lattice

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {M : QMatroid F E}

/-- Complete lattice instance on `M.CyclicFlat`. -/
instance instCompleteLattice : CompleteLattice M.CyclicFlat where
  sup Z₁ Z₂ := ⟨M.closure (Z₁.carrier ⊔ Z₂.carrier), M.isFlat_closure _,
    (Z₁.isCyclicFlat.isOpen.sup Z₂.isCyclicFlat.isOpen).isOpen_closure⟩
  le_sup_left _ _ := le_sup_left.trans (M.le_closure _)
  le_sup_right _ _ := le_sup_right.trans (M.le_closure _)
  sup_le _ _ W h₁ h₂ := (M.closure_le_iff W.isCyclicFlat.isFlat).mpr (sup_le h₁ h₂)
  inf Z₁ Z₂ := ⟨M.cyc (Z₁.carrier ⊓ Z₂.carrier),
    (Z₁.isCyclicFlat.isFlat.inf Z₂.isCyclicFlat.isFlat).isFlat_cyc, M.isOpen_cyc _⟩
  inf_le_left _ _ := (M.cyc_le _).trans inf_le_left
  inf_le_right _ _ := (M.cyc_le _).trans inf_le_right
  le_inf W _ _ h₁ h₂ := W.isCyclicFlat.isOpen.le_cyc (le_inf h₁ h₂)
  sSup S := ⟨M.closure (sSup (CyclicFlat.carrier '' S)), M.isFlat_closure _,
    (M.isOpen_sSup (T := CyclicFlat.carrier '' S)
      fun _ ⟨Z, _, hEq⟩ ↦ hEq ▸ Z.isCyclicFlat.isOpen).isOpen_closure⟩
  isLUB_sSup S :=
    ⟨fun _ hZ ↦ (le_sSup (Set.mem_image_of_mem CyclicFlat.carrier hZ)).trans (M.le_closure _),
      fun W hW ↦ (M.closure_le_iff W.isCyclicFlat.isFlat).mpr
        (show sSup (CyclicFlat.carrier '' S) ≤ W.carrier from
          sSup_le fun _ ⟨_, hZ, hEq⟩ ↦ hEq ▸ hW hZ)⟩
  sInf S := ⟨M.cyc (sInf (CyclicFlat.carrier '' S)),
    (M.isFlat_sInf (S := CyclicFlat.carrier '' S)
      fun _ ⟨Z, _, hEq⟩ ↦ hEq ▸ Z.isCyclicFlat.isFlat).isFlat_cyc, M.isOpen_cyc _⟩
  isGLB_sInf S :=
    ⟨fun _ hZ ↦ (M.cyc_le _).trans (sInf_le (Set.mem_image_of_mem CyclicFlat.carrier hZ)),
      fun W hW ↦ W.isCyclicFlat.isOpen.le_cyc
        (show W.carrier ≤ sInf (CyclicFlat.carrier '' S) from
          le_sInf fun _ ⟨_, hZ, hEq⟩ ↦ hEq ▸ hW hZ)⟩
  top := ⟨M.cyc ⊤, M.isFlat_top.isFlat_cyc, M.isOpen_cyc ⊤⟩
  le_top Z := Z.isCyclicFlat.isOpen.le_cyc le_top
  bot := ⟨M.closure ⊥, M.isFlat_closure ⊥, M.isOpen_bot.isOpen_closure⟩
  bot_le Z := (M.closure_le_iff Z.isCyclicFlat.isFlat).mpr bot_le

/-- Inhabited instance on `M.CyclicFlat` with default element `⊥`. -/
instance instInhabited : Inhabited M.CyclicFlat := ⟨⊥⟩

/-- The underlying submodule of `⊥ : M.CyclicFlat` is `M.closure ⊥`. -/
@[simp] theorem carrier_bot : (⊥ : M.CyclicFlat).carrier = M.closure ⊥ := rfl

/-- The underlying submodule of `⊤ : M.CyclicFlat` is `M.cyc ⊤`. -/
@[simp] theorem carrier_top : (⊤ : M.CyclicFlat).carrier = M.cyc ⊤ := rfl

/-- The underlying submodule of `Z₁ ⊓ Z₂` is `M.cyc (Z₁.carrier ⊓ Z₂.carrier)`. -/
@[simp] theorem carrier_inf (Z₁ Z₂ : M.CyclicFlat) :
    (Z₁ ⊓ Z₂).carrier = M.cyc (Z₁.carrier ⊓ Z₂.carrier) := rfl

/-- The underlying submodule of `Z₁ ⊔ Z₂` is `M.closure (Z₁.carrier ⊔ Z₂.carrier)`. -/
@[simp] theorem carrier_sup (Z₁ Z₂ : M.CyclicFlat) :
    (Z₁ ⊔ Z₂).carrier = M.closure (Z₁.carrier ⊔ Z₂.carrier) := rfl

/-- The underlying submodule of `sInf S` is `M.cyc (sInf (CyclicFlat.carrier '' S))`. -/
@[simp] theorem carrier_sInf (S : Set M.CyclicFlat) :
    (sInf S).carrier = M.cyc (sInf (CyclicFlat.carrier '' S)) := rfl

/-- The underlying submodule of `sSup S` is `M.closure (sSup (CyclicFlat.carrier '' S))`. -/
@[simp] theorem carrier_sSup (S : Set M.CyclicFlat) :
    (sSup S).carrier = M.closure (sSup (CyclicFlat.carrier '' S)) := rfl

/-- The rank of the least cyclic flat `⊥ : M.CyclicFlat` is `0`. -/
theorem rk_bot : M.rk (⊥ : M.CyclicFlat).carrier = 0 := by
  rw [carrier_bot, M.rk_closure_bot]

/-- Truncation-free ambient rank formula for the greatest cyclic flat `⊤ : M.CyclicFlat`. -/
theorem rk_top_add_finrank :
    M.rk (⊤ : M.CyclicFlat).carrier + Module.finrank F (E ⧸ M.cyc ⊤) = M.rank := by
  have hrk := M.rk_add_finrank_cyc ⊤; have hq := Submodule.finrank_quotient_add_finrank (M.cyc ⊤)
  rw [M.rk_top, finrank_top] at hrk; rw [carrier_top]; omega

/-- Rank of the greatest cyclic flat `⊤ : M.CyclicFlat`. -/
theorem rk_top : M.rk (⊤ : M.CyclicFlat).carrier = M.rank - Module.finrank F (E ⧸ M.cyc ⊤) := by
  have h := rk_top_add_finrank (M := M); omega

/-- The rank of the join `Z₁ ⊔ Z₂` in `M.CyclicFlat` equals `M.rk (Z₁.carrier ⊔ Z₂.carrier)`. -/
theorem rk_sup (Z₁ Z₂ : M.CyclicFlat) : M.rk (Z₁ ⊔ Z₂).carrier = M.rk (Z₁.carrier ⊔ Z₂.carrier) :=
  by rw [carrier_sup, M.rk_closure]

/-- Truncation-free rank formula for the meet `Z₁ ⊓ Z₂` in `M.CyclicFlat`. -/
theorem rk_inf_add_finrank_quot (Z₁ Z₂ : M.CyclicFlat) :
    M.rk (Z₁ ⊓ Z₂).carrier +
        Module.finrank F ↥((Z₁.carrier ⊓ Z₂.carrier).map (Z₁ ⊓ Z₂).carrier.mkQ) =
      M.rk (Z₁.carrier ⊓ Z₂.carrier) := by
  rw [carrier_inf, ← M.rk_eq_rk_cyc_add_finrank_quot (Z₁.carrier ⊓ Z₂.carrier)]

/-- Rank formula for the meet `Z₁ ⊓ Z₂` in `M.CyclicFlat`. -/
theorem rk_inf (Z₁ Z₂ : M.CyclicFlat) :
    M.rk (Z₁ ⊓ Z₂).carrier = M.rk (Z₁.carrier ⊓ Z₂.carrier) -
      Module.finrank F ↥((Z₁.carrier ⊓ Z₂.carrier).map (Z₁ ⊓ Z₂).carrier.mkQ) := by
  have h := rk_inf_add_finrank_quot Z₁ Z₂; omega

/-- Submodular-type inequality on `M.CyclicFlat` with the quotient
`(Z₁.carrier ⊓ Z₂.carrier) / (Z₁ ⊓ Z₂).carrier`. -/
theorem rk_sup_add_rk_inf_add_le (Z₁ Z₂ : M.CyclicFlat) :
    M.rk (Z₁ ⊔ Z₂).carrier + M.rk (Z₁ ⊓ Z₂).carrier +
        Module.finrank F ↥((Z₁.carrier ⊓ Z₂.carrier).map (Z₁ ⊓ Z₂).carrier.mkQ) ≤
      M.rk Z₁.carrier + M.rk Z₂.carrier := by
  rw [rk_sup, add_assoc, rk_inf_add_finrank_quot]; exact M.rk_submodular Z₁.carrier Z₂.carrier

end Lattice

end CyclicFlat

section CyclicFlatDuality

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Cyclic-flat duality: `Z` is a cyclic flat of `M` iff `B.orthogonal Z` is a cyclic flat of
`M.dual B hB hBsymm`. -/
theorem isCyclicFlat_iff_dual_orthogonal (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (Z : Submodule F E) :
    M.IsCyclicFlat Z ↔ (M.dual B hB hBsymm).IsCyclicFlat (B.orthogonal Z) := by
  rw [isCyclicFlat_def, isCyclicFlat_def, M.isFlat_iff_dual_isOpen B hB hBsymm Z,
    M.isOpen_iff_dual_isFlat B hB hBsymm Z, and_comm]

/-- Cyclic-flat duality (dual-side form): `Z` is a cyclic flat of `M.dual B hB hBsymm` iff
`B.orthogonal Z` is a cyclic flat of `M`. -/
theorem dual_isCyclicFlat_iff (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (Z : Submodule F E) :
    (M.dual B hB hBsymm).IsCyclicFlat Z ↔ M.IsCyclicFlat (B.orthogonal Z) := by
  simpa only [B.orthogonal_orthogonal hB hBsymm.isRefl] using
    (M.isCyclicFlat_iff_dual_orthogonal B hB hBsymm (B.orthogonal Z)).symm

/-- Order anti-isomorphism `M.CyclicFlat ≃o ((M.dual B hB hBsymm).CyclicFlat)ᵒᵈ` given by
orthogonal complementation `Z ↦ B.orthogonal Z`. -/
def CyclicFlat.dualOrderIso (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    M.CyclicFlat ≃o ((M.dual B hB hBsymm).CyclicFlat)ᵒᵈ where
  toFun Z := OrderDual.toDual ⟨B.orthogonal Z.carrier,
    (M.isCyclicFlat_iff_dual_orthogonal B hB hBsymm Z.carrier).mp Z.isCyclicFlat⟩
  invFun Z' := ⟨B.orthogonal (OrderDual.ofDual Z').carrier,
    (M.dual_isCyclicFlat_iff B hB hBsymm (OrderDual.ofDual Z').carrier).mp
      (OrderDual.ofDual Z').isCyclicFlat⟩
  left_inv Z := by
    ext x; change x ∈ B.orthogonal (B.orthogonal Z.carrier) ↔ x ∈ Z.carrier
    rw [B.orthogonal_orthogonal hB hBsymm.isRefl]
  right_inv Z' := by
    apply OrderDual.ofDual.injective; ext x
    change x ∈ B.orthogonal (B.orthogonal (OrderDual.ofDual Z').carrier) ↔
      x ∈ (OrderDual.ofDual Z').carrier
    rw [B.orthogonal_orthogonal hB hBsymm.isRefl]
  map_rel_iff' {Z₁ Z₂} := by
    change OrderDual.ofDual _ ≤ OrderDual.ofDual _ ↔ Z₁.carrier ≤ Z₂.carrier
    exact B.orthogonal_le_orthogonal_iff hB hBsymm

/-- Forward evaluation of `CyclicFlat.dualOrderIso`. -/
@[simp] theorem CyclicFlat.dualOrderIso_apply (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (Z : M.CyclicFlat) :
    CyclicFlat.dualOrderIso M B hB hBsymm Z = OrderDual.toDual ⟨B.orthogonal Z.carrier,
      (M.isCyclicFlat_iff_dual_orthogonal B hB hBsymm Z.carrier).mp Z.isCyclicFlat⟩ := rfl

/-- Inverse evaluation of `CyclicFlat.dualOrderIso`. -/
@[simp] theorem CyclicFlat.dualOrderIso_symm_apply (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (Z' : ((M.dual B hB hBsymm).CyclicFlat)ᵒᵈ) :
    (CyclicFlat.dualOrderIso M B hB hBsymm).symm Z' =
      ⟨B.orthogonal (OrderDual.ofDual Z').carrier,
        (M.dual_isCyclicFlat_iff B hB hBsymm (OrderDual.ofDual Z').carrier).mp
          (OrderDual.ofDual Z').isCyclicFlat⟩ := rfl

end CyclicFlatDuality

/-! ### 5. Reconstruction from Cyclic Flats and Uniform Cyclic Flats -/

section Reconstruction

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Intersecting `V` with the closure of its cyclic core recovers `M.cyc V`. -/
theorem inf_closure_cyc_eq_cyc (M : QMatroid F E) (V : Submodule F E) :
    V ⊓ M.closure (M.cyc V) = M.cyc V := by
  refine le_antisymm (fun x ⟨hxV, hxcl⟩ ↦ ?_) (le_inf (M.cyc_le V) (M.le_closure _))
  let U : Submodule F E := M.cyc V ⊔ F ∙ x
  have hUV : U ≤ V := sup_le (M.cyc_le V) (span_le.mpr (Set.singleton_subset_iff.mpr hxV))
  have hcycU : M.cyc U = M.cyc V :=
    le_antisymm (M.cyc_mono hUV) ((M.cyc_idem V).symm.trans_le (M.cyc_mono le_sup_left))
  have hrkU : M.rk U = M.rk (M.cyc V) := hxcl
  have hnullU := M.rk_add_finrank_cyc U; rw [hcycU, hrkU] at hnullU
  by_contra hxC; rw [Submodule.finrank_sup_span_singleton hxC] at hnullU; omega

/-- A subspace `I` is independent iff `finrank F ↥(I ⊓ Z) ≤ M.rk Z` for every cyclic flat `Z`. -/
theorem isIndep_iff_forall_isCyclicFlat (M : QMatroid F E) (I : Submodule F E) :
    M.IsIndep I ↔ ∀ Z : Submodule F E, M.IsCyclicFlat Z → Module.finrank F ↥(I ⊓ Z) ≤ M.rk Z := by
  refine ⟨fun hI Z _ ↦ ?_, fun hZ ↦ ?_⟩
  · rw [← (hI.mono inf_le_left).rk_eq_finrank]; exact M.rk_mono inf_le_right
  · by_contra hdep
    have hlt := (M.isDep_iff_rk_lt_finrank I).mp hdep
    have hbound := hZ (M.closure (M.cyc I)) (M.isCyclicFlat_closure_cyc I)
    rw [M.inf_closure_cyc_eq_cyc I, M.rk_closure] at hbound
    have hnull := M.rk_add_finrank_cyc I; omega

private lemma rk_le_rk_add_finrank_map_mkQ (M : QMatroid F E) (V Z : Submodule F E)
    (hZ : M.IsCyclicFlat Z) : M.rk V ≤ M.rk Z + Module.finrank F ↥((V ⊔ Z).map Z.mkQ) := by
  obtain ⟨I, hIV, hI, hIrk⟩ := M.exists_isBasis V
  have hIZ := (M.isIndep_iff_forall_isCyclicFlat I).mp hI Z hZ
  have hmodI := Submodule.finrank_sup_add_finrank_inf_eq I Z
  have hqI := finrank_map_mkQ_add_finrank_inf (I ⊔ Z) Z
  have hqV := finrank_map_mkQ_add_finrank_inf (V ⊔ Z) Z
  rw [inf_eq_right.mpr le_sup_right] at hqI hqV
  have hmono := Submodule.finrank_mono (Submodule.map_mono (f := Z.mkQ) (sup_le_sup_right hIV Z))
  have hIdim : Module.finrank F I = M.rk V := hI.rk_eq_finrank.symm.trans hIrk
  omega

/-- Attainment in the cyclic-flat rank formula: `Z = M.closure (M.cyc V)` achieves `M.rk V`. -/
theorem exists_isCyclicFlat_rk_eq (M : QMatroid F E) (V : Submodule F E) :
    ∃ Z : Submodule F E,
      M.IsCyclicFlat Z ∧ M.rk V = M.rk Z + Module.finrank F ↥((V ⊔ Z).map Z.mkQ) := by
  refine ⟨M.closure (M.cyc V), M.isCyclicFlat_closure_cyc V, ?_⟩
  set Z : Submodule F E := M.closure (M.cyc V)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V Z
  have hq := finrank_map_mkQ_add_finrank_inf (V ⊔ Z) Z
  rw [inf_eq_right.mpr le_sup_right] at hq; rw [M.inf_closure_cyc_eq_cyc V] at hmod
  have hrkZ : M.rk Z = M.rk (M.cyc V) := M.rk_closure (M.cyc V)
  have hnull := M.rk_add_finrank_cyc V; omega

/-- Rank reconstruction from cyclic flats and their rank values:
`M.rk V = sInf ((fun Z ↦ M.rk Z + finrank F ↥((V ⊔ Z).map Z.mkQ)) '' {Z | M.IsCyclicFlat Z})`. -/
theorem rk_eq_sInf_isCyclicFlat (M : QMatroid F E) (V : Submodule F E) :
    M.rk V = sInf ((fun Z : Submodule F E ↦ M.rk Z + Module.finrank F ↥((V ⊔ Z).map Z.mkQ)) ''
      {Z | M.IsCyclicFlat Z}) := by
  obtain ⟨Z₀, hZ₀, heq⟩ := M.exists_isCyclicFlat_rk_eq V
  refine le_antisymm (le_csInf ⟨M.rk V, Z₀, hZ₀, heq.symm⟩ ?_) (Nat.sInf_le ⟨Z₀, hZ₀, heq.symm⟩)
  rintro _ ⟨Z, hZ, rfl⟩; exact M.rk_le_rk_add_finrank_map_mkQ V Z hZ

private lemma rk_add_finrank_map_mkQ_eq_sub (M : QMatroid F E) (V Z : Submodule F E) :
    M.rk Z + Module.finrank F ↥((V ⊔ Z).map Z.mkQ) =
      M.rk Z + Module.finrank F V - Module.finrank F ↥(V ⊓ Z) := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V Z
  have hq := finrank_map_mkQ_add_finrank_inf (V ⊔ Z) Z
  rw [inf_eq_right.mpr le_sup_right] at hq
  have hle : Module.finrank F ↥(V ⊓ Z) ≤ Module.finrank F V := Submodule.finrank_mono inf_le_left
  omega

/-- Rank reconstruction from cyclic flats (intersection-dimension subtraction form):
`M.rk V = sInf ((fun Z ↦ M.rk Z + finrank F V - finrank F ↥(V ⊓ Z)) '' {Z | M.IsCyclicFlat Z})`. -/
theorem rk_eq_sInf_isCyclicFlat_sub (M : QMatroid F E) (V : Submodule F E) :
    M.rk V = sInf ((fun Z : Submodule F E ↦
      M.rk Z + Module.finrank F V - Module.finrank F ↥(V ⊓ Z)) '' {Z | M.IsCyclicFlat Z}) := by
  rw [M.rk_eq_sInf_isCyclicFlat V]; congr 1; ext n; simp only [Set.mem_image]
  exact exists_congr fun Z ↦ and_congr_right fun _ ↦ by rw [M.rk_add_finrank_map_mkQ_eq_sub V Z]

/-- Extensionality from cyclic flats: two $q$-matroids with the same cyclic flats and equal rank on
every cyclic flat are identical. -/
theorem ext_of_isCyclicFlat {M₁ M₂ : QMatroid F E}
    (hZ : ∀ Z : Submodule F E, M₁.IsCyclicFlat Z ↔ M₂.IsCyclicFlat Z)
    (hrk : ∀ Z : Submodule F E, M₁.IsCyclicFlat Z → M₁.rk Z = M₂.rk Z) : M₁ = M₂ := by
  refine ext_of_isIndep_iff fun I ↦ ?_
  rw [M₁.isIndep_iff_forall_isCyclicFlat, M₂.isIndep_iff_forall_isCyclicFlat]
  refine forall_congr' fun Z ↦ ⟨fun h h2 ↦ ?_, fun h h1 ↦ ?_⟩
  · have h1 := (hZ Z).mpr h2; rw [← hrk Z h1]; exact h h1
  · rw [hrk Z h1]; exact h ((hZ Z).mp h1)

end Reconstruction

section UniformCyclicFlats

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- For `0 < k < finrank F E`, the cyclic flats of `uniform F E k` are precisely `⊥` and `⊤`. -/
theorem uniform_isCyclicFlat_iff (k : ℕ) (hk0 : 0 < k) (hk : k < Module.finrank F E)
    (Z : Submodule F E) : (uniform F E k).IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = ⊤ := by
  rw [isCyclicFlat_def, uniform_isFlat_iff, uniform_isOpen_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inr h1
    · exact Or.inr h1
    · exact Or.inl h2
    · omega
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (by simpa [finrank_bot]), Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (by rw [finrank_top]; exact hk)⟩

/-- The unique cyclic flat of the trivial $q$-matroid `trivial F E` is `⊤`. -/
theorem trivial_isCyclicFlat_iff (Z : Submodule F E) : (trivial F E).IsCyclicFlat Z ↔ Z = ⊤ := by
  rw [isCyclicFlat_def, trivial_isFlat_iff, and_iff_left (trivial_isOpen Z)]

/-- The unique cyclic flat of the free $q$-matroid `free F E` is `⊥`. -/
theorem free_isCyclicFlat_iff (Z : Submodule F E) : (free F E).IsCyclicFlat Z ↔ Z = ⊥ := by
  rw [isCyclicFlat_def, free_isOpen_iff, and_iff_right (free_isFlat Z)]

end UniformCyclicFlats

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses over `ZMod 2` -/

section Witnesses

private lemma zmod_two_e1_finrank :
    Module.finrank (ZMod 2) ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) = 1 :=
  finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; simp at h0

private lemma zmod_two_plane_finrank :
    Module.finrank (ZMod 2) ↥(((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
      ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))) = 2 := by
  have hnot : (![0, 1, 0] : Fin 3 → ZMod 2) ∉ (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2) := by
    intro h; rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
    have h1 := congrFun hc 1; simp at h1
  rw [Submodule.finrank_sup_span_singleton hnot, zmod_two_e1_finrank]

private lemma zmod_two_ne_of_finrank_ne {A B : Submodule (ZMod 2) (Fin 3 → ZMod 2)}
    (h : Module.finrank (ZMod 2) A ≠ Module.finrank (ZMod 2) B) : A ≠ B :=
  fun hEq ↦ h (congrArg (fun S : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦
    Module.finrank (ZMod 2) S) hEq)

private lemma uniform_one_zmod_two_closure_bot :
    (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).closure ⊥ = ⊥ :=
  ((uniform (ZMod 2) (Fin 3 → ZMod 2) 1).isFlat_iff_closure_eq ⊥).mp
    ((uniform_isFlat_iff 1 ⊥).mpr (Or.inr (by rw [finrank_bot]; decide)))

/-- Separation witness over `ZMod 2`: on a line `L` in `Fin 3 → ZMod 2` for `uniform ... 1`,
`cyc L = ⊥` and `closure L = ⊤`, so `closure (cyc L) = ⊥ ≠ ⊤ = cyc (closure L)`. -/
theorem uniform_one_zmod_two_closure_cyc_ne_cyc_closure_line :
    let M := uniform (ZMod 2) (Fin 3 → ZMod 2) 1
    let L : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)
    M.cyc L = ⊥ ∧ M.closure L = ⊤ ∧ M.closure (M.cyc L) ≠ M.cyc (M.closure L) := by
  intro M L
  have hcycL : M.cyc L = ⊥ := (M.isIndep_iff_cyc_eq_bot L).mp uniform_one_zmod_two_isIndep_line
  have hclL : M.closure L = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [mem_closure_iff]
    change (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).rk (L ⊔ (ZMod 2) ∙ x) =
      (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).rk L
    rw [uniform_rk_apply, uniform_rk_apply, zmod_two_e1_finrank]
    have hle : 1 ≤ Module.finrank (ZMod 2) ↥(L ⊔ (ZMod 2) ∙ x) :=
      zmod_two_e1_finrank ▸ Submodule.finrank_mono le_sup_left
    omega
  have hcyc_top : M.cyc ⊤ = ⊤ := (M.isOpen_iff_isCyclic ⊤).mp (by
    change (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsOpen ⊤
    rw [uniform_isOpen_iff, finrank_top, Module.finrank_fin_fun]; exact Or.inr (by decide))
  refine ⟨hcycL, hclL, ?_⟩
  rw [hcycL, hclL, uniform_one_zmod_two_closure_bot, hcyc_top]
  exact zmod_two_ne_of_finrank_ne (by rw [finrank_bot, finrank_top, Module.finrank_fin_fun]; omega)

/-- Positive non-trivial cyclic-space witness and negative cyclic-flat witness over `ZMod 2`:
in `uniform (ZMod 2) (Fin 3 → ZMod 2) 1`, a plane `P` is cyclic (`M.IsCyclic P`) yet not a
cyclic flat (`¬ M.IsCyclicFlat P`). -/
theorem uniform_one_zmod_two_isCyclic_and_not_isCyclicFlat_plane :
    let M := uniform (ZMod 2) (Fin 3 → ZMod 2) 1
    let P : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
        ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))
    M.IsCyclic P ∧ ¬ M.IsCyclicFlat P := by
  intro M P
  refine ⟨(M.isOpen_iff_isCyclic P).mp uniform_one_zmod_two_isOpen_plane, fun hZ ↦ ?_⟩
  rcases (uniform_isCyclicFlat_iff 1 (by decide)
      (by rw [Module.finrank_fin_fun]; decide) P).mp hZ with hbot | htop
  · exact zmod_two_ne_of_finrank_ne (by rw [zmod_two_plane_finrank, finrank_bot]; omega) hbot
  · exact zmod_two_ne_of_finrank_ne
      (by rw [zmod_two_plane_finrank, finrank_top, Module.finrank_fin_fun]; omega) htop

/-- Positive cyclic-flat witness and duality check over `ZMod 2`: in
`uniform (ZMod 2) (Fin 3 → ZMod 2) 1`, `⊥` and `⊤` are cyclic flats swapped by
`CyclicFlat.dualOrderIso`, while a line `L` is not a cyclic flat. -/
theorem uniform_one_zmod_two_isCyclicFlat_bot_top_and_not_line :
    let M := uniform (ZMod 2) (Fin 3 → ZMod 2) 1
    let B := stdDotBilinForm (ZMod 2) (Fin 3)
    let L : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)
    M.IsCyclicFlat ⊥ ∧ M.IsCyclicFlat ⊤ ∧ ¬ M.IsCyclicFlat L ∧
      (OrderDual.ofDual (CyclicFlat.dualOrderIso M B
        (stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3))
        (stdDotBilinForm_isSymm (ZMod 2) (Fin 3)) ⊥)).carrier = ⊤ := by
  intro M B L
  have hiff := uniform_isCyclicFlat_iff (F := ZMod 2) (E := Fin 3 → ZMod 2) 1
    (by decide) (by rw [Module.finrank_fin_fun]; decide)
  refine ⟨(hiff ⊥).mpr (Or.inl rfl), (hiff ⊤).mpr (Or.inr rfl), fun hL ↦ ?_, ?_⟩
  · rcases (hiff L).mp hL with hbot | htop
    · exact zmod_two_ne_of_finrank_ne (by rw [zmod_two_e1_finrank, finrank_bot]; omega) hbot
    · exact zmod_two_ne_of_finrank_ne
        (by rw [zmod_two_e1_finrank, finrank_top, Module.finrank_fin_fun]; omega) htop
  · rw [CyclicFlat.dualOrderIso_apply, OrderDual.ofDual_toDual]; dsimp only
    rw [CyclicFlat.carrier_bot, uniform_one_zmod_two_closure_bot, eq_top_iff]
    intro v _ w hw; simp only [Submodule.mem_bot] at hw; simp [hw]

end Witnesses

end QMatroid
