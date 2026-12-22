module

public import PaperLib.InformationTheory.LocallyRepairableCode.DisjointPartition
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Minimal Field-Size Bound for Optimal All-Symbol $(r, \delta)_a$ Locally Repairable Codes

This module establishes the Cai--Schwartz minimal field-size lower bound for optimal all-symbol
$(r, \delta)_a$ locally repairable codes over finite fields (for both even and odd locality $r$)
via partial spreads in quotients of the dual code, and specializes the bound to Singleton-optimal
single-erasure LRCs (`TauCeti.IsOptimalLRC`).

## Main declarations

* `InformationTheory.cai_schwartz_field_size_bound_even`,
  `InformationTheory.cai_schwartz_field_size_bound_odd`,
  `InformationTheory.cai_schwartz_field_size_bound`,
  `InformationTheory.cai_schwartz_field_size_bound_isOptimalLRC`: the Cai--Schwartz minimal
  field-size lower bound for optimal $(r, \delta)_a$ codes and its $\delta = 2$ specialization.

## References

* Yuan Gao, Siman Yang, *Some results on locally repairable codes with minimum distance $7$ and
  locality $2$*, arXiv:2207.02994 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace InformationTheory

/-! ### 1. Cai–Schwartz Minimal Field-Size Bound -/

section CaiSchwartzBound

private lemma exists_piU_sum_eq_of_mem_sup {F ι : Type*} [Field F] {m : ℕ}
    {U : Submodule F (ι → F)} (K : Fin m → Submodule F (ι → F))
    (πU : (ι → F) →ₗ[F] Module.Dual F U) (Q : Finset (Fin m)) {w : Module.Dual F U}
    (hw : w ∈ Q.sup fun t ↦ (K t).map πU) :
    ∃ y : Fin m → (ι → F), (∀ t ∈ Q, y t ∈ K t) ∧ w = ∑ t ∈ Q, πU (y t) := by
  classical
  induction Q using Finset.induction_on generalizing w with
  | empty =>
    rw [Finset.sup_empty, Submodule.mem_bot] at hw
    subst hw
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | @insert t₁ Q' ht₁ ih =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hw
    rcases hw with ⟨_, ⟨y₁, hy₁K, rfl⟩, w₂, hw₂, rfl⟩
    obtain ⟨y, hyK, rfl⟩ := ih hw₂
    refine ⟨fun t ↦ if t = t₁ then y₁ else y t, fun t ht ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp ht with rfl | ht'
      · simp only [↓reduceIte]
        exact hy₁K
      · have htt₁ : t ≠ t₁ := fun hEq ↦ ht₁ (hEq ▸ ht')
        simp [htt₁, hyK t ht']
    · rw [Finset.sum_insert ht₁]
      have hrest : ∑ t ∈ Q', πU (if t = t₁ then y₁ else y t) = ∑ t ∈ Q', πU (y t) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htt₁ : t ≠ t₁ := fun hEq ↦ ht₁ (hEq ▸ ht)
        simp [htt₁]
      simp [hrest]

private lemma dotProduct_eq_zero_of_mem_localParitySup {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {m : ℕ} {G : Fin m → Finset ι}
    (hG_disj : (Set.univ : Set (Fin m)).PairwiseDisjoint G)
    {z : ι → F}
    (hz_span : z ∈ Submodule.span F
      (⋃ t : Fin m, ((puncture C (G t : Set ι)).map (extendZero (G t : Set ι)) : Set (ι → F))))
    {v : ι → F}
    (hv : v ∈ Finset.univ.sup fun t : Fin m ↦ localParitySubcode C (G t : Set ι)) :
    v ⬝ᵥ z = 0 := by
  classical
  have hv_span : v ∈ Submodule.span F
      (⋃ t : Fin m, (localParitySubcode C (G t : Set ι) : Set (ι → F))) := by
    have hle : (Finset.univ.sup fun t : Fin m ↦ localParitySubcode C (G t : Set ι)) ≤
        Submodule.span F (⋃ t : Fin m, (localParitySubcode C (G t : Set ι) : Set (ι → F))) :=
      Finset.sup_le fun t _ x hx ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, hx⟩)
    exact hle hv
  refine Submodule.span_induction ?_ (zero_dotProduct z)
    (fun a b _ _ ha hb ↦ by rw [add_dotProduct, ha, hb, add_zero])
    (fun c a _ ha ↦ by simp [smul_dotProduct, ha]) hv_span
  intro h hh
  rcases Set.mem_iUnion.mp hh with ⟨t', ht'⟩
  refine Submodule.span_induction ?_ (dotProduct_zero h)
    (fun a b _ _ ha hb ↦ by rw [dotProduct_add, ha, hb, add_zero])
    (fun c a _ ha ↦ by simp [dotProduct_smul, ha]) hz_span
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨t, hxK⟩
  rcases (mem_map_extendZero_puncture_iff).mp hxK with ⟨hx_supp, hx_orth⟩
  rw [dotProduct_comm]
  by_cases htt' : t = t'
  · subst htt'; exact hx_orth h ht'
  · simp only [dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ G t
    · have hi' : i ∉ G t' := Finset.disjoint_left.mp
        (hG_disj (Set.mem_univ t) (Set.mem_univ t') htt') hi
      rw [(mem_localParitySubcode.mp ht').2 i hi', mul_zero]
    · rw [hx_supp i hi, zero_mul]

private noncomputable def blockSubcode {F ι : Type*} [Field F]
    (C : LinearCode F ι) {m : ℕ} (G : Fin m → Finset ι) (t : Fin m) : Submodule F (ι → F) :=
  (puncture C (G t : Set ι)).map (extendZero (G t : Set ι))

private noncomputable def vanishingSubcode {F ι : Type*} [Field F]
    (K : Submodule F (ι → F)) (S : Finset ι) : Submodule F (ι → F) where
  carrier := {z ∈ K | ∀ i ∈ S, z i = 0}
  zero_mem' := ⟨K.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' ha hb := ⟨K.add_mem ha.1 hb.1, fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
  smul_mem' c _ ha := ⟨K.smul_mem c ha.1, fun i hi ↦ by simp [ha.2 i hi]⟩

private def dualEvalMap {F ι : Type*} [Field F] [Fintype ι]
    (U : Submodule F (ι → F)) : (ι → F) →ₗ[F] Module.Dual F U where
  toFun z :=
    { toFun := fun v ↦ z ⬝ᵥ v.val
      map_add' := fun _ _ ↦ by simp [dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  map_add' _ _ := by ext v; simp [add_dotProduct]
  map_smul' _ _ := by ext v; simp [smul_dotProduct]

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

private lemma piU_indep_of_card_le {C : LinearCode F ι} {m u r δ : ℕ}
    {G : Fin m → Finset ι} (hδ2 : 2 ≤ δ)
    (hG_good : ∀ t : Fin m, (G t).card = r + δ - 1 ∧
      δ ≤ (puncture C (G t : Set ι) : Set (↥(G t : Set ι) → F)).hammingMinDist ∧
      Module.finrank F (localParitySubcode C (G t : Set ι)) = δ - 1)
    (hG_disj : (Set.univ : Set (Fin m)).PairwiseDisjoint G)
    (hd_min : (m - u) * (r + δ - 1) + δ ≤ (C : Set (ι → F)).hammingMinDist)
    (U : Submodule F (ι → F))
    (hU_compl : (Finset.univ.sup fun t : Fin m ↦ localParitySubcode C (G t : Set ι)) ⊔ U =
      Submodule.euclideanDual C) :
    ∀ (T : Finset (Fin m)), T.card ≤ m - u →
      (∀ z : Fin m → (ι → F), (∀ t ∈ T, z t ∈ blockSubcode C G t) →
        (∑ t ∈ T, dualEvalMap U (z t)) = 0 → ∀ t ∈ T, z t = 0) := by
  classical
  intro T hT_card z hzK hsum0
  let ztot : ι → F := ∑ t ∈ T, z t
  have hztot_span : ztot ∈ Submodule.span F (⋃ t : Fin m, (blockSubcode C G t : Set (ι → F))) :=
    Submodule.sum_mem _ fun t ht ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, hzK t ht⟩)
  have hztot_mem : ztot ∈ C := by
    rw [← Submodule.euclideanDual_euclideanDual C, Submodule.mem_euclideanDual]
    intro w hw
    rw [← hU_compl] at hw
    obtain ⟨v, hv, u₀, hu₀, rfl⟩ := Submodule.mem_sup.mp hw
    have hdot_u : u₀ ⬝ᵥ ztot = 0 := by
      have h0 := DFunLike.congr_fun hsum0 ⟨u₀, hu₀⟩
      rw [dotProduct_comm]
      simpa [ztot, dualEvalMap, sum_dotProduct] using h0
    have hdot_v : v ⬝ᵥ ztot = 0 :=
      dotProduct_eq_zero_of_mem_localParitySup hG_disj hztot_span hv
    rw [add_dotProduct, hdot_v, hdot_u, add_zero]
  have hztot_supp : wordSupport ztot ⊆ T.biUnion G := by
    intro i hi
    have hzi : ztot i ≠ 0 := mem_wordSupport.mp hi
    simp only [ztot, Finset.sum_apply] at hzi
    obtain ⟨t, htT, hzt_i⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzi
    refine Finset.mem_biUnion.mpr ⟨t, htT, ?_⟩
    by_contra hiG
    exact hzt_i (((mem_map_extendZero_puncture_iff).mp (hzK t htT)).1 i hiG)
  have hztot_wt : hammingNorm ztot ≤ (m - u) * (r + δ - 1) := by
    rw [← card_wordSupport]
    refine (Finset.card_le_card hztot_supp).trans (Finset.card_biUnion_le.trans ?_)
    calc
      ∑ t ∈ T, (G t).card ≤ ∑ _t ∈ T, (r + δ - 1) :=
        Finset.sum_le_sum fun t _ ↦ (hG_good t).1.le
      _ = T.card * (r + δ - 1) := by simp
      _ ≤ (m - u) * (r + δ - 1) := Nat.mul_le_mul_right _ hT_card
  have hztot_zero : ztot = 0 := by
    by_contra hne
    have hmin := Set.hammingMinDist_le_hammingNorm C.zero_mem hztot_mem hne
    omega
  intro t htT
  ext i
  by_cases hi : i ∈ G t
  · have h0 := congrFun hztot_zero i
    simp only [ztot, Finset.sum_apply, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single t] at h0
    · exact h0
    · intro t' ht' htt'
      have hi' : i ∉ G t' := Finset.disjoint_left.mp
        (hG_disj (Set.mem_univ t) (Set.mem_univ t') htt'.symm) hi
      exact ((mem_map_extendZero_puncture_iff).mp (hzK t' ht')).1 i hi'
    · intro ht_not
      exact absurd htT ht_not
  · exact ((mem_map_extendZero_puncture_iff).mp (hzK t htT)).1 i hi

private lemma exists_dual_complement_for_disjoint_groups {C : LinearCode F ι} {r δ m u : ℕ}
    (hr1 : 1 ≤ r) (hδ2 : 2 ≤ δ)
    (hopt : IsOptimalAllSymbolLocalCode C r δ)
    (hn : Fintype.card ι = m * (r + δ - 1))
    (hk : Module.finrank F C = u * r)
    (hu2 : 2 ≤ u) (hm : u ≤ m)
    {G : Fin m → Finset ι}
    (hG_good : ∀ t : Fin m, (G t).card = r + δ - 1 ∧
      δ ≤ (puncture C (G t : Set ι) : Set (↥(G t : Set ι) → F)).hammingMinDist ∧
      Module.finrank F (localParitySubcode C (G t : Set ι)) = δ - 1)
    (hG_disj : (Set.univ : Set (Fin m)).PairwiseDisjoint G) :
    ∃ U : Submodule F (ι → F),
      (m - u) * (r + δ - 1) + δ ≤ (C : Set (ι → F)).hammingMinDist ∧
      (Finset.univ.sup fun t : Fin m ↦ localParitySubcode C (G t : Set ι)) ⊔ U =
        Submodule.euclideanDual C ∧
      Module.finrank F U = (m - u) * r := by
  classical
  have hceil_u : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ = u := by
    rw [hk, ceil_rat_div_eq (u * r) hr1]
    have h1 : u * r + r - 1 = r * u + (r - 1) := by ring_nf; omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hd_eq : (C : Set (ι → F)).hammingMinDist =
      localityBound (Fintype.card ι) (Module.finrank F C) r δ := hopt.hammingMinDist_eq
  have hd_min : (m - u) * (r + δ - 1) + δ ≤ (C : Set (ι → F)).hammingMinDist := by
    rw [hd_eq, localityBound_def, hceil_u, hn, hk]
    have hm_eq : (m - u) * (r + δ - 1) + u * r + (u - 1) * (δ - 1) + (δ - 1) =
        m * (r + δ - 1) := by
      zify [hm, (by omega : 1 ≤ u), (by omega : 1 ≤ δ), (by omega : 1 ≤ r + δ)]
      ring
    omega
  let Vloc : LinearCode F ι := Finset.univ.sup fun t : Fin m ↦ localParitySubcode C (G t : Set ι)
  have hVloc_le : Vloc ≤ Submodule.euclideanDual C :=
    Finset.sup_le fun t _ ↦ localParitySubcode_le_euclideanDual C (G t : Set ι)
  have hVloc_dim : Module.finrank F Vloc = m * (δ - 1) := by
    rw [finrank_iSup_of_pairwiseDisjoint_support]
    · have hcongr : ∑ t : Fin m, Module.finrank F (localParitySubcode C (G t : Set ι)) =
          ∑ _t : Fin m, (δ - 1) :=
        Finset.sum_congr rfl fun t _ ↦ (hG_good t).2.2
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [subcodeSupport_localParitySubcode_eq hδ2 (hG_good t₁).2.1,
        subcodeSupport_localParitySubcode_eq hδ2 (hG_good t₂).2.1]
      exact Finset.disjoint_coe.mpr (hG_disj (Set.mem_univ t₁) (Set.mem_univ t₂) hne)
  let VlocSub : Submodule F (Submodule.euclideanDual C) :=
    Vloc.comap (Submodule.euclideanDual C).subtype
  obtain ⟨Usub, hcompl⟩ := Submodule.exists_isCompl VlocSub
  let U : Submodule F (ι → F) := Usub.map (Submodule.euclideanDual C).subtype
  have hU_compl : Vloc ⊔ U = Submodule.euclideanDual C := by
    have h1 : VlocSub.map (Submodule.euclideanDual C).subtype = Vloc :=
      Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hVloc_le)
    have h2 := congrArg (Submodule.map (Submodule.euclideanDual C).subtype) hcompl.sup_eq_top
    rw [Submodule.map_sup, h1, Submodule.map_top, Submodule.range_subtype] at h2
    exact h2
  have hU_inf : Vloc ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxV, y, hyU, rfl⟩
    have hy0 : y = 0 := Submodule.disjoint_def.mp hcompl.disjoint y hxV hyU
    simp [hy0]
  have hU_dim : Module.finrank F U = (m - u) * r := by
    have hsi := Submodule.finrank_sup_add_finrank_inf_eq Vloc U
    have hdual := Submodule.finrank_add_finrank_euclideanDual C
    rw [hU_compl, hU_inf, finrank_bot, add_zero, hVloc_dim] at hsi
    have hmul : m * (r + δ - 1) = m * r + m * (δ - 1) := by
      rw [Nat.add_sub_assoc (by omega : 1 ≤ δ), mul_add]
    have hsub : m * r - u * r = (m - u) * r := (Nat.sub_mul m u r).symm
    omega
  exact ⟨U, hd_min, hU_compl, hU_dim⟩

omit [DecidableEq F] in
private lemma inj_dualEvalMap_blockSubcode {C : LinearCode F ι} {m u : ℕ}
    {G : Fin m → Finset ι} {U : Submodule F (ι → F)}
    (hindep : ∀ (T : Finset (Fin m)), T.card ≤ m - u →
      (∀ z : Fin m → (ι → F), (∀ t ∈ T, z t ∈ blockSubcode C G t) →
        (∑ t ∈ T, dualEvalMap U (z t)) = 0 → ∀ t ∈ T, z t = 0))
    {T : Finset (Fin m)} (hT : T.card ≤ m - u) {t : Fin m} (ht : t ∈ T) :
    Function.Injective ((dualEvalMap U).comp (blockSubcode C G t).subtype) := by
  intro a b hab
  rw [← sub_eq_zero]
  have hsub : a.val - b.val ∈ blockSubcode C G t :=
      (blockSubcode C G t).sub_mem a.property b.property
  have h0 : dualEvalMap U (a.val - b.val) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
  have hz := hindep T hT (fun t' ↦ if t' = t then a.val - b.val else 0)
    (fun t' _ ↦ by
      split_ifs with h
      · subst h; exact hsub
      · exact (blockSubcode C G t').zero_mem)
    (by
      rw [Finset.sum_eq_single t]
      · simpa using h0
      · intro t' _ htt'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h htt', map_zero]
      · intro ht_not
        exact absurd ht ht_not)
    t ht
  simp only [↓reduceIte] at hz
  exact Subtype.ext hz

omit [DecidableEq F] in
private lemma disjoint_map_dualEvalMap_sup {C : LinearCode F ι} {m u : ℕ}
    {G : Fin m → Finset ι} {U : Submodule F (ι → F)}
    (hindep : ∀ (T : Finset (Fin m)), T.card ≤ m - u →
      (∀ z : Fin m → (ι → F), (∀ t ∈ T, z t ∈ blockSubcode C G t) →
        (∑ t ∈ T, dualEvalMap U (z t)) = 0 → ∀ t ∈ T, z t = 0))
    {T : Finset (Fin m)} {t₀ : Fin m} (hcard : (insert t₀ T).card ≤ m - u) (ht₀ : t₀ ∉ T) :
    Disjoint ((blockSubcode C G t₀).map (dualEvalMap U))
      (T.sup fun t ↦ (blockSubcode C G t).map (dualEvalMap U)) := by
  classical
  rw [Submodule.disjoint_def]
  rintro y ⟨z₀, hz₀K, rfl⟩ hyT
  rcases exists_piU_sum_eq_of_mem_sup (blockSubcode C G) (dualEvalMap U) T hyT with
    ⟨z, hzK, hzsum⟩
  let z' : Fin m → (ι → F) := fun t ↦ if t = t₀ then z₀ else -z t
  have hz'K : ∀ t ∈ insert t₀ T, z' t ∈ blockSubcode C G t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp only [↓reduceIte, z']; exact hz₀K
    · have htt₀ : t ≠ t₀ := fun hEq ↦ ht₀ (hEq ▸ ht)
      simp [z', htt₀, (blockSubcode C G t).neg_mem (hzK t ht)]
  have hz'sum : ∑ t ∈ insert t₀ T, dualEvalMap U (z' t) = 0 := by
    rw [Finset.sum_insert ht₀]
    have hrest : ∑ t ∈ T, dualEvalMap U (z' t) = -∑ t ∈ T, dualEvalMap U (z t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htt₀ : t ≠ t₀ := fun hEq ↦ ht₀ (hEq ▸ ht)
      simp [z', htt₀]
    simp [z', hrest, hzsum]
  have hz₀_zero := hindep (insert t₀ T) hcard z' hz'K hz'sum t₀ (Finset.mem_insert_self t₀ T)
  simp [z'] at hz₀_zero
  simp [hz₀_zero]

omit [DecidableEq F] in
private lemma finrank_sup_map_dualEvalMap {C : LinearCode F ι} {m u r : ℕ}
    {G : Fin m → Finset ι} {U : Submodule F (ι → F)}
    (hK_dim : ∀ t : Fin m, Module.finrank F (blockSubcode C G t) = r)
    (hindep : ∀ (T : Finset (Fin m)), T.card ≤ m - u →
      (∀ z : Fin m → (ι → F), (∀ t ∈ T, z t ∈ blockSubcode C G t) →
        (∑ t ∈ T, dualEvalMap U (z t)) = 0 → ∀ t ∈ T, z t = 0))
    {T : Finset (Fin m)} (hT : T.card ≤ m - u) :
    Module.finrank F ↥(T.sup fun t ↦ (blockSubcode C G t).map (dualEvalMap U)) = T.card * r := by
  classical
  let W : Fin m → Submodule F (Module.Dual F U) := fun t ↦ (blockSubcode C G t).map (dualEvalMap U)
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t' T' ht' ih =>
    have hT'_le : T'.card ≤ m - u := by
      rw [Finset.card_insert_of_notMem ht'] at hT
      omega
    have hdisj := disjoint_map_dualEvalMap_sup hindep hT ht'
    have ht'_dim : Module.finrank F (W t') = r := by
      have hinj := inj_dualEvalMap_blockSubcode hindep hT (Finset.mem_insert_self t' T')
      have hW_eq : W t' = LinearMap.range ((dualEvalMap U).comp (blockSubcode C G t').subtype) := by
        ext v; simp [W]
      rw [hW_eq, LinearMap.finrank_range_of_inj hinj, hK_dim t']
    have hsi := Submodule.finrank_sup_add_finrank_inf_eq
      (W t' : Submodule F (Module.Dual F U)) (T'.sup W)
    have hsup_eq : W t' ⊔ T'.sup W = (insert t' T').sup W := by
      symm
      convert Finset.sup_insert
    rw [hsup_eq, disjoint_iff.mp hdisj, finrank_bot, add_zero, ht'_dim, ih hT'_le] at hsi
    rw [hsi, Finset.card_insert_of_notMem ht']
    ring

omit [DecidableEq F] in
private lemma le_pow_of_partialSpread_ncard_mul_le [Fintype F] {V : Type*}
    [AddCommGroup V] [Module F V] {s n : ℕ} {𝒮 : Set (Submodule F V)}
    (hs1 : 1 ≤ s) (hdimV : Module.finrank F V = 2 * s)
    (h𝒮 : Projectivization.IsPartialSpread s 𝒮) (hcard : 𝒮.ncard = n) :
    n - 1 ≤ Fintype.card F ^ s := by
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hpack := h𝒮.ncard_mul_le
  rw [hcard, hdimV] at hpack
  set q : ℕ := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hqs_gt : 1 < q ^ s := one_lt_pow₀ hq (by omega)
  have hqs_pos : 0 < q ^ s - 1 := by omega
  have hpow_fac : q ^ (2 * s) - 1 = (q ^ s + 1) * (q ^ s - 1) := by
    zify [Nat.one_le_pow s q (by omega), Nat.one_le_pow (2 * s) q (by omega)]
    ring
  rw [hpow_fac] at hpack
  have hmul_le := Nat.le_of_mul_le_mul_right hpack hqs_pos
  omega

/-- **Cai–Schwartz minimal field-size bound (even `r`)**: if `C : LinearCode F ι` is an optimal
`(r, δ)_a` all-symbol local code over a finite field `F` of cardinality `q` with `1 ≤ r`, `2 ≤ δ`,
`2 ∣ r`, `Fintype.card ι = m * (r + δ - 1)`, `Module.finrank F C = u * r`, `2 ≤ u`, and
`u + 1 ≤ m`, then
`smallestPrimePowerAbove (((k / r + 1) * ⌊(2r + 2δ - 2) / r⌋ - 1) ^ (2 / r)) ≤ q`. -/
theorem cai_schwartz_field_size_bound_even [Fintype F] {C : LinearCode F ι} {r δ m u : ℕ}
    (hr1 : 1 ≤ r) (hδ2 : 2 ≤ δ) (hr_even : 2 ∣ r)
    (hopt : IsOptimalAllSymbolLocalCode C r δ)
    (hn : Fintype.card ι = m * (r + δ - 1))
    (hk : Module.finrank F C = u * r)
    (hu2 : 2 ≤ u) (hm : u + 1 ≤ m) :
    smallestPrimePowerAbove
      ((((Module.finrank F C : ℝ) / (r : ℝ) + 1) *
        ⌊((2 * r + 2 * δ - 2 : ℕ) : ℝ) / (r : ℝ)⌋ - 1) ^ ((2 : ℝ) / (r : ℝ))) ≤
      Fintype.card F := by
  classical
  rcases hr_even with ⟨s, rfl⟩
  have hs1 : 1 ≤ s := by omega
  obtain ⟨G, hG_good, hG_disj, _⟩ :=
    exists_disjoint_repair_partition_of_isOptimalAllSymbolLocalCode hr1 hδ2 hopt hn hk hu2 hm
  obtain ⟨U, hd_min, hU_compl, hU_dim⟩ :=
    exists_dual_complement_for_disjoint_groups hr1 hδ2 hopt hn hk hu2 (by omega) hG_good hG_disj
  let K := blockSubcode C G
  let πU := dualEvalMap U
  have hindep := piU_indep_of_card_le hδ2 hG_good hG_disj hd_min U hU_compl
  have hm_sub : m - u - 1 ≤ m := by omega
  obtain ⟨Q, _, hQ_card⟩ := Finset.exists_subset_card_eq (by simp [hm_sub] :
    m - u - 1 ≤ (Finset.univ : Finset (Fin m)).card)
  let R : Finset (Fin m) := Finset.univ \ Q
  have hR_card : R.card = u + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin,
      hQ_card]
    omega
  let W : Fin m → Submodule F (Module.Dual F U) := fun t ↦ (K t).map πU
  let WQ : Submodule F (Module.Dual F U) := Q.sup W
  have hK_dim : ∀ t : Fin m, Module.finrank F (K t) = 2 * s := fun t ↦
    (finrank_sub_block_subcode (by omega : 1 ≤ δ) (hG_good t).1 (hG_good t).2.1 (hG_good t).2.2
      (Finset.empty_subset _) rfl (Nat.zero_le _)).1
  have hWQ_dim : Module.finrank F WQ = (m - u - 1) * (2 * s) := by
    rw [← hQ_card]
    exact finrank_sup_map_dualEvalMap hK_dim hindep (by omega)
  let V := Module.Dual F U ⧸ WQ
  let qQ : Module.Dual F U →ₗ[F] V := WQ.mkQ
  have hV_dim : Module.finrank F V = 2 * s := by
    have hq := Submodule.finrank_quotient_add_finrank WQ
    have hdual_dim : Module.finrank F (Module.Dual F U) = (m - u) * (2 * s) := by
      rw [Module.finrank_eq_card_basis (Module.finBasis F U).dualBasis, Fintype.card_fin, hU_dim]
    rw [hWQ_dim, hdual_dim] at hq
    have h1 : (m - u) * (2 * s) = (m - u - 1) * (2 * s) + 2 * s := by
      calc
        (m - u) * (2 * s) = (m - u - 1 + 1) * (2 * s) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (m - u - 1) * (2 * s) + 2 * s := by ring
    linarith
  let N : ℕ := (2 * s + δ - 1) / s
  have hNs : N * s ≤ 2 * s + δ - 1 := Nat.div_mul_le_self _ s
  have hdisj_chunks : ∀ (t : Fin m), ∃ Cchunk : Fin N → Finset ι,
      (∀ ℓ : Fin N, Cchunk ℓ ⊆ G t ∧ (Cchunk ℓ).card = s) ∧
      (Set.univ : Set (Fin N)).PairwiseDisjoint Cchunk := by
    intro t
    have hle : N * s ≤ (G t).card := by rw [(hG_good t).1]; exact hNs
    obtain ⟨Usub, hUsub_G, hUsub_card⟩ := Finset.exists_subset_card_eq hle
    let eU : Fin N × Fin s ≃ Usub :=
      Fintype.equivOfCardEq (by simp [hUsub_card])
    refine ⟨fun ℓ ↦ (Finset.univ : Finset (Fin s)).map
      ⟨fun a ↦ (eU (ℓ, a)).val, fun a b h ↦ by
        have hp : (ℓ, a) = (ℓ, b) := (Equiv.injective eU) (Subtype.ext h)
        exact (Prod.ext_iff.mp hp).2⟩,
      fun ℓ ↦ ⟨fun i hi ↦ ?_, by simp⟩, fun ℓ₁ _ ℓ₂ _ hne ↦ ?_⟩
    · rcases Finset.mem_map.mp hi with ⟨a, _, rfl⟩
      exact hUsub_G (eU (ℓ, a)).property
    · dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases Finset.mem_map.mp hi₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_map.mp hi₂ with ⟨a₂, _, h12⟩
      have hpair : (ℓ₁, a₁) = (ℓ₂, a₂) := (Equiv.injective eU) (Subtype.ext h12.symm)
      exact hne (Prod.ext_iff.mp hpair).1
  choose Cchunk hCchunk_sub hCchunk_disj using hdisj_chunks
  let Ksub : Fin m → Fin N → Submodule F (ι → F) := fun t ℓ ↦
    vanishingSubcode (K t) (Cchunk t ℓ)
  let Ssub : Fin m → Fin N → Submodule F V := fun t ℓ ↦ ((Ksub t ℓ).map πU).map qQ
  have hSsub_dim : ∀ (t : Fin m) (ℓ : Fin N), t ∈ R → Module.finrank F (Ssub t ℓ) = s := by
    intro t ℓ htR
    have htQ : t ∉ Q := (Finset.mem_sdiff.mp htR).2
    have hKsub_dim : Module.finrank F (Ksub t ℓ) = s := by
      have h := (finrank_sub_block_subcode (by omega : 1 ≤ δ) (hG_good t).1 (hG_good t).2.1
        (hG_good t).2.2 (hCchunk_sub t ℓ).1 (hCchunk_sub t ℓ).2 (by omega)).2
      have h2s : 2 * s - s = s := by omega
      rwa [h2s] at h
    have hinj_qπ : Function.Injective ((qQ.comp πU).comp (Ksub t ℓ).subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz_ker
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hzK : z.val ∈ K t := z.property.1
      have hmem_WQ : πU z.val ∈ WQ :=
        (Submodule.Quotient.mk_eq_zero WQ).mp (LinearMap.mem_ker.mp hz_ker)
      have hQT_card : (insert t Q).card ≤ m - u := by
        rw [Finset.card_insert_of_notMem htQ, hQ_card]
        omega
      rcases exists_piU_sum_eq_of_mem_sup K πU Q hmem_WQ with ⟨y, hyK, hysum⟩
      let y' : Fin m → (ι → F) := fun t' ↦ if t' = t then z.val else -y t'
      have hy'K : ∀ t' ∈ insert t Q, y' t' ∈ K t' := by
        intro t' ht'
        rcases Finset.mem_insert.mp ht' with rfl | ht'
        · simp [y', hzK]
        · have htt : t' ≠ t := fun hEq ↦ htQ (hEq ▸ ht')
          simp [y', htt, (K t').neg_mem (hyK t' ht')]
      have hy'sum : ∑ t' ∈ insert t Q, πU (y' t') = 0 := by
        rw [Finset.sum_insert htQ]
        have hrest : ∑ t' ∈ Q, πU (y' t') = -∑ t' ∈ Q, πU (y t') := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t' ht' ↦ ?_
          have htt : t' ≠ t := fun hEq ↦ htQ (hEq ▸ ht')
          simp [y', htt]
        simp [y', hrest, hysum]
      simpa [y'] using hindep (insert t Q) hQT_card y' hy'K hy'sum t (Finset.mem_insert_self t Q)
    have hS_eq : Ssub t ℓ = LinearMap.range ((qQ.comp πU).comp (Ksub t ℓ).subtype) := by
      ext v
      simp [Ssub]
    rw [hS_eq, LinearMap.finrank_range_of_inj hinj_qπ, hKsub_dim]
  have hSsub_disj : ∀ (t₁ : Fin m) (ℓ₁ : Fin N) (t₂ : Fin m) (ℓ₂ : Fin N),
      t₁ ∈ R → t₂ ∈ R → (t₁, ℓ₁) ≠ (t₂, ℓ₂) → Disjoint (Ssub t₁ ℓ₁) (Ssub t₂ ℓ₂) := by
    intro t₁ ℓ₁ t₂ ℓ₂ ht₁R ht₂R hne
    rw [Submodule.disjoint_def]
    rintro v ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hvw⟩
    have hdiff_WQ : πU (z₁ - z₂) ∈ WQ := by
      rw [← Submodule.Quotient.mk_eq_zero WQ, ← Submodule.mkQ_apply,
        map_sub, map_sub, sub_eq_zero]
      exact hvw.symm
    rcases exists_piU_sum_eq_of_mem_sup K πU Q hdiff_WQ with ⟨y, hyK, hysum⟩
    let ztot : ι → F := z₁ - z₂ - ∑ t ∈ Q, y t
    have hztot_span : ztot ∈ Submodule.span F (⋃ t : Fin m, (K t : Set (ι → F))) :=
      Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨t₁, hz₁.1⟩))
          (Submodule.subset_span (Set.mem_iUnion.mpr ⟨t₂, hz₂.1⟩)))
        (Submodule.sum_mem _ fun t ht ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, hyK t ht⟩))
    have hztot_mem : ztot ∈ C := by
      rw [← Submodule.euclideanDual_euclideanDual C, Submodule.mem_euclideanDual]
      intro w hw
      rw [← hU_compl] at hw
      obtain ⟨v₀, hv₀, u₀, hu₀, rfl⟩ := Submodule.mem_sup.mp hw
      have hdot_u : u₀ ⬝ᵥ ztot = 0 := by
        have h0 := DFunLike.congr_fun hysum ⟨u₀, hu₀⟩
        have h1 : πU (z₁ - z₂) ⟨u₀, hu₀⟩ = (z₁ - z₂) ⬝ᵥ u₀ := rfl
        have h2 : (∑ t ∈ Q, πU (y t)) ⟨u₀, hu₀⟩ = (∑ t ∈ Q, y t) ⬝ᵥ u₀ := by
          simp [πU, dualEvalMap, sum_dotProduct]
        have h3 : u₀ ⬝ᵥ ztot = (z₁ - z₂) ⬝ᵥ u₀ - (∑ t ∈ Q, y t) ⬝ᵥ u₀ := by
          rw [dotProduct_comm]
          simp [ztot, sub_dotProduct]
        rw [h3, ← h1, ← h2, h0, sub_self]
      have hdot_v : v₀ ⬝ᵥ ztot = 0 :=
        dotProduct_eq_zero_of_mem_localParitySup hG_disj hztot_span hv₀
      rw [add_dotProduct, hdot_v, hdot_u, add_zero]
    have ht₁Q : t₁ ∉ Q := (Finset.mem_sdiff.mp ht₁R).2
    have ht₂Q : t₂ ∉ Q := (Finset.mem_sdiff.mp ht₂R).2
    by_cases ht12 : t₁ = t₂
    · subst ht12
      have hℓ12 : ℓ₁ ≠ ℓ₂ := fun hEq ↦ hne (Prod.ext rfl hEq)
      have hztot_supp : wordSupport ztot ⊆ G t₁ ∪ Q.biUnion G := by
        intro i hi
        have hzi : ztot i ≠ 0 := mem_wordSupport.mp hi
        simp only [ztot, Pi.sub_apply, Finset.sum_apply] at hzi
        by_cases hiG : i ∈ G t₁
        · exact Finset.mem_union_left _ hiG
        · have hz10 : z₁ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hiG
          have hz20 : z₂ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i hiG
          rw [hz10, hz20, sub_zero, zero_sub, neg_ne_zero] at hzi
          obtain ⟨t, htQ, hyti⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzi
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htQ, ?_⟩)
          by_contra hiGt
          exact hyti (((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i hiGt)
      have hztot_wt : hammingNorm ztot ≤ (m - u) * (2 * s + δ - 1) := by
        rw [← card_wordSupport]
        refine (Finset.card_le_card hztot_supp).trans ((Finset.card_union_le _ _).trans ?_)
        have hQ_wt : (Q.biUnion G).card ≤ (m - u - 1) * (2 * s + δ - 1) := by
          refine Finset.card_biUnion_le.trans ?_
          calc
            ∑ t ∈ Q, (G t).card ≤ ∑ _t ∈ Q, (2 * s + δ - 1) :=
              Finset.sum_le_sum fun t _ ↦ (hG_good t).1.le
            _ = (m - u - 1) * (2 * s + δ - 1) := by simp [hQ_card]
        have hGt1 : (G t₁).card = 2 * s + δ - 1 := (hG_good t₁).1
        have hmul :
            (2 * s + δ - 1) + (m - u - 1) * (2 * s + δ - 1) = (m - u) * (2 * s + δ - 1) := by
          calc
            (2 * s + δ - 1) + (m - u - 1) * (2 * s + δ - 1) =
                (m - u - 1 + 1) * (2 * s + δ - 1) := by ring
            _ = (m - u) * (2 * s + δ - 1) := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have hztot_zero : ztot = 0 := by
        by_contra hne0
        have hmin := Set.hammingMinDist_le_hammingNorm C.zero_mem hztot_mem hne0
        omega
      have hz12 : z₁ = z₂ := by
        ext i
        by_cases hi : i ∈ G t₁
        · have h0 := congrFun hztot_zero i
          simp only [ztot, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at h0
          have hsumQ0 : ∑ t ∈ Q, y t i = 0 := by
            refine Finset.sum_eq_zero fun t htQ ↦ ?_
            have htt₁ : t ≠ t₁ := fun hEq ↦ ht₁Q (hEq ▸ htQ)
            have hi' : i ∉ G t := Finset.disjoint_left.mp
              (hG_disj (Set.mem_univ t₁) (Set.mem_univ t) htt₁.symm) hi
            exact ((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i hi'
          rw [hsumQ0, sub_zero, sub_eq_zero] at h0
          exact h0
        · rw [((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hi,
            ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i hi]
      have hz₁_zero : z₁ = 0 := by
        rcases hz₁.1 with ⟨y₁, hy₁P, rfl⟩
        have hy₁_zero : y₁ = 0 := by
          by_contra hy₁_ne
          have hy₁_on : ∀ j : ↥(G t₁ : Set ι), j.val ∈ Cchunk t₁ ℓ₁ ∪ Cchunk t₁ ℓ₂ → y₁ j = 0 := by
            rintro ⟨jval, hjmem⟩ hj
            rcases Finset.mem_union.mp hj with hj1 | hj2
            · have h1 := hz₁.2 jval hj1
              rwa [extendZero_apply_of_mem y₁ hjmem] at h1
            · have h2 := hz₂.2 jval hj2
              rw [← hz12, extendZero_apply_of_mem y₁ hjmem] at h2
              exact h2
          have hy₁_supp : wordSupport y₁ ⊆ Finset.univ.filter fun j : ↥(G t₁ : Set ι) ↦
              j.val ∉ Cchunk t₁ ℓ₁ ∪ Cchunk t₁ ℓ₂ := by
            intro j hj
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, fun hmem ↦ (mem_wordSupport.mp hj) (hy₁_on j hmem)⟩
          have hy₁_norm : hammingNorm y₁ ≤ δ - 1 := by
            rw [← card_wordSupport]
            refine (Finset.card_le_card hy₁_supp).trans ?_
            have hdisj_c := hCchunk_disj t₁ (Set.mem_univ ℓ₁) (Set.mem_univ ℓ₂) hℓ12
            have hsub_c : Cchunk t₁ ℓ₁ ∪ Cchunk t₁ ℓ₂ ⊆ G t₁ :=
              Finset.union_subset (hCchunk_sub t₁ ℓ₁).1 (hCchunk_sub t₁ ℓ₂).1
            have hcard_c : (Cchunk t₁ ℓ₁ ∪ Cchunk t₁ ℓ₂).card = 2 * s := by
              rw [Finset.card_union_of_disjoint hdisj_c, (hCchunk_sub t₁ ℓ₁).2,
                (hCchunk_sub t₁ ℓ₂).2]
              ring
            have hbij : (Finset.univ.filter fun j : ↥(G t₁ : Set ι) ↦
                j.val ∉ Cchunk t₁ ℓ₁ ∪ Cchunk t₁ ℓ₂).card =
                (G t₁ \ (Cchunk t₁ ℓ₁ ∪ Cchunk t₁ ℓ₂)).card := by
              refine Finset.card_bij (fun j _ ↦ j.val)
                (fun j hj ↦ Finset.mem_sdiff.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun i hi ↦ ⟨⟨i, (Finset.mem_sdiff.mp hi).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩, rfl⟩)
            rw [hbij, Finset.card_sdiff_of_subset hsub_c, (hG_good t₁).1, hcard_c]
            omega
          have hmin := Set.hammingMinDist_le_hammingNorm
            (puncture C (G t₁ : Set ι)).zero_mem hy₁P hy₁_ne
          have hdist1 := (hG_good t₁).2.1
          omega
        simp [hy₁_zero]
      simp [hz₁_zero]
    · have hztot_supp : wordSupport ztot ⊆
          (G t₁ \ Cchunk t₁ ℓ₁) ∪ (G t₂ \ Cchunk t₂ ℓ₂) ∪ Q.biUnion G := by
        intro i hi
        have hzi : ztot i ≠ 0 := mem_wordSupport.mp hi
        simp only [ztot, Pi.sub_apply, Finset.sum_apply] at hzi
        by_cases hi1 : i ∈ G t₁
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi1, ?_⟩))
          intro hic
          have hz10 : z₁ i = 0 := hz₁.2 i hic
          have hz20 : z₂ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i
            (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t₂) ht12) hi1)
          have hsumQ0 : ∑ t ∈ Q, y t i = 0 := Finset.sum_eq_zero fun t htQ ↦
            ((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i
              (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t)
                (fun hEq ↦ ht₁Q (hEq ▸ htQ))) hi1)
          rw [hz10, hz20, hsumQ0, sub_zero, sub_zero] at hzi
          exact hzi rfl
        · by_cases hi2 : i ∈ G t₂
          · refine Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi2, ?_⟩))
            intro hic
            have hz10 : z₁ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hi1
            have hz20 : z₂ i = 0 := hz₂.2 i hic
            have hsumQ0 : ∑ t ∈ Q, y t i = 0 := Finset.sum_eq_zero fun t htQ ↦
              ((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i
                (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₂) (Set.mem_univ t)
                  (fun hEq ↦ ht₂Q (hEq ▸ htQ))) hi2)
            rw [hz10, hz20, hsumQ0, sub_zero, sub_zero] at hzi
            exact hzi rfl
          · have hz10 : z₁ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hi1
            have hz20 : z₂ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i hi2
            rw [hz10, hz20, sub_zero, zero_sub, neg_ne_zero] at hzi
            obtain ⟨t, htQ, hyti⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzi
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htQ, ?_⟩)
            by_contra hiGt
            exact hyti (((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i hiGt)
      have hztot_wt : hammingNorm ztot ≤ (m - u) * (2 * s + δ - 1) + (δ - 1) := by
        rw [← card_wordSupport]
        refine (Finset.card_le_card hztot_supp).trans ((Finset.card_union_le _ _).trans ?_)
        have h12_wt : ((G t₁ \ Cchunk t₁ ℓ₁) ∪ (G t₂ \ Cchunk t₂ ℓ₂)).card ≤
            2 * s + 2 * δ - 2 := by
          refine (Finset.card_union_le _ _).trans ?_
          rw [Finset.card_sdiff_of_subset (hCchunk_sub t₁ ℓ₁).1,
            Finset.card_sdiff_of_subset (hCchunk_sub t₂ ℓ₂).1,
            (hG_good t₁).1, (hG_good t₂).1, (hCchunk_sub t₁ ℓ₁).2, (hCchunk_sub t₂ ℓ₂).2]
          omega
        have hQ_wt : (Q.biUnion G).card ≤ (m - u - 1) * (2 * s + δ - 1) := by
          refine Finset.card_biUnion_le.trans ?_
          calc
            ∑ t ∈ Q, (G t).card ≤ ∑ _t ∈ Q, (2 * s + δ - 1) :=
              Finset.sum_le_sum fun t _ ↦ (hG_good t).1.le
            _ = (m - u - 1) * (2 * s + δ - 1) := by simp [hQ_card]
        have hmul : (m - u) * (2 * s + δ - 1) =
            (2 * s + δ - 1) + (m - u - 1) * (2 * s + δ - 1) := by
          calc
            (m - u) * (2 * s + δ - 1) = (m - u - 1 + 1) * (2 * s + δ - 1) := by
              rw [Nat.sub_add_cancel (by omega)]
            _ = (2 * s + δ - 1) + (m - u - 1) * (2 * s + δ - 1) := by ring
        omega
      have hztot_zero : ztot = 0 := by
        by_contra hne0
        have hmin := Set.hammingMinDist_le_hammingNorm C.zero_mem hztot_mem hne0
        omega
      have hz₁_zero : z₁ = 0 := by
        ext i
        by_cases hi : i ∈ G t₁
        · have h0 := congrFun hztot_zero i
          simp only [ztot, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at h0
          have hz20 : z₂ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i
            (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t₂) ht12) hi)
          have hsumQ0 : ∑ t ∈ Q, y t i = 0 := Finset.sum_eq_zero fun t htQ ↦
            ((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i
              (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t)
                (fun hEq ↦ ht₁Q (hEq ▸ htQ))) hi)
          rw [hz20, hsumQ0, sub_zero, sub_zero] at h0
          exact h0
        · exact ((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hi
      simp [hz₁_zero]
  let idxFin : Finset (Fin m × Fin N) := R ×ˢ Finset.univ
  have hinj_Ssub :
      Set.InjOn (fun p : Fin m × Fin N ↦ Ssub p.1 p.2) (idxFin : Set (Fin m × Fin N)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only at hEq
    by_contra hne
    have hdisj := hSsub_disj p₁.1 p₁.2 p₂.1 p₂.2
      (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1 hne
    have hbot : Ssub p₁.1 p₁.2 = ⊥ := disjoint_self.mp (hEq ▸ hdisj)
    have hdim1 := hSsub_dim p₁.1 p₁.2 (Finset.mem_product.mp hp₁).1
    have hnt : Nontrivial (Ssub p₁.1 p₁.2) :=
      Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank F (Ssub p₁.1 p₁.2))
    obtain ⟨w, hw0⟩ := exists_ne (0 : Ssub p₁.1 p₁.2)
    exact hw0 (Subtype.ext ((Submodule.eq_bot_iff _).mp hbot w.val w.property))
  let 𝒮 : Set (Submodule F V) :=
    (fun p : Fin m × Fin N ↦ Ssub p.1 p.2) '' (idxFin : Set (Fin m × Fin N))
  have h𝒮_ps : Projectivization.IsPartialSpread s 𝒮 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨t, ℓ⟩, hp, rfl⟩
      exact hSsub_dim t ℓ (Finset.mem_product.mp hp).1
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
      have hp12 : p₁ ≠ p₂ := fun hEq ↦ hne (congrArg (fun p : Fin m × Fin N ↦ Ssub p.1 p.2) hEq)
      exact hSsub_disj p₁.1 p₁.2 p₂.1 p₂.2
        (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1 hp12
  have h𝒮_card : 𝒮.ncard = (u + 1) * N := by
    have himg : 𝒮 = ((idxFin.image fun p : Fin m × Fin N ↦ Ssub p.1 p.2 :
        Finset (Submodule F V)) : Set (Submodule F V)) := by
      ext x; simp [𝒮]
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj_Ssub,
      Finset.card_product, hR_card, Finset.card_univ, Fintype.card_fin]
  have hle_qs : (u + 1) * N - 1 ≤ Fintype.card F ^ s :=
    le_pow_of_partialSpread_ncard_mul_le hs1 hV_dim h𝒮_ps h𝒮_card
  set q : ℕ := Fintype.card F
  rw [smallestPrimePowerAbove_le_iff (isPrimePow_card_finiteField F)]
  have hN_eq : ⌊((2 * (2 * s) + 2 * δ - 2 : ℕ) : ℝ) / ((2 * s : ℕ) : ℝ)⌋ = (N : ℤ) := by
    rw [Int.floor_eq_iff]
    have hsR : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by positivity
    have h1 : N * (2 * s) ≤ 2 * (2 * s) + 2 * δ - 2 := by
      calc
        N * (2 * s) = 2 * (N * s) := by ring
        _ ≤ 2 * (2 * s + δ - 1) := Nat.mul_le_mul_left 2 hNs
        _ = 2 * (2 * s) + 2 * δ - 2 := by omega
    have h2 : 2 * (2 * s) + 2 * δ - 2 < (N + 1) * (2 * s) := by
      have hlt := Nat.lt_mul_div_succ (2 * s + δ - 1) hs1
      have hN_def : N = (2 * s + δ - 1) / s := rfl
      rw [mul_comm s, ← hN_def] at hlt
      calc
        2 * (2 * s) + 2 * δ - 2 = 2 * (2 * s + δ - 1) := by omega
        _ < 2 * ((N + 1) * s) := Nat.mul_lt_mul_of_pos_left hlt two_pos
        _ = (N + 1) * (2 * s) := by ring
    exact ⟨(le_div_iff₀ hsR).mpr (by exact_mod_cast h1),
      (div_lt_iff₀ hsR).mpr (by exact_mod_cast h2)⟩
  have hku_eq : (Module.finrank F C : ℝ) / ((2 * s : ℕ) : ℝ) = (u : ℝ) := by
    rw [hk]
    push_cast
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [hku_eq, hN_eq]
  have hN_pos : 1 ≤ N := Nat.div_pos (by omega) hs1
  have hbase_nat : 1 ≤ (u + 1) * N := Nat.mul_pos (by omega) hN_pos
  have hbase_eq : ((u : ℝ) + 1) * ((N : ℤ) : ℝ) - 1 = (((u + 1) * N - 1 : ℕ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub hbase_nat]
    push_cast
    ring
  rw [hbase_eq]
  have h2s_eq : (2 : ℝ) / ((2 * s : ℕ) : ℝ) = 1 / (s : ℝ) := by
    push_cast
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [h2s_eq]
  have hle_real : (((u + 1) * N - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ (s : ℝ) := by
    exact_mod_cast hle_qs
  calc
    ((((u + 1) * N - 1 : ℕ) : ℝ)) ^ (1 / (s : ℝ)) ≤ ((q : ℝ) ^ (s : ℝ)) ^ (1 / (s : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hle_real (by positivity)
    _ = (q : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg q)]
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hs_ne]

/-- **Cai–Schwartz minimal field-size bound (odd `r`)**: if `C : LinearCode F ι` is an optimal
`(r, δ)_a` all-symbol local code over a finite field `F` of cardinality `q` with `1 ≤ r`, `2 ≤ δ`,
`¬ 2 ∣ r`, `Fintype.card ι = m * (r + δ - 1)`, `Module.finrank F C = u * r`, `2 ≤ u`, and
`u + 2 ≤ m`, then
`smallestPrimePowerAbove ((k / r) ^ (2 / (r + 1))) ≤ q`. -/
theorem cai_schwartz_field_size_bound_odd [Fintype F] {C : LinearCode F ι} {r δ m u : ℕ}
    (hr1 : 1 ≤ r) (hδ2 : 2 ≤ δ) (hr_odd : ¬ 2 ∣ r)
    (hopt : IsOptimalAllSymbolLocalCode C r δ)
    (hn : Fintype.card ι = m * (r + δ - 1))
    (hk : Module.finrank F C = u * r)
    (hu2 : 2 ≤ u) (hm : u + 2 ≤ m) :
    smallestPrimePowerAbove
      (((Module.finrank F C : ℝ) / (r : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) + 1))) ≤
      Fintype.card F := by
  classical
  have hr_mod : r % 2 = 1 :=
    Nat.mod_two_ne_zero.mp (fun hmod ↦ hr_odd (Nat.dvd_of_mod_eq_zero hmod))
  set s : ℕ := (r + 1) / 2
  have hs1 : 1 ≤ s := by omega
  have hr_eq : r = 2 * s - 1 := by omega
  have hr1_eq : r + 1 = 2 * s := by omega
  obtain ⟨G, hG_good, hG_disj, _⟩ :=
    exists_disjoint_repair_partition_of_isOptimalAllSymbolLocalCode hr1 hδ2 hopt hn hk hu2
      (by omega)
  obtain ⟨U, hd_min, hU_compl, hU_dim⟩ :=
    exists_dual_complement_for_disjoint_groups hr1 hδ2 hopt hn hk hu2 (by omega) hG_good hG_disj
  let K := blockSubcode C G
  let πU := dualEvalMap U
  have hindep := piU_indep_of_card_le hδ2 hG_good hG_disj hd_min U hU_compl
  obtain ⟨Q, _, hQ_card⟩ := Finset.exists_subset_card_eq (by simp; omega :
    m - u - 2 ≤ (Finset.univ : Finset (Fin m)).card)
  have hQc_pos : 0 < (Finset.univ \ Q).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin,
      hQ_card]
    omega
  obtain ⟨t₀, ht₀_mem⟩ := Finset.card_pos.mp hQc_pos
  have ht₀Q : t₀ ∉ Q := (Finset.mem_sdiff.mp ht₀_mem).2
  let R : Finset (Fin m) := (Finset.univ \ Q).erase t₀
  have hR_card : R.card = u + 1 := by
    rw [Finset.card_erase_of_mem ht₀_mem, Finset.card_sdiff_of_subset (Finset.subset_univ Q),
      Finset.card_univ, Fintype.card_fin, hQ_card]
    omega
  obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq (by rw [(hG_good t₀).1]; omega :
    1 ≤ (G t₀).card)
  let K₀ : Submodule F (ι → F) := vanishingSubcode (K t₀) C₀
  have hK₀_dim : Module.finrank F K₀ = r - 1 :=
    (finrank_sub_block_subcode (by omega) (hG_good t₀).1 (hG_good t₀).2.1 (hG_good t₀).2.2
      hC₀_sub hC₀_card hr1).2
  let W : Fin m → Submodule F (Module.Dual F U) := fun t ↦ (K t).map πU
  have hK_dim : ∀ t : Fin m, Module.finrank F (K t) = r := fun t ↦
    (finrank_sub_block_subcode (by omega) (hG_good t).1 (hG_good t).2.1 (hG_good t).2.2
      (Finset.empty_subset _) rfl (Nat.zero_le _)).1
  let W0 : Submodule F (Module.Dual F U) := K₀.map πU
  have hW0_dim : Module.finrank F W0 = r - 1 := by
    have hinj0 : Function.Injective (πU.comp K₀.subtype) := by
      have hinj_t₀ := inj_dualEvalMap_blockSubcode hindep (by simp; omega)
        (Finset.mem_singleton_self t₀)
      intro a b hab
      exact Subtype.ext
        (congrArg (Subtype.val : ↥(K t₀) → (ι → F))
          (@hinj_t₀ ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩ hab))
    have hW0_eq : W0 = LinearMap.range (πU.comp K₀.subtype) := by
      ext v; simp [W0]
    rw [hW0_eq, LinearMap.finrank_range_of_inj hinj0, hK₀_dim]
  let M : Submodule F (Module.Dual F U) := (Q.sup W) ⊔ W0
  have hM_dim : Module.finrank F M = (m - u - 2) * r + (r - 1) := by
    have hW0_le : W0 ≤ W t₀ := Submodule.map_mono (fun z hz ↦ hz.1)
    have hdisj_Q_t₀ : Disjoint (W t₀) (Q.sup W) :=
      disjoint_map_dualEvalMap_sup hindep
        (by rw [Finset.card_insert_of_notMem ht₀Q, hQ_card]; omega) ht₀Q
    have hdisj_Q_W0 : Disjoint (Q.sup W) W0 :=
      Disjoint.mono_right hW0_le hdisj_Q_t₀.symm
    have hsi := Submodule.finrank_sup_add_finrank_inf_eq
      ((Q.sup W : Submodule F (Module.Dual F U))) W0
    rw [finrank_sup_map_dualEvalMap hK_dim hindep (by omega), hQ_card, hW0_dim,
      disjoint_iff.mp hdisj_Q_W0, finrank_bot, add_zero] at hsi
    exact hsi
  let V' := Module.Dual F U ⧸ M
  let qM : Module.Dual F U →ₗ[F] V' := M.mkQ
  have hV'_dim : Module.finrank F V' = 2 * s := by
    have hq := Submodule.finrank_quotient_add_finrank M
    have hdual_dim : Module.finrank F (Module.Dual F U) = (m - u) * r := by
      rw [Module.finrank_eq_card_basis (Module.finBasis F U).dualBasis, Fintype.card_fin, hU_dim]
    rw [hM_dim, hdual_dim] at hq
    have hmul : (m - u) * r = (m - u - 2) * r + (r - 1) + 2 * s := by
      calc
        (m - u) * r = (m - u - 2 + 2) * r := by rw [Nat.sub_add_cancel (by omega)]
        _ = (m - u - 2) * r + r + r := by ring
        _ = (m - u - 2) * r + (r - 1) + (r + 1) := by omega
        _ = (m - u - 2) * r + (r - 1) + 2 * s := by rw [hr1_eq]
    linarith
  have hC_ex : ∀ t : Fin m, ∃ Ct : Finset ι, Ct ⊆ G t ∧ Ct.card = s - 1 := by
    intro t
    refine Finset.exists_subset_card_eq ?_
    rw [(hG_good t).1]
    omega
  choose Ct hCt_sub hCt_card using hC_ex
  let K' : Fin m → Submodule F (ι → F) := fun t ↦ vanishingSubcode (K t) (Ct t)
  let S' : Fin m → Submodule F V' := fun t ↦ ((K' t).map πU).map qM
  have hS'_dim : ∀ t ∈ R, Module.finrank F (S' t) = s := by
    intro t htR
    have htQ : t ∉ Q := (Finset.mem_sdiff.mp (Finset.erase_subset t₀ _ htR)).2
    have htt₀ : t ≠ t₀ := (Finset.mem_erase.mp htR).1
    have hK'_dim : Module.finrank F (K' t) = s := by
      have h := (finrank_sub_block_subcode (by omega) (hG_good t).1 (hG_good t).2.1
        (hG_good t).2.2 (hCt_sub t) (hCt_card t) (by omega)).2
      have hrs : r - (s - 1) = s := by omega
      rwa [hrs] at h
    have hdisj_M : Disjoint M (W t) := by
      have hM_le : M ≤ (insert t₀ Q).sup W := by
        rw [Finset.sup_insert, sup_comm]
        exact sup_le_sup_left (Submodule.map_mono (show K₀ ≤ K t₀ from fun _ hz ↦ hz.1)) (Q.sup W)
      have ht_not : t ∉ insert t₀ Q := by
        simp [htt₀, htQ]
      have hcard_le : (insert t (insert t₀ Q)).card ≤ m - u := by
        rw [Finset.card_insert_of_notMem ht_not, Finset.card_insert_of_notMem ht₀Q, hQ_card]
        omega
      exact Disjoint.mono_left hM_le (disjoint_map_dualEvalMap_sup hindep hcard_le ht_not).symm
    have hinj_qπ : Function.Injective ((qM.comp πU).comp (K' t).subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz_ker
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hmem_M : πU z.val ∈ M :=
          (Submodule.Quotient.mk_eq_zero M).mp (LinearMap.mem_ker.mp hz_ker)
      have hmem_W : πU z.val ∈ W t := ⟨z.val, z.property.1, rfl⟩
      have hpi0 : πU z.val = 0 := Submodule.disjoint_def.mp hdisj_M (πU z.val) hmem_M hmem_W
      have hinj_t := inj_dualEvalMap_blockSubcode hindep (by simp; omega)
        (Finset.mem_singleton_self t)
      exact congrArg (Subtype.val : ↥(K t) → (ι → F))
        (@hinj_t ⟨z.val, z.property.1⟩ 0 (by simpa using hpi0))
    have hS'_eq : S' t = LinearMap.range ((qM.comp πU).comp (K' t).subtype) := by
      ext v; simp [S']
    rw [hS'_eq, LinearMap.finrank_range_of_inj hinj_qπ, hK'_dim]
  have hS'_disj : (R : Set (Fin m)).PairwiseDisjoint S' := by
    intro t₁ ht₁R t₂ ht₂R ht12
    have ht₁Q : t₁ ∉ Q := (Finset.mem_sdiff.mp (Finset.erase_subset t₀ _ ht₁R)).2
    have ht₂Q : t₂ ∉ Q := (Finset.mem_sdiff.mp (Finset.erase_subset t₀ _ ht₂R)).2
    have ht₁t₀ : t₁ ≠ t₀ := (Finset.mem_erase.mp ht₁R).1
    have ht₂t₀ : t₂ ≠ t₀ := (Finset.mem_erase.mp ht₂R).1
    dsimp only [Function.onFun]
    rw [Submodule.disjoint_def]
    rintro v ⟨w₁, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨w₂, ⟨z₂, hz₂, rfl⟩, hvw⟩
    have hdiff_M : πU (z₁ - z₂) ∈ M := by
      rw [← Submodule.Quotient.mk_eq_zero M, ← Submodule.mkQ_apply,
        map_sub, map_sub, sub_eq_zero]
      exact hvw.symm
    obtain ⟨wQ, hwQ, w₀, ⟨z₀, hz₀, rfl⟩, hsplit⟩ := Submodule.mem_sup.mp hdiff_M
    rcases exists_piU_sum_eq_of_mem_sup K πU Q hwQ with ⟨y, hyK, rfl⟩
    let ztot : ι → F := z₁ - z₂ - z₀ - ∑ t ∈ Q, y t
    have hztot_span : ztot ∈ Submodule.span F (⋃ t : Fin m, (K t : Set (ι → F))) :=
      Submodule.sub_mem _
        (Submodule.sub_mem _
          (Submodule.sub_mem _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨t₁, hz₁.1⟩))
            (Submodule.subset_span (Set.mem_iUnion.mpr ⟨t₂, hz₂.1⟩)))
          (Submodule.subset_span (Set.mem_iUnion.mpr ⟨t₀, hz₀.1⟩)))
        (Submodule.sum_mem _ fun t ht ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, hyK t ht⟩))
    have hztot_mem : ztot ∈ C := by
      rw [← Submodule.euclideanDual_euclideanDual C, Submodule.mem_euclideanDual]
      intro w hw
      rw [← hU_compl] at hw
      obtain ⟨v₀, hv₀, u₀, hu₀, rfl⟩ := Submodule.mem_sup.mp hw
      have hdot_u : u₀ ⬝ᵥ ztot = 0 := by
        have h0 : (πU (z₁ - z₂)) ⟨u₀, hu₀⟩ =
            (∑ t ∈ Q, πU (y t)) ⟨u₀, hu₀⟩ + (πU z₀) ⟨u₀, hu₀⟩ :=
          (DFunLike.congr_fun hsplit ⟨u₀, hu₀⟩).symm
        have h1 : πU (z₁ - z₂) ⟨u₀, hu₀⟩ = (z₁ - z₂) ⬝ᵥ u₀ := rfl
        have h2 : (∑ t ∈ Q, πU (y t)) ⟨u₀, hu₀⟩ = (∑ t ∈ Q, y t) ⬝ᵥ u₀ := by
          simp [πU, dualEvalMap, sum_dotProduct]
        have h3 : πU z₀ ⟨u₀, hu₀⟩ = z₀ ⬝ᵥ u₀ := rfl
        have h4 : u₀ ⬝ᵥ ztot = (z₁ - z₂) ⬝ᵥ u₀ - z₀ ⬝ᵥ u₀ - (∑ t ∈ Q, y t) ⬝ᵥ u₀ := by
          rw [dotProduct_comm]
          simp [ztot, sub_dotProduct]
        rw [h4, ← h1, ← h2, ← h3, h0]
        ring
      have hdot_v : v₀ ⬝ᵥ ztot = 0 :=
        dotProduct_eq_zero_of_mem_localParitySup hG_disj hztot_span hv₀
      rw [add_dotProduct, hdot_v, hdot_u, add_zero]
    have hztot_supp : wordSupport ztot ⊆
        ((G t₁ \ Ct t₁) ∪ (G t₂ \ Ct t₂) ∪ (G t₀ \ C₀)) ∪ Q.biUnion G := by
      intro i hi
      have hzi : ztot i ≠ 0 := mem_wordSupport.mp hi
      simp only [ztot, Pi.sub_apply, Finset.sum_apply] at hzi
      by_cases hi1 : i ∈ G t₁
      · refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi1, ?_⟩)))
        intro hic
        have hz10 : z₁ i = 0 := hz₁.2 i hic
        have hz20 : z₂ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i
          (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t₂) ht12) hi1)
        have hz00 : z₀ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₀.1).1 i
          (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t₀) ht₁t₀) hi1)
        have hsumQ0 : ∑ t ∈ Q, y t i = 0 := Finset.sum_eq_zero fun t htQ ↦
          ((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i
            (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t)
              (fun hEq ↦ ht₁Q (hEq ▸ htQ))) hi1)
        rw [hz10, hz20, hz00, hsumQ0, sub_zero, sub_zero, sub_zero] at hzi
        exact hzi rfl
      · by_cases hi2 : i ∈ G t₂
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi2, ?_⟩)))
          intro hic
          have hz10 : z₁ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hi1
          have hz20 : z₂ i = 0 := hz₂.2 i hic
          have hz00 : z₀ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₀.1).1 i
            (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₂) (Set.mem_univ t₀) ht₂t₀) hi2)
          have hsumQ0 : ∑ t ∈ Q, y t i = 0 := Finset.sum_eq_zero fun t htQ ↦
            ((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i
              (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₂) (Set.mem_univ t)
                (fun hEq ↦ ht₂Q (hEq ▸ htQ))) hi2)
          rw [hz10, hz20, hz00, hsumQ0, sub_zero, sub_zero, sub_zero] at hzi
          exact hzi rfl
        · by_cases hi0 : i ∈ G t₀
          · refine Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi0, ?_⟩))
            intro hic
            have hz10 : z₁ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hi1
            have hz20 : z₂ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i hi2
            have hz00 : z₀ i = 0 := hz₀.2 i hic
            have hsumQ0 : ∑ t ∈ Q, y t i = 0 := Finset.sum_eq_zero fun t htQ ↦
              ((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i
                (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₀) (Set.mem_univ t)
                  (fun hEq ↦ ht₀Q (hEq ▸ htQ))) hi0)
            rw [hz10, hz20, hz00, hsumQ0, sub_zero, sub_zero, sub_zero] at hzi
            exact hzi rfl
          · have hz10 : z₁ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hi1
            have hz20 : z₂ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i hi2
            have hz00 : z₀ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₀.1).1 i hi0
            rw [hz10, hz20, hz00, sub_zero, sub_zero, zero_sub, neg_ne_zero] at hzi
            obtain ⟨t, htQ, hyti⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzi
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htQ, ?_⟩)
            by_contra hiGt
            exact hyti (((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i hiGt)
    have hztot_wt : hammingNorm ztot ≤ (m - u) * (r + δ - 1) + (δ - 1) := by
      rw [← card_wordSupport]
      refine (Finset.card_le_card hztot_supp).trans ((Finset.card_union_le _ _).trans ?_)
      have h120_wt : ((G t₁ \ Ct t₁) ∪ (G t₂ \ Ct t₂) ∪ (G t₀ \ C₀)).card ≤
          2 * (r + δ - 1) + (δ - 1) := by
        refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (Finset.card_union_le _ _)
          le_rfl).trans ?_)
        rw [Finset.card_sdiff_of_subset (hCt_sub t₁), Finset.card_sdiff_of_subset (hCt_sub t₂),
          Finset.card_sdiff_of_subset hC₀_sub, (hG_good t₁).1, (hG_good t₂).1, (hG_good t₀).1,
          hCt_card t₁, hCt_card t₂, hC₀_card]
        have hrs : (2 : ℤ) * s = r + 1 := by exact_mod_cast hr1_eq.symm
        zify [(by omega : s - 1 ≤ r + δ - 1), (by omega : 1 ≤ r + δ - 1),
          (by omega : 1 ≤ s), (by omega : 1 ≤ δ), (by omega : 1 ≤ r + δ)]
        linarith
      have hQ_wt : (Q.biUnion G).card ≤ (m - u - 2) * (r + δ - 1) := by
        refine Finset.card_biUnion_le.trans ?_
        calc
          ∑ t ∈ Q, (G t).card ≤ ∑ _t ∈ Q, (r + δ - 1) :=
            Finset.sum_le_sum fun t _ ↦ (hG_good t).1.le
          _ = (m - u - 2) * (r + δ - 1) := by simp [hQ_card]
      have hmul : (m - u) * (r + δ - 1) =
          2 * (r + δ - 1) + (m - u - 2) * (r + δ - 1) := by
        calc
          (m - u) * (r + δ - 1) = (m - u - 2 + 2) * (r + δ - 1) := by
            rw [Nat.sub_add_cancel (by omega)]
          _ = 2 * (r + δ - 1) + (m - u - 2) * (r + δ - 1) := by ring
      omega
    have hztot_zero : ztot = 0 := by
      by_contra hne0
      have hmin := Set.hammingMinDist_le_hammingNorm C.zero_mem hztot_mem hne0
      omega
    have hz₁_zero : z₁ = 0 := by
      ext i
      by_cases hi : i ∈ G t₁
      · have h0 := congrFun hztot_zero i
        simp only [ztot, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at h0
        have hz20 : z₂ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₂.1).1 i
          (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t₂) ht12) hi)
        have hz00 : z₀ i = 0 := ((mem_map_extendZero_puncture_iff).mp hz₀.1).1 i
          (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t₀) ht₁t₀) hi)
        have hsumQ0 : ∑ t ∈ Q, y t i = 0 := Finset.sum_eq_zero fun t htQ ↦
          ((mem_map_extendZero_puncture_iff).mp (hyK t htQ)).1 i
            (Finset.disjoint_left.mp (hG_disj (Set.mem_univ t₁) (Set.mem_univ t)
              (fun hEq ↦ ht₁Q (hEq ▸ htQ))) hi)
        rw [hz20, hz00, hsumQ0, sub_zero, sub_zero, sub_zero] at h0
        exact h0
      · exact ((mem_map_extendZero_puncture_iff).mp hz₁.1).1 i hi
    simp [hz₁_zero]
  have hinj_S' : Set.InjOn S' (R : Set (Fin m)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    by_contra hne
    have hdisj : Disjoint (S' t₁) (S' t₂) := hS'_disj ht₁ ht₂ hne
    have hbot : S' t₁ = ⊥ := disjoint_self.mp (hEq.symm ▸ hdisj)
    have hdim1 := hS'_dim t₁ ht₁
    have hnt : Nontrivial (S' t₁) :=
      Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank F (S' t₁))
    obtain ⟨w, hw0⟩ := exists_ne (0 : S' t₁)
    exact hw0 (Subtype.ext ((Submodule.eq_bot_iff _).mp hbot w.val w.property))
  let 𝒮' : Set (Submodule F V') := S' '' (R : Set (Fin m))
  have h𝒮'_ps : Projectivization.IsPartialSpread s 𝒮' := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hS'_dim t ht
    · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
      exact hS'_disj ht₁ ht₂ (fun hEq ↦ hne (congrArg S' hEq))
  have h𝒮'_card : 𝒮'.ncard = u + 1 := by
    have himg : 𝒮' = ((R.image S' : Finset (Submodule F V')) : Set (Submodule F V')) := by
      ext x; simp [𝒮']
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj_S', hR_card]
  have hle_qs : u ≤ Fintype.card F ^ s := by
    have h := le_pow_of_partialSpread_ncard_mul_le hs1 hV'_dim h𝒮'_ps h𝒮'_card
    omega
  set q : ℕ := Fintype.card F
  rw [smallestPrimePowerAbove_le_iff (isPrimePow_card_finiteField F)]
  have hku_eq : (Module.finrank F C : ℝ) / (r : ℝ) = (u : ℝ) := by
    rw [hk]
    push_cast
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have h2r_eq : (2 : ℝ) / ((r : ℝ) + 1) = 1 / (s : ℝ) := by
    have hr1_real : (r : ℝ) + 1 = 2 * (s : ℝ) := by exact_mod_cast hr1_eq
    rw [hr1_real]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [hku_eq, h2r_eq]
  have hle_real : (u : ℝ) ≤ (q : ℝ) ^ (s : ℝ) := by exact_mod_cast hle_qs
  calc
    (u : ℝ) ^ (1 / (s : ℝ)) ≤ ((q : ℝ) ^ (s : ℝ)) ^ (1 / (s : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg u) hle_real (by positivity)
    _ = (q : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg q)]
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hs_ne]

/-- **Cai–Schwartz minimal field-size bound (combined statement)**: for any optimal `(r, δ)_a`
all-symbol local code `C : LinearCode F ι` over a finite field `F` with `1 ≤ r`, `2 ≤ δ`,
`Fintype.card ι = m * (r + δ - 1)`, `Module.finrank F C = u * r`, and `2 ≤ u`, both the even-`r`
(`m ≥ u + 1`) and odd-`r` (`m ≥ u + 2`) prime-power field-size bounds hold. -/
theorem cai_schwartz_field_size_bound [Fintype F] {C : LinearCode F ι} {r δ m u : ℕ}
    (hr1 : 1 ≤ r) (hδ2 : 2 ≤ δ)
    (hopt : IsOptimalAllSymbolLocalCode C r δ)
    (hn : Fintype.card ι = m * (r + δ - 1))
    (hk : Module.finrank F C = u * r)
    (hu2 : 2 ≤ u) :
    (2 ∣ r → u + 1 ≤ m →
      smallestPrimePowerAbove
        ((((Module.finrank F C : ℝ) / (r : ℝ) + 1) *
          ⌊((2 * r + 2 * δ - 2 : ℕ) : ℝ) / (r : ℝ)⌋ - 1) ^ ((2 : ℝ) / (r : ℝ))) ≤
        Fintype.card F) ∧
    (¬ 2 ∣ r → u + 2 ≤ m →
      smallestPrimePowerAbove
        (((Module.finrank F C : ℝ) / (r : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) + 1))) ≤
        Fintype.card F) :=
  ⟨fun hr_even hm ↦
    cai_schwartz_field_size_bound_even hr1 hδ2 hr_even hopt hn hk hu2 hm,
   fun hr_odd hm ↦
    cai_schwartz_field_size_bound_odd hr1 hδ2 hr_odd hopt hn hk hu2 hm⟩

/-- Specialization of the Cai–Schwartz field-size bound to Singleton-optimal single-erasure LRCs
(`δ = 2`). -/
theorem cai_schwartz_field_size_bound_isOptimalLRC [Fintype F] {C : LinearCode F ι} {r m u : ℕ}
    (hopt : IsOptimalLRC C r)
    (hn : Fintype.card ι = m * (r + 1))
    (hk : Module.finrank F C = u * r)
    (hu2 : 2 ≤ u) :
    (2 ∣ r → u + 1 ≤ m →
      smallestPrimePowerAbove
        ((((Module.finrank F C : ℝ) / (r : ℝ) + 1) *
          ⌊((2 * r + 2 : ℕ) : ℝ) / (r : ℝ)⌋ - 1) ^ ((2 : ℝ) / (r : ℝ))) ≤
        Fintype.card F) ∧
    (¬ 2 ∣ r → u + 2 ≤ m →
      smallestPrimePowerAbove
        (((Module.finrank F C : ℝ) / (r : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) + 1))) ≤
        Fintype.card F) := by
  have hr1 : 1 ≤ r := ((isOptimalLRC_def C r).mp hopt).2.1
  have hopt2 : IsOptimalAllSymbolLocalCode C r 2 :=
    (isOptimalLRC_iff_isOptimalAllSymbolLocalCode C r).mp hopt
  have hmain := cai_schwartz_field_size_bound hr1 (by decide : 2 ≤ 2) hopt2
    (by simpa using hn) hk hu2
  refine ⟨fun he hm ↦ ?_, hmain.2⟩
  simpa [Nat.add_sub_assoc (by decide : 1 ≤ 2)] using hmain.1 he hm

end CaiSchwartzBound

/-! ### 2. Non-Vacuity Witness -/

/-- Intended-domain witness for `cai_schwartz_field_size_bound`: the 2-fold repetition of the
`[4, 2, 3]_3` ternary tetracode (`Fin 4 × Fin 2 → ZMod 3`) is an optimal `(1, 2)_a` code with
`n = 8 = 4 * (1 + 2 - 1)`, `k = 2 = 2 * 1` (`u = 2, m = 4 ≥ u + 2`), `d = 6`, and field size
`q = 3 ≥ 2`, attaining equality in the odd-`r` Cai–Schwartz bound. -/
theorem exists_optimalAllSymbolLocalCode_cai_schwartz_witness :
    ∃ C : LinearCode (ZMod 3) (Fin 4 × Fin 2),
      IsOptimalAllSymbolLocalCode C 1 2 ∧
      Fintype.card (Fin 4 × Fin 2) = 4 * (1 + 2 - 1) ∧
      Module.finrank (ZMod 3) C = 2 * 1 := by
  classical
  let G : Matrix (Fin 2) (Fin 4 × Fin 2) (ZMod 3) :=
    Matrix.of fun r (b, _) ↦
      if r = 0 then (if b = 0 then 0 else 1)
      else (if b = 0 then 1 else if b = 1 then 0 else if b = 2 then 1 else 2)
  let C : LinearCode (ZMod 3) (Fin 4 × Fin 2) := G.generatedBy
  have hG_li : LinearIndependent (ZMod 3) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (c 0 • G.row 0 + c 1 • G.row 1) (0, 0) = 0 := by
      simpa [Fin.sum_univ_two] using congrFun hc (0, 0)
    have h1 : (c 0 • G.row 0 + c 1 • G.row 1) (1, 0) = 0 := by
      simpa [Fin.sum_univ_two] using congrFun hc (1, 0)
    simp [G] at h0 h1
    intro i
    fin_cases i <;> assumption
  have hdim : Module.finrank (ZMod 3) C = 2 := by
    rw [Matrix.finrank_generatedBy, ← Matrix.finrank_span_range_row, finrank_span_eq_card hG_li,
      Fintype.card_fin]
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hall : HasAllSymbolLocality C 1 2 := by
    rw [hasAllSymbolLocality_iff]
    rintro ⟨b, a⟩
    let S : Finset (Fin 4 × Fin 2) := Finset.univ.filter fun p : Fin 4 × Fin 2 ↦ p.1 = b
    have hba : (b, a) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hScard : S.card = 2 := by
      have hbij : S.card = (Finset.univ : Finset (Fin 2)).card := by
        refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext
            ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h)
          (fun x _ ↦ ⟨(b, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hasCoordLocality_iff]
    refine ⟨S, hba, by omega, ?_⟩
    have hpunc_ne : puncture C (S : Set (Fin 4 × Fin 2)) ≠ ⊥ := by
      intro hbot
      let c₀ : Fin 4 × Fin 2 → ZMod 3 := if b = 3 then G.row 0 else G.row 0 + G.row 1
      have hc₀C : c₀ ∈ C := by
        dsimp only [c₀]
        split_ifs
        · exact G.row_mem_generatedBy 0
        · exact C.add_mem (G.row_mem_generatedBy 0) (G.row_mem_generatedBy 1)
      have hmem : (S : Set (Fin 4 × Fin 2)).domRestrict c₀ ∈
          puncture C (S : Set (Fin 4 × Fin 2)) :=
        mem_puncture.mpr ⟨c₀, hc₀C, fun _ ↦ rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem ⟨(b, a), hba⟩
      fin_cases b
      · simp [c₀, G] at h0
      · simp [c₀, G] at h0
      · have h1 : (1 : ZMod 3) + 1 = 0 := by simpa [c₀, G] using h0
        exact absurd h1 (by decide)
      · simp [c₀, G] at h0
    have hconst : ∀ y ∈ puncture C (S : Set (Fin 4 × Fin 2)),
        y ⟨(b, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ =
        y ⟨(b, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ := by
      intro y hy
      rcases mem_puncture.mp hy with ⟨c, hcC, hcy⟩
      obtain ⟨coeff, rfl⟩ := Matrix.mem_generatedBy_iff.mp hcC
      rw [← hcy ⟨(b, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
        ← hcy ⟨(b, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩]
      simp [G, Matrix.vecMul, dotProduct]
    have hpunc_nt : (puncture C (S : Set (Fin 4 × Fin 2)) :
        Set (↥(S : Set (Fin 4 × Fin 2)) → ZMod 3)).Nontrivial := by
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpunc_ne
      exact ⟨0, (puncture C (S : Set (Fin 4 × Fin 2))).zero_mem, y, hy, hy0.symm⟩
    have hpos : 1 ≤ (puncture C (S : Set (Fin 4 × Fin 2)) :
        Set (↥(S : Set (Fin 4 × Fin 2)) → ZMod 3)).hammingMinDist :=
      Set.hammingMinDist_pos_iff.mpr hpunc_nt
    by_contra hlt2
    have hdist1 : (puncture C (S : Set (Fin 4 × Fin 2)) :
        Set (↥(S : Set (Fin 4 × Fin 2)) → ZMod 3)).hammingMinDist = 1 := by omega
    obtain ⟨y, hyP, hy0, hywt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist
        (E := (puncture C (S : Set (Fin 4 × Fin 2))).toAddSubgroup)
        (fun h ↦ hpunc_ne (Submodule.toAddSubgroup_injective h))
    have hywt' : hammingNorm y = (puncture C (S : Set (Fin 4 × Fin 2)) :
        Set (↥(S : Set (Fin 4 × Fin 2)) → ZMod 3)).hammingMinDist := hywt
    rw [hdist1] at hywt'
    have h01 := hconst y hyP
    let j₀ : ↥(S : Set (Fin 4 × Fin 2)) :=
      ⟨(b, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let j₁ : ↥(S : Set (Fin 4 × Fin 2)) :=
      ⟨(b, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hj01 : j₀ ≠ j₁ := fun h ↦ by simp [j₀, j₁] at h
    by_cases hyj₀ : y j₀ = 0
    · have hy_zero : y = 0 := by
        ext ⟨⟨b', a'⟩, hmem⟩
        have hb' : b' = b := (Finset.mem_filter.mp hmem).2
        subst hb'
        fin_cases a'
        · exact hyj₀
        · exact h01.symm.trans hyj₀
      exact hy0 hy_zero
    · have hsub : ({j₀, j₁} : Finset ↥(S : Set (Fin 4 × Fin 2))) ⊆ wordSupport y := by
        intro j hj
        rw [mem_wordSupport]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hyj₀
        · rw [Finset.mem_singleton.mp hj]
          exact h01 ▸ hyj₀
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hj01, card_wordSupport, hywt'] at hcard2
      omega
  have hle_bound := (hammingMinDist_le_localityBound_of_hasInfoLocality hne (by decide : 1 ≤ 1)
    (by decide : 1 ≤ 2) hall.hasInfoLocality).2
  have hge6 : 6 ≤ (C : Set (Fin 4 × Fin 2 → ZMod 3)).hammingMinDist := by
    have hnt : (C : Set (Fin 4 × Fin 2 → ZMod 3)).Nontrivial := by
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨0, C.zero_mem, y, hy, hy0.symm⟩
    rw [Set.le_hammingMinDist_iff hnt]
    intro x hxC y hyC hxy
    have hsubC : x - y ∈ C := C.sub_mem hxC hyC
    have hsub0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hdist_eq : hammingDist x y = hammingNorm (x - y) := by
      simp only [hammingDist, hammingNorm, Pi.sub_apply, sub_ne_zero]
    rw [hdist_eq]
    obtain ⟨coeff, hcoeff⟩ := Matrix.mem_generatedBy_iff.mp hsubC
    have hx0 : coeff ᵥ* G ≠ 0 := hcoeff ▸ hsub0
    rw [← hcoeff]
    set c₀ := coeff 0
    set c₁ := coeff 1
    have hc01 : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx0
      ext ⟨b, a⟩
      simp [c₀, c₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hboth.1, hboth.2]
    have hwt_eq : hammingNorm (coeff ᵥ* G) =
        2 * ((Finset.univ : Finset (Fin 4)).filter fun b : Fin 4 ↦
          (coeff ᵥ* G) (b, 0) ≠ 0).card := by
      have hpair : ∀ b : Fin 4, (coeff ᵥ* G) (b, 1) = (coeff ᵥ* G) (b, 0) := fun b ↦ by
        simp [G, Matrix.vecMul, dotProduct]
      simp only [hammingNorm]
      have hprod : (Finset.univ.filter fun p : Fin 4 × Fin 2 ↦ (coeff ᵥ* G) p ≠ 0) =
          (Finset.univ.filter fun b : Fin 4 ↦ (coeff ᵥ* G) (b, 0) ≠ 0) ×ˢ
            (Finset.univ : Finset (Fin 2)) := by
        ext ⟨b, a⟩
        fin_cases a <;> simp [hpair b]
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    have hblk_ge3 : 3 ≤ ((Finset.univ : Finset (Fin 4)).filter fun b : Fin 4 ↦
        (coeff ᵥ* G) (b, 0) ≠ 0).card := by
      have hsub_compl : ((Finset.univ : Finset (Fin 4)).filter fun b : Fin 4 ↦
          (coeff ᵥ* G) (b, 0) = 0).card ≤ 1 := by
        by_contra hgt1
        obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq (by omega :
          2 ≤ ((Finset.univ : Finset (Fin 4)).filter fun b : Fin 4 ↦
            (coeff ᵥ* G) (b, 0) = 0).card)
        obtain ⟨b₁, b₂, hb12, rfl⟩ := Finset.card_eq_two.mp hS₂_card
        have hz₁ : (coeff ᵥ* G) (b₁, 0) = 0 :=
          (Finset.mem_filter.mp (hS₂_sub (Finset.mem_insert_self b₁ {b₂}))).2
        have hz₂ : (coeff ᵥ* G) (b₂, 0) = 0 :=
          (Finset.mem_filter.mp
            (hS₂_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)))).2
        have hdet : ∀ (x y : ZMod 3) (b₁ b₂ : Fin 4), b₁ ≠ b₂ →
            x * (if b₁ = 0 then 0 else 1) +
              y * (if b₁ = 0 then 1 else if b₁ = 1 then 0 else if b₁ = 2 then 1 else 2) = 0 →
            x * (if b₂ = 0 then 0 else 1) +
              y * (if b₂ = 0 then 1 else if b₂ = 1 then 0 else if b₂ = 2 then 1 else 2) = 0 →
            x = 0 ∧ y = 0 := by decide
        have hxy0 := hdet c₀ c₁ b₁ b₂ hb12
          (by simpa [G, c₀, c₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hz₁)
          (by simpa [G, c₀, c₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hz₂)
        rcases hc01 with h0 | h1
        · exact h0 hxy0.1
        · exact h1 hxy0.2
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (p := fun b : Fin 4 ↦ (coeff ᵥ* G) (b, 0) = 0)
      have hcongr : (Finset.univ.filter fun b : Fin 4 ↦ ¬ ((coeff ᵥ* G) (b, 0) = 0)) =
          (Finset.univ.filter fun b : Fin 4 ↦ (coeff ᵥ* G) (b, 0) ≠ 0) := by
        ext b; simp
      rw [Finset.card_univ, Fintype.card_fin, hcongr] at hpart
      omega
    omega
  have hcard8 : Fintype.card (Fin 4 × Fin 2) = 8 := by simp
  rw [hcard8, hdim, localityBound_eq_nat_div _ _ le_rfl] at hle_bound
  have hdist_eq : (C : Set (Fin 4 × Fin 2 → ZMod 3)).hammingMinDist =
      localityBound (Fintype.card (Fin 4 × Fin 2)) (Module.finrank (ZMod 3) C) 1 2 := by
    rw [hcard8, hdim, localityBound_eq_nat_div _ _ le_rfl]
    omega
  exact ⟨C, (isOptimalAllSymbolLocalCode_iff).mpr ⟨hne, hall, hdist_eq⟩, by simp, by simp [hdim]⟩

end InformationTheory
