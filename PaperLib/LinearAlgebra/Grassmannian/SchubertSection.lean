module

public import PaperLib.LinearAlgebra.Grassmannian.Decomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertDecomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertSectionFibers
public import PaperLib.LinearAlgebra.Grassmannian.SchubertLowerBound
public import PaperLib.LinearAlgebra.Grassmannian.SchubertVariety

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Grassmannian.FiniteCard
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Maximum Hyperplane Sections of Schubert Varieties over Finite Fields

This module proves the sharp upper bound on hyperplane sections of Schubert varieties in the
Plücker-embedded Grassmannian $\mathrm{Gr}_K(\ell, V)$ over a finite field $K$ (Xiang 2008,
Theorem 2; Ghorpade–Singh 2018, Theorem 3.6) together with the characterization of Schubert
decomposable hyperplanes among decomposable sections (Ghorpade–Singh 2018, Theorems 5.3 and 5.5),
all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Schubert decomposable characterization**:
  `Grassmannian.card_not_wedgeAnnihilates_schubertSubvariety_eq_of_isSchubertDecomposableElem`,
  `Grassmannian.isSchubertDecomposableElem_of_card_not_wedgeAnnihilates_eq`,
  `Grassmannian.card_not_wedgeAnnihilates_schubertSubvariety_eq_iff_isSchubertDecomposableElem`.
* **Hyperplane sections and maximum section**: `Grassmannian.maxSchubertHyperplaneSection`,
  `Grassmannian.maxSchubertHyperplaneSection_def`, `Grassmannian.card_schubertHyperplane_le`,
  `Grassmannian.exists_schubertDecomposableHyperplane`,
  `Grassmannian.card_schubertHyperplane_of_isSchubertDecomposableHyperplane`,
  `Grassmannian.isSchubertDecomposableElem_of_card_schubertHyperplane_eq`,
  `Grassmannian.isSchubertDecomposableHyperplane_of_isDecomposable_and_card_eq`,
  `Grassmannian.maxSchubertHyperplaneSection_eq`,
  `Grassmannian.maxSchubertHyperplaneSection_eq_of_basis`.
* **Concrete finite-field witness**:
  `Grassmannian.maxSchubertHyperplaneSection_schubertDivisorIndex24_zmod2`.

## References

* X.-d. Hou, *On the minimum distance of Schubert codes*, Finite Fields Appl. (2008);
  X. Xiang, *On the minimum distance conjecture for Schubert codes*, IEEE Trans. Inform.
  Theory 54 (2008), 486–488.
* S. R. Ghorpade and P. Singh, *Minimum distance and the minimum weight codewords of Schubert
  codes*, Finite Fields Appl. 49 (2018), 1–28.
* Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen, *Towards the characterization of minimum weight
  codewords of Schubert codes*, arXiv:2603.14247 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset LinearAlgebra.Projectivization

namespace Grassmannian

/-! ### 1. Characterization of Schubert Decomposable Elements -/

section DecomposableChar

universe u
variable {K : Type*} [Field K]

private lemma decomposable_case_le_initFlag [Fintype K] {V : Type u} [AddCommGroup V] [Module K V]
    {ℓ' m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin (ℓ' + 1) ↪o Fin m)
    (hℓlt : ℓ' + 1 < m) (hm : 1 ≤ m) (hlast : (α ⟨ℓ', by omega⟩ : ℕ) = m - 1)
    {k : Fin (ℓ' + 1)} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    {z : ⋀[K]^(m - (ℓ' + 1)) V} (hz : exteriorPower.IsDecomposable z)
    (hne : ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L)
    (hWH : exteriorPower.annihilatorSubspace z ≤ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)
    (ih : ∀ {U : Type u} [AddCommGroup U] [Module K U] {r : ℕ}
      (bU : Module.Basis (Fin (m - 1)) K U) (β : Fin r ↪o Fin (m - 1))
      {w : ⋀[K]^(m - 1 - r) U}, exteriorPower.IsDecomposable w →
      (∃ L ∈ schubertSubvariety bU β, ¬ WedgeAnnihilates w L) →
      (Nat.card {L : Grassmannian K r U //
        L ∈ schubertSubvariety bU β ∧ ¬ WedgeAnnihilates w L} =
        Fintype.card K ^ schubertDim β ↔ IsSchubertDecomposableElem bU β w)) :
    Nat.card {L : Grassmannian K (ℓ' + 1) V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
      Fintype.card K ^ schubertDim α ↔ IsSchubertDecomposableElem b α z := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let b' := initFlagBasis b hm
  let αInit := initIndex (Nat.succ_pos ℓ') α hlast
  let W := exteriorPower.annihilatorSubspace z; let WH : Submodule K H := W.comap H.subtype
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have : Finite V := Module.finite_of_finite K; have : Finite H := Module.finite_of_finite K
  have hfinH : Module.finrank K H = m - 1 :=
    (Module.finrank_eq_card_basis b').trans (Fintype.card_fin (m - 1))
  have hmapWH : WH.map H.subtype = W := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hWH]
  have hfinWH : Module.finrank K WH = (m - 1) - ℓ' := by
    have h1 := LinearEquiv.finrank_eq (WH.equivMapOfInjective H.subtype H.injective_subtype)
    rw [hmapWH, exteriorPower.finrank_annihilatorSubspace_of_isDecomposable hz] at h1; omega
  obtain ⟨zH, hzH, hAnn_zH⟩ := exists_decomposable_with_annihilator WH hfinWH
  have hS₂0 : Nat.card {L'' : Grassmannian K (ℓ' + 1) H //
      L'' ∈ schubertSubvariety b' (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max) ∧
      ¬ WedgeAnnihilates z (L''.map H.subtype H.injective_subtype)} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨L'', _, hwa⟩ ↦ by
      have hbot : (L''.map H.subtype H.injective_subtype).submodule ⊓ W = ⊥ :=
        (not_wedgeAnnihilates_iff_inf_eq_bot hz _).mp hwa
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (L''.map H.subtype H.injective_subtype).submodule W
      have hLH : (L''.map H.subtype H.injective_subtype).submodule ≤ H := by
        rintro _ ⟨y, _, rfl⟩; exact y.property
      have hsup : Module.finrank K ↥((L''.map H.subtype H.injective_subtype).submodule ⊔ W) ≤
          m - 1 := hfinH ▸ Submodule.finrank_mono (sup_le hLH hWH)
      rw [hbot, finrank_bot, add_zero, (L''.map H.subtype H.injective_subtype).finrank_submodule,
        exteriorPower.finrank_annihilatorSubspace_of_isDecomposable hz] at hadd; omega⟩)
  have hfib_iff : ∀ (L' : Grassmannian K ℓ' H) (x : H ⧸ L'.submodule),
      ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L' x).val ↔
        ¬ WedgeAnnihilates zH L' := fun L' x ↦ by
    rw [not_wedgeAnnihilates_iff_inf_eq_bot hz, not_wedgeAnnihilates_iff_inf_eq_bot hzH, hAnn_zH]
    let L := (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L' x).val
    have hinf : L.submodule ⊓ W = (L'.submodule ⊓ WH).map H.subtype := by
      rw [Submodule.map_inf H.subtype H.injective_subtype, hmapWH,
        ← (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L' x).property.2, Submodule.map_comap_eq,
        Submodule.range_subtype, inf_comm H, inf_assoc, inf_eq_right.mpr hWH]
    change L.submodule ⊓ W = ⊥ ↔ L'.submodule ⊓ WH = ⊥; rw [hinf]
    exact ⟨fun h ↦ eq_bot_iff.mpr fun v hv ↦ Subtype.ext
      ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_map_of_mem hv)),
      fun h ↦ by rw [h, Submodule.map_bot]⟩
  have hcard_eq : Nat.card {L : Grassmannian K (ℓ' + 1) V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
      Nat.card {L' : Grassmannian K ℓ' H //
        L' ∈ schubertSubvariety b' αInit ∧ ¬ WedgeAnnihilates zH L'} *
      Fintype.card K ^ (m - (ℓ' + 1)) := by
    classical
    cases nonempty_fintype {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit}
    rw [card_split_initFlag b α hlast hk_mem hk_max hm (fun L ↦ ¬ WedgeAnnihilates z L),
      hS₂0, add_zero]
    have hterm : ∀ L' : {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit},
        Nat.card {x : H ⧸ L'.val.submodule //
          ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val} =
          if ¬ WedgeAnnihilates zH L'.val then Fintype.card K ^ (m - (ℓ' + 1)) else 0 := fun L' ↦ by
      by_cases hwa : ¬ WedgeAnnihilates zH L'.val
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hwa hn)]
        have hfinQ : Module.finrank K (H ⧸ L'.val.submodule) = m - (ℓ' + 1) := by
          have := Submodule.finrank_quotient_add_finrank L'.val.submodule
          rw [L'.val.finrank_submodule, hfinH] at this; omega
        let _ : FiniteDimensional K (H ⧸ L'.val.submodule) :=
          Module.Finite.quotient K L'.val.submodule
        have eQ : {x : H ⧸ L'.val.submodule //
            ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val} ≃
            (H ⧸ L'.val.submodule) :=
          ⟨Subtype.val, fun x ↦ ⟨x, (hfib_iff L'.val x).mpr hwa⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Nat.card_congr eQ, natCard_module_eq_pow_finrank (K := K), hfinQ]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hwa)]
        exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ hwa ((hfib_iff L'.val x.val).mp x.property)⟩)
    have hsum_term : (∑ L' : {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit},
        Nat.card {x : H ⧸ L'.val.submodule //
          ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val}) =
        ∑ L' : {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit},
          if ¬ WedgeAnnihilates zH L'.val then Fintype.card K ^ (m - (ℓ' + 1)) else 0 :=
      Finset.sum_congr rfl fun L' _ ↦ hterm L'
    rw [hsum_term, sum_ite_const_eq_mul_card]; congr 1
    exact Nat.card_congr
      ⟨fun x ↦ ⟨x.val.val, x.val.property, x.property⟩,
       fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hneH : ∃ L' ∈ schubertSubvariety b' αInit, ¬ WedgeAnnihilates zH L' := by
    have hpos := natCard_pos_of_exists hne; rw [hcard_eq] at hpos
    obtain ⟨⟨L', hL', hwa'⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_right hpos)).1
    exact ⟨L', hL', hwa'⟩
  have hpow_ne : Fintype.card K ^ (m - (ℓ' + 1)) ≠ 0 := by positivity
  have hdim_init : schubertDim (initIndex (Nat.succ_pos ℓ') α hlast) = schubertDim αInit := rfl
  have hih_init := ih (r := ℓ') b' αInit hzH hneH
  rw [hcard_eq, schubertDim_eq_init_add (Nat.succ_pos ℓ') α hlast, hdim_init, pow_add,
    Nat.mul_left_inj hpow_ne, hih_init]
  have hαInit : ∀ j : Fin ℓ',
      (αInit j : ℕ) = (α ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : ℕ) := fun j ↦
    initIndex_val (Nat.succ_pos ℓ') α hlast j
  simp only [isSchubertDecomposableElem_iff, hz, hzH, true_and]
  rw [hAnn_zH]
  change (∀ i ∈ schubertBlockEnds αInit,
      Module.finrank K ↥(WH ⊓ b'.flag (αInit i).succ) = (αInit i : ℕ) - i.val) ↔
    ∀ i ∈ schubertBlockEnds α,
      Module.finrank K ↥(W ⊓ b.flag (α i).succ) = (α i : ℕ) - i.val
  constructor
  · intro h i hi
    have hik : i ≤ k := hk_max i hi
    have hilt : i.val < ℓ' := by have := (mem_schubertBlockEnds_iff.mp hk_mem).1; omega
    have hfin := finrank_comap_initFlag_inf_eq b α hm hk_mem W hik
      (j := αInit ⟨i.val, hilt⟩) (hαInit ⟨i.val, hilt⟩)
    change Module.finrank K ↥(WH ⊓ b'.flag (αInit ⟨i.val, hilt⟩).succ) =
      Module.finrank K ↥(W ⊓ b.flag (α i).succ) at hfin
    by_cases hi1 : i.val + 1 < ℓ'
    · have hi' : (⟨i.val, hilt⟩ : Fin ℓ') ∈ schubertBlockEnds αInit := by
        refine mem_schubertBlockEnds_iff.mpr ⟨hi1, ?_⟩
        rw [hαInit ⟨i.val, hilt⟩, hαInit ⟨i.val + 1, hi1⟩]
        exact (mem_schubertBlockEnds_iff.mp hi).2
      have h1 := h ⟨i.val, hilt⟩ hi'
      rw [hfin, hαInit ⟨i.val, hilt⟩] at h1
      exact h1
    · have hℓ'_pos : 0 < ℓ' := by omega
      have heq_last : (⟨i.val, hilt⟩ : Fin ℓ') = ⟨ℓ' - 1, Nat.sub_lt hℓ'_pos Nat.one_pos⟩ :=
        Fin.ext (by dsimp; omega)
      have hlast_fin := finrank_annihilatorSubspace_inf_flag_last_of_not_forall_wedgeAnnihilates
        hℓ'_pos b' αInit hzH hneH
      dsimp only at hlast_fin
      rw [hAnn_zH] at hlast_fin
      change Module.finrank K
          ↥(WH ⊓ b'.flag (αInit ⟨ℓ' - 1, Nat.sub_lt hℓ'_pos Nat.one_pos⟩).succ) =
        (αInit ⟨ℓ' - 1, Nat.sub_lt hℓ'_pos Nat.one_pos⟩ : ℕ) - (ℓ' - 1) at hlast_fin
      rw [← heq_last, hfin, hαInit ⟨i.val, hilt⟩] at hlast_fin
      have hi_val : (⟨(⟨i.val, hilt⟩ : Fin ℓ').val, Nat.lt_succ_of_lt hilt⟩ : Fin (ℓ' + 1)) = i :=
        Fin.ext rfl
      have hi_last : ℓ' - 1 = i.val := by omega
      rw [hi_val, hi_last] at hlast_fin
      exact hlast_fin
  · intro h i hi
    rcases mem_schubertBlockEnds_iff.mp hi with ⟨hi1, hgap⟩
    have hi_lt : i.val < ℓ' + 1 := Nat.lt_succ_of_lt i.isLt
    have hi1_lt : i.val + 1 < ℓ' + 1 := Nat.lt_succ_of_lt hi1
    have hi_orig : (⟨i.val, hi_lt⟩ : Fin (ℓ' + 1)) ∈ schubertBlockEnds α := by
      refine mem_schubertBlockEnds_iff.mpr ⟨hi1_lt, ?_⟩
      rw [← hαInit i, ← hαInit ⟨i.val + 1, hi1⟩]
      exact hgap
    have hfin := finrank_comap_initFlag_inf_eq b α hm hk_mem W (hk_max _ hi_orig) (hαInit i)
    change Module.finrank K ↥(WH ⊓ b'.flag (αInit i).succ) =
      Module.finrank K ↥(W ⊓ b.flag (α ⟨i.val, hi_lt⟩).succ) at hfin
    rw [hfin, hαInit i]
    exact h ⟨i.val, hi_lt⟩ hi_orig

private lemma decomposable_lift_iff_not_mem_sup {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ' m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) (hℓlt : ℓ' + 1 < m)
    {z : ⋀[K]^(m - (ℓ' + 1)) V} (hz : exteriorPower.IsDecomposable z)
    (hWH : ¬ exteriorPower.annihilatorSubspace z ≤ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) :
    let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
    let W' : Submodule K H := (exteriorPower.annihilatorSubspace z).comap H.subtype
    Module.finrank K W' = (m - 1) - (ℓ' + 1) ∧
    ∃ d : H, ∀ (L' : Grassmannian K ℓ' H) (c : H),
      ¬ WedgeAnnihilates z (fiberLift (Nat.succ_pos ℓ') b hm L' c) ↔
        L'.submodule ⊓ W' = ⊥ ∧ c - d ∉ L'.submodule ⊔ W' := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let e := b ⟨m - 1, by omega⟩
  let W := exteriorPower.annihilatorSubspace z; let W' : Submodule K H := W.comap H.subtype
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hfinH : Module.finrank K H = m - 1 := b.finrank_flag _
  have hfinW : Module.finrank K W = m - (ℓ' + 1) :=
    exteriorPower.finrank_annihilatorSubspace_of_isDecomposable hz
  have hmapW' : W'.map H.subtype = W ⊓ H := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have hfinW' : Module.finrank K W' = (m - 1) - (ℓ' + 1) := by
    have hsup_gt : m - 1 < Module.finrank K ↥(W ⊔ H) := hfinH ▸
      Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne le_sup_right fun heq ↦ hWH (le_sup_left.trans heq.symm.le))
    have hsup_le : Module.finrank K ↥(W ⊔ H) ≤ m := hfinV ▸ Submodule.finrank_le _
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W H
    rw [show Module.finrank K ↥(W ⊔ H) = m by omega, hfinW, hfinH] at hadd
    have h1 := LinearEquiv.finrank_eq (W'.equivMapOfInjective H.subtype H.injective_subtype)
    rw [hmapW'] at h1; omega
  rcases Set.not_subset.mp hWH with ⟨w₁, hw₁W, hw₁H⟩
  have hw₁0 : b.repr w₁ ⟨m - 1, by omega⟩ ≠ 0 :=
    mt (mem_initFlag_iff_repr_last_eq_zero b hm w₁).mpr hw₁H
  let w₀ : V := (b.repr w₁ ⟨m - 1, by omega⟩)⁻¹ • w₁
  have hw₀W : w₀ ∈ W := W.smul_mem _ hw₁W
  have hw₀_repr : b.repr w₀ ⟨m - 1, by omega⟩ = 1 := by simp [w₀, hw₁0]
  let d : H := hyperplaneProj b hm w₀
  have hw₀_eq : w₀ = e + (d : V) := by rw [coe_hyperplaneProj, hw₀_repr, one_smul]; abel
  have hW_eq : W = W'.map H.subtype ⊔ K ∙ (e + (d : V)) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hxW; let t := b.repr x ⟨m - 1, by omega⟩
      have h1 : x - t • w₀ ∈ W'.map H.subtype := by
        rw [hmapW']
        exact ⟨W.sub_mem hxW (W.smul_mem t hw₀W),
          (mem_initFlag_iff_repr_last_eq_zero b hm _).mpr (by simp [t, hw₀_repr])⟩
      rw [show x = (x - t • w₀) + t • (e + (d : V)) by rw [← hw₀_eq]; abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1)
        (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)))
    · have hnot : e + (d : V) ∉ W'.map H.subtype := fun hmem ↦ by
        have h0 := (mem_initFlag_iff_repr_last_eq_zero b hm _).mp (hmapW' ▸ hmem).2
        rw [← hw₀_eq, hw₀_repr] at h0; exact one_ne_zero h0
      rw [finrank_sup_span_singleton _ hnot,
        ← LinearEquiv.finrank_eq (W'.equivMapOfInjective H.subtype H.injective_subtype),
        hfinW', hfinW]; omega
  refine ⟨hfinW', d, fun L' c ↦ ?_⟩
  rw [not_wedgeAnnihilates_iff_inf_eq_bot hz, fiberLift_submodule]
  change (L'.submodule.map H.subtype ⊔ K ∙ (e + (c : V))) ⊓ W = ⊥ ↔
    L'.submodule ⊓ W' = ⊥ ∧ c - d ∉ L'.submodule ⊔ W'
  constructor
  · intro hbot
    refine ⟨eq_bot_iff.mpr fun v ⟨hvL', hvW'⟩ ↦ Subtype.ext ((Submodule.mem_bot K).mp
      (hbot ▸ (⟨Submodule.mem_sup_left (Submodule.mem_map_of_mem hvL'), hvW'⟩ :
        (v : V) ∈ (L'.submodule.map H.subtype ⊔ K ∙ (e + (c : V))) ⊓ W))), fun hmem ↦ ?_⟩
    rcases Submodule.mem_sup.mp hmem with ⟨u, huL', w, hwW', huw⟩
    have hvec_eq : (e + (c : V)) - (u : V) = (e + (d : V)) + (w : V) := by
      have hcd : (c : V) - (d : V) = (u : V) + (w : V) := by
        have := congr_arg Subtype.val huw; simpa using this.symm
      calc (e + (c : V)) - (u : V) = e + (d : V) + ((c : V) - (d : V) - (u : V)) := by abel
        _ = (e + (d : V)) + (w : V) := by rw [hcd]; abel
    have hmem1 : (e + (c : V)) - (u : V) ∈ L'.submodule.map H.subtype ⊔ K ∙ (e + (c : V)) :=
      Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_map_of_mem huL'))
    have hmem2 : (e + (c : V)) - (u : V) ∈ W := by
      rw [hvec_eq, hW_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_map_of_mem hwW'))
    have h0 : (e + (c : V)) - (u : V) = 0 := (Submodule.mem_bot K).mp
      (hbot ▸ (⟨hmem1, hmem2⟩ : _ ∈ (L'.submodule.map H.subtype ⊔ K ∙ (e + (c : V))) ⊓ W))
    have hrepr := congr_arg (fun v ↦ b.repr v ⟨m - 1, by omega⟩) h0
    simp only [map_sub, map_add, map_zero, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply,
      Pi.add_apply, (mem_initFlag_iff_repr_last_eq_zero b hm c.val).mp c.property,
      (mem_initFlag_iff_repr_last_eq_zero b hm u.val).mp u.property, e, Module.Basis.repr_self,
      Finsupp.single_eq_same, add_zero, sub_zero] at hrepr
    exact one_ne_zero hrepr
  · rintro ⟨hdisj, hnotmem⟩; refine eq_bot_iff.mpr fun x ⟨hxL, hxW⟩ ↦ ?_; rw [hW_eq] at hxW
    rcases Submodule.mem_sup.mp hxL with ⟨u', hu', y₁, hy₁, rfl⟩
    rcases Submodule.mem_map.mp hu' with ⟨u, huL', rfl⟩
    rcases Submodule.mem_span_singleton.mp hy₁ with ⟨t, rfl⟩
    rcases Submodule.mem_sup.mp hxW with ⟨w', hw', y₂, hy₂, hxy⟩
    rcases Submodule.mem_map.mp hw' with ⟨w, hwW', rfl⟩
    rcases Submodule.mem_span_singleton.mp hy₂ with ⟨s, rfl⟩
    have hts : t = s := by
      have hr := congr_arg (fun v ↦ b.repr v ⟨m - 1, by omega⟩) hxy
      simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_subtype,
        (mem_initFlag_iff_repr_last_eq_zero b hm u.val).mp u.property,
        (mem_initFlag_iff_repr_last_eq_zero b hm c.val).mp c.property,
        (mem_initFlag_iff_repr_last_eq_zero b hm w.val).mp w.property,
        (mem_initFlag_iff_repr_last_eq_zero b hm d.val).mp d.property,
        e, Module.Basis.repr_self, Finsupp.single_eq_same, add_zero, zero_add, mul_one] at hr
      exact hr.symm
    subst hts
    have hH_eq : u + t • c = w + t • d := by
      apply Subtype.ext
      have h1 : (w : V) + t • (e + (d : V)) = (u : V) + t • (e + (c : V)) := hxy
      simp only [smul_add] at h1
      have h3 : (w : V) + t • (d : V) - ((u : V) + t • (c : V)) = 0 := by
        convert sub_eq_zero.mpr h1 using 1; abel
      simpa using (sub_eq_zero.mp h3).symm
    by_cases ht : t = 0
    · subst ht; simp only [zero_smul, add_zero] at hH_eq ⊢
      have hu0 : u = 0 := (Submodule.mem_bot K).mp (hdisj ▸ ⟨huL', hH_eq ▸ hwW'⟩); simp [hu0]
    · exfalso
      have hcd : t • (c - d) = w - u := by
        rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_comm (t • c), add_comm w, hH_eq]; abel
      exact hnotmem (by
        rw [show c - d = t⁻¹ • (w - u) by rw [← hcd, inv_smul_smul₀ ht]]
        exact (L'.submodule ⊔ W').smul_mem t⁻¹
          ((L'.submodule ⊔ W').sub_mem (Submodule.mem_sup_right hwW')
            (Submodule.mem_sup_left huL')))

private lemma decomposable_gap2_finrank_eq {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ' m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin (ℓ' + 1) ↪o Fin m)
    (hm : 1 ≤ m) (hlast : (α ⟨ℓ', by omega⟩ : ℕ) = m - 1)
    {k : Fin (ℓ' + 1)} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    (W' : Submodule K ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (hfinW' : Module.finrank K W' = (m - 1) - (ℓ' + 1))
    (hk_not : k ∉ schubertBlockEnds (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max))
    (hα' : ∀ i ∈ schubertBlockEnds (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max),
      Module.finrank K ↥(W' ⊓ (initFlagBasis b hm).flag
        (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max i).succ) =
        (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max i : ℕ) - i.val)
    (hall : ∀ L'' : Grassmannian K (ℓ' + 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩),
      L'' ∈ schubertSubvariety (initFlagBasis b hm)
        (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max) →
      L''.submodule ⊓ W' = ⊥ →
      Module.finrank K ↥(L''.submodule ⊓ (initFlagBasis b hm).flag
        (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max k).succ) = k.val + 1) :
    Module.finrank K ↥(W' ⊓ (initFlagBasis b hm).flag
      (dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max k).succ) = (α k : ℕ) - k.val := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let b' := initFlagBasis b hm
  let α' := dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have hℓm : ℓ' + 1 ≤ m := le_of_orderEmbedding α
  have hk_lt : k.val + 1 < ℓ' + 1 := (mem_schubertBlockEnds_iff.mp hk_mem).1
  have htail := tail_val_of_gt_maxBlockEnd (Nat.succ_pos ℓ') α hlast hk_max
    (Fin.lt_def.mpr (show k.val < (⟨k.val + 1, hk_lt⟩ : Fin (ℓ' + 1)).val by dsimp; omega))
  dsimp only [Fin.val_mk] at htail
  have hgap2 : (α ⟨k.val + 1, hk_lt⟩ : ℕ) = (α k : ℕ) + 2 := by
    have hge := (mem_schubertBlockEnds_iff.mp hk_mem).2
    have hnot : ¬ (α' k : ℕ) + 2 ≤ (α' ⟨k.val + 1, hk_lt⟩ : ℕ) :=
      fun h ↦ hk_not (mem_schubertBlockEnds_iff.mpr ⟨hk_lt, h⟩)
    rw [dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max (le_refl k),
      dropTailIndex_val_of_not_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max
        (show ¬ (⟨k.val + 1, hk_lt⟩ : Fin (ℓ' + 1)) ≤ k from
          fun h ↦ by have := Fin.le_iff_val_le_val.mp h; dsimp at this; omega)] at hnot; omega
  have htarget : (α k : ℕ) - k.val = Module.finrank K W' := by rw [hfinW']; omega
  have hub : Module.finrank K ↥(W' ⊓ b'.flag (α' k).succ) ≤ (α k : ℕ) - k.val := by
    rw [htarget]; exact Submodule.finrank_mono inf_le_left
  by_contra hne_dk
  have hlt_dk : Module.finrank K ↥(W' ⊓ b'.flag (α' k).succ) < (α k : ℕ) - k.val :=
    lt_of_le_of_ne hub hne_dk
  let E : Fin (ℓ' + 1) → Submodule K H := fun j ↦
    if j.val = k.val + 1 then b'.flag (α' k).succ else b'.flag (α' j).succ
  have hE_mono : Monotone E := fun a₁ a₂ ha ↦ by
    dsimp only [E]; split_ifs
    · exact le_refl _
    · exact b'.flag_mono (Fin.succ_le_succ_iff.mpr (α'.monotone
        (Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp ha; omega))))
    · exact b'.flag_mono (Fin.succ_le_succ_iff.mpr (α'.monotone
        (Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp ha; omega))))
    · exact b'.flag_mono (Fin.succ_le_succ_iff.mpr (α'.monotone ha))
  have hdim : ∀ j : Fin (ℓ' + 1),
      j.val + Module.finrank K ↥(W' ⊓ E j) < Module.finrank K (E j) := fun j ↦ by
    by_cases hj1 : j.val = k.val + 1
    · have hEj : E j = b'.flag (α' k).succ := by simp [E, hj1]
      rw [hEj, b'.finrank_flag, Fin.val_succ,
        dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max (le_refl k)]
      have := val_le_orderEmbedding_apply α k; omega
    · have hEj : E j = b'.flag (α' j).succ := by simp [E, hj1]
      rw [hEj, b'.finrank_flag, Fin.val_succ]
      by_cases hj_le : j ≤ k
      · by_cases hex : ∃ s ∈ schubertBlockEnds α', j ≤ s
        · let T := (schubertBlockEnds α').filter (fun s ↦ j ≤ s)
          have hT : T.Nonempty := by
            rcases hex with ⟨s, hs, hjs⟩; exact ⟨s, Finset.mem_filter.mpr ⟨hs, hjs⟩⟩
          let s := T.min' hT; have hsT : s ∈ T := Finset.min'_mem T hT
          have hs_blk : s ∈ schubertBlockEnds α' := (Finset.mem_filter.mp hsT).1
          have hjs : j ≤ s := (Finset.mem_filter.mp hsT).2
          have hconsec := schubertBlockEnds_consecutive_sub α' hjs
            (fun i hji his hi_blk ↦ not_le_of_gt his
              (Finset.min'_le T i (Finset.mem_filter.mpr ⟨hi_blk, hji⟩)))
            (j := s.val - j.val) (le_refl _)
          have hj_eq : (⟨s.val - (s.val - j.val), by omega⟩ : Fin (ℓ' + 1)) = j :=
            Fin.ext (by dsimp; have := Fin.le_iff_val_le_val.mp hjs; omega)
          rw [hj_eq] at hconsec
          have hle_s : Module.finrank K ↥(W' ⊓ b'.flag (α' j).succ) ≤
              Module.finrank K ↥(W' ⊓ b'.flag (α' s).succ) :=
            Submodule.finrank_mono (inf_le_inf_left W'
              (b'.flag_mono (Fin.succ_le_succ_iff.mpr (α'.monotone hjs))))
          have hs_eq : Module.finrank K ↥(W' ⊓ b'.flag (α' s).succ) = (α' s : ℕ) - s.val :=
            hα' s hs_blk
          have := val_le_orderEmbedding_apply α' s; have := Fin.le_iff_val_le_val.mp hjs; omega
        · push Not at hex
          have hconsec := schubertBlockEnds_consecutive_sub α' hj_le
            (fun i hji _ hi_blk ↦ not_le_of_gt (hex i hi_blk) hji) (j := k.val - j.val) (le_refl _)
          have hj_eq : (⟨k.val - (k.val - j.val), by omega⟩ : Fin (ℓ' + 1)) = j :=
            Fin.ext (by dsimp; have := Fin.le_iff_val_le_val.mp hj_le; omega)
          rw [hj_eq] at hconsec
          have hα'k : (α' k : ℕ) = (α k : ℕ) :=
            dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max (le_refl k)
          have hleW : Module.finrank K ↥(W' ⊓ b'.flag (α' j).succ) ≤ Module.finrank K W' :=
            Submodule.finrank_mono inf_le_left
          have := Fin.le_iff_val_le_val.mp hj_le; omega
      · have hα'j : (α' j : ℕ) = (α j : ℕ) - 1 :=
          dropTailIndex_val_of_not_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hj_le
        have htailj : (α j : ℕ) = m - (ℓ' + 1) + j.val := by
          simpa only [Nat.succ_eq_add_one] using
            tail_val_of_gt_maxBlockEnd (Nat.succ_pos ℓ') α hlast hk_max (not_le.mp hj_le)
        have hleW : Module.finrank K ↥(W' ⊓ b'.flag (α' j).succ) ≤ Module.finrank K W' :=
          Submodule.finrank_mono inf_le_left
        rw [hfinW'] at hleW; omega
  obtain ⟨U, hUW', hUfin, _, hUmeet⟩ :=
    exists_disjoint_flag_chain W' E hE_mono hdim (ℓ' + 1) (le_refl _)
  let L'' : Grassmannian K (ℓ' + 1) H := ⟨U, inferInstance, hUfin⟩
  have hL''_mem : L'' ∈ schubertSubvariety b' α' := by
    rw [mem_schubertSubvariety_iff_finrank_inf_flag]; intro j
    have hEj_le : E j ≤ b'.flag (α' j).succ := by
      dsimp only [E]; split_ifs
      · exact b'.flag_mono (Fin.succ_le_succ_iff.mpr (α'.monotone
          (Fin.le_iff_val_le_val.mpr (by omega))))
      · exact le_refl _
    exact (hUmeet j j.isLt).trans (Submodule.finrank_mono (inf_le_inf_left U hEj_le))
  have hbad : k.val + 2 ≤ Module.finrank K ↥(L''.submodule ⊓ b'.flag (α' k).succ) := by
    have h1 := hUmeet ⟨k.val + 1, hk_lt⟩ (by dsimp; omega)
    have hEk1 : E ⟨k.val + 1, hk_lt⟩ = b'.flag (α' k).succ := by dsimp only [E]; simp
    rwa [hEk1] at h1
  have hgood : Module.finrank K ↥(L''.submodule ⊓ b'.flag (α' k).succ) = k.val + 1 :=
    hall L'' hL''_mem hUW'
  omega

private lemma decomposable_case_not_le_initFlag [Fintype K] {V : Type u} [AddCommGroup V]
    [Module K V] {ℓ' m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin (ℓ' + 1) ↪o Fin m)
    (hℓlt : ℓ' + 1 < m) (hm : 1 ≤ m) (hlast : (α ⟨ℓ', by omega⟩ : ℕ) = m - 1)
    {k : Fin (ℓ' + 1)} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    {z : ⋀[K]^(m - (ℓ' + 1)) V} (hz : exteriorPower.IsDecomposable z)
    (hne : ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L)
    (hWH : ¬ exteriorPower.annihilatorSubspace z ≤ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)
    (ih : ∀ {U : Type u} [AddCommGroup U] [Module K U] {r : ℕ}
      (bU : Module.Basis (Fin (m - 1)) K U) (β : Fin r ↪o Fin (m - 1))
      {w : ⋀[K]^(m - 1 - r) U}, exteriorPower.IsDecomposable w →
      (∃ L ∈ schubertSubvariety bU β, ¬ WedgeAnnihilates w L) →
      (Nat.card {L : Grassmannian K r U //
        L ∈ schubertSubvariety bU β ∧ ¬ WedgeAnnihilates w L} =
        Fintype.card K ^ schubertDim β ↔ IsSchubertDecomposableElem bU β w)) :
    Nat.card {L : Grassmannian K (ℓ' + 1) V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
      Fintype.card K ^ schubertDim α ↔ IsSchubertDecomposableElem b α z := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let b' := initFlagBasis b hm
  let α' := dropTailIndex (Nat.succ_pos ℓ') α hlast hk_mem hk_max
  let αInit := initIndex (Nat.succ_pos ℓ') α hlast
  let W := exteriorPower.annihilatorSubspace z; let W' : Submodule K H := W.comap H.subtype
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have : Finite V := Module.finite_of_finite K; have : Finite H := Module.finite_of_finite K
  have hfinH : Module.finrank K H = m - 1 :=
    (Module.finrank_eq_card_basis b').trans (Fintype.card_fin (m - 1))
  obtain ⟨hfinW', d, hlift_iff⟩ := decomposable_lift_iff_not_mem_sup b hm hℓlt hz hWH
  obtain ⟨z', hz', hAnn_z'⟩ := exists_decomposable_with_annihilator W' hfinW'
  have hwa_map : ∀ L'' : Grassmannian K (ℓ' + 1) H,
      ¬ WedgeAnnihilates z (L''.map H.subtype H.injective_subtype) ↔ ¬ WedgeAnnihilates z' L'' :=
    fun L'' ↦ not_wedgeAnnihilates_map_iff_comap hz hz' hAnn_z' L''
  let q := Fintype.card K; have hq_ge : 2 ≤ q := Fintype.one_lt_card
  let AInit := {L' : Grassmannian K ℓ' H // L' ∈ schubertSubvariety b' αInit}
  let F₁ := {L' : AInit // L'.val.submodule ⊓ W' = ⊥}
  let B' := {L'' : Grassmannian K (ℓ' + 1) H //
    L'' ∈ schubertSubvariety b' α' ∧ L''.submodule ⊓ W' = ⊥}
  classical
  cases nonempty_fintype AInit; cases nonempty_fintype F₁; cases nonempty_fintype B'
  let S₁ := ∑ L' : AInit, Nat.card {x : H ⧸ L'.val.submodule //
    ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val}
  let S₂ := Nat.card B'
  have hsplit : Nat.card {L : Grassmannian K (ℓ' + 1) V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} = S₁ + S₂ := by
    rw [card_split_initFlag b α hlast hk_mem hk_max hm (fun L ↦ ¬ WedgeAnnihilates z L)]; congr 1
    exact Nat.card_congr ⟨fun x ↦ ⟨x.val, x.property.1,
        hAnn_z' ▸
          (not_wedgeAnnihilates_iff_inf_eq_bot hz' x.val).mp ((hwa_map x.val).mp x.property.2)⟩,
      fun x ↦ ⟨x.val, x.property.1, (hwa_map x.val).mpr
        ((not_wedgeAnnihilates_iff_inf_eq_bot hz' x.val).mpr (hAnn_z'.symm ▸ x.property.2))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hhyp : ∀ L' : F₁, ∃ f : H →ₗ[K] K, f ≠ 0 ∧ LinearMap.ker f = L'.val.val.submodule ⊔ W' :=
    fun L' ↦ exists_hyperplane_functional (by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq L'.val.val.submodule W'
      rw [L'.property, finrank_bot, add_zero, L'.val.val.finrank_submodule, hfinW'] at hadd
      rw [hfinH]; omega)
  have hS₁_eq : S₁ = Nat.card F₁ * ((q - 1) * q ^ (m - ℓ' - 2)) := by
    have hterm : ∀ L' : AInit, Nat.card {x : H ⧸ L'.val.submodule //
        ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val} =
        if L'.val.submodule ⊓ W' = ⊥ then (q - 1) * q ^ (m - ℓ' - 2) else 0 := fun L' ↦ by
      split_ifs with hdisj
      · obtain ⟨f, hf0, hker⟩ := hhyp ⟨L', hdisj⟩
        let fBar : (H ⧸ L'.val.submodule) →ₗ[K] K :=
          L'.val.submodule.liftQ f (hker.symm ▸ le_sup_left)
        have hfBar0 : fBar ≠ 0 := fun h0 ↦ hf0 (by
          ext c; exact LinearMap.congr_fun h0 (Submodule.Quotient.mk c))
        have hiff : ∀ x : H ⧸ L'.val.submodule,
            ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val ↔
              fBar x + (-f d) ≠ 0 := fun x ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective L'.val.submodule x
          change ¬ WedgeAnnihilates z
              (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val (Submodule.Quotient.mk c)).val ↔
            fBar (Submodule.Quotient.mk c) + (-f d) ≠ 0
          rw [fiberLiftEquiv_mk, hlift_iff L'.val c]
          have hmem_iff : c - d ∉ L'.val.submodule ⊔ W' ↔ f c + -f d ≠ 0 := by
            rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_add_neg]
          change (L'.val.submodule ⊓ W' = ⊥ ∧ c - d ∉ L'.val.submodule ⊔ W') ↔ f c + -f d ≠ 0
          exact (and_iff_right hdisj).trans hmem_iff
        have hfinQ : Module.finrank K (H ⧸ L'.val.submodule) = m - (ℓ' + 1) := by
          have := Submodule.finrank_quotient_add_finrank L'.val.submodule
          rw [L'.val.finrank_submodule, hfinH] at this; omega
        have eF : {x : H ⧸ L'.val.submodule //
            ¬ WedgeAnnihilates z (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val x).val} ≃
            {x : H ⧸ L'.val.submodule // fBar x + (-f d) ≠ 0} :=
          ⟨fun x ↦ ⟨x.val, (hiff x.val).mp x.property⟩,
           fun x ↦ ⟨x.val, (hiff x.val).mpr x.property⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Nat.card_congr eF, card_affine_ne_zero_of_ne_zero hfBar0 (-f d), hfinQ]; congr 2
      · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective L'.val.submodule x
          change ¬ WedgeAnnihilates z
            (fiberLiftEquiv (Nat.succ_pos ℓ') b hm L'.val (Submodule.Quotient.mk c)).val at hx
          rw [fiberLiftEquiv_mk, hlift_iff L'.val c] at hx
          exact hdisj hx.1⟩)
    dsimp only [S₁]; simp_rw [hterm]; exact sum_ite_const_eq_mul_card _ _
  let R : F₁ → B' → Prop := fun L' L'' ↦ L'.val.val.submodule ≤ L''.val.submodule
  have hleft : Nat.card {p : F₁ × B' // R p.1 p.2} = Nat.card F₁ * q ^ (m - ℓ' - 2) := by
    rw [natCard_prod_subtype_eq_sum_left]
    have hterm : ∀ L' : F₁, Nat.card {L'' : B' // R L' L''} = q ^ (m - ℓ' - 2) := fun L' ↦ by
      obtain ⟨f, hf0, hker⟩ := hhyp L'
      have hL'ker : L'.val.val.submodule ≤ LinearMap.ker f := hker.symm ▸ le_sup_left
      have hext_iff : ∀ L'' : Grassmannian K (ℓ' + 1) H, L'.val.val.submodule ≤ L''.submodule →
          (L''.submodule ⊓ W' = ⊥ ↔ ¬ L''.submodule ≤ LinearMap.ker f) := fun L'' hle ↦ by
        rw [hker]; constructor
        · intro hdisj hleM
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq L''.submodule W'
          rw [hdisj, finrank_bot, add_zero, L''.finrank_submodule, hfinW'] at h1
          have h2 := Submodule.finrank_sup_add_finrank_inf_eq L'.val.val.submodule W'
          rw [L'.property, finrank_bot, add_zero, L'.val.val.finrank_submodule, hfinW'] at h2
          have := Submodule.finrank_mono (sup_le hleM le_sup_right); omega
        · intro hnotle; by_contra hne_bot
          obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          have hwL' : w ∉ L'.val.val.submodule :=
            fun hm' ↦ hw0 ((Submodule.mem_bot K).mp (L'.property ▸ ⟨hm', hw.2⟩))
          have hsup_eq : L'.val.val.submodule ⊔ K ∙ w = L''.submodule :=
            Submodule.eq_of_le_of_finrank_eq
              (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hw.1))
              (by rw [finrank_sup_span_singleton _ hwL', L'.val.val.finrank_submodule,
                L''.finrank_submodule])
          exact hnotle (hsup_eq ▸ sup_le le_sup_left
            ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_sup_right hw.2)))
      have e : {L'' : B' // R L' L''} ≃ {L'' : Grassmannian K (ℓ' + 1) H //
          L'.val.val.submodule ≤ L''.submodule ∧ ¬ L''.submodule ≤ LinearMap.ker f} :=
        ⟨fun x ↦ ⟨x.val.val, x.property, (hext_iff x.val.val x.property).mp x.val.property.2⟩,
         fun x ↦ ⟨⟨x.val, mem_schubertSubvariety_dropTail_of_init_le (Nat.succ_pos ℓ') b α hlast
           hk_mem hk_max hm L'.val.property x.property.1,
           (hext_iff x.val x.property.1).mpr x.property.2⟩, x.property.1⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e, card_extensions_not_le_ker L'.val.val hf0 hL'ker, hfinH]; congr 1; omega
    simp_rw [hterm]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  let c : B' → ℕ := fun L'' ↦ Nat.card {L' : Grassmannian K ℓ' H //
    L' ∈ schubertSubvariety b' αInit ∧ L'.submodule ≤ L''.val.submodule}
  have hright : Nat.card {p : F₁ × B' // R p.1 p.2} = ∑ L'' : B', c L'' := by
    rw [natCard_prod_subtype_eq_sum_right]
    exact Finset.sum_congr rfl fun L'' _ ↦ Nat.card_congr
      ⟨fun x ↦ ⟨x.val.val.val, x.val.val.property, x.property⟩,
       fun x ↦ ⟨⟨⟨x.val, x.property.1⟩,
         eq_bot_iff.mpr ((inf_le_inf_right W' x.property.2).trans L''.property.2.le)⟩,
         x.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hS₁_sum : S₁ = (q - 1) * ∑ L'' : B', c L'' := by rw [hS₁_eq, ← hright, hleft]; ring
  have hneB' : Nonempty B' := by
    by_contra h; rw [not_nonempty_iff] at h
    have hS₂0 : S₂ = 0 := Nat.card_eq_zero.mpr (Or.inl h)
    have hS₁0 : S₁ = 0 := by rw [hS₁_sum]; simp
    have := natCard_pos_of_exists hne; omega
  have hne' : ∃ L'' ∈ schubertSubvariety b' α', ¬ WedgeAnnihilates z' L'' := by
    obtain ⟨⟨L'', hL'', hdisj⟩⟩ := hneB'
    exact ⟨L'', hL'', (not_wedgeAnnihilates_iff_inf_eq_bot hz' L'').mpr (hAnn_z'.symm ▸ hdisj)⟩
  have hS₂_z' : S₂ = Nat.card {L'' : Grassmannian K (ℓ' + 1) H //
      L'' ∈ schubertSubvariety b' α' ∧ ¬ WedgeAnnihilates z' L''} :=
    Nat.card_congr ⟨fun x ↦ ⟨x.val, x.property.1,
        (not_wedgeAnnihilates_iff_inf_eq_bot hz' x.val).mpr (hAnn_z'.symm ▸ x.property.2)⟩,
      fun x ↦ ⟨x.val, x.property.1,
        hAnn_z' ▸ (not_wedgeAnnihilates_iff_inf_eq_bot hz' x.val).mp x.property.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hS₂_lb : q ^ schubertDim α' ≤ S₂ :=
    hS₂_z' ▸ card_not_wedgeAnnihilates_schubertSubvariety_ge b' α' hne'
  have hc_ge : ∀ L'' : B', qBinom q ((ℓ' + 1) - (k.val + 1)) 1 ≤ c L'' := fun L'' ↦
    (card_init_le_of_mem_dropTail (Nat.succ_pos ℓ') b α hlast hk_mem hk_max hm L''.property.1).1
  have hsum_ge : qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂ ≤ ∑ L'' : B', c L'' := by
    rw [show S₂ = Nat.card B' from rfl, Nat.card_eq_fintype_card, mul_comm _ (Fintype.card B'),
      ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun L'' _ ↦ hc_ge L''
  have hpow := mul_sub_one_qBinom_add_one (by omega : 1 ≤ q) ((ℓ' + 1) - (k.val + 1))
  have htot_eq_iff : S₁ + S₂ = q ^ schubertDim α ↔
      S₂ = q ^ schubertDim α' ∧
        ∀ L'' : B', Module.finrank K ↥(L''.val.submodule ⊓ b'.flag (α' k).succ) = k.val + 1 := by
    have hdim_drop : schubertDim α = schubertDim α' + ((ℓ' + 1) - (k.val + 1)) := by
      simpa only [Nat.succ_eq_add_one] using
        schubertDim_eq_dropTail_add (Nat.succ_pos ℓ') α hlast hk_mem hk_max
    rw [hdim_drop, pow_add, mul_comm]
    have h1 : q ^ ((ℓ' + 1) - (k.val + 1)) * q ^ schubertDim α' ≤
        q ^ ((ℓ' + 1) - (k.val + 1)) * S₂ := Nat.mul_le_mul_left _ hS₂_lb
    have h2 : q ^ ((ℓ' + 1) - (k.val + 1)) * S₂ ≤ S₁ + S₂ := by
      rw [hS₁_sum, ← hpow]
      calc ((q - 1) * qBinom q ((ℓ' + 1) - (k.val + 1)) 1 + 1) * S₂
          = (q - 1) * (qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂) + S₂ := by ring
        _ ≤ (q - 1) * (∑ L'' : B', c L'') + S₂ :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum_ge) S₂
    constructor
    · intro heq
      have hS₂_val : S₂ = q ^ schubertDim α' :=
        Nat.eq_of_mul_eq_mul_left (by positivity) (le_antisymm (by omega) h1)
      have hsum_eq : ∑ L'' : B', c L'' = ∑ _L'' : B', qBinom q ((ℓ' + 1) - (k.val + 1)) 1 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]
        have hmul : (q - 1) * (∑ L'' : B', c L'') + S₂ =
            (q - 1) * (qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂) + S₂ := by
          calc (q - 1) * (∑ L'' : B', c L'') + S₂ = S₁ + S₂ := by rw [hS₁_sum]
            _ = q ^ ((ℓ' + 1) - (k.val + 1)) * S₂ := by rw [heq, hS₂_val]
            _ = ((q - 1) * qBinom q ((ℓ' + 1) - (k.val + 1)) 1 + 1) * S₂ := by rw [hpow]
            _ = (q - 1) * (qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂) + S₂ := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (Nat.add_right_cancel hmul)
      refine ⟨hS₂_val, fun L'' ↦ ?_⟩
      have hc_eq : c L'' = qBinom q ((ℓ' + 1) - (k.val + 1)) 1 := by
        by_contra hne_c
        have := Finset.sum_lt_sum (fun x _ ↦ hc_ge x)
          ⟨L'', Finset.mem_univ L'', lt_of_le_of_ne (hc_ge L'') (Ne.symm hne_c)⟩; omega
      exact (card_init_le_of_mem_dropTail (Nat.succ_pos ℓ') b α hlast hk_mem hk_max hm
        L''.property.1).2.mp hc_eq
    · rintro ⟨hS₂_val, hall⟩
      have hsum_eq : ∑ L'' : B', c L'' = qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂ := by
        have h1' : ∑ L'' : B', c L'' = ∑ _L'' : B', qBinom q ((ℓ' + 1) - (k.val + 1)) 1 :=
          Finset.sum_congr rfl fun L'' _ ↦
            (card_init_le_of_mem_dropTail (Nat.succ_pos ℓ') b α hlast hk_mem hk_max hm
              L''.property.1).2.mpr (hall L'')
        rw [h1', Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
          mul_comm]
      rw [hS₁_sum, hsum_eq, ← hS₂_val]
      calc (q - 1) * (qBinom q ((ℓ' + 1) - (k.val + 1)) 1 * S₂) + S₂
          = ((q - 1) * qBinom q ((ℓ' + 1) - (k.val + 1)) 1 + 1) * S₂ := by ring
        _ = q ^ ((ℓ' + 1) - (k.val + 1)) * S₂ := by rw [hpow]
  rw [hsplit, htot_eq_iff, hS₂_z', ih b' α' hz' hne']
  have hfin_eq : ∀ (i : Fin (ℓ' + 1)), i ≤ k →
      Module.finrank K ↥(W' ⊓ b'.flag (α' i).succ) =
        Module.finrank K ↥(W ⊓ b.flag (α i).succ) := fun i hik ↦
    finrank_comap_initFlag_inf_eq b α hm hk_mem W hik
      (dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hik)
  have hblk_sub : ∀ i ∈ schubertBlockEnds α', i ∈ schubertBlockEnds α ∧ i ≤ k := fun i hi ↦ by
    rcases mem_schubertBlockEnds_iff.mp hi with ⟨hi1, hgap⟩
    by_cases hik : i ≤ k
    · by_cases hi1k : (⟨i.val + 1, hi1⟩ : Fin (ℓ' + 1)) ≤ k
      · rw [dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hik,
          dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hi1k] at hgap
        exact ⟨mem_schubertBlockEnds_iff.mpr ⟨hi1, hgap⟩, hik⟩
      · have hik_eq : i = k := Fin.ext (by
          have := Fin.le_iff_val_le_val.mp hik
          have : ¬ i.val + 1 ≤ k.val := fun h ↦ hi1k (Fin.le_iff_val_le_val.mpr h)
          omega)
        exact ⟨hik_eq ▸ hk_mem, hik⟩
    · exfalso
      have h1 : (α' i : ℕ) = (α i : ℕ) - 1 :=
        dropTailIndex_val_of_not_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hik
      have h2 : (α' ⟨i.val + 1, hi1⟩ : ℕ) = (α ⟨i.val + 1, hi1⟩ : ℕ) - 1 :=
        dropTailIndex_val_of_not_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max
          (show ¬ (⟨i.val + 1, hi1⟩ : Fin (ℓ' + 1)) ≤ k from fun h ↦ hik
            ((Fin.le_iff_val_le_val.mpr (by dsimp; omega)).trans h))
      have hi1_lt : k < (⟨i.val + 1, hi1⟩ : Fin (ℓ' + 1)) :=
        Fin.lt_def.mpr (by have := Fin.lt_def.mp (not_le.mp hik); dsimp; omega)
      have ht1 : (α i : ℕ) = m - (ℓ' + 1) + i.val := by
        simpa only [Nat.succ_eq_add_one] using
          tail_val_of_gt_maxBlockEnd (Nat.succ_pos ℓ') α hlast hk_max (not_le.mp hik)
      have ht2 : (α ⟨i.val + 1, hi1⟩ : ℕ) = m - (ℓ' + 1) + (i.val + 1) := by
        simpa only [Nat.succ_eq_add_one] using
          tail_val_of_gt_maxBlockEnd (Nat.succ_pos ℓ') α hlast hk_max hi1_lt
      omega
  simp only [isSchubertDecomposableElem_iff, hz, hz', true_and]
  rw [hAnn_z']
  constructor
  · rintro ⟨hα', hall⟩ i hi
    have hik : i ≤ k := hk_max i hi; rw [← hfin_eq i hik]
    by_cases hilt : i < k
    · have hi' : i ∈ schubertBlockEnds α' := by
        rcases mem_schubertBlockEnds_iff.mp hi with ⟨hi1, hgap⟩
        have hi1k : (⟨i.val + 1, hi1⟩ : Fin (ℓ' + 1)) ≤ k :=
          Fin.le_iff_val_le_val.mpr (by have := Fin.lt_def.mp hilt; dsimp; omega)
        refine mem_schubertBlockEnds_iff.mpr ⟨hi1, ?_⟩
        rw [dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hik,
          dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hi1k]; exact hgap
      have h1 := hα' i hi'
      rwa [dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hik] at h1
    · have hik_eq : i = k := le_antisymm hik (not_lt.mp hilt)
      rw [hik_eq]
      by_cases hk_in : k ∈ schubertBlockEnds α'
      · have h1 := hα' k hk_in
        rwa [dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max (le_refl k)] at h1
      · exact decomposable_gap2_finrank_eq b α hm hlast hk_mem hk_max W' hfinW' hk_in
          hα' (fun L'' hL'' hdisj ↦ hall ⟨L'', hL'', hdisj⟩)
  · intro h
    refine ⟨fun i hi ↦ ?_, fun L'' ↦ ?_⟩
    · rcases hblk_sub i hi with ⟨hi_orig, hik⟩
      rw [hfin_eq i hik,
        dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max hik]
      exact h i hi_orig
    · have hdk : Module.finrank K ↥(W' ⊓ b'.flag (α' k).succ) = (α' k : ℕ) - k.val := by
        rw [hfin_eq k (le_refl k),
          dropTailIndex_val_of_le (Nat.succ_pos ℓ') α hlast hk_mem hk_max (le_refl k)]
        exact h k hk_mem
      have hge := (mem_schubertSubvariety_iff_finrank_inf_flag b' α' L''.val).mp L''.property.1 k
      have hinf : (L''.val.submodule ⊓ b'.flag (α' k).succ) ⊓ (W' ⊓ b'.flag (α' k).succ) = ⊥ :=
        eq_bot_iff.mpr fun x ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩ ↦ L''.property.2 ▸ ⟨hx1, hx2⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (L''.val.submodule ⊓ b'.flag (α' k).succ) (W' ⊓ b'.flag (α' k).succ)
      have hsup : Module.finrank K
          ↥((L''.val.submodule ⊓ b'.flag (α' k).succ) ⊔ (W' ⊓ b'.flag (α' k).succ)) ≤
          (α' k : ℕ) + 1 :=
        (Submodule.finrank_mono (sup_le inf_le_right inf_le_right)).trans_eq
          (by rw [b'.finrank_flag, Fin.val_succ])
      rw [hinf, finrank_bot, add_zero, hdk] at hadd
      have hle_sum : Module.finrank K ↥(L''.val.submodule ⊓ b'.flag (α' k).succ) +
          ((α' k : ℕ) - k.val) ≤ (α' k : ℕ) + 1 := hadd.symm.trans_le hsup
      have hle_ge : k.val + 1 ≤ Module.finrank K ↥(L''.val.submodule ⊓ b'.flag (α' k).succ) := hge
      have := val_le_orderEmbedding_apply α' k
      omega

private theorem card_not_wedgeAnnihilates_eq_iff_aux [Fintype K] :
    ∀ m : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module K V] {ℓ : ℕ}
      (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) {z : ⋀[K]^(m - ℓ) V},
      exteriorPower.IsDecomposable z →
      (∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L) →
      (Nat.card {L : Grassmannian K ℓ V //
        L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
        Fintype.card K ^ schubertDim α ↔ IsSchubertDecomposableElem b α z) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ ℓ b α z hz hne
    have : FiniteDimensional K V := Module.Finite.of_basis b
    have : Finite V := Module.finite_of_finite K
    have hℓm : ℓ ≤ m := le_of_orderEmbedding α
    have hfinV : Module.finrank K V = m :=
      (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
    by_cases htriv : ℓ = 0 ∨ ℓ = m
    · have hsub : Subsingleton (Grassmannian K ℓ V) := ⟨fun L₁ L₂ ↦ Grassmannian.ext (by
        rcases htriv with rfl | rfl
        · rw [Submodule.finrank_eq_zero.mp L₁.finrank_submodule,
            Submodule.finrank_eq_zero.mp L₂.finrank_submodule]
        · rw [Submodule.eq_top_of_finrank_eq (L₁.finrank_submodule.trans hfinV.symm),
            Submodule.eq_top_of_finrank_eq (L₂.finrank_submodule.trans hfinV.symm)])⟩
      have hdim0 : schubertDim α = 0 := by
        rcases htriv with rfl | rfl
        · exact schubertDim_zero_left α
        · rw [schubertDim_def]; simp [orderEmbedding_fin_apply_eq]
      have hempty : schubertBlockEnds α = ∅ := by
        rcases htriv with rfl | rfl
        · exact Finset.eq_empty_of_isEmpty _
        · rw [schubertBlockEnds_eq_empty_iff]; intro i hi; simp [orderEmbedding_fin_apply_eq]
      rcases hne with ⟨L₀, hL₀, hwa₀⟩
      have : Unique {L : Grassmannian K ℓ V //
          L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} :=
        ⟨⟨⟨L₀, hL₀, hwa₀⟩⟩, fun x ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      rw [Nat.card_unique, hdim0, pow_zero, isSchubertDecomposableElem_iff, hempty]
      exact iff_of_true rfl ⟨hz, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    push Not at htriv
    have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero htriv.1
    have hℓlt : ℓ < m := lt_of_le_of_ne hℓm htriv.2
    have hm : 1 ≤ m := by omega
    let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓpos Nat.one_pos⟩
    by_cases htrunc : (α lastIdx : ℕ) + 1 < m
    · let r := (α lastIdx : ℕ) + 1; let U := b.flag (α lastIdx).succ
      let bU := truncatedFlagBasis b hℓpos α; let αU := truncatedSchubertIndex hℓpos α
      let WU : Submodule K U := (exteriorPower.annihilatorSubspace z).comap U.subtype
      have : FiniteDimensional K U := Module.Finite.of_basis bU
      have hfinWU : Module.finrank K WU = r - ℓ := by
        have h1 := LinearEquiv.finrank_eq (WU.equivMapOfInjective U.subtype U.injective_subtype)
        have h2 := finrank_annihilatorSubspace_inf_flag_last_of_not_forall_wedgeAnnihilates
          hℓpos b α hz hne
        change Module.finrank K ↥(exteriorPower.annihilatorSubspace z ⊓ U) =
          (α lastIdx : ℕ) - lastIdx.val at h2
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm] at h1
        dsimp only [r, lastIdx] at h2 ⊢; omega
      obtain ⟨zU, hzU, hAnn_zU⟩ := exists_decomposable_with_annihilator WU hfinWU
      obtain ⟨e⟩ := card_truncated_equiv hℓpos b α (fun L ↦ ¬ WedgeAnnihilates z L)
        (fun L' ↦ ¬ WedgeAnnihilates zU L')
        (fun L' ↦ not_wedgeAnnihilates_map_iff_comap hz hzU hAnn_zU L')
      rcases hne with ⟨L, hL, hwa⟩
      have hneU : ∃ L' ∈ schubertSubvariety bU αU, ¬ WedgeAnnihilates zU L' :=
        ⟨(e.symm ⟨L, hL, hwa⟩).val, (e.symm ⟨L, hL, hwa⟩).property.1,
          (e.symm ⟨L, hL, hwa⟩).property.2⟩
      have hdim_eq : schubertDim αU = schubertDim α := by
        simp only [schubertDim_def, αU, val_truncatedSchubertIndex]
      have hblk_eq : schubertBlockEnds αU = schubertBlockEnds α := by
        ext i; simp only [mem_schubertBlockEnds_iff, αU, val_truncatedSchubertIndex]
      rw [← Nat.card_congr e, ← hdim_eq, ih r htrunc bU αU hzU hneU]
      simp only [isSchubertDecomposableElem_iff, hz, hzU, true_and, hblk_eq, αU,
        val_truncatedSchubertIndex]
      refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
      have hflag : (bU.flag (truncatedSchubertIndex hℓpos α i).succ).map U.subtype =
          b.flag (α i).succ := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rintro _ ⟨x, hx, rfl⟩; rw [← bU.sum_repr x, map_sum]
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          by_cases hj : (truncatedSchubertIndex hℓpos α i).succ ≤ j.castSucc
          · rw [bU.mem_flag_iff_repr_eq_zero.mp hx j hj, zero_smul, map_zero]
            exact Submodule.zero_mem _
          · rw [map_smul, Submodule.coe_subtype, coe_truncatedFlagBasis]
            refine Submodule.smul_mem _ _ (b.self_mem_flag (Fin.lt_def.mpr ?_))
            have h1 : j.val < (α i : ℕ) + 1 := by
              have := not_le.mp hj; rw [Fin.lt_def] at this
              simpa [val_truncatedSchubertIndex] using this
            simpa using h1
        · rw [← LinearEquiv.finrank_eq ((bU.flag _).equivMapOfInjective U.subtype
            U.injective_subtype), bU.finrank_flag, b.finrank_flag, Fin.val_succ, Fin.val_succ,
            val_truncatedSchubertIndex]
      rw [hAnn_zU, finrank_comap_inf_eq hflag]
    have hlast : (α lastIdx : ℕ) = m - 1 := by have := (α lastIdx).isLt; omega
    by_cases hempty : schubertBlockEnds α = ∅
    · have htop := schubertIndex_eq_top_of_blockEnds_empty hℓpos α hlast hempty
      have hcard_univ : Nat.card {L : Grassmannian K ℓ V //
          L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
          Nat.card {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} := by
        rw [htop, schubertSubvariety_top]
        exact Nat.card_congr ⟨fun x ↦ ⟨x.val, x.property.2⟩, fun x ↦ ⟨x.val, trivial, x.property⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcard_univ, card_not_wedgeAnnihilates_of_isDecomposable (by omega) hz, htop,
        schubertDim_topSchubertIndex, isSchubertDecomposableElem_iff, ← htop, hempty]
      exact iff_of_true (by rw [mul_comm]) ⟨hz, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    have hne_blk : (schubertBlockEnds α).Nonempty := Finset.ne_empty_iff_nonempty.mp hempty
    let k : Fin ℓ := (schubertBlockEnds α).max' hne_blk
    have hk_mem : k ∈ schubertBlockEnds α := Finset.max'_mem _ hne_blk
    have hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k := fun j hj ↦ Finset.le_max' _ j hj
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero htriv.1
    by_cases hWH : exteriorPower.annihilatorSubspace z ≤ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
    · exact decomposable_case_le_initFlag b α hℓlt hm hlast hk_mem hk_max hz hne hWH
        (fun {_ _ _ _} bU β {_} hw hneU ↦ ih (m - 1) (by omega) bU β hw hneU)
    · exact decomposable_case_not_le_initFlag b α hℓlt hm hlast hk_mem hk_max hz hne hWH
        (fun {_ _ _ _} bU β {_} hw hneU ↦ ih (m - 1) (by omega) bU β hw hneU)

/-- **Ghorpade–Singh (2018, Theorem 5.3)**: if `z : ⋀^(m - ℓ) V` is Schubert decomposable
relative to `b` and `α` and does not wedge-annihilate all of `Ω_α(b)`, then the number of
planes in `Ω_α(b)` not wedge-annihilated by `z` is exactly `|K|^(schubertDim α)`. -/
theorem card_not_wedgeAnnihilates_schubertSubvariety_eq_of_isSchubertDecomposableElem [Fintype K]
    {V : Type*} [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) {z : ⋀[K]^(m - ℓ) V}
    (hz : IsSchubertDecomposableElem b α z)
    (hne : ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L) :
    Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
      Fintype.card K ^ schubertDim α :=
  (card_not_wedgeAnnihilates_eq_iff_aux m b α
    ((isSchubertDecomposableElem_iff b α z).mp hz).1 hne).mpr hz

/-- **Ghorpade–Singh (2018, Theorem 5.5), element form**: a decomposable `(m - ℓ)`-vector `z`
whose non-vanishing locus on `Ω_α(b)` achieves the minimum size `|K|^(schubertDim α)` is
Schubert decomposable relative to `b` and `α`. -/
theorem isSchubertDecomposableElem_of_card_not_wedgeAnnihilates_eq [Fintype K]
    {V : Type*} [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) {z : ⋀[K]^(m - ℓ) V}
    (hz : exteriorPower.IsDecomposable z)
    (hcard : Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
      Fintype.card K ^ schubertDim α) :
    IsSchubertDecomposableElem b α z := by
  have hpos : 0 < Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} := by rw [hcard]; positivity
  obtain ⟨⟨L, hL, hwa⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact (card_not_wedgeAnnihilates_eq_iff_aux m b α hz ⟨L, hL, hwa⟩).mp hcard

/-- **Ghorpade–Singh (2018, Theorems 5.3 & 5.5)**: for a decomposable `(m - ℓ)`-vector `z` not
wedge-annihilating all of `Ω_α(b)`, its non-vanishing locus on `Ω_α(b)` has size
`|K|^(schubertDim α)` if and only if `z` is Schubert decomposable relative to `b` and `α`. -/
theorem card_not_wedgeAnnihilates_schubertSubvariety_eq_iff_isSchubertDecomposableElem [Fintype K]
    {V : Type*} [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) {z : ⋀[K]^(m - ℓ) V}
    (hz : exteriorPower.IsDecomposable z)
    (hne : ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L) :
    Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
      Fintype.card K ^ schubertDim α ↔ IsSchubertDecomposableElem b α z :=
  card_not_wedgeAnnihilates_eq_iff_aux m b α hz hne

end DecomposableChar

/-! ### 2. Maximum Schubert Hyperplane Sections -/

section HyperplaneSections

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Maximum cardinality of a Schubert hyperplane section `P ∩ Ω_α(b)`. -/
noncomputable def maxSchubertHyperplaneSection {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) : ℕ :=
  sSup {n : ℕ | ∃ P : Projectivization.Subspace K (⋀[K]^ℓ V),
    IsSchubertHyperplane b α P ∧
      n = Nat.card {L : Grassmannian K ℓ V //
        L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P}}

/-- Definitional unfolding of `Grassmannian.maxSchubertHyperplaneSection`. -/
theorem maxSchubertHyperplaneSection_def {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    maxSchubertHyperplaneSection b α =
      sSup {n : ℕ | ∃ P : Projectivization.Subspace K (⋀[K]^ℓ V),
        IsSchubertHyperplane b α P ∧
          n = Nat.card {L : Grassmannian K ℓ V //
            L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P}} := by rfl

private lemma card_section_add_not_wedgeAnnihilates [Finite K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} {z : ⋀[K]^(m - ℓ) V}
    (hPz : P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
      (pluckerSchubertSubspace b α).projectivization) :
    Nat.card {L : Grassmannian K ℓ V // L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P} +
      Nat.card {L : Grassmannian K ℓ V // L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
      Nat.card (schubertSubvariety b α) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : Finite V := Module.finite_of_finite K
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  have hpℓ : (m - ℓ) + ℓ = Module.finrank K V := by omega
  let vol := canonicalVolume b
  have hP_iff : ∀ L : Grassmannian K ℓ V, L ∈ schubertSubvariety b α →
      (pluckerEmbedding L ∈ P ↔ WedgeAnnihilates z L) := fun L hL ↦ by
    rw [hPz, ← wedgeHyperplane_eq_ker_wedge vol hpℓ, Projectivization.Subspace.mem_inf_iff,
      pluckerEmbedding_mem_wedgeHyperplane_iff vol hpℓ z L,
      and_iff_left ((mem_schubertSubvariety_iff_pluckerEmbedding b α L).mp hL)]
  rw [Nat.card_congr (show {L : Grassmannian K ℓ V //
        L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P} ≃
      {L : Grassmannian K ℓ V // L ∈ schubertSubvariety b α ∧ WedgeAnnihilates z L} from
    ⟨fun x ↦ ⟨x.val, x.property.1, (hP_iff x.val x.property.1).mp x.property.2⟩,
     fun x ↦ ⟨x.val, x.property.1, (hP_iff x.val x.property.1).mpr x.property.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩), add_comm]
  exact (natCard_subtype_split (fun L ↦ L ∈ schubertSubvariety b α) (WedgeAnnihilates z)).symm

private lemma exists_not_wedgeAnnihilates_of_isSchubertHyperplane {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : IsSchubertHyperplane b α P)
    {z : ⋀[K]^(m - ℓ) V}
    (hPz : P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
      (pluckerSchubertSubspace b α).projectivization) :
    ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  have hpℓ : (m - ℓ) + ℓ = Module.finrank K V := by omega
  let vol := canonicalVolume b
  by_contra hall; push Not at hall
  have hsub : pluckerEmbedding '' schubertSubvariety b α ⊆ (P : Set (ℙ K (⋀[K]^ℓ V))) := by
    rintro _ ⟨L, hL, rfl⟩
    rw [SetLike.mem_coe, hPz, ← wedgeHyperplane_eq_ker_wedge vol hpℓ,
      Projectivization.Subspace.mem_inf_iff, pluckerEmbedding_mem_wedgeHyperplane_iff vol hpℓ z L]
    exact ⟨hall L hL, (mem_schubertSubvariety_iff_pluckerEmbedding b α L).mp hL⟩
  have hle : (pluckerSchubertSubspace b α).projectivization ≤ P := by
    rw [← projectivizationSpan_pluckerEmbedding_schubertSubvariety b α]
    exact Projectivization.Subspace.span_le_subspace_iff.mpr hsub
  exact not_le_of_gt (isSchubertHyperplane_def b α P ▸ hP).lt hle

/-- Every Schubert hyperplane `P` of `Ω_α(b)` meets `Ω_α(b)` in at most
`|Ω_α(b)| - |K|^(schubertDim α)` points. -/
theorem card_schubertHyperplane_le [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : IsSchubertHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P} ≤
      Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  have hpℓ : (m - ℓ) + ℓ = Module.finrank K V := by omega
  let vol := canonicalVolume b
  obtain ⟨z, hne, hPz⟩ := (isSchubertHyperplane_iff_exists_wedgeHyperplane b α vol hpℓ P).mp hP
  rw [wedgeHyperplane_eq_ker_wedge vol hpℓ] at hPz
  have hadd := card_section_add_not_wedgeAnnihilates b α hPz
  have hge := card_not_wedgeAnnihilates_schubertSubvariety_ge b α hne
  omega

/-- Every Schubert subvariety `Ω_α(b)` admits a Schubert decomposable hyperplane, constructed
explicitly from the complementary coordinate basis vectors of `α`. -/
theorem exists_schubertDecomposableHyperplane {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    ∃ P : Projectivization.Subspace K (⋀[K]^ℓ V), IsSchubertDecomposableHyperplane b α P := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  have hpℓ : (m - ℓ) + ℓ = Module.finrank K V := by omega
  let S : Finset (Fin m) := Finset.univ \ Finset.univ.image α
  have hScard : S.card = m - ℓ := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injective _ α.injective, Finset.card_univ,
      Fintype.card_fin]
  let complEmb : Fin (m - ℓ) ↪o Fin m := S.orderEmbOfFin hScard
  let z : ⋀[K]^(m - ℓ) V := exteriorPower.ιMulti K (m - ℓ) (fun j ↦ b (complEmb j))
  have hli : LinearIndependent K (fun j : Fin (m - ℓ) ↦ b (complEmb j)) :=
    b.linearIndependent.comp complEmb complEmb.injective
  have hz_dec : exteriorPower.IsDecomposable z :=
    exteriorPower.isDecomposable_ιMulti_of_linearIndependent hli
  have hAnn : exteriorPower.annihilatorSubspace z = Submodule.span K (b '' (S : Set (Fin m))) := by
    rw [exteriorPower.annihilatorSubspace_ιMulti_eq_span hli]
    congr 1; ext v; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨complEmb j, S.orderEmbOfFin_mem hScard j, hj⟩,
      fun ⟨x, hxS, hx⟩ ↦ by
        rcases (by simpa [complEmb, Finset.range_orderEmbOfFin] using hxS : x ∈ Set.range complEmb)
          with ⟨j, rfl⟩; exact ⟨j, hx⟩⟩
  have hspan_mem : ∀ (T : Finset (Fin m)) (x : V),
      x ∈ Submodule.span K (b '' (T : Set (Fin m))) ↔ ∀ j : Fin m, j ∉ T → b.repr x j = 0 := by
    intro T x; constructor
    · intro hx j hj; induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨i, hi, rfl⟩
        rw [b.repr_self, Finsupp.single_eq_of_ne (by intro h; subst h; exact hj hi)]
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul _ _ _ hy => simp [hy]
    · intro h; rw [← b.sum_repr x]; refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : j ∈ T
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [h j hj, zero_smul]; exact Submodule.zero_mem _
  have hz_sdec : IsSchubertDecomposableElem b α z := by
    rw [isSchubertDecomposableElem_iff]; refine ⟨hz_dec, fun i _ ↦ ?_⟩
    let T : Finset (Fin m) := S.filter (fun j : Fin m ↦ j ≤ α i)
    have hinf_eq : exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ =
        Submodule.span K (b '' (T : Set (Fin m))) := by
      ext x
      rw [Submodule.mem_inf, hAnn, hspan_mem, b.mem_flag_iff_repr_eq_zero, hspan_mem]
      simp only [T, Finset.mem_filter, not_and]
      have hle_iff : ∀ j : Fin m, (α i).succ ≤ j.castSucc ↔ ¬ j ≤ α i := fun j ↦ by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega
      exact ⟨fun ⟨h1, h2⟩ j hj ↦ if hjS : j ∈ S then h2 j ((hle_iff j).mpr (hj hjS)) else h1 j hjS,
        fun h ↦ ⟨fun j hjS ↦ h j (fun h' ↦ (hjS h').elim),
          fun j hj ↦ h j (fun _ ↦ (hle_iff j).mp hj)⟩⟩
    have hT_li : LinearIndependent K (fun j : T ↦ b j.val) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [hinf_eq, show b '' (T : Set (Fin m)) = Set.range (fun j : T ↦ b j.val) by ext v; simp,
      finrank_span_eq_card hT_li, Fintype.card_coe]
    let I_le := Finset.univ.filter (fun j : Fin m ↦ j ≤ α i)
    let Img_le := Finset.univ.filter (fun t : Fin ℓ ↦ t ≤ i)
    have hT_sdiff : T = I_le \ Img_le.image α := by
      ext j; simp only [T, I_le, Img_le, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_image, true_and]
      exact ⟨fun ⟨hj_not, hj_le⟩ ↦ ⟨hj_le, fun ⟨t, _, ht⟩ ↦ hj_not ⟨t, ht⟩⟩,
        fun ⟨hj_le, hj_not⟩ ↦ ⟨fun ⟨t, ht⟩ ↦ hj_not ⟨t, α.le_iff_le.mp (ht.symm ▸ hj_le), ht⟩,
          hj_le⟩⟩
    have hsub : Img_le.image α ⊆ I_le := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.monotone (Finset.mem_filter.mp ht).2⟩
    have hcard_le : ∀ {n : ℕ} (a : Fin n),
        (Finset.univ.filter (fun j : Fin n ↦ j ≤ a)).card = a.val + 1 := fun {n} a ↦ by
      have e : {j : Fin n // j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ a)} ≃ Fin (a.val + 1) :=
        ⟨fun j ↦ ⟨j.val.val,
            by have := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp j.property).2; omega⟩,
         fun t ↦ ⟨⟨t.val, by have := a.isLt; omega⟩, Finset.mem_filter.mpr
           ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (by dsimp; omega)⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
    rw [hT_sdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Finset.card_image_of_injective _ α.injective, hcard_le (α i), hcard_le i]; omega
  have hne : ∃ L ∈ schubertSubvariety b α, ¬ WedgeAnnihilates z L := by
    refine ⟨coordSubspace b α,
      schubertCell_subset_schubertSubvariety b α (coordSubspace_mem_schubertCell b α), ?_⟩
    rw [not_wedgeAnnihilates_iff_inf_eq_bot hz_dec, coordSubspace_submodule, hAnn,
      show Set.range (fun i : Fin ℓ ↦ b (α i)) = b '' (Finset.univ.image α : Set (Fin m)) by
        ext v; simp]
    refine eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ?_
    rw [Submodule.mem_bot]; apply b.repr.injective; ext j; rw [map_zero, zero_apply]
    by_cases hj : j ∈ Finset.univ.image α
    · exact (hspan_mem S x).mp hx2 j (by simp [S, hj])
    · exact (hspan_mem (Finset.univ.image α) x).mp hx1 j hj
  let vol := canonicalVolume b
  let P := wedgeHyperplane vol hpℓ z ⊓ (pluckerSchubertSubspace b α).projectivization
  have hP_hyp : IsSchubertHyperplane b α P :=
    (isSchubertHyperplane_iff_exists_wedgeHyperplane b α vol hpℓ P).mpr ⟨z, hne, rfl⟩
  exact ⟨P, (isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane b α vol hpℓ P).mpr
    ⟨hP_hyp, z, hz_sdec, rfl⟩⟩

/-- **Ghorpade–Singh (2018, Theorem 5.3), hyperplane form**: every Schubert decomposable
hyperplane `P` meets `Ω_α(b)` in exactly `|Ω_α(b)| - |K|^(schubertDim α)` points. -/
theorem card_schubertHyperplane_of_isSchubertDecomposableHyperplane [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : IsSchubertDecomposableHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P} =
      Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α := by
  rcases (isSchubertDecomposableHyperplane_def b α P).mp hP with ⟨hP_hyp, z, hz, hPz⟩
  have hne := exists_not_wedgeAnnihilates_of_isSchubertHyperplane b α hP_hyp hPz
  have hadd := card_section_add_not_wedgeAnnihilates b α hPz
  have heq := card_not_wedgeAnnihilates_schubertSubvariety_eq_of_isSchubertDecomposableElem
    b α hz hne
  omega

/-- **Ghorpade–Singh (2018, Theorem 5.5), element form for hyperplane sections**: if a Schubert
hyperplane `P` cut out by a decomposable `(m - ℓ)`-vector `z` achieves the maximum section size
`|Ω_α(b)| - |K|^(schubertDim α)`, then `z` is Schubert decomposable. -/
theorem isSchubertDecomposableElem_of_card_schubertHyperplane_eq [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : IsSchubertHyperplane b α P)
    {z : ⋀[K]^(m - ℓ) V} (hz : exteriorPower.IsDecomposable z)
    (hPz : P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
      (pluckerSchubertSubspace b α).projectivization)
    (hcard : Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P} =
      Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α) :
    IsSchubertDecomposableElem b α z := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : Finite V := Module.finite_of_finite K
  have hne := exists_not_wedgeAnnihilates_of_isSchubertHyperplane b α hP hPz
  have hadd := card_section_add_not_wedgeAnnihilates b α hPz
  have hge := card_not_wedgeAnnihilates_schubertSubvariety_ge b α hne
  have hcard_nwa : Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ ¬ WedgeAnnihilates z L} =
      Fintype.card K ^ schubertDim α := by omega
  exact isSchubertDecomposableElem_of_card_not_wedgeAnnihilates_eq b α hz hcard_nwa

/-- **Ghorpade–Singh (2018, Theorem 5.5), hyperplane form**: a Schubert hyperplane `P` cut out
by a decomposable `(m - ℓ)`-vector `z` that achieves the maximum section size
`|Ω_α(b)| - |K|^(schubertDim α)` is a Schubert decomposable hyperplane. -/
theorem isSchubertDecomposableHyperplane_of_isDecomposable_and_card_eq [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : IsSchubertHyperplane b α P)
    {z : ⋀[K]^(m - ℓ) V} (hz : exteriorPower.IsDecomposable z)
    (hPz : P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
      (pluckerSchubertSubspace b α).projectivization)
    (hcard : Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P} =
      Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α) :
    IsSchubertDecomposableHyperplane b α P :=
  (isSchubertDecomposableHyperplane_def b α P).mpr
    ⟨hP, z, isSchubertDecomposableElem_of_card_schubertHyperplane_eq b α hP hz hPz hcard, hPz⟩

/-- **Xiang (2008, Theorem 2) / Ghorpade–Singh (2018, Theorem 3.6)**: the maximum size of a
Schubert hyperplane section of `Ω_α(b)` over a finite field `K` equals
`|Ω_α(b)| - |K|^(schubertDim α)`. -/
theorem maxSchubertHyperplaneSection_eq [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    maxSchubertHyperplaneSection b α =
      Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α := by
  rw [maxSchubertHyperplaneSection_def]
  let S : Set ℕ := {n : ℕ | ∃ P : Projectivization.Subspace K (⋀[K]^ℓ V),
    IsSchubertHyperplane b α P ∧
      n = Nat.card {L : Grassmannian K ℓ V //
        L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ P}}
  obtain ⟨P₀, hP₀⟩ := exists_schubertDecomposableHyperplane b α
  have hmem : Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α ∈ S :=
    ⟨P₀, ((isSchubertDecomposableHyperplane_def b α P₀).mp hP₀).1,
      (card_schubertHyperplane_of_isSchubertDecomposableHyperplane b α hP₀).symm⟩
  have hbdd : BddAbove S :=
    ⟨Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α,
      fun n ⟨P, hP, hn⟩ ↦ hn ▸ card_schubertHyperplane_le b α hP⟩
  exact le_antisymm
    (csSup_le ⟨_, hmem⟩ fun n ⟨P, hP, hn⟩ ↦ hn ▸ card_schubertHyperplane_le b α hP)
    (le_csSup hbdd hmem)

/-- Invariance of `Grassmannian.maxSchubertHyperplaneSection` under change of ambient vector
space and ordered basis of the same dimension `m`. -/
theorem maxSchubertHyperplaneSection_eq_of_basis [Finite K] {ℓ m : ℕ}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (b₁ : Module.Basis (Fin m) K V₁) (b₂ : Module.Basis (Fin m) K V₂) (α : Fin ℓ ↪o Fin m) :
    maxSchubertHyperplaneSection b₁ α = maxSchubertHyperplaneSection b₂ α := by
  let _ := Fintype.ofFinite K
  rw [maxSchubertHyperplaneSection_eq, maxSchubertHyperplaneSection_eq,
    natCard_schubertSubvariety, natCard_schubertSubvariety]

end HyperplaneSections

/-! ### 3. Concrete Finite-Field Witness -/

section ConcreteWitness

/-- Over `ZMod 2`, the maximum Schubert hyperplane section of the Schubert divisor
`Ω_{(1, 3)} ⊂ Gr(2, 4)` has cardinality `19 - 2^3 = 11`. -/
theorem maxSchubertHyperplaneSection_schubertDivisorIndex24_zmod2 :
    maxSchubertHyperplaneSection (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24 = 11 := by
  rw [maxSchubertHyperplaneSection_eq, natCard_schubertSubvariety_schubertDivisorIndex24_zmod2,
    schubertDim_schubertDivisorIndex24]
  decide

end ConcreteWitness

end Grassmannian
