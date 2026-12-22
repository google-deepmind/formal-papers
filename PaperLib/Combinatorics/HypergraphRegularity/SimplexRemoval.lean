module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.HypergraphRegularity.LoebProduct

import PaperLib.Combinatorics.HypergraphRegularity.PartiteSimplexRemoval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# Hypergraph Simplex Removal Lemma via Loeb Product Spaces

This module proves the uniform `r`-uniform `k`-simplex removal lemma (`simplex_removal`) by
reducing to the canonical partite hypergraph simplex removal lemma
(`LoebProduct.partite_hypergraph_removal`).

## Main declarations

* `HypergraphRegularity.Loeb.simplex_removal_fin`: simplex removal on `Fin N` vertex sets.
* `HypergraphRegularity.Loeb.simplex_removal`: universe-polymorphic simplex removal for arbitrary
  nonempty finite vertex sets `V`.
-/

open Set Finset Filter

namespace HypergraphRegularity.Loeb

public section

/-- **Hypergraph Simplex Removal Lemma on `Fin N`**: for all `1 ≤ r ≤ k` and `ε > 0`, there
exists `δ > 0` such that any family of `e`-dependent sets `E e ⊆ (Fin k → Fin N)` indexed by
`r`-subsets `e` with `finProb (⋂ e, E e) ≤ δ` can be pruned to `e`-dependent `E' e ⊆ E e` with
`finProb (E e \ E' e) ≤ ε` and `⋂ e, E' e = ∅`. -/
theorem simplex_removal_fin {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {N : ℕ} (_ : 0 < N)
        (E : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N)),
        (∀ e, IsDep e.val (E e)) →
        finProb (⋂ e, E e) ≤ δ →
        ∃ E' : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N),
          (∀ e, IsDep e.val (E' e)) ∧
          (∀ e, E' e ⊆ E e) ∧
          (∀ e, finProb (E e \ E' e) ≤ ε) ∧
          (⋂ e, E' e) = ∅ := by
  classical
  obtain ⟨δ, hδ_pos, hrem⟩ :=
    LoebProduct.partite_hypergraph_removal (m := k) (k := r) hr hrk hε
  refine ⟨δ, hδ_pos, fun {N} hN E hE hprob ↦ ?_⟩
  let V : Fin k → Type := fun _ ↦ Fin N
  let H : ∀ e : Finset (Fin k), Set (∀ t : e, V t) := fun e ↦
    {u | if he : e.card = r then
      (fun i : Fin k ↦ if hi : i ∈ e then (u ⟨i, hi⟩ : Fin N) else ⟨0, hN⟩) ∈ E ⟨e, he⟩
    else False}
  have hmem_H : ∀ (e : Finset (Fin k)) (he : e.card = r) (x : Fin k → Fin N),
      (fun t : e ↦ x t.val) ∈ H e ↔ x ∈ E ⟨e, he⟩ := by
    intro e he x
    dsimp only [H, Set.mem_ofPred_eq]
    simp only [he, ↓reduceDIte]
    exact hE ⟨e, he⟩ _ _ fun i hi ↦ by simp [hi]
  have hInter_eq : {x : ∀ t, V t | ∀ e ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      (fun t : e ↦ x t.val) ∈ H e} = ⋂ e, E e := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_iInter]
    constructor
    · intro hx ⟨e, he⟩
      exact (hmem_H e he x).mp (hx e he)
    · intro hx e he
      exact (hmem_H e he x).mpr (hx ⟨e, he⟩)
  have hNpos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hSimp : ({x : ∀ t, V t | ∀ e ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      (fun t : e ↦ x t.val) ∈ H e}.ncard : ℝ) ≤ δ * (Fintype.card (∀ t, V t) : ℝ) := by
    rw [hInter_eq]
    simp only [V, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [finProb_def] at hprob
    exact (div_le_iff₀ hNpos).mp hprob
  obtain ⟨D, hD_bound, hD_free⟩ := @hrem V inferInstance (fun _ ↦ ⟨⟨0, hN⟩⟩) H hSimp
  let E' : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N) :=
    fun e ↦ E e ∩ {x | (fun t : e.val ↦ x t.val) ∉ D e.val}
  refine ⟨E', ?_, ?_, ?_, ?_⟩
  · intro e x y hxy
    have hEq_res : (fun t : e.val ↦ x t.val) = (fun t : e.val ↦ y t.val) :=
      funext fun t ↦ hxy t.val t.property
    simp only [E', Set.mem_inter_iff, Set.mem_ofPred_eq, hEq_res]
    exact and_congr (hE e x y hxy) Iff.rfl
  · intro e
    exact Set.inter_subset_left
  · intro e
    let B : Set (Fin k → Fin N) := {x | (fun t : e.val ↦ x t.val) ∈ D e.val}
    have hSub : E e \ E' e ⊆ B := fun x ⟨hxE, hx⟩ ↦ by
      simp only [E', Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not] at hx
      exact hx hxE
    let res :
        (Fin k → Fin N) ≃ (∀ t : e.val, Fin N) × (∀ t : (e.valᶜ : Finset (Fin k)), Fin N) :=
      { toFun := fun x ↦ (fun t ↦ x t.val, fun t ↦ x t.val)
        invFun := fun p i ↦
          if hi : i ∈ e.val then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
        left_inv := fun x ↦ by funext i; by_cases hi : i ∈ e.val <;> simp [hi]
        right_inv := fun p ↦ Prod.ext
          (funext fun ⟨i, hi⟩ ↦ by simp [hi])
          (funext fun ⟨i, hi⟩ ↦ by simp [Finset.mem_compl.mp hi]) }
    have hImg : res '' B =
        (D e.val) ×ˢ (Set.univ : Set (∀ t : (e.valᶜ : Finset (Fin k)), Fin N)) := by
      ext p
      simp only [Set.mem_image, B, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hp
        refine ⟨res.symm p, ?_, res.apply_symm_apply p⟩
        convert hp using 1
        funext ⟨i, hi⟩
        simp [res, hi]
    have hB_ncard :
        B.ncard = (D e.val).ncard * Fintype.card (∀ t : (e.valᶜ : Finset (Fin k)), Fin N) := by
      rw [← Set.ncard_image_of_injective B res.injective, hImg, Set.ncard_prod, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have hcard_prod : Fintype.card (∀ t : e.val, Fin N) *
        Fintype.card (∀ t : (e.valᶜ : Finset (Fin k)), Fin N) = N ^ k := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
        Fintype.card_fin, ← pow_add, Finset.card_add_card_compl, Fintype.card_fin]
    have hle_diff : ((E e \ E' e).ncard : ℝ) ≤ ε * (N : ℝ) ^ k := by
      have h1 : (E e \ E' e).ncard ≤ B.ncard := Set.ncard_le_ncard hSub (Set.toFinite B)
      calc ((E e \ E' e).ncard : ℝ)
          ≤ (B.ncard : ℝ) := by exact_mod_cast h1
        _ = ((D e.val).ncard : ℝ) *
              (Fintype.card (∀ t : (e.valᶜ : Finset (Fin k)), Fin N) : ℝ) := by
            rw [hB_ncard, Nat.cast_mul]
        _ ≤ (ε * (Fintype.card (∀ t : e.val, V t) : ℝ)) *
              (Fintype.card (∀ t : (e.valᶜ : Finset (Fin k)), Fin N) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact hD_bound e.val (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.property⟩)
        _ = ε * ((Fintype.card (∀ t : e.val, Fin N) : ℝ) *
              (Fintype.card (∀ t : (e.valᶜ : Finset (Fin k)), Fin N) : ℝ)) := by
            dsimp only [V]; ring
        _ = ε * (N : ℝ) ^ k := by
            have hcard_prodR : (Fintype.card (∀ t : e.val, Fin N) : ℝ) *
                (Fintype.card (∀ t : (e.valᶜ : Finset (Fin k)), Fin N) : ℝ) = (N : ℝ) ^ k := by
              exact_mod_cast hcard_prod
            rw [hcard_prodR]
    rw [finProb_def]
    exact (div_le_iff₀ hNpos).mpr hle_diff
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨e, heK, hnot⟩ := hD_free x
    have he : e.card = r := (Finset.mem_powersetCard.mp heK).2
    have hxe := hx ⟨e, he⟩
    exact hnot ⟨(hmem_H e he x).mpr hxe.1, hxe.2⟩

/-- **Universe-polymorphic Hypergraph Simplex Removal Lemma**: for all `1 ≤ r ≤ k` and `ε > 0`,
there exists `δ > 0` such that for every nonempty finite vertex set `V` in universe `u` and every
family of `e`-dependent sets `E e ⊆ (Fin k → V)` (`|e| = r`) with
`|(⋂ e, E e)| ≤ δ * |V| ^ k`, there exist `e`-dependent subsets `E' e ⊆ E e` with
`|E e \ E' e| ≤ ε * |V| ^ k` and `⋂ e, E' e = ∅`. -/
theorem simplex_removal.{u} {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V]
        (E : {e : Finset (Fin k) // e.card = r} → Set (Fin k → V)),
        (∀ e, IsDep e.val (E e)) →
        (((⋂ e, E e).ncard : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ k) →
        ∃ E' : {e : Finset (Fin k) // e.card = r} → Set (Fin k → V),
          (∀ e, IsDep e.val (E' e)) ∧
          (∀ e, E' e ⊆ E e) ∧
          (∀ e, (((E e \ E' e).ncard : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ k)) ∧
          (⋂ e, E' e) = ∅ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := simplex_removal_fin hr hrk hε
  refine ⟨δ, hδ_pos, fun {V} _ _ E hE hcard ↦ ?_⟩
  let N : ℕ := Fintype.card V
  have hN : 0 < N := Fintype.card_pos
  have hNpow : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  let eV : V ≃ Fin N := Fintype.equivFin V
  let eFun : (Fin k → Fin N) ≃ (Fin k → V) := Equiv.arrowCongr (Equiv.refl (Fin k)) eV.symm
  let Efin : {e : Finset (Fin k) // e.card = r} → Set (Fin k → Fin N) :=
    fun e ↦ eFun ⁻¹' (E e)
  have hEfin_dep : ∀ e, IsDep e.val (Efin e) := by
    intro e x y hxy
    apply hE e
    intro i hi
    change eV.symm (x i) = eV.symm (y i)
    rw [hxy i hi]
  have hncard_pre : ∀ S : Set (Fin k → V), (eFun ⁻¹' S).ncard = S.ncard := by
    intro S
    have himg : eFun '' (eFun ⁻¹' S) = S := Set.image_preimage_eq S eFun.surjective
    rw [← Set.ncard_image_of_injective (eFun ⁻¹' S) eFun.injective, himg]
  have hEfin_prob : finProb (⋂ e, Efin e) ≤ δ := by
    rw [finProb_def, div_le_iff₀ hNpow]
    have hpre : (⋂ e, Efin e) = eFun ⁻¹' (⋂ e, E e) := by
      ext x; simp [Efin]
    rw [hpre, hncard_pre]
    exact hcard
  obtain ⟨Efin', hEfin'_dep, hEfin'_sub, hEfin'_diff, hEfin'_empty⟩ :=
    hδ hN Efin hEfin_dep hEfin_prob
  let E' : {e : Finset (Fin k) // e.card = r} → Set (Fin k → V) :=
    fun e ↦ eFun.symm ⁻¹' (Efin' e)
  refine ⟨E', ?_, ?_, ?_, ?_⟩
  · intro e x y hxy
    apply hEfin'_dep e
    intro i hi
    change eV (x i) = eV (y i)
    rw [hxy i hi]
  · intro e x hx
    have h1 := hEfin'_sub e hx
    simpa [Efin, E'] using h1
  · intro e
    have hpre : eFun ⁻¹' (E e \ E' e) = Efin e \ Efin' e := by
      ext x
      simp [Efin, E']
    rw [← hncard_pre (E e \ E' e), hpre]
    have h1 := hEfin'_diff e
    rw [finProb_def] at h1
    exact (div_le_iff₀ hNpow).mp h1
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, E', Set.mem_preimage]
    intro hx
    have h1 : eFun.symm x ∈ ⋂ e, Efin' e := Set.mem_iInter.mpr hx
    rw [hEfin'_empty] at h1
    exact h1

end

end HypergraphRegularity.Loeb
