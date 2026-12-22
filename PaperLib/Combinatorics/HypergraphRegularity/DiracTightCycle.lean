module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingPathSplice
import PaperLib.Combinatorics.HypergraphRegularity.HypergraphPathCover
import PaperLib.Combinatorics.HypergraphRegularity.TightWalkConnect
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rödl–Ruciński–Szemerédi Dirac Tight Hamiltonicity Assembly

Assembles the absorbing chain, reservoir, `K_k(M)` tiling cover, and path-splicing lemmas into the
Dirac tight Hamiltonicity theorem for `k`-uniform hypergraphs (`k ≥ 3`).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-- **Rödl–Ruciński–Szemerédi Dirac Tight Hamiltonicity Theorem** in explicit `ZMod |V| ≃ V` form:
for `k ≥ 3` and `γ > 0`, there is `N₀ ≥ k` such that every `k`-uniform hypergraph `H` on `|V| ≥ N₀`
vertices with minimum `(k - 1)`-codegree at least `(1 / 2 + γ) * |V|` admits a tight Hamilton
cycle. -/
theorem exists_tight_hamilton_cycle_of_dirac.{u} {k : ℕ} (hk : 3 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, k ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        (∀ σ : Finset V, #σ = k - 1 →
          (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ)) →
        ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V),
          (univ : Finset (Fin k)).image
            (fun j : Fin k ↦ ψ (t + (j.val : ZMod (Fintype.card V)))) ∈ H.edges := by
  set γ' := min γ (1 / 8)
  have hγ' : 0 < γ' := lt_min hγ (by norm_num)
  obtain ⟨ℓ, α, β, Nar, hℓ, hα, hβ, hAR⟩ :=
    exists_absorbing_path_and_reservoir.{u} hk hγ' (min_le_right _ _)
  set M := max 2 ⌈4 / ((k : ℝ) * β)⌉₊
  obtain ⟨Nc, hCov⟩ := exists_complete_kpartite_tiling.{u} hk (by omega : 1 ≤ M)
    (by positivity : 0 < γ' / 2) (by positivity : 0 < α / 4)
  refine ⟨max (max k Nar) (max (2 * Nc) (⌈2 / β⌉₊ + 1)), by omega, fun {V} _ _ H hV hdeg₀ ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hβn : 2 / β ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / β⌉₊ ≤ n))
  have hdeg : ∀ σ : Finset V, #σ = k - 1 → (1 / 2 + γ') * n ≤ H.codegree σ := fun σ hσ ↦
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left γ (1 / 8)]) (Nat.cast_nonneg n)).trans
      (hdeg₀ σ hσ)
  obtain ⟨r, A, C, mr, Tr, Ir, hr, hAi, hAw, hAd, hCc, hCA, hCd, hVaγ, hAh, hId, hRda, hVrα,
    hVrγ, hIh⟩ := hAR H (by omega) hdeg
  set Va := (univ.biUnion fun j : Fin r ↦ univ.image (A j)) ∪
    (univ.biUnion fun t : Fin (r - 1) ↦ univ.image (C t))
  set Vr := Ir.biUnion fun i ↦ univ.image (Tr i)
  set Vm := univ \ (Va ∪ Vr)
  have hUγ : (#(Va ∪ Vr) : ℝ) ≤ γ' / 4 * n := by
    have : (#(Va ∪ Vr) : ℝ) ≤ #Va + #Vr := by exact_mod_cast card_union_le Va Vr
    linarith
  have hVmc : #Vm + #(Va ∪ Vr) = n := by
    simpa [Vm, n] using card_sdiff_add_card_eq_card (subset_univ (Va ∪ Vr))
  have hVmh : (n : ℝ) / 2 ≤ #Vm := by
    have : (#Vm : ℝ) + #(Va ∪ Vr) = n := by exact_mod_cast hVmc
    nlinarith [min_le_right γ (1 / 8), hUγ]
  have hVmN : Nc ≤ Fintype.card {v : V // v ∈ Vm} := by
    rw [Fintype.card_coe]
    have : (2 * Nc : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * Nc ≤ n)
    exact_mod_cast (by linarith : (Nc : ℝ) ≤ (n : ℝ) / 2).trans hVmh
  let emb : {v : V // v ∈ Vm} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let Hm : UniformHypergraph k {v : V // v ∈ Vm} :=
    ⟨univ.filter fun e ↦ e.map emb ∈ H.edges, fun e he ↦ by
      simpa using H.edge_card _ (mem_filter.mp he).2⟩
  have hHmd : ∀ σ : Finset {v : V // v ∈ Vm}, #σ = k - 1 →
      (1 / 2 + γ' / 2) * (Fintype.card {v : V // v ∈ Vm} : ℝ) ≤ Hm.codegree σ := fun σ hσ ↦ by
    have hσV : #(σ.map emb) = k - 1 := by simp [hσ]
    have hlb : #(H.codegNeighbors (σ.map emb) \ (Va ∪ Vr)) ≤ #(Hm.codegNeighbors σ) := by
      rw [← card_map emb]
      refine card_le_card fun x hx ↦ ?_
      rcases mem_sdiff.mp hx with ⟨h1, h2⟩
      have hxm : x ∈ Vm := mem_sdiff.mpr ⟨mem_univ _, h2⟩
      rcases mem_codegNeighbors_iff.mp h1 with ⟨h3, h4⟩
      exact mem_map.mpr ⟨⟨x, hxm⟩, mem_codegNeighbors_iff.mpr
        ⟨fun hm ↦ h3 (mem_map.mpr ⟨⟨x, hxm⟩, hm, rfl⟩),
          mem_filter.mpr ⟨mem_univ _, by rwa [map_insert]⟩⟩, rfl⟩
    have hle : H.codegree (σ.map emb) ≤ Hm.codegree σ + #(Va ∪ Vr) := by
      rw [← H.card_codegNeighbors_eq_codegree (by omega) hσV,
        ← Hm.card_codegNeighbors_eq_codegree (by omega) hσ]
      have := card_sdiff_add_card_inter (H.codegNeighbors (σ.map emb)) (Va ∪ Vr)
      have := card_le_card (inter_subset_right (s₁ := H.codegNeighbors (σ.map emb)) (s₂ := Va ∪ Vr))
      omega
    have h1 : (H.codegree (σ.map emb) : ℝ) ≤ Hm.codegree σ + #(Va ∪ Vr) := by exact_mod_cast hle
    have h2 : (Fintype.card {v : V // v ∈ Vm} : ℝ) ≤ n := by
      rw [Fintype.card_coe]; exact_mod_cast (by omega : #Vm ≤ n)
    nlinarith [hdeg (σ.map emb) hσV]
  obtain ⟨s, fm, hfi, hfe, hunc⟩ := hCov Hm hVmN hHmd
  choose Q hQl hQnd hQfin hQw using fun i : Fin s ↦
    tightWalk_of_complete_kpartite (by omega : 1 ≤ k) (by omega) (fun a b ↦ (fm i a b).val)
      (fun p q h ↦ (Prod.mk.inj (hfi (a₁ := (i, p)) (a₂ := (i, q)) (Subtype.ext h))).2)
      (fun σ ↦ by convert (mem_filter.mp (hfe i σ)).2 using 1; ext x; simp [emb])
  have hQ2 : ∀ i, 2 * (k - 1) ≤ (Q i).length := fun i ↦ by
    have hM : 2 ≤ M := le_max_left _ _; rw [hQl]; have := Nat.mul_le_mul_left k hM; omega
  have hQd : ∀ i j : Fin s, i ≠ j → Disjoint (Q i).toFinset (Q j).toFinset := fun i j hne ↦ by
    rw [hQfin, hQfin, disjoint_left]; rintro x h1 h2
    rcases mem_image.mp h1 with ⟨p, _, rfl⟩; rcases mem_image.mp h2 with ⟨q, _, h⟩
    exact hne (Prod.mk.inj (hfi (a₁ := (i, p)) (a₂ := (j, q)) (Subtype.ext h.symm))).1
  have hQV : ∀ i, (Q i).toFinset ⊆ Vm := fun i x hx ↦ by
    rw [hQfin] at hx; rcases mem_image.mp hx with ⟨p, _, rfl⟩; exact (fm i p.1 p.2).property
  have hskM : s * (k * M) ≤ #Vm := by
    simpa [mul_assoc] using Fintype.card_le_of_injective _ hfi
  set As := absPre (k - 1) (A ⟨0, by omega⟩)
  set Ae := absSuf (k - 1) (A ⟨r - 1, by omega⟩)
  set src : Fin (s + 1) → Fin (k - 1) → V :=
    Fin.cases Ae fun i ↦ listSuf (k - 1) (Q i) (by have := hQ2 i; omega)
  set dst : Fin (s + 1) → Fin (k - 1) → V :=
    Fin.lastCases As fun i ↦ listPre (k - 1) (Q i) (by have := hQ2 i; omega)
  have hs1 : ((s + 1 : ℕ) : ℝ) ≤ β * n := by
    have h1 : 4 ≤ (k : ℝ) * M * β := by
      have hM : 4 / ((k : ℝ) * β) ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      have : (0 : ℝ) < k := by positivity
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < k * β)).mp hM; linarith
    have h2 : (s : ℝ) * ((k : ℝ) * M) ≤ n := by exact_mod_cast hskM.trans (by omega : #Vm ≤ n)
    have h3 : 2 ≤ β * n := by have := (div_le_iff₀ hβ).mp hβn; linarith
    have h4 : 4 * (s : ℝ) ≤ (s : ℝ) * ((k : ℝ) * M * β) :=
      by simpa [mul_comm] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg s)
    push_cast; nlinarith
  obtain ⟨ψr, hψi, hψp⟩ := exists_injective_matching_of_deg (univ : Finset (Fin (s + 1))) Ir
    (fun j i ↦ Tr i ∈ H.connectors ℓ (src j) (dst j)) fun j _ ↦ by
      rw [card_univ, Fintype.card_fin]
      exact_mod_cast hs1.trans (hIh (src j) (dst j)
        (Fin.cases (injective_absSuf (hAi _)) (fun i ↦ injective_listSuf _ (hQnd i)) j)
        (Fin.lastCases (by simpa [dst] using injective_absPre (hAi _))
          (fun i ↦ by simpa [dst] using injective_listPre _ (hQnd i)) j))
  let Rs : Fin (s + 1) → Fin ℓ → V := fun j ↦ Tr (ψr ⟨j, mem_univ j⟩)
  have hRsV : ∀ j, univ.image (Rs j) ⊆ Vr := fun j ↦
    subset_biUnion_of_mem (fun i ↦ univ.image (Tr i)) (hψp ⟨j, mem_univ j⟩).1
  obtain ⟨Pr, hPrnd, hPrl, hPrf, hPrw⟩ := connect_paths_via_reservoir hk hℓ Ae As Q hQnd hQw hQ2
    hQd Rs (fun j₁ j₂ h ↦ hId _ (hψp _).1 _ (hψp _).1 fun e ↦ h (congrArg Subtype.val (hψi e)))
    (fun j i ↦ disjoint_left.mpr fun x h1 h2 ↦
      (mem_sdiff.mp (hQV i h2)).2 (mem_union_right _ (hRsV j h1)))
    src dst rfl (fun _ ↦ rfl) Fin.lastCases_last Fin.lastCases_castSucc
    (fun j ↦ mem_connectors_iff.mp (hψp ⟨j, mem_univ j⟩).2)
  have hPrVa : Disjoint Pr.toFinset Va := by
    rw [hPrf, disjoint_union_left]
    exact ⟨(disjoint_biUnion_left _ _ _).mpr fun j _ ↦ hRda.mono_left (hRsV j),
      (disjoint_biUnion_left _ _ _).mpr fun i _ ↦ disjoint_left.mpr fun x h1 h2 ↦
        (mem_sdiff.mp (hQV i h1)).2 (mem_union_left _ h2)⟩
  set W := univ \ (Va ∪ Pr.toFinset)
  set VQ := (univ : Finset (Fin s)).biUnion fun i ↦ (Q i).toFinset
  have hWsub : W ⊆ Vr ∪ (Vm \ VQ) := fun x hx ↦ by
    simp only [W, Vm, mem_sdiff, mem_univ, mem_union, not_or, true_and, hPrf] at hx ⊢; tauto
  have hWα : (#W : ℝ) ≤ α * n := by
    have hVQc : #VQ = s * (k * M) := by
      rw [card_biUnion fun i _ j _ h ↦ hQd i j h]
      simp [fun i ↦ List.toFinset_card_of_nodup (hQnd i), hQl]
    have h1 : (#(Vm \ VQ) : ℝ) ≤ α / 4 * n := by
      rw [card_sdiff_of_subset (biUnion_subset.mpr fun i _ ↦ hQV i), hVQc]
      have : ((#Vm - s * (k * M) : ℕ) : ℝ) ≤ α / 4 * #Vm := by simpa using hunc
      have : (#Vm : ℝ) ≤ n := by exact_mod_cast (by omega : #Vm ≤ n)
      nlinarith
    have : (#W : ℝ) ≤ #Vr + #(Vm \ VQ) := by
      exact_mod_cast (card_le_card hWsub).trans (card_union_le _ _)
    linarith
  obtain ⟨φ, hφi, hφp⟩ := exists_injective_matching_of_deg W univ (fun w j ↦ A j ∈ H.absorbers w)
    fun w _ ↦ by exact_mod_cast hWα.trans (hAh w)
  have hWVa : Disjoint W Va :=
    disjoint_left.mpr fun x h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_union_left _ h2)
  obtain ⟨Pa, hPand, hPaw, hPal, hPat, hPad, hPaf⟩ := splice_absorbers_path hk hr A hAi hAw hAd C
    hCc hCA hCd W
    (fun j ↦ hWVa.mono_right
      ((subset_biUnion_of_mem (fun i ↦ univ.image (A i)) (mem_univ j)).trans subset_union_left))
    (fun t ↦ hWVa.mono_right
      ((subset_biUnion_of_mem (fun i ↦ univ.image (C i)) (mem_univ t)).trans subset_union_right))
    φ hφi (fun w ↦ mem_absorbers_iff.mp (hφp w).2)
  have hdisj : Disjoint Pa.toFinset Pr.toFinset := by
    rw [hPaf, disjoint_union_left]
    exact ⟨hPrVa.symm, disjoint_left.mpr fun x h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_union_right _ h2)⟩
  have hun : Pa.toFinset ∪ Pr.toFinset = univ := by
    rw [hPaf]; ext x; simp only [W, Va, mem_union, mem_univ, mem_sdiff, iff_true]; tauto
  exact exists_tight_hamilton_cycle_of_lists (by omega) hPand hPrnd hdisj
    (by rw [← List.toFinset_card_of_nodup hPand, ← List.toFinset_card_of_nodup hPrnd,
      ← card_union_of_disjoint hdisj, hun, card_univ])
    hPal hPrl hPaw (by rwa [hPad, hPat])

end TauCeti.UniformHypergraph
