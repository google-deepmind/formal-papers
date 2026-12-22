module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import PaperLib.Combinatorics.HypergraphRegularity.PartiteSimplexRemoval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Infinitary Loeb Removal and Partite Hypergraph Removal

This module derives the finitary `r`-uniform partite hypergraph removal lemma for all `2 ≤ r`
(`TauCeti.UniformHypergraph.partite_hypergraph_removal`) from the canonical Loeb-product partite
hypergraph removal lemma (`LoebProduct.partite_hypergraph_removal_of_family`).

## Main declarations

* `TauCeti.UniformHypergraph.partite_hypergraph_removal`: finitary `r`-uniform partite hypergraph
  removal lemma (`2 ≤ r`).
-/

public section

noncomputable section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Finitary `r`-uniform partite hypergraph removal (`2 ≤ r`) -/

/-- **Partite `r`-Uniform Hypergraph Removal Lemma (`2 ≤ r`)**: for every `2 ≤ r`, every nonempty
family `E_F` of `r`-subsets of `Fin k`, and every `ε > 0`, there exists `δ > 0` such that any
`k`-partite `r`-uniform hypergraph `H` on vertex classes `Fin N` (`N > 0`) with at most
`δ * N ^ k` partite copies of `E_F` can be made copy-free by deleting subsets `H S \ H' S` of
total normalized edge density at most `ε`. -/
theorem partite_hypergraph_removal {k r : ℕ} (hr : 2 ≤ r)
    (E_F : Finset (Finset (Fin k))) (hEF_card : ∀ S ∈ E_F, #S = r)
    (hEF_ne : E_F.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ), 0 < N →
      ∀ (H : ∀ S : Finset (Fin k), Finset (S → Fin N)),
        (#(Finset.univ.filter fun x : Fin k → Fin N ↦
          ∀ S ∈ E_F, (fun i : S ↦ x i.val) ∈ H S) : ℝ) ≤ δ * (N : ℝ) ^ k →
        ∃ H' : ∀ S : Finset (Fin k), Finset (S → Fin N),
          (∀ S ∈ E_F, H' S ⊆ H S) ∧
          (∑ S ∈ E_F, (#(H S \ H' S) : ℝ) / (N : ℝ) ^ r) ≤ ε ∧
          ∀ x : Fin k → Fin N, ¬ ∀ S ∈ E_F, (fun i : S ↦ x i.val) ∈ H' S := by
  classical
  have hEF_pos : (0 : ℝ) < (#E_F : ℝ) := Nat.cast_pos.mpr hEF_ne.card_pos
  obtain ⟨δ, hδ_pos, hrem⟩ := LoebProduct.partite_hypergraph_removal_of_family (m := k) (k := r)
    (by omega : 1 ≤ r) E_F hEF_card hEF_ne (ε := ε / (#E_F : ℝ)) (div_pos hε hEF_pos)
  refine ⟨δ, hδ_pos, fun N hN H hcopy ↦ ?_⟩
  let Hset : ∀ S : Finset (Fin k), Set (∀ t : S, Fin N) := fun S ↦ (H S : Set (S → Fin N))
  have hSetEq : {x : Fin k → Fin N | ∀ S ∈ E_F, (fun t : S ↦ x t.val) ∈ Hset S} =
      ((Finset.univ.filter fun x : Fin k → Fin N ↦
        ∀ S ∈ E_F, (fun i : S ↦ x i.val) ∈ H S) : Set (Fin k → Fin N)) := by
    ext x
    simp [Hset]
  have hSimp : ({x : Fin k → Fin N | ∀ S ∈ E_F, (fun t : S ↦ x t.val) ∈ Hset S}.ncard : ℝ) ≤
      δ * (Fintype.card (Fin k → Fin N) : ℝ) := by
    rw [hSetEq, Set.ncard_coe_finset]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    convert hcopy
  obtain ⟨D, hD_bound, hD_free⟩ :=
    @hrem (fun _ ↦ Fin N) inferInstance (fun _ ↦ ⟨⟨0, hN⟩⟩) Hset hSimp
  let H' : ∀ S : Finset (Fin k), Finset (S → Fin N) := fun S ↦ (H S).filter fun u ↦ u ∉ D S
  refine ⟨H', fun S _ ↦ Finset.filter_subset _ _, ?_, ?_⟩
  · have hterm : ∀ S ∈ E_F, (#(H S \ H' S) : ℝ) / (N : ℝ) ^ r ≤ ε / (#E_F : ℝ) := by
      intro S hS
      have hSubD : ((H S \ H' S : Finset (S → Fin N)) : Set (S → Fin N)) ⊆ D S := by
        intro u hu
        simp only [Finset.mem_coe, Finset.mem_sdiff, H', Finset.mem_filter, not_and,
          not_not] at hu
        exact hu.2 hu.1
      have hcard_le : (#(H S \ H' S) : ℝ) ≤ ((D S).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset]
        exact_mod_cast Set.ncard_le_ncard hSubD (Set.toFinite _)
      have hcardS : (Fintype.card (∀ t : S, Fin N) : ℝ) = (N : ℝ) ^ r := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hEF_card S hS, Nat.cast_pow]
      have hNr_pos : (0 : ℝ) < (N : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hN) r
      rw [div_le_iff₀ hNr_pos, ← hcardS]
      exact hcard_le.trans (hD_bound S hS)
    calc ∑ S ∈ E_F, (#(H S \ H' S) : ℝ) / (N : ℝ) ^ r
        ≤ ∑ _S ∈ E_F, ε / (#E_F : ℝ) := Finset.sum_le_sum hterm
      _ = (#E_F : ℝ) * (ε / (#E_F : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ε := mul_div_cancel₀ ε hEF_pos.ne'
  · intro x hx
    obtain ⟨S, hS, hnot⟩ := hD_free x
    apply hnot
    have hx' := Finset.mem_filter.mp (hx S hS)
    exact ⟨hx'.1, hx'.2⟩

end TauCeti.UniformHypergraph
